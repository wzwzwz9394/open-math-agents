import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps93 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 5, 4, 6, 7], #[1, 0, 2, 3, 4, 5, 7, 6], #[1, 0, 3, 2, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK93 : ps93.all (permOK (FixedA 104403488)) = true := by decide +kernel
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

private def c93_n12input : List Nat := [0x2240010062002200c004024400804280102808020841004028200820440102088022005004008a008800c01040180201030042801008108201005040204108040121008801201080240200848044005008008a010c0020214004044020808204101020820220084042010808, 0x801402002280420030081006010040c020a00404042080801410108042020208404009080840090104012020042404200280800450106001020a002040a004080c008108041020408204041040840108104021020104204150000430800082300010290002016000401c0008, 0x40210401042081500008150001061000208a000408c00080c400101480020150004016000801c00102240020884004028400820880100310021006004100c0080418010280802011100401220084014010082802008500405010081082010050402100880408110080822010, 0x82804008500805010101082020050404100880808110100822020801404002280820030101006020040c040a00408042081001410208042040208408009081040090204012040042408200281000450206001040a002080a004100c00820804104040820804104104010820, 0x6001080a002100a004200c0084080410804082100410420401084040210801042101500010150002061000408a000808c00100c400201480040150008016001001c00202240040884008028401020880200310041006008100c0100418020280804011100801220104014020, 0xa1008082201000c4020401804040300801060100a0202004440400488081005010020a020021404014040804208100141020402204020440802088102005020008a040800c08040181001030202801040108208005041020108200821040801208080241000848204005040, 0x108210005042020108400821080024210100242010048400109080800a10001142018004402800880280110030022020104401020880104110100422010084400410880540008054001018400202280040230008031001005200200540040058008007001008900202210040, 0x2300100310020052004005400800580100070020089004022100800a1010082202000c4040401808040301001060200a0204004440800488101005020020a040021408014041004208200141040402208020441002088202005040008a080800c10040182001030402801080, 0x20442002088402005080008a100800c20040184001030802801100108220005044020108800821100024220100244010048800109100800a20001144018004802800900280120030024020104801020900104120100424010084800410900540010054002018400402280080, 0x804140040828020085000410a005400200540040184008022801002300200310040052008005401000580200070040089008022101000a1020082204000c4080401810040302001060400a0208004441000488201005040020a0800214100140420042084001410804022100, 0x42880042090001412000822400011480020850008106000820c002a0040031008002a010011202004420400142080104410001882008030400806080200a1000414200140440100888020051004006200028240100848020049002009200800a40001148018005000c00a00, 0x10040c00808180011030000606080020c080041804008300101060000a0c10002181000430040086000410c0c0008411001080140210024042080208401021082001210020242080028408402040840408011081000610200412040801408008281000250200086040414400, 0x14000c04400180280030208006021000c00a001800c0030084006008800c009001800a003000c006080400c04080180410030012006080200c08040180208030021006080100c08020180204030010806001100c10010180802030040406004080c001101820010301002060, 0x20082401010480102090004412000282410008480801090080212004042400208480011090000a120000c24100044810008900801120020224001044800108900009120000a2410002481000490100092010012401002480010490300006050000c050001806000302200060, 0x6000240a000480a000900c001204400240280048088009005001204100240420048014009001801201080240110048012009001401200180241008048081009008201200240241004048100809004101200420241002048100409004081200210240022048000c0904004120, 0x1040180048030200806020100c00820180084030200406020080c00810180042030200206010040c00808180081030002206040020c02004180200830010106000820c00044180002830000306040010c04002180200430008086000410c0000a181000230100046004008c0, 0x70321400c02010180400830080046003001200401240402028002405010020a0100414040022808001500c00030140006014000c01800180880030050006011000c00a00180820030084006002800c00300180210030022006002400c00280180030030201006010200c0, 0x209003208a006403400ca1040191208032221006501200c80a4019101803200b006520100ca1020194084032044806402900c92010190c02032120406480880c80910190806032004c06418040c82088190091032041206404240c800c8190205032010a064100c0c8081819, 0x9105204120a4042414800c8290205052010a0a4100c1480818290007053600006720000cd2000198c00033840006648000cc3000199100033120006702000cd0400194840032188006425000ca0600193020032244006444800c9050019016003201c0064c0400c9208019, 0x94005281800a4c080148910029112005201c00a4c040149208029209005208a00a4034014a104029120805222100a501201480a4029101805200b00a5201014a102029408405204480a402901492010290c0205212040a480881480910290806052004c0a41804148208829, 0x42040928108124089024805204924020921804124240824840304900260920c02124104424804884902090920212124006424810284900850920806124001c24d800029c80005348000a6300014e10002992000530c000a6440014c480029c08005341000a52100148620029, 0x2091120212224006444810288900851120806224001c44d800049c8000934800126300024c30004991000931200125210024862004909400928180124488024980804924100924120124114024806804942080922410124442024a02404901480922030124016024a402049, 0x40c011260402244880448890089016011260202249040449048089045011201a0225082044890408911081128090224052044880c08900581129008225081044a04208902241120148224900844860108909021124044224048844840308900261120c022241044448048889, 0x582129008425081084a04210902242120148424900884860110909022124044424201884801310906012120412424042484810290900852120806426c00044e400089a4001131800227080044c90008986001132200226240044e040089a080112908022431004484a0089, 0x408441218048242019048300a09b0002139000426900084c600109c2002132400426180084c88010989002138100426820084a4201090c4021212804250300849810109122021202c0424c040849208109209021208a0424034084a10410912082122210425012084880c109, 0x101806200b00c5201018a102031408406204480c402901892010310c0206212040c480881880910310806062004c0c41804188208831009106204120c4042418800c8310205062010a0c4100c18808183100070639000826300104e10020986004121880825201104a102209, 0x850a20806144040c288003851b00006348000c6480018c300031910006312000c7020018d040031484006218800c4250018a060031302006224400c44480189050031016006201c00c4c040189208031209006208a00c4034018a104031120806222100c501201880a4031, 0x1600a201c0144c04028920805120900a208a0144034028a10405112080a2221014501202880a405110180a200b0145081028a04205102240a20148144900828860105109020a24044144048828840305100260a20c02144104428804885102090a202121440064288102851, 0x4204122810824408904880520912402122180424424084890110910122122100c24400984883008910411122012224408244880848910019122040a24402144882018910103122000e246c00028c880051c0800a34100144250028a06005130200a224401444480289050051, 0x4032220206444001c88d800091a4001232400246180048c88009189001234100245210048862009109401228180244c08048891009111201224140244058048807009130101224820244824048822809100d01228410244482048888409140481220290244406048802c091, 0xe022260204449040889048111045022201a0445082088890411111082228090444052088880c11100582229008445081088a042111022422201484443008888481111202222202444442018888013111060122208224440244888104911010922200324440814888042911, 0x411142012228408245080848a10019142040a28402145082018a10103142000e2842502088890411016082201c1044048a08800cc11b0002234800446480088c30011191002231200447020088d0401110c40222128044503008898101111220222224044482808880b0111, 0x40c0142604028448805088900a120a014202c028403805098080a12410142412028411405080680a142081422410284442050a0240a101481422030284016050a4020a14204142810828408905080520a12402142180428424085090110a10122142100c28400985083008a1, 0xd08420149084808a108048c21a0804426040884828110807022130104424820884824110822822100d044200b08849009108013221041144204128840065108042a210403442000e886c00050e4000a1a4001438400286480050c3000a19100143410028431005084a00a1, 0x73024820904016120901124101224820822904082520800ca41b00028312005042500a09808141241028241205040520a0880c141005828290085050810a0a042141002628208225040424a0800c9410205282010a504100ca0808194100072824141084c042109048421, 0x241030241206041140c08068181120830222106050120c080a4181101830200b06052010c0a102181408430204486040290c092011810c0230212046048088c080911810806302004c6041804c08208981009130204126040424c0800c9810205302010a604100cc08081981, 0x22072000c0e410041c8100839010107201020e400441c8004839000507200060e4900b0086016012022c020245804009b00d800181a40030318006064800c0c300181910030312006070200c0d040181094030260406044880c0889018120a030202c06040380c09808181, 0x408007241000e501001c8420039044007202800e480801c8810039022007202400e402801c8030039201007220200e410401c8048039005007280100e440201c8104039010807200900e400601ca002039080407204080e402101c8012039200207210040e410081c8081039, 0x40040b2100816408102c804205900240b2400416420082c820105901020b2000c16408042c800885900090b2000a164000c2ce000039a00007320000e4c0001cc400039480007308000e490001c8600039820007284000e448001c8300039810007222000e424001cc040039, 0x5133800016680002cc80005930000b3100016520002cc2000590c000b2840016448002c830005911000b2120016502002c904005940400b2088016405002c806005910200b2402016440402c820805900900b200a016500202c880405902080b2021016401202c800c059, 0x440132028026403004c90100991020132044026402804c80300992010132202026410404c80480990050132801026440204c81040990108132009026400604ca0020990804132040826402104c80120992002132100426410084c80810990006132040226402044c8004899, 0x24232400446420088c82011190102232000c46410048c80809190081232001246400148ce000099a0001332000264c0004cc4000994800133080026490004c86000998200132840026448004c83000998100132220026424004cc0400994080132410026501004c8420099, 0x2400232180046608008ca10011912002320c0046604008c88801190900233010046502008c90401194040232088046405008c8060119202023200c046480408c88081190410232012046500208c88041190208232021046401208c800c1194004232100846408108c8042119, 0x201015220202a410405480480a9005015280102a440205480840a9004815200302a500105484020a9020415201082a480085484010a9040215202042a400185482008a9020115200222a400245480028a90003153800046680008cc8001193000233100046520008cc200119, 0xc004520c008a50011148102229000645208028a4001514e0000a9a00015320002a4c00054c4000a9480015308002a490005486000a9820015284002a448005483000a9810015222002a4240054c0400a9408015241002a501005484200a9044015202802a403005488100a9, 0x60049204089240211248003249300029310005252000a4c2001490c0029284005244800a48300149810029222005242400a4c040149084029202805244040a48208149005029220105240420a4a002149080429201085240090a49001149080229208045240408a49200229, 0x110031212006260200c4a040189404031210806241100c480a0189006031240206244040c48208189400831220106240820c48084189004831200306250010c48402189020431201086240090c49001189080231208046240408c48011189000631208026240804c48002989, 0x10816200902c400605880420b1002416240042c410085880810b10022162000c2c410045881008b1010116201022c400445880048b1000516200062c70000c4d000189900031260006262000c4a400189840031248006243000c4c100189420031224006241800c4c080189, 0x102086202410c40282189008431101086200490c40406188008c31300016248002c448005883000b1110016241002c501005882200b1014016201802c480805888100b1022016202402c402805880300b1201016220202c410405880480b1005016280102c440205881040b1, 0x1132200126440014c8801245130002a20c005444400a8904015140402a208805444080a8805015100602a240205444040a8820815100902a200a05444020a8808415100482a200305440210a8801215100222a2000c5440804a8800895100092a2000a544000ca89010431, 0x60032222006441100c880a019100c032240406444080c88110191012032201406440180c89008191101032208206440240c88028191100832204106440420c88024191001832204086440090c89001191040232202046440088c88003191040132204026440404c88040991, 0x4002b204005640400ac804015900402b200405640040ac800415900042b200045640004acc0000b9400017240002e440005c84000b9040017204002e404005c80400b9004017200402e400405c80040b9000417200042e400045c80116412020c420049884c000c88900191, 0x2080180010030101006010200c00040180800030080006000000c7e77026fcfc02fe3f805c000199400033240006644000cc8400199040033204006640400cc8040199004033200406640040cc8004199000433200046640004ccc00015940002b240005644000ac8400159, 0x805808080b0081016020002c020005800000b000300e010401c0008038080807008100e010001c0000038001805010200a00040140404028040805000100a020001402000280000050006006010a00c00140180820030084006000800c040c0180418030003006020400c, 0x24005800800b010f016021c02c003805808680b008d016021802c023005800600b010b016011602c042805804500b0109016011202c002405808400b0088016001002c041c05804380b0106016010c02c001805808280b0085016020802c021005800200b0083016010402c, 0x21806800300d010501a010a034041006804200d000401a0206034020c06800180d010201a0104034000806808080d008101a0002034040006804000d000001a003402c026405804c00b0117016012e02c045805808a80b0095016002a02c045005804980b0092016012202c, 0x45406804a00d011301a0126034044806804900d011101a0120034004006808780d008f01a001e034043806804700d000e01a021a034023406800680d010c01a0118034003006808580d008b01a0214034022806808480d008901a0210034022006808380d008701a020c034, 0x22807808480f008901e021003c002007808380f008701e000e03c041807804300f000601e020a03c021407800280f008401e010603c000c07808100f008201e000403c040407804080f000101e020003c020007800c80d011801a0130034006006808b80d009701a012c034, 0x41c0880438110106022010c04402140880028110084022010604404080880410110101022010204404000880400110000022002a03c025007804980f011201e012203c044007800800f010f01e021c03c023807808680f008d01e011803c042c07804580f000b01e021403c, 0x4200980440130107026010e04c04180980430130105026000a04c04100980420130004026020604c020c0980018130082026020204c02040980008130100026010004c0040088047811010e022011a0440430088006011008b0220214044022808804481101080220110044, 0x2040a8000815010002a010005400000a800d0130099026013004c025c09804b0130115026012804c044c0980890130091026022004c0040098047813000f026021c04c0238098007013010d026011a04c0034098086013008c026001804c042c0980450130109026011204c, 0x4440a8088015001002a011e054003c0a8087015008e02a001c05404340a8046815000d02a021805402300a8006015010b02a011605404280a8044815010802a0110054021c0a8083015008602a020a05402140a8002815008402a010605404080a8041015000202a0202054, 0x8017010f02e011e05c003c0b8047017008d02e021805c042c0b8045017008902e021005c041c0b8043017008502e000a05c02100b8081817000302e020405c00080b8040817010002e010005c00000b800c015011702a012c05402540a804a015011302a0224054]


namespace CheckpointCase_c93_n12
private def coreWords_0 : List Nat := [0x7402c0043, 0x7c02c0043, 0x640340043, 0x6c0340043, 0x7c0340043, 0x740640043, 0x7406c0043, 0x3c01c00c3, 0x7c01c00c3, 0x4c02400c3, 0x7402400c3, 0x7c02400c3, 0x4c03400c3, 0x6403400c3, 0x4c03c00c3, 0x6403c00c3, 0x7406400c3, 0x5401c0143, 0x6c01c0143, 0x7c01c0143, 0x440240143, 0x7c0240143, 0x640340143, 0x6c0340143, 0x540440143, 0x6c0440143, 0x640540143, 0x5402c01c3, 0x5403c01c3, 0x7c02c0243, 0x4c0440243, 0x6c04c0343, 0x4c04403c3, 0x5404403c3, 0x6405403c3, 0x6c04c0443, 0x7406c0443, 0x740640543, 0xdc0ac0843, 0xf40ac0843, 0xfc0ac0843, 0xe40b40843, 0xec0b40843, 0xfc0b40843, 0xe40dc0843, 0xec0dc0843, 0xf40e40843, 0xf40ec0843, 0xbc09c08c3, 0xfc09c08c3, 0xcc0a408c3, 0xf40a408c3, 0xfc0a408c3, 0xcc0b408c3, 0xe40b408c3, 0xfc0b408c3, 0xcc0bc08c3, 0xe40bc08c3, 0xf40e408c3, 0xd409c0943, 0xec09c0943, 0xfc09c0943, 0xc40a40943, 0xfc0a40943, 0xe40b40943, 0xec0b40943, 0xfc0b40943, 0xd40c40943, 0xec0c40943, 0xe40d40943, 0xd40ac09c3, 0xdc0ac09c3, 0xfc0ac09c3, 0xd40bc09c3, 0xdc0bc09c3, 0xec0dc09c3, 0xdc0ac0a43, 0xf40ac0a43, 0xfc0ac0a43, 0xcc0c40a43, 0xf40c40a43, 0xdc0cc0a43, 0xf40d40ac3, 0xec0cc0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xdc0cc0bc3, 0xe40d40bc3, 0xe40dc0bc3, 0xec0cc0c43, 0xf40d40c43, 0xf40ec0c43, 0xec0dc0cc3, 0xf40e40d43, 0x15c12c1043, 0x17412c1043, 0x17c12c1043, 0x1641341043, 0x16c1341043, 0x17c1341043, 0x16415c1043, 0x16c15c1043, 0x1741641043, 0x17416c1043, 0x13c11c10c3, 0x17c11c10c3, 0x14c12410c3, 0x17412410c3, 0x17c12410c3, 0x14c13410c3, 0x16413410c3, 0x17c13410c3, 0x14c13c10c3, 0x16413c10c3, 0x17416410c3, 0x15411c1143, 0x16c11c1143, 0x17c11c1143, 0x1441241143, 0x17c1241143]
private def coreWords_1 : List Nat := [0x1641341143, 0x16c1341143, 0x17c1341143, 0x1541441143, 0x16c1441143, 0x1641541143, 0x15412c11c3, 0x15c12c11c3, 0x17c12c11c3, 0x15413c11c3, 0x15c13c11c3, 0x16c15c11c3, 0x15c12c1243, 0x17412c1243, 0x17c12c1243, 0x14c1441243, 0x1741441243, 0x15c14c1243, 0x17415412c3, 0x16c14c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x16415413c3, 0x16415c13c3, 0x16c14c1443, 0x1741541443, 0x17416c1443, 0x16c15c14c3, 0x1741641543, 0x1dc1ac1843, 0x1f41ac1843, 0x1fc1ac1843, 0x1e41b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1e41dc1843, 0x1ec1dc1843, 0x1f41e41843, 0x1f41ec1843, 0x1fc19c18c3, 0x1cc1a418c3, 0x1f41a418c3, 0x1fc1a418c3, 0x1e41b418c3, 0x1fc1b418c3, 0x1cc1bc18c3, 0x1e41bc18c3, 0x1f41e418c3, 0x1d419c1943, 0x1ec19c1943, 0x1fc19c1943, 0x1c41a41943, 0x1fc1a41943, 0x1e41b41943, 0x1ec1b41943, 0x1fc1b41943, 0x1d41c41943, 0x1ec1c41943, 0x1e41d41943, 0x1d41ac19c3, 0x1dc1ac19c3, 0x1fc1ac19c3, 0x1d41bc19c3, 0x1dc1bc19c3, 0x1ec1dc19c3, 0x1dc1ac1a43, 0x1f41ac1a43, 0x1fc1ac1a43, 0x1cc1c41a43, 0x1f41c41a43, 0x1dc1cc1a43, 0x1f41d41ac3, 0x1ec1cc1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41bc3, 0x1e41dc1bc3, 0x1ec1cc1c43, 0x1f41d41c43, 0x1f41ec1c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x25c22c2043, 0x27422c2043, 0x27c22c2043, 0x2642342043, 0x26c2342043, 0x27c2342043, 0x26425c2043, 0x26c25c2043, 0x2742642043, 0x27426c2043, 0x23c21c20c3, 0x27c21c20c3, 0x24c22420c3, 0x27422420c3, 0x27c22420c3, 0x24c23420c3, 0x26423420c3, 0x27c23420c3, 0x24c23c20c3, 0x26423c20c3, 0x27426420c3, 0x25421c2143, 0x26c21c2143, 0x27c21c2143, 0x2442242143, 0x27c2242143, 0x2642342143, 0x26c2342143, 0x27c2342143, 0x2542442143, 0x26c2442143, 0x2642542143, 0x25422c21c3, 0x25c22c21c3, 0x27c22c21c3, 0x25423c21c3]
private def coreWords_2 : List Nat := [0x25c23c21c3, 0x26c25c21c3, 0x25c22c2243, 0x27422c2243, 0x27c22c2243, 0x24c2442243, 0x2742442243, 0x25c24c2243, 0x27425422c3, 0x26c24c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x26425423c3, 0x26425c23c3, 0x26c24c2443, 0x2742542443, 0x27426c2443, 0x26c25c24c3, 0x2742642543, 0x2dc2ac2843, 0x2f42ac2843, 0x2fc2ac2843, 0x2e42b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2e42dc2843, 0x2ec2dc2843, 0x2f42e42843, 0x2f42ec2843, 0x2bc29c28c3, 0x2fc29c28c3, 0x2cc2a428c3, 0x2f42a428c3, 0x2fc2a428c3, 0x2cc2b428c3, 0x2e42b428c3, 0x2fc2b428c3, 0x2cc2bc28c3, 0x2e42bc28c3, 0x2f42e428c3, 0x2d429c2943, 0x2ec29c2943, 0x2fc29c2943, 0x2c42a42943, 0x2fc2a42943, 0x2e42b42943, 0x2ec2b42943, 0x2fc2b42943, 0x2d42c42943, 0x2ec2c42943, 0x2e42d42943, 0x2d42ac29c3, 0x2dc2ac29c3, 0x2fc2ac29c3, 0x2d42bc29c3, 0x2dc2bc29c3, 0x2ec2dc29c3, 0x2dc2ac2a43, 0x2f42ac2a43, 0x2fc2ac2a43, 0x2cc2c42a43, 0x2f42c42a43, 0x2dc2cc2a43, 0x2f42d42ac3, 0x2ec2cc2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42bc3, 0x2e42dc2bc3, 0x2ec2cc2c43, 0x2f42d42c43, 0x2f42ec2c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x35c32c3043, 0x37c32c3043, 0x36c3343043, 0x37c3343043, 0x36435c3043, 0x37436c3043, 0x33c31c30c3, 0x37c31c30c3, 0x37432430c3, 0x37c32430c3, 0x37c33430c3, 0x34c33c30c3, 0x37c31c3143, 0x37c3243143, 0x37c3343143, 0x3643543143, 0x35c32c31c3, 0x37c32c31c3, 0x37432c3243, 0x37c32c3243, 0x34c3443243, 0x3743443243, 0x35c34c3243, 0x37435432c3, 0x36c34c3343, 0x35c34c33c3, 0x36435c33c3, 0x36c35c34c3, 0x3e43b43843, 0x3ec3b43843, 0x3e43b438c3, 0x3c43a43943, 0x3e43b43943, 0x3d43c43943, 0x3ec3c43943, 0x3d43ac39c3, 0x3dc3ac39c3, 0x3ac38402c0044, 0x3a438c02400c4, 0x3bc38c03c00c4, 0x3e438c06400c4, 0x3c43940440144, 0x3ac3a402c0244, 0x3c43a40440244]
private def coreWords_3 : List Nat := [0x3e43bc06403c4, 0x3ec3c406c0444, 0x3743040f40844, 0x34c30c0cc08c4, 0x37430c0f408c4, 0x35431c0d409c4, 0x3743240f40a44, 0x34c3340cc0b44, 0x34c33c0cc0bc4, 0x3743540f40d44, 0x37436c0f40ec4, 0x1b41841341044, 0x1dc18415c1044, 0x1f41841741044, 0x1fc18417c1044, 0x19c18c11c10c4, 0x1cc18c14c10c4, 0x1e418c16410c4, 0x1f418c17410c4, 0x1fc18c17c10c4, 0x19c19411c1144, 0x1b41941341144, 0x1d41941541144, 0x1e41941641144, 0x1ec19416c1144, 0x1fc19417c1144, 0x1bc19c13c11c4, 0x1d419c15411c4, 0x1dc19c15c11c4, 0x1ec19c16c11c4, 0x1fc19c17c11c4, 0x1c41a41441244, 0x1cc1a414c1244, 0x1dc1a415c1244, 0x1f41a41741244, 0x1fc1a417c1244, 0x1d41ac15412c4, 0x1dc1ac15c12c4, 0x1f41ac17412c4, 0x1fc1ac17c12c4, 0x1cc1b414c1344, 0x1e41b41641344, 0x1ec1b416c1344, 0x1fc1b417c1344, 0x1c41bc14413c4, 0x1cc1bc14c13c4, 0x1d41bc15413c4, 0x1dc1bc15c13c4, 0x1e41bc16413c4, 0x1cc1c414c1444, 0x1d41c41541444, 0x1ec1c416c1444, 0x1f41c41741444, 0x1dc1cc15c14c4, 0x1ec1cc16c14c4, 0x1e41d41641544, 0x1f41d41741544, 0x1e41dc16415c4, 0x1ec1dc16c15c4, 0x1f41e41741644, 0x1f41ec17416c4, 0x2b42841341044, 0x2dc28415c1044, 0x2e42841641044, 0x2ec28416c1044, 0x2f42841741044, 0x2fc28417c1044, 0x29c28c11c10c4, 0x2a428c12410c4, 0x2b428c13410c4, 0x2bc28c13c10c4, 0x2cc28c14c10c4, 0x2e428c16410c4, 0x2f428c17410c4, 0x2fc28c17c10c4, 0x29c29411c1144, 0x2a42941241144, 0x2b42941341144, 0x2c42941441144, 0x2d42941541144, 0x2e42941641144, 0x2ec29416c1144, 0x2fc29417c1144, 0x2ac29c12c11c4, 0x2bc29c13c11c4, 0x2d429c15411c4, 0x2dc29c15c11c4, 0x2ec29c16c11c4, 0x2fc29c17c11c4, 0x2ac2a412c1244, 0x2c42a41441244, 0x2cc2a414c1244, 0x2dc2a415c1244, 0x2f42a41741244, 0x2fc2a417c1244, 0x2d42ac15412c4, 0x2dc2ac15c12c4, 0x2f42ac17412c4, 0x2fc2ac17c12c4, 0x2cc2b414c1344, 0x2e42b41641344, 0x2ec2b416c1344, 0x2fc2b417c1344, 0x2c42bc14413c4, 0x2cc2bc14c13c4, 0x2d42bc15413c4, 0x2dc2bc15c13c4, 0x2e42bc16413c4, 0x2cc2c414c1444, 0x2d42c41541444, 0x2ec2c416c1444, 0x2f42c41741444, 0x2dc2cc15c14c4, 0x2ec2cc16c14c4, 0x2e42d41641544, 0x2f42d41741544, 0x2e42dc16415c4, 0x2ec2dc16c15c4, 0x2f42e41741644, 0x2f42ec17416c4]
private def coreWords_4 : List Nat := [0x25c2041dc1844, 0x2742041f41844, 0x27c2041fc1844, 0x21c20c19c18c4, 0x23c20c1bc18c4, 0x24c20c1cc18c4, 0x26420c1e418c4, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x21c21419c1944, 0x2242141a41944, 0x2342141b41944, 0x2442141c41944, 0x2542141d41944, 0x2642141e41944, 0x26c2141ec1944, 0x27c2141fc1944, 0x23c21c1bc19c4, 0x25421c1d419c4, 0x25c21c1dc19c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x24c2241cc1a44, 0x25c2241dc1a44, 0x2742241f41a44, 0x27c2241fc1a44, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x27422c1f41ac4, 0x27c22c1fc1ac4, 0x24c2341cc1b44, 0x2642341e41b44, 0x26c2341ec1b44, 0x27c2341fc1b44, 0x24423c1c41bc4, 0x24c23c1cc1bc4, 0x25423c1d41bc4, 0x25c23c1dc1bc4, 0x26423c1e41bc4, 0x24c2441cc1c44, 0x2542441d41c44, 0x26c2441ec1c44, 0x2742441f41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26425c1e41dc4, 0x26c25c1ec1dc4, 0x2742641f41e44, 0x27426c1f41ec4, 0x37c30427c2044, 0x37c31427c2144, 0x3743242742244, 0x37c32427c2244, 0x34c33424c2344, 0x37c33427c2344, 0x3e43942642144, 0x3e43dc26425c4, 0x37c3142fc2944, 0x37c3242fc2a44, 0x37c3342fc2b44, 0x35c34c2dc2cc4, 0x900880800100080006, 0xc00880800400080006, 0xd00880800500080006, 0xb80900800380100006, 0xc80900800480100006, 0xa00980800200180006, 0xc00980800400180006, 0xc80980800480180006, 0xb80a00800380200006, 0xd00a00800500200006, 0xd00c80800500480006, 0xa80900880280100086, 0xd80900880100085, 0xc00a80880400280086, 0xe80a80880680280086, 0xd80c00880400085, 0xd80d00880500085, 0xe80d00880680500086, 0xb80a80900380280106, 0xc80a80900480280106, 0xf00b80900700380106, 0xf00c80900700480106, 0xf00d80900700105, 0xb00a00980300200186, 0xe00a00980600200186, 0xc00b00980400300186, 0xf00b00980700300186, 0xe00c00980600400186, 0xe00c80980600480186, 0xf00c80980700480186, 0xb80b00a00380300206, 0xd00b00a00500300206, 0xe80b80a00680380206, 0xe80d00a00680500206, 0xe80e00a00680600206, 0xb80b00a80380300286, 0xc00b00a80400300286, 0xe80b80a80680380286, 0xe00c00a80600400286, 0xe00c80a80600480286, 0xe80e00a80680600286, 0xf00b80b00700380306, 0xd80c00b00400305, 0xd80d00b00500305, 0xf00d80b00700305, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80d80c00780405, 0xf80e00c00780600406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80d80d00780505, 0xf80e80d00780680506, 0xf80f00d80780705, 0xf80e80e00780680606, 0x1101081000100080006]
private def coreWords_5 : List Nat := [0x1401081000400080006, 0x1501081000500080006, 0x1381101000380100006, 0x1481101000480100006, 0x1201181000200180006, 0x1401181000400180006, 0x1481181000480180006, 0x1381201000380200006, 0x1501201000500200006, 0x1501481000500480006, 0x1281101080280100086, 0x1581101080100085, 0x1401281080400280086, 0x1681281080680280086, 0x1581401080400085, 0x1581501080500085, 0x1681501080680500086, 0x1381281100380280106, 0x1481281100480280106, 0x1701381100700380106, 0x1701481100700480106, 0x1701581100700105, 0x1301201180300200186, 0x1601201180600200186, 0x1401301180400300186, 0x1701301180700300186, 0x1601401180600400186, 0x1601481180600480186, 0x1701481180700480186, 0x1381301200380300206, 0x1501301200500300206, 0x1681381200680380206, 0x1681501200680500206, 0x1681601200680600206, 0x1381301280380300286, 0x1601401280600400286, 0x1601481280600480286, 0x1681601280680600286, 0x1701381300700380306, 0x1581401300400305, 0x1581501300500305, 0x1701581300700305, 0x1781681380780680386, 0x1781701380780700386, 0x1781581400780405, 0x1781601400780600406, 0x1781501480780500486, 0x1781601480780600486, 0x1781701480780700486, 0x1781581500780505, 0x1781681500780680506, 0x1781701580780705, 0x1781681600780680606, 0x1901881800100080006, 0x1d01881800500080006, 0x1b81901800380100006, 0x1c81901800480100006, 0x1a01981800200180006, 0x1c01981800400180006, 0x1c81981800480180006, 0x1b81a01800380200006, 0x1d01a01800500200006, 0x1d01c81800500480006, 0x1a81901880280100086, 0x1d81901880100085, 0x1d81c01880400085, 0x1d81d01880500085, 0x1e81d01880680500086, 0x1b81a81900380280106, 0x1c81a81900480280106, 0x1f01b81900700380106, 0x1f01c81900700480106, 0x1f01d81900700105, 0x1b01a01980300200186, 0x1e01a01980600200186, 0x1c01b01980400300186, 0x1f01b01980700300186, 0x1e01c01980600400186, 0x1e01c81980600480186, 0x1f01c81980700480186, 0x1b81b01a00380300206, 0x1d01b01a00500300206, 0x1e81b81a00680380206, 0x1e81d01a00680500206, 0x1e81e01a00680600206, 0x1e01c81a80600480286, 0x1f01b81b00700380306, 0x1d81c01b00400305, 0x1d81d01b00500305, 0x1f01d81b00700305, 0x1f81d81c00780405, 0x1f81e01c00780600406, 0x1f81d01c80780500486, 0x1f81d81d00780505, 0x1f81e81d00780680506, 0x1f81f01d80780705, 0x1f81e81e00780680606, 0x2102082000100080006, 0x2502082000500080006, 0x2382102000380100006, 0x2482102000480100006, 0x2202182000200180006, 0x2402182000400180006, 0x2482182000480180006, 0x2382202000380200006, 0x2502202000500200006, 0x2502482000500480006, 0x2282102080280100086, 0x2582102080100085, 0x2402282080400280086, 0x2682282080680280086, 0x2582402080400085, 0x2582502080500085, 0x2682502080680500086, 0x2382282100380280106, 0x2482282100480280106, 0x2702382100700380106, 0x2702482100700480106, 0x2702582100700105, 0x2302202180300200186]
private def coreWords_6 : List Nat := [0x2602202180600200186, 0x2402302180400300186, 0x2702302180700300186, 0x2602402180600400186, 0x2602482180600480186, 0x2702482180700480186, 0x2382302200380300206, 0x2502302200500300206, 0x2682382200680380206, 0x2682502200680500206, 0x2682602200680600206, 0x2402302280400300286, 0x2602402280600400286, 0x2602482280600480286, 0x2682602280680600286, 0x2702382300700380306, 0x2582402300400305, 0x2582502300500305, 0x2702582300700305, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780405, 0x2782602400780600406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780505, 0x2782682500780680506, 0x2782702580780705, 0x2782682600780680606, 0x2d02882800500080006, 0x2b82902800380100006, 0x2c82902800480100006, 0x2c02982800400180006, 0x2c82982800480180006, 0x2d02c82800500480006, 0x2a82902880280100086, 0x2d82902880100085, 0x2e82a82880680280086, 0x2d82c02880400085, 0x2d82d02880500085, 0x2e82d02880680500086, 0x2b82a82900380280106, 0x2c82a82900480280106, 0x2f02b82900700380106, 0x2f02c82900700480106, 0x2f02d82900700105, 0x2b02a02980300200186, 0x2e02a02980600200186, 0x2f02b02980700300186, 0x2e02c02980600400186, 0x2e02c82980600480186, 0x2f02c82980700480186, 0x2b82b02a00380300206, 0x2d02b02a00500300206, 0x2e82b82a00680380206, 0x2e82d02a00680500206, 0x2e82e02a00680600206, 0x2c02b02a80400300286, 0x2e02c82a80600480286, 0x2e82e02a80680600286, 0x2f02b82b00700380306, 0x2d82c02b00400305, 0x2d82d02b00500305, 0x2f02d82b00700305, 0x2f82e82b80780680386, 0x2f82f02b80780700386, 0x2f82d82c00780405, 0x2f82e02c00780600406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82f02c80780700486, 0x2f82d82d00780505, 0x2f82e82d00780680506, 0x2f82f02d80780705, 0x2f82e82e00780680606, 0x3503483000500480006, 0x3583103080100085, 0x3583503080500085, 0x3703383100700380106, 0x3703483100700480106, 0x3703583100700105, 0x3583503300500305, 0x3783503480780500486, 0x3783703480780700486, 0x3783583500780505, 0x3783703580780705, 0x1101081000900880806, 0x1401081000c00880806, 0x1501081000d00880806, 0x1381101000b80900806, 0x1481101000c80900806, 0x1201181000a00980806, 0x1401181000c00980806, 0x1481181000c80980806, 0x1381201000b80a00806, 0x1501201000d00a00806, 0x1501481000d00c80806, 0x1281101080a80900886, 0x1581101080d80900886, 0x1401281080c00a80886, 0x1681281080e80a80886, 0x1581401080d80c00886, 0x1581501080d80d00886, 0x1681501080e80d00886, 0x1381281100b80a80906, 0x1481281100c80a80906, 0x1701381100f00b80906, 0x1701481100f00c80906, 0x1701581100f00d80906, 0x1301201180b00a00986, 0x1601201180e00a00986, 0x1401301180c00b00986, 0x1701301180f00b00986, 0x1601401180e00c00986, 0x1601481180e00c80986, 0x1701481180f00c80986, 0x1381301200b80b00a06, 0x1501301200d00b00a06, 0x1681381200e80b80a06]
private def coreWords_7 : List Nat := [0x1681501200e80d00a06, 0x1681601200e80e00a06, 0x1381301280b80b00a86, 0x1401301280c00b00a86, 0x1681381280e80b80a86, 0x1601401280e00c00a86, 0x1601481280e00c80a86, 0x1681601280e80e00a86, 0x1701381300f00b80b06, 0x1581401300d80c00b06, 0x1581501300d80d00b06, 0x1701581300f00d80b06, 0x1781681380f80e80b86, 0x1781701380f80f00b86, 0x1781581400f80d80c06, 0x1781601400f80e00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781681500f80e80d06, 0x1781681600f80e80e06, 0x1901881800900880806, 0x1c01881800c00880806, 0x1d01881800d00880806, 0x1b81901800b80900806, 0x1c81901800c80900806, 0x1a01981800a00980806, 0x1c01981800c00980806, 0x1c81981800c80980806, 0x1b81a01800b80a00806, 0x1d01a01800d00a00806, 0x1d01c81800d00c80806, 0x1a81901880a80900886, 0x1d81901880d80900886, 0x1c01a81880c00a80886, 0x1e81a81880e80a80886, 0x1d81c01880d80c00886, 0x1d81d01880d80d00886, 0x1e81d01880e80d00886, 0x1b81a81900b80a80906, 0x1c81a81900c80a80906, 0x1f01b81900f00b80906, 0x1f01c81900f00c80906, 0x1b01a01980b00a00986, 0x1e01a01980e00a00986, 0x1c01b01980c00b00986, 0x1f01b01980f00b00986, 0x1e01c01980e00c00986, 0x1e01c81980e00c80986, 0x1f01c81980f00c80986, 0x1b81b01a00b80b00a06, 0x1d01b01a00d00b00a06, 0x1e81b81a00e80b80a06, 0x1e81d01a00e80d00a06, 0x1e81e01a00e80e00a06, 0x1b81b01a80b80b00a86, 0x1c01b01a80c00b00a86, 0x1e81b81a80e80b80a86, 0x1e01c01a80e00c00a86, 0x1e01c81a80e00c80a86, 0x1e81e01a80e80e00a86, 0x1f01b81b00f00b80b06, 0x1d81c01b00d80c00b06, 0x1f81e81b80f80e80b86, 0x1f81f01b80f80f00b86, 0x1f81e01c00f80e00c06, 0x1f81e81e00f80e80e06, 0x2102082000900880806, 0x2402082000c00880806, 0x2502082000d00880806, 0x2382102000b80900806, 0x2482102000c80900806, 0x2202182000a00980806, 0x2402182000c00980806, 0x2482182000c80980806, 0x2382202000b80a00806, 0x2502202000d00a00806, 0x2502482000d00c80806, 0x2282102080a80900886, 0x2582102080d80900886, 0x2402282080c00a80886, 0x2682282080e80a80886, 0x2582402080d80c00886, 0x2582502080d80d00886, 0x2682502080e80d00886, 0x2382282100b80a80906, 0x2482282100c80a80906, 0x2702382100f00b80906, 0x2702482100f00c80906, 0x2302202180b00a00986, 0x2602202180e00a00986, 0x2402302180c00b00986, 0x2702302180f00b00986, 0x2602402180e00c00986, 0x2602482180e00c80986, 0x2702482180f00c80986, 0x2382302200b80b00a06, 0x2502302200d00b00a06, 0x2682382200e80b80a06, 0x2682502200e80d00a06, 0x2682602200e80e00a06, 0x2382302280b80b00a86, 0x2402302280c00b00a86, 0x2682382280e80b80a86, 0x2602402280e00c00a86, 0x2602482280e00c80a86, 0x2682602280e80e00a86, 0x2702382300f00b80b06, 0x2582402300d80c00b06, 0x2582502300d80d00b06, 0x2702582300f00d80b06, 0x2782682380f80e80b86, 0x2782582400f80d80c06, 0x2782602400f80e00c06, 0x2782502480f80d00c86, 0x2782602480f80e00c86, 0x2782682500f80e80d06, 0x2782682600f80e80e06, 0x2902882800900880806, 0x2c02882800c00880806, 0x2d02882800d00880806]
private def coreWords_8 : List Nat := [0x2b82902800b80900806, 0x2c82902800c80900806, 0x2a02982800a00980806, 0x2c02982800c00980806, 0x2c82982800c80980806, 0x2b82a02800b80a00806, 0x2d02a02800d00a00806, 0x2d02c82800d00c80806, 0x2a82902880a80900886, 0x2d82902880d80900886, 0x2c02a82880c00a80886, 0x2e82a82880e80a80886, 0x2d82c02880d80c00886, 0x2d82d02880d80d00886, 0x2b82a82900b80a80906, 0x2c82a82900c80a80906, 0x2f02b82900f00b80906, 0x2f02c82900f00c80906, 0x2f02d82900f00d80906, 0x2b02a02980b00a00986, 0x2e02a02980e00a00986, 0x2c02b02980c00b00986, 0x2f02b02980f00b00986, 0x2e02c02980e00c00986, 0x2e02c82980e00c80986, 0x2f02c82980f00c80986, 0x2b82b02a00b80b00a06, 0x2d02b02a00d00b00a06, 0x2e82b82a00e80b80a06, 0x2e82d02a00e80d00a06, 0x2e82e02a00e80e00a06, 0x2b82b02a80b80b00a86, 0x2c02b02a80c00b00a86, 0x2e82b82a80e80b80a86, 0x2e02c02a80e00c00a86, 0x2e02c82a80e00c80a86, 0x2e82e02a80e80e00a86, 0x2f02b82b00f00b80b06, 0x2d82c02b00d80c00b06, 0x2d82d02b00d80d00b06, 0x2f82e82b80f80e80b86, 0x2f82f02b80f80f00b86, 0x2f82d82c00f80d80c06, 0x2f82e02c00f80e00c06, 0x2f82d02c80f80d00c86, 0x2f82e02c80f80e00c86, 0x2f82e82d00f80e80d06, 0x2f82e82e00f80e80e06, 0x3a03983800a00980806, 0x3c03a83880c00a80886, 0x3b83b03a80b80b00a86, 0x3c03b03a80c00b00a86, 0x3e03c03a80e00c00a86, 0x3d83c03b00d80c00b06, 0x2102082001101081006, 0x2402082001401081006, 0x2502082001501081006, 0x2382102001381101006, 0x2482102001481101006, 0x2202182001201181006, 0x2402182001401181006, 0x2482182001481181006, 0x2382202001381201006, 0x2502202001501201006, 0x2502482001501481006, 0x2282102081281101086, 0x2582102081581101086, 0x2402282081401281086, 0x2682282081681281086, 0x2582402081581401086, 0x2582502081581501086, 0x2682502081681501086, 0x2382282101381281106, 0x2482282101481281106, 0x2702382101701381106, 0x2702482101701481106, 0x2702582101701581106, 0x2302202181301201186, 0x2602202181601201186, 0x2402302181401301186, 0x2702302181701301186, 0x2602402181601401186, 0x2602482181601481186, 0x2702482181701481186, 0x2382302201381301206, 0x2502302201501301206, 0x2682382201681381206, 0x2682502201681501206, 0x2682602201681601206, 0x2382302281381301286, 0x2402302281401301286, 0x2682382281681381286, 0x2602402281601401286, 0x2602482281601481286, 0x2682602281681601286, 0x2702382301701381306, 0x2582402301581401306, 0x2582502301581501306, 0x2782682381781681386, 0x2782602401781601406, 0x2782502481781501486, 0x2782602481781601486, 0x2782702481781701486, 0x2782682501781681506, 0x2782702581781701586, 0x2782682601781681606, 0x3103083001101081006, 0x3503083001501081006, 0x3383103001381101006, 0x3203183001201181006, 0x3483183001481181006, 0x3503203001501201006, 0x3283103081281101086, 0x3683503081681501086, 0x3303203181301201186, 0x3383303201381301206, 0x3503303201501301206, 0x3683383201681381206, 0x3683503201681501206, 0x3683603201681601206]
private def coreWords_9 : List Nat := [0x3383303281381301286, 0x3683383281681381286, 0x3683603281681601286, 0x3783683381781681386, 0x3b83a03801381201006, 0x3e83a83881681281086, 0x3b83a83901381281106, 0x3b83b03a01381301206, 0x3e83b83a01681381206, 0x3e83e03a01681601206, 0x3e83b83a81681381286, 0x2902882801901881806, 0x2c02882801c01881806, 0x2d02882801d01881806, 0x2b82902801b81901806, 0x2c82902801c81901806, 0x2a02982801a01981806, 0x2c02982801c01981806, 0x2d02a02801d01a01806, 0x2a82902881a81901886, 0x2f02b82901f01b81906, 0x2f02c82901f01c81906, 0x2f02d82901f01d81906, 0x2b02a02981b01a01986, 0x2e02a02981e01a01986, 0x2c02b02981c01b01986, 0x2e82b82a01e81b81a06, 0x2e82d02a01e81d01a06, 0x2e82e02a01e81e01a06, 0x2d82c02b01d81c01b06, 0x2f82d82c01f81d81c06, 0x2f82e82e01f81e81e06, 0x3203183001a01981806, 0x3483183001c81981806, 0x3503203001d01a01806, 0x3403283081c01a81886, 0x3683283081e81a81886, 0x3303203181b01a01986, 0x3683503201e81d01a06, 0x2902882802102082006, 0x2c02882802402082006, 0x2d02882802502082006, 0x2b82902802382102006, 0x2c82902802482102006, 0x2a02982802202182006, 0x2c02982802402182006, 0x2c82982802482182006, 0x2b82a02802382202006, 0x2d02a02802502202006, 0x2d02c82802502482006, 0x2a82902882282102086, 0x2d82902882582102086, 0x2c02a82882402282086, 0x2e82a82882682282086, 0x2d82c02882582402086, 0x2d82d02882582502086, 0x2e82d02882682502086, 0x2b82a82902382282106, 0x2c82a82902482282106, 0x2f02b82902702382106, 0x2f02c82902702482106, 0x2f02d82902702582106, 0x2b02a02982302202186, 0x2e02a02982602202186, 0x2c02b02982402302186, 0x2f02b02982702302186, 0x2e02c02982602402186, 0x2e02c82982602482186, 0x2b82b02a02382302206, 0x2d02b02a02502302206, 0x2e82b82a02682382206, 0x2e82d02a02682502206, 0x2e82e02a02682602206, 0x2b82b02a82382302286, 0x2c02b02a82402302286, 0x2e82b82a82682382286, 0x2e02c02a82602402286, 0x2e02c82a82602482286, 0x2e82e02a82682602286, 0x2d82c02b02582402306, 0x2f82e82b82782682386, 0x2f82f02b82782702386, 0x2f82d82c02782582406, 0x2f82e02c02782602406, 0x2f82d02c82782502486, 0x2f82e02c82782602486, 0x2f82d82d02782582506, 0x2f82e82d02782682506, 0x2f82e82e02782682606, 0x3a83903883283103086, 0x3c03a83883403283086, 0x3e83a83883683283086, 0x3d83d03883583503086, 0x3e83d03883683503086, 0x1081000880800080006, 0x1101000900800100006, 0x1181000980800180006, 0x1201000a00800200006, 0x1381000b80800380006, 0x1401000c00800400006, 0x1481000c80800480006, 0x1501000d00800500006, 0x1101080900880100086, 0x1281080a80880280086, 0x1401080c00880400086, 0x1501080d00880500086, 0x1581080d80880085, 0x1681080e80880680086, 0x1281100a80900280106, 0x1381100b80900380106, 0x1481100c80900480106, 0x1581100d80900105, 0x1701100f00900700106, 0x1201180a00980200186, 0x1301180b00980300186, 0x1401180c00980400186, 0x1481180c80980480186, 0x1601180e00980600186, 0x1701180f00980700186, 0x1301200b00a00300206]
private def coreWords_10 : List Nat := [0x1381200b80a00380206, 0x1501200d00a00500206, 0x1601200e00a00600206, 0x1681200e80a00680206, 0x1301280b00a80300286, 0x1381280b80a80380286, 0x1401280c00a80400286, 0x1481280c80a80480286, 0x1601280e00a80600286, 0x1681280e80a80680286, 0x1401300c00b00400306, 0x1501300d00b00500306, 0x1581300d80b00305, 0x1701300f00b00700306, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1581400d80c00405, 0x1601400e00c00600406, 0x1781400f80c00780406, 0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1581500d80d00505, 0x1681500e80d00680506, 0x1781500f80d00780506, 0x1701580f00d80705, 0x1781580f80d80785, 0x1681600e80e00680606, 0x1781600f80e00780606, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x1881800880800080006, 0x1901800900800100006, 0x1981800980800180006, 0x1a01800a00800200006, 0x1c81800c80800480006, 0x1901880900880100086, 0x1c01880c00880400086, 0x1d01880d00880500086, 0x1d81880d80880085, 0x1e81880e80880680086, 0x1a81900a80900280106, 0x1b81900b80900380106, 0x1c81900c80900480106, 0x1d81900d80900105, 0x1f01900f00900700106, 0x1a01980a00980200186, 0x1b01980b00980300186, 0x1c01980c00980400186, 0x1c81980c80980480186, 0x1e01980e00980600186, 0x1f01980f00980700186, 0x1b01a00b00a00300206, 0x1b81a00b80a00380206, 0x1d01a00d00a00500206, 0x1e01a00e00a00600206, 0x1e81a00e80a00680206, 0x1e01a80e00a80600286, 0x1b81b00b80b00380306, 0x1c01b00c00b00400306, 0x1d01b00d00b00500306, 0x1f01b00f00b00700306, 0x1e81b80e80b80680386, 0x1f01b80f00b80700386, 0x1d81c00d80c00405, 0x1e01c00e00c00600406, 0x1d01c80d00c80500486, 0x1e01c80e00c80600486, 0x1f01c80f00c80700486, 0x1d81d00d80d00505, 0x1f81d00f80d00780506, 0x1f01d80f00d80705, 0x1f81d80f80d80785, 0x1e81e00e80e00680606, 0x1f81e00f80e00780606, 0x1f81e80f80e80780686, 0x1f81f00f80f00780706, 0x2102000900800100006, 0x2182000980800180006, 0x2382000b80800380006, 0x2482000c80800480006, 0x2102080900880100086, 0x2402080c00880400086, 0x2502080d00880500086, 0x2582080d80880085, 0x2682080e80880680086, 0x2282100a80900280106, 0x2382100b80900380106, 0x2482100c80900480106, 0x2582100d80900105, 0x2702100f00900700106, 0x2202180a00980200186, 0x2302180b00980300186, 0x2402180c00980400186, 0x2482180c80980480186, 0x2602180e00980600186, 0x2702180f00980700186, 0x2302200b00a00300206, 0x2382200b80a00380206, 0x2502200d00a00500206, 0x2602200e00a00600206, 0x2682200e80a00680206, 0x2302280b00a80300286, 0x2382280b80a80380286, 0x2482280c80a80480286, 0x2602280e00a80600286, 0x2682280e80a80680286, 0x2382300b80b00380306, 0x2402300c00b00400306, 0x2502300d00b00500306, 0x2582300d80b00305, 0x2702300f00b00700306, 0x2682380e80b80680386, 0x2702380f00b80700386, 0x2782380f80b80780386, 0x2582400d80c00405, 0x2602400e00c00600406, 0x2782400f80c00780406]
private def coreWords_11 : List Nat := [0x2502480d00c80500486, 0x2602480e00c80600486, 0x2702480f00c80700486, 0x2782480f80c80780486, 0x2582500d80d00505, 0x2682500e80d00680506, 0x2782500f80d00780506, 0x2702580f00d80705, 0x2782580f80d80785, 0x2682600e80e00680606, 0x2782600f80e00780606, 0x2782680f80e80780686, 0x2782700f80f00780706, 0x2902800900800100006, 0x2982800980800180006, 0x2b82800b80800380006, 0x2c02800c00800400006, 0x2d02800d00800500006, 0x2902880900880100086, 0x2c02880c00880400086, 0x2d02880d00880500086, 0x2d82880d80880085, 0x2e82880e80880680086, 0x2a82900a80900280106, 0x2b82900b80900380106, 0x2c82900c80900480106, 0x2d82900d80900105, 0x2f02900f00900700106, 0x2a02980a00980200186, 0x2b02980b00980300186, 0x2c02980c00980400186, 0x2c82980c80980480186, 0x2e02980e00980600186, 0x2f02980f00980700186, 0x2b82a00b80a00380206, 0x2d02a00d00a00500206, 0x2e02a00e00a00600206, 0x2e82a00e80a00680206, 0x2b02a80b00a80300286, 0x2e82a80e80a80680286, 0x2b82b00b80b00380306, 0x2c02b00c00b00400306, 0x2d02b00d00b00500306, 0x2f02b00f00b00700306, 0x2e82b80e80b80680386, 0x2f02b80f00b80700386, 0x2f82b80f80b80780386, 0x2d82c00d80c00405, 0x2e02c00e00c00600406, 0x2f82c00f80c00780406, 0x2d02c80d00c80500486, 0x2e02c80e00c80600486, 0x2f02c80f00c80700486, 0x2f82c80f80c80780486, 0x2d82d00d80d00505, 0x2e82d00e80d00680506, 0x2f82d00f80d00780506, 0x2f02d80f00d80705, 0x2f82d80f80d80785, 0x2e82e00e80e00680606, 0x2f82e00f80e00780606, 0x2f82e80f80e80780686, 0x2f82f00f80f00780706, 0x2082001081000080006, 0x2102001101000100006, 0x2182001181000180006, 0x2202001201000200006, 0x2482001481000480006, 0x2502001501000500006, 0x2102081101080100086, 0x2402081401080400086, 0x2502081501080500086, 0x2582081581080085, 0x2682081681080680086, 0x2382101381100380106, 0x2482101481100480106, 0x2582101581100105, 0x2702101701100700106, 0x2202181201180200186, 0x2302181301180300186, 0x2402181401180400186, 0x2602181601180600186, 0x2702181701180700186, 0x2302201301200300206, 0x2382201381200380206, 0x2502201501200500206, 0x2602201601200600206, 0x2682201681200680206, 0x2602281601280600286, 0x2382301381300380306, 0x2402301401300400306, 0x2502301501300500306, 0x2582301581300305, 0x2702301701300700306, 0x2682381681380680386, 0x2702381701380700386, 0x2782381781380780386, 0x2582401581400405, 0x2602401601400600406, 0x2782401781400780406, 0x2502481501480500486, 0x2602481601480600486, 0x2702481701480700486, 0x2782481781480780486, 0x2582501581500505, 0x2682501681500680506, 0x2782501781500780506, 0x2702581701580705, 0x2782581781580785, 0x2682601681600680606, 0x2782601781600780606, 0x2782681781680780686, 0x2782701781700780706, 0x3103001101000100006, 0x3503001501000500006, 0x3103081101080100086, 0x3483101481100480106, 0x3703101701100700106, 0x3503481501480500486, 0x3583501581500505]
private def coreWords_12 : List Nat := [0x3683501681500680506, 0x2c02881c01880400086, 0x2d02881d01880500086, 0x2d82881d81880085, 0x2e82881e81880680086, 0x2a82901a81900280106, 0x2b82901b81900380106, 0x2d82901d81900105, 0x2f02901f01900700106, 0x2c02981c01980400186, 0x2e02981e01980600186, 0x2b02a01b01a00300206, 0x2d02a01d01a00500206, 0x2e02a01e01a00600206, 0x2c02b01c01b00400306, 0x2d82b01d81b00305, 0x2f82b81f81b80780386, 0x2d82c01d81c00405, 0x2e02c01e01c00600406, 0x2f82c01f81c00780406, 0x2d02c81d01c80500486, 0x2e02c81e01c80600486, 0x2f02c81f01c80700486, 0x2d82d01d81d00505, 0x2f82d01f81d00780506, 0x2f02d81f01d80705, 0x2f82d81f81d80785, 0x2e82e01e81e00680606, 0x3103081901880100086, 0x3383101b81900380106, 0x3483101c81900480106, 0x3503481d01c80500486, 0x2902802102000100006, 0x2c82802482000480006, 0x2d02802502000500006, 0x2902882102080100086, 0x2a82882282080280086, 0x2c02882402080400086, 0x2d02882502080500086, 0x2d82882582080085, 0x2e82882682080680086, 0x2a82902282100280106, 0x2b82902382100380106, 0x2c82902482100480106, 0x2d82902582100105, 0x2f02902702100700106, 0x2a02982202180200186, 0x2b02982302180300186, 0x2c02982402180400186, 0x2c82982482180480186, 0x2e02982602180600186, 0x2f02982702180700186, 0x2d02a02502200500206, 0x2e02a02602200600206, 0x2e82a02682200680206, 0x2b02a82302280300286, 0x2c02b02402300400306, 0x2d02b02502300500306, 0x2d82b02582300305, 0x2f02b02702300700306, 0x2f02b82702380700386, 0x2f82b82782380780386, 0x2d82c02582400405, 0x2e02c02602400600406, 0x2f82c02782400780406, 0x2d02c82502480500486, 0x2e02c82602480600486, 0x2f02c82702480700486, 0x2f82c82782480780486, 0x2d82d02582500505, 0x2e82d02682500680506, 0x2f82d02782500780506, 0x2f02d82702580705, 0x2f82d82782580785, 0x2e82e02682600680606, 0x2f82e02782600780606, 0x2f82e82782680780686, 0x2f82f02782700780706, 0x2082001081000880806, 0x2102001101000900806, 0x2182001181000980806, 0x2202001201000a00806, 0x2382001381000b80806, 0x2402001401000c00806, 0x2482001481000c80806, 0x2502001501000d00806, 0x2102081101080900886, 0x2282081281080a80886, 0x2402081401080c00886, 0x2502081501080d00886, 0x2682081681080e80886, 0x2282101281100a80906, 0x2382101381100b80906, 0x2202181201180a00986, 0x2302181301180b00986, 0x2402181401180c00986, 0x2482181481180c80986, 0x2602181601180e00986, 0x2702181701180f00986, 0x2302201301200b00a06, 0x2382201381200b80a06, 0x2502201501200d00a06, 0x2602201601200e00a06, 0x2682201681200e80a06, 0x2302281301280b00a86, 0x2382281381280b80a86, 0x2402281401280c00a86, 0x2482281481280c80a86, 0x2602281601280e00a86, 0x2682281681280e80a86, 0x2382301381300b80b06, 0x2402301401300c00b06, 0x2502301501300d00b06, 0x2702301701300f00b06, 0x2682381681380e80b86, 0x2602401601400e00c06, 0x2502481501480d00c86, 0x2602481601480e00c86, 0x2682501681500e80d06, 0x2682601681600e80e06]
private def coreWords_13 : List Nat := [0x3a03801201000a00806, 0x3c03801401000c00806, 0x3a83901281100a80906, 0x3e03a01601200e00a06, 0x3e83a01681200e80a06, 0x3b83a81381280b80a86, 0x3c03a81401280c00a86, 0x3e03a81601280e00a86, 0x3e83a81681280e80a86, 0x2882801881800880806, 0x2902801901800900806, 0x2982801981800980806, 0x2a02801a01800a00806, 0x2c82801c81800c80806, 0x2902881901880900886, 0x2a82881a81880a80886, 0x2a82901a81900a80906, 0x2b82901b81900b80906, 0x2a02981a01980a00986, 0x2b02981b01980b00986, 0x2c02981c01980c00986, 0x2e02981e01980e00986, 0x2b02a01b01a00b00a06, 0x2b82a01b81a00b80a06, 0x2d02a01d01a00d00a06, 0x2e02a01e01a00e00a06, 0x2e82a01e81a00e80a06, 0x2b02a81b01a80b00a86, 0x2b82a81b81a80b80a86, 0x2e02a81e01a80e00a86, 0x2d02b01d01b00d00b06, 0x2f02b01f01b00f00b06, 0x2e82b81e81b80e80b86, 0x2e02c01e01c00e00c06, 0x2d02c81d01c80d00c86, 0x2e82e01e81e00e80e06, 0x3a83901a81900a80906, 0x2902802102000900806, 0x2982802182000980806, 0x2a02802202000a00806, 0x2b82802382000b80806, 0x2c02802402000c00806, 0x2c82802482000c80806, 0x2d02802502000d00806, 0x2902882102080900886, 0x2a82882282080a80886, 0x2c02882402080c00886, 0x2d02882502080d00886, 0x2e82882682080e80886, 0x2a82902282100a80906, 0x2c82902482100c80906, 0x2a02982202180a00986, 0x2b02982302180b00986, 0x2c02982402180c00986, 0x2c82982482180c80986, 0x2e02982602180e00986, 0x2b02a02302200b00a06, 0x2b82a02382200b80a06, 0x2d02a02502200d00a06, 0x2e02a02602200e00a06, 0x2e82a02682200e80a06, 0x2b02a82302280b00a86, 0x2b82a82382280b80a86, 0x2c02a82402280c00a86, 0x2c82a82482280c80a86, 0x2e02a82602280e00a86, 0x2e82a82682280e80a86, 0x2b82b02382300b80b06, 0x2c02b02402300c00b06, 0x2d02b02502300d00b06, 0x2e02c02602400e00c06, 0x2d02c82502480d00c86, 0x2e02c82602480e00c86, 0x2e82e02682600e80e06, 0x3a83903283101281106, 0x3e83a83683281681286, 0x3a83883283081a81886, 0x2001000800004, 0x2081080880084, 0x2101100900104, 0x2181180980184, 0x2201200a00204, 0x2281280a80284, 0x2301300b00304, 0x2381380b80384, 0x2401400c00404, 0x2481480c80484, 0x2501500d00504, 0x2581580d83, 0x2601600e00604, 0x2681680e80684, 0x2701700f00704, 0x2781780f80784, 0x2801800800004, 0x2881880880084, 0x2901900900104, 0x2981980980184, 0x2a01a00a00204, 0x2a81a80a80284, 0x2b01b00b00304, 0x2b81b80b80384, 0x2c01c00c00404, 0x2c81c80c80484, 0x2d01d00d00504, 0x2d81d80d83, 0x2e01e00e00604, 0x2e81e80e80684, 0x2f01f00f00704, 0x2f81f80f80784, 0x2802000800004, 0x2882080880084, 0x2902100900104, 0x2982180980184, 0x2a02200a00204, 0x2a82280a80284, 0x2b02300b00304, 0x2b82380b80384, 0x2c02400c00404, 0x2c82480c80484, 0x2d02500d00504]
private def coreWords_14 : List Nat := [0x2d82580d83, 0x2e02600e00604, 0x2e82680e80684, 0x2f02700f00704, 0x2f82780f80784, 0x78070068060038030028020018010008b, 0x70068060050048030028020018010008b, 0xf00e80e00d80d00c80b00a80a0090088080c, 0x17c1f82, 0x4001f81783, 0x1fc17c4003, 0x4041741f03, 0x4044081f01704, 0x4041f41744084, 0x40c16c1e83, 0x40c4101e81684, 0x40c1ec16c4104, 0x4141641e03, 0x4144181e01604, 0x4141e41644184, 0x41c15c1d83, 0x41c4201d81584, 0x41c1dc15c4204, 0x4241541d03, 0x4244281d01504, 0x42c14c1c83, 0x7c0f82, 0x5f80f80783, 0xfc07c5f83, 0x5fc0740f03, 0x5fc6000f00704, 0x5fc0f40746004, 0x60406c0e83, 0x6040ec06c6084, 0x60c0640e03, 0x7c0f82, 0x7f00f80783, 0x7f47f80f00704, 0x7f40f40747f84, 0x7fc06c0e83, 0x7fc8000e80684, 0x8040640e03, 0x740682, 0xbe80700683, 0x7406cbe83, 0xbecbf00700684, 0xbec07406cbf04, 0xbf40642, 0xbf4bf80603, 0xbfcc000603, 0xc040540483, 0xc04c080500484, 0xc0405404cc084, 0xc0cc100500484, 0xc0c05404cc104, 0xc140340283, 0xc14c180300284, 0xc1403402cc184, 0xc1cc200300284, 0xc1c03402cc204, 0xc240240103, 0xc24c280200104, 0xc24024014c284, 0xc2c01c0083, 0xc2cc300180084, 0xc2c01c00cc304, 0xc34c380200104, 0xc34024014c384, 0xc3cc400180084, 0xc3c01c00cc404, 0xc440f40e83, 0xc44c480f00e84, 0xc440f40ecc484, 0xc4cc500f00e84, 0xc4c0f40ecc504, 0xc540e40d83, 0xc540e40dcc584, 0xc5c0e40dcc604, 0xc640d40c83, 0xc64c680d00c84, 0xc6cc700d00c84, 0xc74c780b00a84, 0xc7cc800b00a84, 0xc840a4094c884, 0xc8c09c0883, 0xc8cc900980884, 0xc8c09c08cc904, 0xc940a4094c984, 0xc9cca00980884, 0xc9c09c08cca04, 0xca4ca81701684, 0xcaccb01701684, 0xcb41641583, 0x7c0402, 0xee00780403, 0x7c044ee03, 0xee40740083, 0xee4ee80700084, 0xee407400cee84, 0xeec06c0183, 0xeecef00680184, 0xeec06c01cef04, 0xef40540303, 0xef4ef80500304, 0xef4054034ef84, 0xefc04c0283, 0xefcf000480284, 0xefc04c02cf004, 0xf04f080780404, 0xf0407c044f084, 0xf0c03c0003, 0xf0cf100380004, 0xf0c03c004f104, 0xf14f180500304, 0xf14054034f184, 0xf1cf200480284, 0xf1c04c02cf204, 0xf24f280680184, 0xf2406c01cf284, 0xf2cf300700084]
private def coreWords_15 : List Nat := [0xf2c07400cf304, 0xf34f380380004, 0xf3403c004f384, 0xf3c0fc0c03, 0xf3cf400f80c04, 0xf3c0fc0c4f404, 0xf440f40883, 0xf44f480f00884, 0xf440f408cf484, 0xf4c0ec0983, 0xf4cf500e80984, 0xf4c0ec09cf504, 0xf540d40b03, 0xf54f580d00b04, 0xf540d40b4f584, 0xf5c0cc0a83, 0xf5cf600c80a84, 0xf640fc0c4f684, 0xf6cf700b80804, 0xf6c0bc084f704, 0xf74f780d00b04, 0xf740d40b4f784, 0xf7cf800c80a84, 0xf840ec09cf884, 0xf8cf900f00884, 0xf94f980b80804, 0xf940bc084f984, 0xf9c17c1403, 0xf9cfa01781404, 0xf9c17c144fa04, 0xfa41741083, 0x11d80780403, 0x7c0451d83, 0x11dc0740183, 0x11dd1e00700184, 0x11dc07401d1e04, 0x11e406c0083, 0x11e51e80680084, 0x11e406c00d1e84, 0x11ec0642, 0x11ed1f00603, 0x11f51f80603, 0x11fc0540283, 0x11fd2000500284, 0x11fc05402d2004, 0x120404c0303, 0x12052080480304, 0x120404c0352084, 0x120c0440783, 0x120d2100780404, 0x120c07c0452104, 0x121403c0003, 0x121403c0052184, 0x121d2200480304, 0x121c04c0352204, 0x12252280500284, 0x122405402d2284, 0x122c0240103, 0x122d2300200104, 0x122c0240152304, 0x12352380700184, 0x123d2400200104, 0x123c0240152404, 0x12452480680084, 0x124406c00d2484, 0x124c03c0052504, 0x12540fc0c03, 0x12540fc0c52584, 0x125d2600f00984, 0x12640ec08d2684, 0x126d2700e00d84, 0x12752780e00d84, 0x127c0d40a83, 0x7c0382, 0x15d00780383, 0x7c03d5d03, 0x15d55d80700684, 0x15d407406d5d84, 0x15dd5e00700684, 0x15dc07406d5e04, 0x15e55e80600104, 0x15ed5f00203, 0x15f40540303, 0x15f55f80500304, 0x15fd6000480284, 0x15fc04c02d6004, 0x16056080400004, 0x16040440056084, 0x160d6100780384, 0x160c07c03d6104, 0x16156180500304, 0x161d6200480284, 0x161c04c02d6204, 0x16256280203, 0x162c01c0083, 0x162c01c00d6304, 0x16356380600104, 0x163c01c00d6404, 0x16456480400004, 0x164c0fc0b83, 0x19c80780383, 0x7c03d9c83, 0x19cc0640203, 0x19cd9d00600204, 0x19cc0640259d04, 0x19d59d80103, 0x19dc0540283, 0x19dd9e00500284, 0x19dc05402d9e04, 0x19e404c0303, 0x19e59e80480304, 0x19e404c0359e84, 0x19ec0440003, 0x19ec0440059f04, 0x19f59f80780384, 0x19f407c03d9f84, 0x19fda000480304, 0x19fc04c035a004, 0x1a05a080500284, 0x1a0405402da084]
private def coreWords_16 : List Nat := [0x1a0da100600204, 0x1a0c064025a104, 0x1a15a180103, 0x1a1c044005a204, 0x1a240fc0b83, 0x1a25a280f80b84, 0x1a240fc0bda284, 0x1a2c0e40a03, 0x1a2da300e00a04, 0x1a2c0e40a5a304, 0x1a340dc0903, 0x1a35a380d80904, 0x1a340dc095a384, 0x1a3c0d40a83, 0x1a3da400d00a84, 0x1a440cc0b03, 0x1a440cc0b5a484, 0x1a4da500c00804, 0x1a540fc0bda584, 0x1a5c0cc0b5a604, 0x1a65a680d00a84, 0x1a6c0e40a5a704, 0x1a75a780d80904, 0x1a7da800c00804, 0x1a85a881781384, 0x1a8da901601204, 0x1a9415c1103, 0x7c0002, 0x1cc00780003, 0x7c005cc03, 0x1cc40740183, 0x1cc5cc80700184, 0x1cc407401dcc84, 0x1ccc06c0083, 0x1ccdcd00680084, 0x1ccc06c00dcd04, 0x1cd5cd80600104, 0x1cddce00203, 0x1ce40440383, 0x1ce5ce80400384, 0x1ce404403dce84, 0x1cedcf00400384, 0x1cec04403dcf04, 0x1cf5cf80203, 0x1cfdd000700184, 0x1cfc07401dd004, 0x1d05d080600104, 0x1d0c06c00dd104, 0x1d15d180780004, 0x1d1407c005d184, 0x1d1c0fc0803, 0x1d1dd200f80804, 0x1d1c0fc085d204, 0x1d240f40983, 0x1d25d280f00984, 0x1d240f409dd284, 0x1d2c0ec0883, 0x1d2dd300e80884, 0x1d2c0ec08dd304, 0x1d340e40903, 0x1d35d380e00904, 0x1d3c0dc0a03, 0x1d3c0dc0a5d404, 0x1d440c40bdd484, 0x1d4c0c40bdd504, 0x1d540dc0a5d584, 0x1d5dd600f00984, 0x1d65d680e00904, 0x1d6dd700e80884, 0x1d740fc085d784, 0x1d7c17c1003, 0x7c0002, 0x1fb80780003, 0x7c005fb83, 0x1fbdfc00700084, 0x1fc406c0183, 0x1fc406c01dfc84, 0x1fcc0640203, 0x1fcc064025fd04, 0x1fd5fd80103, 0x1fdc0540483, 0x1fddfe00500484, 0x1fe5fe80500484, 0x1fec04403dff04, 0x1ff404403dff84, 0x1ffe0000300284, 0x20060080300284, 0x200c0640260104, 0x201406c01e0184, 0x201e0200103, 0x20260280700084, 0x202c0040783, 0x202e0300780004, 0x202c07c0060304, 0x20340fc0803]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 104403488 0 ps93 [(11, false)] 2015 c93_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 104403488 0 ps93 [(11, false)] 2015 c93_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x540140e00c0098501a, 0x640540f00b80900106025, 0x16412408c0840f00e0602a, 0xf80d809002040a1, 0xf80d8090050413c, 0x15c1241100e00c00a8090070048010a13d, 0x15c14c068038020513e, 0xf80d8090050010513f, 0x2fc2942302202185140, 0x2f80f80e00d80b80600387141, 0x5401c0780204142, 0x16c15c1140c00980806143, 0x17c15c1240bc1481100a80908144, 0xb40f80e00700680486145, 0x15c1681200680600380207146, 0x19d405404c0d80900880107147, 0x1141681200680600500207148, 0x15c1041200680600206149, 0x26423c0d8088008514a, 0x1fc1941a80c00b00a8068050020914b, 0x40417416c314c, 0x15c14c2f80f80d80c0050048814d, 0x2fc17c1600e00a0060020714e, 0x2fc17c1240a0020514f, 0x16c15c1480c80980806150, 0x2fc17c1580d80880086151, 0x17c1641341580d80900887152, 0x1fc19415412c0c00b00a8098068050020b153, 0x27c2242280a80900886154, 0x2f80f80e00d80c0098070068060038a155, 0x26c25c0c80980805156, 0x1c41941a00680500206157, 0x2fc2a40a80900885158, 0x740540780204159, 0x17c1680e80a0088068020008815a, 0x27c2241281100a8090615b, 0x27c2101281101000a8090080815c, 0x1fc1a00e80d80a0098088068020018008b15d, 0x15c1200e80a0098068020018815e, 0x11fc055200315f, 0x11dcee406d1e80700186160, 0x17c10c0300200185161, 0x5404c0440d80900880780208162, 0x6c05404c0780205163, 0x120406c04c3164, 0x1141781680f80e00680600508165, 0x17c16c1240d80900880807166, 0x27c2141301201185167, 0x1741540e00c00a85168, 0x17c1140300200185169, 0x4041741080e80e00d00c00a8088916a, 0x15c1101080a8090088080716b, 0x5404c0251e8078070060018816c, 0x64054078020416d, 0x6d1e8078070040018616e, 0x15c14c10c038030020616f, 0x6c05404c0040780600187170, 0x27c2241281101085171, 0x27c2140300200185172, 0x15c13c120060020018618c, 0x10c1781480780700600487213, 0x6c05404c0780700600187214, 0x15c1201000b80a00800600200189215, 0x11e406d1e83216, 0x15c13c0600480185217, 0x1dc1a81900480380280107218, 0x1741641141000d00880807219, 0x27c22c1201000a0080621a, 0x27c22c15c12c421b, 0x40416c15c118070048018721c, 0x17c170138070038030010721d, 0x17c134100090088080621e, 0x27404c01c1601481281181101000f00e80e00d00b80b00a80a00980780714244, 0x27c2402080c00a8088080725c, 0x27c2742042481601481287291, 0x8c0840740f00e05294, 0x17c1241040740e00a06295, 0x17416413410009008808072bd, 0x1741641240c40f00e80e00d00b00a80a0098078070e2ef, 0x2c829807006004801800072f2, 0x16c13c1241781581000f00e80e00b80b00a009809007807006112f3, 0x2742042281681601286305, 0xa408c084331c, 0x2742041781701580e80e00a8831d, 0xc408c0840f00e0531e, 0x12c1040840f00e0070631f, 0x840741781601480f00b80a08320, 0xc41681601481280e00a87321, 0x10c0741200e00b80a06322, 0x10c08c0841701580f00e00780709323, 0x741781580b80905324, 0x2742641501081005325, 0xc40841601200f00e00d00a0098070a326, 0x11c1301200d00b80b00a073eb, 0x2740142601501281201101000e80e00a80a009809007806806113f0, 0x6c0140f00b009807063f1, 0x1741541600e00c00a863f2, 0x2742600e80e00c00a006004083f3, 0x15c1240c41601000f00e00b80b00a80a009809007807006103f4, 0x840f80f00e007807063f5, 0x27426413c11c0240141981581481080f00e80e00b80980700680612428, 0x2742641980f00e0098070060018942a, 0x17c1141700f00b0098642b, 0x2740141981581481301281201101080f00e80e00b80b00a80a0098090078070068061742c, 0x17c16414c13c11c1041581281080f00e80e00b80a80a0098090078071342d, 0x2fc17c114090010542e, 0x5403400c148110100070060010942f, 0x2e417416413c0f00b80b00908430, 0x641581501080f00b80b0098090070a431, 0x17c1601000e00b80a0078060050048038020010000e432, 0x3c00c1601481180486433, 0x1dc1cc2e82b82a05434, 0x2742241301281101080b00a8060040a435, 0x15c13c1200e00a00986436, 0x16c0841601581200f00e00d00c80a0098078070060e437, 0x17416413c0f00e00b80b00900609438, 0x540440f00b80900706439, 0x13c1701601101081000f00e00b00a0098090078070060f43a, 0x17c1701580f00b0098070010843b, 0x2f417416c1640e80e0068060843c]
private def patchWords0_1 : List Nat := [0x17416c15c0f80e00c0050048843d, 0x22417c1641041701581101080f00e00c00b00a8060048040010001243e, 0x440140f00e80e00b00a0098070060a43f, 0x2f417416c16412c0e80e00a88440, 0x17416412c1381200f00e80e00b80a80a0070c441, 0x264c201401301081000f00b00900700680600500480100090442, 0x17c1641240740e00d00a0048844c, 0x16415c1280b80b00a80907458, 0x2742642001401081000680500089459, 0x16c1381280b80b00a8090745a, 0x17c400245b, 0x2642140f00b80b00a80a0070050030a45c, 0x2f82c80e00c00a8078070050048945d, 0x2601601281180e00a8098078050945e, 0xef404c02c00cf200500400380009491, 0x2742640500080005492, 0x2301781581301281200b00a80a0078a493, 0x241581101080f00c80900700109494, 0x2641641701481181101081000f00e80d00b80b00a00980700680512495, 0x274264168138120110100078050048008b4b6, 0xac0840f007044b9, 0x1740240141781600f00b0098078070060b599, 0x264234158138110100010759a, 0x16c11c1781601581281201000e00d00c80b00a80a0078011059b, 0x2e41642b01700f00b80b00a80a0070038b59c, 0x1641681200e80d00b80a0759d, 0x17c16c14c08402c1581201080f00e00d00c80b00a0098070068041259e, 0x2241701581301281101080f00e00c80b00a8060048040010001159f, 0x27426c17c16415411c0141581101080f00e80e00d00c80a009807807006804155a0, 0x27426c26417c1641541341101080f00e00d00b00a80a009807807006005004155ab, 0x25c21c17816810807806800885bc, 0x2741501481201181081000e80e00d00a80a009807806005004001000935bd, 0x2641641701481181000f00e80d00b80b00a80a009807005000915be, 0x27426c2641641541081000f00e80e00d007807006805004105bf, 0x27416415c1542601681381200f00e80e00d00c80a807006805004125de, 0x2742641401081000e80d00a08618, 0x1640c41701681381201100f00d00b80a0b619, 0x17c15c0c40840141681200f00e00d00a0098070d61a, 0x16415c03c1701681200f00e80e00d00c80b00a80a0098078071161b, 0x17c10c1200b00a0098661c, 0x27416415c1540f00e00d80d0070060050b61d, 0x2742641381301281201101000b00a8050008c61e, 0x2742542601481201181000e80e00a80a0098040008e61f, 0x27426c2341481181000400088620, 0x16415c0c403c1701681200f00e80e00d00b00a80a00980780711629, 0x3c00c0f00c80980706635, 0x2742641101080d00b0050030010008a636, 0x16415c1200e00a00980380200009637, 0x24c234250168138120050008863c, 0x27403c2602501681381200e80e00d00c80b00a80a00980500300092662, 0x27416415c1781680f00e00d80d0078070068060050e663, 0x27416415c11c0f00e00d8098070060018b664, 0x2742541501481201181081000e80e00a80a0098040008f69a, 0x2f417416c1640e80e00a80a086b4, 0xf80f00e80e007807066b5, 0x17416c1640f00e80e00a80a007096b6, 0x17416415c2600f00e00d807006096b7, 0x2480e00d00c809006005004801096b8, 0xc40840d807005004803000886b9, 0xbf007006836bb, 0x1fbdcc406c064034025fd007086bd, 0xc04c1004836c3, 0xc0405404cc1046c4, 0xc809807006004801800076c5, 0xf40c408806805000866c6, 0xc14034c2036c9, 0x21c19c2d80d846cb, 0xc24c2801036cd, 0xc44c500f00e846d7, 0x2f41742600e006056d9, 0x17416415c0ec0c40840f00e00709734, 0x27404c01c0141601481281181000f00e80e00d00b00a80a00980780713738, 0x27404c2502082001481181000e80d00a0068050d73e, 0x2741781601401281081000e80e00d00a80a0098d743, 0x17416c1241600f00e80e00d00a80a0098070c746, 0x2641640c41701581281101080f00e80e00d00b00a80a00980780712747, 0x2741f41ec1681501281081000e80e00a80a0c74b, 0x17c1341240d00b80b00a0098874c, 0x2742601281101080e80e00a0098078070068040008e74d, 0x2742542601481181000e80e00a8040030008c74e, 0x17c1741641240f00e80e00a80a0070a74f, 0x2742241681481280e80c80a8040008a750, 0x19cd9d0020376f, 0x202e03027db, 0xfc0a409002801000867dc, 0x2742641641681481281000e80d00c80b00a80a0040008f7dd, 0x2f42d40e00c00a857df, 0xc40d80b007005003067e0, 0x26425425807001057e1, 0x24c24425006805002067e2, 0x2c42e00e80e00c806806004887e3, 0xc2c03c01c37e4, 0xc440f40c437e5, 0x27426c21c04000857e6, 0x27421c20c26807806806077e7, 0x2f41742680e806857e8, 0xeec05403c03047e9, 0x26425c0b80a009008007805004897ea, 0x25c24c16813812057eb, 0x540440e80b80a007006877ec, 0x1741641240841780f00e00c00a80a0098078070050e7ed, 0x15c12c22021820012067ee, 0x2fc27c1fc19409001067ef, 0x2741781681581501401281081000e80e00a80a0098078f7f0, 0x26423c15815010857f1, 0x23407425817815811067f2, 0xc40741701200f00e00d00b00a80a0098b7f3, 0x4403c1501480d00c867f4, 0x742202000e00a057f5, 0x16415c12407417804867f6, 0x1641040c40741700f00e80e00d00b00a80a0098d7f7, 0x16415407410047f8, 0x1641041700f00d80b067f9, 0x1741640740e00d00a004877fa, 0xeec06c04c03c02c01c004f28078050a7fb, 0x27426404c03c02c01cf381381101000c00b009807807005107fc, 0x16408404c1781701200f00e00c00a0098078070060e7fd, 0x16415c15408404c03c1700f00e00c00a80a009807807005107fe, 0x27416415c0842601681200e00c00a0098060040d7ff, 0x1241781500780500486800]
private def patchWords0_2 : List Nat := [0x5400c1481281101000f00b0098070060048010d801, 0x1742701581501281101080f00e00b00a00980780700600380111802, 0x17c16415412408c01c1700f00e00c00b00a80a00980780700500480413803, 0x6c0541481281101000f00b0098070048b804, 0x2741501081000e80e00c00a0060040a805, 0x17416404c1781100f00e80e00c00b00a80a00780700600500411806, 0x5404c1401280e00c00a80a0098078060b807, 0x1241701100700480106808, 0x16408404c1701200f00e00c00a0098078070060040e809, 0x16408c0841700f00e0078780a, 0x27404c1101081000e80e00c00b00a0098068060050040f80b, 0x28c1641042e82d02202182000e80e0078068060050e80c, 0x2742682601681200e80e00a80a0980d, 0x2742601681381200e00c00a80a0098078050008d80e, 0x27408c2601681381200e80e00c00a80a0098078060050049080f, 0x17c16408404c1701581080f00e00c00a00980780700600410810, 0x27426c2600e00c00a80980780509811, 0x16c15414c1200c00b00a80a00989812, 0x27426c2142300c00b00987813, 0x17c0841701581081000f00e00c00a00980780700600500410814, 0x26415c01c1701381201101081000f00c00b00a00980780700500492815, 0x2742641101081000c00b0098068050008b816, 0x17c0840441701580f00e00b00a0098070060c817, 0x26417c15c1701201000f00e00c00b00a00980780700600500491818, 0x8407c0f00e00705819, 0x17416404c1581200e00b00a0078060050b81a, 0x4041741640e00c0060040781b, 0x17416408404c1200f00e00c00a0098070060c81c, 0x1741640841200f00e00c00a0098070060040c81d, 0x17c1741640e00c00a8098781e, 0x17416c16408406c1580f00e00c00a0070048010d81f]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x8c0840f0302a, 0x1100f00e80e00b00a80a0098078070a244, 0xe40f00d80b80b00a80a0098078070060b27b, 0xe41700f00d80b80b00a80a0098078070b294, 0xe41200f00d80b80b00a80a0098078070060c2f0, 0x234260148110108100078068060931e, 0x2102001481381101081007323, 0x27417c1640141701201100f00e00c80c00b00a80a009808007806806133f0, 0x2742641281201101081000c00b00a0098080078068050f3f3, 0x17416c1601581200f00e00c00b00a80a0098078070060f3f4, 0x2742642200d00a00806428, 0x16415c0fc06c01c1701201100e00c00b00a80a0098078070050010009342c, 0x15c1601200e80e00a0098742d, 0x2742602201281101080e00b00a0098078068060040e437, 0x16c16415c1701201100f00e00c00a0098078070060010f43a, 0x1701580f00b0098078070010843b, 0xe40f00d80b80b00a80a0098078070060050c459, 0x16c15c1700f00c80986495, 0xf41100e80e00c80b00a80a0098078070048c4ac, 0xe41100f00d80b80b00a80a0098078070060050d4f2, 0x1741241142600f00d80b80b00a80a00980780700680600510514, 0x27c2140b00a00985567, 0x27426415c14c11c1501200f00e00d80c00b00a8098078070050048010001456c, 0x2642502082001281101081000b00a80a0098088078050f59b, 0x1640d40641581100f00e00b00a8098078070030d59e, 0xf40e80e00c80b00a80a0098078070060b5bd, 0x13411417807806806065c1, 0x17415c1600f00e00d80c00b00a80a0098078070060050f5c2, 0x25c22c2300b00a00986619, 0xc40540440f00b80a0070068862a, 0xf408c04c0e80e00c80b00a80a0098078070c69a, 0x1741641141581200b00a0098078050a6a5, 0x26425c15400c1281101080f00d00b80b00a80a009807005001000126a8, 0x27c25c15400c1281101080f00d00b00a009807005004801000116a9, 0xf3cf400c0370c, 0x1701601381200f00b80b00a0080078068060c74f, 0x25c2301301280b00a80a009887bb, 0x16c1441241600e00c80a8098078070a7e3, 0x6c04c03c02c01c004f38078070008a7fb, 0x1741140541781401280f00b80b00a80a0078070068060f804, 0x12404c0341600e80e00c80a80a0098078070060d805, 0x1641201180b00a00980807806, 0x2601681601381281200f00e00d80c00a80a0098078070050009180a, 0x64014078070480d, 0x17c1240c41701381101000f00b80b00a0098080d80f, 0x1741241600e00c00a86818, 0x17c1641041a01700f00b00a0098080a81a, 0x640f00b0098078070018781d, 0x1741640841581200f00e00c00a0098070060c81f, 0x2741f42601e01681200e80e00c00a80a0b820, 0x15c1701601201000f00e00c00b00a00980780700680600510821, 0x26423416415c2701681381201081000f00c80b00a00980700111824, 0x26c2341481101005825, 0x2581781581100b00a00980780109826, 0x21c2102001381101081007827, 0x15c1701300f00b80b00987828, 0x1740841601580f00e00c00a0098070050b829, 0x6c0341701481100f00b0098070982a, 0x2742142601201180c00b00a0098078068060c82b, 0x5404c1601280e00c00a80a0098060a82c, 0x27426411c1581501201101000c00b00a8010c82d, 0x2642702380f00b0098078070038010a82e, 0x26417c17411c1600f00e00d80c00b00a8098070d830, 0x25c0541781681601281200e00c00a8098078060048000f831, 0x27426425c1501201000c00b00a8048010000c832, 0x1740840541601580f00e00c00a0098070060c833, 0x640540f00b00980780700108834, 0x640341101081005835, 0x25c21c1281101081000f00b80b00a80a0098078068060f836, 0x2742142601281101080c00b00a0098078068060d837, 0x2742601681481381281101081000c00b00a00980780680610838, 0x2742641681281101081000d00c00b00a0098c839, 0x27403c2601681381281101081000c00b00a0098078068061083a, 0x15c03c2601701681381201101081000f00c00b00a0098078070068061383b, 0x2742142601681381281201101080d80d00c00b00a0098078060050049383c, 0x27c2142301281101080b00a0098983d, 0x44024170148110070683e, 0x274278260078068060040783f, 0x27c2141201180a00986840, 0x274260210168138128110108100060048018010000e841, 0x16c1141200b00a00986842, 0x27415c1341040e42601681600f00d80c00b00a80980780700600500480100015843, 0x27426413c1281101081000b00a0098078068050d844, 0x1341041600780680606845, 0x27426413c1201181101081000a0098078068050d846, 0x26425c1501081000f00b80b00909847, 0x2102001481381101000400088848, 0x2742302102001481101081000b80b00a0b849, 0x17c1141200b00a0098684a, 0x27c234250148110100068050008984b, 0x24c250208068050008684c, 0x27c27424c2501481101000b80b00a0068050008d84d, 0x11c114158078050584e, 0x2742142601781681600c00b00a0098a84f, 0x15c13c0540341701100f00b0098070060b850, 0x1741141200b80b00a0098078068060050b851, 0x2dc15c14c11c0700600480180009852, 0x1741241140940541580d80d00b80b00a80a00980780600480100012854, 0x26425c2480500480100007855, 0x2782600780680600480407856, 0x27c20c0b00a00985857, 0x4c0441381200b80a06858, 0x1740641100f00d80d00b80b00a80a0098078070d859, 0x26420c2380f00b80b0685a, 0x2341fc1ec1b4260078068060885b, 0x26425c1101081000f00b80b00a80a0098b85c, 0x25c2600e80e00c8098068060885d, 0x25c260220168160120118785e, 0x26c25c0f00c00b0098048010000985f, 0x5404c044035a20128110108100078060b860, 0x26425c1681381200500480100009861, 0x1741781600780680600407862, 0x2641681381200d80d0070050048010000b863, 0x17416c15c1600780600487864, 0x25c2601681601381200c00b00a80a00980780700600480100011865, 0x1741542602402281606866, 0x26c2602180f00980700600400189867, 0x1141781601581401280f00d80b80b00a80a00980780700500480100080014868, 0x26425c0e80b80a00500480100009869, 0x2640940541581400d80b80b00a80a0098048010000e86a]
private def patchWords1_1 : List Nat := [0x27c25c1281101081000b00a0098986b, 0x25c2382300b80b00a80a0098886c, 0x25c2601601481281180e80b80a0986d, 0x141781681500f00e00c00b0098078070b86e, 0x25c24c0e80b80a0586f, 0x16415c1141200b80b00a07870, 0x15c1301200b80b00a00987871, 0xc241740241781600f00b0098078070060b872, 0x2742642440680500206873, 0x27426c25c2081401081007874, 0x16415c1141280b80b00a87875, 0x25c2242601601481286876, 0x26c25c2100480100006877, 0x25c1741640541581100f00b80b00a80a00980780700680600180092878, 0x25c05401c2602280b80a80600489879, 0x17c174164060040018008787a, 0x27426c2582100d80c00b0048010000a87b, 0x54158140110108008687c, 0x1301200d00b80b00a0098787d, 0x174164064034110587e, 0x25c1741341042601601201100b00a0098078060048010001087f, 0x26c25c2600600480186880, 0x17416c1341100480100007881, 0x26425c1101080f00b80b00a80a0098010008c882, 0x25c2682601681601281207883, 0x25c15c0941781681601281200f00b80b00a80a00980480100080012884, 0x27c1101080b00a00980100088885, 0x25c1781681601481101080f00b80b00a80a0098010008f886, 0x26425c0f00b80b00a80a0098010008000b887, 0x1741141200f00d80d00b80b00a80a00980780700500480100080012888, 0x17413412c0500480080007889, 0x26c25c140130118048010000888a, 0x25c0941781681601481281180f00b80b00a80a0098048010008001288b, 0x1581300e00c00a8070050030888e, 0x16406c04c01cf381381100e00c00b00a80a0098078070009088f, 0xf0c06c04c03c02c01cf38078070008a890, 0x15c1241600e00c80a86891, 0x26425c11c10c1581201101000c80b0048030010d892, 0x2741681381201101000e00c00a80a0098078050048008f893, 0x26c1701381281201101000f00c80b00a00980800780700410894, 0x1641581100e00c00a8098078070050010b897, 0x16c14411c1600e00c80a80780709899, 0x1741240bc1600f00e80e00a80a0098070b89a, 0xc0405404c03402c024c40789b, 0x1501200e80d00c80b00a0050048989c, 0x3401cc400e80e00a0070068060048a89d, 0x274264258050008589e, 0x25c2601601200e80e00c80a80a0098a89f, 0x2d82d00d00b00a007805000888a0, 0x3401c014c400e80e00a0070060048a8a1, 0x26423427007003801068a2, 0xeec05402c06803058a3, 0x16415c1200b80a008068a4, 0x5404c034c400e80e00a80a0070060a8a5, 0x16415c1540e00d00b00a0098078060050008c8a6, 0x26401c1701381000f00b8080070050a8a8, 0x4c0241601581401200b00a0098078060b8aa, 0x6c05404c07807006003078ab, 0x1741641240e00c00a8098078050048a8ac, 0x2641681381200b00a0098078070050048010008000e8ad, 0x12415811007001000868ae, 0x6404c00c07848af, 0x1141601200e80e00b00a009888b0, 0x2702580b00a009807807001088b1, 0x23415c14c1441681501281200e80e00c80c00a80a009807807006004801000958b2, 0x26415815010810007003803001098b3, 0x2782600f80e80e00c80c007804098b4, 0x16415811007001000868b5, 0x27426c2601381101081000e00c0098a8b8, 0x2742682600e80e00a80a078b9, 0x26c25c2600e00c809868ba, 0x2301301281200b00a80a0098078070010b8bc]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x27c2240a80900885154, 0x1100f00b00a8098078070715d, 0x1100f00b00a80980780707170, 0xec1401281101080a808871c2, 0x1100f00e00b00a80980780708244, 0x17c1140b00a0098528e, 0x1200d00b80b00a0098080078068060a293, 0x17413c1781400780680600408294, 0x1740f00b80b00a80a0098078070060050b2f3, 0x27426404c1281101080f80d00c8080078068050d326, 0x29c15c15411c10c0d80d008883cd, 0x15c11c0e80b80a853f0, 0xec0c41701481100f063f3, 0x1641200d00b80b00a009808083f4, 0x2742640d008808053fa, 0x2e417c1641700f00b0070030842c, 0x17c1901100900800100007430, 0x2f417416c1541240680500208431, 0x2742781501081000780700680409435, 0x2e417416415c1340700307437, 0xc40a41481281100a86438, 0x17c12411c0b00a0098080743a, 0x1740f00b80b00a80a0098078070068a442, 0x15c1281100c80b80a80907452, 0x22c21c2500780505455, 0x15c10c0e40bc0940141700f00b00a80a0098078070e494, 0x14c10c1200b80b00a0649d, 0xc0f00b80b009807003074a9, 0x1441281100c80b80a809074f2, 0x2782601781681601400780700489502, 0x1141781401280b80b00a8078060040a514, 0x27426425c1381201000d00c8050048a54b, 0x17416c15c1780780600500488599, 0x17415c178078068060050048859b, 0x2742641f41980e00c00a0098859e, 0x2f417c17411c104190098090080078068050c5a0, 0x2f41f417415428818805000885a2, 0x2642140d00b005003065ab, 0x1fc1a01980b00a009808075be, 0x640f80f00e007807065bf, 0x1741641141200b80b00a0098078050a5c2, 0x11e427411c10c0c40bc09403c1680f009808807006004001905de, 0x17416c1541240f007006805002095fc, 0x27c21c1781681581080780680089600, 0x340e80d00a0070068060050048010a61a, 0x2742641401081000d00a0080861b, 0xc40a41701481100f0661d, 0x25c22c0a0098080561e, 0x17c1242b01b01a80b00a80a0078070a61f, 0x2f41f41741540d00506629, 0x1441101000c80b8090080762a, 0x2742641cc1a40d00c80a0080862e, 0x10c1601201180b00a0098078060048a630, 0x1740f00b80b00a80a0098078070050048b633, 0x1781681600780700686636, 0x234214260178168160663c, 0x17416415c1080f00e00b0098078070060010c662, 0x5403c0e00c00980606663, 0x25c0dc2280f00b80a80a0098070060048018000d6a8, 0x17c1741540b00a0098080068060050020008c6a9, 0x17c1101080a809008808076b1, 0x2f417c1741241040a008076b2, 0x1741381100b80a809008076c5, 0x17c12c1200a00980806738, 0x17c11c0d00b80b00a00980808747, 0xec0c40f0070048010674d, 0x27c27417c16415c14c2601681381101080d80c80b00a8090088068061374f, 0x1741240f00b80b00a80a0098078070050b7ba, 0x2e417416415c0f00b007003001097ed, 0x26420c0f00b80b057f0, 0x17c16415c1681501201101080f00d80d00c80b00a809008807807006805004157fc, 0x17c1341180d00b80b00a009808097fe, 0x25c21c23816813812867ff, 0x2741f42601e00e80e00680608801, 0x1fc1a41a80a80900886802, 0xe40a40941781500780507803, 0xf3c0941781681501200d00a0078050a804, 0x1b01980f00c00b00a00987806, 0x2642140c400c0f00c80b0098090070050010c807, 0x17c13411c0f00c00b00a00988809, 0x4c01c00c0f00b80b0070780c, 0x2641501081000f00d80b80b0090070a80f, 0xa40f80f00780700486810, 0x2742541601400600406812, 0x27426c2140c00b00986813, 0x15c0540441681200700680600389814, 0x27c2580b00a00980100087815, 0x15c01c00c1701100f00b80b0070010a816, 0x15c12c1180a00980806817, 0x174158130050040030681a, 0x6c05404c078070060681c, 0x1741641580e00c00a80980780509821, 0x1fc19c1880a80900886822, 0x17c16410c1700f00b00987823, 0x2742782600780700680407824, 0x27c27415c2101681381101080c80a8090088c82b, 0x114178168078070068050782c, 0x5404c00c0f00b0098078070882d, 0xa408c0f0078070048682f, 0x1740141601581200f00e00c00a8078070068060050e830, 0x6400c0f00b80b00980707836, 0x2701681381200f00d80c80700489837, 0xa408c06c0f00e00c00780700609838, 0x1f415c1681501200f00d80d00c8070050048c839, 0x2d429c16c1340e80b80b00a8883b, 0x25c21c1381280b80a8683c, 0x2742501501201080d00a0088883d, 0x1f41a415c1240400086841, 0x2741781601501281201080d00b00a80a0098088078060f843, 0xa408c0440f00b80780707844, 0x1741541681101080a80887846, 0x2742641481101000c00b0098068050008b849, 0x6c04c03c02c01cf38078070050030008b84f, 0x25421c1381281105850, 0x2742440e80d00a05851, 0x15c13c06c1781601400780608853, 0x2641781681581401281080f00b80b00a00980800780700480111859, 0x25c15c2601681601281200e80b80a80a0b85a, 0x2481781481100b00a0098078048010a85c, 0x2dc2f82f02c80f00c8098090078068050b860]
private def patchWords2_1 : List Nat := [0x25c2601681601281200c80980809868, 0xa40f00d80780700106872, 0x228210208168140128108070048010a878, 0x2702101681381200b00a0098078070048010c87f, 0x27c24c0b80b00a00980800100089882, 0x25c15c0dc2601681601281200b80a80a0098c884, 0x24415c0dc2782601781600b80a0098080078070d886, 0x1741400f00b80b00a80a0098078070050b887, 0x16c15c1600e00c8098688c, 0x2f41740141681601200e00c0078068060b88d, 0x25c24c1681601281200b80a0080988f, 0x2501501201080d00b00a0098088078070048c890, 0x15c13c1780780600486893, 0x1fc1d01a00d00b00a00807894, 0x2f41f41741540c41381100a8090050a895, 0x2581781601400b00a0098078070050010008c896, 0x17c1201180b00a00980807897, 0x17416c15c1600e00c00987898, 0x17416c14c10c1781100b80a8090078050b8a7, 0x2f41741241041a01800a008088a9, 0x15c12c0a009808058aa, 0x2601781601200a8090088078060020a8b6, 0x26410c0f00d80b80b008803800898b7, 0x2601781601581401281080e80d00b80b00a009808007807006004801138bd, 0x17412c0dc1781601200a0098078050a8bf, 0x2642541681381200b00a0098078070048010c8c1]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x7c0342004, 0xe40842010, 0xe40842029, 0x840f0202a, 0x8404c088070402d, 0x840d80c0078040030602e, 0xeec06cef0316f, 0x18c17c10c317b, 0x1b417c1343193, 0x840d80780700500400307258, 0x1640840f03260, 0x124074178160048527b, 0x5404c00d5f007001062ae, 0x1d81b007005004003062af, 0x1540fc0641600f00e80e00b00a8090088078070d2ba, 0x840f001032bf, 0x17416415c1340e007006003082c1, 0x741600e00c00a004862ef, 0x1641141200d00b00a062f0, 0x274034288278088078070068060040a2f1, 0xdc1600f00e80e00d00b00a80a0098078070c2f3, 0x27c0e40f00d80b00a8090088070050020b307, 0x1641580f00e00d80b00a8090088078070b31d, 0x7c04c231f, 0x1641040c40a41480f00c8098078050a320, 0xec0141600f00e00d80b00a8090088078070060040e321, 0x640540f00b00900780700108322, 0x1640741200304353, 0x7c0f00d80b043b5, 0x16c11c0a809008807807004083cf, 0x24c2240a809008804063d2, 0x16410c07003803053f5, 0x2ec2dc248218200542c, 0x14c1240a80900880406432, 0xdc06400c0f00900780707437, 0xf0c05404c03c03402cf38070068018a43c, 0x1741641781000f00e80e0078070068050b43e, 0x2601781601581481281200e00a80a0090088078d440, 0x23420c260178160140078070050048a441, 0x1781600f80f00e00780707442, 0x10c1701580900880780700100089447, 0x16c1601180600480400187448, 0x16c1580f00d8078070040744a, 0x16415c0f00e00d8088070060008944c, 0x841600b80a0078060050040038030020b44d, 0x174124084160078060040744e, 0x12c11c0a80900880780507459, 0x1781600f00e80e00b00a8090088078070068060010e45c, 0x40427426416c1e80e80e0068060948e, 0x640f00d80d00b00980880700109494, 0x40416c0841e81a817008874f8, 0x17416c1600780600406514, 0x40416c0841e8170088068060008954b, 0x26406c0f00e80b00a8090088070050010008c554, 0x27c0e401c2600f00d80b00a8090088070b557, 0x2741501081000e80e00a8090088078070068060040018f56a, 0x17416415c0f00e00b0098078070060010b56c, 0x16c1240dc0bc084170160078070050040030c59c, 0x16415c2e00f00e00d8070060859f, 0x13411407806806055c1, 0x17c1240a809008855c2, 0x15c1241141300c00b00a875de, 0x1141301200d00b00a009875f9, 0x16415c0340f00e00d80b00a8090088078070068060e602, 0x1741641000f00e80e00a80900880780700680600400180090611, 0x27c0e40440f00d80b00a8090088070a614, 0x16c1701580700500400300108620, 0x16413c1080500085626, 0x2dc16c16415c0e80e00680608630, 0x16c16415c0e80e00d80680608633, 0x1741681201080e80d00a80a0088963a, 0x2e416415c0f00d8088070008864a, 0x1681600a8090088078070068060020a65f, 0x1ec16c15c078070050040030010008a660, 0x16410c1700f00b80b06662, 0x2140fc06c1600f00e80e00b00a80900880780700500300100091664, 0x1d807807005004003001000886a5, 0xdc0cc1381301200b066a8, 0x2341e41741640f00e00b0070060030a6b6, 0x6c0340f00c809007066b7, 0x27426c2e82502082000f00e80e0070068060c6b8, 0xf3c0fcf40370d, 0x2f41f41742500d0050671c, 0x17c1700f00b00a80980780708722, 0xf9c17cfa03723, 0x4042742641741440a8090088078060040018c724, 0x1681200f00b80900680600500209725, 0x2dc16415c14c0e00c80600488729, 0x2642300f00b0088070030008872e, 0x2642340900880100086734, 0x24416415c11c10c0342682602502202181200d80d00880600191737, 0x12c1781580780700506746, 0x2640e42202181781700f00d80b00a8090088070d74f, 0x27415c06c2602201681600f00e80e00a8090070010008f750, 0x2f41742080880085755, 0x16c1781580780700406757, 0x16c03c00c160118060048040018975d, 0x16c15c0dc0bc1600e0675e, 0x16c1781600f0090078070068060040010b760, 0x2e428c2900f00b80906764, 0x1581300700500400306767, 0x26423c2082001601201180d80a8090088078068060050f768, 0x2642702380f00b80b00907769, 0x20c278178170078070068040876a, 0x1641200d00b80a0050038020876b, 0x17c13409008801000867a2, 0x10c0342882781200f00d8088078068060040018d7a6, 0x1b416415c1340e0078070060038030a7b6, 0x17013807807003803001077b9, 0x16c1281080c00a809008877ba, 0x1dc15c0dc0841e01a01981381280a0a7bc, 0x1f417416414412c0840c077bd, 0x1dc16415c0dc0841a813812087be, 0xdc0cc1681381200e867bf, 0x1c40841e01a80c857c0, 0x1f01d807807003001067c1, 0x16417815807807005067c2, 0x1dc0841e81a80b857c3, 0x1641341780e0078070060050038030a7c4, 0x6c04c03c02cf3807005003000897c5]
private def patchWords3_1 : List Nat := [0x16417013007003803067dd, 0xc40841e81a00b857f3, 0x26427007003803001067f5, 0x26423c05000847f7, 0x2e42bc2d805000857f8, 0x1641040f00d80b057f9, 0x2e415c2380b805003800877fa, 0x17c11c0a809008857fc, 0x2742641501481000e80b80a0050008a7fd, 0x27c2142380b80b00a06807, 0x1340841601280c8580a, 0x1740841681600a0580f, 0x1fc19c0a80900885822, 0x27c0e42601681200f00d80b00a8090088070c82b, 0xdc0bc0841701601200a0078070040008b830, 0x25c21c0842380b85833, 0x1e01c00a80900880780600400189836, 0x16c2702482302181701187837, 0x16c11c10c1700780706839, 0x27416415c2782580d80d00a8090088078068060050020019083d, 0x1fc1c01a80c00b00a80887843, 0x2700f00e80d80980700680188859, 0x40416c1f00f00d8070685f, 0x1240341781500d80d0088050886a, 0x1641540f00b80905879, 0x16415c1240b80b00a80907884, 0x1241781580f00d80780700408886, 0x28c2e02c00780600400187887, 0x2f42c42a02682502206888, 0x2782681781600f00c8090078068060040b88b, 0x17c1200f00d80b00a807807001098bd, 0x26c25c1880e80d808806800888be, 0x27403401427810808807807004098bf, 0x17410c17807806806004078c0, 0x2742f82780f00b8090078070068050040b8c2, 0x2642782700f00d807807003888c3, 0x2742681681201080e80a008888c4, 0xe40d42702382100f068c6, 0xf9c17416cfa048c7, 0x26423c27807805058c9, 0x15411417807806004068ca, 0x16c15c17807807006806005004898cb, 0x17416412007806806005004802098cd, 0x1740442781200f00d80b80b00a809008807807006806005002118ce, 0x26404c0440340f00d80b80b008898cf, 0x17416c10c07806806004078d0, 0x27c21c0a809008858d1, 0x27c2641741200d80a8090088078068060050048020e8d2, 0x40427c20c1741641680a8090088078060040018d8d4, 0x17c16410c23022021812078d6, 0x2f417416c16426826006806088d8, 0x17416c11c17807804068d9]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x1dc17416c15c1301281080e80c80b80a8090088008e000, 0x7c02c2001, 0x17c1140a00980900806005, 0xee4074024300a, 0x17c1880f00b00a00880707016, 0xc1407c024301d, 0x740442024, 0x1642782601100f8090078060030020018b02c, 0x8404c070302d, 0xec084202f, 0x21408c2782700f007807004080a2, 0x8c07c2e80e80a004800870a4, 0x1dc1a01800b80a009808070ac, 0x1d419c16c1340840b80b070b4, 0x16c15c0841200a007807005080b5, 0x17815814807807006005004880bb, 0x2dc2ac12c178078070050712c, 0x16c15c0c80980805150, 0x2140142700f0070516c, 0x10c1781601101000b80a0090088080078060020018e187, 0x2e42f02d807003001061c1, 0x2e42d807005003001000871e6, 0x17c11c0fc09c0a85245, 0x8c2e80e80a00680086256, 0x22411c1781681481401281080e80900880780700480400190260, 0x17c10c0b00a00985295, 0x17c0f008807001052aa, 0x5404c00c07001052ae, 0x1781681481301201000f009008807806004803002001801102bf, 0x25c2e82b82a80e00c80a0098080050008b2f4, 0x840440140a0078070631c, 0x1640340f00e00d80b00a8090088078070068060d31d, 0x6c0141701301180706321, 0xd41901800f80e0090080078070060040b360, 0xe40bc1d81d0188088636c, 0x8c04c2e80e80a00680087384, 0x28c2f02c80f00c803801873d1, 0xb40ac00c2f02b80f00b807083e9, 0x224124278260210090088080078060030020018d426, 0x17c0f00d00b80b00a0098080070050030b434, 0x2242142782700f00780700408444, 0x2f4214174268250160078070068060050040c445, 0x2bc2f02900700480106446, 0xbc0f80d0078050048644d, 0x2741f41ec0842600a0644e, 0x17c1880a00980900880807451, 0x27c2700f00900880700100088454, 0x15c14c0dc0cc1200e86456, 0x26c1ec2b00b0030546b, 0x2742e82d02a82882682087470, 0x2e80e80e00b80b00a0098080078068050040008d472, 0x2e42bc0700500300100087473, 0x1641581500b00a0098078070050008a474, 0x2442142782700f00a8098090070040010008c482, 0x2742042380e80b80a8649f, 0xbc2782700f00c809008807001094ab, 0x2580e80e00c00b00a80a0098078070050010008d4b7, 0x9404c2682502202000e00c0098078068060050008e4b9, 0x26c21401c2702601680f0078070068060050040d4be, 0x7419018009008054d2, 0x27402401427826007006874d9, 0x17c1880f00a009808807074db, 0xee406c05404c07054f0, 0x1fc0841e81d80b80a005000884f7, 0x1d81d00b00a0098078050008851d, 0x24c2242080400085522, 0xb40940f00704538, 0x5404c0f00e80e0090070010856a, 0x16406c1b8190180170130070038010a56b, 0x2241fc1f41a41701480e80b80a0078070048c59c, 0x2dc25c2e82b82a02800e00c80a0098080050008d5a3, 0x8c06c2782700f007807004001895a4, 0x2f417c17415406806005002085ac, 0x21408c2782700f007807004001895ad, 0x1742782682602402201780b80a0080078050040d5ae, 0x1fc1dc16c15c0840b80a075af, 0x1741640d008808055d0, 0x2f417415416806806005002085e6, 0x16410c0142601a81a01881301281201181100f00d80a80a00900880713602, 0x11c1780e80b80a80a0090088078070048040020d611, 0x7c5f82625, 0x1d41b01a00b80b00a00987630, 0x1dc17416c15c11410c1e80f00e80c80b80a80900880700500100092638, 0x17c1580e00c00a8070050030010008a63b, 0x2f417c17410c088008664b, 0x1fcc06404403c026010048030028010a65b, 0x5403c0e00c00985663, 0x26c25c0b80a0090080078060050048018b695, 0x17c1481100c80a80900807697, 0x1fc0841e81e00a0569a, 0x2782700e80b80a007807004886ac, 0x5fc0740e836af, 0xac0a407001046b3, 0xf80f00e80e007056b5, 0x8c04c0440e80a006866b8, 0x1e418419007001056b9, 0xc540e40dcc6046dc, 0x27426c26425804000866dd, 0xc640dc0a4094c880d00b00a886df, 0x17c10c0f809008807801000886e0, 0x17c12c0ec2601a81880f00a0088070a6e1, 0x2e82b80e80b80a80a007807086e2, 0x13c10c03c00c11856e3, 0x16c15807807005004003001086f5, 0x1fc0841e81b80b80a066fe, 0x29406c2e82d82980f00c8098070040010008c6ff, 0x2742642e82d82d02a82880c8098080a702, 0x2641f41e40700380300107704, 0x2140dc04c2782702682501780f00c80a80980900700400090713, 0x2142782600780680600407716, 0x27c2142700700300186718, 0xe40f00c80700500480100008719, 0x2f41742500d0050571a, 0x1e40fc0d409c190180080771b, 0x214260078068060040020018871c, 0x2f4214174278268240228178078040a71d, 0x2f42c4268250220571e, 0xeec06c04c03c02c004f38078070008a71f, 0x1fc1a40a80900885720, 0x2cc2bc0400084721]
private def patchWords4_1 : List Nat := [0x2f425c2141742782482402281780e80c80b80a80800780400091723, 0x2cc2bc0400084726, 0x17c12c0a00980805738, 0x1781600f00900780700680400109760, 0x2640f00b80b00a0090080078050048008b769, 0x5404c02c0680300086775, 0x74018279e, 0x2782700f00a8090088070068040010008b7a6, 0xf80e80e007807006867b6, 0x6c1d807807005004003000887bc, 0x1dc1b01a00e00a006003803002097be, 0x16c11424023021857c3, 0x17c1381300b80b00a80a077c6, 0x1dc17c15c0dc1901681080e80b80a8090088c7c7, 0x15c1600e80e00c80a80a009887d1, 0x2e40e80e00c80c00a80a0098078070050030010008e7d2, 0x2fc2942a00b00a009867d3, 0x2e82e02c02a82602280f0090070010a7d4, 0x2942f82e82e02d82600f00b00a009809008007807005001000917d5, 0x2d42ac2842f807807067d6, 0x22c0b00a0098080078070050010008a7d7, 0x24422417014807004867f2, 0x2a428c07807004857f4, 0x2f428c0e80d00b80b00a0080078060040018c7f9, 0x27c21417c0a80900880100088802, 0x841681600f80a05805, 0x164134158070010008680b, 0xf4c0ec0dc380c, 0x26422c20400c1701301180788819, 0x15c0841681600a0581a, 0x25c1e41dc1a41601200e00a0881f, 0xac09c0780504829, 0xa408c070048482f, 0x17c1881381200b80a80a0090088080a831, 0x164104130070030583b, 0x2e42842f8078070583c, 0x26406c130120118100080070000984d, 0x9c03c01c0d80900106854, 0x2640d00880800700380300108855, 0x27422c2080d0088080685a, 0x3c0f80d80c0090010685b, 0x164114120050030020685d, 0x1741240c00a80885865, 0x264254270168138120070048010986e, 0x2f427c17410c1780880087872, 0x2742241681201081000e80a0088080a890, 0x2141741542601680680600408895, 0x27c2342242100900880807899, 0x164278260178110090088080078060030020018d89a, 0x551e007806804000868a3, 0x17c16411009008808003002001898a5, 0x16412401417815807807078a9, 0xa408c17816007806003878ab, 0xac0a409002048ad, 0x274164278260178110090088080078060040030018e8b2, 0x6c03411010009008068bb, 0x16410417807807058c1, 0xbc0ac09c09002058c5, 0x2f417410c08807806806004000898c7, 0xcc0a409001000858c8, 0xe40d809007001000868cc, 0x26c26421401c2700f0078070068060050040c8d3, 0x27c21420c1fc09008801000888d4, 0x16413c11007001000868d5, 0x17414416806805002068d7, 0x26c21426006004001868d8, 0x2782402200b80a008007806004098da, 0xd409405403c48db, 0xdc0cc26822006802068dc, 0xd40bc0a006002001868dd, 0x26c21c25807004001000878de, 0x17c11410c09008801000878df, 0xeecc14054c2006858e0, 0x15c11c17807806803868e1, 0x11e406407038e2, 0x17816815007807006806004888e3, 0xec06c0f009809007004801888e4, 0x27c2142480d00a0080070060048018a8e5, 0xbc08c06004801858e6, 0x29c11c2580d848e7, 0xdc0bc09806004801868e8, 0x6401407001848e9, 0x15411401417816807807078ea, 0x17c11407c01448eb, 0x1fc18c1800a009808068ec, 0x18c17c1741541800d00a008088ed, 0x2fc17c11410409008068ee, 0x6c04c00c17816014007878ef, 0x1dc1f019007004803801078f0, 0x2401417816014007068f1, 0x29416c1241141e81a00e80a088f2, 0x2a429417412407807004878f3, 0x1741241000c008808068f4, 0x15c1240ec09c07c04801878f5, 0x16415c0f40d409c1280b009088f6, 0x15c1240ec09c05004802801888f7, 0xac0d80b009805003001878f8, 0x1ccc07c02407006004803002888f9, 0xb408c07806004858fa, 0x16413c124100090088080078060048018b8fb, 0x11e405407006004802868fc, 0x16417814807807005004878fd, 0x17c12410009008808068fe, 0x2cc2a42f807804058ff, 0x1fc1bc18c0600480186900, 0x2a42f82f00780700486901, 0x7c01c1d81d01885902, 0x2b82a00e80b80b00a00807903, 0x4c00c0b80b00a05904, 0x40c1dc16c15c4905, 0x6404c0d80900880780707906, 0x17404c1780d80d0090088078070008a907, 0x264254270110100090080078070038030b908, 0x2d41741541140f00900700108909, 0x1741541140f00d0090070050010990a, 0x1fc16c15c13c0e80b80a80a0078070050040030010008f90b, 0x1fc1dc16c15c13c0e80b80a80a0990c, 0x64034090088080010690d, 0x12c258240230218140130790e, 0x17416c2402302181380b8090080990f]
private def patchWords4_2 : List Nat := [0xf40d42602402285910, 0xac09c0f03911, 0xc2f02b80f00c80b80980708912, 0x1f41d415411c1100700380108913, 0x2741f42e80e80685914, 0x27426c2080c80980800400088915, 0x27420c2b82a02980b80a00988916, 0xeecc0405401cc280686917, 0x2ec06c0f00c80980700400088918, 0x2742e82e02d02a82a02882682609919, 0xfc0942b02a0298098691a, 0x440142e82d02a0591b, 0x2fc2e02c0260240228218791c, 0x2fc2ac218200098080691d, 0x442f82e82d02c8078050791e, 0x9c08c0f0078070038691f, 0xd40bc06c0f00900700600188920, 0x9c0942f82e82d05921, 0x9c0f80f00780700386922, 0x25c24c2e82b82a00a80900880409923, 0xc42702482382102000f00908924, 0x17c0fc09c2302202181300a8090088a925, 0x26c25c0bc08c0805926, 0x26c25c0dc0b408c0f06927, 0x2c260240218178168150070068040a928, 0x9c0940141880f00a00880708929, 0x2fc2c82482282000c80a8080892a, 0x2ac2a4078070492b, 0xfc0cc0a4040008592c, 0xcc0bc040008492d, 0xf408c05404c02c0e80a0068008992e, 0x2f02e80f00e8070068692f, 0x27426c2c02880600400180088930, 0x26c1ec2900900105931, 0x1741581400780600400180088932, 0x8c04c2e82700f00e80a0068040018008b933, 0x2742641741f00780680407934, 0x16404c2382001781700b80708935, 0x2742641642382001081000b80809936, 0x2f42e42e80680500086937, 0x26420c0e408c4938, 0x26c20c2782602580b80a0080078070060048c939, 0x26c244270070048010693a, 0x2bc2e02c80e00d00c8098050048993b, 0x26420c0cc08c0e80d00a0070050048030010c93c, 0x2c42a4070048010593d, 0x2442142680e80d00a0693e, 0x2ec2c4070048010593f, 0x25c23c2140e00c00a00987940, 0x9c2782682382280e80b87941, 0x740142942, 0x25c21c0b80a80900880780680509943, 0x2782682380f00b8090078068060050a944, 0x25c2382100b80a80900807945, 0x2f41742000800005946, 0x2f42842682600680606947, 0x2f42e80e80880680600200088948, 0x2fc2f428c2302202186949, 0x17c1881481180c80a8098090088080a94a, 0x26425c20c1381000b8080794b, 0x2f41741642e0168078068060050020a94c, 0x1fc1901880a8090088080794d, 0x214260178160120078060020894e, 0x174178168078068060050794f, 0x17c1142402302181400780680609950, 0x1741540d40bc1781200f0078070060020b951, 0x26c2142700700300186952, 0x1401181080e00c00b00980880809953, 0x1441241180f00c80986954, 0x17c1740941180b00a00980880809955, 0x4c00c1381301200386956, 0xcc0f00b00700380306957, 0x2740c40bc0940142601281181101081000f00d00b00a00980780680600514958, 0x2742641081000880806959, 0x17c12c0a0098080595a, 0x2f417410c104188180088080895b, 0x7c0140f00b0098070695c, 0x4041d4174154495d, 0x2741f41d41a40e80d00a0080895e, 0x2f42801a01881800a0088080895f, 0x17c10c07c0144960, 0x6c0141c01b01985961, 0x27c1301201181000a80900888962, 0x2742681301201181000e80a80a0090088080078068060f963, 0x17c2701880f00e80b80a00880709964, 0x40416c14c1100f00d80907965, 0x240142782600f00c8090078070068a966, 0x27c2601601201180a80900888967]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x2700f02000, 0x17c0f00880704016, 0xb42601600f00880786025, 0xb400c0f0078402c, 0x17c0b41700f009807801870a2, 0x1742781781681500f00780680409162, 0x2741741542601601200680600209163, 0x16c0340140f0090088078060048916c, 0x4c0440141781680780700600389170, 0x21c0b41600f008807861ac, 0x6400c0f009007851e3, 0x17416c10c2402302182000b8090080a1fb, 0x17c0e40940f00780680600200109215, 0x17c0f00780600380200107227, 0x17c0f00e00884244, 0x16c03400c0f0090088078725e, 0xdc0cc1680f0090088078060048040018000c260, 0xb41680f00880785264, 0x14c1101000b80900880807265, 0x1681381281200f00e80b8727d, 0x174178158078050040628c, 0x2742041681601285294, 0x2e416415c15410c0500087296, 0x15414c13c1600f00e80a8090088078060050018d2a9, 0x740f022aa, 0x20c10c2601700f00b80a0090088078068040008d2b3, 0x6c0f00e80b80a8090088078060048030018010d2bf, 0x2240b41600f008807862c5, 0xb40141600f008807862db, 0x1640b41680f008807806872dc, 0x1fc1a01100f00d00b80b0098078010a2f1, 0x7c06c0f032f6, 0x20c15c06c2202182102001600f0090040010008d30a, 0x17c1240f00e00c80c00b00a0098060030020c33d, 0x9c09406c0f04356, 0x2601781601180a8090088078060018a368, 0x6c0140780700085370, 0x11c2602181681381200d8098060048018b371, 0x6c0551e00f00b80900787387, 0x27c17c2101281081000b00a0098939e, 0x25c21c168138128060048018839f, 0x27417427826017807806005004093a3, 0x2640cc06c04403c2300f00b8090078048030c3a6, 0x27416c114240218140118100078068060b3b2, 0x2440b41601100f008807873d1, 0x4c00c0f00b80b053e3, 0x9c1680f0090088078068060048018a3e9, 0x21c270178168108078070068038008a426, 0x17c1140f00b0098068060050020942b, 0x2f427c21c17c174060040018008942c, 0x2742442600680600206431, 0x21c2701781680a8090088078070068a444, 0x2642141281101080f80d0078050030020b449, 0xdc0bc2482182000806453, 0x21c2782700780700386454, 0x1241100f00900880100087466, 0xdc0cc1781500e80780500488482, 0x16c1540340f0090088078060048018a498, 0x2641742500f80f00d00a8090078050010b499, 0x25c23c06004801854ab, 0x2f42c026024020806004000884be, 0x24c2442142200e80b80a074c1, 0x17416416806805000864d2, 0x22417c1700f00b00a009801884d4, 0x27426416415c0dc1080f00e80d00b80b0040008d4db, 0x2041a01980f00a009801874e0, 0x27c1301201180a809008808084ea, 0x2702480b00a009807807004801094f9, 0x1740a408c1780f80d0078060050038a50c, 0x27c22c0f00a00985512, 0x1741541780780600406521, 0x17c11c2282102085523, 0x1742682202081680e80a00888529, 0x2641381000f00b8050008752a, 0x27c25c17c0fc08c128108098080952f, 0x2741fc1f41741641080f80e0098078060018c534, 0x174124268228208168653e, 0x27c17c2282101281080b00a00989546, 0x17c11c0e80c80b80a80900400089576, 0xec0cc0f0030459f, 0x1740e401c00c0f0098090088078060030b5a0, 0x1781700f00c809807806803885a2, 0x24c2682282200e80b80a80a008895a4, 0x17c1700f009809001801075ac, 0xe40f009003801055ad, 0x21c27023007003803065ae, 0x2640f00c008806805002075b2, 0xe40bc08805000855b7, 0x15c11c0dc09c0f00b865b8, 0x16812006806005003802075bb, 0x2e02c027826024022821807804095c5, 0x24c23820816813812004000885c8, 0x17815807807005004065d8, 0x27c23409008808055e6, 0x27c21c2000900880806601, 0x1fc1c01880c00a80880807602, 0x2742601781681601200a8090088078060040018d611, 0x1640dc0bc05403c1500f00e0088078068040008d621, 0x1741642502302201680e80a8090088080b625, 0x274260128110108078070068060040020018010008e637, 0x25c2202000b80a00980807638, 0x12c1241780780705642, 0x26c25c1dc1741780e80d00b80b00a0098080078050e649, 0x2742442501681501206673, 0x17416c0ec0cc09406c0f0767a, 0x2e41641140f00b80900880088693, 0x27426423c08c2080e80d0080040008a6a9, 0x2742641442381081000b808086ad, 0x26c02c2601781681500f0068040008a6b2, 0x17c1240c80b80a809004000886e1, 0x1581080f00b80a809005004000896e4, 0x2ec2a82302282100b00a809086e6, 0x27c27425c2241a407807076e9, 0x2602400a809008807806004001896f3, 0x23c260230220218208160140088078070048008d6ff, 0x2702480a80900880780700480189713, 0x17416413c0b00a0098078070050008a719, 0x16c2782602401781600f0090078971b, 0x27c2340900880805723, 0x1541440f00900105735]
private def patchWords5_1 : List Nat := [0x1dc16415c0bc2601681501000f00e00c80980900880400090737, 0x27425423c2601681381200e00c80a8040008c73b, 0x2a41242080880085768, 0x1641540f009001057a6, 0x11426024022021816011877dc, 0x25c16c11c06c2201581000f00c80b00a0050048010008f7f9, 0x2640b42201700f00a0078068040008a816, 0x9c0940f00e00705819, 0xb42602081700f00a0088078068040008b823, 0x2702380b00a0098078070038010982e, 0x2682602201681501381200f00e00c8098040008d831, 0x26c21416c1142405836, 0x28c2a02982602302202187859, 0x274204278078068060685f, 0x2042780780700680606860, 0x27c2242000f00900886867, 0x16c1781600f00900780600400109872, 0x1781580f80e00780700600508886, 0x16c15c1242482280f00c8788d, 0xdc0cc2682382200e80900100089899, 0xec0b406c0f008807801078b2, 0x16c1781281100c80b80a8090088078070050c8bd, 0x2fc2902602202180f00b80a8090088a8c2, 0xac2202182000f058c3, 0x12c0f00a009807805068cd, 0x27c22c17412c10805000878d0, 0x27426c16c11420809008808088d7, 0x2ec2f82d807807004068eb, 0x17412c09403c0f00a009807888f7, 0x26c2042780780705900, 0xa40940f00780485907, 0x6c0141401301185917, 0xac0a40f00704929, 0x27c21420416c1142406953, 0x16c15c0ec0dc080595b, 0x4c00c138130120595f, 0x20c06c04c2401781401300788963, 0x17c0540141180f00e0098070060008a968, 0x1381100f00b80a80906969]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x7c1001, 0x2b42940680604004, 0x9c0940e00700685008, 0x16c12411c070010008600b, 0xb40940700684013, 0xc442740f40e42402000a00988015, 0x28c10c218098018501d, 0xb41600f00880785025, 0x1641340900880805061, 0xf40c41601200e00c80b0098078070048b062, 0x15413c1a00e80d00b80b00a0080909a, 0x26c20809808801801000870a4, 0x8c0f009001040aa, 0x29408c2f80f80f001060ae, 0x2602400f80e00c00a80987110, 0x2fc28c2602502200e00d00a0048030018b12a, 0x26c21c208010008512b, 0x17c1240f408c0540f8078713d, 0x27426c21c2080e00a00980180089160, 0x2f42e40e409405404c0f80f00b8010a165, 0xf40b408c0784188, 0xf40740f80e007851ac, 0x2940e408c2f80f001061b4, 0x29408c2f80f00b801061e9, 0x5404c01c07006001061ea, 0x2742642d028828051eb, 0x5401c1e01a80e00a807801081f4, 0x1f41d42781a00f80e80e00d00b80a0078070048d1fb, 0x17c1240840540f80e00d00b80b00a80a0078070d200, 0x29408c0542f80f00106206, 0x4403c0f80f00d05214, 0x2f42b82a00e80b80a00807247, 0x6c0341c81901800486290, 0xc14c200283292, 0x26417416c10c044270200160130078060b2ac, 0x27c06405400c27007004801801092ad, 0x27c17416406c1e81781280f80e80e00b80b00a80a008007004912b1, 0x2e42742640940542f82d008007092b6, 0x2f42842e026826022862b8, 0x2142702200e00a0098078070038030010b2c5, 0x27420c2600b80b00a009806004892c6, 0x26420c07003803001062db, 0x29c11c2381780f80b803872de, 0x27426c2142c02b029862ee, 0x2a42f82d005004852f4, 0x16415c21020014811010872f6, 0x2941142780f842f9, 0xd409c13812811052ff, 0x27c26c2541741240f409c09408c2602402101281100a00480111300, 0x2682201281101080f80e80e00d00b80a0b301, 0x27c2141100f00b00986302, 0x1781680f00900680500400108306, 0x27c1fc2900900105308, 0xdc09c08c06c0f05309, 0x26c270210070048010630b, 0x2e80e80e00b80a80a0070050030010008b30c, 0x2a42942f80e00c0098070050048930e, 0x27420c2f82e00b00a0098060830f, 0x15c1281100480380280107311, 0x29408c2f82e01580f00c0048038010a315, 0x2342140f80e80e0531f, 0x2e41642380b80385322, 0x17c1641100e00c00a8098070038010a385, 0x26c2080f00c00980100087387, 0x1240f408c0840541b00f80e8078048a388, 0x16412408c04c1780f80e80e00b80b00a0078070d389, 0x2fc2940b00a009853b5, 0x27c2141601200e00d00a0080070030a3ba, 0x2f82e82e007006853c0, 0x21c20c27007807003863d1, 0x2e428c2b00f00b80b063df, 0x1741540f408c2101781100f80e80a8078048c3f2, 0x2dc2ac0f00a0098542c, 0x1fc1cc16c14c13c0e80b80a80a09449, 0x1240f408c1780f80e80c00a8078048a46b, 0x2642100f00b80900500087473, 0x2442602180e00c80a0098747c, 0x24c2282100b80a80900887489, 0x27c2742242100c80a8090040008948a, 0x16c1601581481381201101000e00c80b00a0098080078070049149c, 0x841e81e00f80e80e00a074b4, 0x27c1b417c0b003054eb, 0x6c05404c07807054f0, 0x1fc1941a00b00a00980807515, 0x27c1781581281101081000b00a0098078010c550, 0x1fc1b81a00b80b00a0080755d, 0x2641581381301101000380300109581, 0x540141e01c01980780707584, 0x2182000c80c00a009808075b3, 0x1240f408c0841e80f80e807804895b6, 0xf40bc08c1100e80a80780700489616, 0x1ec1f0190070048010661f, 0x124178170078070048662d, 0x2141241781500f80e80e00d00b80b00a80a0078070048f62f, 0x17416c10c0b42302201601300e00a0088080078d648, 0x25c2702100700480380107651, 0x21412408c1780f80e80e00d00b00a80a0078070048e6b4, 0x2dc2bc06004801856ef, 0x2642102000b809008808076fd, 0x13409c2101781581501100f80e80b80a0048010d704, 0x2642342000900880806705, 0x2e41642300b0030573a, 0x2442242000c80900806755, 0x1a340dda38378c, 0x27c26416415c0d40641200e80e00c80c00a80a007807005004803127cd, 0x1441141600e80e00a067d1, 0x6403c15815010857d2, 0x1fc1b81b00b80b00a80a008087e3, 0x2cc16c14c13c1240e80b80a0881c, 0x6c0640341581501080780708820, 0x2642040700304830, 0x24c2782600f80e80e00c07861, 0x16c1141600e00c0098688b, 0x6c0340c8090080010689a, 0x27c2601601581200e80e00c80a80a0098010c89f, 0x16c14c09c08c1780f80e80c80a0078070048038d8c6, 0x2242140f80e00c0098080078070068050b8c7, 0x1100d80c80b809004803801088ce, 0x21417c1141200f809007801088d3, 0xf40a414012810858dc]
private def patchWords6_1 : List Nat := [0x2941142400c004058e9, 0x22416404c2781100f80e00c80c00a009809008007807006908fb, 0x40416c14c1100700106908, 0x4041741441980e00c00980808909, 0x1e4184078070030010690f, 0x1981800c80c00a0098080791b, 0x17c1601200e00c80c00a0098080078070030010d923, 0x27c17416c1540642101101080d00b80b00a0048010e92a, 0x27c0f40d42602400e0098792c, 0x540140f80e00c00780707932, 0x1fc08c06c04c1701601200e80e00a0078070010d933, 0x27c2700700480380300180108934, 0x6c064035fc00780706944, 0x17416c15c0f80c8078048794c, 0x27c22417c1244960, 0x27426416415c0780700380300109964, 0x27c2742241401281086965, 0x1dc16415c11c0e00c80a0098896a, 0x2682601281101080f80e80e00a0996b, 0x1dc16415c12408c1780f80e80e00a0a96c, 0x164104078070030596d, 0x17c16412408c06c04c1700e80e00a0078070010d96e, 0x16411c06c0e00c80a0098078070050040030010008e96f, 0x1641780c8098080078070068050038a970, 0x541581100f80d80c00900788971, 0x16415c1241100c80900807972, 0x1641240b40f80e00c80c00a0098090080078070068050f973, 0x2e42f82d80780700506974, 0x1ec1f01b00780700300180108975, 0x1ec17416c1140700480107976, 0x27c20c1301201185977, 0x26410c044278270200178160120100078060c978, 0x16c0a41781601400f80f00788979, 0xe40a40440f0090010008797a, 0x27c1fc2a00a0020597b, 0x174164250208200108697c, 0x27c23417c124270238170148068038020b97d, 0x1140c40bc148100098080797e, 0x27c2241fc15413c0d00b80b00a0080a97f, 0x1d01a00e80d00b00a00807980, 0x15413c1780780600406981, 0x1641240141781180c8098080078070a983, 0x1fc1a40f40c40bc08c1d81180a0078070b984, 0x1d81901881701381100e00c8098070048010c985, 0xf40c408c1601200c80b0098070048a986, 0x16c1701100700480106987, 0x26425c228158138130128110100010a988]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x8c0102085, 0x17c1740c00b00a80980880808097, 0xec1600a00480105098, 0x1240c00a80700480106099, 0x64054045a20048038030010809e, 0x12417007004801050a9, 0x2701681601280b80b00a0098080070048010c0aa, 0x1d1c0fdd2030ab, 0xec1781600b009807004801080ae, 0x27424416815012050af, 0x2741741240841600e00d00a80a0098a0bd, 0x2740941781600f80e00c00a8098080070048010d109, 0x2740ec178160098070048010810c, 0x2441740ec178160098070048010911e, 0xec0c40700480105120, 0x16c1781600c80c00a8098090080070048010c128, 0x2741601401201000e00c00a0080912a, 0x25c24c1681601280b80a00980809135, 0xf40ec09c04c0f85138, 0x2701681381280b00a0098080070048010b13f, 0x2702100700480380106141, 0x2741501201081000e80e00c00a80a0a165, 0x2741681601401281080d00a00809173, 0x2742441740ec1681600700480109178, 0x2dc2cc268238220517d, 0x17c1501200d00b00a00807182, 0x17c1741601200e00c00a0098088080a190, 0x17416c2402000c008061b4, 0x25c23c0e00c809851ba, 0x17416c0e41400c00a8098090080010a1bb, 0x2741740f41681601200e00c00a0088080b1c2, 0x2740f40c41601401281080a008091c5, 0x2741740e40941781601200c00a0098080070048010e1c9, 0x27425c2001681281080c00b80a0098080b1d0, 0x4c00c1601200e00a061d9, 0x15c0841200e00b80a009807005091e9, 0x2fc2f42741741641280e00b80b00a0080070050d1eb, 0x2740f41681501201081000e00c00a0080b1f1, 0x16c1581400d80c00b009001081f4, 0x17c1381200b80b00a008071fb, 0x2741741240941681601581280e00c80b00a00980800500480111206, 0x17416c0e41200c00a0098090080010a213, 0xf40840e00c80b00a00980700609214, 0x1781700700480385215, 0xec0941600700480106218, 0x17c134090088080521e, 0x17415413c1142500d0070050038010a223, 0x5403cc000c00b00980800708225, 0x1700f80f00b00a80986227, 0x1741401080c00a80880807228, 0x1742702682201781681601400d00c80c00a80900800700480111242, 0x26c24c2400d80c00b06244, 0x540f00b80b00980306248, 0x16412409404c1700f00b80a0098050010b262, 0x27c2142500f80e80e00d00b00a092b0, 0x15c0e42701781681601280b00a0098080070048010e2b1, 0x4c00c17013807001062b6, 0x1f41e01a80e80e00c00a872b8, 0x2742400f80e00c00a809808808092c0, 0x27415c0e41681601381200d00c00a0098080070048010f2c4, 0x1740e42701781601200c00b00a0098080070048010e2ef, 0x9404c1701600f00e00b80a0098050010b2f1, 0x1741780f80d00c005004072fb, 0x1f417c1e01601400e80e00c00a89300, 0x17415c1240941600f00e00c80a0098050048c313, 0x17c1340900880805315, 0x2802402202000c00a0080070048010a345, 0x2742041741600d00b80b00a0098080070060048010e355, 0x17c15c1241600e00c80b00a0098080a372, 0x2782700700480385377, 0x16c12406c04c1701600f00d00b80b00a0098050010e387, 0x2742242000c00880806388, 0x2742001681601501200e00c00a0088080b389, 0xa40f80d005004853b9, 0x17c15c1241000c80b00a009808093c1, 0x27827016813812007004873c2, 0x26822816816013812805000883c5, 0x17416c15c09c2601781601381200c8090088080048038f3c9, 0xec0f009007004801063d3, 0xbc08c03c00c04853d4, 0x2701601200e00d00b00a0070048038010b3d5, 0x27013012011807004803801083d6, 0x6405404402400da2004803801093d7, 0x27c2400c00b00a809808808083d8, 0x1741541141c80d00c8070050048010a3d9, 0x17c1580b00a009801000873da, 0x2740f40c42502200a008073db, 0x2701601200e00a0070048038030010a3dc, 0x4042742441741200e00c00a883ea, 0x17c27017013012007004803801093ed, 0x13c0e40bc03c1781581400c008893f2, 0xf40c42502200c80b00a005004893f8, 0x5403c1781601405426, 0x2682602201681501381200e00a0098a42c, 0xda281781601581400d80d00c00b0090080048010e430, 0x2e416415c2f80700506434, 0x2741741242282081681287437, 0x2841042580d8443b, 0x2cc28414c09c2c02402281781581500d80d00c0088e43d, 0x27c2442142681681501207440, 0xec0e40d40700480106443, 0xf40bc08c0841100700487445, 0x40416c110070048010644e, 0x1dc15c1240e80e00b80a0098080944f, 0x17c0a00980900880806451, 0x13400c2701781601581501200d80d0090080070048010f457, 0x27c2441442701781681501200e00c0098070048010e45e, 0x2740f40c41501401281081000e00b80a0098080d461, 0x27417c1741681601200d00c00a0088080b463, 0x2741681601401280d00c00a0088080a469, 0x40416c1600e00c0098070048010946b, 0x16c178170070048546d, 0x27416415c0c40941200e00c80b00a00980800700500480100091470, 0x29c29415c11c2f80506475, 0x21c11c1781681581280b00a0098050010b47f, 0x2742201601200e00d00a00808480, 0x25c21c1681381285486, 0x6c04c1d8070050008648c, 0x2741740941601581281200e00c80b00a0098080070050048011148d, 0x2dc15c14c11c0c80980480188492]
private def patchWords7_1 : List Nat := [0x27c1741241681280f00b00a00989499, 0x17c1601400e00c00a8098749c, 0x27417c0a41600f80e00c0098080070048010c4b4, 0x17c0a41600f80e00c00b0098080070048010c4b5, 0x24417c144270170168120070048038010b4b7, 0x27425416014012854be, 0x5404c1601180e009807001084bf, 0x17c16c0c00b009807004801084df, 0x2641741240941681601580f00e00a0098b4e8, 0x17c1340d00b80b00a009808084ef, 0x8c04c0440e80a054f1, 0x2fc17c20808800854f4, 0x27021016813812007004801084f7, 0x6c04c03c004f3807005000884fd, 0x1d416415411c0e00c80c00a009894fe, 0x2442242700700480106501, 0x2742442601681601206508, 0x25c21c168138128550c, 0x2742242400c00a8088650d, 0x17c2402001400c00b00a8080850e, 0x21c2142580b00a00980507518, 0x27422c21c050451a, 0x2742781481101000c00b0098068060050040008d51c, 0x2740e40541681601200f80d00c00b00a8098088080e52d, 0x17c1341400c00880806535, 0x17c1400c00b00a80980880808536, 0x17416c15c1200a00980807537, 0x15c12409404c2281701681600f00d00b80a0098050e53f, 0x2742642400c00880806547, 0x27424406c168160138120090088080050048c54e, 0x16c15c13c12406c04c0e80b80a0070050010008d54f, 0x264270268220178168150120070050048010c552, 0xfc09404c1781681601200f00d00b80a0098050010e55b, 0x16c15c1200a0098080655c, 0x27415c1240941600e00b00a0098080070060048010e580, 0x27422414012810855ac, 0x2741741241600d00b00a008006095c4, 0x17412c1200d00a008065c6, 0x2741241600d00b00a0098080070060048010c5d5]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0xec0102002, 0x9406c00c1600700106015, 0x2741742281781601401300d00b00a0080070010d022, 0x840d80c0040030502e, 0x17412404c1781600c00880800709098, 0x1741640941780b00a0080070048038010b0a5, 0x1241000c008007004801070ae, 0x16c15c0841200a007005070b5, 0x17815814807006005004870bb, 0x1740c40841781601100d00b00a0098070038010d0c4, 0x17416c1080c00880806109, 0x17c1741440d00c00a8080010810c, 0x2742441fc17410c0c00a8090088080070030018d11e, 0x16c1781200a00980800700408120, 0xb40941781600605121, 0x27c2441741640942701780c00a8098080070048010e124, 0x2700b00a00980700480380108138, 0x5401c0203142, 0x1740ac0941781600c0098080070050048038030010e146, 0x27416c15c0f40ec1781600c0090088068060050030020f147, 0x17c1140941600a00986149, 0x740540203159, 0x1100f00b00a8098070615d, 0x64054020316d, 0x6d1e8070040018516e, 0x27424417c278260160120090070048010b178, 0x19dc27c27417416c13c0c40841781601100d00b80a00700380300112185, 0x10c1781601101000b80a0090088080060020018d187, 0x164170110070038010008718c, 0x17416409400c1780b00a0080070010a190, 0x9406c00c0a0080070010719e, 0x17415c2302202182000d8090080070010000c1a6, 0x1ec17416c19007004801071a8, 0x27424417c0f41600c00a8090080070048010c1a9, 0x16c1641780c008808007004881ac, 0x27c27417416c2400c00b00a8088080a1b4, 0x17414c13c0c00a808808071c1, 0x1740f409406c1781601100e00c00a8070048010d1c2, 0x2741741240f40c41781601400a0080070b1c5, 0x27c16c1140d00c00a8080070048038010b1c9, 0x17416c1640842701780a0070038010a1f1, 0x17c16c0c00a809008007004801091f4, 0x27423417c16c15c1140542602401601400f80c00a00800700480112206, 0x2742401681381281201000d80c00a0098080060048018011020c, 0x17404c01c00c2601600f0098090088030b213, 0x3c2782602502480486218, 0xbc03c0f80d00c00b00800700489225, 0x27421c17c16c12c0e40c406c0542780f80d00800700600480380112226, 0x40416c15c0542602282101a8190160070060048038010f229, 0x1741781600f80e80e00c0723c, 0x27417416c0942602401600c00a0080070048010d243, 0xf80e80b8068038524c, 0xf80f00b8070038524d, 0xf80d80c0040424e, 0xf80e00c0060040524f, 0xf80d00c80500485250, 0xf80e00c80600485251, 0xf80f00c80700485252, 0xf80d80d00504253, 0xf80e80d00680505254, 0xf80f00d80704255, 0x840d80700500400306258, 0x1740941781600f80e80c0040826a, 0x2741740941781600f80d00c00a0080070048010d275, 0x17416c09c2701781600f80d00b00a0080070048038010f27a, 0x1781681380680385282, 0x1781701380700385283, 0x1781581400404284, 0x1781601400600405285, 0x1781501480500485286, 0x1781601480600485287, 0x1781701480700485288, 0x1781581500504289, 0x178168150068050528a, 0x178170158070428b, 0x27c2502202080d00b00a0088080928c, 0x17416c1641000c00880807291, 0x1200d00b80b00a00980800680609293, 0x1740c40841781601100f80d00a0098070038030010e29d, 0x27417416c13c11c1601200e80e00d00a80a0c29f, 0x25c24c1601381201000e00a0070030a2a8, 0x17411408400c1600d00b00a0098070010b2b0, 0x17416c0c40bc09c1780f804882b1, 0x1f81d81c004042b2, 0x1f81d01c805004852b4, 0x1f81d81d005042b5, 0x1f81f01d807042b7, 0x1540fc0641600f00e80e00b00a8090088070c2ba, 0x17416c1140c009808062c4, 0x19dc1740c40841781601100f80d00a0070038030010e2cb, 0x3c00c26024821804862d4, 0x17416409408400c1780c00a0070038010b2de, 0x27826823806803852e3, 0x27827023807003852e4, 0x27825824004042e5, 0x27826024006004052e6, 0x27825024805004852e7, 0x27826024806004852e8, 0x27827024807004852e9, 0x27825825005042ea, 0x27826825006805052eb, 0x27827025807042ec, 0x27826826006806052ed, 0xdc0bc16014811809862ef, 0xdc1600f00e80e00d00b00a80a0098070b2f3, 0x1642782701781200c00a8090088080070048c2f5, 0x19cc16c08406400c1701301180a0070010b2fa, 0x17c15c13c0941600c80c00b0098080050040030d2fb, 0x17c1141600c00b00980680600209306, 0x16c0ec0dc178070040630a, 0x2702602400e00c00a8098090088070a310, 0x17c1140841701600c00a00700109311, 0x2f82f02b80700385312, 0x27424416c0a42601781601200f80d00b0048030010e313, 0xa40941781601500600507314, 0x2f82e02c80600485316, 0x2f82f02c80700485317, 0x2f82d82d00504318, 0x2f82e82d00680505319, 0x2f82f02d8070431a]
private def patchWords8_1 : List Nat := [0x2f82e82e0068060531b, 0x840440140a0070531c, 0x1640340f00e00d80b00a8090088070068060c31d, 0x234260148110108100068060831e, 0x1641040c40a41480f00c80980509320, 0x27426404c1281101080f80d00c8080068050c326, 0x16c0542702301781600b0070048038030010c345, 0x17c1741680d00b00a00800108355, 0xd41901800f80e0090080070060040a360, 0x27417c09c1a81901200f80d00b00a0080070050048010f366, 0x17c1740941600c00a0080070048010a36b, 0x27417c1741601200d00c00b00a8088080b372, 0x17c15c13c0ec0dc09404c1601480c0088068060050020f3b4, 0x1141681601301201180f80d00c00a8080070048038010f3b7, 0x2f82c00f80c004053bb, 0x2741681501201000f80e00c00a8098088b3bc, 0x10c2502402302001781601400d00c00b0090080048010f3bd, 0x942602502201781600b00a0098088080060c3c5, 0x26406400c27009008007001083c9, 0x16c11c0a809008807004073cf, 0x2441642701780c00a8090080070048010b3d3, 0x4041740841600a053d7, 0x17c10c27012007004803801083e2, 0x26424417414c0f42701680d80c00a8080070048010e3e7, 0x19cc0c40bc00c1701301180f80e00d0070048010d3eb, 0x17c1741640f40940880807407, 0x2782601701100700680400108421, 0x2542402180e00c00980800700109427, 0x6c04c0d80c00b0542c, 0x26416c11406c2782102001701300f80e00b80a80a0070038011142d, 0x2742441641781681200b00a0098080070048c430, 0x2742781501081000700680408435, 0x2c417414c144278248218070048018010b43d, 0x1741641781000f00e80e0070068050a43e, 0x23420c2601781601400700500489441, 0x17c16c0841600d00b80a0070060038030010c442, 0x16414413c03c1700700500480109443, 0x5403c00c1601401186447, 0x16c1580f00d8070040644a, 0xbc0f80d0050048544d, 0x22c21c2500504455, 0x2242700a80900880700487457, 0x12c11c0a80900880506459, 0x1781600f00e80e00b00a8090088070068060010d45c, 0x2f82c80e00c00a8070050048845d, 0x17c1640fc0940c00a0080070048010a45f, 0x24c23c2400d80c00886468, 0x17c14c13c0f40a40c00880808475, 0x2741601400e00d00c00a00800109479, 0x2742001201000c00a0088080847a, 0x17c16c1140841701600c00b0070010a47b, 0xf3c1781700c0088070647c, 0x27417c1641140941200d00a0088080060000c47d, 0x1781400f80c00405481, 0x17c1241680d00a00800700480109483, 0x27c2602482000e00c80a80980809485, 0x6c04c03c02c01cf38070748b, 0xb40940c0060040548d, 0x27c2140ec0940a0548f, 0x274244164278260178168120070048a490, 0x2301781581301281200b00a80a09493, 0xf41100e80e00c80b00a80a0098070048b4ac, 0x21c17816815810806800874b0, 0x19cc06405400c17013011807001094b4, 0x17c0a400c1701601401301180f80e00d00c00a807004801104b5, 0x274264168138120110100050048008a4b6, 0x27424417c1641681200c00a8090080010b4b7, 0xbc09c03c0f80d00c004874b9, 0x17c1400c00b008808004003084ba, 0x1781380f80b803854c0, 0x5f80f824c3, 0x1781480f80c804854c7, 0x1781500f80d005054ca, 0x1781580f80d844cc, 0x1781600f80e006054ce, 0x1781680f80e806854cf, 0x1781700f80f007054d0, 0x17c1640941680c00a0080070048038010b4d3, 0x27426c1201000c00a008808084e8, 0x1f81d80f80d844fa, 0x1f81e00f80e006054fc, 0x27c2741740f40c42601781601401000e80d00a0080070f501, 0x2782601781681601400700488502, 0x23c0bc03c2602402180c80c0098090070048010d50a, 0x17416c1600600405514, 0x2781780f83519, 0x1d81d00b00a0098050008751d, 0x21c15c14c1681381201000d80c80a0098080048018e520, 0x2782380f80b80385524, 0x2782400f80c00405527, 0x2741741781681601400d00b00a0098080070010d529, 0x2782480f80c8048552b, 0x2782500f80d0050552e, 0x2782580f80d84530, 0x2782600f80e00605532, 0x2782680f80e80685533, 0x1741441680e80d00a06535, 0x19dc05401c3539, 0x2742382201681381201007541, 0x17c1641142782600900600108542, 0x2700700480380300180107545, 0x17c15c15413c0c00b00980880809549, 0x2742782382201781681381201009550, 0x2682601781681601200a80900889551, 0x27423c17c1640942782401501201000d00c00b00a80880800700480393553, 0x16c1781500500485555, 0x2f82b80f80b80385556, 0x2782501781500505559, 0x17c1642782601700a8090080070048038010c55f, 0x2f82d00f80d00505560, 0x1641541700700380106561, 0x2f82d80f80d84562, 0x2f82e00f80e00605564, 0x2f82e80f80e80685565, 0x2f82f00f80f00705566, 0x21c2081681381281100d80d0088956c, 0x270260258178168160070030010956d, 0x17415c1042c02402282000c00a8080070b572, 0x16404c00c1700700106573, 0x2782601681601201180f80d8060048a580]
private def patchWords8_2 : List Nat := [0x2782701781700705581, 0x2782381781380385588, 0x278240178140040558b, 0x278248178148048558f, 0x27c27417416c0f40c41781600d00a0080070010d591, 0x2782681781680685592, 0x2782581781584594, 0x2782601781600605596, 0x19c80382597, 0x1cc00002598, 0x17416c15c1780600500487599, 0x17415c178068060050048759b, 0x17c16413c03c278260170090070010a59c, 0x2740f40c41601401280d00a0080010a5a0, 0x1641701381100b809008007001095a2, 0x6c04c03c004f3807000875a3, 0x26425c0b80a009008005004885a4, 0x2f82c827824804855a5, 0x2502000d00c80b008808005003095a6, 0x2741681601481280d00c80c00b00a8088080050030e5aa, 0x2f82e027826006055af, 0x1781601581380f806003875b0, 0xeec05404c03cf3807006875ba, 0x11d804025bc, 0xf40e80e00c80b00a80a0098070060a5bd, 0x16c15c0ec04c1781601480c8090088070040c5bf, 0x13411406806045c1, 0x2f82780f835c3, 0x2f82f027827007055c9, 0xf04f0804035ca, 0x17c1541141180c00b009875d7, 0x19f59f803835d9, 0x1d15d1800035da, 0x1fb800025dd, 0xee004025df, 0x27421c20c26806806065e0, 0x120d21004035e2, 0x27826006806004804065e4, 0x640540f00b009807001075e7, 0x12417815005004855e9, 0x17417816006806004065eb, 0x27427826006806004065ec, 0x27426c2600e00c00a809805085ed, 0x11c11415805045f9, 0x2782600f80e80e00c80c00408600, 0x64014070360f, 0x17416c14c10c1781100b80a8090050a610, 0x16415c1540e00d00b00a0098060050008b613, 0x5404c00c0f00b00980707619, 0x6404c00c3621, 0x1781681600700685627, 0x15c13c178060048562f, 0xa408c0440f00b80706630, 0xe40a40941781500506631, 0x1141781680700680506632, 0x2581781601400b00a0098070050010008b636, 0x2742782600700680406637, 0x2601781601200a80900880600209639, 0x2702101681381200b00a0098070048010b63d, 0x2702580b00a0098070010763e, 0x2d82d00d00b00a00500087643, 0x6c04c03c02c01cf38070050030008a644, 0x6c04c03c02c01c004f380700089647, 0x2e42842f8070464d, 0x28c2e02c00600400186651, 0x27416415c2782580d80d00a8090088068060050020018f652, 0x2140fc06c1600f00e80e00b00a80900880700500300100090659, 0xb408c060048465b, 0x17c1700f00b00a8098070765c, 0x16c11c10c170070565d, 0x20c278178170070068040765e, 0x1681600a8090088070068060020965f, 0x1ec16c15c0700500400300100089660, 0x1701380700380300106661, 0x16c1580700500400300107664, 0x164178148070050048666a, 0x1641041780704673, 0x1641781580700505674, 0x164124014178158070667a, 0x16c1781580700405684, 0x12c1781580700505685, 0x2782402200b80a0080060040868a, 0x2a42941741240700486694, 0x27c2641741200d80a8090088068060050048020d696, 0xf80e80e0070068569d, 0xac09c050369f, 0x15411401417816807066a1, 0x27403401427810808807004086a2, 0x1d807005004003001000876a5, 0x6c1d807005004003000876a6, 0xa408c17816006003866a7, 0x1f01d807003001056aa, 0x26423c27805046ab, 0x17816815007006806004876b4, 0x15411417806004056b6, 0x6c04c00c17816014066b7, 0x16c15c17807006806005004886b8, 0x17416c11c17804056c8, 0x1781600f009007006804001086ca]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1 ++ patchWords8_2
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0xf40c41601200e00c80b0098070048a001, 0x6c0700480104003, 0x94010200b, 0x27404c00c0e00d0070010700d, 0x27417416c0f40ac080070048010900f, 0x17c17400c2700700480107015, 0x54070010301b, 0x2741740ac070048010008701c, 0x27419417416c0841a01780e00d00a0070060048010e021, 0xcc00c0f00700380306022, 0xb41600f00884025, 0x25c260230228160148128038030020a026, 0x27417c17400c0700480107028, 0xb400c0f0302c, 0x1f41a80e00c00a80106062, 0x1fc1741542700d00a8070048038010a068, 0x17c16c278270268228070060048018010b073, 0x1741540d40e00a80700480100089078, 0x16413c0500084096, 0x16c00c0f0070048038010709a, 0x2741fc1542501781600d00a8080060050018010d09e, 0x40416c1f0190070048010709f, 0x17c0b41700f009801860a2, 0x2741781700e00d0070060048018010a0a4, 0x27416c0e400c17807004803801090a5, 0x2742602201681601201180b8080010008b0a7, 0x1fc17416c1541240d00a8080070048010b0a8, 0x17c16c0a807004801000870a9, 0x27416c06c1780d007001070aa, 0x1fc17416c1541240d00a0080070048010b0ad, 0x27416c0ac06c17807001070ae, 0x27415c14c0e40ac178168120070060048018010d0b0, 0x2941142500d005050b3, 0x1dc16c1e81e01780e80e00a0080070050040c0ba, 0x27421416415c1540bc2600e80e00d00a80a0060050018f0bb, 0x2742641301201180c00a8050010008a0bd, 0x2e42741641701681000e00c00a8070060048018010e0c0, 0x2602502201681601201180a8050010a0c4, 0x27825016813812005004870cc, 0x2ac2840703104, 0x2741741000e00c00a80700480109105, 0x26424c17416c1542701a01601581300e00d00a80700600480111106, 0x15c14c1200f00700480107107, 0x17c2700e00a8070048010008810c, 0x2742201681201000e80a00808116, 0x27416c06c00c1780700107119, 0x1dc16c15c1241e81600e00a8010008a11a, 0x17c0ac070010411e, 0x27416c12406c178160070010811f, 0x27417c16c00c0e00c00700480109123, 0x940e80e00700680206124, 0x2e427417c1641701680e00c0070060048018010d128, 0x27416c06c1781600e0070010812a, 0x2dc2ac12c178070050612c, 0x2741601481281180d00b80a0080040030010008d130, 0x2641fc17416c1542702201581300d00a0080070048010f132, 0x1541441700700380106135, 0x1dc16c15c0e80e00b80a00980809138, 0x17c1240f408c0540f8613d, 0x17416c0ac270260178160070060048010b142, 0x2741740f40c41601401200d00a0080010b146, 0x1742781781681500f00680408162, 0x2782701681200e80a00700488165, 0x16c0340140f0090088060048816c, 0x4c0440141781680700600388170, 0xf40b408c3188, 0x1701100700480380106196, 0x27425022016815012010071a2, 0x17416c11c10c09c0a808001081a5, 0x1dc15c1681600e80e00a0098080040008b1b4, 0x2741501201000e00c00a801081c9, 0x1f019007004803801061db, 0xc1405404cc2006800861de, 0x17c1240840540f80e00d00b80b00a80a0070c200, 0x1741641680d00105218, 0xc40a40700480105220, 0x2702601781681601481281180b80a0070030010d224, 0x17c1641041680b80b00a80108225, 0x17c2701701180700480380108229, 0x16415c06c1000e00c80a0098080070050040030010008f243, 0x27417c16c1700d00a8080070048010a257, 0x1741241781680a8070010725b, 0x16c03400c0f0090088625e, 0x2a40a40700480105262, 0x27417c2601701680c00a8080070048038010c263, 0xb41680f00884264, 0x17416c16408406c03c178070060018a270, 0x15414c13c1600f00e80a8090088060050018c2a9, 0x26417416c10c044270200160130060a2ac, 0x20c10c2601700f00b80a0090088068040008c2b3, 0x2742540e00c00a852c0, 0x1640b41680f008806862dc, 0x1c417c1701180c80c00b0088080070048040030018e352, 0x2601781601180a80900880600189368, 0x6c0140700084370, 0x27417427826017806005004083a3, 0x27416c114240218140118100068060a3b2, 0x2542140f80e00c00a809873b8, 0x21c20c27007003853d1, 0x9c1680f009008806806004801893e9, 0x25c21c0840b8442d, 0x21c2701781680a80900880700689444, 0x21c2782700700385454, 0x1641581500b00a00980700500089474, 0x2742282080c00a801064d5, 0x6c05404c07044f0, 0x1741541780600405521, 0x2741fc1f41741641080f80e0098060018b534, 0x540141e01c01980706584, 0x1240f408c0841e80f80e804885b6, 0x2e02c027826024022821804085c5, 0x17815807005004055d8, 0x25c21c0842600e85605, 0x2742601781681601200a8090088060040018c611, 0xf40bc08c1100e80a80700488616, 0x124178170070048562d, 0x12c1241780704642, 0x26c25c0b80a0090080060050048018a695, 0x2782700e80b80a007004876ac, 0x15c11c17806803856d8]
private def patchWords9_1 : List Nat := [0x4042742641741440a8090088060040018b6db, 0x16410407003046df, 0x17c10c0f809008801000876e0, 0x2e82b80e80b80a80a007076e2, 0x17417816806806005066e5, 0x16c1781281100c80b80a8090088070050b6e7, 0x16c2782602401781600f009086e9, 0x540140f80e00c007066ec, 0x2640b42201700f00a006804000896ed, 0x2602400a809008806004001886f3, 0x2702480a809008807004801886f5, 0x9c08c0f00700385700, 0x2740c40bc0940142601281181101081000f00d00b00a00980680600513703, 0x27426416415c0700380300108704, 0xb42602081700f00a0088068040008a707, 0x240142782600f00c8090070068970a, 0xa40940f00484710, 0x25c21c0b80a80900880680508711, 0x17c1142402302181400680608713, 0x2ac2a40703716, 0x22416404c2781100f80e00c80c00a0098090080070068f717, 0x214260178160120060020771b, 0x12c0f00a0098050571c, 0x2f4214174278268240228178040971d, 0x2640f00b80b00a0090080050048008a71e, 0x1641240b40f80e00c80c00a0098090080070068050e71f, 0x1641780c80980800700680500389721, 0x2242140f80e00c0098080070068050a722, 0x2042780700680605724, 0x2742042780680605727, 0x551e0068040008572f, 0x26c20c2782602580b80a0080070060048b735, 0x2e42f82d80700505739, 0x2a42f82f0070048573f, 0x2a428c0700484742, 0x2ec2f82d80700405743, 0x26410c044278270200178160120100060b745, 0x15413c1780600405746, 0x1641240141781180c80980800709748, 0x264278250178168138050048874a, 0x2702581201180a00980700108752, 0x2742240c00a80885753]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x1601001, 0x101002, 0x741003, 0xf40540983004, 0x641006, 0x9406c0c0098400a, 0x17c0540d00b80b00a0098080800b, 0x264278138110100068050048800d, 0xe00c00a0098018500f, 0x26424c17c16c11c2701701080e00d80c00a80980880680480211015, 0x27424414c12c06c2081781681200e8088040c01b, 0x27c1581281101081000b00a0098901c, 0x16c06c170130401f, 0x2742600e80e00c00680600408021, 0x8c04c00c0f00185022, 0x27c17c0b00a00980806023, 0x2702301781681381200d00a0080048030018c024, 0x1781700383025, 0x26417c11c0a4278270170168098068048b026, 0x17416c1180c00980806028, 0x5403400c3041, 0x1780c00980680500386042, 0x17c16c11c0a409c2700487046, 0x1781681081000d0090088080804e, 0x29c17c16c15411c068050705e, 0x1dc15c14c11c048018605f, 0xf408c00c0980800186062, 0x17c16c09c04c00c1700c00a8088050040b065, 0x2dc15c14c11c0480186067, 0x2740541681501200d00a8090088080a068, 0x40427416c1442c01700c0040806a, 0x17c144124270238210170168050008a06b, 0x1f41d406c198406d, 0x16c14c1700f00b80b00400088070, 0xb409408c3073, 0xec0c41701481105078, 0xc1781000d00a00980880800189079, 0x4041740e80d0088507b, 0x2ec13c2400f00c00b80900408081, 0x17c11c0f80e80d00b80a8098088018a082, 0x2781101080e00c00a0098080050048038b084, 0x2542441fc16c1441880c00a8088080068050008d085, 0x8c06c0f00b0408a, 0xf408c00c0c0098508d, 0xf408c00c178098508e, 0x4c00c0d00b00a00506092, 0xa409c08c0384098, 0xe409408c1200a0098080068809a, 0x1dc1b81a00e80b80a0080709d, 0xf40a40f8050048040609e, 0x27c27417c16c11c08c2601201080f00b8050048040e09f, 0x27417c16c00c2602081281200f00b80b00a0098068020f0a5, 0x27c17c1201180a809008808080a8, 0x27825006805004850a9, 0xb408406830aa, 0xa409c09405004850ab, 0x2742642780c8098080068050040008a0ad, 0x2742640f40e408850ae, 0x2742780f80e80c006804070b0, 0x17c04c00c1a01701580b00a080bb, 0x1fc1c416c14413c0e80b80b00a80a0080b0bc, 0x9c09404430c0, 0x2642382200b80b00a008070c4, 0x27c2241481281100b00a0098040008a0c8, 0x26404c1781701481281181101000b80b00a0098050040f0ca, 0xa408c1700b009850cb, 0xe80a006805003802060cd, 0x17c0e409408c1701180a009808090cf, 0x2742640440c008808060ed, 0x1bc19c0b00a009805000870f4, 0x1d41bc0543104, 0x27417c2c02781581501080f80e80b8080040018008e106, 0xec09c0f8050410c, 0xf40ec09c0880400086111, 0x2640442780c00880800380088114, 0x1fc0541a00d00b80b00a0080811a]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x0]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 12)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 541 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 104403488 0 ps93 [(11, false)] 2015 c93_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c93_n12

private theorem c93_n12 (h0 : CheckpointCase_c93_n12.chunkGoal0) (h1 : CheckpointCase_c93_n12.chunkGoal1) (h2 : CheckpointCase_c93_n12.chunkGoal2) (h3 : CheckpointCase_c93_n12.chunkGoal3) (h4 : CheckpointCase_c93_n12.chunkGoal4) (h5 : CheckpointCase_c93_n12.chunkGoal5) (h6 : CheckpointCase_c93_n12.chunkGoal6) (h7 : CheckpointCase_c93_n12.chunkGoal7) (h8 : CheckpointCase_c93_n12.chunkGoal8) (h9 : CheckpointCase_c93_n12.chunkGoal9) (h10 : CheckpointCase_c93_n12.chunkGoal10) (h11 : CheckpointCase_c93_n12.chunkGoal11) : ReplayGoal 104403488 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps93) permsOK93) (by decide)
    (fun v => CheckpointCase_c93_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c93_n12.chunkGoal0 ∧ CheckpointCase_c93_n12.chunkGoal1 ∧ CheckpointCase_c93_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c93_n12.chunkGoal3 ∧ CheckpointCase_c93_n12.chunkGoal4 ∧ CheckpointCase_c93_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c93_n12.chunkGoal6 ∧ CheckpointCase_c93_n12.chunkGoal7 ∧ CheckpointCase_c93_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c93_n12.chunkGoal9 ∧ CheckpointCase_c93_n12.chunkGoal10 ∧ CheckpointCase_c93_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c93_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
