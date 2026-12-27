import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps94 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 5, 4, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 3, 2, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK94 : ps94.all (permOK (FixedA 106500640)) = true := by decide +kernel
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

private def c94_n12input : List Nat := [0x2300010290002016000401c0008224001006200201220040214008140401042080201410041022008104401100280200450044006008200c01008180204208040141008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0x21040200a080420110081022010104402100280400450084006010200c02008180414008080841010028202100840404108080121010801202080240400848084005010008a020c0020414004081400810180102100820408104080820810802102080420402084083080008, 0x180104100820808104100820820802104080420802084102a000102a00020c2000411400081180010188002029000402a000802c00100380020448004110800805080104110020062004200c00820180100830020501004022200802440108028020105004010a0080a02010, 0x830040501008022201002440208028040105008010a0100a0202021040400a080820110101022020104404100280800450104006020200c04008180814008100841020028204100840804108100121020801204080240800848104005020008a040c0020814004101400820, 0x24208100241010048200109040800a08001141018004202800840280108030021020104200820840802108080421002084202a000202a00040c2000811400101180020188004029000802a001002c00200380040448008110801005080204110040062008200c0102018020, 0x580080070010089002022100400a1008082201000c4020401804040300801060100a0202004440400488081005010020a020021404014040804208100141020402204020440802088102005020008a040800c08040181001030202801040108208005041020108200821040, 0x800c10040182001030402801080108210005042020108400821080024210100242010048400109080800a10001142018004402800880280110030022020104401020880104110100422010084400410880540008054001018400202280040230008031001005200200540040, 0x5400100540020184004022800802300100310020052004005400800580100070020089004022100800a1010082202000c4040401808040301001060200a0204004440800488101005020020a040021408014041004208200141040402208020441002088202005040008a080, 0x14042004208400141080402210020442002088402005080008a100800c20040184001030802801100108220005044020108800821100024220100244010048800109100800a20001144018004802800900280120030024020104801020900104120100424010084800410900, 0x280140030028020105001020a00104140100428010085000410a005400200540040184008022801002300200310040052008005401000580200070040089008022101000a1020082204000c4080401810040302001060400a0208004441000488201005040020a0800214100, 0x40304001060800a0210004442000488401005080020a100021420014044004208800141100402220020444002088802005100008a200800c40040188001031002801200108240005048020109000821200024240100248010049000109200800a40001148018005002800a00, 0x80428000485002004a00200940002128010015000022a003000c00500180050030006006004020c00204180020830020086002010c005400400540080184010022802002300400310080052010005402000580400070080089010022102000a1040082208000c41004018200, 0x1480800150100016020001c04002240800884100028420020884000310801006100100c2000418400280880011110001222004014400082880008510005012001082400050480100890008112000822400801480002290020032001006400040c800a005000420a000141400, 0x401042010208400441084004210200842010108401021080044210800442040088404011080202210010442000188420009082001210100242004048400209080021210001242000148420005082000a1010014201002841500200150040061008008a010008c02000c40400, 0x80028208005040400a08010141000428200025040002a084000c10400182040030402006083000210500042050008406001082200210140042014008410401081080210050042006008404201080140210018042100808404101080120210802042080408402081084008210, 0x50082006010404202080440410048082005010400602084020410204082020810400902084010410402082010410420042082008410081082004210400442080018410800882040110402022080204410008882100090408012080802410040482002090400052080006410, 0x280c10008180801030080206004040c00208180011030000a060000c0c10004181000830080106002020c001041800108300009060000a0c10002181000430080086008010c000821818002082800410280082030010411002080a00410220082014010410402081080410, 0x18000c0880018050003011000600a000c08200180840030028006003000c02100180220030024006002800c00300182010030102006010400c00480182008030201006008200c00840182004030200806008100c00420180044030001806080080c010101801020300044060, 0x8008240401048020209002041200088240005048200109010021201004240080848004109000221200014240001848200089020011201002240040448002089000211200012240001448200049020009202001240200248020049000209200021240c0001814000301400060, 0x41180c00048140009014001201800240880048050009011001200a0024082004808400900280120030024021004802200900240120028024003004820100901020120104024004804820080902010120082024008404820040902008120081024004204800440900018120, 0x480180050030006006040200c02040180208030009006040100c04020180104030200406020080c00810180022030200206010040c00808180081030200106010020c010041800808300041060000a0c08002180800430040086001010c00082181000230100046004008c0, 0x80405002080a00090140400828040105001020a02002140100428008085010008a00401140400128040025002004a000209404000a8040015001002a0180006028000c0280018030003011000600a000c02200180140030104006010800c00500180060030042006004400c0, 0x80109008021200204240008848080089004011202001240100248010049000209202000a40200148010029000405200020a400005480800190080032004006400400c806000500a000a0060014022002800a005008200a00840140028028003005002100a0012014000c0280, 0x4001a0010034014001800c003000a006002080c02004180200830001106001010c00102180000630080026010002c010005800400b006000900a001200a002400c00480440090014012010402400280480030090021012002202400140480018090100812004102404010480, 0x58032900806508100ca0420190224032014806490080c86010190902032024406420180c80130190601032082206408240c80848190019032040a06402140c82018190103032000e06428028040205001040a01002140004428004045000408a010009402000a804000d00, 0x7053600006720000cd2000198c00033840006648000cc3000199100033120006702000cd0400194840032188006425000ca0600193020032244006444800c80b001900e0032602006490400c9048019045003201a006508200c89040191108032809006405200c880c019, 0x301005248200a4824014822802900d005284100a44820148884029404805202900a4406014802c029480405284080a5021014811202900a405248040a430081484810292022052100c0a40098148300829041105201220a408241480848290205052010a0a4100c148081829, 0x122092100c12400982483008490411092012212408242480848490205092010a124100c248081849000709360000a7200014d2000298c0005384000a6480014c300029910005312000a7020014d040029484005218800a4250014a060029302005224400a40580148070029, 0xc2000932400126180024c88004989000938100126820024a4200490c400921280125030024891004930100924820124824024822804900d00928410124482024888404940480920290124406024802c04948040928408125021024811204900a409248041243008248481049, 0x30101124820224824044822808942081122410224442044a02408901481122030224016044a40208942041128108224089044805208924021121804224240844840308900261120c0222408244480848890205112010a224100c448003889b0000939000126900024c600049, 0x101821200b0425201084a1021094084212044842490088486011090902212100c42400988483009090209212040a424021484d800089c8001134800226300044e10008992001130c00226440044c480089c0801134100225210044862008909401128180224c080448910089, 0x20941202128240815048042a090403412000e826c00084e400109a4002131800427080084c90010986002132200426240084e040109a080212908042431008484a010940c02126040424488084980810924102124120424114084a1041091208212221042501208480a4109, 0x91004131200827020104d04020948404121880824250104a060209122041202c0824038104980820924104124120824114104806820912084122210824052104880c20948044128408825021104811220900a44124804824300904848120908064120c028241045048048a09, 0x42088122411024442204a02440901488122031024016204a40240942048128109024089204805240924028121805024240a04840340900268120c030241046048104c090109812040b0240216048201c0900078136000827200104d2002098c004138400826480104c300209, 0x260620c020c41044188048831020906202120c40064188102831008506208060c4040c188003831b0008139001026900204c60040992008130c01026440204c480409c080812908102431020484a040940c081224410240382049808409241081241210241142048068409, 0xc4006212800c50300189810031122006222400c482801880b003100e006260200c49040189048031045006201a00c50820188904031110806280900c4052018880c031005806290080c5081018a042031022406201480c49008188601031090206240440c40488188403031, 0x2240a20148144900828860105109020a24044144048828840305100260a20c02144104428804885102090a20212144006428810285100850a20806144040c288003851b00006390000c6900018c600031c20006324000c6180018c880031890006381000c6820018a420031, 0x205122010a244100c48808189100071236000147200028c90005191000a34100144250028a06005130200a22440144448028905005101600a201c0144c04028920805120900a208a0144034028a10405112080a2221014501202880a405110180a200b0145081028a042051, 0x20a012202c0244038048980809124101224120244114048806809142081222410244442048a02409101481222030244016048a1020914084122044824402904892010910c02122120424480884880910910806122004c244180448820889100911220412244042448800c891, 0xc022221204444808888809111100262220c02444104488804891102092220212444006488810291100852220806444040c888003911b0001234800247080048c90009186001232200246240048e040091a080122908024431004884a009140c012260402444880488890091, 0xa4002231800446480088c30011191002231200447020088d0401110c40222128044503008898101111220222224044482808880b011100e022260204449040889048111045022201a0445082088890411111082228090444406088802c111420422281084440890888052111, 0x45014201a028508205089040a111081428090284052050880c0a10058142840828502105081120a100a4142480428430085084810a12022142024428420185080130a10601142082228402445081048a10109142003228408145080428a104031420206284001c50d800111, 0x60144208228840245108104a21010944200328840815108042a2104034420206884001d10d8000a1a4001431800286480050c3000a191001431200287020050d0400a10c40142128028503005098100a11220142224028482805080b00a100e0142602028490405090480a1, 0x91004431200887020110d04022148404428180884c08110891022111204424140884058110807022130104424820884824110806822142084422410884442110a024221014844200b0885081110a042221022444201488849009108601221202244202448842019108013221, 0x1208842221108501221080a4421101884200b1085081210811242100a48424805084300a10848142120228420245084201a108013421060184208230840246108104c21010984200330840816108042c2104038420207084001e10d800221a4004438400886480110c300221, 0x209028280905040520a0802c141480428284085043008a08481141002628201225040064a0808194100072836001086480210c3004219100842908108431021084a042140c08426041084488210889042120a084202c10840382109808421241084241210841142108068421, 0x78836000906440120a4202410c4048260409044481209050241016048201c0904824120888424140484820290904016120a10224140844820148904808920809124100264820412904042520800ca4100854820806904040d208003a41302028222405048280a09808141, 0x263020c026041044c08104981010930200326040814c082019810103302000e60521022098104411220882224110482822080b044100e08824821104114220890444111088828091104406220802c44124028824045104048a208403441002688204131040066208081c41, 0x122c02100d804009b008208e010091c0204138040427008201e010103c02000f806c000c0c900181910030290806042500c09810181122030241406040580c08070181301030248206048240c0a104181110830220306040160c0a042181022430201486043008c08481181, 0x507200060e6c00300e1006019100c031201807020300a42060140c0c02604180448830088906010160c02602180490430090486010450c0201a180448230088846014048c020291804406300802c6014204c02810980408930080526012402c021805804240b009011601, 0xc007240400e440801c811003900a007200c00e480401c8808039041007201200e401401ca004039100807204100e404201c8024039001807280080e420101c8102039008407200480e480081c8401039040207202040e400881c8003039040107202020e402041c8004839, 0x1020b2004416400182c820085902010b2010216400242c800285900030b380000e680001cc800039300007310000e520001cc200039240007218000e608001ca10003912000720c000e604001c8880039090007301000e502001c9040039404007210800e411001c80a0039, 0x9000b3010016502002c904005940400b2108016411002c80a005900c00b2404016440802c811005900600b2402016440402c820805900900b200a016500202c880405902080b2021016401202c800c05940040b2100816408102c804205900240b2400416420082c8201059, 0x208132021026401204c800c0994004132100826408104c80420992002132100426410084c80810990022132000c26408044c80048990005132000626700002cc80005930000b3100016520002cc20005924000b2180016608002ca10005912000b20c0016604002c8880059, 0x3000133100026520004cc2000992400132180026608004ca10009912001320c0026604004c88800990900133010026502004c90400994040132108026411004c80a009900c0132404026440804c81100990060132402026440404c8208099009013200a026500204c8804099, 0x4040232108046411008c90101191020232044046401808c90081191010232082046402408ca0041191008232041046404208c80241190018232800846420108c81021190024232400446420088c82011190102232080246404048c80049190005233800026680004cc800099, 0x200215210042a410085480810a90022152000c2a410045481008a9010115201022a400245480028a90003153800046680008cc8001193000233100046520008cc2001192400232180046608008ca10011912002320c0046604008c88801190900233010046502008c9040119, 0x820015284002a448005483000a9810015222002a4240054c0400a9408015241002a501005484200a9044015202802a403005488100a9022015200c02a480405488080a9041015201202a500205488040a9020815202102a4012054800c0a9400415210082a408105480420a9, 0x14045201808a40881148030229101045208208a4024114a004229100845202108a40121148402229020445201088a48009148401229040245202048a40089148200a29020145201028a4001514e0000a9a00015320002a4c00054c4000a9480015308002a490005486000a9, 0x8485200490a4800a148401429040285202050a4001a148200c29020185202030a40206148004c29000585200070a7000114d000229900045260008a6200114a400229840045218008a6080114a10022912004520c008a60401148480229808045280808a42101148220229, 0x40129201025240014a4c800429300085248010a43002148900429110085301010a50102148420429044085202810a4030214881042900a085200c10a48042148808429041085201210a4014214a004429100885204110a40422148024429001885280090a42012148102429, 0x1014920012924001524c800149300029310005252000a492001490c0029304005250800a48300149110029212005260200a4a040149404029210805240180a49008149041029200a05244020a48104149010829200305250010a48402149200229210045240408a48003149, 0x48004930800924300124c10024912004920c00926040124888024940804928080924210124822024901404920440924018124880824904104920120924014124a0042490048492100892408112480422492002492100492410092480812490022492000c9241005248100a49, 0x10231200446240014c4980044912008922201124240224a04044940408921081124404224820844900908928011124402224802444908048920109124800a2484014490102892000d1241006248080c49008189200131240016248001c49c0004934000926400124c400249, 0x300031310006252000c4c200189240031218006260800c4a10018912003120c006260400c48880189090031301006250200c49040189404031208806240300c48110189006031280106244020c48104189010831280086242010c48102189008431240046242008c48201189, 0xc00c130401824480304c0806091100c130101825020304904060900c0c12202182410430480486090050c12801182440230480846090048c12800982420130481026090084c124005824200b0480816090006c1208038240407048040e090005c1380006268000c4c800189, 0x22016202402c402805880300b1201016220202c410405880480b1005016220102c408205880840b1004816200302c400905890010b1010216200442c410045881008b1010116201022c400445880048b1000516200062c7000304d0006099000c131001825200304c200609, 0x11002a241005444080a8809015100a02a200c05448040a8880815100502a220105440820a8808415100482a200305440088a8808095100112a200125440014a8d0000b1900016260002c4480058c0800b1110016301002c482005882200b1014016201802c480805888100b1, 0x3c434000644c000c88300191810032222006441100c89010191102032204406440280c88030191201032220206440240c88804191020832200306440810c88012191200232202046440088c88200991010132201026440044c8800499100053220006644c000a89200151, 0x2010c82202190408232080246410022c820103904000f2098006212400c42220188501031084206210440c422041884088310809062100a0c4200c188480431088086210410c428011884402310800c6212002c4208038840807108080e210081c4200238840027108002e21, 0x10002b210005641000ac810015901002b201005640100ac801015900102b200105640010ac800115900012b300002e500005c90000b9100017210002e410005c81000b9010017201002e401005c80100b9001017200102e400105c80010b9000117222019050103208030641, 0x1000c5210018a410031481006290100c5201018a401031480106290010c5200118a400131480016290001c5300006650000cc9000199100033210006641000cc8100199010033201006640100cc8010199001033200106640010cc8001199000133300005650000ac9000159, 0xf8de017b5bc02fe2f805efca80bfcd5017b73a02ff46c05fc9d80bcfa7017bd2e02fe87c05fc8f80bf89f017000192500032490006491000c92100192410032481006490100c92010192401032480106490010c92001192400132480016490001c9300018a50003149000629, 0x280020030103006010600c000c0180810030082006000400c04040180408030001006020000c02000180000033fe6005efec00bfdd4017f9e802ff37005bf3e00bff52017fb3402fe76805eded00b7e7a017f3cc02ff95805fe6b00bded6017bbac02df9d805ff0f00b, 0x1005804180b0082016000402c040405804080b0100016010002c0000058002807010400e000801c020c038001807010200e010401c0008038080807008100e000201c0400038040007000000e00060140408028041005000200a02020140204028000805010000a0100014, 0x44005804800b0010016021e02c023c05808700b008e016001c02c043405804680b010c016011802c003005808580b008b016021402c022805808480b0089016001202c042005804400b0008016020e02c021c05808300b0086016000c02c041405804280b0104016010802c, 0x21406808200d008401a0008034040c06804180d000301a0204034020806800100d008101a0200034020006800000d0018016022e02c025c05808b00b0096016022a02c025405800a80b0114016012802c005005808980b0093016022402c024805800900b0111016012202c, 0x24c06808900d009201a0024034044406804880d011001a0120034004006808780d008f01a001e034043806804700d000e01a021a034023406800680d010c01a0118034003006808580d008a01a0212034022406808400d008801a020e034021c06808300d000601a020a034, 0x41c07804380f010601e010c03c001807808280f008501e000a03c021007804180f000301e020403c020807800100f008101e020003c020007800e00d009b01a0134034046406800c80d011801a0130034045c06804b80d009601a022a034025406808a00d009401a0226034, 0x20808804081100800220000044005407804a00f009301e002603c044807804900f001201e022203c024407800880f011001e012003c004007808780f010e01e011c03c043407804680f008c01e021603c022c07800580f010a01e011403c042407804480f010801e001003c, 0x21c0980830130086026020a04c00140980820130084026000804c040c0980418130003026010404c04040980408130001026020004c0200098008011010f022021c0440234088086011008b022021404402240880440110107022020c044021408800281100840220106044, 0x45c09804b8130116026022a04c025409804a0130113026012604c04480980490130111026012204c0440098048013008f026001e04c0438098047013000e026021a04c0234098006813010c026011804c0030098085813008a026021204c02240980840130088026020e04c, 0x40b8080017008002e001e05402380a8007015010d02a011a05400340a8046015000c02a021605404280a8044815008802a010e05404180a8082815000502a0108054020c0a8001815010202a000405402040a8000815010002a010005400000a800c8130098026003004c, 0x2440b8008817011002e012005c00400b8087817008f02e011c05c02340b8086017000c02e021605c002c0b8085017008a02e021205c02240b8004817010802e011005c041c0b8043817000702e010c05c02140b8002817008402e020605c000c0b8081017000202e010205c, 0x2805c024c0b8049017001202e022205c]


namespace CheckpointCase_c94_n12
private def coreWords_0 : List Nat := [0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1501e01c3, 0x130220243, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d0360443, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143]
private def coreWords_1 : List Nat := [0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243]
private def coreWords_2 : List Nat := [0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3]
private def coreWords_3 : List Nat := [0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xfd1d63843, 0xff1d63843, 0xf91da3843, 0xfb1da3843, 0xff1da3843, 0xf91ee3843, 0xfb1ee3843, 0xfd1f23843, 0xfd1f63843, 0xef1ce38c3, 0xff1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf31da38c3, 0xff1da38c3, 0xf31de38c3, 0xf91de38c3, 0xfd1f238c3, 0xf51ce3943, 0xfb1ce3943, 0xff1ce3943, 0xf11d23943, 0xff1d23943, 0xf91da3943, 0xfb1da3943, 0xff1da3943, 0xf51e23943, 0xfb1e23943, 0xf91ea3943, 0xf51d639c3, 0xf71d639c3, 0xff1d639c3, 0xf51de39c3, 0xf71de39c3, 0xfb1ee39c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xf71e63a43, 0xfd1ea3ac3, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf71e63bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0xfb1e63c43, 0xfd1ea3c43, 0xfd1f63c43, 0xfb1ee3cc3, 0xfd1f23d43, 0x6b8c106e0844, 0x6c8c10720844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x688c90620a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6c8d50720d44, 0x6e8d507a0d44, 0x6c8d70720dc4, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x7b8e106e0844, 0x7d8e10760844, 0x7e8e107a0844, 0x7f8e107e0844, 0x738e304e08c4, 0x748e305208c4, 0x768e305a08c4, 0x798e306608c4, 0x7c8e307208c4, 0x7e8e307a08c4, 0x7f8e307e08c4]
private def coreWords_4 : List Nat := [0x738e504e0944, 0x748e50520944, 0x788e50620944, 0x7a8e506a0944, 0x7c8e50720944, 0x7d8e50760944, 0x7f8e507e0944, 0x778e705e09c4, 0x7a8e706a09c4, 0x7b8e706e09c4, 0x7d8e707609c4, 0x7f8e707e09c4, 0x758e90560a44, 0x788e90620a44, 0x798e90660a44, 0x7b8e906e0a44, 0x7e8e907a0a44, 0x7f8e907e0a44, 0x7b8eb06e0ac4, 0x7e8eb07a0ac4, 0x7f8eb07e0ac4, 0x798ed0660b44, 0x7c8ed0720b44, 0x7d8ed0760b44, 0x7f8ed07e0b44, 0x788ef0620bc4, 0x798ef0660bc4, 0x7a8ef06a0bc4, 0x7b8ef06e0bc4, 0x7c8ef0720bc4, 0x798f10660c44, 0x7a8f106a0c44, 0x7d8f10760c44, 0x7e8f107a0c44, 0x7b8f306e0cc4, 0x7d8f30760cc4, 0x7c8f50720d44, 0x7e8f507a0d44, 0x7c8f70720dc4, 0x7d8f70760dc4, 0x7e8f907a0e44, 0x7e8fb07a0ec4, 0x3686109a1044, 0x3b8610ae1044, 0x3c8610b21044, 0x3e8610ba1044, 0x3f8610be1044, 0x3386308e10c4, 0x3486309210c4, 0x3686309a10c4, 0x3786309e10c4, 0x398630a610c4, 0x3c8630b210c4, 0x3e8630ba10c4, 0x3f8630be10c4, 0x3386508e1144, 0x348650921144, 0x3686509a1144, 0x388650a21144, 0x3a8650aa1144, 0x3c8650b21144, 0x3d8650b61144, 0x3f8650be1144, 0x3586709611c4, 0x3786709e11c4, 0x3a8670aa11c4, 0x3b8670ae11c4, 0x3f8670be11c4, 0x358690961244, 0x388690a21244, 0x398690a61244, 0x3b8690ae1244, 0x3e8690ba1244, 0x3f8690be1244, 0x3a86b0aa12c4, 0x3b86b0ae12c4, 0x3e86b0ba12c4, 0x3f86b0be12c4, 0x3986d0a61344, 0x3c86d0b21344, 0x3d86d0b61344, 0x3f86d0be1344, 0x3886f0a213c4, 0x3986f0a613c4, 0x3a86f0aa13c4, 0x3b86f0ae13c4, 0x3c86f0b213c4, 0x398710a61444, 0x3a8710aa1444, 0x3d8710b61444, 0x3e8710ba1444, 0x3b8730ae14c4, 0x3d8730b614c4, 0x3c8750b21544, 0x3e8750ba1544, 0x3c8770b215c4, 0x3d8770b615c4, 0x3e8790ba1644, 0x3e87b0ba16c4, 0x558a10961044, 0x568a109a1044, 0x5b8a10ae1044, 0x5c8a10b21044, 0x5d8a10b61044, 0x5e8a10ba1044, 0x5f8a10be1044, 0x538a308e10c4, 0x548a309210c4, 0x568a309a10c4, 0x578a309e10c4, 0x598a30a610c4, 0x5c8a30b210c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144, 0x548a50921144, 0x568a509a1144, 0x588a50a21144, 0x5a8a50aa1144, 0x5c8a50b21144]
private def coreWords_5 : List Nat := [0x5d8a50b61144, 0x5f8a50be1144, 0x558a709611c4, 0x578a709e11c4, 0x5a8a70aa11c4, 0x5b8a70ae11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x558a90961244, 0x588a90a21244, 0x598a90a61244, 0x5b8a90ae1244, 0x5e8a90ba1244, 0x5f8a90be1244, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5e8ab0ba12c4, 0x5f8ab0be12c4, 0x598ad0a61344, 0x5c8ad0b21344, 0x5d8ad0b61344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x5c8af0b213c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5d8b10b61444, 0x5e8b10ba1444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5c8b70b215c4, 0x5d8b70b615c4, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x468810da1844, 0x4b8810ee1844, 0x4e8810fa1844, 0x4f8810fe1844, 0x478830de18c4, 0x498830e618c4, 0x4c8830f218c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x448850d21944, 0x488850e21944, 0x4a8850ea1944, 0x4c8850f21944, 0x4d8850f61944, 0x4f8850fe1944, 0x4a8870ea19c4, 0x4b8870ee19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x488890e21a44, 0x4b8890ee1a44, 0x4e8890fa1a44, 0x4f8890fe1a44, 0x4b88b0ee1ac4, 0x4e88b0fa1ac4, 0x4f88b0fe1ac4, 0x4988d0e61b44, 0x4c88d0f21b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x4c88f0f21bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4d8910f61c44, 0x4e8910fa1c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4c8970f21dc4, 0x4d8970f61dc4, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x6b8c112e2044, 0x6e8c113a2044, 0x6f8c113e2044, 0x678c311e20c4, 0x6c8c313220c4, 0x6e8c313a20c4, 0x6f8c313e20c4, 0x6c8c51322144, 0x6f8c513e2144, 0x6b8c712e21c4, 0x6d8c713621c4, 0x6f8c713e21c4, 0x6b8c912e2244, 0x6e8c913a2244, 0x6f8c913e2244, 0x698cd1262344, 0x6c8cd1322344, 0x6f8cd13e2344, 0x688cf12223c4, 0x6a8cf12a23c4, 0x6c8cf13223c4, 0x698d11262444, 0x6a8d112a2444, 0x6d8d11362444, 0x6e8d113a2444, 0x6b8d312e24c4, 0x6e8d513a2544, 0x6c8d713225c4, 0x6e8d913a2644, 0x6e8db13a26c4, 0x7b8e112e2044, 0x7c8e11322044, 0x7e8e113a2044, 0x7f8e113e2044]
private def coreWords_6 : List Nat := [0x738e310e20c4, 0x778e311e20c4, 0x798e312620c4, 0x7c8e313220c4, 0x7e8e313a20c4, 0x7f8e313e20c4, 0x788e51222144, 0x7c8e51322144, 0x7d8e51362144, 0x7f8e513e2144, 0x7d8e713621c4, 0x7f8e713e21c4, 0x788e91222244, 0x7b8e912e2244, 0x7e8e913a2244, 0x7f8e913e2244, 0x7f8eb13e22c4, 0x7c8ed1322344, 0x7f8ed13e2344, 0x788ef12223c4, 0x798ef12623c4, 0x7b8ef12e23c4, 0x7c8ef13223c4, 0x798f11262444, 0x7a8f112a2444, 0x7e8f113a2444, 0x7b8f312e24c4, 0x7e8f513a2544, 0x7c8f713225c4, 0x7d8f713625c4, 0x7e8f913a2644, 0x7e8fb13a26c4, 0x6b8c116e2844, 0x6e8c117a2844, 0x6f8c117e2844, 0x6f8c317e28c4, 0x638c514e2944, 0x6a8c716a29c4, 0x6b8c716e29c4, 0x688c91622a44, 0x6e8c917a2a44, 0x6f8c917e2a44, 0x6c8cd1722b44, 0x6b8d316e2cc4, 0x6c8d71722dc4, 0x6e8d917a2e44, 0x7b8e116e2844, 0x7e8e117a2844, 0x7f8e117e2844, 0x7f8e317e28c4, 0x7f8e517e2944, 0x7a8e716a29c4, 0x7b8e716e29c4, 0x788e91622a44, 0x7f8e917e2a44, 0x7c8ed1722b44, 0x7f8ed17e2b44, 0x7b8f316e2cc4, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0xd8120220080085, 0x600a8110100140086, 0xd8180220200085, 0xd81a0220280085, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0xf01b0240380105, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0xd81802c0200305, 0xd81a02c0280305, 0xf01b02c0380305, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0xf81b03003c0405, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0xf81b03403c0505, 0x7c0e81a01e0340506, 0xf81e03603c0705, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006]
private def coreWords_7 : List Nat := [0xa8148200140240006, 0x941102100a0080086, 0x158220420080085, 0xb41282101a0140086, 0x158280420200085, 0x1582a0420280085, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xa0130250100180286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0x1d8320620080085, 0xe01a8310100140086, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xf01c8350180240286, 0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x108208400040040006, 0x128208400140040006, 0x11c2104000e0080006, 0x124210400120080006, 0x1202184001000c0006, 0x1242184001200c0006, 0x128248400140240006, 0x1142104100a0080086, 0x258420820080085, 0x258480820200085, 0x2584a0820280085, 0x1342504101a0280086, 0x11c2284200e0140106, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x2704b0840380105, 0x1182204300c0100186, 0x130220430180100186, 0x120230430100180186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206]
private def coreWords_8 : List Nat := [0x130248450180240286, 0x1342604501a0300286, 0x1382384601c01c0306, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705, 0x13c2684c01e0340606, 0x15c2905000e0080006, 0x164290500120080006, 0x1642985001200c0006, 0x1682c8500140240006, 0x1542905100a0080086, 0x2d8520a20080085, 0x2d8580a20200085, 0x2d85a0a20280085, 0x1742d05101a0280086, 0x1642a8520120140106, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x2f05b0a40380105, 0x1582a05300c0100186, 0x1702a0530180100186, 0x1602b0530100180186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x1702c8550180240286, 0x1742e05501a0300286, 0x1782b85601c01c0306, 0x2d8580ac0200305, 0x2d85a0ac0280305, 0x2f05b0ac0380305, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x17c2e85a01e0340506, 0x2f85e0b603c0705, 0x17c2e85c01e0340606, 0x188308600040040006, 0x1a8308600140040006, 0x19c3106000e0080006, 0x1a4310600120080006, 0x1a03186001000c0006, 0x1a43186001200c0006, 0x19c3206000e0100006, 0x1a8320600140100006, 0x1a8348600140240006, 0x358620c20080085, 0x358680c20200085, 0x3586a0c20280085, 0x1b43506101a0280086, 0x19c3286200e0140106, 0x1a4328620120140106, 0x1b83386201c01c0106, 0x1b83486201c0240106, 0x3706b0c40380105, 0x1b0320630180100186, 0x1a0330630100180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x19c3306500e0180286, 0x1a0330650100180286, 0x1b0348650180240286, 0x1b83386601c01c0306, 0x358680cc0200305, 0x3586a0cc0280305, 0x3706b0cc0380305, 0x1bc3686701e0340386, 0x1bc3706701e0380386, 0x3786b0d003c0405, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x3786b0d403c0505, 0x1bc3686a01e0340506, 0x3786e0d603c0705, 0x1bc3686c01e0340606, 0x1c8388700040040006, 0x1e8388700140040006, 0x1dc3907000e0080006, 0x1e4390700120080006, 0x1e03987001000c0006, 0x1e43987001200c0006, 0x1e83a0700140100006, 0x1e83c8700140240006, 0x1d43907100a0080086, 0x3d8720e20080085, 0x3d8780e20200085, 0x3d87a0e20280085, 0x1f43d07101a0280086, 0x1dc3a87200e0140106, 0x1e43a8720120140106, 0x1f83b87201c01c0106, 0x1f83c87201c0240106]
private def coreWords_9 : List Nat := [0x3f07b0e40380105, 0x1d83a07300c0100186, 0x1f03a0730180100186, 0x1e03b0730100180186, 0x1f83b07301c0180186, 0x1f03c0730180200186, 0x1f03c8730180240186, 0x1f83c87301c0240186, 0x1dc3b07400e0180206, 0x1e83b0740140180206, 0x1f43b87401a01c0206, 0x1f43d07401a0280206, 0x1f43e07401a0300206, 0x1dc3b07500e0180286, 0x1f03c8750180240286, 0x1f83b87601c01c0306, 0x3d8780ec0200305, 0x3d87a0ec0280305, 0x3f07b0ec0380305, 0x1fc3f07701e0380386, 0x3f87b0f003c0405, 0x1fc3e07801e0300406, 0x1fc3d07901e0280486, 0x1fc3e07901e0300486, 0x3f87b0f403c0505, 0x1fc3e87a01e0340506, 0x3f87e0f603c0705, 0x1fc3e87c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86, 0xbc1702703e0780b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1602903e0700c86, 0xbc1702903e0780c86, 0xbc1582a03e06c0d06, 0xbc1682a03e0740d06, 0xbc1702b03e0780d86, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86]
private def coreWords_10 : List Nat := [0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xfc1e83703e0740b86, 0xfc1e03803e0700c06, 0xfc1e03903e0700c86, 0xfc1f03b03e0780d86, 0xfc1e83c03e0740e06, 0x108208400240440806, 0x120208400300440806, 0x128208400340440806, 0x11c2104002e0480806, 0x124210400320480806, 0x1102184002804c0806, 0x1202184003004c0806, 0x1242184003204c0806, 0x11c2204002e0500806, 0x128220400340500806, 0x128248400340640806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x1342504103a0680886, 0x11c2284202e0540906, 0x124228420320540906, 0x1382384203c05c0906, 0x1382484203c0640906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x1382304303c0580986, 0x130240430380600986, 0x130248430380640986, 0x1382484303c0640986, 0x11c2304402e0580a06, 0x128230440340580a06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x11c2304502e0580a86, 0x120230450300580a86, 0x1342384503a05c0a86, 0x130240450380600a86, 0x130248450380640a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x12c250460360680b06, 0x1382584603c06c0b06, 0x13c2684703e0740b86, 0x13c2704703e0780b86, 0x13c2584803e06c0c06, 0x13c2604803e0700c06, 0x13c2504903e0680c86, 0x13c2604903e0700c86, 0x13c2704903e0780c86, 0x13c2684a03e0740d06, 0x13c2684c03e0740e06, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886, 0x16c2d0510360680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782c85203c0640906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86, 0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x16c2c0560360600b06, 0x16c2d0560360680b06, 0x17c2e85703e0740b86, 0x17c2f05703e0780b86, 0x17c2d85803e06c0c06, 0x17c2e05803e0700c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0x17c2d85a03e06c0d06, 0x17c2e85a03e0740d06, 0x17c2e85c03e0740e06, 0x108208400440841006, 0x120208400500841006, 0x128208400540841006, 0x11c2104004e0881006, 0x124210400520881006, 0x1102184004808c1006, 0x1202184005008c1006]
private def coreWords_11 : List Nat := [0x1242184005208c1006, 0x11c2204004e0901006, 0x128220400540901006, 0x128248400540a41006, 0x1142104104a0881086, 0x12c210410560881086, 0x120228410500941086, 0x1342284105a0941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1342504105a0a81086, 0x11c2284204e0941106, 0x124228420520941106, 0x1382384205c09c1106, 0x1382484205c0a41106, 0x1182204304c0901186, 0x130220430580901186, 0x120230430500981186, 0x1382304305c0981186, 0x130240430580a01186, 0x130248430580a41186, 0x1382484305c0a41186, 0x11c2304404e0981206, 0x128230440540981206, 0x1342384405a09c1206, 0x1342504405a0a81206, 0x1342604405a0b01206, 0x11c2304504e0981286, 0x120230450500981286, 0x1342384505a09c1286, 0x130240450580a01286, 0x130248450580a41286, 0x1342604505a0b01286, 0x1382384605c09c1306, 0x12c240460560a01306, 0x12c250460560a81306, 0x13c2684705e0b41386, 0x13c2704705e0b81386, 0x13c2584805e0ac1406, 0x13c2604805e0b01406, 0x13c2504905e0a81486, 0x13c2604905e0b01486, 0x13c2584a05e0ac1506, 0x13c2684a05e0b41506, 0x13c2684c05e0b41606, 0x188308600440841006, 0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1a4310600520881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1b43286105a0941086, 0x1ac350610560a81086, 0x1b43506105a0a81086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1b83486205c0a41106, 0x1983206304c0901186, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0340630580a01186, 0x1b0348630580a41186, 0x1b83486305c0a41186, 0x19c3306404e0981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x19c3306504e0981286, 0x1a0330650500981286, 0x1b43386505a09c1286, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1b83586605c0ac1306, 0x1bc3686705e0b41386, 0x1bc3706705e0b81386, 0x1bc3586805e0ac1406, 0x1bc3606805e0b01406, 0x1bc3506905e0a81486, 0x1bc3606905e0b01486, 0x1bc3706905e0b81486, 0x1bc3686a05e0b41506, 0x1bc3686c05e0b41606, 0x1c8388700440841006, 0x1e0388700500841006, 0x1e8388700540841006, 0x1dc3907004e0881006, 0x1e4390700520881006, 0x1d03987004808c1006, 0x1e03987005008c1006, 0x1e43987005208c1006, 0x1dc3a07004e0901006, 0x1e83a0700540901006, 0x1e83c8700540a41006, 0x1d43907104a0881086, 0x1ec390710560881086, 0x1e03a8710500941086, 0x1f43a87105a0941086, 0x1ec3c0710560a01086, 0x1ec3d0710560a81086, 0x1f43d07105a0a81086, 0x1dc3a87204e0941106, 0x1e43a8720520941106, 0x1f83c87205c0a41106, 0x1d83a07304c0901186, 0x1f03a0730580901186, 0x1e03b0730500981186, 0x1f83b07305c0981186, 0x1f03c0730580a01186, 0x1f03c8730580a41186]
private def coreWords_12 : List Nat := [0x1dc3b07404e0981206, 0x1e83b0740540981206, 0x1f43b87405a09c1206, 0x1f43d07405a0a81206, 0x1f43e07405a0b01206, 0x1dc3b07504e0981286, 0x1e03b0750500981286, 0x1f43b87505a09c1286, 0x1f03c0750580a01286, 0x1f03c8750580a41286, 0x1f43e07505a0b01286, 0x1f83b87605c09c1306, 0x1ec3c0760560a01306, 0x1ec3d0760560a81306, 0x1f83d87605c0ac1306, 0x1fc3e07805e0b01406, 0x1fc3d07905e0a81486, 0x1fc3e07905e0b01486, 0x1fc3e87c05e0b41606, 0x148288500640c41806, 0x160288500700c41806, 0x150298500680cc1806, 0x15c2a05006e0d01806, 0x1542905106a0c81886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x1782c85207c0e41906, 0x1782d85207c0ec1906, 0x1582a05306c0d01986, 0x1602b0530700d81986, 0x1782b05307c0d81986, 0x1742b85407a0dc1a06, 0x1742e05407a0f01a06, 0x1742b85507a0dc1a86, 0x1702c0550780e01a86, 0x1742e05507a0f01a86, 0x188308600640c41806, 0x1a0308600700c41806, 0x1a8308600740c41806, 0x19c3106006e0c81806, 0x190318600680cc1806, 0x1a0318600700cc1806, 0x1a4318600720cc1806, 0x1943106106a0c81886, 0x1a0328610700d41886, 0x1b43286107a0d41886, 0x19c3286206e0d41906, 0x1b83386207c0dc1906, 0x1b83486207c0e41906, 0x1983206306c0d01986, 0x1a0330630700d81986, 0x1b83306307c0d81986, 0x1b0340630780e01986, 0x1b43386407a0dc1a06, 0x19c3306506e0d81a86, 0x1a0330650700d81a86, 0x1b43386507a0dc1a86, 0x1b0340650780e01a86, 0x1b43606507a0f01a86, 0x1ac350660760e81b06, 0x1b83586607c0ec1b06, 0x1bc3606807e0f01c06, 0x1bc3686c07e0f41e06, 0x1c8388700640c41806, 0x1e0388700700c41806, 0x1d0398700680cc1806, 0x1e4398700720cc1806, 0x1d43907106a0c81886, 0x1ec390710760c81886, 0x1e03a8710700d41886, 0x1f43a87107a0d41886, 0x1f43d07107a0e81886, 0x1d83a07306c0d01986, 0x1f03a0730780d01986, 0x1f83b07307c0d81986, 0x1f03c0730780e01986, 0x1f03c8730780e41986, 0x1e83b0740740d81a06, 0x1f43d07407a0e81a06, 0x1dc3b07506e0d81a86, 0x1e03b0750700d81a86, 0x1f43b87507a0dc1a86, 0x1f03c0750780e01a86, 0x1f03c8750780e41a86, 0x1f43e07507a0f01a86, 0x1f83d87607c0ec1b06, 0x148288500841042006, 0x160288500901042006, 0x168288500941042006, 0x164290500921082006, 0x1502985008810c2006, 0x1602985009010c2006, 0x1642985009210c2006, 0x1682a0500941102006, 0x1682c8500941242006, 0x1542905108a1082086, 0x16c2c0510961202086, 0x16c2d0510961282086, 0x15c2a85208e1142106, 0x1642a8520921142106, 0x1782b85209c11c2106, 0x1582a05308c1102186, 0x1702a0530981102186, 0x1702c0530981202186, 0x1782c85309c1242186, 0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1742e05409a1302206, 0x15c2b05508e1182286, 0x1602b0550901182286, 0x1742b85509a11c2286, 0x1702c8550981242286, 0x1742e05509a1302286, 0x16c2c0560961202306, 0x1782d85609c12c2306, 0x17c2e05809e1302406, 0x17c2e05909e1302486, 0x17c2e85c09e1342606, 0x1c8388700c41843006, 0x1e0388700d01843006]
private def coreWords_13 : List Nat := [0x1e8388700d41843006, 0x1e0398700d018c3006, 0x1e4398700d218c3006, 0x1dc3a0700ce1903006, 0x1e83a0700d41903006, 0x1d4390710ca1883086, 0x1ec390710d61883086, 0x1e03a8710d01943086, 0x1f43a8710da1943086, 0x1ec3c0710d61a03086, 0x1ec3d0710d61a83086, 0x1f43d0710da1a83086, 0x1dc3a8720ce1943106, 0x1e43a8720d21943106, 0x1f83b8720dc19c3106, 0x1f83c8720dc1a43106, 0x1d83a0730cc1903186, 0x1f03a0730d81903186, 0x1e03b0730d01983186, 0x1f83b0730dc1983186, 0x1f03c0730d81a03186, 0x1f03c8730d81a43186, 0x1dc3b0740ce1983206, 0x1e83b0740d41983206, 0x1f43b8740da19c3206, 0x1f43d0740da1a83206, 0x1f43e0740da1b03206, 0x1e03b0750d01983286, 0x1f03c0750d81a03286, 0x1f03c8750d81a43286, 0x1f43e0750da1b03286, 0x1f83b8760dc19c3306, 0x1f83d8760dc1ac3306, 0x1fc3f0770de1b83386, 0x1fc3d8780de1ac3406, 0x1fc3e0780de1b03406, 0x1fc3f0790de1b83486, 0x1fc3e87c0de1b43606, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa81001a0200280006, 0x88108120220080086, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0x158210360440085, 0xb41081d0220340086, 0x94110150240140106, 0x9c1101702401c0106, 0xa4110190240240106, 0x158220360480105, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0x9c1281702a01c0286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0x158260360580305, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0x158280360600405, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0x1582a0360680505, 0xb41501d0340340506, 0xbc1501f03403c0506, 0x1702b03c06c0705, 0x1782b03e06c0785, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xdc1801702001c0006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0x1d8310360440085, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0x1d8320360480105, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206]
private def coreWords_14 : List Nat := [0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xf41a81d02a0340286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0x1d8360360580305, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x1d8380360600405, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x1d83a0360680505, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0x1f03b03c06c0705, 0x1f83b03e06c0785, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1f01f03c03c0706, 0x104200110200040006, 0x108200120200080006, 0x10c2001302000c0006, 0x124200190200240006, 0x108208120220080086, 0x114208150220140086, 0x120208180220200086, 0x1282081a0220280086, 0x258410360440085, 0x1342081d0220340086, 0x11c2101702401c0106, 0x124210190240240106, 0x258420360480105, 0x1382101e0240380106, 0x110218140260100186, 0x118218160260180186, 0x120218180260200186, 0x124218190260240186, 0x1302181c0260300186, 0x1382181e0260380186, 0x118220160280180206, 0x11c2201702801c0206, 0x1282201a0280280206, 0x1302201c0280300206, 0x1342201d0280340206, 0x1182281602a0180286, 0x1242281902a0240286, 0x1302281c02a0300286, 0x1342281d02a0340286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x258460360580305, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x258480360600405, 0x1302401c0300300406, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x2584a0360680505, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x2704b03c06c0705, 0x2784b03e06c0785, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0x148280120200080006, 0x14c2801302000c0006, 0x160280180200200006, 0x1682801a0200280006, 0x160288180220200086, 0x1682881a0220280086, 0x2d8510360440085, 0x1742881d0220340086, 0x154290150240140106, 0x164290190240240106, 0x2d8520360480105, 0x1782901e0240380106, 0x150298140260100186, 0x158298160260180186, 0x160298180260200186, 0x164298190260240186, 0x1702981c0260300186, 0x1782981e0260380186, 0x15c2a01702801c0206, 0x1682a01a0280280206, 0x1702a01c0280300206, 0x1742a01d0280340206, 0x1582a81602a0180286, 0x1642a81902a0240286, 0x1702a81c02a0300286, 0x1742a81d02a0340286, 0x1682b01a02c0280306, 0x2d8560360580305, 0x1782b01e02c0380306, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x17c2b81f02e03c0386, 0x2d8580360600405, 0x1702c01c0300300406, 0x17c2c01f03003c0406, 0x1682c81a0320280486, 0x1702c81c0320300486]
private def coreWords_15 : List Nat := [0x1782c81e0320380486, 0x17c2c81f03203c0486, 0x2d85a0360680505, 0x1742d01d0340340506, 0x17c2d01f03403c0506, 0x2f05b03c06c0705, 0x2f85b03e06c0785, 0x1742e01d0380340606, 0x17c2e01f03803c0606, 0x17c2e81f03a03c0686, 0x17c2f01f03c03c0706, 0x104200210400040006, 0x108200220400080006, 0x10c2002304000c0006, 0x11c2002704001c0006, 0x120200280400200006, 0x124200290400240006, 0x1282002a0400280006, 0x108208220420080086, 0x114208250420140086, 0x120208280420200086, 0x1282082a0420280086, 0x258410560840085, 0x1342082d0420340086, 0x11c2102704401c0106, 0x124210290440240106, 0x258420560880105, 0x1382102e0440380106, 0x110218240460100186, 0x118218260460180186, 0x120218280460200186, 0x124218290460240186, 0x1302182c0460300186, 0x1382182e0460380186, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1342202d0480340206, 0x1182282604a0180286, 0x1242282904a0240286, 0x1302282c04a0300286, 0x11c2302704c01c0306, 0x1202302804c0200306, 0x1282302a04c0280306, 0x258460560980305, 0x1382302e04c0380306, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x258480560a00405, 0x1302402c0500300406, 0x13c2402f05003c0406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x13c2482f05203c0486, 0x2584a0560a80505, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x2704b05c0ac0705, 0x2784b05e0ac0785, 0x1342602d0580340606, 0x13c2602f05803c0606, 0x13c2682f05a03c0686, 0x13c2702f05c03c0706, 0x188300220400080006, 0x19c3002704001c0006, 0x1a4300290400240006, 0x1a83002a0400280006, 0x194308250420140086, 0x1a0308280420200086, 0x1a83082a0420280086, 0x358610560840085, 0x1b43082d0420340086, 0x19c3102704401c0106, 0x1a4310290440240106, 0x358620560880105, 0x198318260460180186, 0x1a0318280460200186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x19c3202704801c0206, 0x1a83202a0480280206, 0x1b03202c0480300206, 0x1983282604a0180286, 0x1a43282904a0240286, 0x19c3302704c01c0306, 0x1a03302804c0200306, 0x1a83302a04c0280306, 0x358660560980305, 0x1b83302e04c0380306, 0x1bc3382f04e03c0386, 0x358680560a00405, 0x1bc3402f05003c0406, 0x1a83482a0520280486, 0x1b03482c0520300486, 0x1b83482e0520380486, 0x1bc3482f05203c0486, 0x3586a0560a80505, 0x1bc3502f05403c0506, 0x3706b05c0ac0705, 0x3786b05e0ac0785, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x1bc3682f05a03c0686, 0x1bc3702f05c03c0706, 0x1c4380210400040006, 0x1c8380220400080006, 0x1cc3802304000c0006, 0x1dc3802704001c0006, 0x1e0380280400200006, 0x1e4380290400240006, 0x1e83802a0400280006, 0x1c8388220420080086, 0x1e0388280420200086, 0x1e83882a0420280086, 0x3d8710560840085, 0x1f43882d0420340086, 0x1d4390250440140106, 0x1dc3902704401c0106]
private def coreWords_16 : List Nat := [0x1e4390290440240106, 0x3d8720560880105, 0x1f83902e0440380106, 0x1d0398240460100186, 0x1d8398260460180186, 0x1e0398280460200186, 0x1e4398290460240186, 0x1f03982c0460300186, 0x1f83982e0460380186, 0x1d83a0260480180206, 0x1dc3a02704801c0206, 0x1e83a02a0480280206, 0x1f03a02c0480300206, 0x1f43a02d0480340206, 0x1d83a82604a0180286, 0x1dc3a82704a01c0286, 0x1f03a82c04a0300286, 0x1dc3b02704c01c0306, 0x1e03b02804c0200306, 0x1e83b02a04c0280306, 0x3d8760560980305, 0x1f83b02e04c0380306, 0x1fc3b82f04e03c0386, 0x1f03c02c0500300406, 0x1f03c82c0520300486, 0x3d87a0560a80505, 0x1f43d02d0540340506, 0x1f43e02d0580340606, 0x1fc3e02f05803c0606, 0x148280320600080006, 0x15c2803706001c0006, 0x1682803a0600280006, 0x148288320620080086, 0x160288380620200086, 0x2d8510760c40085, 0x1742883d0620340086, 0x2d8520760c80105, 0x1782903e0640380106, 0x150298340660100186, 0x160298380660200186, 0x164298390660240186, 0x1702983c0660300186, 0x1582a0360680180206, 0x1682a03a0680280206, 0x1742a03d0680340206, 0x1582a83606a0180286, 0x2d8560760d80305, 0x1782b03e06c0380306, 0x1782b83e06e0380386, 0x17c2b83f06e03c0386, 0x2d8580760e00405, 0x1702c03c0700300406, 0x1682c83a0720280486, 0x1782c83e0720380486, 0x17c2c83f07203c0486, 0x2d85a0760e80505, 0x1742d03d0740340506, 0x2f05b07c0ec0705, 0x2f85b07e0ec0785, 0x1742e03d0780340606, 0x17c2e03f07803c0606, 0x188300320600080006, 0x18c3003306000c0006, 0x1a0300380600200006, 0x1a4300390600240006, 0x1a83003a0600280006, 0x188308320620080086, 0x194308350620140086, 0x1a0308380620200086, 0x1a83083a0620280086, 0x358610760c40085, 0x1b43083d0620340086, 0x19c3103706401c0106, 0x1a4310390640240106, 0x358620760c80105, 0x198318360660180186, 0x1b83183e0660380186, 0x198320360680180206, 0x19c3203706801c0206, 0x1a83203a0680280206, 0x1b03203c0680300206, 0x1983283606a0180286, 0x1a43283906a0240286, 0x1a03303806c0200306, 0x1a83303a06c0280306, 0x358660760d80305, 0x1b83303e06c0380306, 0x1b83383e06e0380386, 0x1b03403c0700300406, 0x1bc3403f07003c0406, 0x1a83483a0720280486, 0x1b03483c0720300486, 0x1bc3483f07203c0486, 0x3586a0760e80505, 0x1bc3503f07403c0506, 0x3706b07c0ec0705, 0x3786b07e0ec0785, 0x1bc3603f07803c0606, 0x1bc3683f07a03c0686, 0x1bc3703f07c03c0706, 0x1c4380310600040006, 0x1c8380320600080006, 0x1cc3803306000c0006, 0x1dc3803706001c0006, 0x1e0380380600200006, 0x1e83803a0600280006, 0x1c8388320620080086, 0x1e0388380620200086, 0x3d8710760c40085, 0x1f43883d0620340086, 0x1dc3903706401c0106, 0x3d8720760c80105, 0x1d8398360660180186, 0x1f03983c0660300186, 0x1f83983e0660380186, 0x1dc3a03706801c0206, 0x1e83a03a0680280206, 0x1f03a03c0680300206, 0x3d8760760d80305, 0x1f83b03e06c0380306]
private def coreWords_17 : List Nat := [0x1f83b83e06e0380386, 0x3d8780760e00405, 0x1f03c03c0700300406, 0x1f03c83c0720300486, 0x1f43e03d0780340606, 0x148280420800080006, 0x154288450820140086, 0x160288480820200086, 0x1682884a0820280086, 0x2d8510961040085, 0x1742884d0820340086, 0x15c2904708401c0106, 0x164290490840240106, 0x2d8520961080105, 0x1782904e0840380106, 0x160298480860200186, 0x164298490860240186, 0x1702984c0860300186, 0x1782984e0860380186, 0x1582a84608a0180286, 0x1642a84908a0240286, 0x15c2b04708c01c0306, 0x1682b04a08c0280306, 0x1782b04e08c0380306, 0x1742b84d08e0340386, 0x1782b84e08e0380386, 0x17c2b84f08e03c0386, 0x2d8580961200405, 0x1702c04c0900300406, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x17c2c84f09203c0486, 0x2d85a0961280505, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x2f05b09c12c0705, 0x2f85b09e12c0785, 0x1742e04d0980340606, 0x17c2e04f09803c0606, 0x17c2e84f09a03c0686, 0x17c2f04f09c03c0706, 0x1c8380620c00080006, 0x1dc380670c001c0006, 0x1e0380680c00200006, 0x1e83806a0c00280006, 0x1c8388620c20080086, 0x1e0388680c20200086, 0x3d8710d61840085, 0x1f43886d0c20340086, 0x1dc390670c401c0106, 0x1e4390690c40240106, 0x3d8720d61880105, 0x1f83906e0c40380106, 0x1d8398660c60180186, 0x1e0398680c60200186, 0x1f03986c0c60300186, 0x1f83986e0c60380186, 0x1d83a0660c80180206, 0x1dc3a0670c801c0206, 0x1e83a06a0c80280206, 0x1f03a06c0c80300206, 0x1dc3b0670cc01c0306, 0x1f43b86d0ce0340386, 0x1f83b86e0ce0380386, 0x1fc3b86f0ce03c0386, 0x1f03c06c0d00300406, 0x1fc3c06f0d003c0406, 0x1f03c86c0d20300486, 0x1fc3c86f0d203c0486, 0x3d87a0d61a80505, 0x1fc3d06f0d403c0506, 0x3f07b0dc1ac0705, 0x3f87b0de1ac0785, 0x1fc3e06f0d803c0606, 0x1fc3e86f0da03c0686, 0x1fc3f06f0dc03c0706, 0x104200210400440806, 0x108200220400480806, 0x10c2002304004c0806, 0x110200240400500806, 0x11c2002704005c0806, 0x120200280400600806, 0x124200290400640806, 0x1282002a0400680806, 0x114208250420540886, 0x120208280420600886, 0x1342082d0420740886, 0x114210250440540906, 0x110218240460500986, 0x118218260460580986, 0x120218280460600986, 0x124218290460640986, 0x1302182c0460700986, 0x118220260480580a06, 0x11c2202704805c0a06, 0x1282202a0480680a06, 0x1302202c0480700a06, 0x1342202d0480740a06, 0x1182282604a0580a86, 0x11c2282704a05c0a86, 0x1202282804a0600a86, 0x1242282904a0640a86, 0x1302282c04a0700a86, 0x1342282d04a0740a86, 0x11c2302704c05c0b06, 0x1202302804c0600b06, 0x1282302a04c0680b06, 0x1342382d04e0740b86, 0x13c2382f04e07c0b86, 0x1302402c0500700c06, 0x13c2402f05007c0c06, 0x1302482c0520700c86, 0x1342602d0580740e06, 0x13c2602f05807c0e06, 0x13c2682f05a07c0e86, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806]
private def coreWords_18 : List Nat := [0x160280380600600806, 0x154288350620540886, 0x150298340660500986, 0x158298360660580986, 0x160298380660600986, 0x164298390660640986, 0x1702983c0660700986, 0x1582a0360680580a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86, 0x15c2a83706a05c0a86, 0x1602a83806a0600a86, 0x1702a83c06a0700a86, 0x1742b83d06e0740b86, 0x1702c03c0700700c06, 0x1742d03d0740740d06, 0x1742e03d0780740e06, 0x144280410800440806, 0x148280420800480806, 0x14c2804308004c0806, 0x150280440800500806, 0x15c2804708005c0806, 0x160280480800600806, 0x1682804a0800680806, 0x154288450820540886, 0x160288480820600886, 0x1742884d0820740886, 0x154290450840540906, 0x164290490840640906, 0x150298440860500986, 0x164298490860640986, 0x1702984c0860700986, 0x15c2a04708805c0a06, 0x1702a04c0880700a06, 0x1742a04d0880740a06, 0x1582a84608a0580a86, 0x15c2a84708a05c0a86, 0x1642a84908a0640a86, 0x1702a84c08a0700a86, 0x1742a84d08a0740a86, 0x1682b04a08c0680b06, 0x1702c04c0900700c06, 0x17c2c04f09007c0c06, 0x1682c84a0920680c86, 0x1742e04d0980740e06, 0x17c2e84f09a07c0e86, 0x1c4380610c00841006, 0x1c8380620c00881006, 0x1cc380630c008c1006, 0x1d0380640c00901006, 0x1dc380670c009c1006, 0x1e0380680c00a01006, 0x1e4380690c00a41006, 0x1e83806a0c00a81006, 0x1f43886d0c20b41086, 0x1d0398640c60901186, 0x1f03986c0c60b01186, 0x1f83986e0c60b81186, 0x1e83a06a0c80a81206, 0x1f03a06c0c80b01206, 0x1f43a06d0c80b41206, 0x1d83a8660ca0981286, 0x1dc3a8670ca09c1286, 0x1e03a8680ca0a01286, 0x1e43a8690ca0a41286, 0x1f03a86c0ca0b01286, 0x1e83b06a0cc0a81306, 0x1ec3b06b0cc0ac1306, 0x1f83b06e0cc0b81306, 0x1f03c06c0d00b01406, 0x1f43d06d0d40b41506, 0x1f43e06d0d80b41606, 0x1c4380610c00c41806, 0x1dc380670c00dc1806, 0x1d4388650c20d41886, 0x1d8398660c60d81986, 0x1e4398690c60e41986, 0x1f03a06c0c80f01a06, 0x1f43a06d0c80f41a06, 0x1d83a8660ca0d81a86, 0x1f83b06e0cc0f81b06, 0x1f03c06c0d00f01c06, 0x400400400004, 0x410420440084, 0x420440480104, 0x4304604c0184, 0x440480500204, 0x4504a0540284, 0x4604c0580304, 0x4704e05c0384, 0x480500600404, 0x490520640484, 0x4a0540680504, 0x960ac0d83, 0x4c0580700604, 0x4d05a0740684, 0x4e05c0780704, 0x4f05e07c0784, 0x500600400004, 0x510620440084, 0x520640480104, 0x5306604c0184, 0x540680500204, 0x5506a0540284, 0x5606c0580304, 0x5706e05c0384, 0x580700600404, 0x590720640484, 0x5a0740680504, 0xb60ec0d83, 0x5c0780700604, 0x5d07a0740684, 0x5e07c0780704, 0x5f07e07c0784, 0x500800400004, 0x510820440084, 0x520840480104, 0x5308604c0184, 0x540880500204]
private def coreWords_19 : List Nat := [0x5508a0540284, 0x5608c0580304, 0x5708e05c0384, 0x580900600404, 0x590920640484, 0x5a0940680504, 0xb612c0d83, 0x5c0980700604, 0x5d09a0740684, 0x5e09c0780704, 0x5f09e07c0784, 0x700c00800004, 0x710c20840084, 0x720c40880104, 0x730c608c0184, 0x740c80900204, 0x750ca0940284, 0x760cc0980304, 0x770ce09c0384, 0x780d00a00404, 0x790d20a40484, 0x7a0d40a80504, 0xf61ac1583, 0x7c0d80b00604, 0x7d0da0b40684, 0x7e0dc0b80704, 0x7f0de0bc0784, 0x700c00c00004, 0x710c20c40084, 0x720c40c80104, 0x730c60cc0184, 0x740c80d00204, 0x750ca0d40284, 0x760cc0d80304, 0x770ce0dc0384, 0x780d00e00404, 0x790d20e40484, 0x7a0d40e80504, 0xf61ac1d83, 0x7c0d80f00604, 0x7d0da0f40684, 0x7e0dc0f80704, 0x7f0de0fc0784, 0x3c0700d01801c02003004004000a, 0x3c0700d01802002003004004000a, 0x3c0700d01802402003004004000a, 0x3c0700c01402403804004004000a, 0x3c0700a01202003805004004000a, 0x3c0700d01802002804006004000a, 0x3c0700d01802804004006004000a, 0x3c0700c01202003804006008000a, 0x3c0700d01802803806008008000a, 0x3c0700c01402404007008008000a, 0x3c0700d01801c02804006008008a, 0x3c0700c01201c03004006008008a, 0x3c0700d01801c03004006008008a, 0x3c0700d01802804804006008008a, 0x380680c01402403005008008008a, 0x3c0700c01402003806008008008a, 0x3c0700c01402403806008008008a, 0x3c0700d01802803806008008008a, 0x3c0700d01802804806008008008a, 0x3c0700d0180200380600a008008a, 0x380680c0140240300500800c008a, 0x3c0700c0120200380600800c008a, 0x3c0700d0180200380600800c008a, 0x3c0700d0180280400700800c008a, 0x3c0700d0180280480800c010008a, 0x380680c0140240300500800c010a, 0x3c0700d0180280380600800c010a, 0x3c0700d0180280380600a010010a, 0x3c0700d0180280400700c010010a, 0x3c0700c0140240400700c010018a, 0x3c0700d0180280480800e010018a, 0xbe1f82, 0x1000fc1783, 0x7f0be4003, 0x1010ba1f03, 0x809020f81704, 0x8087d0ba4084, 0x1030b61e83, 0x819040f41684, 0x8187b0b64104, 0x1050b21e03, 0x829060f01604, 0x828790b24184, 0x1070ae1d83, 0x1be3f82, 0x17e1fc3783, 0xff1be5f83, 0x17f1ba3f03, 0xbf9801f83704, 0xbf8fd1ba6004, 0x1811b63e83, 0xc09821f43684, 0xc08fb1b66084, 0x1831b23e03, 0xbe1f82, 0x1bc0fc1783, 0x7f0be6f03, 0x1bd0ba1f03, 0xde9be0f81704, 0xde87d0ba6f84, 0x1bf0b61e83, 0xdf9c00f41684, 0xdf87b0b67004, 0x1c10b21e03, 0xe09c20f01604, 0x1c30ae1d83, 0xe18770ae7104, 0x1c50aa1d03, 0x3a0682, 0x27a0380683, 0x1d0369e83, 0x13da7c0380684, 0x13d81d0369f04, 0x4fa0642, 0x27d4fc0603, 0x27f5000603, 0x28102a0483]
private def coreWords_20 : List Nat := [0x140a820280484, 0x140815026a084, 0x141a840280484, 0x141815026a104, 0x28501a0283, 0x142a860180284, 0x14280d016a184, 0x143a880180284, 0x14380d016a204, 0x2890120103, 0x144a8a0100104, 0x14480900aa284, 0x28b00e0083, 0x145a8c00c0084, 0x145807006a304, 0x146a8e0100104, 0x14680900aa384, 0x147a9000c0084, 0x147807006a404, 0x29107a0e83, 0x148a920780e84, 0x14883d076a484, 0x149a940780e84, 0x14983d076a504, 0x2950720d83, 0x14aa960700d84, 0x14a83906ea584, 0x14ba980700d84, 0x14b83906ea604, 0x29906a0c83, 0x14ca9a0680c84, 0x14c835066a684, 0x14da9c0680c84, 0x14d835066a704, 0x29d05a0a83, 0x14ea9e0580a84, 0x14e82d056a784, 0x14faa00580a84, 0x14f82d056a804, 0x2a10520903, 0x150aa20500904, 0x15082904aa884, 0x2a304e0883, 0x151aa404c0884, 0x151827046a904, 0x152aa60500904, 0x15282904aa984, 0x153aa804c0884, 0x153827046aa04, 0x2a90ba1683, 0x3e0402, 0x33803c0403, 0x1f022ce03, 0x19cb3a0380084, 0x33b0360183, 0x19db3c0340184, 0x19d81b00ecf04, 0x33d02a0303, 0x19eb3e0280304, 0x19e81501acf84, 0x33f0260283, 0x19fb400240284, 0x19f813016d004, 0x1a0b4203c0404, 0x1a081f022d084, 0x34301e0003, 0x1a180f002d104, 0x1a2b460280304, 0x1a281501ad184, 0x1a3b480240284, 0x1a3813016d204, 0x1a4b4a0340184, 0x1a481b00ed284, 0x1a5b4c0380084, 0x1a680f002d384, 0x34f07e0c03, 0x1a7b5007c0c04, 0x1a783f062d404, 0x35107a0883, 0x1a8b520780884, 0x1a883d046d484, 0x3530760983, 0x1a9b540740984, 0x1a983b04ed504, 0x35506a0b03, 0x1aab560680b04, 0x1aa83505ad584, 0x3570660a83, 0x1abb580640a84, 0x1ab833056d604, 0x1acb5a07c0c04, 0x1ac83f062d684, 0x35b05e0803, 0x1adb5c05c0804, 0x1ad82f042d704, 0x1aeb5e0680b04, 0x1ae83505ad784, 0x1afb600640a84, 0x1af833056d804, 0x1b0b620740984, 0x1b083b04ed884, 0x1b1b640780884, 0x1b2b6605c0804, 0x1b282f042d984, 0x1b3b680bc1404, 0x1b385f0a2da04, 0x3690ba1083, 0x1b485d086da84, 0x1b5b6c0b41184, 0x1b6b6e0a81304, 0x36f0a61283, 0x3f603c0403, 0x1f022fd83, 0x1fbbf80380184, 0x3f90360083, 0x1fcbfa0340084, 0x1fc81b006fe84, 0x7f60642, 0x3fb7f80603, 0x3fd7fc0603]
private def coreWords_21 : List Nat := [0x3ff02a0283, 0x1ffc000280284, 0x1ff8150170004, 0x4010260303, 0x200c020240304, 0x20081301b0084, 0x201c0403c0404, 0x20181f0230104, 0x40501e0003, 0x20280f0030184, 0x203c080240304, 0x20381301b0204, 0x204c0a0280284, 0x2048150170284, 0x40b0120103, 0x205c0c0100104, 0x20580900b0304, 0x206c0e0380184, 0x207c100100104, 0x20780900b0404, 0x208c120340084, 0x20881b0070484, 0x20980f0030504, 0x41507e0c03, 0x20ac1607c0c04, 0x20a83f0630584, 0x41707a0983, 0x20bc180780984, 0x20b83d04f0604, 0x4190760883, 0x20cc1a0740884, 0x20c83b0470684, 0x41b0720d83, 0x20dc1c0700d84, 0x20ec1e0700d84, 0x41f06a0a83, 0x3e0382, 0x4f403c0383, 0x27acf60380684, 0x27bcf80380684, 0x27ccfa0300104, 0x4fb9f80203, 0x4fd02a0303, 0x27ecfe0280304, 0x27f8130174004, 0x2808110034084, 0x281d0403c0384, 0x282d060280304, 0x2838130174204, 0x509a140203, 0x2858070074304, 0x286d0e0300104, 0x2878070074404, 0x2888110034484, 0x51307e0b83, 0x5f203c0383, 0x1f01f7c83, 0x5f30320203, 0x2f9df40300204, 0x2f98190137d04, 0x5f5bec0103, 0x5f702a0283, 0x2fbdf80280284, 0x2fb8150177e04, 0x5f90260303, 0x2fcdfa0240304, 0x2fc81301b7e84, 0x5fb0220003, 0x2fd8110037f04, 0x2fedfe03c0384, 0x2fe81f01f7f84, 0x2ffe000240304, 0x2ff81301b8004, 0x300e020280284, 0x3008150178084, 0x301e040300204, 0x3018190138104, 0x605c0c0103, 0x3038110038204, 0x60907e0b83, 0x304e0a07c0b84, 0x30483f05f8284, 0x60b0720a03, 0x305e0c0700a04, 0x3058390538304, 0x60d06e0903, 0x306e0e06c0904, 0x30683704b8384, 0x60f06a0a83, 0x307e100680a84, 0x308e120640b04, 0x30883305b8484, 0x309e140600804, 0x3098310438504, 0x30ae1607c0b84, 0x30a83f05f8584, 0x30be180640b04, 0x30b83305b8604, 0x30ce1a0680a84, 0x30de1c0700a04, 0x30d8390538704, 0x30e83704b8784, 0x30fe200600804, 0x30f8310438804, 0x6210be1383, 0x310e220bc1384, 0x6230b21203, 0x3e0002, 0x6b003c0003, 0x1f003ac03, 0x6b103a0183, 0x358eb20380184, 0x6b30360083, 0x35981b007ad04, 0x6b50320103, 0x35aeb60300104, 0x6b7d700203, 0x6b90220383, 0x35c81101fae84, 0x35d81101faf04]
private def coreWords_22 : List Nat := [0x6bdd7c0203, 0x35fec00380184, 0x360ec20300104, 0x36181b007b104, 0x36281f003b184, 0x6c707e0803, 0x363ec807c0804, 0x6c907a0983, 0x364eca0780984, 0x36483d04fb284, 0x6cb0760883, 0x365ecc0740884, 0x6cd0720903, 0x76e03c0003, 0x1f003db83, 0x76f03a0083, 0x3b7f700380084, 0x7710360183, 0x3b881b00fdc84, 0x7730320203, 0x3b9819013dd04, 0x775eec0103, 0x77702a0483, 0x3bbf780280484, 0x3bcf7a0280484, 0x77b0220383, 0x3bdf7c0200384, 0x3bd81101fdf04, 0x3bef7e0200384, 0x3be81101fdf84, 0x77f01a0283, 0x3bff800180284, 0x3bf80d017e004, 0x3c0f820180284, 0x3c080d017e084, 0x7830120603, 0x3c1819013e104, 0x78500e0683, 0x3c281b00fe184, 0x787f100103, 0x3c4f8a0380084, 0x3c5f8c03c0004, 0x3c581f003e304, 0x78d07e0803, 0x3c6f8e07c0804, 0x3c683f043e384, 0x78f07a0883, 0x3c7f900780884, 0x3c783d047e404, 0x7910760983, 0x3c8f920740984, 0x3c9f940700a04, 0x79506e0903]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21 ++ coreWords_22
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 106500640 0 ps94 [(11, false)] 2693 c94_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 106500640 0 ps94 [(11, false)] 2693 c94_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0xd91ae324628570b00207003, 0x3e47f0f603c0505004, 0x6d0be1343008, 0x4c048f61e03885013, 0x9e3b83105e0b81602904601c008a020, 0x7c690ca0a412850ab, 0x3e05420b6, 0x17c238ea1c8388517e, 0x4faa002183, 0x3e04c218e, 0xf01702401c0105194, 0xeb1d20783195, 0x4f80682196, 0x39869020008420c, 0x630be10c3216, 0xf0190240240105231, 0x1e036048010431c, 0xf016026018018531d, 0xf019026024018531e, 0xf01702c01c0305322, 0x1e0360580304325, 0xf81e02e03c0385330, 0xf81e03203c0485333, 0x1f03c06c0784335, 0x1702704401c010533a, 0x17029044024010533d, 0x154288d41a0308310140200089346, 0x2e0560880104351, 0x170260460180185352, 0x170290460240185353, 0x1702704c01c0305357, 0x2e056098030435a, 0x1782e04e03c0385364, 0x1782e05203c0485367, 0x2f05c0ac0784369, 0x1f03706401c010536e, 0x1f0390640240105371, 0x3e0760c8010437a, 0x1f0360660180185385, 0x1f0390660240185386, 0x1f03706c01c0305387, 0x3e0760d8030438b, 0x1f83e06e03c038538e, 0x1f83e07203c0485395, 0x3f07c0ec0784398, 0x2704708401c010539a, 0x27049084024010539f, 0x4e09610801043a2, 0x2704608601801853b2, 0x2704908602401853b3, 0x2704708c01c03053b4, 0x4e09611803043b8, 0x2784e08e03c03853bb, 0x2784e09203c04853c2, 0x4f09c12c07843c5, 0x2f0570a401c01053c7, 0x2f0590a402401053cc, 0x5e0b614801043cf, 0x2f0560a601801853db, 0x2f0590a602401853dc, 0x2f0570ac01c03053dd, 0x5e0b615803043e1, 0x2f85e0ae03c03853e4, 0x2f85e0b203c04853eb, 0x5f0bc16c07843ee, 0x370670c401c01053f0, 0x370690c402401053f5, 0x6e0d618801043f8, 0x370670cc01c03053fe, 0x2a01c670cc1940306400, 0x6e0d61980304401, 0x3786e0ce03c0385402, 0x3786e0d203c0485409, 0x6f0dc1ac078440a, 0x3f0770e401c010540b, 0x3f0790e4024010540d, 0x1be3146700e0180206410, 0x1902a0203411, 0x30c278620bc1702c05208c0389414, 0x690be1243415, 0x7e0f61c80104416, 0x3f0760e60180185418, 0x3f0790e6024018541b, 0x3f0770ec01c030541d, 0x7e0f61d80304422, 0x3f87e0ee03c0385425, 0x7f0fc1ec078442d, 0x1702203c0480105436, 0x1702303c04c0185437, 0x1702603c0580305438, 0x1702703c05c038543c, 0x1702903c064048543f, 0x2e0560780d84447, 0x1782e03e078078544a, 0x1f03203c048010544b, 0x1500e020344e, 0x1f03303c04c0185452, 0xba0ec1e03605c0b01502203c0680a012020038e500, 0x1f03603c058030555c, 0x3786705e09c0385560, 0x6c0980e0100085569, 0x542c04808c020556a, 0x2d8571a43182e0580a4118856e, 0x1fe38c7700e018020656f, 0x260446f0da19c0786576, 0xfe0bc0783578, 0x1f03703c05c038557a, 0x6b0ec1b034014018020757b, 0x3bc048620bc1702c05208c078957d, 0x1f03903c0640485582, 0x3e0760780d84599, 0x808750ba15445ae, 0x1f83e03e07807855b0, 0x9ea054098119f406065b1, 0xb615c690c618011865c9, 0x1682c04803402055ca, 0x2704203c04801055d2, 0x2704303c04c01855d3, 0x2704603c05803055d6, 0x2704703c05c03855d7]
private def patchWords0_1 : List Nat := [0x1f43a8d81a032855d9, 0x2704903c06404855dc, 0x4e0960780d845e1, 0x1fc368e41c438055e2, 0x2784e03e07807855f5, 0xc4178230421701e02c03c0680a012020038d611, 0xff1b635c628f01cc3187619, 0x1fa3ac700d4190300661c, 0x2f05203c048010561e, 0x2f05303c04c0185620, 0x650be114362b, 0x2f05603c058030562d, 0x2f05703c05c0385633, 0x2f05903c0640485637, 0x5e0b60780d84638, 0x2f85e03e0780785639, 0x3f87c0f01b0340563b, 0x2704205c088010563c, 0x2704305c08c018564e, 0x2704605c0980305654, 0x2704705c09c0385663, 0x2704905c0a40485665, 0x4e0960b8158466c, 0x2784e05e0b80785671, 0x3706305c08c0185676, 0x3706605c0980305687, 0x3706905c0a4048568d, 0x6e0d60b8158469b, 0x3786e05e0b8078569d, 0x3f07205c08801056a4, 0x3f07305c08c01856a9, 0x3f07605c09803056ad, 0x2f05207c0c801056bb, 0x2f05607c0d803056c1, 0x2f05707c0dc03856cf, 0x2f05907c0e404856d1, 0x5e0b60f81d846d8, 0x3706307c0cc01856dd, 0x3706707c0dc03856e2, 0x30c6e0ce01c03056ee, 0x3786e07e0f807856f4, 0x3f07307c0cc01856ff, 0x3f07607c0d80305701, 0x3f07707c0dc0385708, 0x2f05209c108010570d, 0x2f05309c10c0185712, 0x2f05609c1180305723, 0x2f05709c11c0385729, 0x2f05909c1240485735, 0x5e0b61382584737, 0x2f85e09e138078573e, 0x3f0720dc1880105743, 0x3f0730dc18c0185748, 0x3f0770dc19c0385749, 0x7e0f61b8358474c, 0x3f87e0de1b8078574e, 0x9c0b80f03752, 0xbc0f80f03755, 0xbc1380f03758, 0xfc1b81703759, 0xfc1b81f0375a, 0x3fc778e7028008575b, 0xf01a03002003004004000875d, 0x780c01402403804004004000975e, 0x780a01202003805004004000975f, 0x780d018020028040060040009762, 0x780d018028040040060040009767, 0x780c012020038040060080009768, 0x780d01802803806008008000976c, 0x780c014024040070080080009771, 0x780d01801c028040060080089775, 0x780c01201c030040060080089778, 0x780d01801c030040060080089782, 0x780d018028048040060080089788, 0x680c014024030050080080089795, 0xfd1d23883806a0c40787796, 0x780c014024038060080080089797, 0x780d01802803806008008008979c, 0x780d0180280480600800800897a5, 0x780d0180200380600a00800897af, 0x680c0140240300500800c00897b0, 0x780c0120200380600800c00897b5, 0x780d0180200380600800c00897b9, 0x780d0180280400700800c00897c1, 0x780d0180280480800c01000897c3, 0x680c0140240300500800c01097c4, 0x780d0180280380600800c01097c5, 0x1943e07603c03057c6, 0x780d0180280380600a01001097c7, 0x780d0180280400700c01001097c8, 0x780c0140240400700c01001897cb, 0x780d0180280480800e01001897cc, 0x33967400837cd, 0x798ef02000847ce, 0x34b69800837cf, 0x3f77f001837d1, 0x40d81c01837d2, 0x4f59ec06837d3, 0x4f79f006837d4, 0x6b1d6401837d6, 0x6bfd8001837d7, 0x76fee000837d8, 0x789f1400837da, 0xc23686c0ca0fc07867df, 0x3f07c02403847e2, 0x1923706901e02401067e3, 0x6a8d101c01047e8, 0x1a23786901e02804867e9, 0x6047e8e10b006057ec, 0x3e47b0e400800857ee, 0x2f85b08203047f2, 0x1a23146a05a0a812067f4, 0x5709a1042d01e03406077f5, 0x7f1ec3b07207601801077f6, 0x1fc338ea1c838857f7, 0x7f206427f8, 0x3d4788e401c01057f9, 0x2a3786c0d002003867fb, 0x3dc7981a01c0205806, 0x7f8f61c806004006008008880a]
private def patchWords0_2 : List Nat := [0x374648f01d4388580f, 0x18c218ee19c0385811, 0x1fe3947700e0180206818, 0x4e0941181e034038681d, 0x8e1142181e0340386822, 0x52208c1083c03c0680a012020038a823, 0x278430700a01301e0300488824, 0x2d8410bc0784825, 0x9e1042f01e0340506826, 0x1742083a070068582a, 0x410780e81c03405c0b01502804c0780d014020038f82b, 0x9e1782801e030040682e, 0x461701e03a0700c01602a03c0680a012020038e832, 0x2d8410780d84835, 0x2744c84f0841001d0340340509836, 0x2022701e03a0700686837, 0x4f0b81301e0360580987838, 0x2950720843839, 0x274278580841001c030030040983c, 0x2744c854084100583d, 0x274278420800e81c030034040983f, 0x2e85e0a80780d0140240408840, 0x4e8990ac150290420740b80d014024038c841, 0x1041e0360600b81602a04c0780d014020038d844, 0x9e170210400780e01b030030040a845, 0x13a23c2e85309e0f01b03205c0b01502804c0900f01a024039288e, 0x1d8230420f01802403c0680a012020038c8a5, 0x278250780d81802e0580a81402603c0680a01202003908aa, 0x9d0fa1741c03003004078b5, 0x29107a08438ba, 0xfe19c750e219430868bb, 0x13a17c278980a8108200360680c01602a0500980f01802804128bc, 0x7d0ba154278360680c017014020038b8bd, 0x1741d83c06c0b01502203c0680a012020038d8c0, 0xba1541c03003004068c1, 0xbd11e1f42e82f0780d818018028040b8d1, 0x13a2644783606805068e1, 0xbe1142702e0580a068f1, 0x5d05e1381e0360600b01502203c0680a012020038f901, 0x5f0ba10c2702e0580a07911, 0x8f0be1741284e0800f01b03005c0b01502804c0780d0140240413913, 0x78500fe183914, 0x5f702a01c3915, 0x14c278360600405916, 0x3e85d0b40f01b0340640680a012020038c917, 0xb80f01c0360680c80d014024038a918, 0xbe10c2e03c0580986919, 0x9d1300e81c030034040791a, 0x4e89b0a60d819030024040891b, 0x2744c8420800e81a0320580a00f01a028048d91c, 0x16c29896120040591d, 0x4e8990fa0e81c034034050891e, 0x4e899134110210400580a01301e034050c91f, 0x8187d0ba16c4920, 0x13e2344a0540841006921, 0x12e24c4602e0580a06922, 0x2e84f1200f01802e0200388923, 0xbe174420821001382002e0580a0a924, 0x4f0760c41085c0780487925, 0x5d0bc0780d0140240407926, 0x9d13217c2984f08e1042103a05c0780d014024038f927, 0x5f0b80f01d03805c0b01402603c0680a012020038f928, 0xaa14c2785c0780e81c02c04c068a929, 0x4c85f09e1702003c0580a01301e034050c92a, 0x9d09e2601e03a0700b814026034038b92b, 0x4785d09e0f01b03205c0a81202203c0680a012020039092c, 0x1682103c068492d, 0x1741d8310460841e02403c0680a012020038d92e, 0xbe400292f, 0x17a1f42e8550680506930, 0x9911e150210400780d87931, 0x23c378b20640485934, 0x17c2e84e0780d81902e0580a8140260480780d014024039193c, 0x5f09c1281702c0540907957, 0x9c0780d81902e0240387958, 0x2bc4e89b12e1f42f84f1300d81902e0540901101e0340491959, 0x13a1f43885d060040695a, 0x1ae34c6d05a09c120695b, 0x7f0dc1a81702c054090795d, 0x5784f12c0d8495e, 0x15e2743e85f0a613c410360640b815024044048e995, 0x7f0e01a81802c05408879a9, 0x8f0be1742703005c0b015024044040b9d1, 0x1f42e83b0620bc2d03c06c0680a012020038d9d5, 0x2f85d0aa13c1802c05408889e9, 0x12223c2a05202804869fe, 0x128168270360680c80d014024038a9ff, 0x2f42e8900600405a46, 0x760c4178210b80f00d014024038aa47, 0x2f42e8980700605a51, 0x971301682c0520340487a5f, 0x9f10617c4708009c1207a60, 0x1dc308da1b03285a75, 0xbe134470841001386a78, 0x17a1f42e8510600406a85, 0xbe104280300580a86a86, 0x13625c4005208c1006a87, 0x11e2602d0580a40d81801a024040aa88, 0x1742a8f81e03a85a89, 0x4e85709e0f01b03005c0680a012020038ca8a, 0x1fc2f8ec1980305a8b, 0x338471ec3584a8c, 0x1f4348f01d43885a8d, 0x760842e03c05c0680a012020038aa8e, 0x7f0f61ac0784a8f, 0xfd1e0388680ca1843007a90, 0x1fc2f8e618c0185a91, 0x1d4328f81e03985a92, 0xfe194740e61c01806a93, 0x1ba324780ea1c43286a94, 0x2b8530e80d81a0320280488a95, 0x194228ec1980305a96, 0xfe18c7c0e81cc1e06a97, 0x2743e8571300e01b0300300409a98, 0x2d42a8900600405a99, 0x9d0fa15c2982f1302482d03c06c0c01602a0440780d0140240413a9a, 0x7c0186c0d01985a9b, 0x7c81f1ec3b04a9c, 0x1fc2f8e01800005a9d, 0xfa1846d0d81941a86a9e]
private def patchWords0_3 : List Nat := [0x3786d0d803c0685a9f, 0x3fc7486a0c81885aa0, 0x3fc7184c0901185aa1, 0x3e0342aa2, 0x32c638de03c0505aa3, 0x24c478360600405aa4, 0x13a23c3e8570a60bc2d03c06c0c01602a0440780d0140240412aa5, 0x16c238420080085aa6, 0x7c8ef0280084aa7, 0x33c638de03c0505aaa, 0xb613c2385e03c0506aac]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2 ++ patchWords0_3
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x5d03c0680a01201c02072e3, 0x25c4981a01c02053bd, 0xa20c4118480500680a01001c008a414, 0xba1442101a02800864a1, 0x2f0f80f01302003c0680a012020038b4f2, 0x5d0760f01702003c0680a012020038b500, 0x6f4388510b81200d01401c0209570, 0x3c0680a01201c02065ac, 0x1e0340500901001c03075b3, 0xf81701e03606404865b4, 0x480700a00c4602, 0xba0ec1e03803c0680a012020038a611, 0x1c8230780e80f01a01c020869c, 0xba12c2d01a02802066d1, 0x2e83b0720841e02c03c0680a012020038c6db, 0x1e03203c0680a01201c02086f5, 0x1742185a0340205703, 0x1741083803c0680a0120200309729, 0x14280d016a2047b2, 0x1f42e83b05e0f01302003c0680a012020038d7b7, 0x3103c0680a01201c02077b8, 0x17c26884104200580d, 0x9f0be0b0120220400307810, 0x5f07a0c42a0400440807813, 0xe41081e0340305814, 0x9d0fa17c2b82f0b41381e0360600b01502203c0680a0120200393817, 0x178900b80f01b0340600b01102003c0680a012020039081b, 0xe41e02c01c0305823, 0x4e85a0840f01c0340640981001a028008c82b, 0x2e83b0720f01602003c0680a012020038c832, 0x1701e0360680c80d0140240389844, 0x7d05e1701e0360600b01502203c0680a012020038f845, 0x1187c0780b81302003c0680a012020038c86e, 0xbd0be174248410500807884, 0x3b05a1701c02003c0600901001c030b88c, 0x2f85d0a61241401e024020888e, 0x2744881a02802058a5, 0x9d12e17c4805a0a01081d02a044068b8aa, 0xba1442401a02802068b4, 0x13a26c4b83204c08068ba, 0x3f85d0f80780d01402404088d1, 0x15217c2e84903c04868e1, 0x9f120200180260440807901, 0x5f088108150240440807913, 0x15c2981a01c0205918, 0x4e87d05e0e81c01a028040891e, 0x1362604805a0b01480d012020030a923, 0x13a224480300540886925, 0x3d07c0c80f0180280487929, 0xa213c23842028008692b, 0x2c428892064048592c, 0xfe0f41d8391200c81702003c0600a012020038e92e, 0x4908a0b8150290380600a80d014024020c934, 0x2f85d0540901101a028020893c, 0x27c1e02804c0901102003c0680a012020038d949, 0x5d8b3020030494c, 0x5d0bc1480f0180280487958, 0x5e87d0ba1681d0340340508959, 0x4e8951200d01802c0540881001e030040c966, 0xbe1442703a05c0a812020034038a968, 0xba0f41c0300400780d014024040a96e, 0x2f83d1200e01802e0400780c014020038c972, 0x14aa980700d84979, 0x760c42e0520880c8697b, 0x2995380c8397e, 0x29906aa70397f, 0x7f0fa1d01d03405009011020034050b980, 0x2743e85d05e0e0110200300409981, 0x2f8420800a0130240440808982, 0x5d050098120220400780d014024040b984, 0x9113c0780d0140240387986, 0x29d07e09c398a, 0x1741e83a0700780d014024040998b, 0x9e1382400f018020038798f, 0xbe1142002804c0806995, 0x14c2881a01c02059d5, 0x1742983b0661582803c0600780d014024020da47, 0x1782e01e0240385a78, 0x26c4b85208c1005a87, 0x760841e02203c0680a012020038aa88, 0xfa1741e8310b40d011020034050aa8a, 0x4f89d0fe0a0130240440808a98, 0x2401e02804c0901102003c0680a012020038da9a, 0x12e23c480580a01186aa5, 0x2f45a8300580a81101e0300409aa8, 0x1741e03a0700780d0140240409aa9, 0x1e03a0700b81502203c0680a012020038caab, 0x1362701e0320240306aad, 0xe614c3e05c0780d86aae, 0x17c2e83d0600780d0140240209aaf, 0x4f12c250480560280407ab0, 0x17c2e8590ae0b8160280480809ab1, 0x27c3f85f0e00c0160260440809ab2, 0x13e2144002804c0806ab3, 0x9d1221744c05a0340507ab4, 0x4f89d1201682c0520740b8140240440800d0120200310ab5, 0x2f42f85d09c0b8160280480809ab6, 0x2950720bc3ab7, 0x9f11c200170280480807ab8, 0x5f09c100170280480807ab9, 0x640c00c8170240440807aba, 0x1fc3003205c0a0130240440809abb, 0x17c2b83205c0a0130240440809abc, 0x6e0cc0d01401c0206abd, 0x5d0a61782702e0580a80f01a028038babe, 0x17c2084e0640b8150240440809abf, 0x9f13a224400240440807ac0, 0x3e85d0f41681d0340340508ac1, 0x11e2784801e0300406ac2, 0x26c4e0980b41602901a0240309ac3, 0x1362441e0320240306ac4, 0x27c4e88005c0a0130240440809ac5, 0x7f0fa1a4300240440807ac6, 0x4c87f0be0f44803005c0b0140260400780c0140200390ac7, 0x12e23c4003204c0806ac8, 0x7609c2e03c05c0680a012020038aac9, 0x14c2784c0200305aca, 0x26c4885c0a40485acb, 0x13c2f05c03c0485acc, 0x2c42888e05c0385acd]
private def patchWords1_1 : List Nat := [0xae14c2f01e0340386ace, 0x1282401a0300280406acf, 0x4e8920700d0190180280488ad0, 0x9d13c2401d02e03c0680a012020038bad1, 0x13a264480300440806ad2, 0xbe134210240440806ad3, 0x17c268240440805ad4, 0x1242402c0500940f01a032028048aad5, 0x7d0d01981c02804c0807ad6, 0xba158260140200306ad7, 0x3f87d0c00a0130240440808ad8, 0x17a1f42e8590700606ad9, 0x1742c8340440805ada, 0xfe19c300240440806adb, 0x13a2784803204c0800f01a020038aadc, 0x5f0a01181802c04c0807add, 0x17c2388a1082085ade, 0x5f09c1201702c0500807adf, 0x2744a0800700d0110200300509ae0, 0x2e42c8940680505ae1, 0x2744c8340440805ae2, 0xbc1f03c03c0485ae3, 0x4985f130258480560a00901102003c068cae4, 0xba1682401a0280206ae5, 0x7f0e01981802c04c0807ae6, 0x9f1102181602804c0807ae7, 0x12223c1a0320280486ae8, 0x13e24c468240440806ae9, 0x740a00d01401c0206aea, 0x4f89111e1fc3883205c0a813024044080caeb, 0x9f1202181802c04c0807aec, 0x5f0901181602804c0807aed, 0x9f11c2201702c0500807aee, 0x12623c480560a01086aef, 0x5f0a613c1802a0440807af0, 0x2742b85109e220240180280209af1, 0x710cc1801902804c0807af2, 0x9f10e17c1602804c0807af3, 0x13a264480500841006af4, 0x5f0a81001a0280440807af5, 0xde8710b61442e01a0280208af6, 0x2bc278980700605af7, 0x13e1fc2f8720cc0c815026048080aaf8, 0x164278360680505af9, 0x1201602804c04808810018020030aafa, 0x17c2482a0480885afb, 0x488710d81381702c01c0308afc, 0x2b42689a0740685afd, 0x24c4881a01c0205afe, 0x4f88d0be1344aff, 0x27c3685f0580305b00, 0x2f8700900c01602804c0808b01, 0xcc1881a01c0205b02, 0x1f42e83d0b40e81c01a0280409b03, 0x17c2984f0640b8150240440809b04, 0x2f8520800c8140260480808b05, 0x24c2989009c1202101a01c0209b06, 0x2244908a0a0128190300540909b07, 0x1521e42c8570920d86b08, 0xbe1242102a0480886b09, 0x13a260480860a01302304003c068ab0a, 0x4988d1300901102003c0688b0b, 0x2744b8931300c8130200340209b0c, 0x510621200d01401c0207b0d, 0x4f85f1200c01602804c0808b0e, 0xbe1441f85c0900c81802a0480880d01401c020eb0f, 0xa21142401a0280206b10, 0x17c380440600b0150240440809b11, 0x9312c2401b0300580887b12, 0x17c2c80f0180280486b13, 0x1402404206c0c0110200340209b14, 0x2f8620a01301802c0540901101a028020cb15, 0x4e83e0700c0150260440800f01a028020cb16, 0xfe1a8310300540901101a028020ab17, 0xbe11c280300540886b18, 0x1fc3503a0700c81802e0580a812022030048db19, 0xfe1881802a0480881001a028020ab1a, 0xbe0f4148210e0120220360600b00f01a01c020eb1b, 0x25c3d8770d6130250440740e01602a048068db1c, 0x6208c2a04c0901181e02c050038ab1d, 0xbe1101802a0480881001a028020ab1e, 0xba1442f01e0340506b1f, 0x570a213c2e03c0640987b20, 0x1fc3b8590ae14c1c0320540989b21, 0x3b0620780d81a0140200088b22, 0x138230780384b23, 0x5f0b81481e03204c0907b24, 0x550a21d8310140200087b25, 0x2c8550f40e81c0340340508b26, 0x3f87b0ce154288140200088b27, 0xfe19c2b84f05c0b015024028008ab28, 0xfe15c2786c0780b81602a05009812014020008eb29, 0x330600640a0130200200088b2a, 0x750b22501c0340300507b2b, 0x1c8231c43802c05408810820018028008cb2c, 0xbe10c2402c0500986b2d, 0x2182904808c0c8140260200089b2e, 0x720c4178220280086b2f, 0x2885c08c0f01902e04c0388b30, 0xfe18c3302c0500986b31, 0x5f0a20e4240460780c81702804c0880d01401c008fb32, 0x17c288470780b80d01401c0089b33, 0x144240460840f0140260440680a01001c008db34]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x90340383020, 0x780b80d0120200186179, 0x7e0bc118180240186247, 0x14585f0ba0241e02e034040825b, 0x241e01a024040529b, 0xbe2081e03804c0780d01000c008a29d, 0x17c0a83c05c0980d01001c0089399, 0x5f0ae11c3404a0780b81602804c078b414, 0x17c1902e0540901102002000894a0, 0x285012a281e03605809074e6, 0x23c4187f0aa1d01f0340640c011014020008d4eb, 0x5f0ba0841e0240440680a01000c008b4f2, 0x17c2483c05c0680a01001c0089500, 0x15c278180240185509, 0x5f09209c1e02e0340387539, 0x5f0a20f4240300440680a01001c008b57a, 0x17c288420780e01a03204c0901001a028008d57d, 0x7f0d01981602804c08075b3, 0x27c438aa14828855ff, 0x2f84907e0a44602, 0x2f85d07a1a0280420580a013020034050c611, 0x516174138090780b816022034040a630, 0xfe19c3a01a02800866a7, 0x17c2483d05c0680a01001c00896d0, 0x2f8440840a01302404408086db, 0x5f07e1a0330440840a01302003c068b700, 0xfe1b03402e0580a01301a028008a70b, 0xba1782c01e0340406727, 0xfc1185e0b81682101a0200089729, 0xbe0f00d01202001867a8, 0x2a01c0d01001c00867af, 0x28501aa2037b2, 0x164710de0bc1682101a01c00897b7, 0x17c1f85c0780981202203c0189807, 0x6f05e0a8140270140200388817, 0x1fe37c1f823084008681b, 0x3f85906a260430520a0118210400580981102003c0690832, 0x8e1502101a0280086836, 0x17c2e82d0780b81101a0200089839, 0x5785109e10c18022020008883c, 0x3d04e08c1701a020038783f, 0x240183c0340405841, 0xfc1c8230bc1602101e0300089844, 0x2e83d0420780d0140240408845, 0xf41085a0b0068586e, 0x2f84905e0680a01001c008888f, 0x3f8640640b81502404408088aa, 0x8087f0ba0f43404205c0680a01001c008c8b9, 0x4c88f02800848bc, 0x461402403c0600680a01001c008a8bd, 0x2021741e8270461201401e030040a8c0, 0x41582c0f01b0220200087911, 0xbe1741e82f05a1181802203c0680a012020018e917, 0xfe1a01702c0500981001a028008a91b, 0x8f1060e019026028008791c, 0x9d1221682704806c0d00c014024018b91d, 0xbe1741e03205c0b0130240440680a01000c008e923, 0x2e83f0461780d01001c0088924, 0x9b12e0b8140240400780c014024018b927, 0x2f85d07a0b42402803c0680a012020018c928, 0x9d07e1602904a0700c81301a028008b92a, 0x3d06a0bc0c012020018792e, 0x118150780b80d01001c0088949, 0xcc178220200085953, 0x2f84e05c0b0150280480808954, 0x158210780784955, 0xbe144248230780c81001a020038a956, 0x6e0bc0c0120200186959, 0xf41582703c0505966, 0x5f09c1301702c0500981001a028008b968, 0x2f84808c0a0130240440808972, 0x51a3fc2e85906209c048520a01181e03a06c0901101000c0092974, 0x4d88713c0404976, 0x871060f01702c0340407979, 0x1061742303e0780e01301e030018a97a, 0x1a785f0ba0f018026020018897c, 0x1742883a0680a0597d, 0x17c2383d0500901102003c0509980, 0xec198220200085981, 0x4d8870be0b0140260400408983, 0x2742e85a0b01080d0140200089984, 0x5d0ae0ec188270bc1181e01a020018b985, 0x520941c01e0300406986, 0x7d0be0a0130240440807987, 0x5e09c11014020008698f, 0x4042e83d0840e00d01402000899d1, 0x720bc1101402000869ff, 0x2f05c0780c8130180200388a88, 0x17c2382a0480885a8e, 0xba1781e02e0440680800e00c008aa9a, 0x17c2e8150780b80d01001c0089aa8, 0x5d0a41101902a0480807aa9, 0x2644183c05c0385aab, 0x1fc3382a0480885aae, 0xc707e0bc1385e0b81682704403c068bab0, 0x7f0c00a0130240440807abb, 0x8187d0ba164330180200188abe, 0x4b8870be11c4c08203c0688ac1, 0x1e8230600b80d01001c0188ac7, 0x2f0780680800e00c0087ac9, 0x1641385e0b41081101a01c0089acd, 0x4183c0700980d01001c0188ad0, 0x21c4181a0200385ad1, 0x2f8340640c0170260440680800e00c008caeb, 0x2ec598a717c0405b03, 0x4044185d10c1982303c06c0880c01000c008db19, 0x4e8511041882d0420700c00d014020008cb1d, 0xba10c2f01e0340406b20, 0x158270780784b2c, 0x1462f85701a0200386b2e, 0x2f8510840e81802e0540901101a01c008cb30, 0xbe0fc1885a09c1282402e0580a0ab32, 0x9c1281e0340505b33, 0xe21943101a0280086b34, 0x7a0c41101a0280086b35, 0x2f85d0b01181702c0500800c012020018cb36, 0x17e2ec5382a0480886b38, 0x17c2885c0840e81c0300580a812022034008db39, 0x5f0b81381e03205c0a81202203c068bb3a, 0x4e8990640981001a0280088b3b]
private def patchWords2_1 : List Nat := [0x13a2444101a0280086b3c, 0x25c4985a09c1205b3d, 0x1010ba0c41283c0340507b3e, 0xa21142101a0280086b3f, 0x7f83f0460842a05008810820014020008cb41, 0x4e8820b41402101a0200088b42, 0x4e8830700a01301a0200388b43, 0x570b01201d0380500987b44, 0x478870280084b45, 0x370b0120230400500987b46, 0x5f0a61441702c0500807b47, 0x2744185d0b41602801a0280409b48, 0x17c188500900680a01001c0089b49, 0x2984f0200084b4a, 0x388510862f83103a0700880f01a020008cb4b, 0xbe1402103c0700d0190260480800d014020008eb4d, 0x17c280300440780d0140200089b4f, 0x808710ba1444b50, 0x13e25c4382e0540906b51, 0x1010ba1642101a0280087b52, 0x144278480840e0140260280089b53, 0x1321702703204c0800d01401c008ab54, 0x28c218980700605b55, 0xbe0b42d04e05c0a814024044080ab56, 0xbe11c2d03a0540886b57, 0xe41183c01c0305b58, 0xf01700e0180105b59, 0xfe1642984f0d41901702c05409011018024018eb5a, 0x780900900e0180106b5b, 0x2884f0900e81a0280240108b5c, 0xba1442403a0680a06b5d, 0x1702201201c0105b5f, 0x3d05a08c0f0180280487b60, 0x2ec588a60240185b62, 0x17c2e83d0420c01602a0440689b63, 0xbe1742883d0900e01802c050098ab64, 0xbc1e0240240105b65, 0x9f13a2442a05205c0b014020028048bb66, 0x1010ba1201d0380680a07b67, 0x2f85c09c0b81602801c0108b68, 0x13c2e0440240105b69, 0xbe1142402c0500986b6a, 0x2f0700980c0120200187b6b, 0x1010ba0f4188480700a07b6c, 0x7a0e41782c0280306b6d, 0x5d0ac1080d0140200087b6e, 0x1682503c0684b6f, 0x5f0b6114180260400307b71, 0x5f08a0a0130240440807b72, 0x598be1680d81a01e0340508b73, 0x3f8700600b0150260440808b74, 0x17c2e83d0600b0150260440689b75, 0x289012a283b76, 0xa41183c03c0485b78, 0x9c1282e0340385b79, 0x2f84e0640b8150240440808b7a, 0xcc148220200085b7b, 0x2f8520640b8150240440808b7c, 0x3e85f0ba0f01d0220340088b7d, 0x5709c1201d02e0500807b7f]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x34008be1640485001, 0x8b10207830ca, 0x1b01a038313b, 0xdb182030313c, 0x1c82107c078413d, 0xde13c078640c017023012008000a140, 0x5901c0203158, 0x36064068540841006161, 0x17c1e84c04c0880d0140100089169, 0x1b23041f82503c0106172, 0xd91820303220, 0x2f84505a06c0683e0740e01a02e0540a0c246, 0x28b0ba0241e02e034040725b, 0x8089d1361fc2e8620b0130240460780b81602a0480800d01402000942a0, 0x9d0fe1f43085f04000072a1, 0x2c83f0461782101401c00882b1, 0x2f85d0120f01702203404082b8, 0x27c4484707a0ec2e05a0941202201e034020d2bc, 0x2f83b04e1201802a0440800f01a028020c2c1, 0x13220c4e03c05c0b062c4, 0x1f03201201c01052d7, 0x777ef404832ff, 0x148250e01883002003c0488342, 0xd80e0100084347, 0x7f0c21901d0380540107376, 0x2c84d04a1d83605c0880e00f018028030c37b, 0xb20540185e01c020638e, 0xf41083e03c0685399, 0x3045087d0ba1643f01e030048939e, 0x1782701e0f81c03403c04883a6, 0x5f07e0ac1284808c08073d1, 0xb90ba1642281201c01073fa, 0x13a2041d03805407863fc, 0x2183f0bc1200d0100100088404, 0x1fe3bc71818010018640f, 0x36034220420800086412, 0x7f8f91c20304419, 0x27c4284c0901185425, 0xfa1843503a0700a86429, 0x3e47089f102078542d, 0x2744c896028008546a, 0x9e1381682704803c0487498, 0xcf540815026a2054e3, 0x13a20c2c04808c0f01702c034040a4e6, 0x4d8871380f01702402800884f2, 0x5b8570a611c1c03204c08084f7, 0xfc0a8480700c01001a0100089501, 0x17c0a8420780680800e0100089539, 0x540680301c0205561, 0xbe1142700e0180206564, 0x1742c83d0f01a02804a0300209566, 0x470840e81b0220340087569, 0x3e85d0b21341c01801c030856f, 0x1fe394240460100186580, 0x390881082003c01c0307591, 0x1be30c6c0180100186594, 0x1642e04c01c03055b1, 0x2a0680700c01000865b8, 0x4e04c0901180f01201c01085b9, 0x5f08a0940786a0c01701d02e0580a80f012008000f5bc, 0x1fc3283f04a0b055be, 0x3706201201c01055c5, 0xfe1f43083a0700a865c6, 0xba1641c84401c03065d4, 0xd81901bdd045db, 0xd81980800c01001865e4, 0x5f08a0941081b01a0b075e7, 0x5f08a0940785c0740e01a02e0580a80f012008000f5e8, 0x32c6081e02403855ea, 0xf81a01000845f6, 0x730be1440786a0b41502303a0600b015022024000f5f8, 0x9b1302182c0520a011875fc, 0x174208da1b03285610, 0xbe1140d80d0740e01802c054098a612, 0xd91ec3d0710de1ac0787622, 0x1c4370670c40a814021014020008a626, 0x20c2e8510bc0f01301a0200189630, 0x2804c08c1001802603c0688633, 0x308600640c41802a0500841009635, 0x6f0c8180090040040007641, 0x1010ba1281d038054088767a, 0x2f05201201c010569e, 0x5f8a10c01782c01e03000086cf, 0x3786e01e02403856e2, 0xf21742c85709a03066ee, 0x2b04207836ff, 0x21c3c8770d61641d03806c0a89702, 0x1482303c0484708, 0x2f84505a0940d80d0540988716, 0xba1442701a01c020672a, 0x730d41881d0300540887749, 0x760e01a831060060088774a, 0xbe0f4168480500981101e034050a75e, 0x7a0e42a042080080675f, 0x7d0ba16c2c8490340207768, 0x450941081d0300540887771, 0xba1042f03e0740e06776, 0x17c1e8640c41501a0240440809778, 0x1e85a0a0108200220340088782, 0x3c068090080080086788, 0x2f8490980c0140260440800d014010008c795, 0x7a08c3c0680300206797, 0x7f0ca2700f01201c010779e, 0x538a00e819030014008000879f, 0x8087f0ba10c1382302603d4406208c0f01701a02000907a1, 0x7a0bc1181801001867a5, 0x6e0bc1801802001867aa, 0x1642e04401c01057ae, 0xf41082803402057b0, 0x5f07a0dc2103a05c0880800e010008b7b5, 0x1f8210fc1e03001e03000087b6, 0x460e80d00e01001867b7, 0xbe0f42d0420340400700800c008a7b9, 0x630be1140d80d07c0e81c02a050098b7ba, 0xdd1b22742e83d18006077bd, 0x2784e01e02403857bf, 0x1823782f05a0b007867c0, 0xf8010340600900800c01087c4, 0x3b8590ae1341c01802803087cb, 0xbe0542d0440840680800e010008a7d0]
private def patchWords3_1 : List Nat := [0x9d042014360660780e00800e018020b7d5, 0x430821602804a0600b01501e030048b7d9, 0x360680700a00a00e01802087db, 0x3446481e02401057e3, 0x360640689410420067e7, 0x1fa3c4718e803402067f3, 0x3ff02b00037f6, 0xe91121782e01e0340407803, 0x1e43786c0280305818, 0x1b235c2e8de0bc0680a010010008a81d, 0x1fc328ec1d03985824, 0x3247e0e41c43703c05e0a01080d010010008d830, 0x420f81b01e0340606832, 0xfa1d0330620640981001a028008a839, 0x2d0461482204003c068783b, 0xbe174248ea1c8388683f, 0x5285f0b21141f03803c0608857, 0x13856094110210240440088863, 0xfe1f4348ea1c83886874, 0xae0942404003c0680c012010018a889, 0x1482305c038488e, 0x1ffb3d02a04c0780169004088ab, 0x9d1341682c05403405078b3, 0x5685f0b61642681e03406088fa, 0x16c2f05c03c0485902, 0xfe1943602c050098690a, 0xae150210400640981001a028008a910, 0x27c4384a0881085911, 0x2742c84d0d80f01c02c030030991e, 0x1010ba16c3920, 0x13e20c4304c0901186923, 0xff1d03982604808c1007924, 0x164278420280085943, 0x1682403c04c0780d0120100189955, 0xb615c740e61c01206968, 0xd90720dc1a8230280087974, 0x1be31c750e41c4328697a, 0x2744883a0680a0597e, 0x1e2344710de0bc1682101e034008a97f, 0x2182a0420800f01c0260300189985, 0x2c85e0b80384988, 0x7a0ec280420800886989, 0x6c8c301c030498a, 0xe417822028008598c, 0xdc17818024018598d, 0x370700980c012010018798e, 0x2e85907a0e44990, 0x1fe38c7c0180100186991, 0x420f81c01e03406069a4, 0x6c8c11bc07849da, 0x1ba3647a0e21c030069dd, 0x28902202439e3, 0x5104e138220420800c00d01401c008b9ec, 0xbc1382202800859f1, 0x2f83709c1302502e0580981001a028008c9f7, 0xedfac40d81901a02069f8, 0x118200320600981001a01c0209a4d, 0xf01201201c0105a66, 0xf81e01e0240385a67, 0x2f85e01e0240385a68, 0x2bc5f0bc03c0485a6a, 0x1fc3283f04a0805a6c, 0x1742c8d41843005a75, 0x3f8650b61542281a0280208a9a, 0xba124200300440806a9e, 0x27c4484a0881085aa8, 0x668c503c0684aab, 0x128500981202301e0340508ab1, 0x7a0c42d0480340206ab2, 0x3b8590ae14c3f01e0300488ab4, 0x274448900b41382503606008810018024018dab5, 0x7a0842d04e0940b86ab6, 0x890b61041385c0840f01d02a03c048baba, 0x4f8900600b0150260440808abc, 0x2c84f0280084ac3, 0x5f09c1001702804c0800f01a028008bac9, 0xdc108280340205acd, 0x16c288520240105adc, 0xc107e0f41081e0240387af7, 0x3f0720843e06c0cc0107afa, 0x1442481201c0105afc, 0x1d83106c0104b05, 0x214328b80700605b06, 0x220340287a0e81a06b0b, 0x1101a1e83a0680340507b1b, 0x1bc3e0640240105b1c, 0xff1b20e41086003c0007b28, 0x1742083a0700a85b30, 0xfd1e83802a0480841007b42]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x360342002, 0x2e85101a1384014, 0xba1441d80d09c128601b, 0x7f0fa1cc31838050098709c, 0x5121741185a0b01201e03a034040a0a5, 0x2f85d0a20342103a02001880b1, 0x1742884b07603c068660840409138, 0x1742180d09c040513b, 0x7a08c2c048030020613e, 0xd3c2e8590a20ec068660200189140, 0xba144078070840686144, 0x27c4184c0901185146, 0x174068de0bc138514b, 0xba12c7a0e81c01006150, 0x1f43882d0580a813825048084078a161, 0xea1c41682804a0881087172, 0xfe1f80783175, 0x5f0ba12c7c0e81cc1607186, 0x3b07209c0783e03c01071a6, 0x2e84301a13841c7, 0x4c8951380f01702402800881c8, 0xba12c0880f01a16861ce, 0x5208c0883c05c07861d6, 0x1101a02431e7, 0x5d0720440684e05003871f9, 0x3b0ec1c0330300200187203, 0xe51381782e01e024010720a, 0x1fe3a4250440840786217, 0x5e85d0b21443c0700300408229, 0x27c438960080085246, 0x620f81901e0280486249, 0x17e29c5206a0c81886280, 0x24c4885a09c1205281, 0x10e1fc3380d1300406289, 0xba16420014004000628a, 0xac1f03603c050528b, 0x2641189c09c130240460780b81201e028008d2a0, 0x19c2e8590a20342103c02001892a1, 0x3d05609c0783606007872a2, 0xff1c83882504408410072a7, 0x1c82f02800842ae, 0x4387f0ee19c0681402000882af, 0xb6114680cc18c14062b0, 0xba03c068de0bc1081c014024020a2ba, 0x1740681201c02052c0, 0x4042d85e03c04852c3, 0x1f2364740de0bc1382401e01c020a2cc, 0x7a0a42804a08408862cd, 0xf41d82701e1c03506203c04092d0, 0x2f05c0740b81402003c04882e4, 0x5d0922701e03605002072f0, 0xbe1740684e02002062f1, 0x1582907807842f2, 0x2d8451e03b07305e03c04882f4, 0x6e09c2f05a09c0f862fe, 0x2e84907203c069001bc16021014024020c300, 0x2f8490521402504206c0788302, 0x5f0ba1241401e0240207309, 0x15217c2e857092078630a, 0x270bc1701e01e024010730c, 0x2744088a0b4160250340440809311, 0x1f83d0421782e04003c0008313, 0x1740685e024040533f, 0x174068de09c0205341, 0x1b63442d8571bc0786343, 0x3e85d0b61542481a0280208344, 0xfd1d23882804a0840787345, 0x3746c85d0b23005348, 0x3f47a8580a0128534b, 0x360142c05008c0786373, 0x54078580a01185375, 0x7ee160280460200186377, 0xd91823783378, 0x5b1a0330630c00a01187379, 0xae14c1d02e050080637c, 0xf8d61a8330437f, 0x17c258e81cc3805395, 0xbe60547c0e81cc020639e, 0xdd1b21646000e01801073a4, 0x2f04e03c1f03803c04873a6, 0x3746c8150122602e0580981180900e018010d3a7, 0xbc1480f01802804863a8, 0xdd1b22742e8c003c0600900e018010b3a9, 0xe41f03603c05053aa, 0x7a0e42f05a09c0f80f018028048a3d1, 0x3c03c0480700c00c01073d2, 0x2f84507e09443d3, 0x7e8fb13a0f44c05a0b00e083d4, 0x5b0bc1500f01802804873fb, 0x1813043e833fd, 0x3ec6e8d913a0f40a8091fc1600900e018010d3ff, 0x20216c0900c00c010640f, 0x2f85c0980480700c00c0108412, 0x3ec718dd1b2054048fe1f03c0750da1a81600900e0180111427, 0x150123f87c0f01bc3400900e018010b428, 0xbe63ec3f81501201c7f0f81d432060058024010e42a, 0x3ec798d90fe3f8750e21843003201e018018d42b, 0xd90fe17c760e618430033064018018b42c, 0x1f03c8780e61b43386405a0b01180900e00c010e42d, 0xec1482103c01054b5, 0x14c2182e0580a054e5, 0xfc1982f0ac140210180240189506, 0x2904e0940783803c0487517, 0x1782b01e028040551f, 0xdc1985a09c12055ab, 0x9e10c2301802401865bc, 0x2f8450b40e81c0340540a085e7, 0xbe1242d03a05408865e8, 0x2782d04e0900f81b03203c04895f8, 0xbe1742483a0540886641, 0x188290240104702, 0x5f0b41601d0380540a0779f, 0x1482501e0f81c03403c04887a4, 0xde18c3301802401867b1, 0x5f0b41381d02e0540a077ba, 0x1d83104201047bc, 0x1fc3182c05009857ec, 0x1fc3e86c0680c01602a0500989857, 0x7f0e81801a0280440807871, 0x4042d844024010587b]
private def patchWords4_1 : List Nat := [0x17c2a84502a03c5898, 0x1d82107c0784a69, 0x25c4383a05c0a85a9d, 0x1d8210480104ad0, 0x1b0330640600b0140260240109afa, 0x5384712c0d84b37, 0xae11c2503a05c0a86b40, 0x5d0981181802c0500987b43, 0xbe1742182c0500986b4c, 0x8085d0621201c0360500108b4e, 0x1d8270420104b58, 0xea194330380600986b5e, 0xbe1202304407c0901101e008008ab63]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x3e02c2000, 0x11c1c826034040501b, 0xf21d83a01401800860a0, 0x2f84303404040a5, 0x1f1a41702a05209405070ab, 0x2f81a02002040b1, 0x30340403131, 0x2f8220340404138, 0xa8111f03784139, 0xbe0ac16026034040613b, 0xe41e036018010513c, 0x1742d8470bc040513f, 0x69e1742c8510760342103c020018a140, 0xdd19c3202d04e0901007141, 0x3646f0dc03c0385142, 0x4e8961180b0150140180288145, 0x2644e096018010514d, 0x36c6e0d60180105153, 0x5f0860941401e0340507157, 0x6e8cb18e3e87c0c40bc1682c050008008c159, 0x2f84904e0f00f01a028038815c, 0x4e88c0680b015014018028815f, 0x6d8d31b80304165, 0x260490901141602501a01c0209166, 0xbe1381702c0500981001a028008a170, 0x16e29c2e04c0180186171, 0x5f0920a0130240440787179, 0x3905a1781e026034040717c, 0x16e2a45c018024028617e, 0x3fc7d8e70080085184, 0x6f0d41a03386005e0b00780d018028038c186, 0x3742f85d07a3686c0580981200f01201c010d189, 0x4f0720b42f026034040718f, 0xe81c01502704808c1007191, 0x3f47a8d81a0328519a, 0x13a20c0d01001001861ab, 0x3fc748fc024010521e, 0x6b0be12c322d, 0x17c218150b0020525e, 0x2fc5386a0c81885280, 0x3fc148580a81201b0300300500800e018020d290, 0x2f8470580a013020034040829b, 0x2f05809c0f01702403404082a1, 0xee1c8330380640a013020020008a2af, 0x2f8e218400842b0, 0x5902604432b5, 0xf41485009410852b7, 0xf40a80903404052b8, 0x2e80d02403842c0, 0x298510cc0d0180260440800c012020018c2c2, 0x17c2e81a02002052c5, 0x1ba2746f0820c41080d014020008a2c8, 0x5f0b61001802a0480881001a028020b2cd, 0x7f8df17a1742d8590840e81101e034008c2f1, 0x7f89d06a0c42a0500841001101a028040c2f3, 0x2f83b09c0b8150240440800f018024018c2f5, 0x5885b0a213c2481a01c02082f6, 0x2885c0980d01601401c03082f7, 0x1ae34c6a01a02802062fa, 0x3fc7380a00800852fc, 0xb6178270460600b813024040078a301, 0x3d0b0148230400640987303, 0x5f0521a82e04e0740c01702c05409011018024018f304, 0xf41f038034040530a, 0x5d0bc0d011020034040730b, 0x9e0bc0d011020034040730f, 0x5f08e0c41484207c0f01301a028040b310, 0x2f0b0148230140200087322, 0x5d01a1780f012008008733f, 0x9f07a1302404608009812022040078b340, 0x818770b615c4343, 0x1fa3a42804a0840786345, 0x2744f0980340405346, 0x3746c85d0b23785348, 0x3885b0a213c2481a01c0208358, 0x1e8270941102101a028040835d, 0x13a1f43185f044008635f, 0x540887c0dc190536e, 0x2f83d088108130240440808374, 0xfc1184c0901185377, 0x17f1ba6003379, 0xb21147a0ec028030637f, 0x1642b8531cc3181b018024018938e, 0xbe0f42b04a0881081202203c008a399, 0x7d8f1024010439e, 0x7f0c81881502404408073a1, 0x1642e00e01801053a4, 0x3ec7e0e402401053a7, 0xf21640a00c00800863a9, 0x3f07201201c01053b0, 0x17c238480640b01402603404093d9, 0x5b0ae1442e03c06409073e6, 0x2e45b0ac02803053ed, 0x2283d01e1081802203404083ef, 0xf41183e03404053f7, 0x591e83887000e01801073ff, 0x5d1f43e0750e80b41607400, 0xb21582a0140180086402, 0x1fe124780ea0981080f01201c010a407, 0x3c8750ec0104408, 0x388510c41081a022028008840c, 0x1642f05603c050540d, 0xbe0e42702804c0800f01a028008a40e, 0x808790ba1644413, 0x590b81580a00c0080087417, 0x1bd3801f03205c024010741c, 0x31c6f0d8034040541f, 0x1ba3786d01e0340506424, 0xec1d03983e01201c0107427, 0xf11f43a02d05409c1207428, 0x2d851024010442a, 0x7885a0a81382401e024010842b, 0x1502603c00b4a034040742c, 0x12c2481e024038542d, 0x1c0f01a024038542e, 0x790b215c2a862028008743a, 0x298491e03a87101e0240388444, 0x2f05a0840e81402203c0688445, 0x1942e01201c0105446, 0xdd1b43202d0580a8120744f]
private def patchWords5_1 : List Nat := [0x1ce3d00f01a0280086451, 0x4042e8430340205453, 0x2484303c048447f, 0xaa88034008448e, 0x2e83d1f03c06c0d00b00e81401201c010c4d7, 0x220147d0f41d005064e3, 0x5f0b80f01402601001874e6, 0x14c2484202000854eb, 0x1d8210b815844f1, 0x620941401a02802064fa, 0x9e0e41b82307c0e80f01a028008a4ff, 0xf90720dc118560840087500, 0x7c0e60b81180c0100100188501, 0x4f8830be10c4502, 0x1fc318530a21b009010018018954b, 0x2a01c750e40941106555, 0xf50263982e0460300187557, 0x11c0a8110b81105558, 0x9d0fa1e4250440840e01301a020018b559, 0xde1b01782d0580a4140755a, 0x3485309612422812014010855d, 0x1f00a008355e, 0x1fe3f4718180100186560, 0xba3e87c0ea1d0390710de1b03402c01201c010e563, 0x28102aa103565, 0x720dc138231f01602301a020018a568, 0xa81a018008456b, 0xd90720dc118560840087571, 0x1ba36c618de0300406572, 0x7d8f30200304574, 0x6d8c71b80104576, 0xfb036024028fc1cc0487579, 0x17c1b8270461582101a020018957a, 0x2f85c09c0f01702c050090857d, 0x1c82301c0304580, 0x590bc1702d04e0940f01702c034040b591, 0x2744d8981200d81101a0200189594, 0xd41882301c03055ad, 0x7f0f80bc1682c05002401085af, 0xaa11c2100a00800865b2, 0x1ec3987002003055b7, 0x5d0b41381d02e0540a075b8, 0x9d1040c01101a02804075ba, 0xfe1ec3387002000865c1, 0x7ee1e03806602001865c3, 0xfe1d83801001800865c4, 0x17c188290e41a82e04e05c0a895c6, 0x1782702800845c7, 0x178780e41c03406602800885c8, 0xee1cc3503a05c0a865c9, 0x17c1c82d0521381702a02000895cb, 0x27c4182c05009855cc, 0x2744a8380600a855cd, 0x7c0d01402400855ce, 0x3b87304a07c3506405400885cf, 0x2e40380317c2f055d0, 0x4e88101a27845d1, 0x2e4518a601801855d5, 0x3f903e00835d8, 0x5181f14c01845d9, 0x3e1b03406603405065da, 0x2544382e05409055db, 0x1362784a01e02804865dd, 0x12a2784901e03004865de, 0x9b13c0780c01402404075df, 0x5f0ba0f40f01a02402075e3, 0x1740f01a02404055e5, 0x34f07ad402f05a03404075ea, 0x13e26c4383604808865f0, 0x5908e0fc1782b04a11021018024018b5f3, 0x4a0f81d01e03405065f4, 0xff0b20fc7204808c1102002c050098b5f6, 0x7e0a42504408408865ff, 0x561102104006c0880f01a028030a60c, 0x4a088108200240440787610, 0x7e0bc1385e0b40780d014024018a611, 0x5607c1b02c04c0186612, 0x590a81081b0340440807613, 0x2f85d08e0c01602804c0808616, 0x5902600c361a, 0x2e4568b6008008561c, 0x2c8570700600a00c008008861d, 0x2f45c8b6028008561f, 0x1982f0200084621, 0x790b215c5e0b60280087622, 0x5b0ae1d03101a0280087623, 0x1050b24183624, 0x8085b2041f04625, 0xbe1702784e01e0340407627, 0x458891380784628, 0x540381a0200085629, 0x540381a020008562a, 0xfe1f43d867020008662c, 0xd3c1e830030040562f, 0xfa1d41c0300300406631, 0xb615c490861001006635, 0x4d8970ae1782c01e034060863a, 0x2c8570862602e03c0580980f01a028008c63b, 0x1f8230bc1702101a020008863d, 0x37c1f823084008563e, 0xf81a030010463f, 0x31c2a84d08a3786c05a0b00109640, 0x7d0e80b4160270480280088642, 0x33b0360143643, 0x1e43f07c03c0685677, 0x1ea394730180200186678, 0xf71ea3bc730180200187679, 0x4b082078367b, 0xfa1d831014020008667c, 0x546f0d81a0040568d, 0x1d437866020018569c, 0x1f43d86702000856ae, 0x3f8690ce17c1602804c08086af, 0x2d0a41102104003c06876c1, 0x11c2f05803404056c4, 0x1662f85a01e03405066e3, 0x8e1142d01e03405066e4, 0x14e17c2b84702804066e5, 0x2e05a09c1282204005c09086e6, 0x17c1e84a088108130240440809704]
private def patchWords5_2 : List Nat := [0xa70ae15423836068050770a]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1 ++ patchWords5_2
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x340402013, 0x990860f44e05e0b80e011014020008b014, 0x370b4160240460700a0701b, 0x2784301e00c40a5, 0x1d41b8780e4168270480740e015028028008d0b0, 0x27c3f86b0981202302a04808890b1, 0x9f12e21c4705a09c1287131, 0x281a0240384138, 0xb2040213a, 0x1721742c85709a030613b, 0x720dc4708009c1006140, 0x570a60f42c04a0740e07144, 0x174258e81cc380270400200189150, 0x270bc1682703e0780787155, 0x2f05b01e0180105167, 0x15c2383a05c0a85177, 0x19829020008417c, 0x16e1642b84703e018617e, 0x15c4a0820bc1600f01a028008918f, 0xfc1685e0b81502601e028030919a, 0xfc1185e0b81102101e00800891ab, 0x2b85305e170270480780d819014024018c1b8, 0x5f07a0ec148440540901101a028020b1cb, 0xbe164178290b801861cc, 0xb204c21e3, 0x3185308e10c3c0380640988213, 0x710ba1442283c048010721a, 0x12e2702e05a09c1202201e024018a229, 0x5d0b20bc1385a0440307239, 0xd0c0d81301e02c03b4e028008925b, 0x2c8150b80304280, 0x2f8570f01882e0380640c0150260480880a0120080090283, 0x2742b84307e2602e03c0700980f01a028008d289, 0x2f8490760a42e03603c0680a012010018c292, 0xbe15c1d85c05409011012018018a29b, 0xbc1502804e0840c00f01001c008a29d, 0x3530760dc32a0, 0x17e2dc538bc01c01062a1, 0xc307e0f41185e0b807872a3, 0x5f0b20a42e02203c01872ab, 0x5f0b215c2985c0700d816018018018b2b1, 0x9c118580780e80f01a02800892b3, 0x2f8330521701102002001882b5, 0x17e2dc5e0b80700c81300e018010a2b8, 0xbe0dc138780e4168270380640b8a2b9, 0x841f03a03c06852c5, 0x27c4683205c0981202000800892c6, 0x2e8510621502003405001082c8, 0x2544883c05c09052e8, 0x4e08e1180b81602a05007882ea, 0x1060d41885e0a81402101e020008a2f1, 0x2b05207832f2, 0xc41b02c02803052f3, 0x17c2c85707e0942e0380640b015026008008d2f9, 0x9f10617c4004e0900e019026028008b301, 0xbe0a42e04e0740c01702c05409011018024018e304, 0x2744b8630ae10c4a0820bc0e00f01a028008d305, 0x390420303306, 0x3b062020008430a, 0x590ae1342e03c05c090730b, 0x3b066040330f, 0x17c2282c0500985310, 0xf90720dc1a8e20280087313, 0x1642e05a09c1202304004c0880f00c00c008d32c, 0x2f84707c0b01301e018018832d, 0x1b02c0280404341, 0xbe15c1d8290b80b00f012018018a342, 0x17c2b8250b81381902e0580a810012020018d346, 0xbe1742c83d0740886348, 0x5a09c0f81d02e0540a0734c, 0x670be11412022008008735d, 0x2f83b05a170150220180188361, 0x5f05e09c2e03c0240407378, 0x20c2e8510e00f0180220200089380, 0x5f0ae170270480740b815028024018b387, 0x15c2984714c0d819026024018938e, 0x384e088108170240440108396, 0x770ca17c2b8780b80e019026024010b398, 0x7f0f41e01d0380540a0739b, 0x9d106168270480800e019026028008b39c, 0x17c2e0520800c81302002401093a3, 0x1d83304203043ce, 0x991222144101a02800873d9, 0x3c0660740b81401202001883e0, 0xbe15c2383a05c0a863e2, 0x2d8570b80e81702a02401883ec, 0x2644b8770ae11c1c02603001893ef, 0x5f0b215c1702804808073f2, 0x1c42e8510840f01202200800893f7, 0x5184913c0f81602804c07883f9, 0xbe15c188250b80b815020024018a3ff, 0x27c4382a0480885404, 0xbe1f02e03c058030641f, 0x27c438560a81081d02e0540909421, 0x13a17c2b87a0f01381d0380640c01702a028008e426, 0x9d11c2202d04e090100742c, 0x460e0190120200186435, 0x13e2742804c0940e81a02e05009812022040078e480, 0xbe164218030b8030648e, 0x1032081e83496, 0xf617c1b8270461e02d04e07c0e01802a028008e4a1, 0xbe15c2485c02401064a8, 0x1f83d0461782e04203c00884b6, 0x13e2341902404408064bf, 0x770b215c2986603001874cd, 0x9d1062382d04e09010074cf, 0x5f0721702103c0600880a010008008b4d0, 0x1d82102804044f2, 0x4e8830ae0f44704e090108200380640981101e0240110501, 0x10617c2c8451382382e04e090078a502, 0x4f84a0881081602804c0808503, 0xbe15c2e04606c0c816012018018a504, 0x2f85c05409011020018018850e, 0x1262342d0420740886539, 0x1640d807006170553a, 0x5f0b20ec1485c0440187549, 0x2304305c0980e81a0280200189559, 0x520941d01e0340506560, 0x770b215c298470300187568, 0x1642b8530b81301b0180180189569]
private def patchWords6_1 : List Nat := [0x5309a2302d04e0900d81902c024030b572, 0x27c4685a0a8138240420800e01802a024010d57a, 0x2c8190b8110210240440308583, 0xa8070700c81501e024010858f, 0xa62302d04e0900c81802c024040a591, 0x5e0e0130120200186594, 0x3a86f0200184595, 0x4f8070a8130240460841001d0380600a81101e0240110596, 0x570a81001a03205008075b1, 0x4f05e0b4150270480700c01501e028048c5b7, 0x13e2342104004408065ba, 0x10c168270480640c013012020018a5bb, 0x7f8590ae0dc1385e0b41382402e054080c5c0, 0x3fc1f83505e0b42a04e0981200a012018010d5c1, 0x490860a81082001802401885c4, 0x1642b82f04a03c3605c0b41382404607c0d81101e01801915c6, 0xbe1381a02e0580a814020020018a5c8, 0xbe1642b81f0b80e815024044018a5cb, 0x5f0b215c1285c0840e81b02a0440600a00c014018f5e0, 0xbc1482302401855e5, 0x7c0c80f01802804865e9, 0x360680cc0e81a02802001885ea, 0x360680680b81602802001885eb, 0xb215c2682904a1b02e01e030030a5ef]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xb21702025, 0xb2054205c, 0x7a0d4760e81cc15026048018018a05f, 0x164028030900785069, 0x59104120306c, 0x2c84907a0a44078, 0xfe1e03b0380600980a00c008008a08a, 0x17c1b8270461b02e02803c0680a012018020d094, 0x831380780900e018018709c, 0x5f0ae0a4138250461e02e04e0280480600a008008f09f, 0xcc1681f0b81502904c09405090ab, 0xfe16c2b8780740e01802a0500980a00c008008e0ad, 0xc907e0f41481e02403870b0, 0x2c8330900d81802a0440680c00c014020c0f7, 0x4c89c110138240400180108115, 0xb215c26838030030613b, 0x1a783d0760944141, 0x13a1642157, 0x2c8050500784158, 0xb30ae14c218360440087170, 0x5901a120317e, 0x9c2e04e0941101702403c050919a, 0x15c2e04e0780d81a03202804891a8, 0x290780901101200800871cc, 0x1642482b04e0c851ce, 0x330780780900e01801071d5, 0x304b4f07e0cc420f, 0x9f12c158260420180087213, 0x1c84e090100140140180088214, 0x1641c82903c0105218, 0xb20e424032050010621c, 0xdc138230b8150220420800a01201a0300480600a0100191236, 0x34f0b20fc128480640a0723d, 0x720a41281e028048624f, 0x2fc2f8430440085251, 0x1a1702b04206c0d01802804c0880a012010018e25c, 0xb20c424032050078626f, 0x2c82b0900784279, 0xb20a4118480640a80600a008008a27c, 0x1641582900a1205280, 0x27c2f8471381081200c00c0109283, 0x12620c4402e0580a06285, 0x27c4289c0180185289, 0xa40f8070480885291, 0x9c03c0480700c00c0107293, 0x9912616427048018010729e, 0x11a2142f05a07c0e862a3, 0x930b41382403e06c0c01602a04c0881001e028048f2a4, 0x3b0420a80c01201802872ab, 0x25c4484a0881080f01802804892b1, 0x1642483005408852b8, 0x4f05a09c1201f03806c0c01501e028048c2b9, 0x5b0b207832bb, 0x1641285004408052bc, 0xb20e42403c06c03062c8, 0x9a1041782d04807c0e81400a008008b2e5, 0x1220c41e0320500780900e018010a305, 0x421702b028034020630b, 0x931122601f0380600a8730e, 0x5f0b81181802c05009810012010018b312, 0x17c1e83b04e03c1b0240440800f01a028020d32c, 0x230500980c00c010018733c, 0x164158290900c85340, 0x1641e82b0900a05370, 0x1641c8360180105377, 0x2e05509a1302201c0320600a8937b, 0x9912a16427048018010737f, 0x164248360680c85381, 0x2c8490bc0784382, 0x520f01901e0240106387, 0x2f84d0580a80600a0100188388, 0x2b85308e0d819026024018838e, 0x931122704c08207c0e81c00c008008b394, 0x1061644a0520980306399, 0x590720cc2d04804401073a3, 0xa41e03603c01053c1, 0x785c0ac0a01202203c0680a012010018c3e3, 0xb90b215c0a00c00800873f2, 0xf01b01e01801053f9, 0x12a1641184e0900c81502803c010a402, 0x2c83304600c2403c03c0108417, 0x1f42c8330060f01c01e018010941c, 0x2c8330b41382402e0540a08420, 0x164268290ac090110180180289424, 0xb21341c8350440306426, 0x5906607c028480540a0743a, 0xb213420024044080648e, 0x2d8590661201c02e0580a81400c008008c4a1, 0x7f0ec0b01402600800874cd, 0x5a08c0f0180280486502, 0x1f83d0521782e04803c0208515, 0x1fc3b0620700c013014008008952d, 0x4e8891201582804a0881080f018028048c549, 0x72094108220280086568, 0x2302e0540980e01802a0280309569, 0x9f0b41382604808c0c812012008008b5c0, 0x3d05608c1b01e02803075cb, 0xae14c2703a05c0a065ec, 0x250ac108200360580a8130220400600a00c014018f5ef, 0x1d82504203045f1, 0x1fe27c4883d0760d41485c0b4138260480580500900c00800925f3, 0xa70ae11c2183604400875f4, 0x4f8870b4138250140080088603, 0x760941400c0100186604, 0x720bc128360280306606, 0x6605c0a8130250140180288611]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x1b235c648c50ae0206003, 0x6e168240460700a0601b, 0x5307a2702f04807c0e81c0280440500600a008008f022, 0x1c0360180104023, 0x288490240104025, 0x1680f0bc0e011012018010802a, 0xba1781f03a0700c0605c, 0x15c278380640985061, 0xbe1582a0140180086069, 0x921782a01e028048606c, 0x25c2b8510b81201f03c0700c8180260280480600a008009106d, 0x3e03da60120180086073, 0x7d0ae1682a0480780d81a032028048b078, 0x17c2381f008008508a, 0xbe1741e03a0700d01802a028028a08b, 0x64078360680885090, 0x5f702b7e03091, 0x320360640b81201201c0108092, 0xf61dc3402804c0806097, 0x4c07836060088509d, 0x98110b412040a6, 0x5f0ae0f4240380600a013022024010b0a8, 0x41582c0c030ab, 0xbe11c1385a05408860ad, 0x5e07c0e81c03002401070cc, 0x2984a0580a81100c01400880f7, 0xa10ba15c2081e0180107102, 0x2f981501201c250380540108108, 0xbe1242e0120180106116, 0x2644b8860b41382403204c080911e, 0x2dc580380600b0150260440809121, 0xb007c0e01b0300580a813022040008b123, 0x963a07005e0a81202001e028048a125, 0x620d8110140080086126, 0x3d03e03c2f0380600a011012018010b12f, 0x13e25c4385a09c1286131, 0xb71602981c03004c0807133, 0x1320c41585e0900f81e03a0700880900c008008e13a, 0x5d0b61242003c0740d014022040008b13b, 0xae1241881f01e1781f03c0740e0170260440800a012018011213e, 0x2f85d0740e01802a04c0888140, 0xae14c1e84a0740e06144, 0x5f0ba0a4128380600a81302203c010b157, 0x5e85d0a212c1c0300540888158, 0xdd19631c7d0f81881782d050008008b159, 0x3e87105a0a8138250480840789161, 0x4c0921202282501a01c0208166, 0x3b981f03203fc20120180108168, 0x13e244448920240106170, 0x1d01682a04e09011820014018008a173, 0x7c01838050098517e, 0xde1a8340670c00bc0780d018028038b186, 0x6e85f0ba0f46d0d80981200f01201c010c189, 0x2b8941041780f01a028008818f, 0x17c2e84906c0c0110120140109199, 0xee61742481f01e1781f03c0740e01402604808810012018011219a, 0x6483f07a0a42f01e03003881a8, 0x5f05a09c1185c0a413023012018008b1ac, 0x3f0760d41285e0b41382201e028010b1b4, 0x4e8990a01082003a0680a081b6, 0x2483105a1781c02203c0500900c008008c1c4, 0x2644189e0780e81402403c0500900c008008d1c8, 0xfc1480f0063b02f0480740e0180240440780a01201801111ce, 0x5f30337d031d0, 0x1fe27c4e85d0ae0f4108900a0120230400740e00f01201801121d4, 0x2b84f0c80d81702401c01081d7, 0x16c2e05601801051db, 0x2742e85a0700c01502804408091e3, 0x174248380600a851ee, 0x540980e01801051f5, 0x130bc0f81c03606007871fa, 0xb61782a01e0280486205, 0x54078380600985218, 0x12e22c4302804c080621c, 0x5d04e1782d03a0700a07225, 0x4f8860b4138240300580a013020024010c229, 0x2644a89c0b413824012018010922c, 0x570a611c1f82904e03c0185c0b41381c0300540880f012018011322f, 0x2f8470760a40185c0540880f012018010c237, 0x34f07e0d419831056d781d02e044080b239, 0x17c2e056018010523d, 0x360680ca0a0128523f, 0x3e0740d81901205241, 0x274448300540885245, 0x13225c298490bc0f81d03804c0800600a008008e252, 0x3686c0c80b41205257, 0x2f84302a020425e, 0x3786d0d80bc168526b, 0x3e87c0da1b0168526f, 0x360630460300185272, 0x1242f05c03c0485278, 0xf81b00603279, 0x3e079052030048527b, 0x3786c0d20bc148527c, 0x1782801e030040527d, 0x1782901e030048527f, 0x1782d01e0340605280, 0x69e17c2404607c0e81c0220280480600a008008e284, 0x3786c05e03c0605288, 0xa84808c020428a, 0x7f8290a81201b0300300500800e018020c290, 0x3e0750d81941285298, 0xbe15c1e83b04e03c0185c06c0c01101e024030e29b, 0x14825018024028529e, 0xb615c2485c02401862a4, 0x3e07504a03002852a8, 0x1061741885e0a01081f03803c0500900c008008e2b2, 0x138230780e80f01a02800882b3, 0x1321282204205c0a01202003c0600a012018010e2b4, 0x3e87c0ea0b412852b8, 0x2344285a0740e052b9, 0x3e07304603001852bb, 0x3e0730d818c11852bc, 0x3e03c018480700a062c1, 0x3e0740e609011852c8, 0x34f6a00c032ce, 0x2f84906e07c0783802401082f4, 0x3e0790e60a411852f9, 0x248310bc1401f03c0740e0150280440500600a00800902ff, 0x5d0920e40780d20037821014024020b300]
private def patchWords8_1 : List Nat := [0x7a148230400640986303, 0x4e881114168250340440808311, 0x5e148230140200086322, 0x16c25849018010533b, 0x3786c0d00bc140533c, 0x360680c60a01185340, 0x2885c0981200a00e0180208342, 0x1e0d81a0300580306345, 0x3e0780d81a01405348, 0x7e8f50a0128434b, 0x120230180100185355, 0x148230180240185359, 0x35506ad58335e, 0x3e87c05a0340605362, 0x1682501a0300285363, 0x3e87c0e80b4120536b, 0x3e074048030020536d, 0x3e0780ea0a01285370, 0x3e0780e60a01185372, 0x6c0285008c0785373, 0xa80f0a01184375, 0x3e0790ea0a41285377, 0x2d048034020437b, 0x2784c05e03c060537f, 0x2784d0980bc1685381, 0x2684c05a0340605382, 0x1681f01e0e0110120180108394, 0x931062702d04e0900307396, 0x2784c0920bc1485398, 0x2684c0880b41205399, 0x2604905203004853a3, 0x2604304603001853a4, 0x2483d03e03c2f03e0740e01a0280440500900c00800903a6, 0x2784c0900bc14053a9, 0x2e83d01e00c740e60bc1201d0380600a80f01402403103c7, 0x2f85d0920e01802804c07883d4, 0x2604504a03002853d5, 0x13a150240400740e01802a044078a3db, 0x2684c08a0b412853dd, 0x2604404803002053ed, 0x2b84f06a09c3203601c01083ef, 0x9807006033f2, 0x260490860a411853fa, 0xba3e87c0ea1d01686400, 0x2604908a0a41285402, 0x2602f04807c0e01400a0080089407, 0x260480860a0118540d, 0x2604808a0a01285413, 0x260440860901185417, 0x2784c05e07c0e0541c, 0x1781f03803c0605420, 0x1782d03e0740e05424, 0x2684c05a0740e05426, 0xff07e3882d0500941081d038024010b429, 0x13a1201c0340540a011014014008a42b, 0x1681d038034060543a, 0x1682403a0700a05444, 0x990ba1682303a0700c01702a0440780900c00c010f44f, 0x12023038050098546c, 0x14023038060098546f, 0x148230380640985470, 0x1682503a0700a85476, 0x140250380600a8547a, 0x148250380640a8547b, 0x1782803e0700c0547c, 0x1782903e0700c8547d, 0x260430460700985484, 0x260440480700a05486, 0x2604504a0700a85488, 0x260480500700c0548b, 0x260490520700c8548e, 0x4c88b0a41182003a05c0a00a00c008008c48f, 0x1481c0320300485496, 0x1401c03003004054a1, 0x1181c02603001854a5, 0x4907e0c40f80f0bc0f01c0240440800a012018010f4a8, 0x1201c02803002054b4, 0x1281c02a03002854b6, 0x12e2602d05203404864b7, 0x5b0ae3486305c0a411874b8, 0x1f8390461782101e03000884b9, 0x136260430520a011864ba, 0x13a2682d05403405064c2, 0x621782403e0780e81c0220280480600a008008e4d1, 0x5d07a3e0780d81a00e81401201c010b4d7, 0x25c478900a011854e7, 0xae1201d03805009864e9, 0x3703e03c0184807004874ed, 0x6e1202304005009864ef, 0xbe1681d0380540a064f6, 0x1d20f41481e02401064fc, 0xba11c1f83d1f41782d0480700c01102003c0500900c00800924fd, 0x15c2383a0700a854fe, 0x3046f05e0b40785501, 0x4e03c038360440106506, 0xb10ba1442281201c0107507, 0x1fe1742b8e81cc1201d038054030a510, 0x1bc3602f05a0a41406511, 0x1322704305a09c1200900c00c010a512, 0x1747d0f81d43a0720e21bc3606801201c010d513, 0x9d1321682a0480700c015024044080b514, 0xfa1d0168270480280087516, 0xfe1f01782d050024010751a, 0x9b12e15c2f01e034060751b, 0x13a2641a022028008651c, 0x2482d01e0e011012018010851e, 0x6385509a1146f0d80b40108520, 0x151380e00900e0180107538, 0x2644e00e018010553a, 0x540489c0700780900e018010953b, 0x17c2e8460740e01802a0440780900e018010d53c, 0x4f8830560e01401e0180108542, 0x1742a8380600a85544, 0x150bc140250460841001d0380680a013012018010f546, 0xbe15c238270540886547, 0xd41901d0300540880900e014010a548, 0x5b08a0f4188ec1cc1782401e024010b54f, 0x16c238360480105551, 0x5e85d0b61542483a0680a08554, 0x4c897098128230420800981000c014008c55a]
private def patchWords8_2 : List Nat := [0x8313c1782803c0740e01402403c0500900c008008f55b, 0x97130178250460840f81c026014008b562, 0x4b85b0921145e09c1102101d028024010c563, 0x5b08e2384005e0901001f02e008008b569, 0x4404e0900e017028028008856a, 0x1f60f41d83705a030656d, 0x25c2d88e10c2002f0520901001f02e008008d56e, 0xd10660c46f01e028048756f, 0x13220c2d855092114188bc0740d01202003c0500900c0080092573, 0xfc1485e0900e81c03003c0500900c008008d577, 0x12e2604505a0a4128657a, 0x4b05e0ac1302101e018008857f, 0xff07e3882d0500941081c030024010b581, 0x9d130140240380600a07583, 0x2642e85b0aa0f81e03a0680a01101e028008d584, 0x1885e0840f81c02203c0500900c008008c587, 0x9912e16c2188e10c178250480800f81702a008008f588, 0x1320c42f04807c0f01c02203c0500900c008008e594, 0x13e2602804a0900e014012008008a596, 0x3e87405e0a81200f014024008959e, 0x1f8370523e82f0480700c00f014024008c59f, 0x760c41682402401065a0, 0x1322580a00c00800865a1, 0x990a0120230400740b8150280480800a00c008008f5a4]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1 ++ patchWords8_2
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0xe01001, 0x158290180104014, 0x5d0b61542480d078050701b, 0x3e06c0783004c0506021, 0xf84a0640b0150220180088022, 0x6e08c2b0420300086023, 0x4e0960bc1681f03a0180108026, 0x4e8990600881001a0280208028, 0x1301e014302a, 0xba16c2403005c0a01300c008008a02b, 0x6c0783e06009811014008008902e, 0x9912e12c24847138218150260300500600a010018f030, 0x1240285e0240385032, 0x5d04607c7405e0b41081f03c0640a80a00c008008f033, 0xbe604c0885e0b40786036, 0x710d81a00a00e018020703c, 0x2d8530920a4098050bc078803d, 0x2f85b06009810012018010803e, 0xbe16c0a80d0900386044, 0x2644183e0780a00a00c008008904d, 0x3510ba0a40f85e07c0880a00c008008b050, 0x6c0285e0a0078505c, 0x5e85d0b61542481a028020805f, 0x4303e1281902c0540307061, 0x2e84908e0c42f0240440780a010008008c06d, 0x4c8511d83982d04e09007809010018018c08b, 0x5d08607c2f03e0680c81602a028030b093, 0x5b09211c2f01e0080087096, 0x6f84d0920fc1182e050008809a, 0x16c0d80508c048509c, 0x6e0a41185c0a4048609f, 0x1b8290a01282101e02401080a0, 0x1f20dc1282300800860a3, 0xe906e0a41282300800870a8, 0x9e11c2284202800860aa, 0x9d11c2201d02e05008070b7, 0x11c2285e0840f81d01400800890be, 0x7a0a40d80f07c0c01101e028008a0c1, 0x5f0ba0c01602804c08070c3, 0x1782e03e05c0a01001e02804890cb, 0x2c45481201c01050cc, 0x1b8330463e02901802400880db, 0x13a2444a05a0a812060e5, 0x13e20c2404605009860e7, 0x5b0ae1242003204c08070f0, 0x3603c2f05c07c0c01101e028008a0f7, 0xd81301e02da701e02800880f9, 0xba06c0785e06009811014008008a100, 0xb606c0285e0900786106, 0xbe10c140260440806107, 0x1f43a02d05409c1206108, 0x7f8f81d016824046008008810e, 0x1240d80508c0485113, 0xfc1384a0881085114, 0x1fe15c1f8290b41382402203c0500900c008008e115, 0x3e41e8371d80305118, 0x470860f41b8e80bc1201502403c0500900c008008f119, 0x2d8530b8030411e, 0x1f20f41b80c008008611f, 0x1960fc1b82b03c0506120, 0x7e8e80b41502704808c1008121, 0x7f8371d41682804a08c1080900c008008c123, 0x560f81901e028048612f, 0x13a2644b8470b41281902804c080a132, 0x5d0921141f8370bc1081802203c0500900c008008f133, 0x5d0860fc1285e0b40c01702804c0780a012018010f139, 0xec18832024010513a, 0xf906e0d476014018008713e, 0xff0ba1547c05a0901180f012008008b140, 0xf906e3b00a00c0080087141, 0x13e224290460800e815022008008a144, 0x4c85208c1001d02e0540a00a00c008008c147, 0x1b02603da701e028008714b, 0x8e10c1e8370bc1682402803c0500900c008008e14c, 0x25c4582804c080514d, 0x12c2385e03c0505168, 0x1a783f052d4841ad, 0x2704700e01801051b0, 0xa21782901e02804861cd, 0x1fe3ec1f83b06e3880900c008008a1db, 0x22c4c04808c0e81702a03c05091de, 0xa61140f88c0680c816012018010a1e5, 0x8b11207831fc, 0x27c44896008008520c, 0xfa1d41682704a028008720f, 0x1f03203f020120180107211, 0xec1b8310240105213, 0xf81d41682904a0200307218, 0x5b0a61241e03a0680a00a00c008008b21c, 0x7d83d0760dc0f012018010822f, 0xf306e0cc188e20200087239, 0xb61542484c0780e81a02c050030a252, 0x24c4182e0580a05285, 0x258490bc078428f, 0x2704b01e01801052b0, 0x13a2782f0500740d014022028008a42b, 0x540781e018008551e, 0x7f8fb07a0ec1b812018010856b, 0x17c2284807c0901101e00800895a6, 0x16c2385e0940b81502403c05095aa, 0x2f8320600b81502404408085af]
private def patchWords9 : List Nat := patchWords9_0
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x2f03603c0680a00e0180208003, 0x600502004, 0x4e0502009, 0x3600c1501e028030600b, 0xb80502010, 0x1f0120503012, 0x360a80f0140240306014, 0xa21180c0120100186021, 0x290360f01902603c0487022, 0xff1f20f40a00e0180107023, 0xa41e01e0240105025, 0x6e09c2b0460300186026, 0x609c140b83028, 0x17c2e03c05c0b0140120180109029, 0xbe0a814022040050602a, 0xd80900a1781e02e0500800f018028048c02b, 0xdc1881b0bc1701e02803c048902d, 0x3f85d0b6034028400640b815024044080c02e, 0x360a81401e0280306030, 0x6e09c2e0280480880f012018018a033, 0x7606c1b0320280486036, 0xbe03c2e03c0600880f012018010a03c, 0xa4098051d03987005e0a01180f01a01c020d03d, 0x5e0980d80f0180280307045, 0x6e0600a00c0080086047, 0x1180304c0304048, 0xae11c1b8f81c41782d04805c0a80f014020008e049, 0x14c1f82f0bc1681d03005409011018020030d04d, 0xf8140240084050, 0xae0680900a0100186051, 0xff1d20dc188290200087055, 0x7a0dc0f0180180106057, 0xba12c21034044080605a, 0x17c178460540900f014024030905b, 0xf41401a028020505d, 0x1281f0060504061, 0x1740f85a0340505065, 0xff0ae0dc7c0d80b41282302e0500780800c008008f071, 0x274288ec1cc1782d04e0900a81202203c060090100180191073, 0x1a0242077, 0x4042e81b00a1b03304603c0309078, 0x94140140180205079, 0x418980bc1481702c050098807f, 0x1b20dc0a00c0080086082, 0x15c2883f0623b02f05c0780a81202203c06009010018019108b, 0x4e0240285e0b81181e032048078a08c, 0xfe1742d83c0740a81401a014020a093, 0x3c0185208c0485094, 0x30a41181e02403c048709a, 0x850b41382604808c0d01802a0440800f018024018f0a3, 0xfb1f03a82f04a0740d01401201c010b0a4, 0x2e85a0840e81a02a04408080a8, 0x1182601801840aa, 0x118200320600981001a01c02090b0, 0xbe1740682803c04860b2, 0x5f0640b81502404408070b3, 0x261782d04605c0a00a00e018020a0b5, 0x9e0bc1401d0340500881001e024038b0b8, 0x8e1781d02a0500800f014008008a0b9, 0x2f84704e0c01502201801080bc, 0x2744305008c0e81a02804408090bd, 0x11c2f03a05c0a81202203c05090c2, 0xd80503c00840c8, 0x1742583405008050c9, 0xff06e0d40c01401800870cb, 0x891061302404603c04870d0, 0x17c1b83004c0880f01001801890d2, 0xa6014740e61c01782d0460740b81501e030048e0d7, 0x5e03e0780b01201e01801080db, 0x1fc0c0600a01201001070dd, 0x1781d02e0500800c01402404090f7, 0xd8057f00784100, 0x5409c1201401401c0207139, 0x2e853086034414a, 0xf906e0780a00c0080087155, 0x5f0ba0c0140260440807156, 0x6e0d4118180280086157, 0x7a0dc1681801c030615a, 0x1742881a028020515b, 0x4f84f08e1782102c0500981001e028008c15c, 0xff1f03602d0520941180f010018010b15d, 0x9e1782a01e0280486162, 0x16c2381101a1781401e0280389163, 0x2f8470840b8150240080088165, 0x1860fc1185e03c0606166, 0x3641e82d01c030516a, 0x5d08603c0185e07c0e817028040078b16b, 0x3f05a1782601e0300307170, 0xea0bc1682804a0881081d02e0500981201e0300500900c00c0113172, 0x16c2385e0900b81402003c050917c, 0x2a83f05210818022040078817e, 0x3e41e8ec01c0305180, 0xbe0a0130240440806181, 0x3e41e83705a0305186, 0xb41382403c04c0780900c00c010a18b, 0xff1d60f41b82b018010718c, 0x1fe0f4780ec1d414025042018018a18d, 0x1b20f41782d01c0306191, 0x4f05e0b80d01102003c060819a, 0x4b06e1782302804c07871a2, 0x1f43e02d04a09007861ac, 0xba1242503005408861b4, 0x3641e83701801051b5, 0xfb1f0178250460740d01401201c010b1c9]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 82 768 tree10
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
  checkChunk 12 4095 82 468 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 106500640 0 ps94 [(11, false)] 2693 c94_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c94_n12

private theorem c94_n12 (h0 : CheckpointCase_c94_n12.chunkGoal0) (h1 : CheckpointCase_c94_n12.chunkGoal1) (h2 : CheckpointCase_c94_n12.chunkGoal2) (h3 : CheckpointCase_c94_n12.chunkGoal3) (h4 : CheckpointCase_c94_n12.chunkGoal4) (h5 : CheckpointCase_c94_n12.chunkGoal5) (h6 : CheckpointCase_c94_n12.chunkGoal6) (h7 : CheckpointCase_c94_n12.chunkGoal7) (h8 : CheckpointCase_c94_n12.chunkGoal8) (h9 : CheckpointCase_c94_n12.chunkGoal9) (h10 : CheckpointCase_c94_n12.chunkGoal10) (h11 : CheckpointCase_c94_n12.chunkGoal11) : ReplayGoal 106500640 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps94) permsOK94) (by decide)
    (fun v => CheckpointCase_c94_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop := CheckpointCase_c94_n12.chunkGoal0 ∧ CheckpointCase_c94_n12.chunkGoal1 ∧ CheckpointCase_c94_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c94_n12.chunkGoal3 ∧ CheckpointCase_c94_n12.chunkGoal4 ∧ CheckpointCase_c94_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c94_n12.chunkGoal6 ∧ CheckpointCase_c94_n12.chunkGoal7 ∧ CheckpointCase_c94_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c94_n12.chunkGoal9 ∧ CheckpointCase_c94_n12.chunkGoal10 ∧ CheckpointCase_c94_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c94_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
