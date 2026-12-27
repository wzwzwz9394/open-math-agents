import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps33 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[1, 0, 2, 3, 4, 5, 6, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK33 : ps33.all (permOK (FixedA 32625152)) = true := by decide +kernel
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

private def c33_n12_28input : List Nat := [0x54000102a0002016000401c00084440010098002050800402500083010010222002040c0041104008050801006100208120040224008011801088080201090040206008020c01003040210108040061008011201060020208804040140808804101001820204084040050808, 0xa800200b00041110008026001014200201140040a04008088801008300200a100400c2008402401020480200890042006008008c010480402014080402090084006010040c0209004040220808402101008120206002042010408102081000c102100420404084083800008, 0x11804090080811010100502020802404010480801090104006020040c0400418081200810044102001820410084081010810006102080120401024080044810180082022010400502082010410102082000c1041004208040841000508206800020a800040a800080a80010, 0xc1081004210040842000508407000040d00008150001015000201500040150008016001001c0020604004088800801300100a1002008a00400940080c0401014080201110041006008040c010041802022080400a100800c2010402402020480400890082006010100c020, 0x22080800a101000c2020402404020480800890102006020100c040011808090081011010200502040802408010481001090204006040040c08004181012008200441040018208100841010108200061040801208010241000448201800840220108005021020104201020840, 0x80121001024200044840180088022011000502202010440102088000c1101004220040844000508807000080d00010150002015000401500080150010016002001c0040604008088801001300200a1004008a00800940100c0402014080401110081006010040c0200418040, 0x8a01000940200c0404014080801110101006020040c040041808022081000a102000c2040402408020481000890202006040100c080011810090082011010400502080802410010482001090404006080040c10004182012008400441080018210100842010108400061080, 0x800c2000818400083080240110008822000304402010880202110000c220100244002048800089100300120044024000a048040209002041200018240200848000509007000100d00020150004015000801500100150020016004001c0080604010088802001300400a10080, 0x2a002002a004002a008002c01000380200c08040111008002601001420200114040012808018081002810200222040200c080081810008302004410400142080018410080482004090400112080400c1002018200023040120108022021000a0420100484002090800212100, 0x110240006048200209010041200408240041048004209000241200018241000848100109004021200404240040848000909000061208002240800448004089000411200042240002448200049010009201001240040248002049000209200021240e000401a000802a00100, 0x411800042301800090280012030002409000480a000902200120140024044004802800900880120050024006004802200900240120028024003004820100902020120204024008804800300904010120102024010404801080900050120801024040204804040900408120, 0x8010180402030040406004080c00110180006030200206010040c00408180041030004206000240c00018181000830100106004020c00404180040830000906000060c08002180800430020086000810c00082180008430000486040008c02001180200230008046000408c0, 0x400430008086000810c010009801001300010260180006028000c030001809000300a0006022000c01400180440030028006008800c00500180060030022006002400c00280180030030201006020200c02040180088030003006040100c01020180104030010806000500c0, 0x2006032200c06504040ca0088190411032801206404140c8201819000b032000e0658000c02200180140030044006004400c00440180048030005006010100c01020180044030001806020080c0021018000a030100206008040c00808180800830040106001020c0000c180, 0x8600033820006684000ce040019a080033210006449000ca1100194120032424006409800ca1080190610032812006409400ca0440191088032805006484100c90420191084032208806405100c804a0190054032480406448080c83010192022032044406440280c8015019, 0x402805242080a48210148842029104405202880a4025014802a029240205224040a41808149011029022205220140a400a8149003029100605218020a50404148480829401105208220a500241484048290105052002a0a4100c1480058290007053480006708000cc900019, 0x105092002a124100c248005849000709330000a6900014c600029c20005324000a6180014e080029a10005312000a7020014d040029908005230800a449001484a0029422005282400a48480148130029016005284200a4184014a048029025005230100a50220148844029, 0x1600928420124184024a04804902500923010125022024884404940280924208124821024884204910440920288124025024802a0492402092240412418082490110490222092201412400a8249003049100609218021250404248480849401109208221250024248404849, 0x100a112400c2244018448600889410111212022250044448208889400911210122240054448201889000b1133000126900024c600049c2000932400126180024e080049a1000931200127020024d0400499080092308012449002484a0049422009282401248480248130049, 0x86001138200226840044c480089c08011341002264200448c2008912401121280225088044a090089212011204c0224058044a10808906101128120224602044a04408910881128050224841044904208910841122088224051044920108912021120c042248088448111089, 0x6102128120424602084a04410910882128050424841084904210910842122088424051084920110912022120c0442480188488031090c012128202424240484a00890904112128012424202484808290900152120806424001c84cc00089a4001131800227080044c900089, 0x2006062200c0c5040418a008831041106280120c4041418800a831040306200160c4001c18cc00109a4002131800427080084c90010986002138200426840084c480109c08021341004264200848c2010912402121280425088084a090109212021204c0424058084a108109, 0x70a348000c6180018d080031908006224800c5088018a090031212006204c00c4058018a108031061006281200c4094018a044031108806280500c48410189042031108406220880c4051018804a031005406248040c44808188301031202206204440c44028188015031, 0x1600a28420144184028a04805102500a28110144422028a01405121040a24108144421028882205101440a20128144015028920105112020a20c041448088288111051100a0a20054144801828880305141010a28022144104428a00485101050a2002a144100c288005851, 0x20841222108244051048804a0910054122480424418084890110910222122201424400a848900309110061228022244104448a0048910105122002a244100c48800589100071234800146480028c300051a1000a34100146420028892005142200a282401448480288130051, 0x12022220c044448088888111111100a2220054444801888880311140112220822445002488808291100152220806444002c888003911c2001234100246420048a1100914120122424024409804880b009142101220c2024502404881280914088122211024500a0489082091, 0x4110c28012184202430808286100150c20806184002c30800386192002230c00446820088892011142202228240444848088813011101602228420444184088a04811102502228110444422088a014111210422241084444210888822111014422201284440150889201111, 0x41200c2424018409803080b006142100c20c20185024030812806118080c28110184422030a01406121040c24108184421030882206101440c20128184015030920106112020c20c041848088308111061100a0c2005418480183088030610c010c28202184240430a008861, 0x602142404428408885088050a1002a142400c28440185086008a14101142120228500445082088a140091421012284041450800a8a10403142000e286900030c600061c2000c32400186180030e080061a1000c31200186820030c84006118400c22480184250030a110061, 0x2a282400c5044018a08600941090128280225041044a0a0049410809282002a504100ca080059419080142308028449005084a00a1212014204c028405805083080a10250142301028502205088440a14028142420828442105088220a1014414200a828490085089010a1, 0x1107200120e400141c8001839980028318005064800a0d080141890028321005046100a08920141094028242405040980a080b0141025028230105050220a08844141210428221085044110a080a2141009428200a85049008a08901141060228240445040888a08805141, 0x408007241000e442001c8820039024007280400e480801c8110039006007280200e410401c8108039009007200a00e500201c8804039008807200500e480101c8802039008407200880e400501c9001039100207208040e408081c8011039000a072000c0e500041c8200839, 0x10080b2011016400a02c900205910040b2020816402102c802205900140b2400416440082c820105902020b2004416400282ca00085904010b2002216400242c800285900030b380000e680001cc200039240007304000e508001c8900039060007282000e484001cc040039, 0x4001132080226400444c80048990003133800016680002cc20005924000b3040016508002c890005906000b2820016484002cc04005940800b2410016442002c882005902400b2028016500802c901005902200b200c016500402c820805902100b2012016401402ca004059, 0x9000133080026490004ca10009912001320c0026504004c90800994080132410026442004c80a00994020132404026408804c80300990410132042026402404c80280994008132201026402204c80140992004132200826402104c80220992002132200426408084c8005099, 0x600232820046484008ca0401192080232210046441008c80a01194020232404046408808c8208119009023200a046500208c88041190088232005046480108c88021190084232008846480088c8801119000a232800246410048c80089190005232000646700004cd000099, 0x900d200a01a5002034880406908080d201101a400a034900206910040d201081a4011034800a06920020d220041a41008348011069000a0d280021a4200434820086901010d200221a4002434800286900030d3800046680008cc8001198400232480046508008c8900119, 0x915380001a6800034c80006988000d230001a610003492000690c000d304001a5080034890006906000d282001a4840034848006980800d281001a4820034884006910400d210801a409003480a006940200d240401a4088034809006900600d280201a41040348108069, 0x210015212002a6020054a0400a9208015221002a421005481200a9014015280402a480805481100a9006015280202a410405481080a9009015200a02a500205484040a9008815200502a480105480420a9200215220042a410085480050a9400115210022a410045480088a9, 0x6029280205241040a48048149400829220105242020a48044149002829240085244010a48082149200229220045241008a48005149400129210025240044a48002949000329380002a6800054c4000a9180015308002a490005486000a9820015284002a4480054a0800a9, 0xa0e2000c1c4100438808087100110e200121c40014388001871c00029340005264000a4c400149180029308005249000a48600149820029284005244800a48300149810029282005248400a48480149808029281005248200a48840149084029204805250080a49010149, 0x24000e224001c4180038904007110800e220801c409003880a007140200e240401c4088038809007100600e280201c4104038810807100900e200a01c5002038880407100880e200501c4801038808207100840e200881c4005038900107110020e208041c40808388011071, 0x210016221002c441005881200b1014016240402c408805880300b1401016208202c408405880480b1005016220102c402205880140b1100416200882c400505888010b1040216204042c400885880050b1000616280022c410045880808b1001116200122c400145880018b1, 0x10402a204805440500a8811015101202a200c05441040a8810815100902a200a05450020a8880415100882a200505448010a8880215100842a200885440050a8900115110022a208045440808a8800515100062a208025440404a8800895100092a2000a544000ca883000b1, 0x400017240002e440005c82000b9020017202002e402005c80200b9002017200202e400205c80020b9000217200022e600003ca00007920000f220001e410003c810007901000f201001e401003c801007900100f200101e400103c800107900010f20c005448400a88840151, 0x4038040007000000e000600c04080180410030002006020200c02040180008030080006000000cff6e017a60e10b4c1c11698380a80002b280005648000ac880015904002b204005640400ac804015900402b200405640040ac800415900042b200045640004acc0000b9, 0x804804080900010120100024000004800a007011300e022401c0244038008807011000e002001c043c038087007008d00e021801c042c038085007008900e011001c021c038003807010600e020a01c0214038002807008400e010601c0208038001007010100e010201c, 0x21406800280d008401a0206034020c06800180d008201a0004034040406804080d000101a0100034000006800300b0105016010a02c001405804200b0103016000602c020805800100b0081016010002c00000580038090086012010a024021004804180900030120104024, 0x21007808180f008301e000603c020807800100f010101e010203c000407804000f000001e0024034024406800880d011001a0120034004006808780d010e01a011a034043006804600d010b01a0116034042806804500d008901a0110034041c06804380d010601a020a034, 0x440088008011010f022021c0440234088086011010b022021404402240880440110087022020c04400180880828110085022000a0440210088041811000302201040440008088080811008102200020440200088000011000901e011003c041c07808300f000601e010a03c, 0x7013010d026011804c022c0980450130089026011004c041c0980038130106026000c04c02140980028130084026020604c020c0980018130102026010404c00080980808130081026000204c020009800001300120220122044]


namespace CheckpointCase_c33_n12_28
private def coreWords_0 : List Nat := [0xf0160043, 0x190160043, 0xf01a0043, 0x1f01a0043, 0x1301e0043, 0x1b0260043, 0x1b0320043, 0x1101200c3, 0xf01a00c3, 0x1d01a00c3, 0x1101e00c3, 0x1300e0143, 0x1500e0143, 0x150160143, 0x1d02a0143, 0x1101201c3, 0x1501a01c3, 0x1b01a01c3, 0x1302201c3, 0x1502201c3, 0x1b02601c3, 0x190160243, 0x190220243, 0x1b0320243, 0x1501e02c3, 0x1902a02c3, 0x1501e0343, 0x1d02a0343, 0x1302203c3, 0x1502203c3, 0x1902a0443, 0x1d0320543, 0x1d0360643, 0x390560843, 0x3f0560843, 0x2f05a0843, 0x3b05a0843, 0x3f05a0843, 0x3b0720843, 0x5208c2, 0x3f05a08c3, 0x5e08c2, 0x7a08c2, 0x3504e0943, 0x3f04e0943, 0x560942, 0x660942, 0x7a0942, 0x3105209c3, 0x3f05209c3, 0x3505a09c3, 0x3b05a09c3, 0x3f05a09c3, 0x3306209c3, 0x3506209c3, 0x560a42, 0x390620a43, 0x760a42, 0x5e0ac2, 0x3906a0ac3, 0x3505e0b43, 0x3d06a0b43, 0x350620bc3, 0x660bc2, 0x3906a0c43, 0x760cc2, 0x3d0720d43, 0x7a0ec2, 0x4f0961043, 0x590961043, 0x5f0961043, 0x4f09a1043, 0x5b09a1043, 0x5f09a1043, 0x5309e1043, 0x5b0a61043, 0x5b0b21043, 0x5109210c3, 0x5709210c3, 0x5f09210c3, 0x4f09a10c3, 0x5d09a10c3, 0x5f09a10c3, 0x5109e10c3, 0x5709e10c3, 0x5d0ae10c3, 0x5308e1143, 0x5508e1143, 0x5f08e1143, 0x550961143, 0x570961143, 0x5f0961143, 0x570a61143, 0x5d0aa1143, 0x5d0ae1143, 0x5109211c3, 0x5b09211c3, 0x5f09211c3, 0x5509a11c3, 0x5b09a11c3, 0x5f09a11c3, 0x530a211c3, 0x550a211c3, 0x5b0a611c3, 0x570961243, 0x590961243, 0x5f0961243, 0x590a21243, 0x5b0ae1243, 0x5b0b21243, 0x5509e12c3, 0x5709e12c3, 0x590aa12c3, 0x5509e1343, 0x5d0aa1343, 0x5d0b61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa1443]
private def coreWords_1 : List Nat := [0x5b0ae14c3, 0x5d0b21543, 0x5d0b615c3, 0x5d0b61643, 0x6f0d61843, 0x790d61843, 0x7f0d61843, 0x6f0da1843, 0x7b0da1843, 0x7f0da1843, 0x730de1843, 0x7b0e61843, 0x7b0f21843, 0x710d218c3, 0x770d218c3, 0x7f0d218c3, 0x6f0da18c3, 0x7d0da18c3, 0x7f0da18c3, 0x710de18c3, 0x770de18c3, 0x7d0ee18c3, 0x730ce1943, 0x750ce1943, 0x7f0ce1943, 0x750d61943, 0x770d61943, 0x7f0d61943, 0x770e61943, 0x7d0ea1943, 0x7d0ee1943, 0x710d219c3, 0x7b0d219c3, 0x7f0d219c3, 0x750da19c3, 0x7b0da19c3, 0x7f0da19c3, 0x730e219c3, 0x750e219c3, 0x7b0e619c3, 0x770d61a43, 0x790d61a43, 0x7f0d61a43, 0x790e21a43, 0x7b0ee1a43, 0x7b0f21a43, 0x750de1ac3, 0x770de1ac3, 0x790ea1ac3, 0x750de1b43, 0x7d0ea1b43, 0x7d0f61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x7d0f61dc3, 0x7d0f61e43, 0x8f1162043, 0x991162043, 0x9f1162043, 0x8f11a2043, 0x9b11a2043, 0x9f11a2043, 0x9311e2043, 0x9b1262043, 0x9b1322043, 0x9111220c3, 0x9711220c3, 0x9f11220c3, 0x8f11a20c3, 0x9d11a20c3, 0x9f11a20c3, 0x9111e20c3, 0x9711e20c3, 0x9d12e20c3, 0x9310e2143, 0x9510e2143, 0x9f10e2143, 0x951162143, 0x971162143, 0x9f1162143, 0x971262143, 0x9d12a2143, 0x9d12e2143, 0x9111221c3, 0x9b11221c3, 0x9f11221c3, 0x9511a21c3, 0x9b11a21c3, 0x9f11a21c3, 0x9312221c3, 0x9512221c3, 0x9b12621c3, 0x971162243, 0x991162243, 0x9f1162243, 0x991222243, 0x9b12e2243, 0x9b1322243, 0x9511e22c3, 0x9711e22c3, 0x9912a22c3, 0x9511e2343, 0x9d12a2343, 0x9d1362343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a2443, 0x9b12e24c3, 0x9d1322543, 0x9d13625c3, 0x9d1362643, 0xaf1562843, 0xbf1562843, 0xaf15a2843, 0xbb15a2843]
private def coreWords_2 : List Nat := [0xbf15a2843, 0xb315e2843, 0xbb1662843, 0xbb1722843, 0xb115228c3, 0xb715228c3, 0xbf15228c3, 0xaf15a28c3, 0xbd15a28c3, 0xbf15a28c3, 0xb115e28c3, 0xb715e28c3, 0xbd16e28c3, 0xb314e2943, 0xb514e2943, 0xbf14e2943, 0xb51562943, 0xb71562943, 0xbf1562943, 0xb71662943, 0xbd16a2943, 0xbd16e2943, 0xb115229c3, 0xbb15229c3, 0xbf15229c3, 0xb515a29c3, 0xbb15a29c3, 0xbf15a29c3, 0xb316229c3, 0xb516229c3, 0xbb16629c3, 0xb71562a43, 0xb91562a43, 0xbf1562a43, 0xb91622a43, 0xbb16e2a43, 0xbb1722a43, 0xb515e2ac3, 0xb715e2ac3, 0xb916a2ac3, 0xb515e2b43, 0xbd16a2b43, 0xbd1762b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2c43, 0xbb16e2cc3, 0xbd1722d43, 0xbd1762dc3, 0xbd1762e43, 0x558a10961044, 0x568a109a1044, 0x578a109e1044, 0x598a10a61044, 0x5c8a10b21044, 0x5d8a10b61044, 0x5f8a10be1044, 0x548a309210c4, 0x568a309a10c4, 0x578a309e10c4, 0x588a30a210c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144, 0x558a50961144, 0x598a50a61144, 0x5a8a50aa1144, 0x5b8a50ae1144, 0x5e8a50ba1144, 0x5f8a50be1144, 0x548a709211c4, 0x568a709a11c4, 0x588a70a211c4, 0x598a70a611c4, 0x5a8a70aa11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x558a90961244, 0x588a90a21244, 0x5b8a90ae1244, 0x5c8a90b21244, 0x5d8a90b61244, 0x5f8a90be1244, 0x578ab09e12c4, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5c8ab0b212c4, 0x5f8ab0be12c4, 0x578ad09e1344, 0x5a8ad0aa1344, 0x5d8ad0b61344, 0x5e8ad0ba1344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5c8b10b21444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5d8b70b615c4, 0x5e8b70ba15c4, 0x5d8b90b61644, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x458810d61844, 0x468810da1844, 0x478810de1844, 0x498810e61844, 0x4c8810f21844, 0x4d8810f61844, 0x4f8810fe1844, 0x448830d218c4, 0x468830da18c4, 0x478830de18c4]
private def coreWords_3 : List Nat := [0x488830e218c4, 0x4b8830ee18c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x458850d61944, 0x498850e61944, 0x4a8850ea1944, 0x4b8850ee1944, 0x4e8850fa1944, 0x4f8850fe1944, 0x448870d219c4, 0x468870da19c4, 0x488870e219c4, 0x498870e619c4, 0x4a8870ea19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x458890d61a44, 0x488890e21a44, 0x4b8890ee1a44, 0x4c8890f21a44, 0x4d8890f61a44, 0x4f8890fe1a44, 0x4788b0de1ac4, 0x4a88b0ea1ac4, 0x4b88b0ee1ac4, 0x4c88b0f21ac4, 0x4f88b0fe1ac4, 0x4788d0de1b44, 0x4a88d0ea1b44, 0x4d88d0f61b44, 0x4e88d0fa1b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4c8910f21c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4d8970f61dc4, 0x4e8970fa1dc4, 0x4d8990f61e44, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x578a111e2044, 0x5c8a11322044, 0x5d8a11362044, 0x598a51262144, 0x5a8a512a2144, 0x5e8a513a2144, 0x548a711221c4, 0x5a8a712a21c4, 0x5d8a713621c4, 0x5f8a713e21c4, 0x5c8a91322244, 0x5d8a91362244, 0x5f8a913e2244, 0x578ab11e22c4, 0x5a8ab12a22c4, 0x5f8ab13e22c4, 0x578ad11e2344, 0x5a8ad12a2344, 0x5d8ad1362344, 0x5e8ad13a2344, 0x598af12623c4, 0x5a8af12a23c4, 0x5b8af12e23c4, 0x5c8b11322444, 0x5d8b313624c4, 0x5c8b51322544, 0x5e8b513a2544, 0x5e8bb13a26c4, 0x48088100040040006, 0x4c088100060040006, 0x68088100140040006, 0x60090100100080006, 0x780981001c00c0006, 0x680a0100140100006, 0x780a01001c0100006, 0x780c01001c0200006, 0x70090110180080086, 0x740901101a0080086, 0x540981100a00c0086, 0x700981101800c0086, 0x640a8110120140086, 0x740a81101a0140086, 0x680c8110140240086, 0x700c8110180240086, 0x740d01101a0280086, 0x580a01200c0100106, 0x5c0a01200e0100106, 0x600b0120100180106, 0x700b0120180180106, 0x700b81201801c0106, 0x740b81201a01c0106, 0x740c01201a0200106, 0x780a81301c0140186, 0x700b81301801c0186, 0x780b81301c01c0186, 0x640b0140120180206, 0x780b81401c01c0206, 0x680c8140140240206, 0x780c81401c0240206, 0x640b0150120180286, 0x740c01501a0200286, 0x780c01501c0200286, 0x780c81501c0240286, 0x700c8160180240306, 0x7c0e01701e0300386, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0x7c0e81801e0340406, 0x7c0f01801e0380406, 0x7c0d01901e0280486]
private def coreWords_4 : List Nat := [0x7c0e01901e0300486, 0x7c0f01901e0380486, 0x7c0e81a01e0340506, 0x88108200040040006, 0x8c108200060040006, 0xa8108200140040006, 0x90110200080080006, 0xa0110200100080006, 0x1582304000c0005, 0xb81182001c00c0006, 0xa8120200140100006, 0xb81202001c0100006, 0x158280400200005, 0xb81402001c0200006, 0x1582a0400280005, 0xb0110210180080086, 0xb41102101a0080086, 0x941182100a00c0086, 0xb01182101800c0086, 0xa4128210120140086, 0xb41282101a0140086, 0xa8148210140240086, 0xb0148210180240086, 0xb41502101a0280086, 0x981202200c0100106, 0x9c1202200e0100106, 0xa0130220100180106, 0xb0130220180180106, 0xb01382201801c0106, 0xb41382201a01c0106, 0xb41402201a0200106, 0xb81282301c0140186, 0xb01382301801c0186, 0xb81382301c01c0186, 0x1602b0460300185, 0xa4130240120180206, 0xb81382401c01c0206, 0xa8148240140240206, 0xb81482401c0240206, 0xa0130250100180286, 0xa4130250120180286, 0xb41402501a0200286, 0xb81402501c0200286, 0xb81482501c0240286, 0x1582804c0200305, 0xb0148260180240306, 0x1602b04c0300305, 0xbc1602701e0300386, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1682801e0340406, 0xbc1702801e0380406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782c05603c0605, 0xc8188300040040006, 0xcc188300060040006, 0xe8188300140040006, 0xd0190300080080006, 0xe0190300100080006, 0x1d83306000c0005, 0xf81983001c00c0006, 0xe81a0300140100006, 0xf81a03001c0100006, 0x1d8380600200005, 0xf81c03001c0200006, 0x1d83a0600280005, 0xf0190310180080086, 0xf41903101a0080086, 0xd41983100a00c0086, 0xf01983101800c0086, 0xe41a8310120140086, 0xf41a83101a0140086, 0xe81c8310140240086, 0xf01c8310180240086, 0xf41d03101a0280086, 0xd81a03200c0100106, 0xdc1a03200e0100106, 0xe01b0320100180106, 0xf01b0320180180106, 0xf01b83201801c0106, 0xf41b83201a01c0106, 0xf41c03201a0200106, 0xf81a83301c0140186, 0xf01b83301801c0186, 0xf81b83301c01c0186, 0x1e03b0660300185, 0xe41b0340120180206, 0xf81b83401c01c0206, 0xe81c8340140240206, 0xf81c83401c0240206, 0xe01b0350100180286, 0xe41b0350120180286, 0xf41c03501a0200286, 0xf81c03501c0200286, 0xf81c83501c0240286, 0x1d83806c0200305, 0xf01c8360180240306, 0x1e03b06c0300305, 0xfc1e03701e0300386, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e83801e0340406, 0xfc1f03801e0380406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83c07603c0605, 0x10c208400060040006, 0x128208400140040006, 0x110210400080080006, 0x2584308000c0005, 0x1382184001c00c0006]
private def coreWords_5 : List Nat := [0x128220400140100006, 0x1382204001c0100006, 0x258480800200005, 0x1382404001c0200006, 0x2584a0800280005, 0x130210410180080086, 0x1342104101a0080086, 0x1302184101800c0086, 0x124228410120140086, 0x1342284101a0140086, 0x128248410140240086, 0x130248410180240086, 0x1342504101a0280086, 0x120230420100180106, 0x130230420180180106, 0x1302384201801c0106, 0x1342384201a01c0106, 0x1342404201a0200106, 0x1382284301c0140186, 0x1302384301801c0186, 0x1382384301c01c0186, 0x2604b0860300185, 0x1382384401c01c0206, 0x128248440140240206, 0x1382484401c0240206, 0x120230450100180286, 0x124230450120180286, 0x1342404501a0200286, 0x1382404501c0200286, 0x1382484501c0240286, 0x2584808c0200305, 0x130248460180240306, 0x2604b08c0300305, 0x13c2604701e0300386, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2684801e0340406, 0x13c2704801e0380406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784c09603c0605, 0x148288500040040006, 0x168288500140040006, 0x150290500080080006, 0x160290500100080006, 0x2d8530a000c0005, 0x1782985001c00c0006, 0x1682a0500140100006, 0x1782a05001c0100006, 0x2d8580a00200005, 0x1782c05001c0200006, 0x2d85a0a00280005, 0x170290510180080086, 0x1742905101a0080086, 0x1682c8510140240086, 0x1702c8510180240086, 0x1742d05101a0280086, 0x1602b0520100180106, 0x1702b0520180180106, 0x1702b85201801c0106, 0x1742b85201a01c0106, 0x1742c05201a0200106, 0x1782a85301c0140186, 0x1702b85301801c0186, 0x1782b85301c01c0186, 0x2e05b0a60300185, 0x1782b85401c01c0206, 0x1682c8540140240206, 0x1782c85401c0240206, 0x1602b0550100180286, 0x1642b0550120180286, 0x1742c05501a0200286, 0x1782c05501c0200286, 0x1782c85501c0240286, 0x2d8580ac0200305, 0x1702c8560180240306, 0x2e05b0ac0300305, 0x17c2e05701e0300386, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e85801e0340406, 0x17c2f05801e0380406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x17c2e85a01e0340506, 0x2f85c0b603c0605, 0x88108200240440806, 0x8c108200260440806, 0xa8108200340440806, 0x90110200280480806, 0xa0110200300480806, 0xb81182003c04c0806, 0xa8120200340500806, 0xb81202003c0500806, 0xb81402003c0600806, 0xb0110210380480886, 0xb41102103a0480886, 0x941182102a04c0886, 0xb01182103804c0886, 0xa4128210320540886, 0xb41282103a0540886, 0xa8148210340640886, 0xb0148210380640886, 0xb41502103a0680886, 0x981202202c0500906, 0x9c1202202e0500906, 0xa0130220300580906, 0xb0130220380580906, 0xb01382203805c0906, 0xb41382203a05c0906, 0xb41402203a0600906, 0xb81282303c0540986, 0xb01382303805c0986]
private def coreWords_6 : List Nat := [0xb81382303c05c0986, 0xa4130240320580a06, 0xb81382403c05c0a06, 0xa8148240340640a06, 0xb81482403c0640a06, 0xa0130250300580a86, 0xa4130250320580a86, 0xb41402503a0600a86, 0xb81402503c0600a86, 0xb81482503c0640a86, 0xb0148260380640b06, 0xbc1602703e0700b86, 0xbc1682803e0740c06, 0xbc1502903e0680c86, 0xbc1682a03e0740d06, 0xc8188300240440806, 0xcc188300260440806, 0xe8188300340440806, 0xd0190300280480806, 0xe0190300300480806, 0xf81983003c04c0806, 0xe81a0300340500806, 0xf81a03003c0500806, 0xf81c03003c0600806, 0xf0190310380480886, 0xf41903103a0480886, 0xd41983102a04c0886, 0xf01983103804c0886, 0xe41a8310320540886, 0xf41a83103a0540886, 0xe81c8310340640886, 0xf01c8310380640886, 0xf41d03103a0680886, 0xd81a03202c0500906, 0xdc1a03202e0500906, 0xe01b0320300580906, 0xf01b0320380580906, 0xf01b83203805c0906, 0xf41b83203a05c0906, 0xf41c03203a0600906, 0xf81a83303c0540986, 0xf01b83303805c0986, 0xf81b83303c05c0986, 0xe41b0340320580a06, 0xf81b83403c05c0a06, 0xe81c8340340640a06, 0xf81c83403c0640a06, 0xe01b0350300580a86, 0xe41b0350320580a86, 0xf41c03503a0600a86, 0xf81c03503c0600a86, 0xf81c83503c0640a86, 0xf01c8360380640b06, 0xfc1e03703e0700b86, 0xfc1e83703e0740b86, 0xfc1e83803e0740c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1e83a03e0740d06, 0x108208400240440806, 0x10c208400260440806, 0x128208400340440806, 0x110210400280480806, 0x120210400300480806, 0x1382184003c04c0806, 0x128220400340500806, 0x1382204003c0500806, 0x130210410380480886, 0x1342104103a0480886, 0x1142184102a04c0886, 0x1302184103804c0886, 0x124228410320540886, 0x1342284103a0540886, 0x128248410340640886, 0x1342504103a0680886, 0x1182204202c0500906, 0x11c2204202e0500906, 0x120230420300580906, 0x1302384203805c0906, 0x1342384203a05c0906, 0x1342404203a0600906, 0x1382284303c0540986, 0x1302384303805c0986, 0x1382384303c05c0986, 0x124230440320580a06, 0x1382384403c05c0a06, 0x128248440340640a06, 0x1382484403c0640a06, 0x120230450300580a86, 0x124230450320580a86, 0x1342404503a0600a86, 0x1382404503c0600a86, 0x1382484503c0640a86, 0x13c2604703e0700b86, 0x13c2684703e0740b86, 0x13c2704903e0780c86, 0x148288500240440806, 0x14c288500260440806, 0x168288500340440806, 0x150290500280480806, 0x160290500300480806, 0x1782985003c04c0806, 0x1682a0500340500806, 0x1782a05003c0500806, 0x170290510380480886, 0x1742905103a0480886, 0x1542985102a04c0886, 0x1702985103804c0886, 0x1642a8510320540886, 0x1742a85103a0540886, 0x1682c8510340640886, 0x1702c8510380640886, 0x1742d05103a0680886, 0x1582a05202c0500906, 0x15c2a05202e0500906, 0x1602b0520300580906, 0x1702b0520380580906, 0x1702b85203805c0906, 0x1742b85203a05c0906, 0x1742c05203a0600906]
private def coreWords_7 : List Nat := [0x1782a85303c0540986, 0x1702b85303805c0986, 0x1782b85303c05c0986, 0x1642b0540320580a06, 0x1782b85403c05c0a06, 0x1682c8540340640a06, 0x1782c85403c0640a06, 0x1602b0550300580a86, 0x1642b0550320580a86, 0x1742c05503a0600a86, 0x1782c05503c0600a86, 0x1782c85503c0640a86, 0x1702c8560380640b06, 0x17c2e85703e0740b86, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0xc8188300440841006, 0xcc188300460841006, 0xe8188300540841006, 0xd0190300480881006, 0xe0190300500881006, 0xec1983005608c1006, 0xf81983005c08c1006, 0xe81a0300540901006, 0xf81a03005c0901006, 0xec1c0300560a01006, 0xf81c03005c0a01006, 0xec1d0300560a81006, 0xf0190310580881086, 0xf41903105a0881086, 0xd41983104a08c1086, 0xf01983105808c1086, 0xe41a8310520941086, 0xf41a83105a0941086, 0xe81c8310540a41086, 0xf01c8310580a41086, 0xf41d03105a0a81086, 0xd81a03204c0901106, 0xdc1a03204e0901106, 0xe01b0320500981106, 0xf01b0320580981106, 0xf01b83205809c1106, 0xf41b83205a09c1106, 0xf41c03205a0a01106, 0xf81a83305c0941186, 0xf01b83305809c1186, 0xf81b83305c09c1186, 0xf01d8330580ac1186, 0xe41b0340520981206, 0xf81b83405c09c1206, 0xe81c8340540a41206, 0xf81c83405c0a41206, 0xe01b0350500981286, 0xe41b0350520981286, 0xf41c03505a0a01286, 0xf81c03505c0a01286, 0xf81c83505c0a41286, 0xec1c0360560a01306, 0xf01c8360580a41306, 0xf01d8360580ac1306, 0xfc1e03705e0b01386, 0xfc1e83705e0b41386, 0xfc1d83805e0ac1406, 0xfc1e83805e0b41406, 0xfc1f03805e0b81406, 0xfc1d03905e0a81486, 0xfc1e03905e0b01486, 0xfc1f03905e0b81486, 0xfc1d83a05e0ac1506, 0xfc1e83a05e0b41506, 0x108208400440841006, 0x128208400540841006, 0x110210400480881006, 0x120210400500881006, 0x12c2184005608c1006, 0x1382184005c08c1006, 0x128220400540901006, 0x1382204005c0901006, 0x12c240400560a01006, 0x1382404005c0a01006, 0x12c250400560a81006, 0x130210410580881086, 0x1342104105a0881086, 0x1142184104a08c1086, 0x1302184105808c1086, 0x124228410520941086, 0x1342284105a0941086, 0x128248410540a41086, 0x130248410580a41086, 0x1342504105a0a81086, 0x1182204204c0901106, 0x120230420500981106, 0x130230420580981106, 0x1302384205809c1106, 0x1342404205a0a01106, 0x1382284305c0941186, 0x1302384305809c1186, 0x1382384305c09c1186, 0x130258430580ac1186, 0x124230440520981206, 0x128248440540a41206, 0x120230450500981286, 0x124230450520981286, 0x1342404505a0a01286, 0x12c240460560a01306, 0x130248460580a41306, 0x130258460580ac1306, 0x13c2604705e0b01386, 0x14c288500660c41806, 0x168288500740c41806, 0x150290500680c81806, 0x16c298500760cc1806, 0x1782985007c0cc1806, 0x1682a0500740d01806, 0x1782a05007c0d01806, 0x16c2c0500760e01806, 0x16c2d0500760e81806, 0x170290510780c81886, 0x1742905107a0c81886, 0x1542985106a0cc1886]
private def coreWords_8 : List Nat := [0x170298510780cc1886, 0x1642a8510720d41886, 0x1742a85107a0d41886, 0x1682c8510740e41886, 0x1702c8510780e41886, 0x1742d05107a0e81886, 0x1582a05206c0d01906, 0x15c2a05206e0d01906, 0x1602b0520700d81906, 0x1702b0520780d81906, 0x1702b8520780dc1906, 0x1742c05207a0e01906, 0x1702b8530780dc1986, 0x1782b85307c0dc1986, 0x1702d8530780ec1986, 0x1642b0540720d81a06, 0x1602b0550700d81a86, 0x1642b0550720d81a86, 0x1742c05507a0e01a86, 0x16c2c0560760e01b06, 0x1702c8560780e41b06, 0x1702d8560780ec1b06, 0x17c2e05707e0f01b86, 0x17c2d85807e0ec1c06, 0x17c2e85807e0f41c06, 0x17c2e05907e0f01c86, 0x17c2d85a07e0ec1d06, 0x17c2e05b07e0f01d86, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0xa81001a0200280006, 0xb81001e0200380006, 0x88108120220080086, 0x8c1081302200c0086, 0x94108150220140086, 0xa4108190220240086, 0xa81081a0220280086, 0xb01081c0220300086, 0xb41081d0220340086, 0x90110140240100106, 0x98110160240180106, 0x9c1101702401c0106, 0xb01101c0240300106, 0xb41101d0240340106, 0x94118150260140186, 0x9c1181702601c0186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa4120190280240206, 0xa81201a0280280206, 0xb81201e0280380206, 0x981281602a0180286, 0xa41281902a0240286, 0xb41281d02a0340286, 0xb81281e02a0380286, 0xa41301902c0240306, 0xb01301c02c0300306, 0xb01381c02e0300386, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0xb41401d0300340406, 0xb81401e0300380406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0xb41501d0340340506, 0xbc1501f03403c0506, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xd0180140200100006, 0xe81801a0200280006, 0xf81801e0200380006, 0xcc1881302200c0086, 0xd4188150220140086, 0xe4188190220240086, 0xe81881a0220280086, 0xf01881c0220300086, 0xf41881d0220340086, 0xd0190140240100106, 0xd8190160240180106, 0xdc1901702401c0106, 0xe0190180240200106, 0xf01901c0240300106, 0xf41901d0240340106, 0xd4198150260140186, 0xdc1981702601c0186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe41a0190280240206, 0xe81a01a0280280206, 0xf81a01e0280380206, 0xd81a81602a0180286, 0xe41a81902a0240286, 0xf41a81d02a0340286, 0xf81a81e02a0380286, 0xe01b01802c0200306, 0xe41b01902c0240306, 0xf01b01c02c0300306, 0xf01b81c02e0300386, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0xf41c01d0300340406, 0xf81c01e0300380406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0xf41d01d0340340506]
private def coreWords_9 : List Nat := [0xfc1d01f03403c0506, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x104200110200040006, 0x10c2001302000c0006, 0x110200140200100006, 0x1282001a0200280006, 0x1382001e0200380006, 0x10c2081302200c0086, 0x124208190220240086, 0x1302081c0220300086, 0x1342081d0220340086, 0x118210160240180106, 0x11c2101702401c0106, 0x1302101c0240300106, 0x1342101d0240340106, 0x114218150260140186, 0x11c2181702601c0186, 0x1302181c0260300186, 0x1382181e0260380186, 0x118220160280180206, 0x11c2201702801c0206, 0x124220190280240206, 0x1282201a0280280206, 0x1182281602a0180286, 0x1242281902a0240286, 0x1342281d02a0340286, 0x1382281e02a0380286, 0x1202301802c0200306, 0x1302381c02e0300386, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x1342401d0300340406, 0x1382401e0300380406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x13c2601f03803c0606, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0x144280110200040006, 0x148280120200080006, 0x150280140200100006, 0x1682801a0200280006, 0x1782801e0200380006, 0x14c2881302200c0086, 0x1702881c0220300086, 0x1742881d0220340086, 0x158290160240180106, 0x15c2901702401c0106, 0x1702901c0240300106, 0x1742901d0240340106, 0x154298150260140186, 0x15c2981702601c0186, 0x1702981c0260300186, 0x1782981e0260380186, 0x1582a0160280180206, 0x15c2a01702801c0206, 0x1682a01a0280280206, 0x1642a81902a0240286, 0x1742a81d02a0340286, 0x1782a81e02a0380286, 0x1602b01802c0200306, 0x1702b01c02c0300306, 0x1702b81c02e0300386, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x1742c01d0300340406, 0x1782c01e0300380406, 0x1682c81a0320280486, 0x1702c81c0320300486, 0x1782c81e0320380486, 0x1742d01d0340340506, 0x17c2d01f03403c0506, 0x17c2e01f03803c0606, 0x17c2e81f03a03c0686, 0x17c2f01f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xcc1802304000c0006, 0xd0180240400100006, 0xe0180280400200006, 0xe81802a0400280006, 0x1d8300560800005, 0xf81802e0400380006, 0xcc1882304200c0086, 0xd4188250420140086, 0xe81882a0420280086, 0xf01882c0420300086, 0xf41882d0420340086, 0xd0190240440100106, 0xd8190260440180106, 0xdc1902704401c0106, 0xf01902c0440300106, 0xf41902d0440340106, 0xd4198250460140186, 0xdc1982704601c0186, 0x1d83305608c0185, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe41a0290480240206, 0xe81a02a0480280206, 0xf81a02e0480380206, 0xd81a82604a0180286, 0xe01a82804a0200286, 0xe41a82904a0240286, 0xf41a82d04a0340286, 0xf81a82e04a0380286, 0xe01b02804c0200306, 0xe41b02904c0240306, 0x1d8360560980305, 0xf01b02c04c0300306, 0xf01b82c04e0300386, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xfc1b82f04e03c0386]
private def coreWords_10 : List Nat := [0x1d8380560a00405, 0xf41c02d0500340406, 0xf81c02e0500380406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0xfc1c82f05203c0486, 0x1d83a0560a80505, 0xf41d02d0540340506, 0xfc1d02f05403c0506, 0x1e03b0580ac0605, 0x1f83b05e0ac0785, 0xfc1e02f05803c0606, 0xfc1e82f05a03c0686, 0xfc1f02f05c03c0706, 0x10c2002304000c0006, 0x110200240400100006, 0x1282002a0400280006, 0x258400560800005, 0x1382002e0400380006, 0x10c2082304200c0086, 0x1282082a0420280086, 0x1302082c0420300086, 0x1342082d0420340086, 0x11c2102704401c0106, 0x1342102d0440340106, 0x114218250460140186, 0x11c2182704601c0186, 0x2584305608c0185, 0x1382182e0460380186, 0x118220260480180206, 0x11c2202704801c0206, 0x124220290480240206, 0x1282202a0480280206, 0x1382202e0480380206, 0x1182282604a0180286, 0x1242282904a0240286, 0x1342282d04a0340286, 0x1382282e04a0380286, 0x1202302804c0200306, 0x1242302904c0240306, 0x258460560980305, 0x1302382c04e0300386, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x258480560a00405, 0x1342402d0500340406, 0x1382402e0500380406, 0x1302482c0520300486, 0x1382482e0520380486, 0x13c2482f05203c0486, 0x2584a0560a80505, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x2604b0580ac0605, 0x2784b05e0ac0785, 0x13c2682f05a03c0686, 0x13c2702f05c03c0706, 0x144280310600040006, 0x148280320600080006, 0x150280340600100006, 0x2d8500760c00005, 0x1782803e0600380006, 0x14c2883306200c0086, 0x1682883a0620280086, 0x1702883c0620300086, 0x1742883d0620340086, 0x160290380640200106, 0x1702903c0640300106, 0x1742903d0640340106, 0x154298350660140186, 0x15c2983706601c0186, 0x2d8530760cc0185, 0x1702983c0660300186, 0x1782983e0660380186, 0x15c2a03706801c0206, 0x1682a03a0680280206, 0x1782a03e0680380206, 0x1582a83606a0180286, 0x1742a83d06a0340286, 0x1782a83e06a0380286, 0x1642b03906c0240306, 0x2d8560760d80305, 0x1702b83c06e0300386, 0x1742b83d06e0340386, 0x1782b83e06e0380386, 0x17c2b83f06e03c0386, 0x2d8580760e00405, 0x1742c03d0700340406, 0x1782c03e0700380406, 0x17c2c03f07003c0406, 0x1682c83a0720280486, 0x1702c83c0720300486, 0x1782c83e0720380486, 0x17c2c83f07203c0486, 0x2d85a0760e80505, 0x1742d03d0740340506, 0x17c2d03f07403c0506, 0x2e05b0780ec0605, 0x2f85b07e0ec0785, 0x17c2e03f07803c0606, 0x17c2e83f07a03c0686, 0x17c2f03f07c03c0706, 0xc4180210400440806, 0xc8180220400480806, 0xcc1802304004c0806, 0xd0180240400500806, 0xe0180280400600806, 0xe81802a0400680806, 0xc8188220420480886, 0xcc1882304204c0886, 0xd4188250420540886, 0xe4188290420640886, 0xe81882a0420680886, 0xf01882c0420700886, 0xf41882d0420740886, 0xd0190240440500906, 0xd8190260440580906, 0xdc1902704405c0906]
private def coreWords_11 : List Nat := [0xe0190280440600906, 0xf41902d0440740906, 0xd4198250460540986, 0xdc1982704605c0986, 0xf01982c0460700986, 0xf81982e0460780986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe41a0290480640a06, 0xe81a02a0480680a06, 0xf81a02e0480780a06, 0xd81a82604a0580a86, 0xe01a82804a0600a86, 0xe41a82904a0640a86, 0xf41a82d04a0740a86, 0xf81a82e04a0780a86, 0xe01b02804c0600b06, 0xe41b02904c0640b06, 0xf01b02c04c0700b06, 0xf01b82c04e0700b86, 0xf41b82d04e0740b86, 0xe81c82a0520680c86, 0xf01c82c0520700c86, 0xf41d02d0540740d06, 0x104200210400440806, 0x108200220400480806, 0x10c2002304004c0806, 0x110200240400500806, 0x120200280400600806, 0x1282002a0400680806, 0x1382002e0400780806, 0x108208220420480886, 0x10c2082304204c0886, 0x114208250420540886, 0x124208290420640886, 0x1282082a0420680886, 0x1302082c0420700886, 0x110210240440500906, 0x118210260440580906, 0x1302102c0440700906, 0x114218250460540986, 0x11c2182704605c0986, 0x1302182c0460700986, 0x118220260480580a06, 0x11c2202704805c0a06, 0x124220290480640a06, 0x1282202a0480680a06, 0x1382202e0480780a06, 0x1182282604a0580a86, 0x1242282904a0640a86, 0x1342282d04a0740a86, 0x1202302804c0600b06, 0x1242302904c0640b06, 0x1302302c04c0700b06, 0x1302382c04e0700b86, 0x1342402d0500740c06, 0x1282482a0520680c86, 0x144280310600440806, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806, 0x160280380600600806, 0x1682803a0600680806, 0x148288320620480886, 0x14c2883306204c0886, 0x164288390620640886, 0x1682883a0620680886, 0x1702883c0620700886, 0x1742883d0620740886, 0x150290340640500906, 0x158290360640580906, 0x15c2903706405c0906, 0x1702903c0640700906, 0x1742903d0640740906, 0x154298350660540986, 0x15c2983706605c0986, 0x1702983c0660700986, 0x1782983e0660780986, 0x1582a0360680580a06, 0x15c2a03706805c0a06, 0x1642a0390680640a06, 0x1682a03a0680680a06, 0x1582a83606a0580a86, 0x1602a83806a0600a86, 0x1642a83906a0640a86, 0x1602b03806c0600b06, 0x1642b03906c0640b06, 0x1702b03c06c0700b06, 0x1702b83c06e0700b86, 0x1742c03d0700740c06, 0x1682c83a0720680c86, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x3c0580700604, 0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x400400400004, 0x410420440084, 0x420440480104, 0x4304604c0184, 0x440480500204, 0x4504a0540284, 0x4604c0580304, 0x4704e05c0384, 0x480500600404, 0x490520640484, 0x4a0540680504, 0x4c0580700604, 0x4d05a0740684, 0x4e05c0780704]
private def coreWords_12 : List Nat := [0x4f05e07c0784, 0x500600400004, 0x510620440084, 0x520640480104, 0x5306604c0184, 0x540680500204, 0x5506a0540284, 0x5606c0580304, 0x5706e05c0384, 0x580700600404, 0x590720640484, 0x5a0740680504, 0x5c0780700604, 0x5d07a0740684, 0x5e07c0780704, 0x5f07e07c0784, 0xf81d03204c088050060048, 0x2f85d0b214c288450861048, 0x3f87d0f21cc388650c61848, 0xf01c0340600a01202003005006008008c, 0x3e0f82, 0x10007c0783, 0x10103a0f03, 0x809020780704, 0x8083d03a4084, 0x1030360e83, 0x819040740684, 0x8183b0364104, 0x1050320e03, 0x3e0602, 0x13e03c0603, 0x13f03a0483, 0x9f9400380484, 0x9f81d0265004, 0x28206c2, 0x1412840683, 0xa19440300104, 0x14528c0383, 0x14702a0183, 0xa39480280184, 0xa381500e5204, 0xa48130065284, 0x14b0220783, 0xa594c03c0404, 0xa694e01c0304, 0xa79500340304, 0xa88150165484, 0xa980b0125504, 0xaa80900e5584, 0xab9580200104, 0xac8030025684, 0xad81d0025704, 0x15d07e0e03, 0xae83f0725784, 0x15f07a0c83, 0xaf9600780c84, 0x1610765883, 0xb183904a5904, 0x2ca0b82, 0x3e0482, 0x23c03c0483, 0x23d03a0783, 0x11ea3e03c0704, 0x23f0360203, 0x11fa400340204, 0x2410320083, 0x120a420300084, 0x2434880283, 0x122a460280304, 0x123a480300484, 0x2490220703, 0x3e0702, 0x33a03c0703, 0x19db3c0380404, 0x33d0360183, 0x19eb3e0340184, 0x33f0320483, 0x19f819026d004, 0x3416840203, 0x34302a0383, 0x1a1b440280384, 0x1a181501ed104, 0x3450260783, 0x3e0102, 0x43803c0103, 0x43903a0083, 0x21cc3a0380084, 0x21c81d0070e84, 0x43b0360383, 0x21dc3c0340384, 0x43d0320403, 0x21ec3e0300404, 0x21e8190230f84, 0x43f8800303, 0x44102a0203, 0x220c420280204, 0x2208150131084, 0x2218130031104, 0x222c460300404, 0x2228190231184, 0x223c480340384, 0x4498940303, 0x225c4c0140184, 0x22580b00f1304, 0x226c4e0280204, 0x2268150131384, 0x227c500140184, 0x22780b00f1404, 0x228c5203c0104, 0x22981d0071504, 0x22a8130031584, 0x45707e0903, 0x22bc5807c0904, 0x22b83f04b1604, 0x45907a0883, 0x22cc5a0780884, 0x45b0760b83, 0x3e0082, 0x53603c0083, 0x53703a0603]
private def coreWords_13 : List Nat := [0x29bd380380604, 0x29b81d0334e04, 0x5390360283, 0x29cd3a0340284, 0x53b0320003, 0x29dd3c0300004, 0x29d8190034f04, 0x53da7c0503, 0x29fd400340504, 0x5410260103, 0x2a081300b5084, 0x2a18130235104, 0x2a2d4601c0184, 0x54701a0203, 0x3e0402, 0x63403c0403, 0x63503a0003, 0x31ae360380004, 0x31a81d0038d84, 0x6370360303, 0x31be380340304, 0x6390320783, 0x31ce3a03c0604, 0x63bc780683, 0x63d02a0283, 0x31ee3e0280284, 0x31e8150178f84, 0x63f0260703, 0x31f81d0279004, 0x320e420200104, 0x643c880383, 0x322e4601c0304, 0x32380b0139204, 0x32480900f9284, 0x32581500f9304, 0x326e4e0300104, 0x3278130079404, 0x3288030039484, 0x65307e0c03, 0x32983f0639504, 0x32ae560780804, 0x6570760b03, 0x3e0002, 0x73203c0003, 0x73303a0103, 0x399f340380104, 0x39981d00bcd04, 0x7350360503, 0x39af360340504, 0x39a81b02bcd84, 0x7370320703, 0x39bf380380604, 0x39b81d033ce04, 0x739e740183, 0xe760542, 0x73be780503, 0x73d0260403, 0x39e813023cf84, 0x73f0220083, 0x39f811007d004, 0x3a0f4201c0204, 0x3a1f440180284, 0x3a2f460340284, 0x3a3f480180204, 0x3a4f4a01c0184, 0x3a581300bd304, 0x74d0060783]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 32625152 0 ps33 [(11, false), (27, true)] 1627 c33_n12_28input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 32625152 0 ps33 [(11, false), (27, true)] 1627 c33_n12_28input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x94118050060045003, 0x360042005, 0xde15c158720d40e86006, 0x1cc2b82b00e1c03606a0c00e816020038068d011, 0x3601c2014, 0x3a06c2020, 0xac118050060042704c03805091ae, 0x118050060042704c04c07081d1, 0xf81c02e03003851da, 0xf81d02e03403851db, 0xf81e02e03803851dc, 0xf81d03003404051dd, 0xf81e03003804051de, 0xf81a03202804851df, 0xf81c03203004851e0, 0xf81e03203804851e1, 0xf81d03403405051e2, 0x1782c04e030038520f, 0x1782d04e0340385210, 0x1782e04e0380385211, 0x2f0560a00404212, 0x1782d0500340405213, 0x1782e0500380405214, 0x1782a0520280485215, 0x1782c0520300485216, 0x1782e0520380485217, 0x2f0560a80504218, 0x1782d0540340505219, 0x2f0580ac060421a, 0x1f83c06e0300385247, 0x1f83d06e0340385248, 0x1f83e06e0380385249, 0x3f0760e0040424a, 0x1f83d070034040524b, 0x1f83e070038040524c, 0x1f83a072028048524d, 0x1f83c072030048524e, 0x1f83e072038048524f, 0x3f0760e80504250, 0x1f83d0740340505251, 0x3f0780ec0604252, 0x2784c08e0300385279, 0x2784d08e034038527a, 0x2784e08e038038527b, 0x4f096120040427c, 0x2784d090034040527d, 0x2784e090038040527e, 0x2784a092028048527f, 0x2784c0920300485280, 0x2784e0920380485281, 0x4f0961280504282, 0x2784d0940340505283, 0x4f09812c0604284, 0x2f85c0ae03003852a9, 0x2f85d0ae03403852aa, 0x2f85e0ae03803852ab, 0x5f0b616004042ac, 0x2f85d0b003404052ad, 0x2f85e0b003804052ae, 0x2f85a0b202804852af, 0x2f85c0b203004852b0, 0x2f85e0b203804852b1, 0x5f0b616805042b2, 0x2f85d0b403405052b3, 0x5f0b816c06042b4, 0xac138230061b02704c0480700d00e014018d30f, 0xf81c02e05a09c1302503a034040a33f, 0x5f0ba15c0f81e02e0380488355, 0x1261f43d8730de1943185a0881081e02e038038e39a, 0x8f0de1982304408009812020028048b3a6, 0x3286a0cc1582301c01401883b3, 0x8f0de198240460800a013020034040b3b4, 0x1bc36056098120230400640b015028034040d3c2, 0xba1682a8520a20f418873c5, 0x1782703e05c0385400, 0x1782903e0640485406, 0x1782a03e0680505408, 0x1782d03e0740685409, 0x1782e03e078070540a, 0x1f83703e05c0385430, 0x1f83903e0640485436, 0x1f83a03e0680505438, 0x1f83d03e0740685439, 0x1f83e03e078070543a, 0xde15c1682b0d40e8644c, 0x2784a03e068050545e, 0x2784c03e070060545f, 0x2784d03e0740685460, 0x2784e03e0780705461, 0x1d02200c560a80580a07472, 0x5d85d0b614c1e0320380488480, 0x2f85a03e0680505483, 0x2f85c03e0700605484, 0x2f85d03e0740685485, 0x2f85e03e0780705486, 0x1f83705e09c03854af, 0x1f83905e0a404854b6, 0x1f83a05e0a805054b9, 0x3f0760bc15844bb, 0x1f83c05e0b006054bc, 0x1f83d05e0b406854bd, 0x1f83e05e0b807054be, 0x2784705e09c03854dd, 0x2784905e0a404854e3, 0x2784a05e0a805054e6, 0x4f0960bc15844e8, 0x2784d05e0b406854e9, 0x2784e05e0b807054ea, 0x2f85707e0dc0385507, 0x2f85807e0e0040550b, 0x2f85907e0e4048550f, 0x2f85a07e0e80505512, 0x5f0b60fc1d84514, 0x2f85c07e0f00605515, 0x2f85d07e0f40685516, 0x2f85e07e0f80705517, 0x3783b0561d83606a0c01482604a088040c54a, 0x6f0d61782b028048080755e, 0x9e12c158440400506560, 0x9e03c3b0700d81802a0520840b0a566]
private def patchWords0_1 : List Nat := [0x7e0bc0f83591, 0x9e0bc0f835a0, 0xbe0fc0f835af, 0x1361ec3786b08a0540784c0940b814024034028e5b0, 0x1c0340600a01202003005006008008b5b3, 0x1782d03e07406855b4, 0x2000f825b5, 0x1d0320f835b8, 0x27c06025bd, 0x29604425be, 0x3604825c2, 0x28250825c3, 0x14b29804035ca, 0x47804825cb, 0x12c2083e0700b855db, 0x47a07425dc, 0x23d47c07035dd, 0x67407025de, 0x2281b0b813845df, 0x15c1584e0880e855e7, 0x68a04c25e8, 0x3604025ea, 0x87001025f2, 0x8a0540885c09c07065f3, 0x4518a401035f4, 0xa6c008260c, 0x2b82b09c0e84615, 0xc680402616, 0xee1b03505c0a41382502e038038a626, 0xc720642627, 0x745c0b6158060562b, 0xe64000262d, 0xc738e8262e, 0x570560442703a0380387642, 0xe9a00c2643, 0x3a03c265a, 0x5f0b816c060465b, 0xa8ba15c2a81d02e054068865c, 0x1ec3683c04c080565d, 0xf61dc3703c05c0a0665e, 0xf61a45c0a6144188665f, 0xe21bc5a0b21441886660, 0x7b0ee1bc590aa1441887661, 0x540683c05c0985662, 0x1dc3183c05c0a05663, 0x1b43187e0380385664, 0x1d4338100180105665, 0x2203c2d0540840686666, 0x348670340404667, 0x635c6c0003668, 0x2a02c5f0ba15c0706669, 0x1ac3f078030038566a, 0x35869030038466b, 0x1fc35828048080566c, 0xea1b4570a601c018666d, 0x54058be1742b8566e, 0xea1ac31038048088666f, 0x2a044570a605c0986670, 0xf4168ba1682885671, 0x7e0b4530a21400986672, 0xd6054088031500a06673, 0xb41083a0340385674, 0x1e03b06c0bc1602701c0340389675, 0x7e0f01d83a05c0a01287676, 0x4c8791682681d0340340508677, 0x1e4358b41502805678, 0x5b0f01983106008c1087679, 0xb61043c0720c4108667a, 0x26c3d84c058030567b, 0xfc1d0360540580700d014020028a67c, 0xec3906c0d00b0567d, 0x1fc3382b0d00b0567e, 0xb615c3a0720d0150667f, 0xf81b83406405c0a06680, 0x720d41d01a0200286681, 0xbe12c340640c01206682, 0x450f81d0340600901007683, 0x368660c0098110200380388684, 0x570921701d01c0340087685, 0x3b86b0561b84686, 0x1f43b82b0dc0e85687, 0x1fc348760d40680c0100140189688, 0x8a1702701c01c0186689, 0x23c3784c058030568a, 0xfe1bc3687600c000668b, 0x3f86b0561b8468c, 0x1fc3382b0ec1802e0520940e80e01a028040d68d, 0xde1d830014020000668e, 0x1e0042e052094070668f, 0x1dc1586e0c80e85690, 0x3b8570560e84691, 0xc6e1e03b06c0340306692, 0x3f07c07c0f04693, 0xaa13c3806c0d41286694, 0xb10f60fc1582316c2b03e0760d81a0b695, 0x44078540a41085696, 0x17c2382b0980b05697, 0x1240a80d00a1a83305a0940409698, 0x78760e01b02d0540840408699, 0x7e0b423042080080669a, 0x1e82d02215024042050050869b, 0x5a0ac0883c038038669c, 0x578570a213c500760e0180869d, 0x1f43d8730de0cc2e0540a41081e03a05c0700d01001c019169e, 0x7a0b42d0540840e8669f, 0x1a43c07603001856a0, 0xba15c2103a04808866a1, 0xae0ac260480640b066a2, 0x2b85305612046a3, 0x1682b0220341e02604003886a4, 0x570960ac36a5, 0x144158740cc1883005809c1182203a05c0a01202003405116a6, 0x1f03c05c03846a7, 0x7f0a21241f83b0561b0350600a81482604a088108f6a8, 0xec1682b02203456a9, 0x13c2f05602804056aa, 0x1d43683c05c09856ab, 0xbe134350660c412866ac, 0x8f0ee1d4378560a805076ad, 0x2f84b05608046ae]
private def patchWords0_2 : List Nat := [0xac0e80707406856af, 0x2b8430560e846b0, 0x750561b81e03803803876b1, 0x8f0de1741586c0bc1382603c0580a0120200380680800e01401936b2, 0x268470a004046b3, 0x1c83606a0b01482603a0680700d014024028d6b4, 0x90ec1c03606a0bc1602b04c038040b6b5, 0x3986f0960ac0486c09811816020038040c6b6, 0x2c8510561202203a04408086b7, 0x1fc3682604408056b8, 0xb61642882d05008066b9, 0x26c0589e11c1702704803803896ba, 0x5d0b21000d01400400076bb, 0x2043085a07406856bc, 0x31a81d01a02c46bd, 0xd4178700d81a03205c09812824046074040d6be, 0x1ac0680b1181c02e05a09c1281d01a020038d6bf, 0xac2d04e0880e856c0, 0xde1b43003404408066c1, 0x8a0540685c09c03866c2, 0x7b0e01a82e05009812876c3, 0xf61cc078700d404066c4, 0x3682f05a0d00e01a01c02886c5, 0xfe1ec3384c09011066c6, 0xfe1ac3e06005008066c7, 0x4d88e0b81602701c03003886c8, 0xf41787a0c40d056c9, 0x358650fc05046ca, 0x1f43b83d05e0d056cb, 0x2287e0ec1b83302601c01886cc, 0x1785209410846cd, 0x5b09e1342401401000076ce, 0xb81502404001000066cf, 0x73303a05436d0, 0x6b0ae13c3604205408876d1, 0x6b0d206036d2, 0x6b0b615c1381d0021c8360540940e81802e054090f6d3, 0xcc0a83005404056d4, 0x358010941201502801c02086d5, 0x1ac0580900a1b01602804803896d6, 0x2485e09c0b81301a01c01886d7, 0xb41383a03405056d8, 0x1f4368230a81082002603405096d9, 0x3603c26da, 0x1280f0020f046db, 0xd61a4088760740b81302401c018a6dc, 0x63702a03c36dd, 0xee1cc3203a05c09066de, 0x6370ea1d83601a02003076df, 0x190b81482504803804876e0, 0x1dc3586c0a41302403a05c09096e1, 0x1ac3b07002000056e2, 0x3b0740c01502404208005086e3, 0x440385c0a412056e4, 0x3c0085c0a412856e5, 0x23c3785406805056e6, 0x710de1a4360380640b076e7, 0x11e1bc3684c0941201602a050060a6e8, 0x578b21580c81602a05005086e9, 0xe61bc300560a010066ea, 0x4604c0941201602a05006086eb, 0x18560a01302402c05003086ec, 0x230e81802b05408410076ed, 0x931281682b05403405076ee, 0x1bc308320580a856ef, 0xee1bc360320580a866f0, 0x6f0ec1582a05002804076f1, 0x7f0e81802a04808410076f2, 0x7d0d81782c04e0981101d0340580900e01a028038f6f3, 0xea1bc1602a01802866f4, 0x6f0a613c3b05402804076f5, 0x750de0c81602a02003076f6, 0x3986f0ac140200320580a886f7, 0xae13c260320580a866f8, 0x1bc248230ac150210400640b015018028018d6f9, 0x3786d0461802a04208009886fa, 0x8d11c0b81301a01c01876fb, 0x740280309c0b81602603403896fc, 0xde1940086c0bc1602703a0680700a012020038e6fd, 0x1a4318230e004056fe, 0x8f0de17c2486c0980c81602a0500980c014024038f6ff, 0x2086c09c130240320580a81401a030038c700, 0xde1ac140240400506701, 0x368230740d0130200340508702, 0x730de1b0350580ac1300e01a020028b703, 0x1bc348230d4128230420340409704, 0x1943906a0680c80e0140240289705, 0x5e85d0b61541d0340340508706, 0xe61bc1186c0d01602b04c068080a707, 0xde1742f04e0980f01d0340580900e01a028038e708, 0x168270340504709, 0x1bc0086c0bc1602704c0880e81a02c0480700a012020039170a, 0x5608c2f04e0980e80d018020030a70b, 0x4786f0120143604c0940b015028048038c70c, 0xbe12c2702e050090670d, 0x6f0d81582604a018028770e, 0x11e1ec3785f0ba0ec1586c0d41602704c05c0b0140240380680a012020029670f, 0x8f0de16c158720d81782b05409c1302203405c0b0140240400700d0100140197710, 0x378670ba0ac2704c0940e80d018018028c711, 0x4e0f81d01a0280406712, 0x1642704c0880c01702c0500909713, 0x1b4338740340505714, 0x8f10c158250460140187715, 0x3783b0d81a82c0560981182202c0480700d0100140190716, 0x730de03c3501a0200287717, 0x1580109c1282303c0740b8160280480700a01001c0190718, 0x3383b0d80b0140240340408719, 0x1742c85e034050571a, 0x478840981102002c048080871b, 0x1ac3282b0dc050571c, 0x23436854068050571d, 0x3b82b0dc1a81d01c024028871e, 0x2343685c0780705720]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0xba14c2486c0d01602604a0880f81e03a0640a81401c03402921a9, 0x28030021b02704c02003881ab, 0x8c0280300213851ae, 0x46014018010d803861d1, 0x1bc3606a0b0158260320580a80e01a020028d30f, 0xa00c3605409c130230440540880d01001c028e33f, 0x9211c2701a0300386352, 0x2782301e004360240280408355, 0xce1602a04e0941181a02a04c050a356, 0xaa13c26010018028639a, 0xd208c2c05608c1080d010014018a39e, 0x650cc1582301c01401873b3, 0xac0a81100a1382301a01c02093da, 0x4e09812022040050090746e, 0x118050060044472, 0x1141581100a00c3605409c1302301a01c028d50a, 0x154278100180285557, 0x8c028030021b0556f, 0x9e1782d01a0280406580, 0x1b42e82b04e08c0a80f09c1301201c0340480800c01401915b0, 0x6508e0bc1686a0a812015028034050b677, 0x1b43086e0340385688, 0xfa1e41d034034050668d, 0x13c258490280405695, 0x348230c011821040034040869e, 0x5d09e08c028010d81301201c020038b6a8, 0x7108e1b03404e0981201d02e034038b6b5, 0x8a0ac028030d81502704c08c0880d01001c028e6b6, 0x11e1f4378650d41582504608410011020028048e6be, 0x1c43783406408856bf, 0x6b0ca05036ca, 0x6d09e12c118540981081201a028040b6d9, 0xf01902a02402856f3, 0x4f0460143605e0980900e01a020038b6fc, 0x3786b07e1b03402804805086fd, 0xfa1b4300540841006704, 0x550961b03504c0780d01501c028028b708, 0x14018010d81382601001c028970a, 0x6d09a08c2701c034038770b, 0x2701e00c0083c054070770c, 0x1141580700a1b02a04e0980880d01001c028d70f, 0x1c43485808c1085710, 0x368670340504714, 0xaa0243606a09c130230220380680800e014018e716, 0x18d40e8030038e05718, 0x2584605e0ac11816028048018971f, 0x11e1bc3685e0ac11816028048018a721, 0x8f0de1b42e85e09c0d01902c0500900d01001c018f722, 0xf61b43501c0140186723, 0x23c3786d0ba09c3504a08c0b0140240400700d0100140191724, 0x15a29c5e01c0240406725, 0x5d0bc1380d0180280387726, 0x5d09a1381d02e0540a01201a028028b727, 0x1bc0786c0d4068090100180289728, 0x6f01e1b02b05408006809010018028b729, 0x4e0f81e01c024040672a, 0x3486a0b41282301a014018872b, 0x3780f0d80a01202003405009010018028c72c, 0x1f42986e0d81a82c04e094118210400780b81402403405009010018029572d, 0x1bc36854084100572e, 0x6d0560142f05c09c0f0170280480700d012020028f72f, 0x921782701a0300386730, 0x2e85b0bc0604731, 0x15a1a4268490021a82f04e0500901001401c018e732, 0x3485f09a0fc3606a08c0b00d00c014018c733, 0xf21a41d0300340406734, 0x15c2282b09c1205735, 0x1bc358560a80505736, 0x4f098128090100180287737, 0x3785d09e1241381500a1b02f04c0580a01201c0340410738, 0x3684f096124118540480700d010014018c739, 0x6b0d21582301a020018773a, 0x378410d81a82c0560981280d012020028c73b, 0x3784f09209c3605e0b8130160280480700d010014019073c, 0x2743e85a074068573d, 0x1bc3285109e1b0340560981281e028040050d73e, 0xde13c118050d8170260480480700d014020038e73f, 0x1c43485808c1085740, 0x348230b0128230420340408741, 0x134238540340505742, 0x3886f0ca128230420280488743, 0xad0462f85701a0300387744, 0x3e85109e124158740d81682602c034050c745, 0x15e1742a84f0561d02602c048050a746, 0xce1942a0520280486747, 0x1ec3c8230d00805748, 0x378650a213c2486c0d01682604a0780b0140200340510749, 0x1242f054034050574a, 0xf61dc378650d412823042038048a74b, 0x19c3285e0a8148574c, 0x9e12c248230d81502102c0480700d010014018e74d, 0x2684908e040474e, 0xad0b613c268480780b81401a028038b74f, 0x710de1ac3a0540841007750, 0x1f4328560a80505751, 0x1c85a0a80e80d0140200288752, 0x720d41e01c0200286753, 0xea1943301c0140186754, 0x1d03405a0a8148240400340509755, 0x740c41682a0520841007756, 0x3f04e08c2a0520901001a01c020028b757, 0x4f04603c3604c04806809010018028b758, 0xb21242501a0200286759, 0x2784b092060475a, 0x3684f09a08c2a0240380680a012020028c75b, 0x2784b0980b014024028040875c, 0x6f01e1b02a04208006809010018028b75d, 0x9e1242381a028040675e, 0x9e124350660c41402501a028040a75f, 0xda13c0084c0780b8160280480500700c010018e760, 0x3786d0d4128230420340508761, 0xde1b4248540980b00d01401c030a762, 0x6d0d41a0250460840f017028034050b763, 0xde1b42786a0cc1882604a0580700d010014018e764, 0xd61a4278490c41280d010014018a765, 0x3786d09e0fc138230d01502604a0480700d0100140190766, 0xd61a42284a08c0700d010014018a767, 0x3786d0d213c31054098128160280480700d0100140190768, 0x1f86a0cc180250460800988769, 0x690921b8330500981280c00e018018b76a]
private def patchWords1_1 : List Nat := [0xde13c2487e0ec1d0310600a8040a76b, 0x1521a45306a0cc1682501a014018a76c, 0x2b04e044028030d81702704c0941181101a01c028f76d, 0x1b43383e074068576e, 0x6b0d21b02c04c088050776f, 0x3485a0941180d0180140188770, 0x750f81a80e0100140187771, 0x1783c0240284772, 0x7609c260480880906773, 0x1141586c09c128230220380680800e014018d774, 0x690c60403775, 0x248430ac0404776, 0x1d00a00c3605409c1302301a01c018b777, 0x2e8490860404778, 0x550961a81d0340640a80d014024028b779, 0x1642a81c020028577a, 0x1c4338650e81a81e032054050977b, 0x1942a84b08e0940286a0740d01101a030050d77c, 0x1584e090110477d, 0x690d40a813022034040777e, 0xe21bc328740d40a813022028048a77f, 0xd61602a04e0941181a02a04c050a780, 0x258310b0138170240300388781, 0x2f098120220400500907782, 0x790ea1a42d0500340407783, 0xea1943503c0540986784, 0x6c0a81382604a08c110150220380680800e014018f785, 0x3586c098120220180280388786, 0x1742b83a0480885787, 0x1bc3186c0cc1602b04c08c1001d032034048d788, 0x12c238310b0138260440740900d018024038d789, 0x690d412823042034040778a, 0x3d06a0bc2c04c088090778b, 0x730de194350680b812823034050080b78c, 0x6f0cc15825046014018778d, 0x3e8590aa1143a0640740e01a024034050c78e, 0x8f0de1842d86c0d41302504808c0a013020034040f78f, 0x338650280484790, 0x16a1642a8450f01b836064030038a791, 0x6f0c8180180240440807792, 0xd20f43b0740d81602b04e0980b80d018028038e793, 0xe219c1a0320280486794, 0x140260440800e8180240340389795, 0x2b84e0780e81701c0340388796, 0x258490a00404797, 0x358450d01602a04e0981202303a0540980d0180280390798, 0x6b0d8160260480880507799, 0x1ac1386c0d01302404407c0d019028034038d79a, 0x1942a84b08e1d0350680680c81502804c050d79b, 0x690d81902c050098110779c, 0x5d85d0b614c2483c0640a0879d, 0xe41a81c020028579e, 0x6b0d216023042034040779f, 0x8b0f21ac1d8680b01302103e0780d016028044070f7a0, 0x12c2485403405057a1, 0x2a86c09c130250220380680800e014018c7a2, 0x1ac360580ac148260480880700d01001c018d7a3, 0xc41384c0901101401a02804897a4, 0xec260480880a81201c01401897a5, 0x1242384e03403857a6, 0x1ec2586c0d4130230440640b015028048018d7a7, 0x2382704a0143606a0a81302402a0500680c01402003907a8, 0x2744d8580ac13057a9, 0x3384b0d81a02a04c0880e01902c054090c7aa, 0x6b0a81382604a08c0d0150260480680c014024038f7ab, 0x3e06a0d0170270480680c81101c020028c7ac, 0x17c3604c0880b01502804805097ad, 0x7b0d61642985108a10c3a0680ac1502703a0600680a01202003937ae, 0x710de19c3503205408877af, 0x258450a805047b0, 0xd21b02604a0540880d018028040a7b1, 0xee1bc3503205408867b2, 0x11c2285402804857b3, 0xa611c2501a02002867b4, 0x2502d0560a80f01901a02804897b5, 0xa41381a02804057b6, 0x22c3585406805057b7, 0x1685409c1180d01401c01887b8, 0x1f4238760cc0e81301a03001897b9, 0x13f0b21141f82b0d81502704c0440680a012020038f7ba, 0xde1ac3403405008067bb, 0x5d0d81a02b04c094118150240380680800e014018f7bc, 0x3104e1b03405608c0b01201c014018b7bd, 0x600a80e01a02002867be, 0x6b0ce1d03403e0740d019028040068b7bf, 0x2e8540800d01402204004087c0, 0xba1502904a0680c815028044040a7c1, 0xba14c1782d04e150250340540a01101a020028e7c2, 0x1ec3985608c01857c3, 0x2e8530921e82503c0740c815028034028c7c4, 0x1282a02402847c5, 0x3605e0b01582704c08c0a8130220380680800e01401907c6, 0x4f05e0ac1381902a04403887c7, 0x5b0ae11c1e03203804877c8, 0x961502704c09011014024034038a7c9, 0x22c3584e05c03857ca, 0x4586b0bc1582702a04403887cb, 0x8f10e19c1982b04e1b01101a020038b7cc, 0x19c3606a0981101902c05409097cd, 0x1b0350520981201d02a04c0880d010014018d7ce, 0x2383105e1501d01a02804887d0, 0x3386c0a41302404403404087d1, 0x1f4398690b40f01d03205006897d2, 0xf21a43501a02002867d3, 0x690be12c1086c0d41682603e0780c81602a0500880e01a02002937d4, 0x12c238250061b02a04e0980b0150280440680800e01401917d5, 0x9210c2701a03003867d6, 0x1bc2d8760e81a02a04808005097d7, 0x6b0d20e01302203404077d9, 0x730ba1643b06608c1001d024044068b7da, 0x1cc388650c61643405c0a8138240400740700d01802803917db]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x248050060043504c08c0388011, 0x1500a00c0084c08c0387175, 0x28030021b03504c08c03881a1, 0x3686103403841a3, 0xd613c018010981282302a0440700a00e014018e1a9, 0xa00c0084e09803861ab, 0xb213c1586c0d41a02b04c0941202303a0380680a01001c01921af, 0x50060043606a09803871b0, 0x1f02e03403841db, 0x5601401801098038631a, 0x368670680c81101a0200388391, 0xa00c0086a0980386397, 0x28030021382604602003883a0, 0xe21b42482b0f41a0270460440700d01001c018e3a5, 0xac2704801c02053a6, 0x2243786909e1b0350560981282403a05c0680a01201c02113b0, 0x50060043504c08c03873b4, 0x2c84908e0c43a0680500980c014010018c3c0, 0x3385909211c3a0680940e8150260340600a00e01001903c1, 0x1cc3786a0ac1180d01001401893d0, 0x5d0901001a02804808073da, 0x6709e124238050d81a83404c0540680c01401c020f3db, 0x24847062014370680cc0a01301401c020c3f4, 0x388690921a823042034040843a, 0x4f092054088050d41302301a01c020b451, 0x16821034038445b, 0x338050060043606a0980388470, 0x13c2484705a014370680cc0e8150220340600a01201c021147f, 0xce1242382b02a00c3606a0d01582604a01c018e4cd, 0x47098128190300580a874d0, 0x3682b0cc0e81302203403884fb, 0x26c3d848050020550a, 0x6209c2a052084088650b, 0x3683c05c09811020034050850c, 0xd613c158030d81302303a0440680a01201c028e50d, 0x2904e140260440340507528, 0x13c2582b0400505560, 0x3985b0a213c238410721a03303a05c0981001a0200390565, 0x27849086040456a, 0x50060043504e0980387575, 0x16821034038457b, 0x3d8690300184626, 0x368630380384664, 0x5309e11c240280480807670, 0x6b09e1b02604a08c0a81101c0340500901001c028f674, 0x1c42a84908e1b83406604c0600a00e010018d698, 0x13c2584903405056a4, 0x1b42382b0d4138260220380680800e014018d6a6, 0x1d00a00c3604e0981181701a028038b6b4, 0xd612c3f06c0ac1302402c050090a6b5, 0x3682f05a09c0e01a01c02886ba, 0x1cc378560a010056ea, 0x19c2386c0d41302501a02002896ec, 0xa211c240140240206700, 0x3484f0921a82301a0280408703, 0x11c2604a0740c81602a0340289722, 0x348470f41b03504c0740a813022034030c726, 0x11c1584e0900505730, 0x4f0560043606a098128240460440700a01001c018f738, 0xf61241386c0d01582303a0580a00d018020018e73b, 0x1ac2784b056080573c, 0x710de0ac3c062064088773e, 0x16c248460300185745, 0x280340660c00a0130200340409747, 0xe21a43504a08c1086749, 0x1d43281c0140185754, 0xd213c2382b02a00c3606a0cc1302503a0440700d00e014019275f, 0x3582b0cc158250460140188760, 0x1ac2282b0cc1282301c0140189764, 0x2e85b08c0e812022030018876a, 0x15617c2c84b030038676d, 0xd21b03505009812815022034050a777, 0x2d03b0740d00e8150220280209779, 0x1a41a82f0d81a81501801c018977c, 0xd219c3287a0340506789, 0xde14c278490561b0350560981282302c0440680a01201c021278c, 0x470981201902c050090778f, 0x3d8760d41980e0180140188793, 0xd60ac2701a02803867a4, 0x760b41501c01401867a8, 0x258490ac1181c02604404087aa, 0x9c3a06a0540700d01402002897ab, 0x3284f0d41982301c01401887ae, 0x3686a09c130230220380680800e014018c7b0, 0xd61742486c0981282302a0500680a00a010018e7bc, 0x9e0a41384c0940b015022034038a7c2, 0x710de1b4340540a412077ce, 0x7b0d20043502a04c01877cf, 0x5709e1142501c02402877d4, 0x3304e1b03205808c10814024034050b7d8, 0x4b08a05037dc, 0x6a0c42c04e08809067dd, 0x4586b0021b02b04c0941181602a0500901101401c02107de, 0x9c1281702a01c02867df, 0xba1782701a03003867e0, 0x4489a0740a80d01401c02887e1, 0x1201d02a0500680a00e01402097e2, 0x2583b0d81a8260480540700a00a010018c7e3, 0x1a8270981202202803405087e4, 0xfa1ec360580ac13067e5, 0x650aa11c350660780d015026028018b7e6, 0x62704506c0c81302202c054028a7e7, 0x26c3d84604c01857e8, 0x6a09c360680c80c81601c030048a7e9, 0x1ec3386c0b01582601c02402097ea, 0x6f0f41a81d03005408877eb, 0xfa1b43503a05408867ec, 0x6a0bc3806c0d40a867ed, 0xde0d41786c0d40a867ee, 0xba1641d03403405067ef, 0x5f07e0ec1b81902a04403887f0, 0x6d0dc1382301a01c01877f1, 0x1b43585d0561382604808c0680800e014018d7f2, 0xda0540284e0981181101a020038a7f3, 0x1943a06a0ac1500e01402402897f4, 0x1243506209c0a81101a03003897f5, 0x760cc180250460740c81501a024028b7f6, 0xda0740280309c1302301a028038a7f7, 0x2484703404047f8, 0x1942d8590d41983005609411897f9]
private def patchWords2_1 : List Nat := [0xbc1380e01a03003867fa, 0xde1b42784b09204067fb, 0xfe1bc368270981282402a0380680c014020038e7fc, 0x138520981201901a02804087fd, 0x4687b0da1b80e01a02803887fe, 0x9c3d0640c40e81101a02804097ff, 0xf61b43701c01c0186800, 0x2709c1201701a01c0207801, 0x710de1ac310540a41087802, 0x1ac0a8110060d0170280400389803, 0x1bc278490561b035056098128230260440680a01201c0211804, 0x4f0560540186c0d4130240460440700d00e014018f805, 0xec1901c0240205806, 0xc4168540901001d02a0500700d00e014018d807, 0x1ac2382b0061f83706c0981281601401c028d808, 0x9e1b0350460740a81101c0340600700a010018e809, 0x9e054018010d81a82604808c0880e00e014018e80a, 0xf61bc2782b0d81a834056098128240460740980d01001c019280b, 0x388670ac1402303a05c0981101c0340600a01001c019080c, 0xa213c240340640a0680d, 0x590a01280e01a020028780e, 0x690021a8330560941181d024044018b80f, 0xf61bc2783b0561b0350680ac13024022040050e810, 0x13c088070d81a82b04c0941202302e0500680a01201c0211811, 0x388670d8148260480340408812, 0x6f0c61582a0500280407813, 0x19c360680a8130240440280209814, 0xfa13c2484702a1981d01a014018a815, 0x348670d8140260440280488816, 0x1b0350560a8140260480881001d02a0440680a01201c0211817, 0x2243484604c0185818, 0x5784f086104310600440808819, 0xee1a43503a054088681a, 0x13c2584908e054581b, 0x13c25849086054581c, 0x1a0300340500901001c014018981d, 0xd213c1586a0bc1582a0520800e81c0220380680800e014019281e, 0x13c2382b02a0140186c0d41301d022034038d81f, 0xce144278290d81a82604a0740a81301801c018e820, 0xbb0b615c238760cc0187821, 0x2884f08e1d83806c0cc1802f0540740b80d01401c0190822, 0x238450280484823, 0x498731401b8340660901101702804c090110200340410824, 0xa213c250320540886825, 0x470e41b0340640981207826, 0xe218c2382d0cc0980c01401c018a827, 0x1d43681c01c0185828, 0x6b09e12c0a8740c41807829, 0x138500981202203a034050882a, 0x5085b09e1041d02e034038882b, 0x6505a1a83305a0ac1501d02a034050b82c, 0xf21ac34054090100682d, 0x5e0b42a0520280486830]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x2b01e0042e04002001870c9, 0x3782b02a06840ce, 0xa00c0084c08c0386175, 0x5603c0085c080040619f, 0x6f05605431a4, 0x50060043604c09403871a9, 0x140180109803851ab, 0x9e1343a0620c015061ad, 0x700d40700d010018028723f, 0x4705603c0085c0800407260, 0x6b09e0b4148070d81a02604a08c0a81101c0340500900e014021326f, 0xe21bc3686b09c0b80800e018028a271, 0x56170240460800f00e012020018a272, 0x12c118150d81a82602a01c018930f, 0x2b01e0042e044080040732d, 0x26c4985608c100532e, 0x8e1142903e0680c86362, 0x6f0560743386, 0x378050d41982b04608410012020028018c388, 0xa614415844080088639c, 0x13c158740c41800901001802893a5, 0x378490561c83604a04006083a7, 0x1d0941182104000c00873af, 0x1500a00c0084c09403873c1, 0x1a81d0d81502704808c0a00c01401c018c3c3, 0x6a0c41581801c01863c4, 0x2d84903001843d0, 0x9c3606a0b4138230320580a80d01801c018d3d7, 0x4908e0ac2b04e07405073d8, 0x378530820b41585a0ac1382403a0400680c01000400103dd, 0x1ac3484b0561b853f4, 0x33f032d003451, 0xdc1983005608c1082001c01c018a45a, 0x690920ac3504a0340407473, 0x8a1602701801c01864ca, 0x1d8720d81a01701c01c01884cd, 0x1ac2784b08e054028030d813015022034038d4d2, 0xb61043906c0d4128650e, 0xf60ec078720d80a01001c030018a516, 0xac3606809c13025014018028951c, 0x3c008720d81a85524, 0x6d0561702704c0780700d012020030b541, 0x4a014150260380286545, 0x6f0ae1a82604a0800b81001a01c000b546, 0xde15c1682b01a1d836052098120a54a, 0x6b0c80a0120200300387552, 0x1bc2e84507e0ac0386c09c13011018020038d55b, 0x1d0220243565, 0x3686b09e12c0a8050c00388567, 0x1582103003845b0, 0x13f03a50035c1, 0xe20ac3a06a0c016027044034040a5f3, 0x12c118090d81a81e02e0540a00e01801c018d5f8, 0x17e2ac5702e050090665c, 0xd615c2786c0540886674, 0xba1782b01a0300506678, 0x3784105603c3906c0d01281d020030040c699, 0x2684303803846a6, 0x570860ac36b0, 0x4f0e41c03606a09812876b2, 0x9e1043906c0d412866b6, 0x1782b01802804056b7, 0x2287a0e41901201a02401086c2, 0x158210400480881001400c00096ec, 0x4f0461b03504a05c0b015028028038b6f9, 0x690921a82501800c0087703, 0x4f0960a0100180100007711, 0x1c43481800c0085713, 0xde1241d82b0e41b02501801c018a716, 0x561202003c068080671f, 0xf61bc2482b00e1c83604a08c1001d02c030038e724, 0x1bc3080f0020405729, 0x1bc078010d01582a048080040972c, 0x2b0c812022042044040772d, 0x7d0ca0f42b04c068030772f, 0x3782b0680c8160220400680c010014018c732, 0xba1543c06c0c81606739, 0x268470340504742, 0x5f0b6154360580ac1182003a0440800d018028030f745, 0x3281101e01c39068038050874b, 0x5784f09a12c3606a0580a8874d, 0x1642481a0200285759, 0x6f0d60ac375b, 0x7d0960ac3f0760dc0e8775d, 0x1bc1581101e01c3906c0d0080975f, 0x6f0c611c1f82b0bc1582600e014018b766, 0x3f04e130240440340507768, 0x2b0ec1a833046014018776b, 0xde1341584a0440680800e014018a774, 0x3585409010014020030038878e, 0x1ec3484905603c3906a094060979a, 0x5309e11c340640c012077a3, 0x12c248270d81a82904c08c1101d02c0540a01201a01401917a7, 0x3e0680b8138240400680c81101c020028c7ac, 0x921582601802003067b0, 0x6f05603c038720d81a02503a040060b7ba, 0x2484305604047cc, 0x13c2185602003057da, 0xb41181d02603401867de, 0x1f43d8580ac13057e5, 0x3786b05615847f2, 0x11c1583c0680c81601a02003897fb, 0x1742d8530300185807, 0x358610300384819, 0x258430560543906c0d01780e01a01c018c81b, 0x2602c04c08c0e016026034050982e, 0x3686a0b41280e01a014018882f, 0x1742303a04c0901101a0300189831, 0x3682d0c00880e01a0280388832, 0x358690bc1584833, 0xe219c340140240206834, 0x7c0e81a0320600901007835, 0x2085608c0e81301a0300188836, 0x3d8740d01582a0520900508837, 0xba154260380580906838, 0x1ac1c82b0d00700c0100140189839, 0x238450ac050483a, 0xee1cc3583d0d00e81a01c01c020a83b, 0x3884908e014360680c81302502c0540a01301401c021083c, 0x660a41302502c0540980d00e018018b83d]
private def patchWords3_1 : List Nat := [0xb81681e03a038068683e, 0x1e82d0e818830022034038883f, 0x16c2c8740d01802401c0200289840, 0x1682604a0540700d00c0140189841, 0x1741582702a1e0370660ac150240460800800e0100180291842, 0x4b0920741702601c0187843, 0x8a1702801c0200286844, 0x2784d09608c0286c0d40a80c01401c018c845, 0xba12c118050d812016024034050a846, 0x961b02602c0540a012018028038a847, 0x6c2a0420800f0170280280389848, 0x5606c0d41a01602a0500608849, 0x3606a09c128230420580a80d00e00c000c84a, 0x26841034038484b, 0x1342384e034038584c, 0x3986e0b41382301a01c018884d, 0x2704a08c1081502601c018884e, 0x1f43a8760d80b014024030018984f, 0x1bc2d05409c1181a0320580a00d01401c018d850, 0xb212c0a86a0b41381501a030038a851, 0x740a81801c0185852, 0x15a1cc2d84d006150240460680c81602a0500680a00e0180192853, 0xd81a8270460640c01602a01c018a854, 0xd41386c09c1181902c0540a00c01401c018d855, 0x8b10a0503856, 0x1f83a01a0280485857, 0xec088070500705858, 0x15c2283b0561205859, 0x2544283b0562402a04e0900981001c028040d85a, 0x1e0f019028040020685b, 0x1a43f074034050585c, 0x789e120040485d, 0x1360ac078011240e01802c028040a85e, 0x9d12623c1580f040040785f, 0x8b056248420560a81001c012018028b860, 0x1602b0180180185861, 0x56160220420800886862, 0x5603c0085c0a40806863, 0x6a09c120100180106864, 0xca1f03901c0240286865, 0x12a23c490120180286866, 0x2c85305603c250440200288867, 0x14c1580f09c128220380200289868, 0x9b1242280e0120180287869, 0x2b82b01e00449038020010886b, 0x10a0ac4d08e09c12023026034040a86c, 0xe415854090100586d, 0xae1282103c0640a00d00a00c008a86e, 0x1e0044908a0b4128686f, 0x154238560200305870, 0x1d83e0380484871, 0x1342383e0740685872, 0x1260f41680f00e0042e0540a41302204207c090e873, 0x8e03c0085c0940406874, 0x740c0150240420800407875, 0x2743e8440480105876, 0x690e8150230420480880d010018010b877, 0xde1ac3305608c1006879, 0x1bc330600b811821040020030987a, 0xfa0ac1087e0dc0e8687b, 0xb212c15856040050687c, 0x114078010b8148587d, 0x5605405809070038687e, 0x1a81501a0f017020020000887f, 0xa61041d02e0340386880, 0x2b82b0380680900a00c0088881, 0x44028030d0180260280400389882, 0x5f0aa1342501c0140187883, 0x1bc3682309c0b80e01a01c0309884, 0xde1c0360680780c814010018010a885, 0x8fc0c8110340085886, 0xe21bc340340640a06887, 0x2a8510561101c01c0200288888, 0xe21bc1d86c0700b06889, 0x1e03a0720c41482101c020028988a, 0x6f0cc1582304200c008788b, 0x43d032054388d, 0x13c1584c0900f01a032058080988e, 0x1c8340340640b01401c01c018988f, 0x3486a0b41402501800c0088890, 0x690d40e0120220380680c010014018b891, 0x2f42e86c0580305893, 0x1742d8180180185895, 0x7d0ee1bc3d01a0080087896]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x3d8690c2028415e, 0x3d86101c0284170, 0x3d86102206841a1, 0x1ec3081100e06851a5, 0x3b0421e03906c03403871a6, 0x6f0561c83604a0800e810018020018b1af, 0x1e03906c0d01482601a02002891b0, 0xb21582001402000061b1, 0xb40d83c05c07051dc, 0x7b0c2028322b, 0xf61840882c030050624d, 0x2d0361e03906c0d41a00e018028008b253, 0x3d8610b61241701a01c0188255, 0x570a41281501c024028726f, 0x6c0a80b03806052dc, 0x5708c1000e00600400072dd, 0x561602301800c0086308, 0x1341684e0540700700a0100189309, 0xe219c1e87805c0880c01401c008a31d, 0x2ac258680500205320, 0xf61841d82000c0006321, 0x7b0c20743322, 0x5a0940a80e01a024028733f, 0x6c1e02e0380205352, 0x1a42c8720d41983104a08c0e80d014024008d388, 0xb61642701c01c0206389, 0x1dc378720d81a81902a034038938a, 0x9a1782701c034038638b, 0x3f07c0bc1580e01a0300508390, 0xd2044078780e40706395, 0x1ec308660b01580d0140240209396, 0x1342586e0d81a81702c0540389398, 0x2f84d0561081000a00c008839e, 0x8e0bc400720d81a82d03a0540680a00e00c000e3a3, 0x7b0c21602b04c02402073a9, 0x2c84e0740b80e01a01c02083b0, 0x2b0cc1582504601401873cf, 0x19c3e06e0d00b81402403803893d4, 0x16c2c81c01000053d8, 0xac1d01a01c01053d9, 0x1362184001c00c00063db, 0x1ec3b86102402053dd, 0xf41a8780d81905400, 0x2bc3385509e06c3c0760e41b0350680c80e81501c0280211408, 0x2b85a0780e81101c0340088423, 0x760ac3c0720d816023042058040a42b, 0x63502603c0e014018028743b, 0x218680c40a00e00e0100088440, 0xe61bc3305608c1006455, 0x1742a8780d81905460, 0x1d81100e070447f, 0x15c2181c01c02054a0, 0x2b0f01b83401801c01874a9, 0x650e41a00e01402402074b5, 0x1642984a0740a80e01a01401894c1, 0xe81901a02c44ce, 0xc4138740e41a054d4, 0xf40084c0740b81501a01c02894d6, 0xf41501a01400854ea, 0x7d0f61843f06e0ac1281d02a0340500900e010000f50d, 0x1642582b0280005543, 0x1d8390a81202001c0200288544, 0x7b0d214c3606a09812815022034050b560, 0x164298510d81a83403a0540700d01401c020d5e7, 0x1742a8780d819055f1, 0x9e12c1581a02803865f6, 0x53702603c0381c034028761d, 0x4e0941081500e0140087621, 0xbb0b61642b84d03a060762b, 0x561c83606808c10820032034038a631, 0x2b0f01b8320540901007633, 0x3d8610b61582803a0540680c00e010018c642, 0x1d0fa301a0180285655, 0x2d0460540980e01a0140188656, 0xb613c208720d81a86690, 0xfc1c80e0180280486699, 0x1943c07603001856a8, 0x1ac3082b0f00700a00e01000096cc, 0xec1501c02402856d3, 0x210e41b03503a0640a80e01a028048b6d7, 0xb20ac390700d81a82604a01c020a6dc, 0x1ac3087c03803856ee, 0xec3906c0a41301501c01401896fc, 0x16c2985600c0005705, 0x5b0f01c8360560380680700800c000b70a, 0xa42904a08c10815022034038970f, 0xf61842485a0a41281d02a044038a715, 0x7b0c20b40d82e030020771b, 0xf61842782f03a120671c, 0x358780dc1502702e0540900e014020028c727, 0x5f0e41b0350680a4130772b, 0x4d07e0b43b05609c0a80d01401c018b733, 0x7c0f01881c01c0300087739, 0x7b0ee18c3401c01c020774b, 0x15c1c8360680740b81301a01c018a74e, 0x2682d0220a80e00e0140208757, 0xf01980c00e00c008675f, 0x1e8780e81a0140180280208760, 0x1840886c0780e81702a0500700d00e014018d764, 0x3584f0561e0370640a812820010014018c765, 0x1743906c0d01901d0260480880d018028018d766, 0x4d05a044038420800387774, 0x4e87d0f618c1d0220340088785, 0x1bc3f07a02804057ba, 0x5702601c3c0720d81301501c01c028b7c9, 0x1d09c1181300a00c00877cf, 0x1361ec3b8610580a01201400c000a7d5, 0x743c0760d806057e0, 0x1501e1e03906c03806077e1, 0x2784b02a0043606a0981202303a0540700d00e01401907e7, 0x1ec3486a0ac1282303a02804097f3, 0x378410561c83604a0900e80d018024018c804, 0x1a41486a0280405805, 0xd809a700704808, 0xaa13c3606a0580a86809, 0x1642f056028040580b, 0xab0be12c3f0760dc038780c, 0x730d203c3505a0ac1282303a028040b810, 0x23098120220240340387811, 0x7b0de1b42c8760d41982b04a08c050b815]
private def patchWords4_1 : List Nat := [0x4c0800e0060040006817, 0xbc16814004000581b, 0x18dc3e87b034030581f, 0x15c2782f0e41b05820, 0xde06c3906c0d41582a03405c050a841, 0x2e04a08c108150260380288842, 0x2b03a1383845, 0x3a0640483a0540886851, 0x7c0d01702904e090100785e, 0x5a1f03906a08410015020038028a860, 0xaa06c390700d81a8340640b8070a868, 0x31b87b0d217023040020030886a, 0x2f85a0540700d0120140108877, 0x1642f05a0280405878, 0x13420854034050587f, 0x14c2f054034050588a, 0x570961b034064098050788c, 0x1981a01c010488d, 0xbc3906a0c40a85892, 0x3906a0c8188220420540888894, 0x1d87c0e41a04897, 0x770de0fc3606a0640a87898, 0x15c278720d41885899, 0x943e0720d40a8589a, 0x13c2b0500800d011020020030989b, 0x961241f81d12c1381d02e048050a89c, 0x2784d0940a813022034050889d, 0xb611c3906c0d0120689e, 0x3d8190ec1b02604605409811014018018c89f, 0x8c2704801c02058a0, 0x13c2583f05605058a1, 0x9b0f61dc308560a812023044080050b8a2, 0x1d00f8e038a3, 0x4f03a0643b06c0ac00078a4, 0x4f0961201402404005078a5, 0x2781d0320043b06c09401088a6, 0x3a0a81302201400868a7, 0x338650ec05048a8, 0x1bc3081d0640b058aa, 0x4f09a0fc1681a02803878ab, 0x2a184f09210c0e86c05801888ad, 0x5b08e1043c0720d813078ae, 0x490941080d00a00c00878af, 0x570761482504805408878b0, 0x29c3586108e1d82702a04403898b1, 0x1d81902601c0e01a01c00888b2, 0x15c2985a0900700d01201401098b3, 0x2785e0a81201a03205004088b4, 0x15c2985e03403858b5, 0xb81380e00e01001868b8, 0x21682704c0880e81501a01c028a8b9, 0x1341e82d0a81001d01c01c01898ba, 0x1f4358440780a81201c01401098bb, 0x1682303403848bc, 0x1fc3d8670560b058bd, 0x4e0f01701c01c02068c0, 0x1942282a02802858c1, 0x1181c01c02048c2, 0x1742b83308408858c8, 0x1843906c0bc1381902c05403898c9]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x3e8630ba16c2503a054068801b, 0x1141a018028010509a, 0x13a1f40780909011021028048088a0bd, 0x12e23c4903205408860c4, 0x2743e84204400850c5, 0x4488703404040cf, 0x690941182101a03004070e0, 0x17a28c2f8410062900c014008000a0f8, 0xac570a81480b850f9, 0x6f0c2128130140240187163, 0x7b0c2044319b, 0x390b40e81201a030010719d, 0x3c0660640a81101801c018819e, 0xf61841781401000061a1, 0x21c3305a0740981201a00c01091a2, 0x1c85a0740900d01801c01081a5, 0x5f02203c038540a405071ac, 0xf61842686e0d410815018028000a1b3, 0x1ec3082f02800051b9, 0x19c2784b03a0142d04605006891d1, 0x15c2482f0b40e8523b, 0x16c1784a084098524d, 0x278720d81a82b0540280008253, 0x5e85d1481582a04a08c0600a004004000c254, 0x12c2b0540280005257, 0x4e87d0c21141d8840e81b0350660b81181e03203005008004004001425d, 0x8f0de1ac178921181801902a034038b25f, 0xbe1045b0b00200006264, 0x2f45a80315c2b0520180200109265, 0x750d81900c0100180107266, 0xf21d43680f0f80406267, 0xf41a01a0280085268, 0x4c0860640a81101801c018826b, 0xea1ac3701801c010626e, 0x5d08a0e40786c0740900d018028010b270, 0x3f87b08c0980d0140200188272, 0x2543a85c0780705277, 0xbe1045b0b40280006278, 0x2a4518ba0340405285, 0x17a2bc2e8350062902b0540940600a010008000e288, 0x2b1482800c00e0080007290, 0x5e85f0822f85a01a028000829e, 0x7d0c616c2386a0b01281d02a0380680c00e00c010f2a0, 0xfc1285c09411852b0, 0xd81501607042dc, 0x7f0d60ac32de, 0x1b0d41382403a0600207307, 0x1e034320620c0010630c, 0x74088180280105311, 0x3d8610d41080c01401c0008314, 0x378390d0190300240440808315, 0x3905203c1d0240340107328, 0x1bc2b83d0e41b03504a0380500700800c000d32a, 0x6f0e41a81902c054088732b, 0x3b8231742d0590aa148288832f, 0xbd0ba1041a8031742b8520560980600a010008000f33b, 0x3785b0361d8350480540208340, 0xde1842d8130d013025048028038a346, 0xd4138100180105357, 0x1bc3085b022130250140240389388, 0x750861e03b0720d81a83403c0640a8140260380600a01001c0013396, 0x5e1682103a04805063a3, 0xb51742900d01001c01073b6, 0x2bc558760e818053bc, 0xd41381001801053c7, 0x660043606a0981281501401c018a3c8, 0x2586e0d01902b04802800083ca, 0x470f41c83805a02404073cb, 0x2983b06e0cc0c81502201c01893cc, 0x3d8610961a81501802800083dd, 0x12c0d8780e41b01701c0280209408, 0x7f0ca1f02e04a08c050740c, 0x2b42684b07e0d41382103a1b02d0460640b01401a020031142a, 0x3d8610761a821018028000842b, 0x1d43286a0b8128230100180109444, 0x1680f01a0e81a024034010844e, 0x3d8690fc0604450, 0x2d84d02a01c2e03c0580a80e01801c030c454, 0x150160043d06e0c80687467, 0x720d4078070d01681d024034010a482, 0xee16c278270b81582303a0480880d00e00c010e4b2, 0x258410f01b82704608806084bc, 0x11e1bc3085609010015022010000a4c0, 0x1ec3084f01e1a82103a02800094c3, 0x3f8a40f81702504602801084ec, 0xba16c178780d81902b02c028000a50d, 0x770d2168290440840887521, 0x5e0b40d87c0d81a832060054070a571, 0x1c4378650d40a8130220280489578, 0xce1e03701801c01065b3, 0x3e87b0e603c3b07403005085be, 0x1742d85603003055c2, 0x5a85f0aa1b03504a0580a814018028040c5c7, 0xd20a81302203004065e7, 0x45707a0883610, 0xca715cae85b09a0bc0e8320580680c01001c030e612, 0x1b0280103647, 0x650aa0a40d87a0e41a030048060020b649, 0x3a86809c1302402e0580a0864b, 0x6f0c20441d030054088764e, 0x1dc378320540885650, 0xb81301e02c0380306660, 0xee1bc3003a0600a81101c010000a66b, 0x5d8250b81182003c0640b8160280340600800e018011066e, 0x10e2604701801c0106681, 0x661e83806a0b013826048088100a68b, 0x1a4178720300405695, 0xbc2e04a0780e80e01a00c00096b5, 0x1ec3681501e1a82e04e08c06896c8, 0x5f0ba0680c81101a02003886d7, 0x2b42f85909a12c5d0320540880d018020038d6d8, 0x2d85300c0004705, 0x268410e41b03504a0840e81501c034050c70a, 0xfa1d030014004000670c, 0x6c3c0760e41b8360680a81281d01c028020d715, 0x9a2e83605c0780b81602a0380680800e018010e716, 0x49086040371b, 0x19c2a0480680a00d010018010971c, 0xf61983001c00c0006732, 0x961242d01a0300386738]
private def patchWords5_1 : List Nat := [0x2e05a0941081d02a0380688766, 0x3e86302a1e82c0560981282303a054068c778, 0x19c0e8050b41582a05009011822040050068d77f, 0x3f86108e0a4128180280408788, 0x1a43386e034038578c, 0x720d81a8340640c41081602a028040b79a, 0x3e85d0b61d8360680941181501a030050c7ad, 0x2502402837c5, 0xfa11c148250ec1b034018028040a7c8, 0x3b0221702704603803877cc, 0x5a87f0c217c2a84a0580a814018028040c7d5, 0x670560741e02803405077e1, 0x961242d01a0280386804, 0x1e80f0021582a04808c0e81a0320540a01201a020019080f, 0xf61dc3787c0d81a83401a01c010a810, 0xaa06c3c0720e01b0350680c8070a81e, 0x3e86b0ba16c238290ec1b01d01a030018c82e, 0x1bc0d8780e41b0350560940d01701c028020d841, 0x5206c8103c040070685a, 0x1b0dc1a8270480280207868, 0x2884f0960142d024028038886c, 0xc4330540a41201a02a0500900e018014018d881, 0x1543c0720d81381d02e0480700700800c000d8a9, 0x470e41b03406402804078ac, 0x1dc3282900e1a82c04e08c0b815024028040d8ae, 0xa61e83903a06404868b1, 0x1542381001801058b3, 0xea1942e04a08c05068b4, 0x4b0881080c00400400078b6, 0x3b0620b43c0720380600a012004000b8b7, 0x4b0840600a00400400078be, 0x1a43606a0941081602a02804098bf, 0x278720d81a82b01402000088c3, 0xfa0d4178290d41382402601c020a8c4, 0x12c2481802804058c5, 0xa60a43c0720dc1b03406609c1201d02e04c040e8c6, 0x278430e41b03501402000088c7, 0x12c2084e03003858c9, 0x2b87c0e41a83405c09c1202203a05c0a8c8ca, 0x3581b0121302404403803888cb, 0x3681b0d41882e04e03803888cc, 0xf43d06a0c40a858cd, 0x1940d87c0d81a81902c05407098ce, 0xbc1681b01207058cf, 0xee18c3e01c01c02068d0, 0x620a41101800c00868d1, 0x1941281b0121f03606a05407098d2, 0xae12c260440740a012022038038a8d3, 0xd8090d41382604405409088d4, 0xda0a40d8090d40a868d5, 0x2d42a86604c01858d6, 0x248440740c01202203001888d7, 0x3a86503618048d8, 0x6505206c3d0760e81a824024028020b8d9, 0x3487a0ec0e81802a03001888da, 0xde1b03505409c1201401401c020a8db, 0x1ec3c81b0d002058dc, 0x1742a83805809058dd, 0xaa13c208320580a868de, 0x1540d8480600b01502403002098df, 0xbe1442581b0ac05068e0, 0x1b43b07402800058e1, 0x2e85b0900c81602800c00088e2, 0x3f8670ec1b02604808805088e3, 0x1bc3585b03613858e4, 0x1bc3585b03619058e5, 0x1bc3084b02a1d82b0500980c898e6, 0x6f0c212c0a87a0d01582804c0900c8b8e7, 0xde1842d8410d412868e8, 0x1502603c38e9, 0x1a43381d0901181402603401898ea, 0x4389a0b41502801a02804088eb, 0x3387a0b41502801a02804088ec, 0xcc2d04408408858ed, 0x690ce1682804403405078ee, 0xd42d0460881081d02203401898ef, 0x3a8670ec0c01602403405088f0, 0xce17c188250021d83805a0a8148240460881081101a02803928f1, 0x19c128760b41582904808c11021022028038d8f2, 0x3386e0c81382404403403888f3, 0xf0b8168290480780c878f4, 0x168460841001101a02803888f5, 0xf42d04408408858f6, 0x1a43385e0b406858f7, 0x18c0a87a0d41901d02a02003898f8, 0x2a02c3c0760d819868f9, 0x920a41501802804068fa, 0x4e8291082080d01800800888fb, 0x2ec2d86805002058fc, 0x1742d8780ec06058fd, 0xaa12c2201801c01068fe, 0x1f43d85d0b613058ff, 0x11c228250540505900, 0xce1742d8550921e83a06c0d01902503c0580a81401a0280412901, 0xd41386c0981282202a0340509902, 0x17616c2c8470640a81101801c018a903, 0x1f43d85b08e054058760d80189904, 0x7d0c616c238150161281d02a034018b905, 0x2d85708c0c81501c01c0188906, 0x230740700d00e00c0107907, 0xde13c3b0700d8158280400680c815022034038e908, 0xc60540587a0ec1702b04808c1001e03a034018e909, 0x2702a1d82e0560901182003a0480680c00e00c010f90a, 0xf61e43405c090100690b, 0x710de19c2782702a1e03b0720d81a0320600b815820032054089390c, 0x1e1702303a0480680c006008000a90d, 0x1d43581801c010590e, 0x2d85905603c00818020018890f, 0x3e8770c80a81101a01c0108910, 0x1b0350660981282302a0340509911, 0x2543a84604c0185912, 0x561a0320600300386913, 0xf61742687c0d0198300560a81181a01a028038e915, 0x1588e1102104917]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x741009, 0xce8100e, 0x19c248680980a81401a028038901f, 0xce124138680540a00d01401c020a020, 0x22818028010409a, 0x1ac2984f0d81181502200c00090be, 0x2782b0dc1902101a02803880c1, 0x25c4783205408850c4, 0x3e86a0981281d02c05408880cd, 0x450720d42e02403005070f4, 0x1742281802801050f8, 0x750d01901702c05009070f9, 0xd41285c09411850fc, 0xfa1ec1882f0520142d0560980980d014024038e0fd, 0x14a17c2a8450280486103, 0x4e87d1341e81d0220340088112, 0xb611c158680941201701a028038a130, 0x4f0561902101a0280387134, 0xe619c2d851092064360680580a814026034040e13f, 0x4f09a0ac3501a0280387154, 0xce09c0386c0d00c816028034040a176, 0x88660740981001a00c000817c, 0xf41a01d028034020619a, 0xb81501e034038050619d, 0x5709e1c83806c0d413071a0, 0xba1141681802801061a5, 0x7509e0ec108ae1582a8360560a0118200340640b01502203403931a6, 0x221e82d04e08c0d01902c0500680c01401c018e1a7, 0x9e1342581a02803861a8, 0x13c2681a02803851af, 0x6f09e11c1586c0a81080e01a028038b1b4, 0x1e85a08810841b5, 0xad0be16c2a84d03405071ca, 0x6909e1342581a02803871d1, 0x338270d00b01401a02803881d6, 0x1702304000c00051e9, 0x1702404001000051eb, 0x1702504601401851ff, 0x1702704601c0185201, 0x1702704801c0205204, 0x1702804a020028520a, 0x2f05c09c0384211, 0x3d84908e0a40d86c098020821e, 0x14c2784c08c0c81602a00c0009230, 0x3d06a03c1201a0300107233, 0x1f0350660140185237, 0x1f03806a0200285242, 0x1f03906a0240285243, 0x3f07c0e0040424c, 0x2d08c1082001a0280387254, 0x1a4338270580a00d01401c0209255, 0x1ec1d8720d00b0525c, 0x1041c83501e0142e05609812823028030050d25d, 0x2602c05609c0c8150220300389265, 0x7d0ea1b00c0100180107266, 0x124238250f41c03205a054050926e, 0x7d0f21582a01a0280087270, 0x1241a82f04a130250460540889275, 0xd4128230320600b015026034050a287, 0xb8148270480780a06288, 0x1a82604a08c0b0150260340509290, 0x5109a1042b01a0300507291, 0x9a1e81a0320580a00d01401c018a292, 0x5d0b21242d01a0280087296, 0x17c2083b05a2f0370680900f017026038000d297, 0x258410300384298, 0xde0d41786a0ac1501902a044050a299, 0x1e43a85c0a012852a7, 0xd81a03206009812014024034038a2e3, 0x19c248680981281602a0500680c01400c008d311, 0x921282302a04c0880d018028018a319, 0x920b4250460540680c01401c018a31c, 0xf41681a0280085322, 0x3e8670ca0504323, 0xf81982a0340540980c01401c010a325, 0x4d0661180d01401c0187326, 0x7b0761582302c0300187327, 0xdc1901d0380480680c00e010010a32f, 0x49080098110200340407330, 0xe01b0350640600b0633a, 0x2743e858070060533b, 0x9e11c1586e0d019830026034038a342, 0xce16c238680941201701a028038a346, 0x690cc1802b0460841007348, 0x3b8690b411021032054088834a, 0x16c208330d41a03204a050080934c, 0x1f43b81a0080085357, 0x1684a08c1081501a0280388386, 0x18d43d82b01a1b8350680cc1282301801c018d39e, 0xa40986e0cc0e81702403403893ae, 0x258490ec1980d01401c01883af, 0x3c0085c0a412853b1, 0x6a0bc2904c0940a863bb, 0x1542984f00a00c2b04601c01893bd, 0x3085b0820cc3504a03403883c3, 0x610b61041981a03003873c5, 0x7c0b80f033cf, 0x578570a213c268760e01b083d3, 0x1f03803c06004053de, 0x1f03705c09c03853e5, 0x1702503c05402853fa, 0x3c0760d81782c04e03403883fc, 0x9e0ec0885c08c0f01401c024000a41a, 0x1141a8250b8050541b, 0x358610021582a01a028038842a, 0x1f03405c0900205432, 0x1f03505c094028543c, 0x1f4340560a81282304205c0b014024034050d446, 0x1142e04e01c018544d, 0xae1242e03a034008644f, 0x2704703c05c0385457, 0x9211c178680980a00d01401c020a460, 0x13a1f42c05609c0c815022030038a463, 0xd211c1581a0280386465, 0xec2e0520940a8546b, 0x7d0da15021040034038746c, 0x15e1bc5d0740940e81501a01c028a46f, 0xf61d83a0520981280d01401c000a474, 0x7e0a4250460840a86478, 0x1f03305c08c0185479]
private def patchWords6_1 : List Nat := [0x2704705c09c038548b, 0xc3e06e0d81a02604801c0209490, 0xd21b83505609411821040034038a4a4, 0x2b84f0d81302502c05408884c5, 0x1e83503a0600b81502203403894da, 0xf42d04a0840a854e1, 0xa81381a02e02803864e7, 0x2bc2984f1580c81602a05005094f2, 0x310a81182104004408074f4, 0xad0be16c2784d03403874f5, 0x348570f41b83505209410817028034038c4f6, 0x8f11a0c815022028000752d, 0x1ec3985608c1005537, 0x4908e0a43d06c098128753f, 0xd4178500981285555, 0xda0b41581a0280386562, 0x2e8570a2134248230062b83b0700d81a01702c038039056a, 0x2d85709e0bc4570, 0x3e86d0b60e81301a0280188574, 0x3d8610d41482604a034038857e, 0xd20443f06e0ac11821040034038a582, 0xe41b0340640580a065a9, 0x7b0d20442b04608410075bf, 0x228740d0150260340640a011018020030c5d7, 0x2e85b03003045d8, 0x670e81800d01401000075fa, 0xea1ac360500981100c01401c018a661, 0x1361ec3682f0bc15826026044030a66d, 0x3785509e0ac36052098128867c, 0x6706a0bc3606a0580a8768c, 0x6d09211c188290dc1a03204c01c020b698, 0x1a424811012128569b, 0x19c2386c0d0190300560a01301d0340640880d01401c021169d, 0x2b84905216846a2, 0x1242382903602456af, 0x2a85309e124238430dc1a0330340640981100e01001906bd, 0xf61ac3082b0321e03701a028038a6cc, 0xd61840086e03403866cf, 0x770d41981e02a04c08876e7, 0xd215c1587a0dc14825042034038a6e9, 0x142a05208c1081302202800896f5, 0x268680c01582a0480881082002a034050c701, 0x1bc3586c0ac140260340640889702, 0x538a516c0504724, 0x13c2d04a0740880d010014008972d]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x2884f0280384009, 0x678040200e, 0x5109e03830c1, 0xae13c0a84a0840a00c00e010018a0ce, 0x6b0b60bc1484c0940f01802a01c018b0f8, 0x1442782b07803850ff, 0x13c2904c0640b0150280340509101, 0x15229c5507a0e01a86106, 0xab152060310f, 0x5b08e0ac2401a0280387130, 0x4f0d4170250460540387133, 0x2781b0221a83403a0600a81101801c028c14e, 0x1ec348470560642403a034050915e, 0x22c35844048010516d, 0xe22b8350680a81202003a0540680c00e014020e170, 0x2783d0221a83403a0600a81101801c018c173, 0x1702a03c068050519d, 0x12c1785a0980e81602803401891a0, 0xa213c1e01a02803861aa, 0x690ce11c2603a03405071ac, 0x4b0560e01001a02803871b4, 0xf01302000c00051ba, 0xf01402001000051bc, 0xf01802002000051bd, 0x278490a00e81802a03001881c8, 0xf01502601401851ce, 0xf01702601c01851d0, 0xf01702801c02051d2, 0xf01902802402051d4, 0xf01802a02002851d7, 0xf01902a02402851d8, 0x1442781b02803851da, 0x1681b0780b841dc, 0x1f03c06004041de, 0x1f03c06404841e1, 0x9e0541d01a02003861e7, 0x1702804002000051ed, 0x170290480240205206, 0x1702904a024028520b, 0x2f05c0a00404214, 0x2f05c0a40484217, 0x1f03306000c0005221, 0x1f0340600100005223, 0x1f0380600200005225, 0x561e03701801c0186232, 0xfa1d43701801c0106234, 0x1f03706601c0185239, 0x1f03706801c020523c, 0x1f039068024020523e, 0xe01a80d010018028623f, 0x561e03701801c0186247, 0x3f07c0dc0384249, 0x3f07c0e4048424f, 0x7a0042602e04c0680c01401c018a253, 0x270440800100005259, 0x27048080020000525b, 0x27045086014018526a, 0xea19c36050098110626c, 0xae1482502a024028626f, 0x2704808a0200285274, 0x4a8750b80f04277, 0x4f09c11c038427b, 0x3204c08810816024044038827e, 0x4f09c1240484281, 0x3585f0961a030054090100828a, 0x27843020030428c, 0xfa1743705209410815022034038a28d, 0x2d84f09608c0a83a034038828e, 0x1941286a0ac1501e02a04c0509295, 0x2f8410760b45e06e0d01201e02e04c000c297, 0x17c258680c8130240440340389299, 0x2ec3d8690b62e05b0600ac100929a, 0x2f0570a601c018529c, 0x1f42e85b0d41281d02a04406892a0, 0x2bc2786004000052a1, 0x278230a40c81501a02803882a3, 0x2f0580aa02002852a4, 0x2f0590aa02402852a5, 0x7c0dc0f01500e01402072a6, 0x5f0bc15c03842ab, 0x5f0bc16004042ae, 0x5f0bc16404842b1, 0x3884f07a1b81a02e0440600a00e00c008c2b9, 0x1b02a02c32dc, 0xae1182000600400062dd, 0x338470c81402604403405082e7, 0x7b0da1802304208003872fe, 0x2682d09c0a80700a0100188309, 0xce044350680980e81602a034050a316, 0xe21bc0883a0600a811014004000a31d, 0x3504c0941081602a044038832a, 0x9e1340a00e004000632f, 0x6f0d6150240400300387331, 0xb42e05408c108200220340389332, 0x144248560300185334, 0xb41281501a024028633f, 0x7a0b43702e0500800d00e014018a342, 0x3584f09611c0a80500613015022034038c343, 0xae13c25032054088634b, 0x1f43586e0a8120210400600b01201801c018d34f, 0xd83c05c0204352, 0xda19c2a0520840e81202201c018a36a, 0x16c2c84e01c0205389, 0x1342f04e034038538b, 0x7e0f81782b01a0300507390, 0x1a40880f0f01c85395, 0xea10c3c0760e41b0350680780c81502804c0600a01001c0012396, 0x1cc3786600c0005398, 0xd81a82604a08c1081501a028038a39d, 0x1bc3606a07c0e81501a028038939f, 0x8c0a85a0940e81501a01c01893a1, 0x1ec3484f05a0ac078010980e80d014024040d3a5, 0x5909c0e81701a01c02073b0, 0xca1982b04601401863b3, 0x6209c3a0720c408863bd, 0x7b0d616c2783d05a054058680c01582904c0900a81101a01c01933c1, 0xac0a80b0120e053d2, 0xc4178540a410853d3, 0x3387c0dc1a01702804803883d4, 0x2d85901000043d8]
private def patchWords7_1 : List Nat := [0x26c4308000c00053db, 0x1702003c04000053e1, 0xde1ac2d84f02a1e82504401c020a3f0, 0x1702303c04c01853f1, 0x1702403c05002053f6, 0x1702703c05c03853ff, 0x1702803c0600405402, 0x1702903c0640485405, 0x2581b0f01c83602e0280208408, 0x2f05c07c0f0440a, 0x1f03003c0400005410, 0x13c1d8110b81181e028024000941a, 0x1f03303c04c0185420, 0x570b40f01d0220340087423, 0x1f03403c0500205425, 0x1f03503c0540285429, 0x1f03703c05c038542f, 0x1f03903c0640485435, 0xc6a04c07814018028643b, 0x2704003c040000543f, 0x430d01881400e0100087440, 0x13c258540280005445, 0xf40a8090600a85449, 0x2704303c04c018544b, 0x2704503c0540285453, 0x5b09a0540385c0780b01501801c030b454, 0x2704803c0600405459, 0x1b8330600ac1182104001c018945a, 0x2704903c064048545c, 0x4f09c07c0f04461, 0x2f05003c0400005466, 0x2b03505c0a8118210400740a81101a01c030d46f, 0x64058740d01805470, 0x2f05503c0540285477, 0x2f05703c05c038547c, 0xf61dc3586601c018647d, 0x2f05803c060040547e, 0x3b02201c347f, 0xbb0ba16c2983c0640487480, 0x2f05903c0640485481, 0x5f0bc07c0f04486, 0x9a03c3906c0d41a0250420600b01501a028040e48c, 0x1f03005c080000548e, 0x370640740b8140240300188491, 0x3786b0c613c150220340388494, 0x6d0c6038349d, 0x2b84301c02044a0, 0x2704905c0a404854a2, 0x537a7006034a7, 0x6b0a81202001801c01074a9, 0x1c028010a81482604202803894ae, 0xb613c138150161702b0460800e81201a01c018e4b2, 0x2b84f02a024028760e01b02d042054068c4b3, 0xca1c83401402402064b5, 0x3384d01e1a83404a0840c01602a034050c4b9, 0x3f07c0bc17044be, 0x1012040f034bf, 0x2c8530940e81501a01401884c1, 0x6d0a81082001a01c01874c5, 0x3b0e41b03402e01c01874cd, 0x2f05007c0c000054ce, 0x690740c01502203001874d2, 0x3e06a0780c81802a01c01884da, 0xe619c2780b0f41b83504a034038a4dc, 0x2704805c0a004054e0, 0x2f05407c0d002054e2, 0x19c2d84d0d81a0300540800c016024030018d4e6, 0xd210c0488c0940b015028030038a4ec, 0x733e6801034ef, 0x11c158110161e82401a02801894f6, 0xb41581107803854fe, 0x1a82702a01c44ff, 0x2f05507c0d40285501, 0x4920442506, 0x635c6c0003512, 0x3d0b41502102e0540680c00e010018b514, 0x1ec1d80f0e41b0140200300189516, 0x5f0bc0fc1f04517, 0x9c0b80f03521, 0x3384b02203c3404c0340508528, 0xbc0f80f03532, 0x2784b0740c01201a0280388539, 0xda0ac2e04e0980f00d012020030a541, 0x3b072150240400200287544, 0x940282a04c0285545, 0xea0ac3703c070038654a, 0x1b02a0243561, 0xe6e0642565, 0x6f0a213c3a04c028000756a, 0xe61c42680f0d81a83404a0840e81602a034050e56e, 0xbc1681b0f81b0350640c00a89571, 0x2d86a0981281e03a0600a81101a01c018c57d, 0x5b09a19830056084100757f, 0x1bc278760d8158280400680c815022034038d581, 0x5b09e1340a84a0901001d0240440680c00e00c010f590, 0x47a8f8259f, 0x1ec3686a01401855ae, 0x321702904a09004865b6, 0x3a86501401845b7, 0xda1341184e03403865b8, 0x134330600ac150240420740c81802c0540880d01801c01915bd, 0x770561b83503a02402875c0, 0x2c85502002845c1, 0x710b613c1e8150d41a0250480800e8150220340600700800c01135c3, 0x6a0b41281e03a0600a81101a01c018b5c4, 0x510b81281e02a01c01875c5, 0x5c0940f01802a01c01875c6, 0x550d81382604a0440680800e014018b5c8, 0xea1f03501001401865c9, 0x2b4538bc02404055ca, 0x1c83502002845cc, 0xe41a83c02002855cd, 0x6d05e0b41a01a01c02875ce, 0x4686d0b80f045cf, 0x1d84c0901101502401401885d0, 0x6d0cc1801302204003875d1, 0x1ac348450941180d01001401895d2, 0x9c1f03c02404055d3, 0x13c0a8030021b03504c0901181100e014018d5d4, 0xb61a82704c0940f01702a01c018a5d5]
private def patchWords7_2 : List Nat := [0x6d0d41682501a01401875d6, 0x358390561a00c01001401885d9, 0x1702d03c07406855da, 0xec088740e41b03402e03405095dc, 0x3d8670d81602b04c02402085dd, 0x2d8590e81a03004802002885de, 0x1fc3786d04e130250480540680c014020038d5e6, 0xae13c2284a02402865e8, 0x1d83202402045e9, 0xd41386c0d01901902c03004895ed, 0x1dc3986b07a1a01d03401c02095f0, 0x138740d40a80d01402002885f2, 0x6d05a1801101a02803875f3, 0x6d05e0b41381a01c02875f4, 0x8d0f61b43701a02803875f5, 0x6c0bc1602b04e098118150260440680800e014018f5f7, 0x258230121b03503c05c0a81401801c018c5f8, 0xc01501a02002855f9, 0xec1682a01401855fb, 0x3a86d01c01845fc, 0x4b0761b03504c0900a80a00a010018b5fd, 0x5709c0f01d02e03403875fe, 0x328740d41582a01402402885ff, 0x1782701a0300385600, 0x7b0ec1a8330180140187601, 0x1ec3686e01c0185602, 0x398710ca18c2c8680b8150270480800e80d0180280390603, 0x340600680a0120200140188605, 0x1f8390180280485606, 0xd21a81c0240440680c010014018a607, 0x9c1e02e01c0205609, 0xae04c038780e41b02602a01c028a60a, 0xf61dc3186801c020660b, 0x1943e072024028560d, 0xbe1542684a014018660e, 0x550a20ac22038020028760f, 0x6b0f01b82a04e05c0a812014020028b610, 0x1702700e0100185611, 0x4d05a0441500e0140207612, 0x4d0860383613, 0x2683d05a1502003a01c0188614, 0x2301c0203617, 0x5c0941182102a04c0287618, 0xb43e0720d41082002a0400289619, 0x358610f8038461b, 0x7c0d0170270480800d019022020028b61c, 0x2603c0381a028028661d, 0x390680680c81602801c018861e, 0x1481b078080461f, 0x5a08c0a81301a0140187620, 0x136248450120180286622, 0x3786d0461381701a01c0308624, 0x3e86b0880f0150240140108625, 0x378610d41482604a0340388629, 0x1ac30809034038562a, 0x9810006004000562b, 0x3b07c048362e, 0x1d82a024028462f, 0x5f0b40a80d0120140107630, 0xf81e0310380300086632, 0x1540d8780e41c03606a0d01909634, 0x1ac2d8150981282403c0740d01802a04c0881001a01c0191635, 0xa40d9020780805636, 0x2a8780e41b02703a05c0900700800c000c637, 0x3781b0f01c83606a0ac1281a02e028020c638, 0x1785c0940f01d01a00c0008639, 0x760c4168780e40600a012004000a63a, 0x5c0b41282103a054068763b, 0x7d0e616c2682701e024038760d81a83405c0940e81602a034051363c, 0x6b03602426048088038763d, 0x6d0361a83105c09c038763e, 0x3281b0f81b0350320580a8863f, 0x1782d0360244640, 0x1dc3187c01c0205641, 0x328250360243e06c0d40a88643, 0x15c2584c0880e8140240440389644, 0x1dc378600740c0150220100009645, 0x1702603c0580305646, 0x6f0c61a82804c0940387649, 0x1345d06c0b80f01702c0540680800e018010d64a, 0x5b0ae1181902a01c018764c, 0x460e80d00e00c010664d, 0xce1340886a0d00b01501a028038a64f, 0x1ec3306000c0005651, 0x760442e04e08c0386652, 0xd2164248430220143305608c0e81701a028038e653, 0xa211c168110a412013014024038a654, 0x1100a00c3404c0740a01001a01c020b655, 0x542c04a08c0a00c00e0100189656, 0x5709211c3d0700d41287657, 0x2ec2d8470560442401a0280189658, 0x11c1587a0900e80d0140200189659, 0xf61a42384c0900e81401a00c000a65a, 0xc4088090740981101a028018965c, 0x1702203c0480105660, 0x8fc0c81101e0685664, 0x2e84d01e1b83404a0840e81501a028000c668, 0x5604c078070f01d8330620981201d01a030050e669, 0xaf0fa13c2683f0a00800d01001c030b66b, 0xaf0fa13c2283b0560243b0740a00d00d01001c030f66e, 0x7d0da1d02d0540840387672, 0xa85c0a41281e02a0340388675, 0x3f0a4130250420640a87684, 0xe61342083b01e1b0350680941081602a034050e685, 0x330d81a03204a08c1081602a034038b688, 0xee1bc3a0540a41086689, 0x620a4250460840a8668f, 0x15a1f43986509a0c40786a0b41281501a030050e690, 0xb615c2903c0640a06692, 0x2d04a0440782804c0007699, 0x5a04c3d0640b41101e026034000a69c, 0x4b0861682801a020000769d, 0xcc3d0640c408856a6, 0xd85c08c10046b4, 0x1ec2a84f0461a82e02a03403896b5, 0x330b8140250460780a876ba, 0x1581509c03846c5, 0x1ec3584f0561b80d01001c02896ce, 0x1ac3080103403856cf, 0x6a0b42e04608008066d3]
private def patchWords7_3 : List Nat := [0xf61f03706a05c0a01200e014018a6d4, 0x3e87b0ba16c46d6, 0x7d0f61402501a02002876e9]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1 ++ patchWords7_2 ++ patchWords7_3
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x54100c, 0x2e85704e1682a042074088800d, 0x2d04e0941081d02a034038800e, 0x2780f0021582302a0340480800c014018c010, 0x1ec3985b0621a83305608c0a811012018028d013, 0xb21542783c0540286018, 0x1f43683a0680885019, 0x10d01903004a08c1081d02a0500880d018020038f01a, 0xd601c2b02a030038601d, 0x6b0b60ec2b04e0940a80d018020038b01e, 0x3786c0680c8150220200308032, 0xb6124340560941181d02a0500680c01201c020e034, 0xc4158230400740c81101a024008a059, 0x11e1bc3404c0941201602a050060a05b, 0xd60c4078010ac150240400740b812018020018e063, 0xc417854084100150120180289091, 0xa42804c0941182102a0340389092, 0xf61ac330600ac1182003c05c0a0a093, 0xb61042101802400860b4, 0x3585b0461382504605406809010018028c0b8, 0x11c168270460640b01401a01c018a0c2, 0x1fc3880f0021b83504e08c0b81301a020028d0c6, 0x114208070941081d02a03000890c9, 0x26c3d82b0ec1582604a01802890ca, 0x4f08e03c0082a0340480800c014018b0cb, 0x1361ec3404c0941201602a050060a0ce, 0x3585d0d01582402e05009080d1, 0x1041d82700e1902704c08810816022030038d0d2, 0x6d0c01182104003403870d4, 0x761b83605a09c1181601a01c018a0d5, 0xb61040384203000860f5, 0x1ec358330d01582a0520900e090f8, 0x1e83a0640880d0180240088102, 0x2282b0460800a80d0120180289106, 0x7d0da1901d024044038711d, 0x1bc1882f0c00a8090100180289131, 0xb614c2701801c0186139, 0xca14c278470f41d0330620c01281a0320540a01101a01c019213a, 0xb01380c00e00c0106149, 0x1bc35860020000514e, 0x1ac2c83105e1502402a0340600900c014018d16c, 0xf0021a82f05a0ac1382604605406809010018028f16d, 0xb41301d02c0340306170, 0x1ec398470780e81301a0300189173, 0x15c2782a0240285174, 0xd61040385609c13025046054060a175, 0x9e10409010018028617a, 0xda03c340600b41281d02a034020a181, 0x5b0961241c0260440407182, 0x1f4368600040005183, 0xae1141580f00208061a0, 0x1dc3286a02402851a2, 0xd601c2b04e0981282302a030040a1a4, 0x820a4250460840e815022034038a1a6, 0x1cc3384f0161b83504a03403891ad, 0x78010e41a81502202402881b0, 0x2a8450760940384a08c06081b2, 0xaa1582601802003061be, 0x1ec3780f0d40680901001802891c9, 0x5b0ae12c1902402401071cb, 0x13c078010d41181501a02402891d8, 0x410941081d03205408871e7, 0x16c2704c0640b01401801c01891fa, 0x7f0bc1682b04c0780c81601a024030b207, 0x78680c01682b04a0800e81501a024020c21f, 0x1f83705e0b41581e02e0500689229, 0x15c2704a0840e81902a0340389232, 0x16c2684a0140185234, 0x194370680c00f01a02e0500809237, 0x1b82d0540901001d02e0500900d018014018d240, 0x5b0921042b018024008724a, 0xde0c41780f0020a809010018028a25f, 0x3706c0d01902c05209c1302504808c0a80d0100040010260, 0x4901e1a0300560981282003a0540680c012010008f269, 0x660c42704601c018626a, 0xec138680c81800d018024030926b, 0x961682701a01c0106271, 0x5f0ba164228430820d41784c0940a8b274, 0x3a85908a104178680ac1302504808c0f01902a0500680c0120200314283, 0x1b83606809c13024028004000928a, 0x570941081d032054088728e, 0x8a04403852090048629d, 0x7d0ee0a81101a01c010730d, 0xb61341580f002040630f, 0x5b0d41382303c05c0a80d012020028b324, 0x2d85709c0f01401a01c0108332, 0x1e1a82904e0981181902e05006809010018028e33e, 0xfc1282e01c0185342, 0x4109c1100d01801c010734d, 0xae14c2701a01c010634f, 0x2b83b09c1281501a01c0108354, 0x4f0920941d0320540880d01801c018b3ae, 0x3b85c09c0a81101a01c01083c1, 0x1d8350a01302502a01c01883d9, 0x960042d04e0980e81501a01c028a3e4, 0xec0386a0b41582704a08c108200320580a81101a02003913e9, 0xd61e83701a01c010644b, 0x1185c09c0384454, 0xd21b83503a0540880d01801c018a471, 0x3686e0d40e81502201c0188490, 0x6d0f40e81a02201c01874d1]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0xd60a82010, 0x86e09c0a84013, 0x8680ac1382503a0540388018, 0x3704c0941201d02c0540a01101a030038c019, 0xba16c2a8740b01581e03a068068a01a, 0xda11821040034038601d, 0x2e84d09c1281d02a034038801e, 0x15c2f04e0340385020, 0x1242704c0940a81101a0300389033, 0x21a02b04e0980e815022030038a034, 0x1bc228680cc1582604a0900e815022034038d059, 0xf60bc3e068010000605a, 0x258490ac0604063, 0x8c3706809c120507c, 0xae12c370680c8138607d, 0xca12c008660ac1382603a0680a813022030038e07e, 0x2e85b0940c81602a00c0008092, 0x1780f0ac1402604a074068809c, 0xca0bc168680c00f015028034038a0a2, 0x3483b04e0143704e0981202201a030038c0a6, 0x338650761a040a7, 0xad09a1f03704e07803870a8, 0x338650dc03840b8, 0xb21b82b04e08c0d01902a01c018a0b9, 0xba1642001a00400060bb, 0xca15c0886e0d01381d02a034038a0be, 0x178050021b82604a0901181d02a020038c0c0, 0x640485c0a012850c2, 0x270981202203a03404070c3, 0xec0c83205404850cb, 0x7d0f60640485009406870ce, 0x17c258680c818050d2, 0x821380d01801c01060d3, 0x4907e0a4250420740a870d4, 0x3684706a1982604a09011015022034038c0d5, 0x16c2b04a0640b01501a00c00090d6, 0x15612c3b0740ac0d060d7, 0x7b0221b8340560a01300700800c000b0e7, 0x2b05408000040f4, 0x2f8590921702503a05406880f8, 0x3d05e0043505809c1302203a030038b0fc, 0x1682a03a0680685106, 0x650dc158270480880e80d01801c018b10e, 0x15c3e06e0cc1381d02a04c038911b, 0x570960ec3e06e0cc1382602a034038b12d, 0xab0f612c2486e0d41982b04e0981181a01a020028f131, 0x2d8570760c8413d, 0x3284b05e1581e02a020028813f, 0xd212c3304c08c0e815022034040a141, 0x570021a82704c0901101d02201c020b143, 0x740a80d03147, 0x942e0520940a8514e, 0x6509611c1782d0e81a02402a050068b157, 0x2681b0ac018415f, 0x2782904e1302502a0340388161, 0x1a42382f02201c0086609c1302203a054038d16c, 0x12c3c0760dc1983005609c118916d, 0x1242704a0740a80d01801c0189175, 0x9e03c0085c0940406180, 0x1a4088090dc0e8150220340389184, 0x780dc198320580ac138718b, 0x32024030010418e, 0x3c008520981285191, 0x7b0760bc3402c00c0007194, 0x2f05a0a8068419e, 0x1f43684b0021d03506809c13024040030038d1a4, 0x2b82d08c1001e02203403881a6, 0x5e0ac15031b0, 0x84c05c0980d01801c01881b2, 0xd01102000400051b8, 0xd01402001000051bb, 0x1502404001000051c2, 0xd01902202400851c4, 0xe81a02203400851c6, 0x1bc3b06002000051c8, 0x3484d0dc1a82b04a03403881d1, 0xd01902802402051d3, 0x1502103404400851d5, 0x690760143704e0880a80d01801c018b1d7, 0x1f03406404841df, 0x1682a04203400851e0, 0x1f03a06806841e2, 0x1502104000400051e4, 0x1502904202400851e5, 0x1e83a05a0a806851ea, 0x1e83a06203400851ee, 0x3b0740c000041f5, 0x1d03003404000051f7, 0x150290480240205205, 0x7e0ec1d03208, 0x3f07407c0d0420a, 0x2f0540a40484215, 0x3b0740ac1504218, 0x1d0340540900205219, 0x1d031060004000521d, 0x1d031034044008521f, 0x1d0340600100005222, 0x1d0390340640485226, 0x1d039062024008522d, 0xb40e80d0322f, 0x4b0940ac150423a, 0x1d039068024020523d, 0x5f0961a032060030040724b, 0x5b0b4140000424e, 0x5b0b40ec1d04250, 0x3f07a0e80684251, 0x258410ac0604253, 0x2d0590a80240205258, 0x2d0540a00100005259, 0x2d0540740d0020525c, 0x735e6c068325f, 0x2785e0ac0404261, 0x2684a05a0a80685262, 0x2684a03a0680685269, 0x1e83a03a068068526b, 0x940a80d0326e, 0xc81101e068426f, 0x150200340400005272, 0x4f09407c0d04273, 0x250400340400005275]
private def patchWords9_1 : List Nat := [0x2e85a07a0e8068527e, 0x11e1dc3a86f0ac150627f, 0x1d0340340500205280, 0x150240340500205281, 0x2d0510a00040005282, 0x2e85a0a20340085286, 0x2d0510740c40085287, 0x5f0b407c0d0428b, 0x5f0b4164048428d, 0xbe16c2d0328f, 0x5f0ba1680684294, 0x6f0da1a825046084068729a, 0x15c2283b0940a8529b, 0xd6194229f, 0x9211c2b04e0940e81501a030008a2a2, 0x7a1e03606403400862a5, 0x13c2b04002000052a6, 0xd61b02c04c09011062af, 0xda13c258230a813021024034040a2b0, 0x9c1f03a03404052b2, 0x2e8590bc06842b3, 0x2d04e06832b7, 0x13c2484703404052bd, 0x12180f00291842dc, 0x9e03c0084c09404062e1, 0x4f04603c0086c04804072e7, 0x2f0a01302503a03400872ee, 0xbd0ba16c2a83a06806872f3, 0x3e06e0c0148260480780b81301a020000c2fe, 0x3e8650ac1504304, 0x13c2f05a0340405305, 0x3685b08e0e81301a00c0008309, 0x6d0ce068330a, 0x670ca048330c, 0x1c433834064048530e, 0x388670ca1d03503c0640a88311, 0x710de194250460840487317, 0x3886f0ca1a8150260440488319, 0x1f43c83a068068531c, 0x760e81802a048084100731f, 0x2bc2e85509e0ac3a04c0580909321, 0x4686d0a80d04328, 0x4786f0a80d0432a, 0xda1a83404a08c1081e02e050068a32c, 0xde1d82b0540a0040632e, 0x1ac1584e0340385330, 0x2382b09c1204331, 0x1586c0d01382604a018028833f, 0x270a0130240440740687343, 0x1742c83a0680685346, 0x4708a158334d, 0x7e09c260480880686351, 0x1a43606a0a01302502a0440689355, 0x19c2c05409c128230340540989356, 0x1a43604c0940a81101a0300409358, 0x690ce1b02804c088048735a, 0x1a4338650f40685361, 0x961142362, 0x2784b0920684364, 0x4708a0483384, 0x23c3e86f0ca1a82b04a08c10820022040048d385, 0xde18c2b0540a00406386, 0x270a4130240320340407387, 0x1c43184705a1981301801c018938c, 0x270e81a81501a020028738d, 0x7b0e81a02b0540a41207391, 0x144238480240205393, 0xda0b430022034038639e, 0x3785b0ec1d03405409010083a0, 0x2d0a81382301a01c01873a1, 0x3504e1302404405006873a4, 0x11a1ec3686e03403863a8, 0x1742f05603406053aa, 0x1482703404043ab, 0x258490a806843ac, 0xca0b4350660b41582a03a054068a3ae, 0xca1542386a0cc0f01a02a04c018a3b1, 0x650e81a82b05402402873b4, 0x3386c0d01502604808802083b8, 0x4a05a0ac1501e03203404883b9, 0x5a0760e81a01d02a04402083bc, 0x6d0780b81302204006873c0, 0x3f07203004843c1, 0x3487e0e806843c6, 0x3f07403404843c9, 0x3d8690d41582504607404083ce, 0x670ca1d833d2, 0x1943906802402053df, 0xbe16c2a86c0b0158230400740881001a030030e3e0, 0x4d08e06833e6, 0x4f09a1281502604406873ea, 0xf61a42986c0d41302502a044068a3ee, 0x9e08c3606a0940b81602a050038a3ef, 0x3787e0f404043f0, 0x9e12c2402804808063f4, 0x2c85e0b404043f5, 0x2c84b05600043f7, 0x1642582b0ac08053f8, 0x11621423f9]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x20a82003, 0x5109e0383009, 0x2b43e8730ca1341880f0d41682502a034060d00c, 0x54038200e, 0x48560980a84012, 0x5f09e124350660c40687013, 0x730da18c2e85b0a603c3705609c040b018, 0x3684d0340384019, 0x13c1185609812815026030040901b, 0x8c2b04e09812815026030040901d, 0x4f096000301e, 0x1b42b8270461301e02a030040901f, 0xec1682600c0005020, 0xde0c81602a0440406033, 0x5709a108200060040007034, 0x630ae12c1e8090f81b03402a044040b03e, 0x8c0981282202c0540907059, 0x15617c2a84b034048605a, 0x484c054098405b, 0x9c1185609c1302502a0300409062, 0x10c0386e0ac1382604a08c0b015022030040d064, 0xda08c3703a034038607e, 0x1d820010000408f, 0x36857046128150260300408091, 0x2d04c0940e81602a0440188092, 0x45030010309a, 0x13c2b04c0740a813022030040909c, 0x2b8270981281e02a04406080a2, 0x2186e0ac1382604a0640b015022030018c0a6, 0x2343685a07406850a8, 0x3b06c0c01602b04c02000080b5, 0x1ec3084b0120a850b6, 0x1541186c0b01582704c0901102002a04c040d0b7, 0x1c43b06000c00050b9, 0xf61b0300580ac1301d02a044020a0bc, 0x11c1686e0ac1382604a0740c815022030040d0be, 0x13c138230ac1302502a03004090c0, 0x1ec0886600c00050c4, 0x1f43a85809811050c7, 0x1081501800800850c8, 0xb61582604a0780b015028030018a0c9, 0x2b84c0940a81302203004080cb, 0x13c1386e0ac1301502203004090cc, 0x2e85704e1302503c05408880d2, 0x1d82d01000040d4, 0x1bc3682a04c08850d5, 0xde11c2b04e09812815026044040a0d7, 0x1b42b8270980f01502203004090d8, 0x3905a0e81502202000870d9, 0xac138250460780e81c02e054098a0db, 0x6d09208c2502a03004070df, 0x1b43405c09c1201d02a04c08890e7, 0x2b8230981281502603004080ed, 0x1b43f03e0780d050ef, 0xda0f01d02a04c08860f0, 0x278270221301d02a04401880f7, 0x670761302404403404070fb, 0x761982b0500941181e02e0580a81401800c008e0fc, 0x1b41e02a04c08850fd, 0x19c2386c0981202203a03404890fe, 0x57092128150260440407101, 0x2942f85508a0485103, 0x1b41182a04c0085108, 0x570941181e02a04c0887109, 0x121301e02a044060610d, 0xce1942b83c054088610e, 0xf60943e03c0540986110, 0x15c1386c0980f0150220300409115, 0x1bc3186c0200305116, 0x640484c0780a85117, 0x6370fa1941d034034030711b, 0x690c011821040034040711e, 0xb611c158480340386130, 0x9e0ac320420340386134, 0x9e1341586a0340386154, 0x3d86908e0ac0c848074068815e, 0xfa1ec318550021a82b04c0880f01d024044038e175, 0x2e0540780d0419d, 0x1742282d03001051a5, 0xde18c360560a013061a7, 0x13c2684b03403851a8, 0x1442783c03403851aa, 0x2784d03403841af, 0x1642b04002000051b1, 0x960ac1c02003403861b4, 0x3d86105e00041b9, 0x15a17c2d85509a06861ca, 0x6704e1a01602803403871d6, 0x2884f03603841da, 0x5a118210400340386254, 0x3486704e0b01401a01c0208255, 0x258560a80004257, 0x1e8340340084268, 0xfa1e42b0540340086270, 0x17c208b61680005278, 0x3504c0941181602a04c0688290, 0xa2134208560340606291, 0xba1642485a0340086296, 0x7b0c21a82101801c0007314, 0x19c0886a0d01301d02c0540689316, 0x1c4378110740c015022004000931d, 0x1e82d0340084322, 0x7d0ce1943323, 0x13c2680e004000532f, 0x378610b60442604a0240388388, 0x3d86909e0b41580f0021301d01a024040c3a5, 0x4b0dc1a03205609000073ca, 0x7b0c212c3502a03000073dd, 0x2f05603004043fa, 0x268410a806843fb, 0x348290d40404403, 0x2985e0a80684407, 0x4b0361e03906c05c0207408, 0xfe1943e05c094118640c, 0xd8540841001e02e050038840d, 0x13c2582b034038540f, 0x2784b07e0ac4411, 0xae12c360680c81306417, 0x360102418, 0x25849030040441c]
private def patchWords10_1 : List Nat := [0x1502703405c038541d, 0x12c2485a0340385426, 0x7d0f61cc078760e80607427, 0x750ce1d81802c048068742a, 0x7b0c20ec35042030000742b, 0x368760e80004433, 0x1ec3b0740a41302501a01c0009434, 0x1ec358610560643c06e0340389436, 0x6f0361e03906c0d41582503405c020b437, 0x1d43285c0941185438, 0x3606a0cc13025046054068843e, 0x3e8680ac150250460840b816028048068c443, 0x1f43a0600040005444, 0x2d08c108200220340387446, 0xce1d03001a0100006447, 0x1b41682b0340385449, 0x3d86109e03c35042074000844a, 0x1241482a030040544b, 0x670f41682a050034040744d, 0x4f0e41b0350560200007451, 0x1a42382b034038545a, 0x1782d0040004460, 0xec1882d0f01c80c0120040009465, 0x4f0861c83606a0200007467, 0x1a42c849086044028660ac1181d02e034038d46d, 0x5d85b08e0ac08848034018846f, 0x2382b02202c3d0480340188474, 0x2382b0f41201d01a0200188475, 0x4c078070340285476, 0xac0980f00e1e03b0660c41302403a034060d477, 0xde14427874098000647d, 0x1d8110e81c83606805c0688482, 0x67096044078680980687488, 0x6709a03c350680941081802c054068b48b, 0x134078720d81a83404a0840c01602a034040d48c, 0xfa1cc2d84d04e03c048070ec1b0350680b81281d02c0540692494, 0x1cc3884d01e1b0350680941081d02c054068d496, 0x1cc2684107603c3606a0d01282102c054068d499]
private def patchWords10 : List Nat := patchWords10_0 ++ patchWords10_1
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x1301001, 0xa81003, 0xb61a02503a0340386009, 0x94100c, 0xa4100d, 0xbc100e, 0x2503a0340404010, 0x387c0d01702503a0340088011, 0x1a42501a0200385012, 0x278400040004013, 0x2d03a0340384016, 0x174018010ec1983005a0740689018, 0xb604407801094068601a, 0x2743e8490760440787a094068901b, 0x2e81a0040004024, 0x3286a0cc1702b04a08c0188025, 0x6d0d0128230420780687027, 0xc21a82d04a034028602b, 0x1ccc2e03c034010502c, 0x690b0128230420340407030, 0x2585a0740004032, 0xec3e0680780805037, 0x6b0d20e03038, 0x1ec348580ac1185039, 0x3d8680840f01001801c000803a, 0x39010000303f, 0x761f03403c0200006040, 0x1ec3481100c0005045, 0x358200300384055, 0xd61a02062, 0x6370fa1942d0540340307066, 0x3e86d034008407c]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 11)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 768 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

private def tree12 : Clauses := applyPatch tree11 patch11
private def patchWords12_0 : List Nat := [0x0]
private def patchWords12 : List Nat := patchWords12_0
private def patch12 : Patch := patchWords12.map (unpackEntry 12 11)
private def chunkGoal12 : Prop :=
  ∀ (v : Nat → Bool), tree12.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch12, CheckpointKernel.validCl v e.2

private def chunkCheck12 (trace : List Nat) : Bool :=
  checkChunk 12 4095 92 44 tree12
    (CheckpointKernel.BitStream.mk 0 0 trace) patch12

theorem chunkSound12 {trace} (h : chunkCheck12 trace = true) : chunkGoal12 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (checked12 : chunkGoal12) (hv : ∀ c ∈ makeRecipeCore 32625152 0 ps33 [(11, false), (27, true)] 1627 c33_n12_28input, CheckpointKernel.validCl v c) : False := by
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
  have hp11 := checked11 v h11
  have h12 : tree12.All (CheckpointKernel.validCl v) := applyPatch_all patch11 tree11 h11 hp11
  exact empty_clause (checked12 v h12 (0,0,0) (by decide +kernel))

end CheckpointCase_c33_n12_28

private theorem c33_n12_28 (h0 : CheckpointCase_c33_n12_28.chunkGoal0) (h1 : CheckpointCase_c33_n12_28.chunkGoal1) (h2 : CheckpointCase_c33_n12_28.chunkGoal2) (h3 : CheckpointCase_c33_n12_28.chunkGoal3) (h4 : CheckpointCase_c33_n12_28.chunkGoal4) (h5 : CheckpointCase_c33_n12_28.chunkGoal5) (h6 : CheckpointCase_c33_n12_28.chunkGoal6) (h7 : CheckpointCase_c33_n12_28.chunkGoal7) (h8 : CheckpointCase_c33_n12_28.chunkGoal8) (h9 : CheckpointCase_c33_n12_28.chunkGoal9) (h10 : CheckpointCase_c33_n12_28.chunkGoal10) (h11 : CheckpointCase_c33_n12_28.chunkGoal11) (h12 : CheckpointCase_c33_n12_28.chunkGoal12) : ReplayGoal 32625152 0 [(11, false), (27, true)] :=
  recipe_sound (pairPermsOK (ps := ps33) permsOK33) (by decide)
    (fun v => CheckpointCase_c33_n12_28.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop := CheckpointCase_c33_n12_28.chunkGoal0 ∧ CheckpointCase_c33_n12_28.chunkGoal1 ∧ CheckpointCase_c33_n12_28.chunkGoal2 ∧ CheckpointCase_c33_n12_28.chunkGoal3 ∧ True
def H2 : Prop := CheckpointCase_c33_n12_28.chunkGoal4 ∧ CheckpointCase_c33_n12_28.chunkGoal5 ∧ CheckpointCase_c33_n12_28.chunkGoal6 ∧ True
def H3 : Prop := CheckpointCase_c33_n12_28.chunkGoal7 ∧ CheckpointCase_c33_n12_28.chunkGoal8 ∧ CheckpointCase_c33_n12_28.chunkGoal9 ∧ True
def H4 : Prop := CheckpointCase_c33_n12_28.chunkGoal10 ∧ CheckpointCase_c33_n12_28.chunkGoal11 ∧ CheckpointCase_c33_n12_28.chunkGoal12 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c33_n12_28 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
