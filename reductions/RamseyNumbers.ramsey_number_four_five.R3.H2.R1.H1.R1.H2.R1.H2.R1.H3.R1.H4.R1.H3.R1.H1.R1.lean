import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps119 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 2, 1, 3, 5, 4, 6, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK119 : ps119.all (permOK (FixedA 146844416)) = true := by decide +kernel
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

private def c119_12input : List Nat := [0x610001031000202a000402c00084420010142002104400404180082808010111002020a004021400814040104208020141004402200820440102088022005004008a008800c01040180201030040821008024201100240210048040045008280101030020220104040410808, 0x42802028080408410080282010804402020880420050084006010200c02008180414008080841010028202100840404108080121010801202080240400848084005010008a020c0020414004081400810180102100820408104080820810802102080420402084081500008, 0x801404100180801030100141020800a040c00208140041040208208021040a800040a800083080010450002046000406200080a400100a800200b000400e000811200104420020142004104400801880108030020806004020c00814040100888020091004200a0080414010, 0x8042100208420009084040090804012100042420200284000450806001100a002200a004400c008808041100408220041044040108804021100104220052002002c004080300810042101500010118002014800400b000811080100188020048804100500801410104022020, 0x1480100150020016004001c00802240100884020028404020880800310101006020100c0400418080280810011102001220404014080082810008502005010401082080050410100882008110400822080801410002282020030401006080040c100a0042004208400141080, 0x801420002284020030801006100040c200a00440042088001411008042200208440009088040091004012200042440200288000451006001200a002400a004800c0090080412004082400410480401090040212001042401500040150008061001008a002008c00400c40080, 0x40214001042801500080150010061002008a004008c00800c401001480200150040016008001c01002240200884040028408020881000310201006040100c0800418100280820011104001220804014100082820008504005010801082100050420100884008110800822100, 0x888400091080020a100021420014044004208800141100402220020444002088802005100008a200800c400401880010310028012000282401008480041090040092004012400042480200290000452006001400a002800a005000c00a00804140040828004105004010a00, 0x40128000425002002a0000454006001800a003000a006000c00c00804180040830004106004010c0040218001043001500100150020061004008a008006201000a402000a804000b008000e010011202004420400142080104410001882008030400806080020c1001404200, 0x2240800884100028420020884000310801006100100c2000418400280880011110001222004014400082880008510005012001082400050480100890008112000822400801480002290020032001006400040c800a005000420a00014140080428002085000090a004009400, 0x81041002208202021040204208800441040088204011040202208010441000888200051040006208800241020048200809040041208004241000248200029044000a0808014100082821500200150040061008008a010008c02000c404001480800150100016020001c0400, 0x4042200208440011088000a110000c2210004441000888080111002022200104440004888000511080012208002440800488080091000412200042440a001040c002080a0041042008201401040180208088041009008200601041020208024041010408201081044008208, 0x440022028004408800880500110410022042004401400880180110108022009004400a008800c0110804022040804404100880120110802022080404401080884008110401022004204400440880018110800822040104401020880044110002822100084408010880802110, 0x820820084104200420820084100210820006104200220810044100408820011104000a208400241010048200809040041208002241000148200019042000a08080141002028200105040002a084000c10200182020030402006080020c100021820c0004414000880c00110, 0x8004140200828010105040010a00202141000228100045010008a0100114010022800104503000410500082030010411002080a00410220082014010410402081080410050082006010404202080240410028082003010420102081020410104082004810420082082010410, 0x5008400601080060210402042080208408041082004210010842080088400811082001210020242080028408005080080a104000c202001840100308001061022000a0220014082002800c005002400a00280141008028009005040100a00420141002028008405040040a0, 0x804028020805020080a04008140800828008085020004a020009400801280440030014006001800c00480180050030201006040100c08010181001030080206000140c08004180008830200086040008c0100118000823018002102200420140084044010802802102080420, 0x808c00081180002230040026002004c00200980010130000826000044c00002980000330040016004002c002005800080b0000416000042c000025800002b004000e004001c0040038004007000400e000041c0000438014000a022001400a0028042005000a00a000c0140, 0x6000c00a001800a003000c006004400c00280180088030005006004100c00420180014030001806001080c00110180012030001406000180c01008180081030008206000240c01004180100830004106000420c01002180100430004086000210c00022180000c3004004600, 0x40c0032604006448800c889001920a003202c006403800c9808019241003208a006508200c89040191108032809006405200c880c0190058032840806502100c811201900a4032480406480880c809101900260320c0206402440c81048190109032040a06402140c8003819, 0xe009200b0124089024830084902090920032124081424e100029920005224400a444801480b002900e005284100a501201480a4029101805200b00a50810148300829020905202120a40064148102829b000033480006708000cc9000198600033220006702000cd040019, 0x209011208a0224034044a1040891208112221022501204480a4089101811200b0225081044a0420890224112014822490084490110890122112004c224180444820888900911120412224042444800c8890205112010a224100c4480818890007113240012618002480b0049, 0xa42124804424808884809110900262120c02424104484804890902092120212424006484810290900852120806424040c84d800089a4001138400226480044c30008991001138100226820044a060089302011224402244480449050089016011201c0224c040449208089, 0x858120807024040e04d800109a4002138400426480084c30010991002138100426820084a060109302021224404244480849050109016021201c0424c040849208109209021208a0425082084890410911082128090424052084880c109005821284084250210848112109, 0x1220812224102482820480b040900e081260210249042049048409045081201a1025082204890440911088128091024052204880c40900588128409025021204811240900a48124805024808a04809140900268120c030241046048048c09020981202130240066048102c09, 0x581229008245021048811209100a41224804244300848848109120221220244244201848801309104111220122244042448800c89100851220806244040c488003891005806200320c6c00204d200409c2008132401026180204c880409c08081341010250302049810409, 0xd042200b0845081108840321100264220822844006508d800091c8001234800246300048c88009189001234100245210048862009109401228180244c080489050091016012201c0244c040489208091209012208a0244034048a10409111081228090244052048880c091, 0x209088200b1104900a20840344100268820123105210120a40224100584439000485210090980812120902428090485201090811212100a4242480448430089084811210806242004c484180490804892104032420206484001c90d800211890042212808449041089048211, 0x120830222106050120c080a4181101830200b06052010c0a102181408430204486040290c092011810c0230212046048088c080911810806302004c6041804c08208981009130204126040424c0800c9810205302010a604100cc08081981000730348011068202209808441, 0x19502040aa040215408201a810103502000ea06c000c0e400181a40030318006064800c0c300181910030312006070200c0d040181484030218806042500c0a060181302030224406044480c09050181016030201c0604c040c09208181209030208a06040340c0a104181, 0x11205024140a04058140807028130105024820a04824140822828100d05028410a04482140888428140485020290a04406140802c28148045028408a05021140811228100a45021804a0424094090112810122502100ca040099408300a8104115020122a040825408084a81, 0xc029021205204808a4080914810806902004d2041806408208c8100919020413204042640800cc810205902010b204100e408081c8100079036000a07200140d2002818c005032400a06180140c88028189005034100a05210140862028109405028180a04c081408910281, 0x86009032201206240240e040481a080902908120431024084a048140c090224412044482409050481016090201c1204c042409208481209090208a1204034240a1044811208902221120501224080a4481101890200b1205201240a102481408490204492040292409201481, 0x40486020290c04406180802c30148046028408c05021180811230100a46024804c04300980848130120226020244c04201980801330106016020822c040245808104b0101096020032c040815808042b0104036020206c04001d80d800481c8009034801206300240c900481, 0x19a02040b4040216808201d010103a02000f406c00180e400301a4006031800c06480180c30030191006031200c07020180d04030148406021880c04250180a06030112206022240c0482818080b030100e06026020c049041809048301045060201a0c044821808884301, 0x20a0a0202c140403828098085012410a02412140411428080685014208a022411404442280a0245010148a022031404016280a4025014204a02810940408928080525012402a021805404240a8090115010122a02100d404009a808300d010411a0201234040826808084d01, 0x11132001226400144c8002859c00007248000e508001c8300039208007280800e411001c8110039006007200300e410041c8040839b000a039001406900280c6005018600a032201406240280e040501a080a02908140431028084a050140c0a0260414044882808890501, 0x8080132810026482004ca0200990440132028026403004c90100991020132044026404804c80500990060132402026410404c80480990050132801026440204c81040990108132009026400604ca0020990024132400426410084c80810990401132040226404044c8040899, 0x900025308004a6080094a100129810025281004a501009480a0129022025200c04a48040948028129400825202104a40060948011129040125202024a402049480089290009252000a4a700004cd0000999000132600026610004c92000998200132840026418004cc080099, 0x1831280086240810c48042189002431240046241008c480811890022312000c6241004c48100989010131201026240044c4800498900053120006627000224d000449900089308011260402248090449010889208031240406248040c490009892000b127000094d000129, 0x300031308006249000c4c100189420031224006241800c4c080189110031301006250200c49040189404031208806240500c48060189202031220406240880c4809018900a031200c06248040c48808189041031201206240140c4a004189100831204106240420c48024189, 0x1209120141224018244900848910109120821224024244802848940089122011224082244808448900489120031225001244801248920029120805224040a448011489000691208032240806448080c89008191200232240026448002c89000391380006268000c4c800189, 0x22a12000d4241006848100d090101a1201034240046848004d090005a120007427000244d00048990009126001226100244920048982009128401224480244830048981009122201226020244a0404892080912808122411024480a048900c091240412244082448110489, 0x600a130201424440284c0405094080a12410142501028482205090140a12018142480828488105090220a12024142402828480305092010a12202142410428480485090050a12801142440228481045090108a120091424006284a0025090024a124005424100a848081509, 0xa0005230800a45080148848029180805220880a44050148811029100a05224020a44404148804829100505220030a44201148900129101025220802a440805488040a9100115220012a44000d48e000509a000a132001424c00284c2005092400a1304014250802848900509, 0xc07020140e040181c0900838110107020820e040241c0802838140087020410e040121c0800c38140047021008e040811c0804238100247024004e042009c0820138101027020044e040019c08200b8102017020202e040205c08008b810009702000ae04000dc08024321, 0x84b020049604800ac084015810402b020205604008ac080035810401b0204036040406c08040d810011b0200136040016c08001d81a0007031000e052001c092003810c007020c00e060401c0888038109007030100e050201c0904038140407021080e041101c080a0381, 0x10b1200116240012c480015890001b1300001e4c002c0c4005812400b0218016060802c083005818100b0222016042402c0c0405812080b0210816041102c080a058100c0b0201416040182c090085810410b0201216040142c080845810048b0200316042012c08102581, 0x42c038085007010900e001201c0420038043807008600e010a01c0210038002007010300e020401c0204038040007000000e000200c0400018040003000000673f580bf5bb017e9f602e0002c4a0005892000b1220016241002c481005890100b1201016240102c48010589, 0x4005804780b010e016021a02c023005808580b008a016011202c022005804380b0086016010a02c041005808180b0102016000402c020405800080b0080016000002c001804804280900840120206024000c0480410090002012010202400040480400090000012001801c, 0x407808000f008001e0020034023c06808700d010d01a0218034003006808580d008a01a0212034022406804400d010701a010e034001c06804300d010501a010a034001406808200d000401a0206034020c06800180d008201a0102034020006800000d0011016012002c, 0x8088040811000102202000440200088000011000d01e021803c023007800600f010b01e011603c042807808480f008901e011003c021c07808300f008601e020a03c021407800280f010401e010803c001007808180f008301e000603c040807800100f010101e010203c, 0x140980820130083026010404c00080980408130080026000004c0038088086811008d022001a0440430088046011000c0220116044042808808481100890220110044041c0880830110086022020a044021408800281101040220008044040c08804181100030220204044, 0x38130086026010a04c]


namespace CheckpointCase_c119_12
private def coreWords_0 : List Nat := [0x160042, 0x1f01a0043, 0x320042, 0x360042, 0xf00e00c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x1f01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1601c2, 0x1e01c2, 0x3601c2, 0x160242, 0x1d0220243, 0x260242, 0x1d02a02c3, 0x1502203c3, 0x2603c2, 0x3203c2, 0x1d0360443, 0x3604c2, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x3f0520943, 0x3905a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x5f0961043, 0x5f09a1043, 0x5d0b21043, 0x5d0b61043, 0x5f08e10c3, 0x5309e10c3, 0x5508e1143, 0x5f08e1143, 0x5f0921143, 0x5f09a1143, 0x550a21143, 0x5f09611c3, 0x5509e11c3, 0x530a21243, 0x5d0aa12c3, 0x550a213c3, 0x590aa13c3, 0x5b0a61443, 0x5d0b21543, 0x7f0d61843, 0x7f0d61a43, 0x750e21bc3, 0x790ea1bc3, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043]
private def coreWords_1 : List Nat := [0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3]
private def coreWords_2 : List Nat := [0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xf71d63843, 0xfd1d63843, 0xff1d63843, 0xf91da3843, 0xfb1da3843, 0xff1da3843, 0xf91ee3843, 0xfb1ee3843, 0xfd1f23843, 0xfd1f63843, 0xef1ce38c3, 0xff1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf31da38c3, 0xf91da38c3, 0xff1da38c3, 0xf31de38c3, 0xf91de38c3, 0xfd1f238c3, 0xf51ce3943, 0xfb1ce3943, 0xff1ce3943, 0xf11d23943, 0xff1d23943, 0xf91da3943, 0xfb1da3943, 0xff1da3943, 0xf51e23943, 0xfb1e23943, 0xf91ea3943, 0xf51d639c3, 0xf71d639c3, 0xff1d639c3, 0xf51de39c3, 0xf71de39c3, 0xfb1ee39c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xf71e63a43, 0xfd1ea3ac3, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf71e63bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0xfb1e63c43, 0xfd1ea3c43, 0xfd1f63c43, 0xfb1ee3cc3, 0xfd1f23d43, 0x668c101a0044, 0xd71820043, 0x6f8c103e0044, 0x638c300e00c4, 0x648c301200c4, 0x668c301a00c4, 0x678c301e00c4, 0x698c302600c4, 0x6c8c303200c4, 0x6f8c303e00c4, 0x638c500e0144, 0x648c50120144, 0x668c501a0144, 0x688c50220144, 0x6a8c502a0144, 0x6c8c50320144, 0x6d8c50360144, 0x6f8c503e0144, 0x6a8c702a01c4, 0xd718e01c3, 0x688c90220244, 0xd71920243, 0x6f8c903e0244, 0x6a8cb02a02c4, 0xd719602c3, 0x698cd0260344, 0x6d8cd0360344, 0x688cf02203c4, 0x6a8cf02a03c4, 0xd719e03c3]
private def coreWords_3 : List Nat := [0x698d10260444, 0x6a8d102a0444, 0x6d8d10360444, 0xd71a604c3, 0xd91ae0643, 0xdb1ae06c3, 0x558a10560844, 0x568a105a0844, 0x5c8a10720844, 0x5d8a10760844, 0x5e8a107a0844, 0x5f8a107e0844, 0x538a304e08c4, 0x548a305208c4, 0x578a305e08c4, 0x598a306608c4, 0x5c8a307208c4, 0x5e8a307a08c4, 0x5f8a307e08c4, 0x538a504e0944, 0x548a50520944, 0x568a505a0944, 0x588a50620944, 0x5a8a506a0944, 0x5c8a50720944, 0x5d8a50760944, 0x5f8a507e0944, 0x558a705609c4, 0x578a705e09c4, 0x5a8a706a09c4, 0x5d8a707609c4, 0x5f8a707e09c4, 0x558a90560a44, 0x588a90620a44, 0x598a90660a44, 0x5e8a907a0a44, 0x5f8a907e0a44, 0x5a8ab06a0ac4, 0x5e8ab07a0ac4, 0x5f8ab07e0ac4, 0x598ad0660b44, 0x5c8ad0720b44, 0x5d8ad0760b44, 0x5f8ad07e0b44, 0x588af0620bc4, 0x598af0660bc4, 0x5a8af06a0bc4, 0x5c8af0720bc4, 0x598b10660c44, 0x5a8b106a0c44, 0x5d8b10760c44, 0x5e8b107a0c44, 0x5b8b306e0cc4, 0x5d8b30760cc4, 0x5c8b50720d44, 0x5e8b507a0d44, 0x5c8b70720dc4, 0x5e8b907a0e44, 0x5e8bb07a0ec4, 0x758e10560844, 0x768e105a0844, 0x7b8e106e0844, 0x7c8e10720844, 0x7d8e10760844, 0x7f8e107e0844, 0x738e304e08c4, 0x778e305e08c4, 0x798e306608c4, 0x7c8e307208c4, 0x7f8e307e08c4, 0x738e504e0944, 0x748e50520944, 0x768e505a0944, 0x788e50620944, 0x7a8e506a0944, 0x7c8e50720944, 0x7f8e507e0944, 0x758e705609c4, 0x778e705e09c4, 0x7a8e706a09c4, 0x7d8e707609c4, 0x7f8e707e09c4, 0x758e90560a44, 0x798e90660a44, 0x7e8e907a0a44, 0x7f8e907e0a44, 0x7a8eb06a0ac4, 0x7b8eb06e0ac4, 0x7e8eb07a0ac4, 0x7f8eb07e0ac4, 0x798ed0660b44, 0x7c8ed0720b44, 0x7d8ed0760b44, 0x7f8ed07e0b44, 0x788ef0620bc4, 0x798ef0660bc4, 0x7a8ef06a0bc4, 0x7c8ef0720bc4, 0x798f10660c44, 0x7a8f106a0c44, 0x7d8f10760c44, 0x7e8f107a0c44, 0x7b8f306e0cc4, 0x7d8f30760cc4, 0x7c8f50720d44, 0x7e8f507a0d44, 0x7c8f70720dc4, 0x7e8f907a0e44, 0x7e8fb07a0ec4, 0x4688109a1044, 0x4b8810ae1044, 0x4c8810b21044, 0x4d8810b61044, 0x4e8810ba1044, 0x4f8810be1044, 0x498830a610c4, 0x4f8830be10c4, 0x4a8850aa1144, 0x4c8850b21144, 0x4f8850be1144]
private def coreWords_4 : List Nat := [0x4f8870be11c4, 0x498890a61244, 0x4f8890be1244, 0x4a88b0aa12c4, 0x4f88b0be12c4, 0x4988d0a61344, 0x4f88d0be1344, 0x4988f0a613c4, 0x4a88f0aa13c4, 0x498910a61444, 0x4e8910ba1444, 0x4d8930b614c4, 0x4e8950ba1544, 0x768e109a1044, 0x7b8e10ae1044, 0x7d8e10b61044, 0x7f8e10be1044, 0x798e30a610c4, 0x7e8e30ba10c4, 0x7f8e30be10c4, 0x7a8e50aa1144, 0x7f8e50be1144, 0x7a8e70aa11c4, 0x7f8e70be11c4, 0x798e90a61244, 0x7f8e90be1244, 0x7e8eb0ba12c4, 0x7f8eb0be12c4, 0x7f8ed0be1344, 0x788ef0a213c4, 0x798f10a61444, 0x7a8f10aa1444, 0x7e8f10ba1444, 0x7b8f30ae14c4, 0x7d8f30b614c4, 0x7c8f50b21544, 0x7e8f50ba1544, 0x7e8fb0ba16c4, 0x468810da1844, 0x4c8810f21844, 0x4f8810fe1844, 0x4f8830fe18c4, 0x468850da1944, 0x4f8850fe1944, 0x458870d619c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x4f8890fe1a44, 0x4f88b0fe1ac4, 0x4f88d0fe1b44, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4d8930f61cc4, 0x5b8a10ee1844, 0x5e8a10fa1844, 0x5f8a10fe1844, 0x5a8a50ea1944, 0x5f8a70fe19c4, 0x5f8a90fe1a44, 0x5f8ab0fe1ac4, 0x5c8ad0f21b44, 0x5f8ad0fe1b44, 0x588af0e21bc4, 0x598af0e61bc4, 0x5d8b10f61c44, 0x5b8b30ee1cc4, 0x5e8b50fa1d44, 0x5e8b90fa1e44, 0x758e11963044, 0x768e119a3044, 0x7b8e11ae3044, 0x7c8e11b23044, 0x7d8e11b63044, 0x7e8e11ba3044, 0x7f8e11be3044, 0x738e318e30c4, 0x748e319230c4, 0x768e319a30c4, 0x778e319e30c4, 0x798e31a630c4, 0x7c8e31b230c4, 0x7e8e31ba30c4, 0x7f8e31be30c4, 0x738e518e3144, 0x748e51923144, 0x768e519a3144, 0x788e51a23144, 0x7a8e51aa3144, 0x7c8e51b23144, 0x7d8e51b63144, 0x7f8e51be3144, 0x778e719e31c4, 0x7a8e71aa31c4, 0x7b8e71ae31c4, 0x7f8e71be31c4, 0x758e91963244, 0x788e91a23244, 0x798e91a63244, 0x7b8e91ae3244, 0x7e8e91ba3244, 0x7f8e91be3244, 0x7a8eb1aa32c4, 0x7b8eb1ae32c4, 0x7e8eb1ba32c4, 0x7f8eb1be32c4, 0x798ed1a63344, 0x7c8ed1b23344, 0x7d8ed1b63344, 0x7f8ed1be3344, 0x788ef1a233c4, 0x798ef1a633c4, 0x7a8ef1aa33c4, 0x7b8ef1ae33c4, 0x7c8ef1b233c4, 0x798f11a63444, 0x7a8f11aa3444, 0x7d8f11b63444, 0x7e8f11ba3444]
private def coreWords_5 : List Nat := [0x7b8f31ae34c4, 0x7d8f31b634c4, 0x7c8f51b23544, 0x7e8f51ba3544, 0x7c8f71b235c4, 0x7d8f71b635c4, 0x7e8f91ba3644, 0x7e8fb1ba36c4, 0x48088100040040006, 0x5c0901000e0080006, 0x64090100120080006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680c8100140240006, 0x540901100a0080086, 0x600a8110100140086, 0x740a81101a0140086, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x680b0140140180206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x740b81501a01c0286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0x7c0e81a01e0340506, 0x7c0e81c01e0340606, 0xa4110200120080006, 0x901182000800c0006, 0xa01182001000c0006, 0xa41182001200c0006, 0xa8148200140240006, 0xb81482201c0240106, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb81482301c0240186, 0x9c1302500e0180286, 0xa0130250100180286, 0xb0140250180200286, 0xb0148250180240286, 0xbc1602901e0300486, 0xbc1702901e0380486, 0xe4190300120080006, 0xd01983000800c0006, 0xe41983001200c0006, 0xe81c8300140240006, 0xe41a8320120140106, 0xd81a03300c0100186, 0xdc1b03500e0180286, 0xe01b0350100180286, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0x108208400040040006, 0x120208400100040006, 0x128208400140040006, 0x11c2104000e0080006, 0x124210400120080006, 0x1102184000800c0006, 0x1202184001000c0006, 0x1242184001200c0006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x1142104100a0080086, 0x120228410100140086, 0x1342284101a0140086, 0x1342504101a0280086, 0x11c2284200e0140106, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x1182204300c0100186, 0x130220430180100186, 0x120230430100180186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x11c2304400e0180206, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206, 0x11c2304500e0180286, 0x120230450100180286, 0x1342384501a01c0286, 0x130240450180200286, 0x130248450180240286, 0x1342604501a0300286, 0x1382384601c01c0306, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x13c2684a01e0340506]
private def coreWords_6 : List Nat := [0x13c2684c01e0340606, 0x160288500100040006, 0x168288500140040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1502985000800c0006, 0x1602985001000c0006, 0x1642985001200c0006, 0x15c2a05000e0100006, 0x1682a0500140100006, 0x1682c8500140240006, 0x1542905100a0080086, 0x1602a8510100140086, 0x1742a85101a0140086, 0x1742d05101a0280086, 0x15c2a85200e0140106, 0x1642a8520120140106, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x1582a05300c0100186, 0x1702a0530180100186, 0x1602b0530100180186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x15c2b05500e0180286, 0x1602b0550100180286, 0x1742b85501a01c0286, 0x1702c0550180200286, 0x1702c8550180240286, 0x1742e05501a0300286, 0x1782b85601c01c0306, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x17c2e85a01e0340506, 0x17c2e85c01e0340606, 0x1e0388700100040006, 0x1e8388700140040006, 0x1dc3907000e0080006, 0x1e4390700120080006, 0x1d03987000800c0006, 0x1e03987001000c0006, 0x1e43987001200c0006, 0x1dc3a07000e0100006, 0x1e83a0700140100006, 0x1e83c8700140240006, 0x1d43907100a0080086, 0x1e03a8710100140086, 0x1f43a87101a0140086, 0x1f43d07101a0280086, 0x1dc3a87200e0140106, 0x1e43a8720120140106, 0x1f83b87201c01c0106, 0x1f83c87201c0240106, 0x1d83a07300c0100186, 0x1f03a0730180100186, 0x1e03b0730100180186, 0x1f83b07301c0180186, 0x1f03c0730180200186, 0x1f03c8730180240186, 0x1f83c87301c0240186, 0x1dc3b07400e0180206, 0x1e83b0740140180206, 0x1f43b87401a01c0206, 0x1f43d07401a0280206, 0x1f43e07401a0300206, 0x1dc3b07500e0180286, 0x1e03b0750100180286, 0x1f43b87501a01c0286, 0x1f03c0750180200286, 0x1f03c8750180240286, 0x1f43e07501a0300286, 0x1f83b87601c01c0306, 0x1fc3e87701e0340386, 0x1fc3f07701e0380386, 0x1fc3e07801e0300406, 0x1fc3d07901e0280486, 0x1fc3e07901e0300486, 0x1fc3f07901e0380486, 0x1fc3e87a01e0340506, 0x1fc3e87c01e0340606, 0x901182002804c0806, 0x981202302c0500986, 0x108208400240440806, 0x120208400300440806, 0x128208400340440806, 0x11c2104002e0480806, 0x1102184002804c0806, 0x1202184003004c0806, 0x11c2204002e0500806, 0x128220400340500806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x1342504103a0680886, 0x11c2284202e0540906, 0x124228420320540906, 0x1382384203c05c0906, 0x1382584203c06c0906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x1382304303c0580986, 0x130240430380600986, 0x1382484303c0640986, 0x11c2304402e0580a06, 0x128230440340580a06, 0x1342384403a05c0a06]
private def coreWords_7 : List Nat := [0x1342504403a0680a06, 0x1342604403a0700a06, 0x11c2304502e0580a86, 0x120230450300580a86, 0x1342384503a05c0a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x12c250460360680b06, 0x1382584603c06c0b06, 0x13c2684703e0740b86, 0x13c2584803e06c0c06, 0x13c2604803e0700c06, 0x13c2584a03e06c0d06, 0x13c2684a03e0740d06, 0x13c2704b03e0780d86, 0x13c2684c03e0740e06, 0x1903186002804c0806, 0x1a8320600340500806, 0x1943106102a0480886, 0x1ac310610360480886, 0x1b83486203c0640906, 0x1983206302c0500986, 0x19c3306402e0580a06, 0x1b43386403a05c0a06, 0x1b43506403a0680a06, 0x1ac340660360600b06, 0x1bc3586803e06c0c06, 0x1bc3686c03e0740e06, 0x148288500440841006, 0x160288500500841006, 0x168288500540841006, 0x15c2a05004e0901006, 0x1682c8500540a41006, 0x1542905104a0881086, 0x16c290510560881086, 0x16c2c0510560a01086, 0x16c2d0510560a81086, 0x1742d05105a0a81086, 0x15c2a85204e0941106, 0x1642a8520520941106, 0x1782d85205c0ac1106, 0x1782b05305c0981186, 0x1742b85405a09c1206, 0x1742e05405a0b01206, 0x1782d85605c0ac1306, 0x17c2f05b05e0b81586, 0x1983206304c0901186, 0x1b83586207c0ec1906, 0x1b83586607c0ec1b06, 0x1dc3a07006e0d01806, 0x1d43907106a0c81886, 0x1ec390710760c81886, 0x1f43d07107a0e81886, 0x1d83a07306c0d01986, 0x1f43b87407a0dc1a06, 0x1f43e07407a0f01a06, 0x1fc3e87707e0f41b86, 0x1fc3e87a07e0f41d06, 0x148288500841042006, 0x160288500901042006, 0x168288500941042006, 0x15c2905008e1082006, 0x164290500921082006, 0x1502985008810c2006, 0x1602985009010c2006, 0x1642985009210c2006, 0x15c2a05008e1102006, 0x1682a0500941102006, 0x1682c8500941242006, 0x1542905108a1082086, 0x16c290510961082086, 0x1602a8510901142086, 0x1742a85109a1142086, 0x16c2c0510961202086, 0x16c2d0510961282086, 0x1742d05109a1282086, 0x15c2a85208e1142106, 0x1642a8520921142106, 0x1782b85209c11c2106, 0x1782c85209c1242106, 0x1782d85209c12c2106, 0x1582a05308c1102186, 0x1702a0530981102186, 0x1602b0530901182186, 0x1782b05309c1182186, 0x1702c0530981202186, 0x1702c8530981242186, 0x1782c85309c1242186, 0x15c2b05408e1182206, 0x1682b0540941182206, 0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1742e05409a1302206, 0x15c2b05508e1182286, 0x1602b0550901182286, 0x1742b85509a11c2286, 0x1702c0550981202286, 0x1702c8550981242286, 0x1742e05509a1302286, 0x1782b85609c11c2306, 0x16c2c0560961202306, 0x16c2d0560961282306, 0x1782d85609c12c2306, 0x17c2e85709e1342386, 0x17c2f05709e1382386, 0x17c2d85809e12c2406, 0x17c2e05809e1302406, 0x17c2d05909e1282486, 0x17c2e05909e1302486, 0x17c2d85a09e12c2506, 0x17c2e85a09e1342506, 0x17c2f05b09e1382586, 0x17c2e85c09e1342606, 0x188308600841042006, 0x1a0308600901042006, 0x1a8308600941042006, 0x19c3106008e1082006, 0x1a4310600921082006, 0x1903186008810c2006]
private def coreWords_8 : List Nat := [0x1a03186009010c2006, 0x1a43186009210c2006, 0x19c3206008e1102006, 0x1a8320600941102006, 0x1a8348600941242006, 0x1943106108a1082086, 0x1ac310610961082086, 0x1a0328610901142086, 0x1b43286109a1142086, 0x1ac340610961202086, 0x1ac350610961282086, 0x19c3286208e1142106, 0x1a4328620921142106, 0x1b83386209c11c2106, 0x1b83486209c1242106, 0x1b83586209c12c2106, 0x1983206308c1102186, 0x1b0320630981102186, 0x1a0330630901182186, 0x1b83306309c1182186, 0x1b0340630981202186, 0x1b0348630981242186, 0x1b83486309c1242186, 0x19c3306408e1182206, 0x1a8330640941182206, 0x1b43386409a11c2206, 0x1b43506409a1282206, 0x1b43606409a1302206, 0x19c3306508e1182286, 0x1a0330650901182286, 0x1b43386509a11c2286, 0x1b0340650981202286, 0x1b0348650981242286, 0x1b43606509a1302286, 0x1b83386609c11c2306, 0x1ac340660961202306, 0x1ac350660961282306, 0x1b83586609c12c2306, 0x1bc3686709e1342386, 0x1bc3586809e12c2406, 0x1bc3606809e1302406, 0x1bc3506909e1282486, 0x1bc3606909e1302486, 0x1bc3586a09e12c2506, 0x1bc3686a09e1342506, 0x1bc3706b09e1382586, 0x1bc3686c09e1342606, 0x1c8388700841042006, 0x1e0388700901042006, 0x1e8388700941042006, 0x1dc3907008e1082006, 0x1e4390700921082006, 0x1d03987008810c2006, 0x1e03987009010c2006, 0x1e43987009210c2006, 0x1dc3a07008e1102006, 0x1e83a0700941102006, 0x1e83c8700941242006, 0x1d43907108a1082086, 0x1ec390710961082086, 0x1e03a8710901142086, 0x1f43a87109a1142086, 0x1ec3c0710961202086, 0x1ec3d0710961282086, 0x1f43d07109a1282086, 0x1dc3a87208e1142106, 0x1e43a8720921142106, 0x1f83b87209c11c2106, 0x1f83c87209c1242106, 0x1f83d87209c12c2106, 0x1d83a07308c1102186, 0x1f03a0730981102186, 0x1e03b0730901182186, 0x1f83b07309c1182186, 0x1f03c0730981202186, 0x1f03c8730981242186, 0x1f83c87309c1242186, 0x1dc3b07408e1182206, 0x1e83b0740941182206, 0x1f43b87409a11c2206, 0x1f43d07409a1282206, 0x1f43e07409a1302206, 0x1dc3b07508e1182286, 0x1e03b0750901182286, 0x1f43b87509a11c2286, 0x1f03c0750981202286, 0x1f03c8750981242286, 0x1f83b87609c11c2306, 0x1ec3c0760961202306, 0x1ec3d0760961282306, 0x1f83d87609c12c2306, 0x1fc3e87709e1342386, 0x1fc3f07709e1382386, 0x1fc3d87809e12c2406, 0x1fc3e07809e1302406, 0x1fc3d07909e1282486, 0x1fc3e07909e1302486, 0x1fc3d87a09e12c2506, 0x1fc3e87a09e1342506, 0x1fc3f07b09e1382586, 0x1fc3e87c09e1342606, 0x188308600a41442806, 0x1a0308600b01442806, 0x1a8308600b41442806, 0x19c310600ae1482806, 0x1a4310600b21482806, 0x190318600a814c2806, 0x1a0318600b014c2806, 0x1a4318600b214c2806, 0x19c320600ae1502806, 0x1a8320600b41502806, 0x1a8348600b41642806, 0x194310610aa1482886, 0x1ac310610b61482886, 0x1a0328610b01542886, 0x1b4328610ba1542886, 0x1ac340610b61602886, 0x1ac350610b61682886, 0x1b4350610ba1682886, 0x19c328620ae1542906]
private def coreWords_9 : List Nat := [0x1a4328620b21542906, 0x1b8338620bc15c2906, 0x1b8348620bc1642906, 0x1b8358620bc16c2906, 0x198320630ac1502986, 0x1b0320630b81502986, 0x1a0330630b01582986, 0x1b8330630bc1582986, 0x1b0340630b81602986, 0x1b0348630b81642986, 0x19c330640ae1582a06, 0x1a8330640b41582a06, 0x1b4338640ba15c2a06, 0x1b4350640ba1682a06, 0x1b4360640ba1702a06, 0x19c330650ae1582a86, 0x1a0330650b01582a86, 0x1b4338650ba15c2a86, 0x1b0340650b81602a86, 0x1b0348650b81642a86, 0x1b8338660bc15c2b06, 0x1ac340660b61602b06, 0x1ac350660b61682b06, 0x1b8358660bc16c2b06, 0x1bc368670be1742b86, 0x1bc370670be1782b86, 0x1bc358680be16c2c06, 0x1bc360680be1702c06, 0x1bc350690be1682c86, 0x1bc360690be1702c86, 0x1bc3586a0be16c2d06, 0x1bc3686a0be1742d06, 0x1bc3706b0be1782d86, 0x1bc3686c0be1742e06, 0x1c8388700a41442806, 0x1e0388700b01442806, 0x1e8388700b41442806, 0x1dc390700ae1482806, 0x1e4390700b21482806, 0x1d0398700a814c2806, 0x1e0398700b014c2806, 0x1e4398700b214c2806, 0x1dc3a0700ae1502806, 0x1e83a0700b41502806, 0x1e83c8700b41642806, 0x1d4390710aa1482886, 0x1ec390710b61482886, 0x1e03a8710b01542886, 0x1f43a8710ba1542886, 0x1ec3c0710b61602886, 0x1ec3d0710b61682886, 0x1f43d0710ba1682886, 0x1dc3a8720ae1542906, 0x1e43a8720b21542906, 0x1f83b8720bc15c2906, 0x1f83c8720bc1642906, 0x1f83d8720bc16c2906, 0x1d83a0730ac1502986, 0x1f03a0730b81502986, 0x1e03b0730b01582986, 0x1f83b0730bc1582986, 0x1f03c0730b81602986, 0x1f03c8730b81642986, 0x1f83c8730bc1642986, 0x1dc3b0740ae1582a06, 0x1e83b0740b41582a06, 0x1f43b8740ba15c2a06, 0x1f43d0740ba1682a06, 0x1f43e0740ba1702a06, 0x1dc3b0750ae1582a86, 0x1e03b0750b01582a86, 0x1f43b8750ba15c2a86, 0x1f03c0750b81602a86, 0x1f03c8750b81642a86, 0x1f43e0750ba1702a86, 0x1f83b8760bc15c2b06, 0x1ec3c0760b61602b06, 0x1ec3d0760b61682b06, 0x1f83d8760bc16c2b06, 0x1fc3e8770be1742b86, 0x1fc3f0770be1782b86, 0x1fc3d8780be16c2c06, 0x1fc3e0780be1702c06, 0x1fc3d0790be1682c86, 0x1fc3d87a0be16c2d06, 0x1fc3e87a0be1742d06, 0x1fc3f07b0be1782d86, 0x1fc3e87c0be1742e06, 0x9c1001702001c0006, 0xa81001a0200280006, 0x90118140260100186, 0x981281602a0180286, 0xa41281902a0240286, 0xa81301a02c0280306, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xa81481a0320280486, 0xb81481e0320380486, 0xb41501d0340340506, 0xbc1701f03c03c0706, 0xc8180120200080006, 0x108200120200080006, 0x10c2001302000c0006, 0x110200140200100006, 0x11c2001702001c0006, 0x120200180200200006, 0x124200190200240006, 0x1282001a0200280006, 0x120208180220200086, 0x1282081a0220280086, 0x1342081d0220340086, 0x114210150240140106, 0x1382101e0240380106, 0x110218140260100186, 0x118218160260180186, 0x120218180260200186, 0x124218190260240186, 0x1302181c0260300186, 0x1382181e0260380186, 0x118220160280180206]
private def coreWords_10 : List Nat := [0x11c2201702801c0206, 0x1282201a0280280206, 0x1342201d0280340206, 0x1182281602a0180286, 0x11c2281702a01c0286, 0x1202281802a0200286, 0x1242281902a0240286, 0x1302281c02a0300286, 0x1342281d02a0340286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0x148280220400080006, 0x14c2802304000c0006, 0x150280240400100006, 0x15c2802704001c0006, 0x160280280400200006, 0x1682802a0400280006, 0x154288250420140086, 0x150298240460100186, 0x160298280460200186, 0x1782982e0460380186, 0x1582a0260480180206, 0x1742a02d0480340206, 0x1582a82604a0180286, 0x1642a82904a0240286, 0x1602b02804c0200306, 0x1782b02e04c0380306, 0x1782b82e04e0380386, 0x17c2c02f05003c0406, 0x1782c82e0520380486, 0x17c2c82f05203c0486, 0x17c2d02f05403c0506, 0x17c2e02f05803c0606, 0x17c2e82f05a03c0686, 0x17c2f02f05c03c0706, 0x1c8380320600080006, 0x1cc3803306000c0006, 0x1dc3803706001c0006, 0x1e0380380600200006, 0x1e83803a0600280006, 0x1e0398380660200186, 0x1e03a83806a0200286, 0x1fc3c03f07003c0406, 0x1fc3d03f07403c0506, 0x1fc3e03f07803c0606, 0x1fc3e83f07a03c0686, 0x1fc3f03f07c03c0706, 0x144280410800040006, 0x148280420800080006, 0x14c2804308000c0006, 0x150280440800100006, 0x15c2804708001c0006, 0x160280480800200006, 0x164280490800240006, 0x1682804a0800280006, 0x148288420820080086, 0x154288450820140086, 0x160288480820200086, 0x1682884a0820280086, 0x1742884d0820340086, 0x154290450840140106, 0x15c2904708401c0106, 0x164290490840240106, 0x1782904e0840380106, 0x150298440860100186, 0x158298460860180186, 0x160298480860200186, 0x164298490860240186, 0x1702984c0860300186, 0x1782984e0860380186, 0x1582a0460880180206, 0x15c2a04708801c0206, 0x1682a04a0880280206, 0x1702a04c0880300206, 0x1742a04d0880340206, 0x1582a84608a0180286, 0x15c2a84708a01c0286, 0x1602a84808a0200286, 0x1642a84908a0240286, 0x1702a84c08a0300286, 0x1742a84d08a0340286, 0x15c2b04708c01c0306, 0x1602b04808c0200306, 0x1682b04a08c0280306, 0x1782b04e08c0380306, 0x1742b84d08e0340386, 0x1782b84e08e0380386, 0x17c2b84f08e03c0386, 0x1702c04c0900300406, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x17c2c84f09203c0486, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x1742e04d0980340606, 0x17c2e04f09803c0606, 0x17c2e84f09a03c0686, 0x17c2f04f09c03c0706, 0x1c4380410800040006, 0x1c8380420800080006, 0x1cc3804308000c0006, 0x1d0380440800100006, 0x1dc3804708001c0006]
private def coreWords_11 : List Nat := [0x1e0380480800200006, 0x1e4380490800240006, 0x1e83804a0800280006, 0x1c8388420820080086, 0x1d4388450820140086, 0x1e0388480820200086, 0x1e83884a0820280086, 0x1f43884d0820340086, 0x1d4390450840140106, 0x1f83904e0840380106, 0x1d0398440860100186, 0x1d8398460860180186, 0x1e0398480860200186, 0x1e4398490860240186, 0x1f03984c0860300186, 0x1f83984e0860380186, 0x1d83a0460880180206, 0x1dc3a04708801c0206, 0x1e83a04a0880280206, 0x1f03a04c0880300206, 0x1f43a04d0880340206, 0x1d83a84608a0180286, 0x1dc3a84708a01c0286, 0x1e03a84808a0200286, 0x1e43a84908a0240286, 0x1f03a84c08a0300286, 0x1f43a84d08a0340286, 0x1dc3b04708c01c0306, 0x1e03b04808c0200306, 0x1e83b04a08c0280306, 0x1f83b04e08c0380306, 0x1f43b84d08e0340386, 0x1f83b84e08e0380386, 0x1fc3b84f08e03c0386, 0x1f03c04c0900300406, 0x1fc3c04f09003c0406, 0x1e83c84a0920280486, 0x1f03c84c0920300486, 0x1f83c84e0920380486, 0x1fc3c84f09203c0486, 0x1f43d04d0940340506, 0x1fc3d04f09403c0506, 0x1f43e04d0980340606, 0x1fc3e04f09803c0606, 0x1fc3e84f09a03c0686, 0x1fc3f04f09c03c0706, 0x1c4380510a00040006, 0x1c8380520a00080006, 0x1cc380530a000c0006, 0x1d0380540a00100006, 0x1dc380570a001c0006, 0x1e0380580a00200006, 0x1e4380590a00240006, 0x1e83805a0a00280006, 0x1c8388520a20080086, 0x1d4388550a20140086, 0x1e0388580a20200086, 0x1e83885a0a20280086, 0x1f43885d0a20340086, 0x1d4390550a40140106, 0x1f83905e0a40380106, 0x1d0398540a60100186, 0x1d8398560a60180186, 0x1e0398580a60200186, 0x1e4398590a60240186, 0x1f03985c0a60300186, 0x1f83985e0a60380186, 0x1d83a0560a80180206, 0x1dc3a0570a801c0206, 0x1e83a05a0a80280206, 0x1f03a05c0a80300206, 0x1f43a05d0a80340206, 0x1d83a8560aa0180286, 0x1dc3a8570aa01c0286, 0x1e03a8580aa0200286, 0x1e43a8590aa0240286, 0x1f03a85c0aa0300286, 0x1f43a85d0aa0340286, 0x1dc3b0570ac01c0306, 0x1e03b0580ac0200306, 0x1e83b05a0ac0280306, 0x1f83b05e0ac0380306, 0x1f43b85d0ae0340386, 0x1f83b85e0ae0380386, 0x1fc3b85f0ae03c0386, 0x1f03c05c0b00300406, 0x1fc3c05f0b003c0406, 0x1e83c85a0b20280486, 0x1f03c85c0b20300486, 0x1f83c85e0b20380486, 0x1fc3c85f0b203c0486, 0x1f43d05d0b40340506, 0x1fc3d05f0b403c0506, 0x1f43e05d0b80340606, 0x1fc3e05f0b803c0606, 0x1fc3e85f0ba03c0686, 0x1fc3f05f0bc03c0706, 0x184300410800440806, 0x18c3004308004c0806, 0x190300440800500806, 0x19c3004708005c0806, 0x1a4300490800640806, 0x1a83004a0800680806, 0x1a0308480820600886, 0x1b43084d0820740886, 0x1ac3104b08406c0906, 0x190318440860500986, 0x198320460880580a06, 0x19c3204708805c0a06, 0x1b03204c0880700a06, 0x1b43204d0880740a06, 0x19c3284708a05c0a86, 0x1a43284908a0640a86, 0x1a03304808c0600b06, 0x1a83304a08c0680b06, 0x1bc3384f08e07c0b86, 0x1ac3404b09006c0c06, 0x1b83484e0920780c86, 0x1bc3504f09407c0d06, 0x1bc3684f09a07c0e86]
private def coreWords_12 : List Nat := [0x198318560a60981186, 0x184300510a01042006, 0x188300520a01082006, 0x18c300530a010c2006, 0x190300540a01102006, 0x19c300570a011c2006, 0x1a0300580a01202006, 0x1a4300590a01242006, 0x1a83005a0a01282006, 0x188308520a21082086, 0x194308550a21142086, 0x1a0308580a21202086, 0x1a83085a0a21282086, 0x1ac3085b0a212c2086, 0x1b43085d0a21342086, 0x194310550a41142106, 0x19c310570a411c2106, 0x1a4310590a41242106, 0x1ac3105b0a412c2106, 0x1b83105e0a41382106, 0x190318540a61102186, 0x198318560a61182186, 0x1a4318590a61242186, 0x1b83185e0a61382186, 0x198320560a81182206, 0x19c320570a811c2206, 0x1a83205a0a81282206, 0x1b03205c0a81302206, 0x1b43205d0a81342206, 0x198328560aa1182286, 0x19c328570aa11c2286, 0x19c330570ac11c2306, 0x1a0330580ac1202306, 0x1a83305a0ac1282306, 0x1ac3305b0ac12c2306, 0x1b83305e0ac1382306, 0x1b43385d0ae1342386, 0x1b83385e0ae1382386, 0x1bc3385f0ae13c2386, 0x1ac3405b0b012c2406, 0x1b03405c0b01302406, 0x1bc3405f0b013c2406, 0x1a83485a0b21282486, 0x1ac3505b0b412c2506, 0x1b43505d0b41342506, 0x1b83585e0b61382586, 0x1bc3585f0b613c2586, 0x1bc3685f0ba13c2686, 0x1c4380510a01042006, 0x1c8380520a01082006, 0x1cc380530a010c2006, 0x1d0380540a01102006, 0x1dc380570a011c2006, 0x1e0380580a01202006, 0x1e4380590a01242006, 0x1e83805a0a01282006, 0x1c8388520a21082086, 0x1d4388550a21142086, 0x1e0388580a21202086, 0x1e83885a0a21282086, 0x1ec3885b0a212c2086, 0x1f43885d0a21342086, 0x1d4390550a41142106, 0x1dc390570a411c2106, 0x1e4390590a41242106, 0x1ec3905b0a412c2106, 0x1d0398540a61102186, 0x1d8398560a61182186, 0x1e0398580a61202186, 0x1d83a0560a81182206, 0x1dc3a0570a811c2206, 0x1e83a05a0a81282206, 0x1f43a05d0a81342206, 0x1d83a8560aa1182286, 0x1dc3a8570aa11c2286, 0x1dc3b0570ac11c2306, 0x1e03b0580ac1202306, 0x1e83b05a0ac1282306, 0x1ec3b05b0ac12c2306, 0x1f43b85d0ae1342386, 0x1fc3b85f0ae13c2386, 0x1ec3c05b0b012c2406, 0x1f03c05c0b01302406, 0x1fc3c05f0b013c2406, 0x1e83c85a0b21282486, 0x1fc3c85f0b213c2486, 0x1ec3d05b0b412c2506, 0x1f43d05d0b41342506, 0x1fc3d85f0b613c2586, 0x1f43e05d0b81342606, 0x3f05e07c0784, 0x700a01000004, 0x710a21040084, 0x720a41080104, 0x730a610c0184, 0x740a81100204, 0x750aa1140284, 0x760ac1180304, 0x770ae11c0384, 0x780b01200404, 0x790b21240484, 0x7a0b41280504, 0x7c0b81300604, 0x7d0ba1340684, 0x7e0bc1380704, 0x7f0be13c0784, 0xf01c0340600a00e01802804006004000c, 0xf01c0340600a01001c02804006004000c, 0xf01c0340500901001c03005006004000c, 0x7e1782, 0x1000bc0f83, 0x5f07e4003, 0x10107a1703, 0x3a0682, 0x17e0380683, 0xbf9800380684, 0x1810326083, 0x1830326103, 0x18502a0483, 0xc29860280484]
private def coreWords_13 : List Nat := [0xc39880280484, 0xc498a0180284, 0xc598c0180284, 0xc680900a6384, 0x18f00e0083, 0xc78070066404, 0xc880900a6484, 0xc98070066504, 0x19507a0e83, 0x3e0402, 0x23c03c0403, 0x23d03a0083, 0x11ea3e0380084, 0x23f0360183, 0x11fa400340184, 0x24102a0303, 0x12081501a9084, 0x121a440240284, 0x122a4603c0404, 0x24701e0003, 0x3e0402, 0x2fa03c0403, 0x2fb03a0183, 0x17dafc0380184, 0x2fd0360083, 0x17e81b006bf84, 0x2ff032c003, 0x301032c083, 0x181b040280284, 0x182b060240304, 0x183b0803c0404, 0x184b0a01c0004, 0x185b0c0240304, 0x186b0e0280284, 0x18780900ac404, 0x188b120380184, 0x18980900ac504, 0x18a81b006c584, 0x18bb1801c0004, 0x31907e0c03, 0x18cb1a07c0c04, 0x31b07a0983, 0x3e0382, 0x3f803c0383, 0x1fcbfa0380684, 0x1fdbfc0380684, 0x3fd0320103, 0x1febfe0300104, 0x1fe81900aff84, 0x7fe0202, 0x3ff0130003, 0x40102a0303, 0x200c020280304, 0x20081501b0084, 0x201c040240284, 0x4050220003, 0x202c060200004, 0x2028110030184, 0x203c0803c0384, 0x204c0a0280304, 0x20481501b0284, 0x205c0c0240284, 0x40d0130383, 0x40f00e0083, 0x2078070070404, 0x20881900b0484, 0x2098070070504, 0x20ac160200004, 0x41707e0b83, 0x4f603c0383, 0x1f01f3d83, 0x4f70320203, 0x27bcf80300204, 0x27b8190133e04, 0x9f20102, 0x4f900b3e83, 0x4fb02a0283, 0x27dcfc0280284, 0x27d8150173f04, 0x4fd0260303, 0x27ecfe0240304, 0x27e81301b3f84, 0x4ff0220003, 0x27fd000200004, 0x27f8110034004, 0x280d0203c0384, 0x28081f01f4084, 0x281d040240304, 0x282d060280284, 0x283d080300204, 0x2838190134204, 0x50900b4283, 0x285d0c0200004, 0x2858110034304, 0x50d07e0b83, 0x286d0e07c0b84, 0x28683f05f4384, 0x50f0720a03, 0x3e0002, 0x5b403c0003, 0x1f0036d03, 0x5b503a0183, 0x2dadb60380184, 0x5b70360083, 0x2db81b0076e04, 0x5b90320103, 0x2dcdba0300104, 0x2dc81900b6e84, 0xb760202, 0x5bb0136f03, 0x5bd0220383, 0x2dedbe0200384, 0x2de81101f6f84, 0x2dfdc00200384, 0x2df81101f7004, 0x5c10137083, 0x2e1dc40380184, 0x2e2dc60300104, 0x2e281900b7184, 0x2e381b0077204]
private def coreWords_14 : List Nat := [0x2e4dca03c0004, 0x5cb07e0803, 0x2e5dcc07c0804, 0x2e583f0437304, 0x5cd07a0983, 0x2e6dce0780984, 0x2e683d04f7384, 0x5cf0760883, 0x3e0002, 0x67203c0003, 0x339e740380084, 0x6750360183, 0x33ae760340184, 0x33be780300204, 0x67900b9e83, 0x67b02a0483, 0x33de7c0280484, 0x33ee7e0280484, 0x67f0220383]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 146844416 0 ps119 [(11, true)] 1699 c119_12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 146844416 0 ps119 [(11, true)] 1699 c119_12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0xc91120243004, 0x244f09c1240405005, 0x2f45881a028020500a, 0xc80d012078400e, 0xf31e83a00d0140180207010, 0xc8150120784013, 0xe41c0248470841042007014, 0x3a0242019, 0x71582304401e018020701b, 0x3a078201f, 0x19230c6209c12421060ea, 0x37c6488a10820850ec, 0x1be3346b0b614828860f5, 0x5e8b21282480c0140240288206, 0xe91f83d84f09c12c210720a, 0x2f4548d01943085212, 0x588a91a43286201e0380488213, 0x2b4518091680785217, 0x17e284048b81600406218, 0x2fc518ec1d0398522e, 0x4880900e014018011382308256, 0xc91ac3084b0901082087259, 0x15a064048b4164078629c, 0x2f45a8091580405378, 0x7e8f21282480c0140240288379, 0x17e29c680ca1842c06432, 0xff1f63b47a0140240007436, 0xb31522f04f09c12c2107441, 0xbf17a2dc548d219431074e4, 0x16a2c45601c01c03064e5, 0x7c8f10123984408610001084fd, 0x13c2484808a10c07809010014018a535, 0x2444380900e0140180115823095a2, 0xf11d03805a0ae15028075f9, 0x2f0570841042000f01c01c0309623, 0x3c4748091fc078562c, 0xfe1e02f85b0b01402404001e034060b62e, 0x2a45e09e138258490840380489630, 0x4f801c020365d, 0x1903c020365f, 0xc8099f00784661, 0x9f33e82663, 0xb31682a00d014018020767d, 0x1262447d0ee1d02686698, 0x17e284760ea01802866a3, 0x12223c4f01e02804866a4, 0x1202284108002000866a5, 0x1fe3844909011c23045012020028a6a6, 0x3d47c0f01202280c01001401896a7, 0x1b0220244f09211401876a8, 0x5f8b51662c40489c1342484708a1000700d00c00800906a9, 0x3446489c12421056aa, 0x17e2ac740e61c029866ab, 0xe71f43e00f01a03002876ac, 0x2cc588fa1dc3a056ad, 0x1020240380500600466ae, 0x7f8e41242404708a10820840012020028c6af, 0x971120340089e03404876b0, 0x2fc538ca18830856b1, 0x2fc5580800c00056b2, 0xbd1762c84908610820076b3, 0x3e03426b4, 0x1fe39c550a211420866b5, 0x2ec5881c02401056b6, 0x568ab1422f80f01a03004886b7, 0x1ea3947f01e03004066b8, 0x588be13c2484701e02403886b9, 0xb51622ac5701c01c01076ba, 0xb515e2ac508b01202304301e034060b6bb, 0xb315a2845f01e03406076bc, 0xf31da3947f01e03406076bd, 0xe51fc3e00f01a03004076be, 0x17e2c84a0921142000e012014018a6bf, 0x1122140a8011242404708a100048a6c0, 0xbf1782c84e09210c21076c1, 0x16628c770ec1d02b066c2, 0x6781501e00c5a0a212820886c3, 0xd717a2ac680c21602a053018028020b6c4, 0xc301e024018ba15c2b0540a011c200b6c5, 0xf11d20044908a03c04876c6, 0x2fc5688410420056c7, 0x9912e214770ec1d422876c8, 0x64770ec1d402856c9, 0x13220c770ec1d422866ca, 0x2bc5180f14c06056cb, 0x3d4788011842584a09010420096cc, 0x6180d01201c018ac15029886cd, 0x34008c81582a05008c11020096ce, 0x7e8e91ca3240489c12c21086cf, 0xd00e014008c81842b0540a614025844084104200f6d0, 0x1742a00d01401c02066d1, 0x6c0889c12421056d2, 0xf41dc3b0740e61582a076d3, 0x3d4758e51dc2704701c03004096d4, 0x16a2bc5f01e03004066d5, 0x17a2ec4808002000066d6, 0x16e29c6d0ce1942e866d7, 0xe51662c47a0ee1d02b076d8, 0x1662bc6b0d01842c066d9, 0x48aa1242404501a02003886da, 0x2cc568a11082084001e03406096db, 0x1da3940f01a03004066dc, 0x2cc548d61a030856dd, 0x598b41342504601a02803086de, 0x17a2ac5f0901000780d014020000a6df, 0x2804909011c2000901001c00096e0, 0x2ac508de1b835856e1, 0x2cc578d61a030856e2, 0x1ea3bc740b815029866e3, 0xf41d02e85a0ac15028076e4, 0xbd1722ac5009410420076e5, 0xab1782c80f01c02401876e6, 0x7a8ef1202280c01001401886e7, 0xab1642804a0821000780e018024018b6e8, 0x15629c6f0d613c25866e9, 0xfd1d23246288a10820876ea, 0x2fc5488a10820856eb, 0x1d63847a09e12c25066ec, 0x851e02e85509e12022840010014018b6ed, 0x2d4588dc19c31056ee]
private def patchWords0_1 : List Nat := [0x1782b8560a603803066ef, 0x3f4748b015428856f0, 0x18a24c028de1b02784c088030020a6f1, 0x3ec7881c02401056f2, 0x2784c09003004056f3, 0x2a04c08c1102000c00c01000096f4, 0x1fe3ac5f8ab1d029866f5, 0x1722b4650c41842a866f6, 0x17e2e45181c01c03066f7, 0x17e2a406807006004620ac154298510a012c2504608610420126f8, 0x540881e03002056f9, 0x370670c41442804a09010420096fa, 0x8717c2e85a0a213425076fb, 0xff1da3585f0bc16c2d0580ac128230b6fc, 0xbf1762b4690c418028076fd, 0x3200c570ac15402866fe, 0x6c580a614004056ff, 0xde1ac2f85e0b61682c07700, 0x1fe3b4520a21082086701, 0x358660bc16c2d0580ac1282309702, 0x1fc2f85e0b01342504401e038040a703, 0xd719c3304708c1142207704, 0x1622a45f01e0380486705, 0xed17a29c5f0b61682c0510901000780d018028038f706, 0x3fc768a41442805707, 0xf11c43805a0a41442807708, 0x1da38c4c0920300486709, 0x388700b4160290510a0120200970a, 0x768e21682c0520a21402404001e034060c70b, 0x12a2784901e030048670c, 0x1e63ac7489e12c240670d, 0x1da3847d01e034060670e, 0xf61c42d85a0b0148288770f, 0x3dc7580800c0005710, 0x1d639c7b09e12c2506711, 0xe61c00480800800c0007712, 0x1da3ac7089e1380786713, 0x758e91602a85109e1380788714, 0x5f8a913e21c4715, 0x548a303c0484716, 0xfb1ee0480800800c0007717, 0x254428180200185718, 0x1f02f85c0a61142104101e030018a719, 0xfd1ee3ac7a0ec1602b05301a028020b71a, 0x1fa3c47a01a028020671b, 0x438011f43a8720e2114208871c, 0xfd1e23805a0ae150280771d, 0x7b8e901a014018011a82d0560a81402584a08c108209071e, 0x7b8e91ae004670ae150280871f, 0x12a21c770ea1c82106720, 0xfd1dc3a05d0ae1502807721, 0x17629c5e09c12c2106722, 0x1722b4750e41c42a86723, 0x136214760e81cc2206724, 0xe71fc3d05f0ba16c2d07725, 0x25c448091080105726, 0x12e24c7d0ee1d02686727, 0x2344281e0340605728, 0x3e47081f1cc0705729, 0x788e9012010472a, 0x11e20c49018024018672b, 0x12e0244f098124060672c, 0x1ee3847d01a030028672d, 0xe11f43e00f01a030028772e, 0x17a2d456809034060672f, 0xbd1762b4490861082007730, 0x2dc5081a0300285731, 0x5d8b7012250490180280188732, 0x15a2945f01e0340606733, 0x2f4518ba1282204001a0300289734, 0x28c0f8091782985735, 0x7a8ef1ca3545e0ae1542908736, 0x11a20c4901e0300486737, 0x3ac748be1780785738, 0x26c4881c0240105739, 0x45a0ac1442584a08c104200973a, 0x1ae32c6008810c200673b, 0x13022043080010018673c, 0x35c5f8a713e22c640c2180200973d, 0x17a2c46f0da1a82f8673e, 0xf71c2004373f, 0x3a4538011c42f05b0b21482884b090104020d740, 0x1d22ec538f21e03a8710e01782784e096120208e741, 0x88031e43a8590aa03c0288742, 0x8b1062040f01c0240387743, 0x8313c2700f01c0240387744, 0x23c418011140485745, 0xa30122d04a08c1100787746, 0xab1460244e0941242304408603c070b747, 0x15629c4b0941242300f01a028048a748, 0x22f85d01e0280386749, 0x1ea3c44e08e038038674a, 0x3403805190308560a814c2804b08a108208d74b, 0x418810120040f014020038874c, 0xab1582984e08c110218774d, 0x1fe3d45f8bd012004560aa12c2504808c020038e74e, 0x7f8eb17e2ac474f, 0xc101a0045b0ac12c2307750, 0x5680117c2d00f0140240388751, 0x8fc1382584908e1182100f012020038c752, 0x3f47a0ba1682a0510a00340509753, 0xbd012004560941182204108003c040b754, 0x1fa3ac7a0b41502806755, 0xfd1f23bc7a0b41442807756, 0x3fc758e81482885008c1102189757, 0x7e8011fc3e07a01e0280408758, 0x3f475801148288500941182204301e028040d759, 0x34018d616c2b051096118208975a, 0x2d452801154040575b, 0x2dc57801154048575c, 0x568a5002078475d, 0x2dc59801154038575e, 0x2f45a809158040575f, 0xbd162024008ac1542584a08c020038b760, 0x588090022b05509c12c25046086020038c761, 0xbd01201c028030022704b08c114208b762, 0x3f4718d61782d85109c12c2089763, 0x12e2544380111c0386764, 0x8b41502885009c12c2484708c1142100f0120200390765, 0x7e8011742d0540a214027047014020038c766]
private def patchWords0_2 : List Nat := [0x3f4718c300e00c5e0a61382189767, 0x3bc748bf156024008961202284208203c040d768, 0x6280d00e014640ac1502988769, 0x17a2ac4a80900e014018011582704b08e118208e76a, 0x1a0320610a814c2804b090114208a76b, 0x680900e00c008a814c290510a01382584a090118209076c, 0x7e8f5002040476d, 0x18603403803002320540a61402704b094120230e76e, 0x6280d01201c0288c110218876f, 0x1e63bc7a0961282086770, 0x10e024038050060045609c11c230a771, 0x2ac548a212c2404101e0380489772, 0xd701201c008a814c2807773, 0x15a28c5e01e0380486774, 0x1fe2a8530a214022843082100028a775, 0x1f63cc7a0961282306776, 0xff1fa034038050060047a0bc1642b8560aa14c290510a012c2504808c1082097777, 0xdd1ac3084b0941202087778, 0x14e2940081e0280386779, 0xd61982704b094120230777a, 0x7f8f7186034038030022c8530a41402704b094120231077b, 0x8c416c29050096108200877c, 0x3fc738aa148288577d, 0x1a004640c61582984608810c200a77e, 0xb50022f85e01e020038777f, 0x6180d00e00c560a61182188780, 0xbd1420043781, 0x2f4008b81540405782, 0x1ac310610b61682c05109c11c210a783, 0x680900e014018d616c2905108c110218c784, 0x6180900e00c6608c1102188785, 0x2d4578011540405786, 0x122024038050060045a0ac144230a787, 0x2d4008ba1540385788, 0x15a2ac5080103c0486789, 0xd617c2f05b0b41602b0520a2138230b78a, 0xd00e00c008ae158298510a011c23043082100078f78b, 0xd701201c0088810c200778c, 0x28c048ac1282384608810c078978d, 0x2440480700a00c008ac11c230978e, 0x2d40480700a00c008ac1442804708c110218d78f, 0x16a02403805006004560aa1442804908c110218e790]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x3805006004400b, 0x1c028030022b0501b, 0x240380500600450e6, 0xe90023c84e09211404870ef, 0x900a00c008ac03c0507109, 0x1e63b4008e212c2104101e01c020a10d, 0x29c008a212c2104101e028038922f, 0x971020043230, 0x4fd02600c3252, 0xd61982f05b0b41602b07256, 0x46a0c81802704908a064048935a, 0x24028030022f05a0ac14c0789361, 0x900a00c008bc16c2b053082100078b3bc, 0x1fa0045b0b4158250470881042000f012020018e3dc, 0x1460045b0ac1040780a01201c020a54d, 0x11f82f05b0ae1582900f012020018b598, 0x1e82d0560a21282304101e030048a59d, 0x1fa3b8580aa14423845088100028a5a2, 0x3d4788c21682c05109412020895b7, 0x518830022b00f01201c020862e, 0x2b45080103c04856a6, 0xa80f1983205a0ae1582a086a7, 0x810022f0560a610c07876ae, 0xd0063585e0b61682c0560a212c208b6af, 0x1e63b47281e03406066bd, 0x9d10200436c1, 0x810060045b0ac1542884508203c048b6c4, 0x830022c0560a21080780a01201c020b6d0, 0x6680d00a00c0088410420086e7, 0xf30022d8560a412c2304201e01c020b6f1, 0x2b04a0901180700a01001c03096f8, 0xa71460040f01402003876fa, 0x3f47881a028020571b, 0x2244280d0022d0560a21042000f012020018d71c, 0x3d47380d0120045a0ae1582a0530a0128230d71e, 0x23c41818024018572b, 0xe10023f05e0b61580787732, 0x768011082084001e0240408736, 0x2344181e0300485737, 0x11220c0f018028048673d, 0x17228c5601c01c030673e, 0x1e02c0560a21202304101e030048a74b, 0x1420045609c12c230674e, 0x871060044801e0200387751, 0xfd1d2394508ec1602b0530a203c040b754, 0x3f4008ec16c2c0560aa14c2880f014024020d756, 0x7f8eb1482885008c1102188757, 0xbd15e28c530180240187759, 0x8ee138238450881000388760, 0x3f45b8011742d0570a41442800f014020018d761, 0x2dc548bc1142104101e0380489762, 0xf31c63f0760b01582980f01a01c020b764, 0x2244181e0380485765, 0xc71903005a0ae1502807766, 0x3f4008b61682b0540841042000f014024040d767, 0x1ee3cc700ae1502806768, 0x8e216c28850096104200876a, 0x2b45181e030048576c, 0x24c4881a01c020576e, 0x10e2144a01e0340506771, 0x768011442804108003c0488775, 0x45e0ac144270420821000780a01201c020d777, 0x7f8ed01a00c6b09e1382584a090118208c778, 0x8f01d82d8580ac14c038877b, 0x20c408011782b05301e024018977e, 0x1262444080103c0386780, 0x358610b61682c05109c11c2109783, 0x468810020784787, 0x5880117c2f00f0140240388789, 0x394780ec17c2c0560a603c040978b, 0x3b47181e030048578e, 0x3cc77896120208578f, 0x7d8ed0022c8520a003c0408790, 0x1fe3a4710aa1482886791, 0x7980116c2b0520a212c2300f01201c020c792, 0xa2140250480841042007793, 0x4b8870020384794, 0x468810022284795, 0x9912a21c4f01e0380387796, 0xff1ec3d05b0b41582887797, 0x3fc7e8f71762e4598970022885009c134238450841042000f0120200195798, 0x4e8950020404799, 0x5b8a7002038479a, 0x2744a801120040579b, 0x1fe3f47b8bb1722cc508011382684908e1142104001e028049279c, 0x2245b0b015428848082020028979d, 0xa10023f0760ac14c038779e, 0x1ec2d8560a212c2304101e030048a79f, 0xfd1e62f4008b41502884708a1082080f01401c020f7a0, 0xed0023c05b0b01442104108003c048b7a1, 0x24c4880111403857a2, 0x3f47a8b01582a85101e03004897a3, 0x2f4518011580780a01201c02097a4, 0x3c0750901182284101e03004897a5, 0x1f63dc7009210c20067a6, 0x3f4718011f402057a7, 0x3dc7981a01c02057a8, 0xf70022484308001c02077a9, 0x21c4281e03405057aa, 0x1662c40d01401c02067ab, 0x1622940d01401c02067ac, 0x25c4981a01c02057ad, 0x2744881a02802057ae, 0x254048011d83985a0ae1582a0530a0100018d7af, 0x1fe38c700a814c28067b0, 0x798f11782b80d01401c02087b1, 0x116c290510a01040780a01201c020b7b2, 0x1760045e0b2158298500921040780a01201c020e7b3, 0x2444281a02802057b4, 0x568810020780a01201c02087b5, 0x5e8ad0020780a01201c02087b6, 0xb71662b40d01401c02077b7, 0x8b01582584808c10c03887b8, 0x7889c1240680a01201c02087b9, 0x418011602b05109010c0780a01201c020c7ba, 0x7e8e100207847bb, 0x2dc540a01302384408003002097bc, 0x7889d0023d85e0b61482480f014024020c7bd, 0x2a4570a013c2384208003c03897be, 0x17e2ac5909210c20067bf]
private def patchWords1_1 : List Nat := [0x1e60047b0b61582904b08c108078a7c0, 0x798e50023c0550a41442404608603c050c7c1, 0x588830022884909010c0780a01201c020c7c2, 0x204008bc1582584608603c03897c3, 0x3c47281a02802057c4, 0x39c7281e03405057c5, 0xa31782b04e0921182180f01c024038b7c6, 0x3cc768011082080f01201c02097c7, 0x8f016c2c05009612020087c8, 0xf70022c8530a001c02077c9, 0x788f61382584201a02802087ca, 0x16e2bc5301802401867cb, 0x126204008f61602b0530961202080f014024020e7cc, 0x498810023d85e0961202080f014024020c7cd, 0xf11782c84b0901040680a01201c020b7ce, 0x1fa38c518ec1582a05301801c020a7cf, 0x4e8011602885008202802087d0, 0x2d8580a41442584101a02802097d1, 0x45b0b01482885008202802097d2, 0x568011040780a01201c02087d3, 0x13c2480f01802804867d4, 0x871682b8560a811822077d5, 0xcc1902d0570ac15029877d6, 0x3c4568011ec0780a01201c02097d7, 0xaf0023d85e0b61482885009c12c2300f014024020f7d8, 0x1ee20c008921000780a01201c020a7d9, 0x830023d8780bc16c290510a01000780a01201c020f7da, 0xb71522945a01e02804877db, 0x1ee3c4008b415c2a05001201c018a7dc, 0x2d85a0a41442584101802001897dd, 0x7b8e700203847de, 0xc701a004640b415c2b0540a011c230b7df, 0x6801190318560a814c28087e0, 0x3d87a0961282304101e03004897e1, 0x7b8f11d63940780d0063005b0b41602b0550a61442804708410420147e2, 0x12e004540a61402704001201c018a7e3, 0x12a23c5c0a603001867e4, 0x1f82a8520a213c2704301e038018a7e5, 0x7e8f10022d0540a003c04087e6, 0x7b8e31d8398700ac1502985001e038048c7e7, 0xd701e0240088e11020077e8, 0xb30120047e0ee1782d0570ac11c2204108003c040f7e9, 0x3d4738d70120044a08810c20097ea, 0x16a2945301802001867eb, 0x12e2244280d00204867ec, 0x25c4781802401857ed, 0xb71660045708e11020077ee, 0x7e8eb0022704908a06404887ef, 0x3dc008fc1102184001201c01897f0, 0x47e0f61782d8560a403c04097f1, 0x3fc738e01082084001e03405097f2, 0x23f0770e41782d85608e1082084001e024040e7f3, 0x3d4738941242181901402401897f4, 0x5d8b315e2a41989a11c22087f5, 0x38c598a31d83a0560a603c04897f6, 0xb7166034008ae1582904a08e1042000f012020018f7f7, 0x1fa004700bc15c2a8520a210820840012020018e7f8, 0x1ee3f0730e01102184001c024018a7f9, 0xb51662bc5301802001877fa, 0x950022f0570a402001877fb, 0x14e2945a01e03405067fc, 0x3dc7781802401857fd, 0x7e8f71522844b8011cc2f05a0821000780a01202001907fe, 0x7e8b3146004560a61282084001e024040c7ff, 0x1de3f07b0f412c2504101c024018a800, 0x1ee3ac6b80d006004560aa1442804608a104200e801, 0x6680d006004510a01042008802, 0xfd1c6004660bc1582885009c12c2504808c104200f803, 0x47e0bc15c2b0520841042000f012020018d804, 0x47e0ee1782b8560a403c0409805, 0x3d4778180200185806, 0x7b8eb01e330570ac1542704b094120230c807, 0x3c048050060045e0ba15c2b0550a4138258460841040791808, 0x1fa0045b0b41582885008e1102000f012020018e809, 0x22d85a0ac1442804b08e1182200f012020018e80a, 0xa71020045e0ac11c230780b, 0xcf1983204a08c110218780c, 0x3f4798ef1d2024028cc1782c8570ac1482504708c110219180d, 0x6680d00a00c008a4144280880e, 0x47e0ee1382384608403c040980f, 0x3d87a0b61682b05101e0300489810, 0x1de2d85a0ac1440780c012020018a811, 0x254008fc1dc2384601e0200189812, 0x3d4738cc1682b0530941182189813, 0x7a80d0022d0560a614025046086100018c814, 0x39c728011682b04a08c03c0409815, 0x4770ae1582804708c1000789816, 0x12e21c418011300786817, 0x22d85a0ae1582885009611c2300f012020018e818]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x280300207840eb, 0x1fa014018011d820860f0, 0x5006004760b615820870f4, 0x488bc16c2904b01a02802080f6, 0x28030023b05e0b616020880fb, 0x448011ec3d0710a41442804a01e024040c0ff, 0xd701e004570a011c2007101, 0x3f4028030020785109, 0x8d002290510a003c048710b, 0xe516225c428011f83b05f0bc16c0500900c010018f110, 0x1d22b4008fe1f83e87a0f01d82f04b0821000500900c0100192111, 0xdf00a00c008a4144280715b, 0x116c290510a010820871b1, 0x8d002390710e010407871b4, 0x8d17c2f05b0a413825871bf, 0x578050022f0520a214025041012010018c213, 0x88050023f0760b612c2080900c010018c231, 0x2c45281a0280205235, 0x728851d82300f01a0280208241, 0x1fa394528ec1682b00f01a028020a25d, 0xf11223d84b01a028020725f, 0x3d4738b315a2a44a09210c0500900c010018d276, 0x9803014020435a, 0xf71f03980c012010018735e, 0x16e2b4528010100186360, 0x16e2b4518010240186361, 0x17a2bc5181802401863bc, 0x4e8971122140088c02404083c0, 0x1020045e0b615807863d3, 0x29c5281e03405053dc, 0x3b47280103c04853e2, 0x294560901182180f01a02802093e4, 0x390700ae1482885001802401893e5, 0x3fc728c502a0146d09e13425093ec, 0x2c44b8050023f0760be1782d8510a01040500900c0100191426, 0xc81802d0570a814c280742a, 0x9b12e2144400c0100187448, 0x1762dc5e01c024018644c, 0xe917e25c428011f83e87a0bc1642080900c010018f450, 0xfd1c20043451, 0x3c0720e21c02084001a0280209457, 0x16e2a4790ea0240286459, 0x5e8b1136224428fc1382400f01c020018c4ab, 0x4889e1382500f01a02804884e4, 0x1fa3ac760140180206589, 0xf712e00472084024018758a, 0x17a2ac56014018020658c, 0x3f4528011ec3b05b0ac020018958d, 0x13a20c008ee1c838047088010018a59a, 0xf71d23947a01e028048759e, 0x7e8e919c3304e08e11822085a3, 0x13625c428ee1d83a84700c010018a5a6, 0xe51d83a00a00c01001875aa, 0x3bc5b0b41602905101802401895b5, 0x488fc1ec3904b01a0280208630, 0x1d639c7e0be1782d866af, 0x538950022f05608e1182200f012020018c6b0, 0x7b8e712e214008ec1d42e80900c010018c6bb, 0x6b8970120044a08e11020086c0, 0xb515e0045e01202001876c4, 0x45b0b41482885008202001896c5, 0x6680d00a00c6b0b614828886cf, 0x7e8e91ca034008ce13823846088108200c6d4, 0xbb1662a41980107002076d7, 0x2f05b0b01582584601a02802096d9, 0x26c4b8851e83c80c01402401896e7, 0x3f4008e21202084001e02802096ea, 0xef1d82d85a0b01582880f018024018b6ed, 0x798e91922e45680900a00c5e0b2154290c6f6, 0x971122140f018028048770b, 0x408011f83d8580a61402304201e028020c73d, 0xa31060044601e0240187756, 0x254008ee1682885008e1182200f012020018d761, 0x254008bc1482704b0120200189766, 0x7e8eb0022704708a05c038877e, 0x8ee1d83a07008e1100788790, 0x7180115c2b05401e0240188798, 0x2f45889e1382401f01e03804097a1, 0x15e28c5e01c02401867af, 0x2cc578a212c2404101802401897c1, 0x2dc5781802401857cb, 0x3f07609c12c2384601802401897dc, 0x3bc760b61682b00c01202001897e2, 0xa31702c00f01802001877e3, 0x891782b8560aa11c23077e9, 0x116c2d0510a012820877f8, 0x7e8011c42504108003c04087f9, 0x19e31c6109612820867ff, 0x9710e2145d0ae1542387801, 0x1e63a4700b01442806803, 0xe31060047001e0240187804, 0xcc1902504708c110218780c, 0x1ea3c46b0cc16c2d0580ac128230a80d, 0xbd012004570ac1282084001e020018b80f, 0x5b8b514a0045e0120100188814, 0xf51e23ac068030022d0580ac15428850094118208f818, 0x12e224590aa024028681d, 0x16a29454018010018681f, 0x254478180200185820, 0x3bc718180240185821, 0x5e8b71522040089203c0488823, 0x3c05f0b01542980f0100140189824, 0x47e0f217c2c85501e0240189825, 0x2d408805002290510a012c24042080024018d828, 0x768e1002078482a, 0x778b61682880c012020018882f, 0x6480900a00c6b0b61482888830, 0x668c502a0146409a1282208831, 0x1ea3a47281e0300406832, 0x8ee1d0238460881000788834, 0x768011482885001e0240408835, 0x1fa3ac5b8a71b43386609c11c230a836, 0x2a03c018c01682b8510a011c200a837, 0x254008b41482885008e1182200f012020018d838, 0x708c101e3d0710ba1682b85109a128238c839, 0xce1882f0570aa148280783a, 0x3a47181e038048583c, 0x3d472818020018583d, 0xd01982584808c114218783e, 0x1d23944f09003c0406840]
private def patchWords2_1 : List Nat := [0x8d002290510a01040787841, 0x2d4528180200185843, 0x2784e0941200f80f01c0280409844, 0x951e0380570a41402104001e034050b846, 0x3b0740b415c2b0540180200189847, 0x3945e8a51d82b00f01a0280209848, 0x3cc778ec16c2c0560180240189849, 0xef1ec3b05b0b41602b05101e030048b84b, 0x2d4578ac12c24046018024018984c, 0x14a0045c0a8010018684e, 0x2bc51801024018584f, 0x8d016c2c0500961202008852, 0x13a254580ac1542306854, 0x2b8520a2140210400180240189855, 0x951c02b8520a01082000f01a028020b857, 0x4a8811f82a8520a21382104101e038018c858, 0x3bc738cc15c2b05308e1182189859, 0x394760901182180f01a028020985a, 0x5e895102004520a01180780a012010018c85b, 0x5e8b50020404861]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x17a2d41901802804805006008000a036, 0x2d0530a41401000a006008000905d, 0x2f4418860300005064, 0x2fc5288c1102185066, 0x1362d8580ac11821809006008000a067, 0xf51e4380090060080007068, 0x5e8b51060cc16828030000806a, 0x708091f43b8710b61602885009a11c2200e018014011006b, 0x5a8a7128230440860580a0806d, 0xd701201c4c08810c20070e4, 0x14018011d820850f4, 0xaf142034048031ac2f05b0b01582905101e030040f0f9, 0xfd1f23b4700a414428070fb, 0x3f4008fa1f00205106, 0x8300e000310e, 0x17a2b4528010100186110, 0xe717a2dc528011d80500900c010018b111, 0x17a2dc51801010018615b, 0x13a254418b81602a861b0, 0x3bc710b61682c05101802401891d7, 0x788091dc2684708803801081d8, 0x1c20247d0b61602885009a11c2304408603c0600a00a00c01121db, 0x2f4598871682b85608e11822091dc, 0xe21c02d0580a414428071dd, 0xbd16621c1982d1682784708c1100a00f018024018f1de, 0xb51582a04708c11021871df, 0x1e23bc7001402400061ee, 0x3d4728b41482802001400800091f4, 0xf21c00500900600800071f6, 0x2dc598ee1d03805001802401891f8, 0x5e0b807831fe, 0x138340640780a01201401081ff, 0x136230430360600b009006008000a203, 0x7e8f517c2d02f03e03c0508204, 0x2f4578950660b45a0b21582784b08e118228440840500600900a00c0015209, 0x5e8af1560bc078b41640c00c01200c000c20b, 0x1322147a0ec0280306213, 0x9a11c2304508401c028721a, 0x2e85b0b41602905105a0ac108921d, 0x3ec708f012c2404601200c0009221, 0x25c448011300485231, 0xec1d42d85609611c23045018024018b25a, 0x83016000325d, 0x384598f01c42e8540a214026847088030048050060080011298, 0x8301000032bd, 0x3847e0ee11c2304401e01c0109340, 0x15a2944f09803c060635e, 0x54048071ac2f04a09211822043080014000d3c1, 0xf71e63d00d01401802073ed, 0x3f4768e50020205426, 0x1622bc7a0f20280486428, 0x508071602684a08e118220430800280480800c0140010436, 0xbf14a28c5e01c0180187450, 0x2504908a10c0c80a01201401894ac, 0xb11782504608803c0680c01201c010b4af, 0x1662b45081e0340606538, 0x3cc598a700e3805e0b6144230440861000600a0120080011556, 0x1ea3cc788de17c2d0590b013c240a58a, 0x1ee0047c0120100186599, 0x4e89500226845a6, 0x2c85009c1242280a01201400095b8, 0x2d4538941242181901402401895c3, 0x2dc4180f1cc2e85a0b015428850086030000d5cc, 0x1f0388550a41442784c01e010018a5de, 0x9cfe0340500500800c000860a, 0x4fd0273f83669, 0x2d4558941242281901402402896aa, 0x2844e0961180780d01802402896b7, 0x5f80116c2905108a10820886bb, 0x654478a01242304501a0280480800c014000d6bc, 0x17e28c5e01c01801866e8, 0x9712621c5d0ae15423876ed, 0x5089d13c2404708c03c0500800e018028c6ee, 0x6a0bc4c09010c09866f4, 0x7e8e01602b0550a21282204001e030048c702, 0xe51f02784c08803c0207706, 0x3b47081e034060570e, 0x2db8a914e296dd0b803c0608714, 0x3f47c899016388550a213c2704708c110000d71a, 0x7f8eb016000471c, 0x2f455814010000571f, 0x3dc7081a030028572d, 0x2b45281e0340605733, 0x1fa02c780e6020000673a, 0x5b8ab0160004740, 0x16a2ac4e0860380186741, 0x1fa3847401a0300206742, 0x588a51282304401e0340608747, 0xed1382584a0901182200d0180240400700a008000f74d, 0x5b715a03401dba17c2f05a01e030050b754, 0x708bc16c2b00f01a0300288757, 0x3c4778e01382380a01201c000975a, 0x548f61e03885f0b603c0488762, 0x1fa3d47f01e0300406767, 0xbf14602c4e09810c0007777, 0x2868350562604808603c0388784, 0x16dc0d811b74060578a, 0x16a29c5508e114210678b, 0x1fa3e4710b4144280679c, 0x8b10e2045f0b616827877c0, 0x1fa3840f01a03002867cc, 0x29c518a811c2304401e03004897d8, 0x3f47c81400400057f3, 0x1f02a8520a213c2604301e030018a7f4, 0x11e20c4401801001867f7, 0x162284038921140780a012018028a7fc, 0xa301e2384608803c06077fe, 0x3fc7580800c0005802, 0x7e8f91602885001a0280208807, 0x2f05209c12c238420180240189808, 0x3fc7c0e2154290510180100189809, 0x7a8f101a00c6b0b61682c0560a2128230c80d, 0xf91de2e4720e216c288780e, 0x3f47c8b41442805819, 0x16dc578a714b6e85c01e030048981a, 0xfb1da2fc538f61c42a85108e118228b81b, 0xfd1f03a80d018020028781c, 0x3fc710e01542905100800c000981e, 0x718fc1382384301c01c0188822, 0xe30162384608803c0487826]
private def patchWords3_1 : List Nat := [0xe31f02704708810c0700c00e010018b827, 0x3f47d8f41d03880d0080040009829, 0x7e8ee11c2284400e014020882b, 0x3ec7b81200c000582c, 0xf41e038870008004000782d, 0x16dc0d80db74060582e, 0x17a02c580a60200006833, 0x5f8ad1c83887001e030048883b, 0x778e31c02204308003c048883e, 0x7e8f91602a851014010000883f, 0x1de2cc710e01782d84e08e0300500900e014000e842, 0x758e11382584601e0340608845, 0xad1782c04608810c2000d0180240400700a008000f84b, 0x14e2947a0e21c02d85101200c000a84d, 0xf31e83b04b0941182207850, 0x3ac4f09c12c2500800800c0009851, 0x5189811c2304401e0240208853, 0x3f07209c12c238420180240189856, 0x4488311c078485c, 0x13a2445f0ba168278685d, 0x3dc778e011021840018024028985e, 0xf91d62784b0940240400600800c000b85f, 0xb71542804d08e1140600901000c000b860, 0x3f47589c12c2300d0140100009862, 0x1662c45608e1182206863, 0x9d13621c770e41c02387864, 0x2dc5580800c0005865, 0x16a2bc558981202186866, 0xab1782784e08e0100007867, 0xea1782884e0961182284301e03406009010014018f868, 0x598a31582384608803c0488869, 0xf90263e87501a014020786a, 0x3fc768f41c428850018020018986b, 0x1062704701e01c030686c, 0x788e01282384001401c000886d, 0x5f8ad15229c1f80c010018886e, 0x4e01a02804005008004000886f, 0xfb1e22504708c1000500900e018000b870, 0x2f45081a0300285871, 0xfd17a3c0700a21402200800a010000b872, 0x1f63c0710b61602a85108810c200a873, 0x7f8e31c02204308003c0488874, 0x3fc7588810c2005875, 0x588ac1282300e01401c0308876, 0x17e284580100180286877, 0x16201c5f0ba03c0506878, 0x16201c5f01e0280486879, 0x478be1602780f014024040887a, 0x5a8b315a2ac4a0921182280a012018028c87b, 0x2704a08c1140b00e014018028987c, 0xa1a0d44c0901142180f01001c028a87d, 0xad1782c850012008000787e, 0x14340389e1242401701e024040987f, 0x1589e1240d0190140240008880, 0x1201c580a614024047080028000a881, 0x3fd0220240a00c0140007882, 0x2684a08c1000d00d0140180009883, 0x598b100e2b85008810c2000f014024028c884, 0x264418ee1d82704708c1142209885, 0x384048ee1342384608803c0600800e014010d886, 0x2704b08c1000680c0120140009887, 0x7089c12c2300f01a0300288888, 0x5e8b3140240440861000680800e014000c889, 0x7e8991063b87608c114220888a, 0xa91702c80f018024028788b, 0x2f4598b11342504401c024010988c, 0x17a2d40481a030040688d, 0x1662bc780e21c0280688e, 0x16a29c5e01c01c0106890, 0x2f0570ac1182204301e01c0109891, 0x20c408051682885001801c0009892, 0x247709a11c230440800300400700a008000d893, 0x10e2144180711c0786894, 0x1662e0580aa1202304501a030028a895, 0x7188e1182200f0180240188896, 0x598a311c2304401e0300488897, 0x51342384608a01c0287898, 0x5e8b51400600800a00c0008899, 0x3d47081c0300400700a00c010989a, 0x2f45188e1182200f018024018989b, 0x17a28458018020028689c, 0xa71702c00f018020028789d, 0x9b1182180e010018018789e, 0x7a8e71e03885d0aa1442584808c0300480800a00c011089f, 0x7d8e712c2404601200800088a0, 0x9b10606c5d0b415428843018020000b8a2, 0x13625c4301200c00068a3, 0x3b4708be1742e058a4, 0x48ec1cc2404608810c01088a5, 0xeb1e03885b0b014428078a6, 0x3ec710b61602880900600800098a7, 0xab1e0388580a21400600800a00c000b8a8, 0xe71f43885d0b415428878a9, 0xeb1e83885b0b414428078ab, 0x9d1742b8540a011c22078ac, 0x13a22c5a0a814022068ae, 0x1fa3ec580a002000068af, 0x5b8a91f83c85001201400088b1]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x1060002037, 0x780c80f01200c0106038, 0x380640780c0120140187039, 0x8311c2280f01201c0187040, 0x2b40880113c2604b0921202104001e01c020d045, 0x438830122404708a03c0388046, 0x9e1342604a08e07c0e87064, 0x16e2cc0088e1102006067, 0xe10022d856096118078706a, 0x1062384501e01c01860fd, 0x5c81300e2c84102, 0xf31da04c00896108208710d, 0x2cc0880112c2404708c1102104001e01c020d10e, 0x320244e08e11807861bc, 0x3d47389410c2001001400c00091db, 0x16dc0880913c2684701e03003891dc, 0x380600780c01001401871de, 0x7e8fa1c42d8580a2134238450880300500900a00c0010203, 0xfd1ea2f85a05e03c0507204, 0xff1f43b84d08e1142207209, 0x3913c2684a08e07c0e8720b, 0x254438290122784703a06c0c01701e030028d223, 0x166004560961202384608810c038a224, 0x1ca2744180e010018625a, 0x17a2d4590180240286260, 0x9e1300780d0180240407267, 0x728b90262c8426c, 0x1342384403803c06009010014018a273, 0xfd1c20340489a11c2200f018020028b27c, 0x1702684c08803c06009010014018a282, 0x330523e87709e13423844012014010b284, 0x7a8ae148238420180200188288, 0x7e4002297, 0x26c438330522784602c03c0489298, 0xe50022784c0961202384608a1102100f01401c020f299, 0x9c11c2304508805c0b0729d, 0x1300e00032bd, 0x1d4390710e01782d85608203c06808008004000e2fd, 0xbd1662c45409a11c220733b, 0x1062584808e1182180f00e010018a33f, 0x7c8b90262c84340, 0x1362444301c024018634a, 0xb315c2a04d08e118220734d, 0x528011202304301e0280208353, 0x7e8e117c2e85c0a812c24046018024028c355, 0x2cc5682d030048050060080009356, 0x2e45b8bc1442784d096128238460881000600901000c0011363, 0xbf17a2cc5482903c0487368, 0xb81640780c012014018736c, 0x2804a08e10c2000a00e00c000936d, 0x2e4528b612c25046018020018936e, 0x720bc4b0941180b06373, 0xb81600780c0100140187374, 0x2cc5782f01e0240c00a00c000937a, 0x250470861000800a00e00c000937b, 0x1782b04a08c0380500800e018018a37c, 0x2f45089a130228537d, 0x2504608a10c0b00a00c014018937f, 0xad0660b40c8091242284301e014018b380, 0x4710a41442804e0961182180f00e010018d3b5, 0x871062604908e1142104001e01c020b3cc, 0x728831302384501e01c02083d0, 0x23904908e1102184208001c020a3d6, 0x3944c0901182180f01a02802093dd, 0x3c0730a61402484808810c20093e0, 0x7b8011c82484208001c02083e8, 0x13a25c4580800c0006420, 0xb6e2e8550a20140086430, 0x98b014425848082100028843f, 0x15a2844f09803c060644e, 0x568a11780780c012020038848f, 0x5e0ae1182204301e01c010849b, 0x238400320400500900e00c000949c, 0x3d0710ba16c2d05101200c00094a7, 0x5e0b21182204301e02401084c3, 0x5f8b91420844f09803c06084ca, 0x518ae1382384401c01c02084cb, 0xac1502504708c11021874ce, 0x1f23d41901802804805006008000a4cf, 0x28c0089c11c2204300e01001894df, 0x2dc5989a11c2304401802401894e2, 0x1662c44d08e11822064e6, 0x1782c80f01200c01064ea, 0xf51ca2784c08803c0207502, 0x7f0ee1342384001a01c0008533, 0x3a4048fa1c42d8580a21342384501800c010d535, 0x1ea2045e0b61582704601c030028a543, 0x3f4008e21602885001e028020958e, 0x2f85a0b013c0780a012020038959b, 0x394428131d805055a2, 0x738e30263f045af, 0x98f21c02484308410005085bd, 0x7e8f71622844988710604c008f01782d8590ac14823105c4, 0x17a2e4098fc1d82c852084104008a5ca, 0x558a71782e85809e03c04085cc, 0x3945c8150263b0730e215820895f5, 0x2dc598ac11c23044018024018960e, 0xe91f03a80c012020028760f, 0x8ee11c2284401e01c0208628, 0x1fa3bc5780f1c42d8580a203004805006008000e629, 0x660bc4b0901180b0662a, 0x26c498b61602b04601c024010962b, 0x798f10263b84669, 0x2c47e0f21c82c80d01401c0209682, 0xd701e0244d08e1102007693, 0xfa1dc2784d08e1142207695, 0x3fc740aa1482885008c11021896b9, 0x2c4500921082000d01401c02096d4, 0x1f83b85e0ae1582900f01a030040a6ed, 0xb513a254580ac11821876ee, 0x7e8ef1c42d8580a20300500900a00c000c6f6, 0x798ef1943104908e1142108760, 0x1de390710b61602880c012020018a785, 0x2dc558a0130238440800300209792, 0x4388302627047a0, 0x3bc5b8a914a274438011f83d8790e411c2204208001c02117ba, 0x9310204c038b615823077be, 0x8e416c2905009610820087c0, 0x1de38c7309812421867ee, 0x2e45983902a0245e09a1282384608810c2000800a00c0011801]
private def patchWords4_1 : List Nat := [0xe113a22c008f61c82d84f09812c2204201e028020f80a, 0xfd1e63bc748d30260344e08e118220b80c, 0xf61e03b0720b61582584201a028020b827, 0x3a4728c501a01c0288c1102189828, 0x8fc1ec3b0720bc16c078882b, 0x8f01d8398720ac1302584908e1102104001401c0210831, 0x1f23b44e89b10e0047209211c2104001e028008e839, 0x263c8780e41c02c850090100050a846, 0xfe1ec3c0760e216c2c0784a, 0xf11c83804908e108200784c, 0x1e63c44708801c020685d, 0xb114201c7b0f41d82f85e0b6028038b860, 0xb70023c87209211c2204208001c020b86b, 0x1de38c790b8164298686c, 0x17a2e4528941042006878, 0x17c2e85c0b203c0606885, 0xb914a2c8530120100007886, 0x1e604c4b090118208688f, 0x3c85e0b41642a80e0140240289891, 0x3f4728bd1723980f01a0100189892, 0x1c7d0f803c02058a1, 0x728830262f0590a410801888a2, 0x98c416c2c85209612421088aa, 0x17a2e44a08202800868ad, 0xf31062040980712023878b0, 0x98071f438848b2, 0x1c604c7e0bc14c01868b3, 0x1f63cc7b09612023068b4, 0x7981300e3e848b5, 0x4b8130023e0770e811822088b6, 0xf31c604c038b212023078b7, 0x11642904e09210820078b8, 0x4590ac14c2704908c10c20098b9, 0xb702601c5809010c20078ba, 0x4688102627848bb, 0x3ec7989302623058bc, 0x38c098011f83b84708c11020098bd, 0xf716e04c008f216402878be, 0x1722840089c12c23068bf, 0x768e502601c48c0, 0xed1ca04c38c1, 0x738810260047b0f21d43905a0b01442804908402800908c2, 0x2e4538a30262f058c3, 0x8502601c580ac12c23078c4, 0x1e22c4098f216405068c5, 0x1fa38c7301801001868c6, 0x910262f0590a410805078c7, 0xe514a04c760e615805078c8, 0xe51f00780d01001001878c9, 0x718b90263e0720bc14c01888ca, 0x7c8e71c604c48cb, 0xf51fc0700c01001c01878cc, 0x7f8130063f0730a214001888cd, 0x26c408bc16c2b058ce, 0x13a22c7a0e802802068cf, 0x47b0e41c43805e0b61042000f01a028020d8d0, 0x11f83b0720bc16c2c85201a01c020b8d1, 0x3fc538fc1c83885e0b21482880d00e010018d8d2, 0x10604c5e0a613801868d3, 0xa8131c428848d4, 0x3e47b8e41642905001a01c02098d5, 0x830262f0570a814c01878d6, 0x2dc4e8831502804001801001898d7, 0x97026004590a614020078d8, 0x778b70260047e0f61c83885e0b21582a0530a002801908d9, 0x4c720e21c02f0590ae1582a0530a0104050d8da, 0x7c8e31fc3980e00e01001888db, 0x98011ec390710bc16429850082100050c8dc, 0x1fe29c720e21642b05101a0280380600800c000e8dd, 0x10604c7e0e613801868de, 0x1c8388700bc16c298410800340500700800c008e8df, 0x738e01682b85001401c00088e0, 0x17a04c5b0b414828850082028008a8e1, 0x3f4718131dc00058e2, 0x1f2384720bc16c29068e3, 0x27d8151602985001e01001888e4, 0x1c604c7e0f81dc01868e5, 0x16a29c770ea1c829068e6, 0x13a2547c0f01d424068e7]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x262082007, 0x1222040081202003860ef, 0x29c098f617828850fb, 0x810022a04501202003870fd, 0xb90262c83102, 0x1d6384658150162784b094110200a103, 0x394098f61782985106, 0xe30022b05409c12c2400f018024038b109, 0x7e8e71c604c410d, 0x728990263a04151, 0x6180f01a00c650ae1582a88161, 0x12604c7b0f01d82406168, 0x1f63b45d8a71463d8720a413c2684c09411c0f80f01801801921d4, 0x1fa3a44808a02002861df, 0x7e85d0022a85108202000881f2, 0x5f8a90022080901001c01081fa, 0xfd16604c7b0ec14c2887204, 0x5f8ad15229c3f8ec1d0398821c, 0x45b0b4160290510a0104200921f, 0x263d8760bc144270622f, 0x538a30262f0424f, 0x25c4580800c000526c, 0x36020226f, 0x5b88b1482784b08403c0600900800c000c29e, 0x2a45288b16c0500900800c00092ac, 0x2b45081e03406052d2, 0x1222f0590ae1480700d014024020a2fd, 0x1fa3ec758140100006340, 0x12a2445e0a4038010637e, 0xf70260047209210005073aa, 0x1ca3f84f09a1280780c010018018a3b5, 0x7e8eb1862dc5380f01a00c570a41382404708c10c21103d2, 0x10a04c580ac14c05063e8, 0x1d62fc528b615c0600900800c000a420, 0x778e51162784b09403c0600900800c000c432, 0x2bc53896128208543f, 0x5f8b714a0600900800c0008447, 0x26c4b81200c0005448, 0xfd1d638c4e88b0280207476, 0xbd1662a44580f1542905100800c000b49f, 0x273e024d0, 0x7e8f117c2f05805e03c04084e1, 0xef1c60047e0ac1502580f018024038b4fc, 0x22c5b0a613c2180a00800c00094ff, 0x2ec5b81200c0005532, 0x1ca04c580ac14c0506538, 0x528ea1c42d85508a1040780c012020020c565, 0x5d8b10362f8456b, 0x7b813002390700b014c2804e092108050c5c0, 0xb71782b00e00e01801875ca, 0x1fa3ec710b014428065f4, 0x3b0750e21582a84501802402095f5, 0x1020047e0120200386626, 0x1020044c0120200386627, 0xfd1d02a050018010000769f, 0xbd1762dc4808602001876ff, 0xb714c2800900800c000770c, 0x728bb14626c098011702c0530a0120050c714, 0x3bc718b8164298571a, 0x5b8b3026050471c, 0x7f8eb1ca38c2f8aa148288871e, 0xd8fc1ec3b8720bc1480608723, 0x3f4758b41502805755, 0x9311a2044f01e0340607759, 0x2dc528a1026078579b, 0xe3102014008a812421041018024038b7c7, 0x1322545e0a403801067f0, 0x38c598a31582980f01c03004897f6, 0xa51c82f8570aa12c0600900800c000b7f7, 0x1ce06c7b0f41c4380550a4144250a809, 0x4e8891602a85101e0380488813, 0x12a214440180100186815, 0x116c2c0510a01202087818, 0x1522944e8b612c0600900800c000a81a, 0x3c0760b61602b05500800c0009829, 0x9d1223905b0b415c2b0540961280600900800c000f82d, 0x7e8130022c0500901000508833, 0x390710ae1582a84b0841000600900800c000d836, 0x394528f61e03b05b01e010018985f, 0x5288516c2580f018010018886e, 0xa512a2140f0180100187872, 0x8d10204c38bb, 0xe314604c038bc15c26078c0, 0x2ec5281001801858d2, 0xbd16e2980900800c00078d3, 0x1f6384720bc16c29068d6, 0x16e2a4528fe17c0600900800c000a8d9, 0x5e8bb16629c1d81c02401888e8, 0x264418131dc3a058e9, 0xef1c43805a0b014428078eb, 0x1f63e47281001801868ec, 0x1322045e0b615825868ee, 0x2744581401000058ef, 0x3d87a0e41c42584101802001898f0, 0x15e28c0e01802401868f1, 0x274418f81d42d0540a003002898f2, 0x2e4568e41c43805101e03406098f3, 0xe51f42f85d0a803c02078f4, 0x1ca2947b0ec16c2880f012010018a8f5, 0x3c4728fe17c2e85a01802001898f6, 0x14a2f85d01e02802068f7, 0xe51c63a85508a1082080f012010018b8f8, 0x1fa3947181e01001868f9, 0x3e87a0e81602a8520a211420898fa, 0x254438ea1c83884101802001898fb, 0x362e85b0b414425068fc, 0x48011dc3a0700b0154290510a012c2404101e02401908fd, 0x1ea2547f09c12c0780c012020018a8fe, 0xed1fc3885f0ba1682b8420821000780c012020018f8ff, 0x25c5d0ae1542280c01200c0009900, 0xf51da3f85f0ba15c0780c012020018b901, 0x7d8e51fc0780c0100180188902, 0x718ab116224008a41442804601e024018c903, 0xfb1e03b04b0901182187904, 0x518ec1d02304401e0300488905, 0x39c718fc03c0385906, 0x1c63f87e01e0240386907, 0x2444481c0240105908, 0x2d4538011740385909, 0x418ec1d02b05401e030048890a]
private def patchWords5_1 : List Nat := [0x12a21c4200e014010690b, 0x8f01d83987009010c078890c, 0x1322547e0ee038038690d, 0x718b5146004760e81cc2b05401e030038c90e, 0xf51de38c008ac1502580f018024038b90f, 0x38c5a8a30023b0740ac1502584801e030038d910, 0x718a30022b05409010c2000f018024038c911, 0x4c8970022a0530a01340388912, 0x5b0aa1482884200800c0008913, 0x12222c4489c03c0486914, 0x7b0b61602b05109c12c2100a012010000c916, 0x871ec3d0720e212c2087917, 0xb7102004740e21582a00c012020038b918, 0x8b17c2f05309c03c0187919, 0x9f11a22c4400800c000791a, 0x17a28c53018010018691b, 0x7b8ba15c2a80900800c000891c, 0xf616c2b0550a41442580900800c000b91d, 0x17629c518bc12c2300900800c000a91e, 0x3dc5a8a71582900900800c000991f, 0xbb17c2b85400e0100007920, 0x3e8770ea15c2b0550a403c0209921, 0x3b4728fa03c0205922, 0x1ee25c0900800c0006923, 0x7b8bb14e2880900800c0008924, 0x5f8b11520a44f09003c0408925, 0x3f47c8f71722b41c89c12c2309926, 0xcc188380300205928, 0xe510a04c4601e0280207929, 0x70881026004492b, 0x13e22c4000800c000692f, 0x15e29c4a0820280086932, 0x15e28c0989e1302206934, 0x4c008ba1542885942]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x4c1007, 0x5188301c020401a, 0x5189c01c020401d, 0x5189c01c0004020, 0xa31380383028, 0x1f42f85d0aa1102184001e034028a045, 0x28c0089c11c0785051, 0x3fc718e10be2d0580a41442809061, 0x1020045e0b215c2a85101001c008a081, 0x768e519a06c0680313425845084104200c0de, 0xbd01e004640b815c2b0540a6140040b0ea, 0x1462345e09c11c07860ec, 0xe313a01c5109403004070f0, 0x1ee3845c8a10220245e0b61602584801800c000e0f8, 0x29c5180e01000050fb, 0x578a313e2345308e10c2000d01801c028c0fd, 0xa101e0047b0ae1582a05309c11c078b101, 0x15e27c468b21502985008e0340500800e014000e102, 0x12e224008ae1482804701e030050a106, 0x1b62d44481b0123e8710bc17425848080008000e10a, 0x1fa3cc78893122268610d, 0x7e8ee1342384001a01c000810e, 0x1fa2fc508f61d82d85a0ac018028a151, 0x64038050063205c0ac1502984b084104200d154, 0x3f4758fa1102184001e0340509157, 0x1fe3b4710841042006163, 0x1fa3d47d0ba1702a86168, 0x7e8fa1d42e85c0aa138238420800280400700c014001016b, 0x31915e2845d0b81642a05309c11c210400140200380600a00c0013175, 0x2bc5188f012014440861000780d014020000d176, 0x1ca2b4418011c42f05b018020018a189, 0x1d22cc588fe1e02f05d0a011c23044010014010e18c, 0x708a112a0247d0e21782904d084008000c1a5, 0x190123d0760b416407871aa, 0x1e23845c8a314227c468091ec2f05b0b012c2180c00600800121db, 0x1e23bc590aa1382380a00e014000a204, 0xbd164250490180280287206, 0x636270430260380186224, 0xeb1e03884b090104200722b, 0xb500e0047e0f2030040722e, 0x5e8a11382384002e01c000822f, 0x11203c058bc15c2b05409c11c2104001e034000e233, 0x2344480f1782b8560a81382384001e034000d23d, 0x1462644a88d178078623f, 0xa11642b80d00e0180287240, 0x2f85009010c2000f0140200009242, 0x3f47d8f016c2c0560060080009249, 0x5d0ae11c2000d00e014000824b, 0x558a1164078424f, 0xb516201c008fc0300407250, 0x468b21542384501a01c0288252, 0x5cb17e2ec598a11d43904f09a1302504700a008000f253, 0x900e014018a814c25844086108208b25a, 0x7709c11c2000d00e014000825c, 0x2bc780be1742a8440861000780d014020028d25e, 0x2ec598a507603c0f00a0080009262, 0xc81302000c0005264, 0x7e8f31d6064048b41642204308003c068c265, 0xd0190200280005266, 0x7d8f10380104268, 0x16a2c45609c11c2306269, 0xbf1420d01901e028000726a, 0x28c4a88d1782784e01e038018926e, 0xe0190260300185274, 0xf0190260380185275, 0xe01902a030028527d, 0xf81a03203c0505283, 0xf81e03203c0705285, 0x1482304000c000528b, 0x15029040028000528c, 0x17029044038010528d, 0x3ac5f8a10320245a0b21382384001a01c000d28e, 0x170290460380185292, 0x1602904a0300285296, 0x1c83306000c000529b, 0x1f83a07203c05052a1, 0x1f83c07203c06052a2, 0x14623c0c8091102184001a01c000a2a5, 0x2484208000800052a7, 0x2484308000c00052aa, 0x2504908002800052ad, 0x2484508401401052b3, 0x2704908403801052b5, 0x2604908603001852bb, 0x2704908603801852bc, 0x2cc518941000500700c01400092bd, 0x2604908a03002852c6, 0xf11de024008e01502985001e028010b2c8, 0x2784a09203c05052cc, 0x2784c09203c06052cd, 0x2784e09203c07052ce, 0x2c8520a000800052d4, 0x2c8530a000c00052d7, 0x2d0590a002800052da, 0x2c8550a401401052e0, 0x2f0590a403801052e2, 0xfd1ea3944480f01238870082100070b2e7, 0x2e0590a603001852e8, 0x2f0590a603801852e9, 0x2e0590aa03002852f2, 0x2f85a0b203c05052f8, 0x2f85c0b203c06052f9, 0x2f85e0b203c07052fa, 0x3c8720e00080005300, 0x3c8730e000c0005303, 0x3d0790e00280005306, 0x3c8750e4014010530c, 0x3f0790e4038010530e, 0x3e0790e60300185314, 0x3f0790e60380185315, 0x3e0790ea030028531f, 0x3f87a0f203c0505325, 0x3f87c0f203c0605326, 0x3f87e0f203c0705327, 0x164280480841000500800e018000a331, 0xda1902e85c0b415c2a0733f, 0x11e2784e08003c0680c014014000a344, 0x7e8f51602b05501a030028835a, 0x768e503c0204364, 0x7e8f512c2404601a0300288365]
private def patchWords6_1 : List Nat := [0x2ac518a11780385366, 0x12a23c450180200286367, 0xfd1e4250490180280287379, 0x3947a0e01682b0540901000780d018020000d387, 0x7e8bd1682b0550a81140500800c014000c39f, 0x5e8ad14623c0488a03c04083a0, 0x2f4560aa1140680800e01802893aa, 0x3dc7080912c2400c01000c00093b5, 0x971160540389a12824844018014000b3c1, 0xcf02203c5b0b012c24073c8, 0x28c640c01682a0530a002800093cc, 0x1ee3e07501a03002863ce, 0x1ec3d0760b41582a04b094104078a3d5, 0x7fa0540880903000063d6, 0x40102a04400c0a01c02873d8, 0x115c2904e08e10820073e0, 0x1b606c670c81782b8560a814c070a3e3, 0xa1a2fc588af1420fc48080020000a3e8, 0x1462f04e08c03c03063ea, 0x3f4708e21142104101e03406093eb, 0xb91462f05901e03801873ec, 0x17a2845709a11c2286402, 0xa1a3fc768eb1622bc1f810018028a404, 0x2868f31622bc7a0ee1582784d0900340500800e018029040b, 0x1c601c008fc030040640c, 0xfd1602a0530a012c2504601a0300500800e014000f416, 0xf316a01c008fc1c42f0580a4144040b429, 0x778e212c250410180200188441, 0xb6e06c088090300386446, 0x3f4588ac15029850096128230450840340600800e014001144a, 0x3fd17a28c478810320245f0b003c000b44b, 0x27c048b61682b0540941180109455, 0x8f11a2044e01e030040746d, 0x38c038fc0300405472, 0x254478b81602985477, 0x1fa3ac710941042006481, 0x148250320540285494, 0x150290340640505498, 0x1702903c0640705499, 0x2484003204000054a2, 0x26c4689c03801054a4, 0x3205d0b81682b8560a814c28094b0, 0x2484503205402854b6, 0xb415c2b0540a611822074be, 0x2504903406405054c1, 0x2704903c06407054c2, 0x5e8810122e85c0b415c2b0540a6034038c4cb, 0x11a2044e01e03406064d0, 0x8f1682b0540a611822074d4, 0x2c85505209402854d7, 0xaf1ec3884b01800c00074d8, 0x22f0590ae1542884e01001c008a4dc, 0x2f85905e0a407854dd, 0x13e244560a814c2704908c038010a4df, 0x2c85009210000054f4, 0x2c4548fc1e407054fc, 0xe51682b0530941182180f01a030040b502, 0x770e40340600700a0080008506, 0x2c855092114028550d, 0x1fa3847409a1302206517, 0x2d0590941240505519, 0x2e059098124060551a, 0x2f05909c124070551b, 0x2f85909e124078551c, 0x3c8700921000005529, 0x2e58bf1420fc452d, 0x1fe3cc5a8070023f05e0a6030040a538, 0x3c8750921140285540, 0x3d079094124050554c, 0x3f07909c124070554e, 0x3f87909e124078554f, 0x3c8700b2140000555c, 0x3d0750e21742e05409612820840018020028d568, 0x1f23847b0bc16c2b0656b, 0x3c8750b21540285573, 0x3d0790b4164050557f, 0x3e0790b81640605580, 0x3f0790bc1640705581, 0x3f8790be1640785582, 0x199f00783596, 0xf61d8390710b61582584101e034060b59f, 0x7fa2f4408190122b04a01e034000a5a0, 0x25c4788103002855a2, 0xbb1662945083b00800075a7, 0xe315c2b05401e03001875af, 0x16e2845d0a803406065b1, 0x122b8560941000500800e018000a5b3, 0x13e22c560a814c23065b6, 0x2444788002800055bd, 0x8f0022404501001400875c0, 0x120045d0b41582a04e0961282404608201c010e5c4, 0xef1c43804909010000075c5, 0x3f4528a101e0145d0ae1582a04908a1102104001e03400115c8, 0x3b4710be1742d0570841042000f018020018d5d6, 0x3c0710961202084001a03002895e0, 0xf21642483604, 0x2d45880101c010560a, 0xe51c43804b0941202084001a030028b60b, 0x1e0380680a01001c03005006004000b60c, 0x30a0542616, 0x18530c0503617, 0x1873100503618, 0xbf1762a4038011e8388700bc15c2905009410c040f627, 0x7680f1c42f85d0b415c2104108003c040c62e, 0x30560c0303635, 0x30b6180303638, 0x2e4598a514606c068031ac2f05b0b01342081d01e0300191641, 0x7c8011f83c0710961202304308201c010c64d, 0x403808028364e, 0x3b4728e21082084001e034060964f, 0x2744a8920300285651, 0xa80712c250440180140008654, 0x40b8180283655, 0x788091342504401c01c0108661, 0x1022484201c0140106666, 0x12e2440a80713425044018014000a667, 0x4fd9fc0303668, 0xed19a2ec4a81b006388700bc15c2b04e09a12c210410800380193669, 0x2744081a030028566a, 0x503a08030366f]
private def patchWords6_2 : List Nat := [0x5a8af1420245801e0300408686, 0x24038e01442804d0941182200c010008000d69f, 0x67bcf805036a0, 0x67dcfc05036a1, 0x2444789e03c05056a4, 0xb512e2240d8091f43885e080008000b6a8, 0x5d8011c42b00c01000c00886b0, 0x25c4080703002856b3, 0x5d8b103801046b6, 0x2fc590941242284001c01401896bf, 0x12e01c4d08a03002866c6, 0x38c5180703004056c8, 0xbf15201c008b010404076d3, 0x1422704a0800340600a010014000a6d4, 0x500921202384001001c00086e0, 0x1562f05901e03801866e6, 0xa914607836f2, 0xa91742e00f01a03002876fa, 0x17e2944188603c06066fd, 0x2c4548be03c0705705, 0x38a01342504708810c2000c014014000c706, 0x3b4718981240605709, 0x1cc3800800800c0006712, 0x12e3805c0b014c2504001401c000a714, 0x1f63dc0800800c0006716, 0x768e303c0604717, 0x5a8af14205403818014000871c, 0x778e016c2c05108810c2000c014014000c730, 0x16601c700ae1502000c014014000a732, 0x3847b0f01782d856018020018973b, 0x1e63bc448f01c02d858082100038a73d, 0x1c22cc038b015c2000c014014000a748, 0x3c0580ac1442404608203c060974b, 0x2d45081500e2f05201c030000974d, 0x368640ba1682b8540981202189752, 0x14620c0081e0300186756, 0x3844a88f1780780d0180200289759, 0xad0022080f01401c0207761, 0x3c44b8fa1f03a87401800c0009763, 0xe31662c47d01e030018776b, 0x3cc038011f83b8750e41c4040976f, 0x788ad0023d80f01401c0208771, 0x1f43c0750e21742b85409612020840018014018e777, 0x26c468800080005782, 0xb10022f85e01e0280387789, 0x3d85b0ac1442584608203c060978e, 0x971120240f0180280107796, 0x1c4c08a0300405797, 0xb315e2584801800c000779b, 0x931020047b0bc12c2404101e028020b79f, 0x7a8f10123e85d0ae15001087a0, 0x780ea1202304508203c06087a5, 0x247d0e21742684b0941202000c006008000d7b1, 0x48fa1e03a8710ba12c24041080030018c7b3, 0xb6e06c0a81101206067b7, 0x1c628c5601e03001867ba, 0x1f43b8750e81742b84b090038000a7bc, 0x17229c518b203c07067be, 0x1762040d8091f43b8750e812c2400c01000c000e7c1, 0x5d8011c83880c01000c00887c2, 0x3dc708810122584801800c00097c6, 0xd8110122d05901800c00087df, 0x2744a80703004057e7, 0x1c63847b0bc16c2b04b082030040a7eb, 0x1fa39c7180703004067ee, 0x2d4548070023d07009403004097f3, 0x284038011f83d85e0a40300409805, 0xf61d82d8560a41442584101e034060b80a, 0x38e81cc3804c080030040880b, 0x1fa3d471807030040680c, 0x2f45a8180200285816, 0x2d4548a50300405824, 0x8100e3f07b0ec03c0607827, 0x28c008f41c4380400180200189828, 0x29c4b8071442804208003c0009831, 0x13e254428ec1d03986833, 0xe50023885e0b61602b00c01000c008b839, 0xe310601c008e6030040783f, 0x5b8b300e3a0730e0140078884b]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xf717629c5100800c0007007, 0x9d12a00c4808c0200287008, 0x5a8ab13a01c5709010c078800b, 0x748a313a244468e21c02504001800c000c011, 0x28c5e09c00c0005012, 0x741019, 0xe9142274488110123d8780e21602380c006008000f01f, 0x1ea2f44b8fa1e03884d090110208a020, 0xa1a0fc0c8091382584808c10c0d00d01401c000e02a, 0xbf12a23c048ba1682b8560a810c038b02c, 0xff1ea3a450885134250470881000600800a00c000f02e, 0xbf06a0c40680900e2704b094120230430820540780d0180280393032, 0x2f45a832030050050060080009036, 0xf01901e00c0105038, 0x700c80f0180140186039, 0x50d1020240389e1382604b0901182180f014020000f03b, 0x12a2444b08c0340600a00e014000a03d, 0x1062384501e01c0186040, 0xb316201c700a01382384501c0300500800e014000f041, 0x9115c2800d01401c0007053, 0x1e22704b08e1080680c014010018a055, 0x1782704b08e1182100f01a030018a05a, 0x2b85508e1182284201e034060905e, 0x798fa1c4380580a214026847088028000c05f, 0x4a8911c02d85801a03005005006008000c060, 0xfd11a388700bc16c2c05109c11c2000c01400c000f063, 0x7b0f01782d8580ac1440780d018028020c065, 0x1462844e8091f43d8710b01342504101800c000e068, 0x3fd0320268601401c0007069, 0x172014008bc16c2c8550a21102080c01001c008e081, 0xa303206830df, 0xa300204030ea, 0x2444080102003850ef, 0xa313a0340d01001c02870fd, 0x9b1262d8580ac03801070fe, 0x1ca2b40081802001860ff, 0x4a88f0122f85d0ae1580388104, 0x7d0ba1502884d0881040788105, 0x1c6004560a81382584801e030038a109, 0x11a004520a2140078610b, 0x1ce2f45b8a50023b00a00c010018a111, 0x1462f04e01000c0006119, 0xb515c2b00e00e0180287154, 0x1662bc510961202086155, 0x9d1702a0530a0110218715d, 0xc90220245b0b012c240715e, 0x2045001a01c020516c, 0x1ea2f4518971f42684401c030018a171, 0x2f45189d0340405176, 0x2040c8071782b85009c10c0789182, 0x39471801144280410180200189189, 0xa912a004700b616020840018020008b18c, 0x2ec5889e1342401f01e034040919a, 0x2ec588a111a0ec4803e02000091aa, 0x17c2d0510a012c2500f01a028000a1cb, 0x778e216c2d0580a203001881d7, 0x1fa3bc5b0b01440600a00a00c000a1e7, 0x2347b0bc16c2c05609c11c0780d018028020d1e8, 0x1fa234740e21c02f05b0b011c2000c01400c000e1eb, 0x3c4778e002800051ee, 0x394528011442804101802001891f2, 0x1e43800a00600800061f6, 0x5b8b31dc3a0700a003001881f8, 0xbf1520044101001c01071fa, 0x1fa3c42e84a08c0600800a00c000a1ff, 0xfd1f43885b0b01442684708a1100600a00a00c000f203, 0x7d8e11e02584808c00c0008221, 0x13a26c710bc1742b8560a81202000c01000c000e228, 0x4b8890022604231, 0x518071e03884b0901040608237, 0x14223c458191c02c8580a612c2400d00e014000e240, 0xa1a2d45883513c2604808603c040a242, 0xa31362f05d0900300407244, 0x1462f05709c11c0786246, 0x16a3805f0a00340600a01001c000a247, 0x1fe3a4488e01442684a0881000600800a00c000e253, 0x5a89f0223805b0b01582985009c12c2500d01801c0010259, 0x31e02403805006650625b, 0x20c4081801c018525d, 0x2f45a8b20300285260, 0x13a2440881e0300206261, 0x13c2600f01a0300406267, 0x1da3946688d0360340189a13025845080030000e26b, 0x2bc518be03c060526d, 0x268470880700780c0100140189273, 0x7a8e71662b4548941242180a00c010018c276, 0x9115c2804001401c000727b, 0x2e04d0981100780c0100140189282, 0x660a47d0ee13c26847088014010a284, 0x7a8f81702a853018014018828a, 0x1d2274488fe1c02000c01000c000a28c, 0x15e3d8780e21342500c006008000a28d, 0x748a313a244078ee1c02384001800c000c295, 0x9111e2700f01400c0107296, 0x3dc7489a128060050060080009297, 0x3dc700ae1502800a0060080009298, 0xb71162904f0961080780c00800c000b29e, 0x5e8a312e0440481801c01882a3, 0x1fa3d4778b816029862a5, 0x548a51162d80a00800c00082ac, 0x2f4518970123c04801801c01892cb, 0x16e2845709a11c2200f018014018a2e7, 0xe71dc2584808c0340600700a008000b2eb, 0xee1c02c0510a012c2404608a01c000b2f9, 0x2445e0b215c2900e01a02802092fd, 0xfd1e63a47109612020872fe, 0x2d4588ae1342384401e00c01092ff, 0xd8ee1c42c0500800300388301, 0x24770e01382584a0901180680c00e014000d304, 0xed1d63c80a0060080007305, 0xee138268470881000600800e014000b316, 0x2d05109c134238440800300400700a00c000d32a, 0x110122d0590ac12c24046086030000b331, 0x1e62bc730e0160298510a012c2404101e030028e342, 0xa1a2784c0901142181801e020028a343, 0x26c48886038018534a, 0x2744a818020028534b, 0xfd1c22f85d0b81502584808c030028b355, 0x598ad05a060050060080008356, 0x1262444501a01c028635b]
private def patchWords7_1 : List Nat := [0x2b44d8911022804a08c03c0680a00c014000d35c, 0x2b4528ae034038535d, 0x2dc568a30020185361, 0x5c8b71782884f09a12c2504708c1102000c01000c0010363, 0x17e2f4598a90520786368, 0x1702c80f018014018636c, 0x3845a8a71dc2b80c01001c0289377, 0x1422e85701a01c028637c, 0x2fc5589e1202281801e0200289380, 0xff1dc290510a011c2304500800c000b3aa, 0x4781b1602b05008003003883bc, 0x13a25c4480103404063c0, 0x1dc3b0740bc16c2b00d00e010000a3c1, 0x1fa3884a0881042000d018020028a3cc, 0x768e500207843e2, 0x720e015c290510a003001883e5, 0x3d8760bc16c2c05601a0280209404, 0x3ac5f8a516c2b80c00800c0009420, 0xef1662b4538810322d04a01e020018b424, 0x50d17e29c5083f12c2400d00e00c000b425, 0x2c4578f41e40505428, 0xb515e2840481e0300407432, 0xa100e2c04d09411c230440861000500800c014000f436, 0x1ee02c7109a1140206438, 0x4f0921140d019014014000843a, 0x13a2144081e034020643b, 0x1fa3a47d0e21742b85409612020840018014018e43c, 0xbf16e2940c00800c0007447, 0x4d89700c0004448, 0x14e28c0d01801c000644a, 0x1fa3847701a01c028644b, 0x2ec5b8bc038018544c, 0x7f8f01602b050010018000844f, 0x2dc548f21d40285459, 0x768e119c320570ac150280846d, 0x4289a1100680c0140100188480, 0xad1422f00f018020038748f, 0x16a2840d8090300386490, 0xfb1c206c760bc16c2b07491, 0x95126234458340640780a00c014000b494, 0x2544584c0680b0150140180289495, 0xf51e20245d0ae1500107496, 0xef12c250410180200187497, 0x14344a88d1160c44f09c0340500700c014000d498, 0xd4178981202185499, 0x9f12a2040800e018028749a, 0x470800640800a00e00c000849c, 0x7a0e21742d85a0a200c00084a7, 0x4a0921142181901401401884ac, 0x1622f04a08c1100780d01801c010a4af, 0x3d4788fe03c03854b4, 0xbc1642304408603c01074c3, 0x5e8b316225c5d0ae1542500c006008000c4c8, 0x11a2045001a01c00064cb, 0xbd16e2d40081801c02874ce, 0x788ed1c22cc5f0b61680400700c00c000c4cf, 0xb31582a80800e01802874d9, 0x5b8b31342384608803001884e2, 0x9113c2704a01e03405074e4, 0x2f05901e00c01054ea, 0xf31dc3a05d0ae1582a074f1, 0x12e2045001a01c0006508, 0x13a2445d0b41502506510, 0x717c2784801e028040751c, 0x5d8b700c0004532, 0x3fc5a8070023f05e0a60300409538, 0x28c008b61582080f01401c020954d, 0x1e63a0580ac1502584808c00c000a551, 0xbf1460245d0b415c2b0540a61400500800e018000f554, 0x2cc5080900e2d00d0140080009556, 0xa51d43885b0aa1142080f018020020b565, 0x143419831034038556c, 0x9512623c27834064050756e, 0x950320244808c03c0187576, 0x2c4048ba1682b8560a21280500800e018000d57c, 0x23f05e0b615c2b05201e020018a598, 0x3dc008f80100185599, 0x5f0b41602780f014020038859b, 0x3d05a0ac1442504608203c060959d, 0x1ee3a4728f403c050659e, 0xfd1f63884b09000c00075a0, 0x28683305e2584808203403885a2, 0x5e8b11362544081901207885a7, 0x12a21c5a0b21582404600c014000a5ac, 0x3f97f806835b0, 0x1b0220245a0b203000075b4, 0x778b61682c0520a203001885b5, 0x590a01382484501401400085b8, 0x2a0440481a03000065ba, 0x2a4528fe1e004055c0, 0x5a8a71282484303202801885c3, 0xa110201c0f01a03002875e2, 0x166284048f81682880d014008000a5f5, 0x5b8b315823846088030018860e, 0x1d23e075018020028660f, 0x1fa2cc508091682880d014008000a610, 0x50891160288440800340500700a008000c611, 0x9510e2044f01a01c028761d, 0x4a89113c038461e, 0x3fd0320244808c114078761f, 0xf31e20244d08e1100107620, 0x204008fc0200385626, 0x3f4778af01e3885b0b014406005006008000d629, 0xb312a244700b603405005006008000b62b, 0x568a100207846a6, 0x5a8ab1282484503202802886aa, 0x5089c12c2300f01a03002886b7, 0xca88f1402484608a0340500800c014000c6bc, 0x16a2bc008bc02001866c4, 0x718a303004046c8, 0x1fa3884a0901042000f01a030028a6cc, 0x106004580ac1442100f01401c020a6d0, 0xef1c43804a09010420076df, 0x4d89710a3d07901802801886e7, 0xfd1de3885b0b01440600a00a00c000b6f6, 0xfd1c02c0560aa1442504408003c060b702, 0x12e2244281e030050670b, 0x47883030018472b, 0xed0022104108003c0407736, 0x4688303c0604737]
private def patchWords7_2 : List Nat := [0x4d8910380104739, 0x11620c4081e0380386743, 0x1062784e01e0380386744, 0x478830022284745, 0x788ef1c02704701401c000875a, 0x5b8af0022a8475c, 0xa91ec3c0710be16c0787762, 0x4488303c0704765, 0x224008bc1642884e08403c0189766, 0x568a303c060476c, 0x558a91442584808203c0708772, 0x2b4518bc03c0705774, 0xed002288500821000787775, 0x1d62cc198011782704708a038038a77e, 0x3bc720e216c2c0510180200189785, 0xbd1462240d0180200187797, 0xe30022b8560a803c0187798, 0x7e8f51602b0550a203c06087a3, 0x5e8a30022b00f01401c02087a4, 0x2bc518bc03801857af, 0x22d8520a21402080f01401c020a7b2, 0xad1020040f01401c02077b5, 0xbd15a0040f01401c02077b6, 0xf11382480d01401c02077b9, 0xf113a0047b0bc16c2904901e028020b7bd, 0x5b8af03001847cb, 0x1060047b0f01782d8520a21402000f01401c020e7cd, 0x1e22f0590961202080d01401c020a7ce, 0x16e2a4528b403c05067d3, 0x3dc418011242000f01401c02097d7, 0x538a31502384608803c06087d8, 0x7b0f412c2504608203c06087d9, 0x1c620c008e003c01867da, 0x778e303001847db, 0x7e0ec1382584708c03001887dc, 0x748e303c07047e1, 0x778ec16c2d05601802001887e2, 0x25c4488501a00457ec, 0x4b88f03001847ed, 0xfd1d60044e0921140c877ef, 0x718b31462b05301e03806087f6, 0x14a3905f0ae1542580c00800c000a7f7, 0x498891ec3c07108203801087fb, 0x2c4508071242280f01401802897fc, 0x7b8ef03001847fd, 0x3bc7e0f61e82584a0820380189800, 0x2dc548a40140105804, 0x5e0a4138258470840300188808, 0x7b0f416c2d0560a203c0608810, 0x3bc5b0b41582880f0180200189811, 0x9d1122c0550a203c0707813, 0xb716a294008bc0100187814, 0x25c448b2154028581d, 0x798ef1d82d8580ac0300188821, 0xbd16e2a4408011240787823, 0x1c602c4708c1100786826, 0x7d8f700c000482c, 0x13a244720b61682b8560a812c2500c00800c000e82d, 0xef16c2d051018020018782f, 0xed002290510a003c0407835, 0x720e215c2b0550961082000c00800c000c836, 0x728a9002280410180200188838, 0xbf15a390710e003c060783b, 0x570a414428042080030018883c, 0xef1c638044086100078783e, 0x3bc598e21c02f05b09c11c0600a00e014000d842, 0x7e0e4138258470840300188846, 0x790bc1682c85501c028028884a, 0xb31462384608803c060784c, 0x29c528f41c43805b0a200c000984d, 0xb31462b04708c110078784f, 0xa31302384608803c0207853, 0x4e0961182000d0180140008855, 0xb316201c570a01102184001e028028b856, 0x7b8ef1c0220430800300288857, 0x1f63c44a08e1182000a00e018000a859, 0x4a8011782900c01000c010885b, 0xe311c2304401e030018785c, 0xf51ce3c0710ba1542884b0901180600800a00c010f85e, 0x5e8b31622684a0880380108860, 0x2c4038be03c0505864, 0x15a2f0590a00080006868, 0x7d8e216c2c0510060080008869, 0xb71523f0790a0014000786a, 0xff1c638044086100078786b, 0x5e8a311c2304401e030018886c, 0xb51662b45589412423045014018028b870, 0x3d44a8fe1382580f0180200189874, 0x1ea3b47f0be1742b80f018020018a879, 0x4b8ba15c2a84501800c000887a, 0x2dc548a51fc2f80c00800c000987b, 0x2bc5181c030018587e, 0x394528f61d82d85101e010018987f, 0x1ca38c750aa1142104101e010018a880, 0x5488916c2c0410100140108884, 0xf41c0250440821000787886, 0x38c7f0fc03c0385887, 0x831d83a0560a803c060788a, 0xe3146004560a81202184001e030038b88c, 0x48889038010488f, 0xbd1762cc5383b0380187891, 0x244458891380785893, 0xf616c2c0560a213825842014010000b896, 0x17a2dc5300800c0006897, 0xf71742b85500800c000789b, 0x1ec2d8560aa1482884b00800c000a89d, 0x2ec538a31782584600800c000989f, 0x7b8b514e2b05200800c00088a0, 0x3dc4b80800c00058a1, 0x1522544480103004068a2, 0x3ac718b312a244008e01782704408003c060d8a3, 0x8ec1d03987008810c07888aa, 0x718951160045e08803004088ad, 0x1fa0044401000c00868b0, 0x1fa3a47101001400868b1, 0x588ab15207848b3, 0x47e0e215c2b0540941102080d010014018d8b5, 0x2f4008a81282204001a02002898b6, 0xe11422b00f01a03002878b7]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1 ++ patchWords7_2
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x900e0003008, 0x19012000300b, 0x2440488001c000500e, 0x254488bc15c290470180200189013, 0x4f8bc15c2904e08e0180188017, 0xe1162284048b61582684a088020000b01e, 0x91680003020, 0x162284488091000006022, 0x2d45389f10e2385025, 0xbc1642484501e0140187027, 0x708870122f05509c124040802a, 0x284038ba15c028502c, 0x13a2445d0ae150238602e, 0x1c8941102001f0340400008035, 0x7e0bc1642b84b090104038803a, 0x1f43d04d094110000603b, 0xb51622444701e00c010703c, 0xb51602b00800c014018703d, 0x254428b01582984801e0340609041, 0x14201c5f0ae03c0286049, 0x14224404880020000604b, 0x778e012820840018020018804c, 0xf51de284048fa1782d85809a128000b04e, 0x17a2dc5a81a0300286053, 0x1222245e0ae1482386057, 0x3d4770bc15c2a8520180200189058, 0x1222245e0b6148258605b, 0x4d88d008000405d, 0x13e20448010018028605e, 0xe1142244048ac1000007060, 0x2544889c01c0105061, 0x3f4710b8154250410800300289062, 0x508951220245e0ac1000008063, 0x14206c0880f0122e8580ac13423844084100000e064, 0x5781b02203c048031742c05609a11c220410800300190069, 0x1c2024770e216c2c0510a013423844006008000e06b, 0x4a8811200600800c014018806c, 0x3fc768841042005075, 0xf315e3c0700b011c2204001e030018b092, 0x4a89e1382400f01802003880d8, 0xff1c63846f8ba14426848084104200b0de, 0x1f63840d8bc16c2b060e5, 0x3845d8b31462840d80f0123c0560a81342404708800800110ec, 0x3f45d0b41502885001802002890f2, 0x3dc708ae1502384401801401890fc, 0x778e01682885001802001880fd, 0x2e58bb16628c50895036338640ac1502784b0900080010100, 0x2fc558f013c2404501e0200289104, 0x4b8891742b85501800c000810d, 0x26c468b2140000510e, 0x3cc778b61602885142, 0xf512a3b84b0901180680c010014018b159, 0x3d4508851dc3805f0b0134250470881000600800a00c001116e, 0xf71e62cc588ee00c0007171, 0x7e0bc0783175, 0x7d0ee1742884d08e1100008178, 0x1220145a0b21342500c010014000a186, 0x3b8720b41502804e08e1142109194, 0x12e2044801802002861aa, 0x2344289003004051ac, 0xf61c42d85a09612821041018020018b1af, 0xf41c42f05b0ac13425040018014000b1c8, 0x738e517c2e85a01802001881d5, 0xdb0360445b0b012c24071d6, 0xef16c2d0580a203001871d7, 0xf61e02584808c03000071ec, 0x598e016c2a0510a012c2400a006008000c1f1, 0x3c4598a30123b05a0ac15001091f4, 0x7e8f11782c0530460200188200, 0x23440890030040520c, 0x7b8f31262447709a00c000820d, 0xbd1722941c89c1080107211, 0x4888e0700780800a00c0108215, 0xf51023b8670be1742b8560aa11c2300f018020018f216, 0x911742d0570a8134220721d, 0x27c4a8911162e8570a811c018921e, 0x15a2845d09e1342606220, 0x9f12a22c540a61402007222, 0x9111e05005006008000724a, 0x3b4668fa1d03686409a130220924c, 0x778e51c20e47808e1082000f018020028c24e, 0xf715c2a04d09411c22005006008000b262, 0x2e45189c00c000528b, 0x1fa38478018020028628e, 0x1e2394770ba15c2a06290, 0x1262445d0b415c2a06291, 0x7b8f31dc2e8570a800c0008298, 0x598b10700780c010014018829b, 0x1de3b4710ba16828850018020018a29f, 0x1f83b84e08e1182100f01a030040a2a0, 0x1122c85509203c02862fe, 0x1e024018da1742884d08e110208a326, 0x24018da1742a05109a1102089517, 0x4888f1020780a00a00c01085ea, 0x3cc598091f83b05e0b61582400a006008000d616, 0x3f0790ac1502980f01a028010962b, 0x2cc048fc1c02f05b0ac1200680a006008000d62e, 0xe11020680c00a00c0007669, 0xf10122e85a0ae1500107678, 0x7d8e71c62347e09c03c0108681, 0xe10122d85a0b015c2b05401e034010b69c, 0x1da3844f09803c06066a0, 0xef16c2d0580a203001876a1]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x2c1000, 0x3e0342001, 0x641002, 0x6c1003, 0x12e224048900200386005, 0x1007, 0xbb16201c5e0b61582a851088104040b008, 0x5e8b1028020400a, 0x9701201c780bc144040700b, 0x3f0780bc16c2c0560aa1482204308001c010d00e, 0x1ee3cc4b8e0110038600f, 0x1e63d0740140180206010, 0xf314225c038bc16c2d0520a2110040b011, 0xf61e02d8580ac1440787012, 0x9701201c780bc1542887013, 0x4b89100e2e85a0a81100108015, 0x7188300e0404018, 0x1e02f05b0ac1482884308001c010a01b, 0xb115625c038bc174220701d, 0x2d457818020018501e, 0xfb1c22f05b0a4018018701f, 0xfb1e20103020, 0x384048f01782d8580a41442404408601c010d022, 0x28c5e0b203c0185025, 0x2940480700a3c05b0b01440409029, 0xb112e2f04e01401c020702a, 0x26044086010018502e, 0x2684708801c020502f, 0x2e85409a1100205035, 0x3e87409a1100205036, 0x7c8e103e3984037, 0x1ee384203a, 0x708fa1f0078403b, 0x8d10a078303c, 0x17a2d44c08a030028603d, 0x3f87c0be1700785049, 0x3f0720bc148010504b, 0x2f0570a401c010504d, 0x5e8b515a024404e, 0x590aa1480104050, 0x758e90123884b0901040108052, 0x590aa1242284056, 0x790ea1642a84057, 0x1f6384770bc15c2b06058, 0x7c0f21702c84059, 0x5e0b2148010405c, 0x5f0bc164078405d, 0x5e0b214c018405e, 0xbf1642504908a100018705f, 0x5a8911120245b0960300188060, 0x2f4590941240505063, 0x5c0b21302484064, 0x7e8f90640780c00a00c0108068, 0xfb1c22f05b0a61480187069, 0xb81642a8306b, 0x3e8770e801c020506c, 0x7d0f81d0020406e, 0x7d0ea1742a8406f, 0x5d0ae1540384074, 0x5d0aa1342284076, 0x5d0aa1440084077, 0x2c0550a202000850a6, 0x3a8710aa14400850a7, 0xba1702a830ac, 0x2a85208a10801050ae, 0x2a8520a200800850af, 0x7d0f81742e040ca, 0x5f0ba17007840de, 0xfa17426830df, 0x798f10700780c01001401880e0, 0x2f85d0b403c05050e4, 0x2e0540a601001850e5, 0x480700a00c40e6, 0x5d0b815002040e7, 0xf51de2d8580a203001870e9, 0xf817026030ec, 0x5c0b214c01840ed, 0x5d0b813426040f0, 0x4a88502001840f7, 0x4e09210801040f8, 0x2f05209c10801050f9, 0x4f09c12407840fa, 0x3f07309c10c01850fb, 0x4e09210c01840fc, 0x270460860180185100, 0x2f05309c10c0185102, 0xfc1782703103, 0x3f07209c1080105104, 0x3f07609c1180305105, 0x2f05609c1180305107, 0x7e0f21382484108, 0x5e0b2138248410a, 0x2e85a09a128050510d, 0x7d0f8134260410e, 0x2684a088028020510f, 0x4d0981100204112, 0x4f09a1300784113, 0xb31682684a08c0280307118, 0x9a1302283119, 0x3f85f0bc1602684a08803c040911a, 0x2684a082028008511b, 0x3e87a09a1280505136, 0xcd182034314a, 0x1ae304214b, 0xdf18207c314c, 0x2e85109a104008514d, 0x2704708401c0105151, 0x4d08e1140384152, 0x2f85e0ae03c0385154, 0x7d0ee1d40384156, 0x2b8550a401c0105158, 0x26048086020018515a, 0xfa1f03a83161, 0xf81e43a83162, 0x7d0ea1342284163, 0xea1542283164, 0x3b0750ac1540305167, 0x2fc508ec1d40305168, 0x3e87a0ba168050516a, 0x2f05709c11c038516b]
private def patchWords9_1 : List Nat := [0x2784d08e03c038516d, 0x2b85508e114038516e, 0x3f07709c11c038516f, 0x68c81582a05008c1102008171, 0x9f60542172, 0xa81103c0204173, 0x4fb9f80503175, 0x4f79f00203176, 0x5b5b6c0183178, 0x3fd7fc010317a, 0x507a10020317b, 0x4ff023400317d, 0x817030217e, 0x3e0740e60100185182, 0x2e85a0a80280205184, 0x3e87a0e80280205186, 0x3f87c0f003c040518f, 0x3e0780b81600405196, 0x738fa1f00784199, 0x7c0f21cc018419a, 0x3e0780e602001851a5, 0x3e07409811002051a6, 0x3e07309810c01851a7, 0x3f6d021a8, 0x2f85e09e13807851a9, 0x7e0f21782c841aa, 0x2ac5e0b203c01851ac, 0x3f0760bc15803051af, 0x3f87e0be17807851b2, 0x2404608a02003051b3, 0x768e313024841b9, 0xbb16201031bc, 0x4908a10801041bd, 0x4c09210c01841be, 0x790ea12422841c6, 0x3f87e09e13807851c8, 0x4f09812004041cb, 0x2784d09403c05051cc, 0x17e2d4598b10122704d09211c2284000c008008e1d1, 0x2404508202000851d4, 0x3b07508c11403051d5, 0x2284208200800851d6, 0x4d08a10400841d9, 0x3a87108a10400851da, 0x2a85108a10400851db, 0x3a87208a10801051dc, 0x2b05508c11403051de, 0x7e0f21cc01841e1, 0x3f0760e601801851e2, 0x3e0730b814c01851e4, 0x2e05309810c01851e6, 0x3f0730bc14c01851e7, 0x3f0770bc15c03851e9, 0x3b8750ae15403851ea, 0x3f87d0f403c05051eb, 0x7f0fc1e407841ec, 0x3f87e0ee03c03851ee, 0x7e0f21c801041ef, 0x3f0770e401c01051f0, 0x3b8750e401c01051f1, 0x790ea1c801041f3, 0x3f47909412405051f5, 0x3d4728fe03c04051f6, 0x2f0560a601801851f7, 0x2e85401401c02051f9, 0x3e87a0e202800851fa, 0x3e87109a10400851fb, 0x3a8720e200800851fc, 0x7d0ea1c400841fd, 0x3c0750e202000851fe, 0x3e8710ba14400851ff, 0x1662d0540140180206201, 0x505a0c0503202, 0x2e85a0a20280085203, 0x2c0560aa0200305204, 0x50b0234303205, 0x590aa0a41284206, 0x2784e03e0780785207, 0x1f03a0700784208, 0x4e0920780c84209, 0x2704203c048010520b, 0x2704303c04c018520c, 0x2704603c058030520d, 0xf016026018018520e, 0xf81d03403c050520f, 0x3a0700a83210, 0x1d0380500204212, 0x2684a03a0680505214, 0x4d0980740e04219, 0x2684403a050020521a, 0x4d08a0740a8421b, 0x2684103a044008521c, 0x4c08a0700a84221, 0x2604303804c0185224, 0xe81a0280280205225, 0x380640a83226, 0x1c03204c0184228, 0x1e03204c018422b, 0x2304502c054030522c, 0xe014026010018522f, 0x12e2042230, 0xed1c60783233, 0x7e8e31f40204234, 0x15a2080f01401c020623d, 0xf115a3d80f01401c0207240, 0x7b0b61582884b08c1040788242, 0x780b01582884808c1040788244, 0x1262047b0bc12c2404101e028020a247, 0x10e20c4801e0200386248, 0xf016c2c0500961202007249, 0xb01582584808c10c038724a, 0xf01d42404608a104078724b, 0x5a8ba154038424c, 0x7e8f41742d0540a21400508253, 0x1ee2c8530a001c0206258, 0x1622f85e01e0280386259, 0x2cc5881401c020525a, 0x7b8f301c020425b, 0xad146078325c, 0x568a3178078425e]
private def patchWords9_2 : List Nat := [0xbd1462b00f01401c0207262, 0x518b61582080f01401c0208263, 0x20c7b0f01782d8520a21402000f01401c020d264, 0x831020240f0140200387265, 0x17a2842266, 0x17a2b40f01401c0206268, 0xad14a0783269, 0x29c5281e028038526a, 0x16e284226b, 0xb714e038326c, 0xb715e018326f, 0x9710e0383270, 0x4b89301c0204271, 0x8f1062283272, 0x8d1022283274, 0x498911140384275, 0x1ee3842277, 0x3d47889c11c0385278, 0x8f1060183279, 0x1e22704901401c020627a, 0x1ee2484308001c020627b, 0x7b8831242000f01401c020827c, 0x13a204227d, 0x4e891028020427e, 0x9d16028850082028020727f, 0x9d12a0403280]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1 ++ patchWords9_2
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x1e63c41c01e0200186000, 0x5a8af0200184002, 0xbd16e2d43003, 0x381005, 0x1460402007, 0x1c1008, 0x245e0a21042005009, 0x38c588a11162f05101e020008900b, 0x4888b112078400e, 0xa11223b8760e81782884401e020008b00f, 0x24018c0150288500881042009011, 0x3f45e809144250440821000789013, 0x1662c45008e1102006015, 0x5d8e20200084016, 0x245e0a21000785018, 0x1fa244740e014428041080020008a019, 0xfc16828041080020008701a, 0x1e03885b0b0144280601b, 0x3f4588e814428041080020008901d, 0xe31c22f05b0b01442804108003c010b01e, 0x788b31460245a0a003c0108022, 0x24028bc1442005027, 0x384488ec1c82f05108203c0089028, 0x12223c5b0b41442086029, 0x25c4a889012010502a, 0x1fa3c474094110200602c, 0x2c4048bc144200502f, 0x3f07901e0280105032, 0x1c03203c0184039, 0x5e8b5130228403d, 0x2d44a8bc0200105040, 0x9510a2c0560a61200787041, 0x7d0be1742a8440861000788045, 0xfd1c62cc700b014428044082100078b046, 0xef1c025041080020018704c, 0x48b61682c0510a011c2304408003c010c04d, 0x5189c11c0784051, 0x4e09203c0104052, 0x3bc7e0bc16c2c0560a203c0109053, 0x7889c12c238420140100188055, 0x5e09c12c2384608403c018805a, 0x7e8f114828850094110078805b, 0x13a244410140080086060, 0x1c23885e0b61602885009a03c010a061, 0xfd1c42e0550941042007062, 0x1ec3c05e0b61602b05101e028020a065, 0x2dc5988e1102005067, 0x1fa3e41901e00c0106068, 0x9d12e2543069, 0x1c22d856096118078606a, 0x5a8bc164010406c, 0x2d4538a20080085074, 0xb3162238460881000787078, 0x91178288410140080087080, 0x1ea3bc5b0b01440186092, 0xb61682b05109612807870e0, 0x17a2c47a0e014407860e6, 0x500607830eb, 0x3c4710b6168290510a012805090ee, 0xfd1742d0540a214004070f2, 0x28031d820840f4, 0x911782d85209602802070f6, 0xef1c02d0510a002001870fd, 0x13624c5b0b015801060fe, 0x728ad02001840ff, 0x4b88915c2905008e03c0508106, 0x234520a2140078510b, 0x2f4568a50100185110, 0x39c5e8b714a3b00a00c0100189111, 0x2f458894110200511a, 0x17a2c45a09a1282206151, 0x7e8eb1f42204308003c0508157, 0x7a8951dc2584808c0200188159, 0x2f45b8a3010018515b, 0xe51c6288500820200187189, 0x4d89511a01041ad, 0x16c290510a010820861b1, 0x11a390710e010407861b4, 0x1de2d85a0b014401861d7, 0xf10123b84d08e11001071d8, 0x3f47489011404051df, 0x8d1ec2f05b0b01582704701e028020b1e8, 0xe514a2885008202001871f2, 0xb71663b8740e014001871f8, 0x9111c0e00f01000c0107215, 0x1ea204770ce17c2e8570ac1542384601e020018e216, 0x5b0b4160290510a0104200821f, 0x9510e0a40489e11c0e81b03005c078b223, 0x971122603231, 0x588a50280204235, 0xe510a3b04601e0280207241, 0x1de394708391e02384208003c040a24e, 0x1e22447b096028020625f, 0xbd16a2c83260, 0x2744881103c0205261, 0x4f09803c0404267, 0x5189511a2f04f09c03c018826e, 0x9a11c2201c01e0200187273, 0xc416c290500961082007284, 0xd190318560a814c2807285, 0x1820345b0ac12c2306286, 0x738e503c0504287, 0x17a28c5d0941102006289, 0x1ea3e05c0aa14c018628a, 0xf61e82584a08c104078728b, 0x9b122010328c, 0xf11ec2704b0840280207292, 0x1da2104108003c0406293, 0x8d1060783294, 0x8d1020783295, 0xfd1ea0403298, 0x1662c41c01e020018629b, 0xe216c28850096104200729c, 0x3bc768e21742d0510a0020018929f, 0x7e0ee1382384608403c04082a0, 0x4888502802042a1, 0x5b0b01482885008202802082a4, 0x1da2885008210007862a6, 0x7e8f102802042a9, 0x788e502802042aa]
private def patchWords10_1 : List Nat := [0x25c0489e13024852ac, 0x5b0b01482884b08202802082b0, 0xad14207832b7, 0x2845609c12c23052b8, 0x4388503c05042b9, 0x8910607832ba, 0x38c418e003c01852bb, 0xb51562504908a06405072bc, 0xfd1c42504108003c04072bd, 0x780e41c43804108002802082bf, 0x7e8e21202084001e02802082c0, 0x728bd14a3b05601e02802082c1, 0xbf16c2905108a10820872c2, 0x3f05e0b615c2b05201e02001892c3, 0x2945c0a801001852c4, 0x7a8e502001842c5, 0xef1c601832c6, 0xe91c607832c7, 0x1e23bc048e01502985001e028010a2c8, 0x1c62b8560a803c01862c9, 0x911f83d87209602802072ca, 0xed1c207832cc, 0x1fa38422cd, 0x7b8f801001842ce, 0xee1d83a07008e11007872cf, 0x274418ee1c83804708801001892d0, 0xf71de01832d1, 0xee1d02384608810007872d3, 0x5d8b717801842d4, 0x1ee3cc7a01401802062d6, 0xf31de3b05b0b015801872d7, 0x17e294518bc01801862d8, 0x2fc518bc01801852d9, 0x5a8a502001842da, 0x7e8a51ec3b05b0ac02001882db, 0x538a503c05042dc, 0x2dc568a501001852dd, 0x16e2d4528bc01001862de, 0x2d4528a801001852df, 0x9711e01832e0, 0x2d4578bc02001852e5, 0x5b0b41482885008202001882e6, 0xef16c2d0580a414401872e8, 0x16c2d0510a012820862e9, 0x5b8ad14601842ec, 0xed1ca07832ed, 0x7e8ed1ca02042ee, 0x778fc1ec3d04b09410401882f0, 0x941242284303202801872f1, 0x1da290510a003c04062f4, 0xbd16a04032f5, 0x4a8fc1dc2384601e02001882f6, 0x1de2d85a0a202001862f7, 0x2045e0b615807852f9, 0x5e0b61602b04b08c02802082fa, 0xd016c2c05009612020072fb, 0xfc1d82704b08e11801872fc, 0x9d12a26832fd, 0xae1482885008410001872fe, 0x1fa3ac4e0921140c862ff, 0x1ae03c0488e1102006300, 0x7a8e71ae0244a08810c2008301, 0x25c438831300785302, 0x1762cc548330700206303, 0xe41c02b8520a21400187304, 0x4a88f0200184305, 0x11a290510a01040786307, 0xbd16226c448851f82704801e020018b308, 0x25c4488503c0505309, 0x4b88910a034430a, 0xfc1c82704b08e108018730b, 0x3f4718e6010018530c, 0x1e42f05a0b2154050630e, 0x16628c4708c1100786310, 0xbc1482704b08e1080187311, 0x17a2842312, 0x2e45089c12c2305313, 0x2844e0961180785315, 0x5c8a516c2584a08c0200188316, 0x17e2b4720e21c00786319, 0x4d89110c018431a, 0x2e05801e020018531d, 0xa51202304301e028020731e, 0x7e8f81d40404320, 0x1c62384608803c0186321, 0xb31702c0550901182287322, 0x3844e0961180785323, 0x1622944a08c1100786324, 0x5c0b203c0184328, 0xb71662684708c110018732a, 0x7e8e21602885001e028020832b, 0x5e8b5012040432e, 0x3845e0b61580785331, 0xe416c290500961082007333, 0xfd1f22c0510a00280207337, 0x5b8ab14026047088100020833a, 0x728981202304301e028020833f, 0x4a08c114218160140180188340, 0x9c1282304502c0280307342, 0x2d45589c10c0185343, 0x16a2cc568ab1282484608a028030a344, 0x38c518ac03c0185346, 0x3d8760b6158290510961040789349, 0x1c62b8560a803c018634c, 0xbd16a0403353, 0x16c2c0510a01202086356, 0x1e03884b0901042006359, 0x3f47a8b01582a8535a, 0x2644a8bc148010535c, 0x254488bc148010535d, 0x40892108010435e, 0xf71f03a8335f, 0x3f47a8961202305362, 0x4d88d1380104365, 0x15c2904e08e1082006368, 0x91112010336b, 0x9d1063e0750b4150280736d, 0x17a2ec598a7076018636e, 0x2fc5288310c078536f, 0xf01d83987009010c0787372]
private def patchWords10_2 : List Nat := [0x588a91f83c84375, 0xb915a390710e01440787376, 0x1c62cc588fa03c0186378, 0x254428880100185379, 0xaf1460183382, 0x2f4518a60100185387, 0x5188303c0184395, 0x9d12a2483398, 0x12e2240481e028010639f, 0xa510a2d84b01e01001873a0, 0x14a2544281e01001863a8, 0x3d8760e41c42d85609610407893b5, 0x728e21c02584a09010420083b9, 0x5b89d1062a05008001001883bc, 0x548ba17007843bd, 0x4e89711204043c0, 0x1983107002043c5, 0xf61c8388700bc16c2084001e028020b3c6, 0x5b8a914801043c9, 0x5489511204043d2, 0xec1d03987008810c07873d3, 0x2dc548a517807853d5, 0x3f44401000c00853d6, 0x708a115807843d8, 0x1f8388570ac15025044082020018a3d9, 0x17a2a04a08810004063da, 0xfd1c42504808210007873dc, 0x7b0ec1782d8580ac02802083dd, 0x10a2684401401001863de, 0x4a88b0980d01602a02803083e0, 0x1de2584a08202001863e1, 0x1de2d85a0b014401863e4, 0x9111e2040f01400c01073e5]
private def patchWords10 : List Nat := patchWords10_0 ++ patchWords10_1 ++ patchWords10_2
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x3901000, 0xe51ec3c0760be16c2c07001, 0x2881002, 0x541003, 0x241004, 0x2901005, 0x2bc1006, 0x2c41007, 0x2581009, 0x204100a, 0x23c100b, 0x164250200c, 0x166030200d, 0x2f41011, 0x9d12e20c3019, 0x1e02f05b0ae1582a048082100078a08c]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 11)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 84 768 tree11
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
  checkChunk 12 4095 84 18 tree12
    (CheckpointKernel.BitStream.mk 0 0 trace) patch12

theorem chunkSound12 {trace} (h : chunkCheck12 trace = true) : chunkGoal12 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (checked12 : chunkGoal12) (hv : ∀ c ∈ makeRecipeCore 146844416 0 ps119 [(11, true)] 1699 c119_12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c119_12

private theorem c119_12 (h0 : CheckpointCase_c119_12.chunkGoal0) (h1 : CheckpointCase_c119_12.chunkGoal1) (h2 : CheckpointCase_c119_12.chunkGoal2) (h3 : CheckpointCase_c119_12.chunkGoal3) (h4 : CheckpointCase_c119_12.chunkGoal4) (h5 : CheckpointCase_c119_12.chunkGoal5) (h6 : CheckpointCase_c119_12.chunkGoal6) (h7 : CheckpointCase_c119_12.chunkGoal7) (h8 : CheckpointCase_c119_12.chunkGoal8) (h9 : CheckpointCase_c119_12.chunkGoal9) (h10 : CheckpointCase_c119_12.chunkGoal10) (h11 : CheckpointCase_c119_12.chunkGoal11) (h12 : CheckpointCase_c119_12.chunkGoal12) : ReplayGoal 146844416 0 [(11, true)] :=
  recipe_sound (pairPermsOK (ps := ps119) permsOK119) (by decide)
    (fun v => CheckpointCase_c119_12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1

def H1 : Prop := CheckpointCase_c119_12.chunkGoal0 ∧ CheckpointCase_c119_12.chunkGoal1 ∧ CheckpointCase_c119_12.chunkGoal2 ∧ CheckpointCase_c119_12.chunkGoal3 ∧ True
def H2 : Prop := CheckpointCase_c119_12.chunkGoal4 ∧ CheckpointCase_c119_12.chunkGoal5 ∧ CheckpointCase_c119_12.chunkGoal6 ∧ True
def H3 : Prop := CheckpointCase_c119_12.chunkGoal7 ∧ CheckpointCase_c119_12.chunkGoal8 ∧ CheckpointCase_c119_12.chunkGoal9 ∧ True
def H4 : Prop := CheckpointCase_c119_12.chunkGoal10 ∧ CheckpointCase_c119_12.chunkGoal11 ∧ CheckpointCase_c119_12.chunkGoal12 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨c119_12 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
