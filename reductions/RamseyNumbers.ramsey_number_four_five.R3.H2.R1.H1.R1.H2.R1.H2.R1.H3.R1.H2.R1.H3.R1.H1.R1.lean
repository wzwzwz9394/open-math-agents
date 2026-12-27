import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps80 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK80 : ps80.all (permOK (FixedA 86577664)) = true := by decide +kernel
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

private def c80_n12input : List Nat := [0x2300010290002016000401c0008224001006200201220040214008140401042080201410041022008104401002280220030041006008040c010a0040204208040141008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0x50402100880408110080822010801402002280420030081006010040c020a00404042080801410108042020208404009080840090104012020042404200280800450106001020a002040a004080c00810804102040820404104084010810402102010420415000043080008, 0x80410404082080410410401082040210401042081500008150001061000208a000408c00080c400101480020150004016000801c00102240020884004028400820880100310021006004100c0080418010280802011100401220084014010082802008500405010081082010, 0x280804011100801220104014020082804008500805010101082020050404100880808110100822020801404002280820030101006020040c040a00408042081001410208042040208408009081040090204012040042408200281000450206001040a002080a004100c00820, 0x4012080042410200282000450406001080a002100a004200c0084080410804082100410420401084040210801042101500010150002061000408a000808c00100c400201480040150008016001001c00202240040884008028401020880200310041006008100c0100418020, 0x2240080884010028402020880400310081006010100c0200418040280808011101001220204014040082808008501005010201082040050408100881008110200822040801408002281020030201006040040c080a0041004208200141040804208020841000908204009040, 0x200c10008182014008400841080028210100842004108400121080801210080242000848404005080008a100c002201400440140088018011010082200410440401088040211001042201500020150004061000808a001008c00200c400401480080150010016002001c0040, 0x5400100540020184004022800802300100310020052004005400800580100070020089004022100800a1010082202000c4040401808040301001060200a0204004440808028100105020010a0400a0208021041000a082020110401022080104410100282000450404006080, 0x14042004208400141080402210020442002088402005080008a100800c20040184001030802801100108220005044020108800821100024220100244010048800109100800a20001144018004802800900280120030024020104801020900104120100424010084800410900, 0x280140030028020105001020a00104140100428010085000410a005400200540040184008022801002300200310040052008005401000580200070040089008022101000a1020082204000c4080401810040302001060400a0208004441000488201005040020a0800214100, 0x40304001060800a0210004442000488401005080020a100021420014044004208800141100402220020444002088802005100008a200800c40040188001031002801200108240005048020109000821200024240100248010049000109200800a40001148018005002800a00, 0x1281040030204006040020c0800218102901000160200140440080288000851000841200008a4006001800a0030004106002010c005400400540080184010022802002300400310080052010005402000580400070080089010022102000a1040082208000c41004018200, 0x20242001048400109080009210000a42100028410005081000a1010014201002840010508300040814008104201020420204024040802808104081020410204201040804208100421020044204001840800288104009020101204002240800148108005020400a040041408, 0x180421008084081010808202100240421004084100810804102100420421002084100410804082100210420022084000c108400421020084201010840102108004421000284210008840801108080221004044200208840011108000a210000c42100048410009080801210, 0x14240001848200089020011201002240040448002089000211200012240001448200049020009202001240200248020049000209206000420a000840a001080c00210440042028008408801080500210410042042008401401080180210108042011008401201080140210, 0x21002400a004800c00900840120088024009004800a009000c0120804024040804804100900120120802024080404802080900210120801024080204802040900108120800824040104802020900204120008824000504820010901002120100424008084800410900022120, 0x28181000830080106008020c004041800208300011060000a0c0000c181000430100086008010c00202180010430001086000090c0000a181000230100046010008c0100118010023000104603000120500024050004806000902200120140024044004802800902080120, 0x1800180880030050006011000c00a00180820030084006002800c00300180210030022006002400c00280180030030201006010200c01040180048030200806020100c00820180084030200406020080c00810180042030004406040040c02008180101030010206000440c0, 0x2025000024a000029402000a8010015001002a006002200a004402100880210110012022000c044080408804081100410220021044040108800421102002220100444004088800111100400a200041440800188080031008006200800c400801880c00030140006014000c0, 0x1002a00c000a01400140140028018005008800a0050014011002800a005008200a00840140044028002805000300a00410140012028080205001040a01004140040828002105010010a00802140040428004085010008a00401140020228001045000028a020009402001280, 0x1108032809006405200c880c0190058032900806508100ca0420190224032014806490080c86010190902032100c06400980c83008190411032012206408240c80848190019032040a06402140c82018190103032000e06540028011005000820a0100094004012800202500, 0x8505208060a4040c148003829b000033900006690000cc600019c200033240006618000cc8800198900033810006682000ca4200190c40032128006503000c98100191220032224006482800c80b001900e0032602006490400c9048019045003201a006508200c8904019, 0x122005222400a40380149808029241005241200a41140148068029420805224100a4442014a024029014805220300a4016014a402029420405281080a40890148052029240205218040a4240814840302900260520c020a41044148048829020905202120a40064148102829, 0x2402092180412424082490110490122092100c12400982483008490411092012212408242480848490205092010a124100c248003849b00005390000a6900014c600029c20005324000a6180014c880029890005381000a6820014a4200290c4005212800a50300149810029, 0xc8000934800126300024e10004992000930c00126440024c480049c0800934100125210024862004909400928180124c08024891004930100924820124824024822804900d00928410124482024888404940480920290124406024802c049480409284081250210248112049, 0x91001131200227020044d04008948401121880224250044a06008930101124820224824044806808942081122410224442044a02408910181129008225081044a04208924021121804224240844840308900261120c0222410444480488890209112040a224021444d800049, 0x42082122410424442084a02410901482122030424016084a40210942042128108424089084805210924022121804424240884840310900262120c0242410448481049090205212010a424100c84808190900072136000227200044d2000898c001138400226480044c300089, 0x806412004c8241805048208a09009141204128240425048102a090085412000e826c00084e400109a4002131800427080084c90010986002132200426240084e040109a080212908042431008484a010940c021224404244480849808109241021241204241140848068109, 0x92004130c00826440104c480209c0804134100825210104862020909404128180824c081048910209016041260208249041049048209045041201a0825082104890420911084128090824052104880c20900584129008825081104a042209022441248048243009048481209, 0x404806202900c4406018802c031480406284080c5021018811203100a406248040c43008188481031202206202440c42018188013031060106208220c40244188104831010906200320c40814188042831040306202060c4001c18d800209c8004134800826300104e100209, 0x2050a2010a144100c28808185100070a360000c6900018e10003192000630c000c6440018c480031c08006341000c52100188620031094006281800c4c080188910031112006241400c40580188070031301006248200c4824018822803100d006284100c44820188884031, 0x1600a201c0144c04028920805120900a208a0144034028a10405112080a2221014501202880a405110180a200b0145201028a10205140840a2044814402902892010510c020a21204144808828809105108060a2004c144180428820885100910a20412144042428800c851, 0x40841220448244029048860109109021224044244048848840309100261220122244082448800c89100851220206244001c48d800051c8000a34800147080028c90005186000a32200147020028d04005148400a21880144250028a06005130200a224401444480289050051, 0x912220412444042488800c9110205222010a444100c888003911b0001232400246440048c480091a0801229080244250048a0600913020122244024444804890500913010122482024482404880680914208122241024444204880a4091101812200b0245201048a102091, 0x302022224404444480889050111016022201c0444c040889208111209022208a0444034088a1041111208222221044501208880a4111101822200b0445201088a1021114084222044844402908892011110c02222120444480888880911110806222004c4441804888208911, 0x4030c20206184001c30d800411a4008229081044058208807041130108224821044824208a10441112088222211044052208880c41100588220449044009a088300c1104118220213046c00088d20011192002230c00446440088c480111a0802221880444250088a060111, 0x30100c24820184824030822806100d00c28410184482030888406140480c20290184406030802c06148040c28408185021030811206100a40c24804184300830848106120220c20244184201830801306106010c20822184024430810486101090c200321840814308042861, 0x20a0142412028448205080a40a1101814200b028502105086010a10902142024428420185080130a10091142041228402145082018a10103142000e286c00030c30006191000c34100185210030862006109400c28180184c08030891006111200c241401840580308070061, 0x45044201a0885082110890422111084422030884016110a40222142044428108884089110805222109024424044884048910840322100264420c028841045108048a21020944202128840065108102a2100854420806884040d108003a210940142818028448805088900a1, 0x10928200325040814a0804294104032820206504001ca0d2004219200842602108411421080a442120228420245084009a108300c210019842010b086c00110e040221a0804421880884250110a06022130204422440884448110905022100e044260208849041109048221, 0x302028224405044480a09050141016028201c0504c040a09208141209028208a05040340a08904141110828280905040520a0880c141005828284085050210a0811214100a428248045043008a08481141202228202445042018a08013141060128208225040244a08104941, 0x12084822210905012120880c2410058482810890408912080522412402482180490424092090112410122482004c9041805208208a4100914820412904042520800ca410205482010a904100d208081a41000748360005061800a0c880141484028218805042500a0a060141, 0x14830220306040160c0a102181408430212046040098c0820898100913020412604100cc08003981b0004832400906180120e040241a080482908090431012084a0241302048224409044481209050241016048201c0904c041209208241209048208a0904034120a104241, 0x40846020448c04029180860130109026024044c04048980840330100266020c02c041045808048b0102096020212c040065808102b0100856020806c04040d808003b010c0290360006064400c08620181112030241406049040c09048181045030201a06044820c08884181, 0xa400c03180180405830092086012090c0240458041807008081e01b0006030c00c06440180862030109406028180c04c08180891030111206024140c04058180807030124106024120c04114180806830142086022410c04442180a024301014860200b0c05201180a102301, 0x102007204400e402801c8030039201007220200e410401c8048039005007280100e440201c8104039010807200900e400601ca002039080407204080e402101c9001039080207208040e404081c8003039040107204020e404041c8040839001107200120e400141c8001839, 0x60b2080216408042c808085900810b2001216400142ce000039a00007320000e4c0001cc400039480007308000e490001c8600039820007284000e448001c8300039810007222000e424001cc040039408007241000e501001c8420039044007202800e403001c9010039, 0x40800b2410016501002c842005904400b2028016403002c881005902200b2014016401802c900805910100b2082016402402c802805940080b2201016408202c808405900480b2003016500102c840205902040b2010816400902c900105908020b2080416404082c8011059, 0x1010132082026402404c80280994008132201026420104c81020990084132400426420084c82010990102132000c26402044ce000059a0000b32000164c0002cc40005948000b3080016490002c860005982000b2840016448002c830005981000b2220016424002cc040059, 0x102232004446410048c80809190081232000a464000c8ce0000999000132600026620004ca4000998400132480026430004cc1000994200132240026418004c88800990900133010026502004c90400994040132108026411004c80a009900c0132204026408804c8030099, 0x1100232120046602008ca0401192080232808046421008c82201190140232018046440808c81101190060232402046440408c8208119009023200a046500208c88041190208232021046401208c800c1194004232100846408108c80421190024232400446420088c8201119, 0x180d280081a4201034810206900840d200481a4800834840106904020d202041a4001834820086902010d202021a4020434800886900050d200061a700008cd0001199000232600046620008ca4001198400232480046430008cc1001194200232240046418008cc080119, 0x84000d248001a4300034a10006912000d20c001a6040034888006909000d301001a5020034904006940400d210801a411003480a006900c00d220401a4088034809006900a00d200c01a4804034880806904100d201201a4014034a00406910080d204101a40420348024069, 0x60015222002a4240054c0400a9408015241002a411005480600a9102015204402a401805488080a9041015201202a500205488040a9001815210082a402105480120a9200215210042a400185482008a90081152000a2a7000034d00006990000d260001a6200034a400069, 0x201045220208a41041148048229005045280108a44021148104229001845280088a42011148102229008445240048a420091482012290102452000c8a40405148040a290011452000a8a4000d14c8000a9300015310002a5200054c2000a9240015218002a508005489000a9, 0x10229200445240018a48200949020129202025240204a48002949000329380008a6800114c800229300045310008a5200114c200229240045218008a50801148900229060045302008a44401148480229808045281008a4820114a020229084045208808a40501148060229, 0x840029248005243000a4a10014912002920c005244400a48480149408029241005250100a48420149044029201805240880a48030149201029220205240240a4a004149100829204105240420a4800c149400429210085240810a48042149002429240045242008a48201149, 0x1404920180924408124803024910104920820924024124a00424910084920410924012124800c2494004492100892408112480122492002492100492410092480812490022492000c9241005248100a49010149201029240045248002a49c00029260005262000a4a400149, 0x41031201206250020c4a002189080431204086242008c48201189010231200446240018c481009890005313800092640012498002498800492900092610012492002490c004930400925080124890024906004922200924240124c040249408049241009242101248220249, 0x40046121008c24081184801230908026120804c24040984801130900066120802c240805848040b090009612000ac24000d84c800189880031290006261000c48600189420031224006241800c4c080189110031212006250200c4a020189084031208806240180c48808189, 0x110e200121c40014388001871c0006132000c26200184a40030984006124800c24300184890030906006130200c24440184848030940806124100c25010184842030904406120280c24088184803030910106120820c25002184880430902086120210c24012184800c309, 0x40400e208801c4050038806007120200e220401c4088038809007100a00e200c01c4804038880807104100e201201c4014038880407102080e202101c4012038800c07102040e201081c4009038900107104020e202041c4008838800307104010e204021c40404388040871, 0x40186200230c400261898000b1208016280802c480805888100b1022016201402c401805890080b1101016201202c401405888040b1020416201082c400905890010b1020116202022c402045880088b1000916200062c4c00038a10007112000e20c001c44400389040071, 0xa02a200c05448040a8880815104102a201205440140a8880415101082a200305440210a8900115108022a208045440408a8801115100062a208025440804a8808095100812a200225440024a8800295100032a260010c5080218a040431006086208210c4014218a002431, 0x40049232000644c000c88880191202032220406440480c88030191201032220206440240c88804191001832240046440408c8804099100113232000544c000a8920015112002a20c005444400a8c04015120802a208805440500a8806015120202a220405440880a88090151, 0x20804c28080984110130806026110204c20440984028130803026120104c22020984104130804826100504c22010984082130802426100184c21008984021130801226120024c20804984040930801126104014c204029840405308040a6100114c200129840015308001a61, 0x20206820440d040481a0805034120106822020d040241a0802834110086820210d040121a0810234100846824004d040409a0801134100066820802d040805a08080b4100816820022d040025a08001b412020c421005884c00130920026112004c20c00984440130c040261, 0x100017210002e410005c81000b9010017201002e401005c80100b9001017200102e400105c80010b9000117300001e500003c900007910000f210001e410003c810007901000f201001e401003c801007900100f200101e400103c800107900010f26000d041801a08060341, 0x100033210006641000cc8100199010033201006640100cc8010199001033200106640010cc8001199000133300005650000ac900015910002b210005641000ac810015901002b201005640100ac801015900102b200105640010ac800115900012b300002e500005c90000b9, 0x10006921000d241001a4810034901006920100d240101a4801034900106920010d240011a48001349000169300009a5000134900026910004d210009a4100134810026901004d201009a4010134801026900104d200109a4001134800126900014d300006650000cc9000199, 0x220028004005010700a010e0140418028043005000600a020a0140214028082005008400a0008014020c028041005000200a02020140204028080005008000a0000014dfd901620012c408025880404b1004096200412c400425880024b100019630000d250001a49000349, 0x5402808a005009400a0028014044c028049805011200a01240140048028088805009100a02200140240028008005010f00a011e0140438028047005000e00a021a0140234028086005008c00a0018014042c028045805010a00a01140140424028044805000900a0210014, 0x41c038043807010600e010c01c0018038082807008500e020801c0210038002007010300e010601c000c038081007008200e000401c0404038040807000100e020001c0200038000007001a00a0132014026002800c005011700a012e014045802804b005011500a012a014, 0x408048041009000201201020240004048040009001200e022201c0244038088007009000e002001c043c038047807000f00e021c01c0238038007007010d00e011a01c0034038086007008c00e001801c042c038045807010a00e011401c0424038044807010800e011001c, 0x25404808a009011301200260240448048048809011001201200240040048087809010e012011c0240434048046809008c0120216024022c048005809010a012021202402240480840090008012010e02404180480430090006012020a024001404804200900830120006024, 0x23c05808700b008d016021802c022c05808500b0089016011002c021c05808300b0085016000a02c021005804180b0102016010402c040405804080b0080016000002c0084048090009009f012023c024047404804e009011b0120134024026404804c0090097012012c024, 0x42c06804500d010901a0112034042006804400d010701a010e034041806804300d010501a000a034041006804200d000401a0206034020c06800180d008201a0202034020406800080d010001a0100034005405808a00b0014016012602c024805804880b0090016002002c, 0x20807800100f010101e010203c000407808000f008001e000003c006006804b80d011601a022a034025006804980d009201a0122034004406808800d009001a0020034043c06804780d000f01a021c034023806800700d010d01a011a034003406808600d008c01a0018034, 0x8088080811008102200020440400088040011000f01e021c03c023807800700f010d01e011a03c003407808600f008c01e001803c042c07804580f010a01e011203c042007804400f008701e020c03c021807808280f008501e000a03c021007804180f000301e020403c, 0x480880888110091022002204404400880480110010022021e044023c088087011008e022011a0440430088085811008b022021404402280880848110089022001204404200880440110107022010e044001c08804301100850220108044040c08804181100030220204044, 0x9408809201100a30220144044048408801081101200220040044047c08804f011009d0220238044046c08804d01100990220230044045c08800b8110096022012a044005408808a01100940220028044044c08804981101120220124044]


namespace CheckpointCase_c80_n12
private def coreWords_0 : List Nat := [0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1d03200c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1501e01c3, 0x130220243, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d0360443, 0x1d0320543, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143]
private def coreWords_1 : List Nat := [0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243]
private def coreWords_2 : List Nat := [0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3]
private def coreWords_3 : List Nat := [0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xfd1d63843, 0xf91da3843, 0xfd1f23843, 0xfd1f63843, 0xf11d23943, 0xfb1e23943, 0xf51d639c3, 0xff1d639c3, 0xfb1ee39c3, 0xf51e23bc3, 0xf91ea3bc3, 0x758e10160044, 0x768e101a0044, 0x7c8e10320044, 0x7d8e10360044, 0x748e301200c4, 0x778e301e00c4, 0x7c8e303200c4, 0x7e8e303a00c4, 0x748e50120144, 0x768e501a0144, 0x7a8e502a0144, 0x7d8e50360144, 0x758e701601c4, 0x758e90160244, 0x788e90220244, 0x798e90260244, 0x7a8eb02a02c4, 0x7e8eb03a02c4, 0x7c8ed0320344, 0x7d8ed0360344, 0x798ef02603c4, 0x7a8ef02a03c4, 0x7c8ef03203c4, 0x7d8f10360444, 0x7c8f50320544, 0x7e8fb03a06c4, 0x668c105a0844, 0x6b8c106e0844, 0x6c8c10720844, 0x6d8c10760844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x668c505a0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x658c705609c4, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x658c90560a44, 0x688c90620a44, 0x698c90660a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6a8cf06a0bc4, 0x6b8cf06e0bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6d8d30760cc4, 0x6c8d50720d44, 0x6e8d507a0d44, 0x6c8d70720dc4, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x568a109a1044, 0x5b8a10ae1044, 0x5c8a10b21044, 0x5d8a10b61044, 0x5e8a10ba1044, 0x5f8a10be1044, 0x538a308e10c4, 0x548a309210c4, 0x568a309a10c4, 0x578a309e10c4, 0x598a30a610c4, 0x5c8a30b210c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144, 0x548a50921144]
private def coreWords_4 : List Nat := [0x568a509a1144, 0x588a50a21144, 0x5a8a50aa1144, 0x5c8a50b21144, 0x5d8a50b61144, 0x5f8a50be1144, 0x558a709611c4, 0x578a709e11c4, 0x5a8a70aa11c4, 0x5b8a70ae11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x598a90a61244, 0x5b8a90ae1244, 0x5e8a90ba1244, 0x5f8a90be1244, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5e8ab0ba12c4, 0x5f8ab0be12c4, 0x598ad0a61344, 0x5c8ad0b21344, 0x5d8ad0b61344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x5c8af0b213c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5d8b10b61444, 0x5e8b10ba1444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5c8b70b215c4, 0x5d8b70b615c4, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x468810da1844, 0x4b8810ee1844, 0x4c8810f21844, 0x4d8810f61844, 0x4e8810fa1844, 0x4f8810fe1844, 0x438830ce18c4, 0x448830d218c4, 0x468830da18c4, 0x478830de18c4, 0x498830e618c4, 0x4c8830f218c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x448850d21944, 0x468850da1944, 0x488850e21944, 0x4a8850ea1944, 0x4c8850f21944, 0x4d8850f61944, 0x4f8850fe1944, 0x458870d619c4, 0x478870de19c4, 0x4a8870ea19c4, 0x4b8870ee19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x488890e21a44, 0x498890e61a44, 0x4b8890ee1a44, 0x4e8890fa1a44, 0x4f8890fe1a44, 0x4a88b0ea1ac4, 0x4b88b0ee1ac4, 0x4e88b0fa1ac4, 0x4f88b0fe1ac4, 0x4988d0e61b44, 0x4c88d0f21b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x4c88f0f21bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4d8910f61c44, 0x4e8910fa1c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4c8970f21dc4, 0x4d8970f61dc4, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x7b8e10ee1844, 0x7c8e10f21844, 0x7d8e10f61844, 0x7e8e10fa1844, 0x7f8e10fe1844, 0x778e30de18c4, 0x7c8e30f218c4, 0x778e70de19c4, 0x7a8e70ea19c4, 0x7d8e70f619c4, 0x7f8e70fe19c4, 0x798e90e61a44, 0x7e8e90fa1a44, 0x7a8eb0ea1ac4, 0x7c8ed0f21b44, 0x7d8ed0f61b44, 0x7f8ed0fe1b44, 0x788ef0e21bc4, 0x7a8ef0ea1bc4, 0x7c8ef0f21bc4, 0x7d8f10f61c44]
private def coreWords_5 : List Nat := [0x7c8f50f21d44, 0x7c8f70f21dc4, 0x6b8c112e2044, 0x6c8c11322044, 0x6e8c113a2044, 0x638c310e20c4, 0x648c311220c4, 0x698c312620c4, 0x6e8c313a20c4, 0x6f8c313e20c4, 0x648c51122144, 0x688c51222144, 0x6a8c512a2144, 0x6c8c51322144, 0x6f8c513e2144, 0x6a8c712a21c4, 0x6b8c712e21c4, 0x6d8c713621c4, 0x6f8c713e21c4, 0x698c91262244, 0x6b8c912e2244, 0x6e8c913a2244, 0x6b8cb12e22c4, 0x6f8cb13e22c4, 0x698cd1262344, 0x6c8cd1322344, 0x688cf12223c4, 0x698cf12623c4, 0x6b8cf12e23c4, 0x6d8d11362444, 0x6e8d113a2444, 0x6b8d312e24c4, 0x6d8d313624c4, 0x6c8d51322544, 0x6e8d513a2544, 0x6c8d713225c4, 0x6d8d713625c4, 0x6e8d913a2644, 0x6e8db13a26c4, 0x7c8e317228c4, 0x7a8e516a2944, 0x7c8e51722944, 0x7f8e517e2944, 0x7b8eb16e2ac4, 0x7d8f31762cc4, 0x7e8f917a2e44, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0xd8120220080085, 0xd8180220200085, 0xd81a0220280085, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0xf01b0240380105, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x740b81501a01c0286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0xd81802c0200305, 0xd81a02c0280305, 0xf01b02c0380305, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0xf81b03003c0405, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0xf81b03403c0505, 0x7c0e81a01e0340506, 0xf81e03603c0705, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0x901182000800c0006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006, 0xa8148200140240006, 0x941102100a0080086, 0x158220420080085, 0x158280420200085, 0x1582a0420280085, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106]
private def coreWords_6 : List Nat := [0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xb0140250180200286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0x1d8320620080085, 0xe01a8310100140086, 0xf41a83101a0140086, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xf01c8350180240286, 0xf41e03501a0300286, 0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x11c2104000e0080006, 0x124210400120080006, 0x1242184001200c0006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x1142104100a0080086, 0x258420820080085, 0x258480820200085, 0x2584a0820280085, 0x1342504101a0280086, 0x1382384201c01c0106, 0x1382484201c0240106, 0x2704b0840380105, 0x130220430180100186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x11c2304400e0180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206, 0x1382384601c01c0306, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705, 0x13c2684c01e0340606, 0x148288500040040006]
private def coreWords_7 : List Nat := [0x160288500100040006, 0x168288500140040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1642985001200c0006, 0x1682a0500140100006, 0x1682c8500140240006, 0x1542905100a0080086, 0x2d8520a20080085, 0x2d8580a20200085, 0x2d85a0a20280085, 0x1742d05101a0280086, 0x15c2a85200e0140106, 0x1642a8520120140106, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x2f05b0a40380105, 0x1582a05300c0100186, 0x1702a0530180100186, 0x1602b0530100180186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x15c2b05400e0180206, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x1702c0550180200286, 0x1702c8550180240286, 0x1782b85601c01c0306, 0x2d8580ac0200305, 0x2d85a0ac0280305, 0x2f05b0ac0380305, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x17c2e85a01e0340506, 0x2f85e0b603c0705, 0x17c2e85c01e0340606, 0x188308600040040006, 0x19c3106000e0080006, 0x1a4310600120080006, 0x1a03186001000c0006, 0x1a43186001200c0006, 0x19c3206000e0100006, 0x1a8320600140100006, 0x1a8348600140240006, 0x1943106100a0080086, 0x358620c20080085, 0x358680c20200085, 0x3586a0c20280085, 0x1b43506101a0280086, 0x1a4328620120140106, 0x1b83386201c01c0106, 0x1b83486201c0240106, 0x3706b0c40380105, 0x1983206300c0100186, 0x1b0320630180100186, 0x1a0330630100180186, 0x1b83306301c0180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x1b83486301c0240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x1a0330650100180286, 0x1b0348650180240286, 0x1b43606501a0300286, 0x1b83386601c01c0306, 0x358680cc0200305, 0x3586a0cc0280305, 0x3706b0cc0380305, 0x1bc3686701e0340386, 0x1bc3706701e0380386, 0x3786b0d003c0405, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x3786b0d403c0505, 0x1bc3686a01e0340506, 0x3786e0d603c0705, 0x1bc3686c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986]
private def coreWords_8 : List Nat := [0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86, 0xbc1702703e0780b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1602903e0700c86, 0xbc1702903e0780c86, 0xbc1682a03e0740d06, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xf81d83203c06c0906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xec1d0360360680b06, 0xf81d83603c06c0b06, 0xfc1e83703e0740b86, 0xfc1f03703e0780b86, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1f03903e0780c86, 0xfc1e83a03e0740d06, 0xfc1f03b03e0780d86, 0xfc1e83c03e0740e06, 0x108208400240440806, 0x120208400300440806, 0x11c2104002e0480806, 0x1102184002804c0806, 0x1242184003204c0806, 0x11c2204002e0500806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x11c2284202e0540906, 0x124228420320540906, 0x1382384203c05c0906, 0x1382484203c0640906, 0x1382584203c06c0906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x130240430380600986, 0x130248430380640986, 0x1382484303c0640986, 0x11c2304402e0580a06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x1342384503a05c0a86, 0x130240450380600a86, 0x130248450380640a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x1382584603c06c0b06, 0x13c2684703e0740b86, 0x13c2584803e06c0c06, 0x13c2604803e0700c06, 0x13c2604903e0700c86, 0x13c2684c03e0740e06]
private def coreWords_9 : List Nat := [0x148288500240440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x16c290510360480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886, 0x16c2d0510360680886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782c85203c0640906, 0x1782d85203c06c0906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1602b0530300580986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86, 0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x16c2c0560360600b06, 0x16c2d0560360680b06, 0x17c2e85703e0740b86, 0x17c2d85803e06c0c06, 0x17c2e05803e0700c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0x17c2e85a03e0740d06, 0x17c2e85c03e0740e06, 0x1e03987003004c0806, 0x1e83a0700340500806, 0x1e83c8700340640806, 0x1d43907102a0480886, 0x1e43a8720320540906, 0x1d83a07302c0500986, 0x1f03a0730380500986, 0x1e03b0730300580986, 0x1f03c0730380600986, 0x1f03c8730380640986, 0x1f83c87303c0640986, 0x1f43b87403a05c0a06, 0x1f43d07403a0680a06, 0x1f43e07403a0700a06, 0x1dc3b07502e0580a86, 0x1e03b0750300580a86, 0x1f83d87603c06c0b06, 0x1fc3e87a03e0740d06, 0x1fc3e87c03e0740e06, 0xc8188300440841006, 0xe0188300500841006, 0xe8188300540841006, 0xdc1903004e0881006, 0xe4190300520881006, 0xd01983004808c1006, 0xe01983005008c1006, 0xe41983005208c1006, 0xdc1a03004e0901006, 0xe81a0300540901006, 0xe81c8300540a41006, 0xd41903104a0881086, 0xec190310560881086, 0xe01a8310500941086, 0xf41a83105a0941086, 0xec1c0310560a01086, 0xec1d0310560a81086, 0xf41d03105a0a81086, 0xdc1a83204e0941106, 0xe41a8320520941106, 0xf81b83205c09c1106, 0xf81c83205c0a41106, 0xf81d83205c0ac1106, 0xd81a03304c0901186, 0xf01a0330580901186, 0xe01b0330500981186, 0xf81b03305c0981186, 0xf01c0330580a01186, 0xf01c8330580a41186, 0xf81c83305c0a41186, 0xdc1b03404e0981206, 0xe81b0340540981206, 0xf41b83405a09c1206, 0xf41d03405a0a81206, 0xf41e03405a0b01206, 0xdc1b03504e0981286, 0xe01b0350500981286, 0xf41b83505a09c1286, 0xf01c0350580a01286, 0xf01c8350580a41286, 0xf41e03505a0b01286, 0xf81b83605c09c1306, 0xec1c0360560a01306, 0xec1d0360560a81306, 0xf81d83605c0ac1306, 0xfc1e83705e0b41386, 0xfc1e03805e0b01406, 0xfc1d03905e0a81486, 0xfc1e83c05e0b41606, 0x108208400440841006, 0x120208400500841006]
private def coreWords_10 : List Nat := [0x128208400540841006, 0x11c2104004e0881006, 0x1242184005208c1006, 0x11c2204004e0901006, 0x1142104104a0881086, 0x12c210410560881086, 0x120228410500941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1382384205c09c1106, 0x1182204304c0901186, 0x130220430580901186, 0x120230430500981186, 0x130248430580a41186, 0x1342384405a09c1206, 0x1342384505a09c1286, 0x130240450580a01286, 0x130248450580a41286, 0x1382384605c09c1306, 0x12c240460560a01306, 0x188308600440841006, 0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1a4310600520881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1b43286105a0941086, 0x1ac340610560a01086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1b83486205c0a41106, 0x1b83586205c0ac1106, 0x1983206304c0901186, 0x1b0320630580901186, 0x1b0340630580a01186, 0x1b0348630580a41186, 0x1b83486305c0a41186, 0x19c3306404e0981206, 0x1a8330640540981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x19c3306504e0981286, 0x1b43386505a09c1286, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1ac340660560a01306, 0x1ac350660560a81306, 0x1bc3686705e0b41386, 0x1bc3706705e0b81386, 0x1bc3686c05e0b41606, 0x1dc3907004e0881006, 0x1d03987004808c1006, 0x1e83c8700540a41006, 0x1d43907104a0881086, 0x1e03a8710500941086, 0x1f43a87105a0941086, 0x1e03b0730500981186, 0x1e83b0740540981206, 0x1f43e07405a0b01206, 0x1fc3e07905e0b01486, 0x1fc3e87a05e0b41506, 0x148288500640c41806, 0x160288500700c41806, 0x168288500740c41806, 0x15c2905006e0c81806, 0x164290500720c81806, 0x150298500680cc1806, 0x160298500700cc1806, 0x164298500720cc1806, 0x15c2a05006e0d01806, 0x1682a0500740d01806, 0x1682c8500740e41806, 0x1542905106a0c81886, 0x16c290510760c81886, 0x1602a8510700d41886, 0x1742a85107a0d41886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x1742d05107a0e81886, 0x15c2a85206e0d41906, 0x1642a8520720d41906, 0x1782b85207c0dc1906, 0x1782c85207c0e41906, 0x1582a05306c0d01986, 0x1702a0530780d01986, 0x1602b0530700d81986, 0x1782b05307c0d81986, 0x1702c0530780e01986, 0x1702c8530780e41986, 0x15c2b05406e0d81a06, 0x1682b0540740d81a06, 0x1742b85407a0dc1a06, 0x1742d05407a0e81a06, 0x1742e05407a0f01a06, 0x15c2b05506e0d81a86, 0x1602b0550700d81a86, 0x1742b85507a0dc1a86, 0x1702c0550780e01a86, 0x1702c8550780e41a86, 0x1742e05507a0f01a86, 0x1782b85607c0dc1b06, 0x16c2c0560760e01b06, 0x16c2d0560760e81b06, 0x1782d85607c0ec1b06, 0x17c2e05807e0f01c06, 0x17c2d05907e0e81c86, 0x17c2e85c07e0f41e06, 0x188308600640c41806]
private def coreWords_11 : List Nat := [0x1a0308600700c41806, 0x1a8308600740c41806, 0x19c3106006e0c81806, 0x1a4310600720c81806, 0x190318600680cc1806, 0x1a0318600700cc1806, 0x1a4318600720cc1806, 0x19c3206006e0d01806, 0x1a8320600740d01806, 0x1a8348600740e41806, 0x1943106106a0c81886, 0x1a0328610700d41886, 0x1b43286107a0d41886, 0x1ac340610760e01886, 0x1ac350610760e81886, 0x1b43506107a0e81886, 0x19c3286206e0d41906, 0x1a4328620720d41906, 0x1b83386207c0dc1906, 0x1983206306c0d01986, 0x1b0320630780d01986, 0x1b83306307c0d81986, 0x1b0340630780e01986, 0x1b0348630780e41986, 0x1b83486307c0e41986, 0x19c3306406e0d81a06, 0x1a8330640740d81a06, 0x1b43386407a0dc1a06, 0x1b43506407a0e81a06, 0x1b43606407a0f01a06, 0x19c3306506e0d81a86, 0x1a0330650700d81a86, 0x1b43386507a0dc1a86, 0x1b0340650780e01a86, 0x1b0348650780e41a86, 0x1b43606507a0f01a86, 0x1ac340660760e01b06, 0x1ac350660760e81b06, 0x1b83586607c0ec1b06, 0x1bc3686707e0f41b86, 0x1bc3706707e0f81b86, 0x1bc3506907e0e81c86, 0x1bc3606907e0f01c86, 0x1bc3686c07e0f41e06, 0x148288500841042006, 0x168288500941042006, 0x1642985009210c2006, 0x15c2a05008e1102006, 0x1682a0500941102006, 0x1542905108a1082086, 0x16c2c0510961202086, 0x1782b85209c11c2106, 0x1782c85209c1242106, 0x1582a05308c1102186, 0x1702a0530981102186, 0x1602b0530901182186, 0x1702c0530981202186, 0x1702c8530981242186, 0x15c2b05408e1182206, 0x1682b0540941182206, 0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1742b85509a11c2286, 0x1702c0550981202286, 0x16c2d0560961282306, 0x17c2e05809e1302406, 0x17c2e85c09e1342606, 0x1ec3d0710961282086, 0x188308600a41442806, 0x1a0308600b01442806, 0x1a8308600b41442806, 0x19c310600ae1482806, 0x1a4310600b21482806, 0x190318600a814c2806, 0x1a0318600b014c2806, 0x1a4318600b214c2806, 0x19c320600ae1502806, 0x1a8320600b41502806, 0x1a8348600b41642806, 0x194310610aa1482886, 0x1ac310610b61482886, 0x1a0328610b01542886, 0x1b4328610ba1542886, 0x1ac340610b61602886, 0x1ac350610b61682886, 0x19c328620ae1542906, 0x1a4328620b21542906, 0x1b8338620bc15c2906, 0x1b8348620bc1642906, 0x1b8358620bc16c2906, 0x198320630ac1502986, 0x1a0330630b01582986, 0x1b8330630bc1582986, 0x1b0340630b81602986, 0x1b0348630b81642986, 0x1b8348630bc1642986, 0x19c330640ae1582a06, 0x1a8330640b41582a06, 0x1b4338640ba15c2a06, 0x1b4350640ba1682a06, 0x19c330650ae1582a86, 0x1a0330650b01582a86, 0x1b4338650ba15c2a86, 0x1b0340650b81602a86, 0x1b0348650b81642a86, 0x1b4360650ba1702a86, 0x1b8338660bc15c2b06, 0x1ac340660b61602b06, 0x1ac350660b61682b06, 0x1bc360680be1702c06, 0x1bc350690be1682c86, 0x1bc3686c0be1742e06, 0x1e0388700d01843006, 0x1e83c8700d41a43006, 0x1f43a8710da1943086, 0x1f43b8740da19c3206, 0x1f43d0740da1a83206, 0x1e03b0750d01983286, 0x1fc3d87a0de1ac3506, 0x1fc3e87a0de1b43506]
private def coreWords_12 : List Nat := [0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa4100190200240006, 0xa81001a0200280006, 0x88108120220080086, 0xa0108180220200086, 0xa81081a0220280086, 0x158210360440085, 0xb41081d0220340086, 0x9c1101702401c0106, 0xa4110190240240106, 0x158220360480105, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0x9c1281702a01c0286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0x158260360580305, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0x158280360600405, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0x1582a0360680505, 0xb41501d0340340506, 0xbc1501f03403c0506, 0x1702b03c06c0705, 0x1782b03e06c0785, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc8180120200080006, 0xcc1801302000c0006, 0xdc1801702001c0006, 0xe0180180200200006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0x1d8310360440085, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0x1d8320360480105, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0x1d8360360580305, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x1d8380360600405, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x1d83a0360680505, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0x1f03b03c06c0705, 0x1f83b03e06c0785, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x11c2001702001c0006, 0x108208120220080086, 0x120208180220200086, 0x1282081a0220280086, 0x258410360440085, 0x1342081d0220340086, 0x11c2101702401c0106]
private def coreWords_13 : List Nat := [0x124210190240240106, 0x258420360480105, 0x1302181c0260300186, 0x1382181e0260380186, 0x118220160280180206, 0x11c2201702801c0206, 0x1282201a0280280206, 0x1302201c0280300206, 0x1182281602a0180286, 0x1242281902a0240286, 0x1302281c02a0300286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x258460360580305, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x258480360600405, 0x1302401c0300300406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x2584a0360680505, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x2704b03c06c0705, 0x2784b03e06c0785, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2701f03c03c0706, 0x144280110200040006, 0x148280120200080006, 0x15c2801702001c0006, 0x160280180200200006, 0x1682801a0200280006, 0x154288150220140086, 0x160288180220200086, 0x1682881a0220280086, 0x2d8510360440085, 0x1742881d0220340086, 0x154290150240140106, 0x15c2901702401c0106, 0x164290190240240106, 0x2d8520360480105, 0x1782901e0240380106, 0x150298140260100186, 0x158298160260180186, 0x160298180260200186, 0x164298190260240186, 0x1702981c0260300186, 0x1782981e0260380186, 0x1582a0160280180206, 0x15c2a01702801c0206, 0x1682a01a0280280206, 0x1702a01c0280300206, 0x1742a01d0280340206, 0x1582a81602a0180286, 0x1642a81902a0240286, 0x1702a81c02a0300286, 0x15c2b01702c01c0306, 0x1602b01802c0200306, 0x1682b01a02c0280306, 0x2d8560360580305, 0x1782b01e02c0380306, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x17c2b81f02e03c0386, 0x2d8580360600405, 0x1702c01c0300300406, 0x17c2c01f03003c0406, 0x1682c81a0320280486, 0x1702c81c0320300486, 0x1782c81e0320380486, 0x17c2c81f03203c0486, 0x2d85a0360680505, 0x1742d01d0340340506, 0x17c2d01f03403c0506, 0x2f05b03c06c0705, 0x2f85b03e06c0785, 0x1742e01d0380340606, 0x17c2e01f03803c0606, 0x17c2e81f03a03c0686, 0x17c2f01f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xd0180240400100006, 0xdc1802704001c0006, 0xe0180280400200006, 0xe4180290400240006, 0xe81802a0400280006, 0xc8188220420080086, 0xe0188280420200086, 0xe81882a0420280086, 0x1d8310560840085, 0xf41882d0420340086, 0xd4190250440140106, 0xdc1902704401c0106, 0xe4190290440240106, 0x1d8320560880105, 0xf81902e0440380106, 0xd0198240460100186, 0xd8198260460180186, 0xe0198280460200186, 0xe4198290460240186, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe81a02a0480280206, 0xf01a02c0480300206, 0xf41a02d0480340206, 0xd81a82604a0180286, 0xdc1a82704a01c0286, 0xe01a82804a0200286, 0xe41a82904a0240286, 0xf01a82c04a0300286, 0xdc1b02704c01c0306]
private def coreWords_14 : List Nat := [0xe01b02804c0200306, 0xe81b02a04c0280306, 0x1d8360560980305, 0xf81b02e04c0380306, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xfc1b82f04e03c0386, 0x1d8380560a00405, 0xf01c02c0500300406, 0xfc1c02f05003c0406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0x1d83a0560a80505, 0xf41d02d0540340506, 0xfc1d02f05403c0506, 0x1f03b05c0ac0705, 0x1f83b05e0ac0785, 0xf41e02d0580340606, 0xfc1e02f05803c0606, 0xfc1e82f05a03c0686, 0xfc1f02f05c03c0706, 0x108200220400080006, 0x11c2002704001c0006, 0x1282002a0400280006, 0x108208220420080086, 0x258410560840085, 0x1342082d0420340086, 0x114210250440140106, 0x11c2102704401c0106, 0x258420560880105, 0x110218240460100186, 0x1302182c0460300186, 0x1382182e0460380186, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1182282604a0180286, 0x1242282904a0240286, 0x1302282c04a0300286, 0x11c2302704c01c0306, 0x1282302a04c0280306, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x258480560a00405, 0x1302402c0500300406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x2584a0560a80505, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x2704b05c0ac0705, 0x2784b05e0ac0785, 0x1342602d0580340606, 0x13c2602f05803c0606, 0x184300210400040006, 0x188300220400080006, 0x190300240400100006, 0x19c3002704001c0006, 0x1a0300280400200006, 0x188308220420080086, 0x1a0308280420200086, 0x1a83082a0420280086, 0x358610560840085, 0x1b43082d0420340086, 0x19c3102704401c0106, 0x1a4310290440240106, 0x358620560880105, 0x1b83102e0440380106, 0x190318240460100186, 0x1a4318290460240186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x198320260480180206, 0x19c3202704801c0206, 0x1a83202a0480280206, 0x1b03202c0480300206, 0x1b43202d0480340206, 0x19c3302704c01c0306, 0x1a03302804c0200306, 0x1a83302a04c0280306, 0x358660560980305, 0x1b83302e04c0380306, 0x1b43382d04e0340386, 0x1b83382e04e0380386, 0x1bc3382f04e03c0386, 0x358680560a00405, 0x1b03402c0500300406, 0x1bc3402f05003c0406, 0x1a83482a0520280486, 0x1b03482c0520300486, 0x1b83482e0520380486, 0x3586a0560a80505, 0x1b43502d0540340506, 0x1bc3502f05403c0506, 0x3706b05c0ac0705, 0x3786b05e0ac0785, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x1bc3682f05a03c0686, 0x1bc3702f05c03c0706, 0x144280310600040006, 0x148280320600080006, 0x15c2803706001c0006, 0x160280380600200006, 0x164280390600240006, 0x1682803a0600280006, 0x148288320620080086, 0x154288350620140086, 0x160288380620200086, 0x1682883a0620280086, 0x2d8510760c40085, 0x1742883d0620340086, 0x154290350640140106, 0x15c2903706401c0106, 0x164290390640240106, 0x2d8520760c80105, 0x1782903e0640380106]
private def coreWords_15 : List Nat := [0x150298340660100186, 0x160298380660200186, 0x164298390660240186, 0x1702983c0660300186, 0x1782983e0660380186, 0x15c2a03706801c0206, 0x1702a03c0680300206, 0x1742a03d0680340206, 0x1582a83606a0180286, 0x1642a83906a0240286, 0x15c2b03706c01c0306, 0x1682b03a06c0280306, 0x2d8560760d80305, 0x1782b03e06c0380306, 0x1742b83d06e0340386, 0x1782b83e06e0380386, 0x2d8580760e00405, 0x1702c03c0700300406, 0x1682c83a0720280486, 0x1702c83c0720300486, 0x1782c83e0720380486, 0x2d85a0760e80505, 0x1742d03d0740340506, 0x17c2d03f07403c0506, 0x2f05b07c0ec0705, 0x2f85b07e0ec0785, 0x1742e03d0780340606, 0x17c2f03f07c03c0706, 0x188300320600080006, 0x190300340600100006, 0x19c3003706001c0006, 0x1a0300380600200006, 0x1a4300390600240006, 0x1a83003a0600280006, 0x188308320620080086, 0x194308350620140086, 0x1a0308380620200086, 0x1a83083a0620280086, 0x358610760c40085, 0x1b43083d0620340086, 0x194310350640140106, 0x1a4310390640240106, 0x358620760c80105, 0x1b83103e0640380106, 0x190318340660100186, 0x198318360660180186, 0x1a4318390660240186, 0x1b03183c0660300186, 0x1b83183e0660380186, 0x19c3203706801c0206, 0x1a83203a0680280206, 0x1b03203c0680300206, 0x1983283606a0180286, 0x1b03283c06a0300286, 0x19c3303706c01c0306, 0x1a03303806c0200306, 0x1a83303a06c0280306, 0x358660760d80305, 0x1b43383d06e0340386, 0x1b83383e06e0380386, 0x1bc3383f06e03c0386, 0x358680760e00405, 0x1b03403c0700300406, 0x1a83483a0720280486, 0x1b03483c0720300486, 0x1b83483e0720380486, 0x1bc3483f07203c0486, 0x3586a0760e80505, 0x1b43503d0740340506, 0x1bc3503f07403c0506, 0x3706b07c0ec0705, 0x3786b07e0ec0785, 0x1b43603d0780340606, 0x1bc3603f07803c0606, 0x1bc3703f07c03c0706, 0x148280420800080006, 0x164280490800240006, 0x148288420820080086, 0x154288450820140086, 0x160288480820200086, 0x1682884a0820280086, 0x2d8510961040085, 0x164290490840240106, 0x2d8520961080105, 0x1782904e0840380106, 0x1782984e0860380186, 0x15c2a04708801c0206, 0x1682a04a0880280206, 0x1702a04c0880300206, 0x1582a84608a0180286, 0x1682b04a08c0280306, 0x2d8560961180305, 0x1782b04e08c0380306, 0x1782b84e08e0380386, 0x2d8580961200405, 0x1702c04c0900300406, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x2d85a0961280505, 0x17c2d04f09403c0506, 0x2f05b09c12c0705, 0x2f85b09e12c0785, 0x17c2e04f09803c0606, 0x184300510a00040006, 0x188300520a00080006, 0x18c300530a000c0006, 0x19c300570a001c0006, 0x1a4300590a00240006, 0x1a83005a0a00280006, 0x188308520a20080086, 0x194308550a20140086, 0x1a0308580a20200086, 0x1a83085a0a20280086, 0x358610b61440085, 0x194310550a40140106, 0x1a4310590a40240106, 0x358620b61480105, 0x1b83105e0a40380106]
private def coreWords_16 : List Nat := [0x190318540a60100186, 0x198318560a60180186, 0x1a0318580a60200186, 0x1a4318590a60240186, 0x1b03185c0a60300186, 0x1b83185e0a60380186, 0x1a83205a0a80280206, 0x1b03205c0a80300206, 0x198328560aa0180286, 0x1a4328590aa0240286, 0x1a0330580ac0200306, 0x1a83305a0ac0280306, 0x358660b61580305, 0x1b83305e0ac0380306, 0x1b43385d0ae0340386, 0x1b83385e0ae0380386, 0x358680b61600405, 0x1b03405c0b00300406, 0x1bc3405f0b003c0406, 0x1a83485a0b20280486, 0x1b03485c0b20300486, 0x3586a0b61680505, 0x1b43505d0b40340506, 0x1bc3505f0b403c0506, 0x3706b0bc16c0705, 0x3786b0be16c0785, 0x1bc3605f0b803c0606, 0x1bc3705f0bc03c0706, 0xc4180210400440806, 0xc8180220400480806, 0xcc1802304004c0806, 0xd0180240400500806, 0xdc1802704005c0806, 0xe0180280400600806, 0xe4180290400640806, 0xe81802a0400680806, 0xc8188220420480886, 0xd4188250420540886, 0xe0188280420600886, 0xe81882a0420680886, 0xf41882d0420740886, 0xd4190250440540906, 0xdc1902704405c0906, 0xe4190290440640906, 0xd0198240460500986, 0xd8198260460580986, 0xe0198280460600986, 0xe4198290460640986, 0xf01982c0460700986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe81a02a0480680a06, 0xf01a02c0480700a06, 0xf41a02d0480740a06, 0xd81a82604a0580a86, 0xdc1a82704a05c0a86, 0xe01a82804a0600a86, 0xe41a82904a0640a86, 0xf01a82c04a0700a86, 0xf41a82d04a0740a86, 0xdc1b02704c05c0b06, 0xe01b02804c0600b06, 0xe81b02a04c0680b06, 0xf81b02e04c0780b06, 0xf41b82d04e0740b86, 0xf01c02c0500700c06, 0xe81c82a0520680c86, 0xf01c82c0520700c86, 0xf81c82e0520780c86, 0xf41e02d0580740e06, 0x104200210400440806, 0x10c2002304004c0806, 0x110200240400500806, 0x11c2002704005c0806, 0x120200280400600806, 0x124200290400640806, 0x1342082d0420740886, 0x114210250440540906, 0x11c2102704405c0906, 0x124210290440640906, 0x1302182c0460700986, 0x118220260480580a06, 0x11c2202704805c0a06, 0x1302202c0480700a06, 0x1342202d0480740a06, 0x1182282604a0580a86, 0x11c2282704a05c0a86, 0x1242282904a0640a86, 0x1302282c04a0700a86, 0x1342282d04a0740a86, 0x1382302e04c0780b06, 0x1342382d04e0740b86, 0x1342602d0580740e06, 0x1cc3802304004c0806, 0x1d0380240400500806, 0x1e83802a0400680806, 0x1f83902e0440780906, 0x1d83a0260480580a06, 0x1e83a02a0480680a06, 0x1d83a82604a0580a86, 0x1f83b82e04e0780b86, 0x1f83c82e0520780c86, 0x1f43e02d0580740e06, 0x144280310600440806, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806, 0x15c2803706005c0806, 0x160280380600600806, 0x164280390600640806, 0x1682803a0600680806, 0x148288320620480886, 0x154288350620540886, 0x160288380620600886, 0x1682883a0620680886, 0x16c2883b06206c0886, 0x1742883d0620740886, 0x15c2903706405c0906, 0x150298340660500986, 0x160298380660600986]
private def coreWords_17 : List Nat := [0x1702983c0660700986, 0x1582a0360680580a06, 0x15c2a03706805c0a06, 0x1682a03a0680680a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86, 0x15c2a83706a05c0a86, 0x1602a83806a0600a86, 0x1642a83906a0640a86, 0x1702a83c06a0700a86, 0x1742a83d06a0740a86, 0x15c2b03706c05c0b06, 0x1602b03806c0600b06, 0x1682b03a06c0680b06, 0x1742b83d06e0740b86, 0x17c2b83f06e07c0b86, 0x1702c03c0700700c06, 0x1682c83a0720680c86, 0x1702c83c0720700c86, 0x1742d03d0740740d06, 0x1742e03d0780740e06, 0x17c2e03f07807c0e06, 0x150280440800500806, 0x15c2804708005c0806, 0x160288480820600886, 0x1742884d0820740886, 0x150298440860500986, 0x1702984c0860700986, 0x15c2a04708805c0a06, 0x1702a04c0880700a06, 0x1742a04d0880740a06, 0x1582a84608a0580a86, 0x1602a84808a0600a86, 0x1702a84c08a0700a86, 0x1742a84d08a0740a86, 0x1702c04c0900700c06, 0x1742e04d0980740e06, 0x17c2e04f09807c0e06, 0x1f83904e0840780906, 0x184300310600841006, 0x188300320600881006, 0x18c3003306008c1006, 0x190300340600901006, 0x19c3003706009c1006, 0x1a0300380600a01006, 0x1a4300390600a41006, 0x1a83003a0600a81006, 0x194308350620941086, 0x1a0308380620a01086, 0x1a83083a0620a81086, 0x1b43083d0620b41086, 0x194310350640941106, 0x19c3103706409c1106, 0x1ac3103b0640ac1106, 0x190318340660901186, 0x198318360660981186, 0x1a4318390660a41186, 0x1b03183c0660b01186, 0x198320360680981206, 0x19c3203706809c1206, 0x1a83203a0680a81206, 0x1b03203c0680b01206, 0x1b43203d0680b41206, 0x1983283606a0981286, 0x19c3283706a09c1286, 0x1a43283906a0a41286, 0x1b03283c06a0b01286, 0x19c3303706c09c1306, 0x1a83303a06c0a81306, 0x1b83303e06c0b81306, 0x1b43383d06e0b41386, 0x1bc3383f06e0bc1386, 0x1b03403c0700b01406, 0x1a83483a0720a81486, 0x1b03483c0720b01486, 0x1b43503d0740b41506, 0x1b43603d0780b41606, 0x1ec3886b0c20ac1086, 0x1f43a86d0ca0b41286, 0x184300510a00c41806, 0x18c300530a00cc1806, 0x190300540a00d01806, 0x19c300570a00dc1806, 0x1a0300580a00e01806, 0x1a4300590a00e41806, 0x1a83005a0a00e81806, 0x188308520a20c81886, 0x194308550a20d41886, 0x1a0308580a20e01886, 0x1b43085d0a20f41886, 0x19c310570a40dc1906, 0x1a4310590a40e41906, 0x198318560a60d81986, 0x1a0318580a60e01986, 0x1b03185c0a60f01986, 0x198320560a80d81a06, 0x19c320570a80dc1a06, 0x1b03205c0a80f01a06, 0x1b43205d0a80f41a06, 0x19c328570aa0dc1a86, 0x1a0328580aa0e01a86, 0x1a4328590aa0e41a86, 0x1b43285d0aa0f41a86, 0x19c330570ac0dc1b06, 0x1a83485a0b20e81c86, 0x1b43605d0b80f41e06, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x760ac0d83, 0x3c0580700604]
private def coreWords_18 : List Nat := [0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x400400400004, 0x410420440084, 0x420440480104, 0x4304604c0184, 0x440480500204, 0x4504a0540284, 0x4604c0580304, 0x4704e05c0384, 0x480500600404, 0x490520640484, 0x4a0540680504, 0x960ac0d83, 0x4c0580700604, 0x4d05a0740684, 0x4e05c0780704, 0x4f05e07c0784, 0x500600400004, 0x510620440084, 0x520640480104, 0x5306604c0184, 0x540680500204, 0x5506a0540284, 0x5606c0580304, 0x5706e05c0384, 0x580700600404, 0x590720640484, 0x5a0740680504, 0xb60ec0d83, 0x5c0780700604, 0x5d07a0740684, 0x5e07c0780704, 0x5f07e07c0784, 0x500800400004, 0x510820440084, 0x520840480104, 0x5308604c0184, 0x540880500204, 0x5508a0540284, 0x5608c0580304, 0x5708e05c0384, 0x580900600404, 0x590920640484, 0x5a0940680504, 0xb612c0d83, 0x5c0980700604, 0x5d09a0740684, 0x5e09c0780704, 0x5f09e07c0784, 0x600600800004, 0x610620840084, 0x620640880104, 0x6306608c0184, 0x640680900204, 0x6506a0940284, 0x6606c0980304, 0x6706e09c0384, 0x680700a00404, 0x690720a40484, 0x6a0740a80504, 0xd60ec1583, 0x6c0780b00604, 0x6d07a0b40684, 0x6e07c0b80704, 0x6f07e0bc0784, 0x600a00c00004, 0x610a20c40084, 0x620a40c80104, 0x630a60cc0184, 0x640a80d00204, 0x650aa0d40284, 0x660ac0d80304, 0x670ae0dc0384, 0x680b00e00404, 0x690b20e40484, 0x6a0b40e80504, 0xd616c1d83, 0x6c0b80f00604, 0x6d0ba0f40684, 0x6e0bc0f80704, 0x6f0be0fc0784, 0x700800800804, 0x720840880904, 0x740880900a04, 0x7508a0940a84, 0x7608c0980b04, 0x7708e09c0b84, 0x790920a40c84, 0x7c0980b00e04, 0x1e0380600a0120200380600800c000b, 0x3a0682, 0x1000380683, 0x1d0364003, 0x809020380684, 0x8081d0364084, 0x2060642, 0x1032080603, 0x10520c0603, 0x10702a0483, 0x839080280484, 0x838150264204, 0x8490a0280484, 0x848150264284, 0x10b01a0283, 0x8590c0180284, 0x8580d0164304, 0x8690e0180284, 0x8680d0164384, 0x10f0120103, 0x879100100104, 0x8780900a4404, 0x11100e0083, 0x8891200c0084, 0x888070064484, 0x899140100104, 0x8980900a4504, 0x8a91600c0084, 0x8a8070064584]
private def coreWords_19 : List Nat := [0x11707a0e83, 0x8b9180780e84, 0x8b83d0764604, 0x8c91a0780e84, 0x8c83d0764684, 0x11b0720d83, 0x8d91c0700d84, 0x8d83906e4704, 0x8e91e0700d84, 0x8e83906e4784, 0x11f06a0c83, 0x8f9200680c84, 0x8f8350664804, 0x909220680c84, 0x908350664884, 0x12305a0a83, 0x919240580a84, 0x9182d0564904, 0x929260580a84, 0x9282d0564984, 0x1270520903, 0x939280500904, 0x9382904a4a04, 0x12904e0883, 0x9492a04c0884, 0x948270464a84, 0x9592c0500904, 0x9582904a4b04, 0x9692e04c0884, 0x968270464b84, 0x12f0ba1683, 0x979300b81684, 0x989320b81684, 0x1330b21583, 0x3e0402, 0x1be03c0403, 0x1f0226f83, 0x1bf03a0083, 0xdf9c00380084, 0xdf81d0067004, 0x1c10360183, 0xe09c20340184, 0xe081b00e7084, 0x1c302a0303, 0xe19c40280304, 0xe181501a7104, 0x1c50260283, 0xe29c60240284, 0xe28130167184, 0xe39c803c0404, 0xe381f0227204, 0x1c901e0003, 0xe49ca01c0004, 0xe480f0027284, 0xe59cc0280304, 0xe581501a7304, 0xe69ce0240284, 0xe68130167384, 0xe79d00340184, 0xe781b00e7404, 0xe89d20380084, 0xe881d0067484, 0xe99d401c0004, 0xe980f0027504, 0x1d507e0c03, 0xea9d607c0c04, 0xea83f0627584, 0x1d707a0883, 0xeb9d80780884, 0xeb83d0467604, 0x1d90760983, 0xec9da0740984, 0xec83b04e7684, 0x1db06a0b03, 0xed9dc0680b04, 0xed83505a7704, 0x1dd0660a83, 0xee9de0640a84, 0xee8330567784, 0xef9e007c0c04, 0xef83f0627804, 0x1e105e0803, 0x27c03c0403, 0x27d03a0183, 0x13ea7e0380184, 0x27f0360083, 0x13fa800340084, 0x13f81b006a004, 0x5020642, 0x2815040603, 0x2835080603, 0x28502a0283, 0x142815016a184, 0x2870260303, 0x143a880240304, 0x14381301aa204, 0x144a8a03c0404, 0x28b01e0003, 0x14580f002a304, 0x146a8e0240304, 0x14681301aa384, 0x147815016a404, 0x2910120103, 0x148a920100104, 0x14880900aa484, 0x149a940380184, 0x14aa960100104, 0x14a80900aa584, 0x14ba980340084, 0x14b81b006a604, 0x14c80f002a684, 0x29b07e0c03, 0x14da9c07c0c04, 0x14d83f062a704, 0x14ea9e0780984, 0x14f83b046a804, 0x2a10720d83, 0x15083906ea884, 0x15183906ea904, 0x152aa60680a84]
private def coreWords_20 : List Nat := [0x153aa80640b04, 0x154aaa07c0c04, 0x155aac05c0804, 0x156aae0640b04, 0x157ab00680a84, 0x15882904aac84, 0x159ab40780984, 0x15a82904aad84, 0x15b83b046ae04, 0x15caba05c0804, 0x15d85f0a2af04, 0x2bd0ba1183, 0x3e0382, 0x37a03c0383, 0x1bdb7c0380684, 0x1bd81d036df04, 0x1beb7e0380684, 0x1be81d036df84, 0x1bfb800300104, 0x3817040203, 0x38302a0303, 0x1c1b840280304, 0x1c2813016e184, 0x1c3b880200004, 0x1c4b8a03c0384, 0x1c5b8c0280304, 0x1c6813016e384, 0x38f7200203, 0x1c8807006e484, 0x1c9b940300104, 0x1ca807006e584, 0x1cbb980200004, 0x39907e0b83, 0x1ccb9a07c0b84, 0x1cdb9c0780e84, 0x1ceb9e0780e84, 0x1cfba00700904, 0x3a106e0a03, 0x1d0837052e884, 0x3a306a0b03, 0x47803c0383, 0x1f01f1e03, 0x4790320203, 0x23cc7a0300204, 0x23c8190131e84, 0x47b8f80103, 0x47d02a0283, 0x23ec7e0280284, 0x23e8150171f84, 0x47f0260303, 0x23fc800240304, 0x23f81301b2004, 0x4810220003, 0x2408110032084, 0x241c8403c0384, 0x24181f01f2104, 0x242c860240304, 0x24281301b2184, 0x243c880280284, 0x2438150172204, 0x244c8a0300204, 0x2448190132284, 0x48b9180103, 0x2468110032384, 0x48f07e0b83, 0x247c9007c0b84, 0x24783f05f2404, 0x4910720a03, 0x248c920700a04, 0x2488390532484, 0x49306e0903, 0x249c9406c0904, 0x24983704b2504, 0x49506a0a83, 0x24ac960680a84, 0x24a8350572584, 0x4970660b03, 0x24bc980640b04, 0x24b83305b2604, 0x4990620803, 0x24cc9a0600804, 0x24dc9c07c0b84, 0x24ec9e0640b04, 0x24fca00680a84, 0x2508390532884, 0x25183704b2904, 0x252ca60600804, 0x4a70be1383, 0x3e0002, 0x53603c0003, 0x1f0034d83, 0x53703a0183, 0x29bd380380184, 0x29b81d00f4e04, 0x5390360083, 0x29cd3a0340084, 0x29c81b0074e84, 0x53b0320103, 0x29dd3c0300104, 0x53da7c0203, 0x53f0220383, 0x29fd400200384, 0x29f81101f5004, 0x2a0d420200384, 0x2a081101f5084, 0x543a880203, 0x2a2d460380184, 0x2a281d00f5184, 0x2a3d480300104, 0x2a481b0075284, 0x2a5d4c03c0004, 0x2a581f0035304, 0x54d07e0803, 0x2a6d4e07c0804, 0x2a683f0435384, 0x54f07a0983, 0x2a7d500780984, 0x2a783d04f5404, 0x5510760883, 0x2a8d520740884]
private def coreWords_21 : List Nat := [0x2a883b0475484, 0x5530720903, 0x5f403c0003, 0x1f0037d03, 0x5f503a0083, 0x2fadf60380084, 0x2fa81d0077d84, 0x5f70360183, 0x2fb81b00f7e04, 0x5f90320203, 0x2fcdfa0300204, 0x2fc8190137e84, 0x5fbbf80103, 0x2fedfe0280484, 0x2ffe000280484, 0x6010220383, 0x300e020200384, 0x30081101f8084, 0x301e040200384, 0x30181101f8104, 0x60501a0283, 0x302e060180284, 0x30280d0178184, 0x303e080180284, 0x30380d0178204, 0x304e0a0300204, 0x3048190138284, 0x30581b00f8304, 0x60dc1c0103, 0x307e100380084, 0x30781d0078404, 0x308e1203c0004, 0x30881f0038484, 0x61307e0803, 0x309e1407c0804, 0x30983f0438504, 0x61507a0883, 0x30ae160780884, 0x30a83d0478584, 0x6170760983, 0x30be180740984, 0x30b83b04f8604, 0x30ce1a0700a04, 0x30c8390538684, 0x61b06e0903, 0x30de1c06c0904, 0x30d83704b8704, 0x61d06a0c83, 0x30ee1e0680c84, 0x30fe200680c84, 0x6210620b83, 0x31083105f8884, 0x31183105f8904, 0x312e260580a84, 0x313e280580a84, 0x3148390538a84, 0x31583b04f8b04, 0x316e2e06c0904, 0x317e300780884, 0x31883f0438c84, 0x6330be1003, 0x31985f0838d04, 0x6350ba1083, 0x31a85d0878d84, 0x31be380b41184, 0x31ce3a0b01204, 0x31d85708b8f04, 0x63d0aa1483]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 86577664 0 ps80 [(11, false)] 2588 c80_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 86577664 0 ps80 [(11, false)] 2588 c80_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x6e0cc0f0180240186171, 0x1d03c0183179, 0x2dc2b8c60cc018517a, 0x2cc298cc0d8030517f, 0x6e0cc5b01e0300186189, 0x3ec3d8670360440083004c0809192, 0x260441d02e05006861e6, 0x2d42a8d00e0040524b, 0x5d8b70ee1ac3003a05c0a0824c, 0xea1cc37818020018624d, 0xc21d83801e0200306252, 0xee1cc3703a05c0a06257, 0x5e8bb16c0780c01000c008825c, 0x35c1b8a60cc018526a, 0xce1d83801e0200086271, 0xe61c43703a05c0a0627f, 0xd21f03b01e0380106284, 0x2dc5781802401852f4, 0x2d4528180200185365, 0x3d8610361d83901c0240188393, 0x44028da1a8320546a, 0xf21d40d8760d80706470, 0x28502aa183472, 0xd7192314610700d41887475, 0x370dc1a83206005c090747b, 0x8b82103c0680a012020038850c, 0x2d4578180200185539, 0x1cc3883a05c0a05542, 0x5e8bb0e01b8330640c4180854d, 0x2643c8ae05c0385551, 0x270740d00f01a0280087552, 0x9b0fa1ec3b8bc16c0707554, 0x4109c0f01d02e0340387559, 0x2600c1d02e050068655c, 0x16c2c00f0100180086568, 0xce1943d01e0340506577, 0x3b86b0dc0b81402003c0708578, 0x518b816c2c00f018020018857a, 0x670f41d00f01a028008757e, 0xb61042303c0580986580, 0x29c2386e05c0385581, 0x4f0b40e81c034034050758b, 0x1ae2ec2d8370cc0186590, 0x364608d60380305592, 0x1ac3300e0140200306593, 0x1ba3646a0740c41806594, 0x2dc2b8600400005598, 0x3606b0780ec0605599, 0x2dc2b86e05c038559a, 0x2ec5b81200c000559b, 0x220141d038050060659c, 0x2ec5b8720cc180559d, 0x2ac5b0ae0740b81402003c070959f, 0x23c378540680505652, 0x1e0380680b80e018028038866c, 0xca1f03901e0240186727, 0x19a3586a01e0280086728, 0x650c21c80f0180240187735, 0x4c0883a05c0a05736, 0xde164278540700d017018028038a738, 0x35c658a814c280574f, 0x11b072084375d, 0x5a8bc0780b812018020018877d, 0x1f4388da1a83205780, 0x370420f01702403c0680a012020038b782, 0x18e3586801e0200086783, 0x780780e81c030034040778c, 0x2643c8bc078070578e, 0x1321e41e0340380506791, 0xf20dc178580780680a012020038a80f, 0x16427836068050584f, 0xea1cc378360600406850, 0x4f0f00d81a03005c0600a012020038b851, 0x4f0ac0d81a0300280407852, 0x3c06c0d01802e0380600a012020038b854, 0xf21d41e02e038038685f, 0x4f0f00e01b02e0300387860, 0x4f0ec0e01b02e0300387861, 0x3a40828ce, 0x540381801001058d0, 0x8580d01643848db, 0x2a45181e03804858dd, 0x8b91a0780e848e9, 0x45c1783c03c0680a01202003898eb, 0x27d37e0740d82e050080793b, 0xb213c2083c06c0706944, 0x3f1e02989, 0x2ac548b603c07059bb, 0x1fc328da1b0350640b01582989a1c, 0x294228d80f00605a1d, 0x294228d40e80505a1e, 0x3e0542a1f, 0x3686c0c80340205a20, 0x2a01c0f0180100106a21, 0xac148240380105a22, 0x560d81601c0280306a23, 0xba1543c0700d41406a24, 0xa80d00a4184a25, 0x2f45087a0f01a85a26, 0x680120c0704a27, 0x663c1c00200185a28, 0x990fa1e43b83c06c0707a29, 0x1902a0203a2a, 0x294228c80d00205a2b, 0x6e0ac540a61400a06a2c, 0x2dc2b8780700605a2d, 0x5c8591ac1d84a2e, 0xee1bc390180240186a2f, 0x1b0600b0130200200187a30, 0x250700c00f0180200187a31, 0x250700c80f0180240187a32, 0x16e2cc5d03a05c0a06a33, 0x1f43083a0700a85a34, 0xc61c80f0180240186a35, 0x250780b80f01c01c0307a36, 0x1e03806c0b80e0180280388a37, 0x8f1200e01b0300300407a38, 0x1762f05b01c0180106a39, 0x1722bc6b0d41842d86a3a, 0xba15c0f81d02e0540a07a3b]
private def patchWords0_1 : List Nat := [0xd51a43180e0180240187a3c, 0x1762e4568120080006a3d, 0x2f45d0740e01a0330620c00e81c02e0540a0da3e, 0x17a2845d03a0700a86a3f, 0x5d0ae0740b81502803c0708a40, 0x9e1e01d0380680c80d014024040aa41, 0x1422f05b01e0380306a42, 0x4e87d0f61e43583a0700a88a43, 0x1e42c84f0780e01a01c0300509a44, 0x3586103c0704a45, 0xbb16e0dc6b0760740b814018024018ba46, 0xee19c3703a05c0a86a47, 0x1dc3983a05c0a05a48, 0x2643c8540680505a49, 0x6e0bc1e02003c0680a012020038aa4a, 0x17a2ec510700c41806a4b, 0x11707a0843a4c, 0x2f45c8740c41805a4d, 0x4b87b0f21dc3583a0700a88a4e, 0x1321e43a85107a0ec1b82f0b41381001a028038ea4f, 0x2bc518180240185a50, 0x3705a0841d01e0340607a51, 0x1863480f0180240186a52, 0xfe1ac3002804c0806a53, 0x1ac3487603c0705a54, 0x35c1b8b80f00605a55, 0xe21943703a05c0a06a56, 0x2a85206e0d4190310180240189a57, 0x278580700c8180180240408a58, 0x6e3583b03a05c0a00f018024018aa59, 0x2e4568c41843005a5a, 0xf21642703c0700d00e018028038aa5b, 0x2ac508b603c0705a5c, 0x5c8750b21541e0340380508a5d, 0xec1c02a03a0680c80d014024040aa5e, 0x5c03a0700c81801a0240408a5f, 0x2e42c87c0780705a60, 0x1e43a85909c0f01c0320600680a012020038da61, 0xde18c0f0180240186a62, 0x2c03a0700c81801a0240408a63, 0x3c8580780e81c0300340408a64, 0x3c8750a81381e0360680c80d014024038ca65, 0xbc1183c06c0680a0120200389a66, 0x2c84f05e0d8190140240408a67, 0x790b20bc1e03806c0680a012020038ba68, 0x2c03c0740e01702a0340388a69, 0x23c378580700605a6a, 0xfe1f43182c0500986a6b, 0x1721d43785909e1c03003c0740b80d014020038ea6c, 0x4c8790ac0d84a6d, 0x590f00f01c0360680c80e018028048ba6e, 0x3c84f0e80d81a02e0280388a6f, 0x5c87909e0f01b02e0380388a70, 0x1d83703605c0385a71, 0x790f80f01b02e0380387a72, 0x23c378520640485a73, 0x2e45b8740c41801e02e0380389a74, 0x16e23c378570640486a75, 0x172164278350621d03803c0740b80d014020038ea76, 0x3641c8b40e80505a77, 0x790b81381e0380640c00d012020038ba78, 0x3a86f09e0ec3c05806c0b80c012020038ca79, 0x3641c8740a80505a7a, 0x2e42c89c0780705a7b, 0x790b20f01b02e0380387a7c, 0x2c87c0780e81c0300340408a7d, 0x6c83906a08c108540841008a7e, 0x1f43c8591a80f01c01c0300509a7f, 0x7905e1601e03806c0680a012020038ba80, 0xaf0ae144278360600407a81, 0x1d4178780780e00e0180280409a82, 0x2643c85c0780705a83, 0x1d42a84f05e1e02c03c06c0680a012020038da84, 0x1681e8370360680c80d014024038aa85, 0x4f0f81b81e0360680c80d014024038ba86, 0x3c84f05e1b82c03c06c0680a012020038ca87, 0x1e42a83d0760dc178580400680a012020038da88, 0x1e4378360680505a89, 0x33c5e8750ba154178d81301601a018028040da8a, 0xba1542c0300580a81101e030040aa8b, 0x2743e8500600405a8c, 0x1e42c84f05e0f01b01c0300509a8d, 0x1e42c8d40e80f01c01c0300509a8e, 0x2543a8500600405a8f, 0x790ea1641783c06c0680a012020038ba90, 0x5905e1e01e03806c0680a012020038ba91, 0x1642782f0f00f01b01a0280409a92, 0x7305e2d03c07409c0e00c014020038ba93, 0x7a0ec3e05c0b416027038034038aa94, 0x720d4188b40e816028018028040aa95, 0x6f0f80f01b0320380487a96, 0x5c8950ea1642b83c06c0708a97, 0x3542783b06a0c46c0b80b00b80c012020038da98, 0x23c3a86f0ba0ec3c0580780d80d014024040da99, 0x6f0b213c3c07006c0b80c012020038ba9a, 0x4786f0ac0d84a9b, 0x4786f16c0d84a9c, 0x4f05e1e03a05806c0880c014024038ba9d, 0x2d42a87c0780705a9e]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x3c0680a01201c0206233, 0x750de1e00c012020018724d, 0x45c3c82e03c0680a0120200389272, 0x3c85909e0dc1786e0c40780c01401c030c273, 0x2e43985906e0bc3701a01c0209276, 0x5803c0680a00e0180207334, 0x1d42a8780dc1702704404c0780d012020018d344, 0x3703c0680a00e0180207360, 0x5c8790b21882b0360580308419, 0x3c83105e0e00d01401c020841b, 0x3c85907a0d8170180280388431, 0x3c83905e0d80e01401c03084af, 0x25c3b85206404854b0, 0xe41083603803054b6, 0x5506e0780d01202001874d8, 0x1e0340500901001c020750e, 0x370700780d012020018757a, 0x7906e0780d012020018758b, 0x2a84f1301602b0360600880f018024020c61e, 0x1e0340500901001c0307628, 0x3c83c0700d00e0180280388629, 0x24038050060045632, 0x7a0c41a01a028020666c, 0x15e2643c84f068050669c, 0x3c86f0b20780e01401c03086b8, 0x3c83905e0800e01401c03086b9, 0x3986f0600a81102003c07086ba, 0xdc1983803402056bb, 0x3803c0680a00e01802076e0, 0x15c690d0198328610780ec1602903c06c0d00e01802802116e5, 0x2c85609c1300e01401c0308716, 0xd909e0e43c06e0780b81201e0380600a01001c030f73e, 0x1c87809c0f01702003c0680a012020038c766, 0x378590720dc3c05609c0700c01401c030c782, 0xaf0ae154278360680507790, 0x678390660bc2c0520300488796, 0x2dc5981a01c02057bd, 0x420d81a01e02803067c6, 0x3c82f04e1d83103603c05087cb, 0xf21d43703c05c0906804, 0xe61c43701a01c020680f, 0x730de0d81a0300280407850, 0x154278380600985851, 0x3c84f0b00e01b0320300488852, 0xf00e01b02e0300386860, 0x1dc378180240185a2f, 0x1f43c8340440805a38, 0x38050060044a3a, 0x17223c378590680506a41, 0xae14c2701a01c0206a44, 0xba1546c0d00300406a4a, 0x4c87d0f21bc2e04e0380388a4f, 0xee1cc3701a01c0206a58, 0x1e42703c0700d00e0180280389a5b, 0x3c83f0720943705c09c1101a0320400780e0120200190a5e, 0xee1b81d03205c0a814026024018aa5f, 0xfa1c43701a01c0206a61, 0xe21bc1a0320280486a63, 0xf4188380340205a64, 0x510b00e01901a0240207a65, 0x2bc278720640485a66, 0x5c8710b213c1785406c0c00a012020038ca67, 0x510f01c82c01a0240207a68, 0x14c288580340205a6c, 0xae14c2a01a0280206a6f, 0x3c8760c41582a0440840508a70, 0x2d42a8700600405a76, 0xba1442a01a0280206a78, 0x45c2782e03c0680a0120200389a79, 0x570b00e01901a0240207a7d, 0x660c41701a01c0206a80, 0x35c6981a01c0205a84, 0x15c298580340205a85, 0x3c8560700d81901a0240208a86, 0xaa13c2c0180200186a87, 0x7f0f218c3e05c0981187a88, 0x6e0cc1701a01c0206a8a, 0xba1642b05406c0c01101a028020aa8b, 0xa10ba1042c01e0340307a8d, 0x1321e41782712c1881b01e028030aa90, 0x6c83d0720bc2e04e0380388a91, 0x3c8740c40d81a0220400508a92, 0x571b83583c0760e41601a0320540800f01a01c020fa93, 0x720d81601c0280306a94, 0xb90b215c2a8360680507a96, 0x8f0ea1bc1a0300280407a98, 0xee1bc3c0380640986a99, 0x1bc2c8391ac1e02e05609c0b80e018028038da9a, 0x3105c0b00e00e0180207a9d, 0xf21d42e04e0380386a9f, 0x2643c85c09c0d81a01c0280389aa0, 0x8d87907a0ec178580400680a012020038caa1, 0x678350660bc2a0520280488aa2, 0x1b23586601c0280306aa3, 0xf218c3701c01c0306aa4, 0x6b85706e1382003805c0780d00e018020caa5, 0x9e1601b0340640600a012020018aaa6, 0xdc1286e0680780d0120200189aa7, 0x5a8590aa1441c0300300408aa8, 0x17c2382a0480885aa9, 0x4a0e81c01e0340206aaa, 0x11b0720bc3aab, 0xdd1b235c4c83c06c0707aac, 0x680ca1843003806203c0708aad, 0x1f4388780340205aae, 0x7a0b41083803c0686aaf, 0x5a0941c01e0340206ab0, 0xf21642b8760dc0e01b02c030030aab1, 0xea1c42e04e0380386ab2, 0x2e4388590aa0f41781c0280389ab3, 0x23e2e43a8710b20bc270360600700a012020038eab4, 0x790de154278390621d02c03205c0600a012020038fab5, 0xb01381c02e0300386ab6, 0x5907e0b43106009c1000f01c01c030bab7, 0xf21642783c0700b80e018028038aab8, 0x1c01e0340500901001c0308ab9, 0xf20ec1c03005c0600a012020038aaba, 0x45c1c02e03c0680a0120200389abb, 0x2bc278740680505abc, 0x2b0540480881001e0280308abd]
private def patchWords1_1 : List Nat := [0xb2158120220400780e01401c030aabe, 0x2bc278d00e00405abf, 0x33c2e85505e3602b0360300409ac0, 0xcf1b03180c0120200187ac1, 0x790b20d81701a0280387ac2, 0x6e0bc190180240186ac3, 0xb00e81c0320540780d012020018aac4, 0x7f0d60a01302003c0707ac5, 0x1dc3e03a0640b81401a0240189ac6, 0x3183a06e0ac1501d02e0540901101e028018dac7, 0xaa13c3c0700300406ac8, 0xaa1142c0180200186ac9, 0x1722d46e0c605c0a81201a020018aaca, 0x1541f87c0dc1902c04e05c0800f01a020018dacb, 0xaa1602703c05c0a812018020018aacc, 0x1d42a83f1b8358620780dc1601702804c0800f01a0200191acd, 0x5e85d15c1381d02e0340388ace, 0xb90b21541e0340380507acf, 0x1722f05601c01c0306ad0, 0x2d42a8dc0f80705ad1, 0x1e43783905e0505ad2, 0x17c268240440805ad3, 0x370b00780d0120200187ad4, 0x170270240440800f01c01c0309ad5, 0x7e0b42a0420800d06ad6, 0x590ae14c2702e0500807ad7, 0x1721742c83f0a80d00e01401c030aad8, 0x1e42c84f0700d0170180280389ad9, 0x5909e0e4200340440507ada, 0x23c378b40680505adb, 0x1642783905c0780e01401c0309adc, 0x7208c1701c01c0306add, 0x790de0e4300340440507ade, 0x3c86f0720b80e01401c0308adf, 0x720d42e04e0880b86ae0, 0x6c8dc1980700a01001c0308ae1, 0xba1642a0340440806ae2, 0xd907a0e41b85c0ac0707ae3, 0xea1943c0180200186ae4, 0xae14c2c0540680b01402003c068aae5]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x680780d01202001860e9, 0x40d012010018521f, 0xb00780d0120200186267, 0x2b8390b00d81101c0300480800c010018c304, 0x6a0940f0180200186344, 0x506c0680700c0100187359, 0x5b85b0ae1245701a01c0208362, 0x1b85a0340400700c0100188387, 0xb61782b01e0380406388, 0x160290400640981202003c0689395, 0x780d01201001853bb, 0x6e0780d0120100186418, 0x1602b03806c0605430, 0x1b8260340400700c0100188441, 0x1b01c0300480800e0180188443, 0x6a09c2b0440840d80e0180280480600a010018e460, 0x25c3b85a0740685462, 0x2f84d16c0f81b02c03c0308466, 0x3504a0c80f0180240187493, 0xe41183603803054aa, 0xd80306c0700800e01801884af, 0x4c8790b81382203606805084b9, 0x1c8440841001b01c02803084c0, 0x790ee15c370580680901102003806009010018018f4c3, 0x6e0780d01202001864d8, 0xae014018010b00d86537, 0x6a0c81301a024018654c, 0xf21d43705c09c110655b, 0x19c3281e0340505577, 0xbe1242202a048088657a, 0xd012020018458b, 0x5b0ae1442903204808075c0, 0x3b86f0b416019026040068860f, 0xae11c370640a81382001e034050a61b, 0x7e0d412818010018661e, 0x1b8210340284622, 0x1d43687c0c41682c04e0941081d0340440700c0120200191626, 0x4d87b16c0d8464e, 0x1b02c04c0700800c0100188680, 0x1641c82d09c0d01001c01c030968d, 0x1601b01c0300480800e01801896af, 0x2b8370340400700c01001886c3, 0x3b85e0b4158240320500981001e034020c6c6, 0x6b83705209c2404601001886d7, 0x1641c85606c0780e01401c03096d8, 0x1c8370340400700c01001886e3, 0x460d81a01e02803066e5, 0x1e43b036068090110200380309708, 0xf61dc29040064080671e, 0x1b8580340400700c0100188742, 0x6b83b06e0bc1481a01c020874c, 0x378360680880c0120200188767, 0x2402803034018577d, 0x5905e1581c03603806009010018018b796, 0x3c8770c61682704a03c0700c012018018c7cb, 0xf21d82e05609c1102101c028030a805, 0x760d81601c020030682b, 0x5f08810815024044080782c, 0x1dc2c85705e0e01b02203806009010018018d955, 0x2643d8790ee070090100180189957, 0x1742c8340440805a3c, 0x1582303604c0185a46, 0x3c8770dc1682704a06809011020038060090100180190a4a, 0xdc1682103c0685a51, 0x3586903c0704a54, 0x2543a85c0780705a65, 0x25c3b8480500205a68, 0x570b00e01b02203806009010018018ba74, 0x1642b0340480881001e0380309a78, 0x3e0700d80f01a0200207a86, 0x2c83906c0d00e01401c0308a8b, 0x5706e1601c01a0100187a8d, 0x4a0d81a01e0280306a90, 0x1e43a85c09c1105a95, 0x2e02e04e0880e01b0340300509a97, 0x1b8b80ec1782b04c0480881001e030030caa5, 0xd4178180200185aa6, 0xb01501c0340300506aa7, 0x2c8570720d80d01401c0308ac2, 0x6a0f81b01e0380406ac4, 0xb21702704405c0a81202003c070aac7, 0x770d21943a01e0280487aca, 0xae13c2c0180240186acb, 0x5e85d0b61542481a0280208acd, 0x6c83905e0843706009c1008ad4, 0xe41181c01c0305add, 0x2e0560480881001e0380308ae2, 0x1d4328180200185ae4, 0x770f01980c0120100187ae5, 0xea1e03703c05c0a812018020018aae6, 0x5d0aa1242202a0480887ae7, 0xb70b61642b83a0700687ae8, 0x3f07208c1901c0240187ae9, 0xbe134320620c01106aea, 0x1602802a0480880f0180200189aeb, 0x3d8740680c8160140240308aec, 0x438670ac0d84aed, 0x7d0f61dc3c0180200187aee, 0x2f0700980c0120200187aef, 0x4f0b01180c0120200187af0, 0x11c2285803c0685af1, 0x3706405c0a81202003c0708af2, 0x6b83906e0cc158180240288af3, 0x19c3281e0340505af4, 0x17c2a0500840d01802a0440809af5, 0x1e4328350a81180f01a0280189af6, 0x790ae1d8270360680b81102003806009010018018faf7, 0x7d0f21643a0540880f01b02e048070baf8, 0xb213c220360480886af9, 0x3b86b0f00780e0180100188afa, 0x1782a01e0340485afb, 0x5b8590ae11c1c0260300188afc, 0x2d42a86604c0185afd, 0x25c3b84a0540285afe, 0x1543706a0c81802704403c0709aff, 0x174288580340205b00, 0x1b8780d01582401a0100188b01, 0x6a0c40e81802a0480887b02, 0x1d43384e0941105b03, 0x2743e85a0740685b04]
private def patchWords2_1 : List Nat := [0x5c85d0b213c2283c05c0908b05, 0x28030020684b06, 0x3d8770f00700c0120200188b07, 0xc01502204006809010018020018ab08, 0x1f8370d41782b04a03c0288b09, 0x26c3d84c0580305b0a, 0x18830034048088100180200189b0b, 0x7b0ee150290440800c812018020018bb0c, 0xf61dc3e01c0240186b0d, 0xfa15c3b05a0a81382003605c09011020038060090100180192b0e, 0xae12c2c0180100186b0f, 0x9c1282e0340385b10, 0x164208560380305b11, 0x16c298560200305b12, 0xde1f83c0180240406b13, 0x16e15c238a00640981001a01c020ab14, 0x1ec3b83204c0805b15, 0xb615c2c0180240186b16, 0x3d877064090100100180188b17, 0x1e43b8570720b81001c0300500800e018018db18, 0x570cc0d81702601c0187b19, 0x2dc2b8720640485b1a, 0x7b0ee194360100180187b1b, 0x6783905e09c0c0120200188b1c, 0x5709210c2c01e0300487b1d, 0x1bc328780ec060090100180189b1e, 0x2f0460e00c0120200187b1f, 0x590ae0e40d83603806009010018018bb20, 0x2f07c0e01b0180240407b21, 0x5e1d83103806c0880c012020018ab22, 0x3c8570ec1882d04e0700d81a022038060090100180190b23, 0x1e4318760380305b24, 0x5a08c1c01e0300486b25, 0x7b0ee1642b83803806009010018018bb26, 0x1702902a0480880f01c0240189b27, 0x770ae1e82d04e0800e01b02e03806009010018018fb28, 0x1742c844080088100180200189b29]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x3e01c2006, 0x3e0682011, 0x3303e2d83101, 0xb916e25c3b81f0700d87108, 0x15c028030021605176, 0x3d8760dc1382002e0540901001c020030c177, 0x3c8370dc1382404005c0b01502403c070c178, 0x10f022024317e, 0x25c3b8b80700605180, 0x1d707a0a43186, 0xfc168360080085211, 0x61507b858321f, 0x1c83303e0d84291, 0xae0e41b81b03806009010018018a2d3, 0x25c3b8b206404852f9, 0x3c81f0ec1b04394, 0xd40f832054060540e, 0x6e06c0e0180280400700c010018a411, 0x1b81b02600c0e0100180188412, 0x28030020d84419, 0x3e0f01a0320580a8646d, 0x7c1e03806806054c3, 0xb70ee1cc570a80d018074ef, 0x17a2ac5a0340500806526, 0x15c028030020d85537, 0xf01b01c02c030030654d, 0x1e83906e0940f8b80f00608560, 0x3c81f0f81d8459e, 0xea1945c0b00700c065e5, 0x2e45a85507a0e43e07803806095e9, 0x990f21dc3a8630280087614, 0x730da07c450320580a87620, 0xb71702a01d038050098763e, 0x2e40f8b20680c85653, 0xac1381c03603806009010018018a682, 0x16e2cc5c03a0700a0668a, 0x1e43281f0680b056ac, 0x1582a0220400600a01001801896bd, 0xee1cc2d0480740a066bf, 0x1d53ac0c036fe, 0x34c678c40080085703, 0x1f43a8380600a85711, 0xfa1ac3d03a0680a06716, 0x1722dc5582e050080671c, 0x2e42c874068050572b, 0x15a28c1c0320300486730, 0x12e24c5d0ae1502206756, 0xee1ac540a6050098675c, 0x9d13c2601f03a0700c0777c, 0x1e4378560a80505782, 0x1602b0360380600901001801897cb, 0x4b87711c1b82d04e0740b887db, 0x1b20ec1c83706407009010018018a7e7, 0x770b215c1c03603806009010018018b829, 0x390460c80f01c024018782b, 0x590ae0e01b02203806009010018018b955, 0x1ac3d0740c40e81a02802800899fe, 0x1581b022038060090100180189a4a, 0x1fc3582804c0805a53, 0x25c478180240185a5e, 0xb40f8320540605a6e, 0x1d83704a06c160200200188a70, 0xfa1ec358340500806a8f, 0x1a83e0700b80e0180200388a9d, 0x13c2c05606c0880c0120200189ab1, 0x1a43183e0780c85ab8, 0x2b4268620440085ad5, 0x2a4248720640485ae9, 0xf21dc370540a41202003c05c090aaf7, 0xb31521dc248360640487af9, 0x4b87711c1b82704005c0808b0b, 0x760841b01c0200306b0e, 0x2b4268780700605b13, 0x2e42c8dc0f80705b17, 0xde1843b0140200306b18, 0x790ee15026048084100170240440800c012020018fb1b, 0x3a81f0e41904b22, 0x7d0de18c540a60500987b23, 0x123c1c83707c0a05b26, 0xea07c3b03806c0606b29, 0xac1083603c0705b2a, 0x1920cc1582904a07c6b2b, 0x2a4248c40c80105b2c, 0x1d4328380600985b2e, 0x1b43283e0740e05b2f, 0x1841e0310380300086b30, 0x2e45a81f0f81905b31, 0x28c218780700605b34, 0x1301f01e0380380606b35, 0x2cc5182e0580a05b36, 0x2cc298c20c40085b37, 0x318780780e01401c0300208b39, 0x3e1c81c0340640606b3c, 0x2dc5983a05c0a05b3f, 0x15a2945c03e0740e06b44, 0x1722d40f83a05c0a06b45, 0x2743e8a20440085b47, 0x1fc3582804c0805b49, 0x2b4268640480105b4c, 0x16e2cc5707a0dc1a06b4f, 0x2dc598770e62b85b52, 0x770d618c1c02c0500987b55, 0x16a2945c0380600986b5d, 0xfa1dc3582804c0806b5e, 0xa31702981c0320500987b61]
private def patchWords3 : List Nat := patchWords3_0
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x2c856068090110200380308000, 0xd6198140260400706003, 0x3a0042004, 0x790ea1b4310240440807006, 0x2e42c8640480105009, 0xea1ac140260400706011, 0x4b0920703081, 0xd00d01202001850e9, 0x21e01c0d0140240106101, 0x1e03b03806c0605108, 0x551aa40883127, 0x1e43903e0740e01702a0500500800c008008d128, 0xdc198180240185171, 0x7906e1b8270480800b81602a048070b178, 0x3a0182179, 0x1d507a0a43186, 0xdc198b60300185189, 0x7a0840981801001061a5, 0xfc1b03102c01800861d8, 0x680a01201c0205233, 0x3d04204c3239, 0x5a09c0e81702a050070724b, 0x2c82e0440700a00e018008824c, 0x1843b0700200305252, 0xbd1762d80c01000c008725c, 0x1600d0120200185267, 0x19c3b0700200085271, 0x8b87905c0680a0120200388272, 0x790b213c1b82f0dc1880c01401c030b273, 0x1a43e0760380105284, 0x398690200084291, 0x1862e42c83b0f81e83c01c034060a297, 0xf81d02e03403852b1, 0xf81e02e03803852b2, 0x1f03606004042b3, 0xf81c03003004052b4, 0xf81a03202804852b5, 0xf81c03203004852b6, 0xf81e03203804852b7, 0x1f03606805042b8, 0xf81d03403405052b9, 0x1f03c06c07042ba, 0xf81d03803406052bb, 0x990f21dc3a81401800872c7, 0x1782d04e03403852e5, 0x1782e04e03803852e6, 0x2f0560a004042e7, 0x1782c05003004052e8, 0x1782a05202804852e9, 0x1782c05203004852ea, 0x1782e05203804852eb, 0x2f0560a805042ec, 0x1782d05403405052ed, 0x2f05c0ac07042ee, 0x1782d05803406052ef, 0x1e821026020430b, 0x1f83d06e0340385316, 0x1f83e06e0380385317, 0x3f0760e00404318, 0x1f83c0700300405319, 0x1f83a072028048531a, 0x1f83c072030048531b, 0x1f83e072038048531c, 0x3f0760e8050431d, 0x1f83d074034050531e, 0x3f07c0ec070431f, 0x1f83d0780340605320, 0x1e43a8760380105327, 0x1642a81c01c0105330, 0x24c398ac0580305333, 0xe40285806c0700d00e0180089334, 0x2784d08e034038533c, 0x2784e08e038038533d, 0x4f096120040433e, 0x2784c090030040533f, 0x2784a0920280485340, 0x2784c0920300485341, 0x2784e0920380485342, 0x4f0961280504343, 0xd4128180200185344, 0x4f09c12c0704345, 0x2784d0980340605346, 0x1722d85601c028030634f, 0xa00c1b01a0200186359, 0x6e0680a00e0180206360, 0xbe10c2c0380500986361, 0x2f85d0ae034038536b, 0x2f85e0ae038038536c, 0x5f0b6160040436d, 0x2f85c0b0030040536e, 0x2f85a0b2028048536f, 0x2f85c0b20300485370, 0x2f85e0b20380485371, 0x5f0b61680504372, 0x2f85d0b40340505373, 0x5f0bc16c0704374, 0x2f85d0b80340605375, 0x2043085c078070537e, 0x3b8730c60b8160280200088383, 0x16c2f0560380405388, 0x20c3184604c0185393, 0x18a360680180200186394, 0x2c0520800c8130240400688395, 0x3786d0ce034038539a, 0x3786e0ce038038539b, 0x6f0d61a0040439c, 0x3786c0d0030040539d, 0x3786a0d2028048539e, 0x3786c0d2030048539f, 0x3786e0d203804853a0, 0x6f0d61a805043a1, 0x3786d0d403405053a2, 0x6f0dc1ac07043a3, 0x3786d0d803406053a4, 0xd01201001843bb, 0x6e0f013018024018640e, 0x670c60b81401c01c0207410, 0x6c018180280400700c0100189411, 0xdc0d0120100185418, 0x29c238c20c40085434]
private def patchWords4_1 : List Nat := [0x218130221782702e0500708435, 0x16c2385e0380405436, 0xb210c2703c05c0b06438, 0x3b8370740b8140180240188439, 0xb210c1c82309c0b86460, 0x1f4378b814c0d81101800c0089464, 0x5f09a2d81f0360580307466, 0x470860e42d03c05c0687467, 0x5b8ba0740e01702a0500708469, 0xfa1c43703a05c0a0646d, 0x6a094190180240186493, 0xaa1142c03806009864ab, 0x130060e81702802001874c3, 0x580740e01902a0500980e010018008b4ca, 0xdc0d01202001854d8, 0x1170420680a012020038750c, 0xa00c2c036038068650e, 0x1cc108b21602b0530a00ac0e81c02e0540a00e0120080011511, 0x7b0ca0c0160260340507523, 0x1f41e8370621d83703a05c0880c012020018d524, 0x2ec5b8590ae0841d0380540a00e014020030d540, 0x5a094190180240186550, 0x4e0e81a01a0280086552, 0x1b4328720300485554, 0x4b0820703555, 0x308720640a8120180240188556, 0xdc068050240185557, 0x16a2cc5883a05c0a06558, 0x260342d042074088655c, 0xe21943405a0a8120655e, 0xb614c3b0700c41086560, 0x1b8250e8188300180240188561, 0x520880c8150240400707562, 0x8c190180240185564, 0x1902600c3565, 0x2040682566, 0x1bf03a0243567, 0x2d8580100180085568, 0x338650340504577, 0x770d61b8170280400707578, 0xce1e83a01a028008657e, 0x1e43083b00a1e83b05c0b40709588, 0x2dc2b8c00c0000559e, 0x3e84f00a1e83405a0b01200d018020008c59f, 0x1782703e05c03855c8, 0x1782803e06004055cb, 0x1782903e06404855cf, 0x1782a03e06805055d2, 0x2f05607c0d845d4, 0x1782c03e07006055d6, 0x1782d03e07406855d7, 0x1782e03e07807055d8, 0x2ec5b8590ae0841d0380540a00e012020030d5df, 0x1b61e43185f07e0ec1782700a300300580841001b02a03000925e0, 0x7b0ce18c1702a04805075e9, 0x1c103601435f2, 0x17c2482a04808855f5, 0x790ec0700a00c00800875fa, 0x1f83703e05c0385600, 0x1f83803e0600405603, 0x1f83903e0640485607, 0x5684d0fc0f84609, 0x1f83a03e068050560a, 0x3f07607c0d8460c, 0x1f83c03e070060560e, 0x1f83e03e0780705610, 0x5684d1bc1f84613, 0x15c2386e0c815027040034050961b, 0xfa18c330580901186620, 0xb606c0285806c0706621, 0x39206c0980f01601cea01c028008a624, 0x2600c2c01a0280386625, 0x4c018580340105626, 0x340500901001c0306628, 0x2784703e05c038562a, 0x1e43181c01c030562f, 0x2784903e0640485630, 0x6fc3b8750e618c2c80900a0042b03a0700a81401c0240311632, 0x2784a03e0680505633, 0x4f09607c0d84635, 0x2784c03e0700605637, 0x2784e03e0780705638, 0x2a0140e01a0180086643, 0x3d8670740b8150100080088650, 0x2bc278620440085653, 0x2bc278780700605658, 0x2f85703e05c038565d, 0x1761641e82101a01c590a00ac0a00e010008000e65f, 0x2f85803e0600405660, 0x2c84f0280084663, 0x2f85903e0640485664, 0x1d42d83d06208c2c03804c0700c014020008d666, 0x2f85a03e0680505667, 0x5f0b607c0d84669, 0x2f85c03e070060566b, 0x2f85e03e078070566d, 0x47d02b1f8368f, 0x1f83705e09c0385696, 0x6a0c8188300440840707699, 0x1f83a05e0a8050569f, 0x3f0760bc15846a1, 0x1f83c05e0b006056a3, 0x1f83d05e0b406856a4, 0x1f83e05e0b807056a5, 0x9e1582101402000866ac, 0x15e2d80a01001800866b5, 0x10c2b05002003056b6, 0x790de1640e01401c03076b8, 0x730de0c01502204007076ba, 0x2784705e09c03856bc, 0x580a00e01802a04c04076c3, 0x2784a05e0a805056c4, 0x770bc1682b0480640a013020034020b6c6, 0x2784c05e0b006056c8, 0x2c8390ac0d80e01401c03086d8, 0x700680a00e01802066e0, 0x8c1b03402803056e5, 0x3786705e09c03856e7, 0x3786805e0a004056ea, 0x2ec390660c00500800c00800896f0]
private def patchWords4_2 : List Nat := [0x6f0d60bc15846f2, 0x3786c05e0b006056f4, 0x3786d05e0b406856f5, 0x3786e05e0b807056f6, 0x198211642802b03a0700a81401c024000c6fa, 0xaf09e06c0e01001800876fd, 0x2c0460700c8140260200088704, 0x10c2b0540280305707, 0x7a0d42c0500940e06710, 0x780b80e00e018010671c, 0x2f85a07e0e8050571f, 0x5f0b60fc1d84721, 0x2f85e07e0f80705723, 0x1943e0720240185727, 0x3346b0d40280085728, 0xde18c5c0b214c1e0672a, 0xa21241d0380600b81602a0500980e01a020008e734, 0xca184390180240186735, 0x54098110164585739, 0x1d43405c09c12822038050098973a, 0x2d85a014018008573c, 0x4790331e8373d, 0x2dc5786f0c61e0573e, 0x3f0780d80e00c008008773f, 0x47d02a01c3740, 0x5784f0ec0d84741, 0x3786707e0dc0385744, 0x3786907e0e4048574a, 0x3786a07e0e8050574d, 0x3786c07e0f00605751, 0x3786e07e0f80705752, 0x3b8731642802b03a0700d815028024000c754, 0x15c278780e41985759, 0x7a0540283e070008675a, 0xfe18c3304c0901186761, 0x18a3706701c01c0306762, 0x390f01381e02e0400680a012020038b766, 0x2f85809e1200405768, 0x1f03a0700684769, 0x2f85a09e128050576d, 0x5f0b613c258476f, 0x2f85c09e1300605770, 0x41c0a81301a02c8b0180100109777, 0x1901901902a0480880e008008008a778, 0xf619433030058098677a, 0x31c6b0d00200085783, 0xd21941d0380600b015024044070a788, 0x6d0ca18c3401a0300207789, 0x630d41901902e054090778d, 0x378680be1600405792, 0x2a4248dc0f80705793, 0x3786a0be1680505797, 0x6f0d617c2d84799, 0x3786c0be170060579a, 0x3786e0be178070579b, 0x841b03402803057c6, 0x1920fc1b8291b807067dc, 0x1c102a04c0580922c06877e6, 0x6e83d06a084640740d018087f0, 0x3d0421e0140180280400700c010010b7f2, 0x730f00e81c0300340407808, 0x23c37842044008580d, 0x548490ec0d8480e, 0xf01b81c02e030038680f, 0xf21dc6e0d218c1f03401a01c020a814, 0x3403c0380680b80c014020038981c, 0x1ec39869020030581d, 0x790700d017018028038781e, 0x3c83d0660c41c0180280388822, 0x7208c1901c024018682b, 0x1ec338630f80705853, 0x7e0bc0f83872, 0x9e0bc0f83882, 0xbe0fc0f83892, 0x1920fc1e8370520706898, 0xbe13c0f838a2, 0xde0fc17838b2, 0xde17c1f838c2, 0x380600a0120200380600800c000a8cb, 0x3c86e05c0b01200e01801088cd, 0x228c80d00c01201001001088cf, 0x20641828d2, 0x1642a85603801058d3, 0x548a303804848dd, 0x16c2584703804058e2, 0x8780900e45848e5, 0xbe1642182c05009868e6, 0xf21a43283e06805068eb, 0x358690e8050490a, 0x37c040290b, 0x740d81301601c019d4028040990c, 0x1fc3182c050098590d, 0x16c0500800c008008690f, 0x1c73900403919, 0xf21bc348380380600a00e018010a91a, 0xb715c2903706a0c8180791e, 0x2d4528380600985925, 0xf2194340140180206929, 0xae11c2c03a0700a8692d, 0x510b01281d0380640a8792f, 0x2385e0b00f81d0380380408931, 0xbe164228140180206933, 0xba1442c03a0700a06934, 0xbe10c1c02c0500986936, 0x2107c0d80e0140200307937, 0x4f8040293a, 0x2895140403948, 0x29422868050020596c, 0x6f4038296d, 0x3897140383978, 0x8f00382988, 0xe81b02602c019d40280408989, 0xde18c34018010018698c, 0x4839080383996, 0x164288d40e80e0180180280409997, 0x2a45283e060040599a, 0x2dc5783806409859ab, 0x7b0e60e81702802003079b8, 0xa6c00029b9, 0x690f00f81c02403001079ba]
private def patchWords4_3 : List Nat := [0x558a916c07049bb, 0x1dc348650900a00e00800800899c6, 0x1d43783806009859c8, 0xf4108b21401581401c01800099ca, 0x54ba9800039ce, 0x398780740e01401001800889cf, 0x1ec3885c0a411059d5, 0x2984902000849d7, 0xbe800029da, 0x1782c0480740e01402603804099db, 0x258470a004049ed, 0x16e1642b83709c0e81c02a050098a9ef, 0x611c2400039f7, 0xe81a02a04c0901001d038054070a9f8, 0x348b21540c81501c02000889fe, 0x1582a0140180085a04, 0x2443885a0740685a1f, 0x54038180100105a21, 0x8e1502101a0280086a2b, 0x500980c01602a04c0407a2c, 0x4a0e0180180200186a31, 0x4a0e0190180240186a32, 0x18c390180240185a35, 0xbc138210280305a36, 0xb81380e00e0180106a3e, 0xba15c0e81702a0500707a40, 0x2845e0b60380305a42, 0x6b0c20703a45, 0x9e10c2c0380640986a49, 0x1b82d0420684a51, 0x30c690180240185a52, 0x6b0d20703a54, 0xaa1601c0300540980e00e018010aa57, 0x590ac0700a00c0080087a59, 0x558a116c0704a5c, 0x5a0b00e81c02a0500707a5f, 0x1bc318180240185a62, 0x841b0300200305a6e, 0x68090020e81c02a0380488a78, 0x8b84f05c0680a0120200388a79, 0x7c0e01b01a0200206a86, 0xbe10c2c0560740e01401c020030aa88, 0x5d8580740e0150280380500800c008008ca8e, 0x941b0340280305a90, 0xae3706b0780ec1c82c0340640a81001a01c020ea93, 0x2dc2c85705e09c068070b40e81c028038048daa0, 0x371701d82f05609809011020030030baa5, 0x5905e09c108110b41381d01c018010baa8, 0x941d0380340205aaa, 0xd0194308600700c40707aad, 0xf4168210700685aaf, 0xb4128380340205ab0, 0x2ec5b8590ae084049160740e015028038048dab7, 0x380340500901001c0307ab9, 0xbb16e0bc5c03a0700a01301c024010baba, 0x8b83805c0680a0120200388abb, 0x560a8090110200280307abd, 0x1642b0240440800e01401c0309abe, 0xd41f0360380405ac4, 0xfe1ac140260400706ac5, 0x680700a4381d0380540488ac6, 0x1642e04e0880b8150240400709ac7, 0xee1a4328740280486aca, 0x2c84f0720b80e01401c0308ad9, 0x770d61e00e0180100187adc, 0x5c0ac090110200380307ae2, 0x338650340504ae5, 0x2c050054090110180200188aeb, 0x238450b00684af1, 0x6e0c80b8150240400707af2, 0x2a86e0d41903004e0880708af3, 0xb4118380300485af4, 0x3c86506a1502301a0280188af6, 0xae124218580300486afa, 0x2f0540340484afb, 0x1582106c0704aff, 0x3f06e1a82f0560940287b09, 0x2e0520540901101c0240188b1d, 0x1842a03a0700d01702a0500700c00e014010db22, 0x610ec0e81c02a0380307b25, 0xbb16e1641e8310421581401c008000bb27, 0x5d8b714a0bc108760ac0e01a032024000cb28, 0x1762dc5287705e0442b03a0700c818028024000eb29, 0xbb16e084088560740e0190300540a00e012008000fb2a, 0xee1841d0380540706b2b, 0x2ec5b85907a084068090500709b2c, 0x2c83d042024590a61401d82b028038030cb2d, 0xbb16e1dc3a8590121882b03a0700a81401c024030fb31, 0x7d0ba0f4108620c0150240420800a0bb32, 0x35c1b8b20e40485b33, 0xfa1d43d03a0700a86b38, 0x164218560380305b3a, 0x1dc398560980e81401c0200309b3b, 0x770ea1cc1d0380540a00e00e018010bb3c, 0x2ec5b8770e41883003a0540489b3d, 0xee1cc2e8510740a06b3e, 0xbb16e1dc3a8630e40e81c02a038048bb40]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2 ++ patchWords4_3
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x1662c45583d0422d83b030038010a023, 0xee1ac3402804c0806092, 0x3e86b03a0204093, 0x2c04806c02040b9, 0x744605c0981281e02c05402090cb, 0x2403605002040e9, 0x2244e09603801050f1, 0x7a0845d02804407060f5, 0x628a914a05040f7, 0x1442403e06c02050fc, 0xab1420703100, 0x691640f01902a0480700c010010008b102, 0xab1520703126, 0x1440e8480800205127, 0xcb18e0503158, 0x322d85a0ac1440506159, 0xa4128360280405182, 0x54d20e0f4148070060d80c010010010b18c, 0x2dc1e8210500705191, 0x590820840185007c0f01b032030040b194, 0x311782c8570a407809071a3, 0x1120440184801001061a5, 0xdf81902601441de, 0x244388b406805051df, 0x24438844048010521a, 0x3d042014140220380187230, 0xaa1441702401c0106238, 0x1fc318cc1903185261, 0x6d8c11bc0704263, 0x240360380204266, 0xc0d014020020526f, 0x884806c0204274, 0x4c89703a210427c, 0xd21f03701c01c010627d, 0x220360640b81201201c0108280, 0xee1cc3c03a0700a06281, 0xbd1721f4540a00740e01802a038048b29b, 0x570721601b01c0300480800c010018b304, 0x3f07a0f00684320, 0x1b81f03c038038060632f, 0x1642b01902c0240306333, 0x6e8c913a3780d0140100088337, 0x348630380484339, 0x11204406803138020633d, 0x2c82b0360640485354, 0x3705e0541c02a0300487355, 0x1dc3383a05c0a8535b, 0x7b0f80700900c00c010735e, 0x7a08414022038018635f, 0x1742d00d0140100086363, 0x7a0dc0e81702a0500707367, 0x1920fc148dc0380486373, 0x1e82106c0c014022038000837a, 0x88050060204389, 0x17a2e45b036068088638d, 0xc0d0140240205391, 0x3586a0140180085398, 0x2c84e0780b81101c01c008839a, 0x1b00a00c1b01c02003873a2, 0x5709c0d81902e0240387407, 0x8901a00c4e01c028020740f, 0x1762ac5b03a0700c01702a0500700a012018010e41a, 0x13a2243481c0240106427, 0x3246e01c0240105432, 0xf81b80e00e0180106442, 0x50060d80e01001c0207443, 0x5d0b40740d0140220380488448, 0x2f0360141c026038048744a, 0x32c6f0d6038050544b, 0x7e0a46e0480600a81101c024020a46a, 0x7a0f00e81c02a0500707470, 0x5b8a91740e8150220380488475, 0xc80d0380184493, 0x1642783604400854c8, 0x6e0340d01202001064d8, 0x16628c2183f0621d03906e0d81a830032054070e4dd, 0x37c628b514a3501201402401094df, 0xb71742e01d0380540a074ee, 0xb61142c03806009864ef, 0x1e43a8a41442800e00e01801094f9, 0xc80d00e1c83003806c0c011012008000c505, 0x18a378690180280486507, 0x26c3d8a604c018550d, 0x49306f2503511, 0x5a8a50ea1944513, 0x1662ac1e8211702d83b030038010a522, 0x1ec3083c06c0705525, 0x138240420440700700800c0089529, 0x440283a0700a05531, 0x941f0360280405537, 0x1d4328d81a0318553e, 0x318610d00f01b01c0340208547, 0x3b83716c0e814018024018854c, 0x2c841038030455f, 0x1dc378380640985563, 0x1fc328cc1903185569, 0x6d0ce1901f03201c024010856a, 0x1534188360480800a00e008000956c, 0x6d0c6330640c6030048756f, 0x348600b20e41a8300320540709573, 0xfa1a41802a0440706579, 0x1762d85601c020030657d, 0xbd1602a81c030054088757f, 0x2dc5987a0dc1a05582, 0x1e4378d61a80505583, 0x3c8651b0340660c818c3000a012010000c584, 0x1cc348650fc0405585, 0xb10ae14c288450820d812012008000b586, 0x3987106e0cc4589, 0x15341b034028030558c, 0x730ca360660c818c0600a010010000b58d, 0xf61c43901c024010658e, 0x324628d40280485591, 0x3d0660841b028044070759c, 0x2ec5b8590ae0840d83a0700a81401c024030d5df, 0xb307a0a4108b615c2803b030038010b5e5, 0x5e8bb0b60700900c00c01085eb, 0xb213c3b0740c415065f0, 0xd918a3786401401000075f2, 0x8c078030640485603]
private def patchWords5_1 : List Nat := [0x5d83704201c5b03a0700c01702a0500880e0120180110630, 0xd41281b00a0705632, 0x3c8b61682883b01c0180108648, 0x340380522c0e81c02a0500489654, 0xb61702b01c018010665f, 0x1923140c0140240406660, 0xbd1761381d02e0540a00e00e018010b661, 0x1d43887e0380385667, 0xf41881a028020566c, 0x3246e0d60380105680, 0x1dc3003a05c0a81401200c000968a, 0x234368520640485690, 0x730e218c670cc1901a076d8, 0x5e85d0b20f4108b00b408886fa, 0x1e0f81c0340640486712, 0x7307a0845d03004c0687713, 0x5a0a80f81d0340500887715, 0x4b87702a01c1d03806c0b815028038010c717, 0x1a01c0081c024010671f, 0x5f0ba1700684721, 0x36c6f0d40280485723, 0x3a0442725, 0x1b85a07c0e81c0340540a01101c024010c730, 0xc81500e0104740, 0x1722942283a0700c01502804c070a749, 0x68010740e015028038048874a, 0xee2c8530a00740e01702a050070a74f, 0x2e85407a0740a8140220380489754, 0xf41983104201c1b0280380309755, 0x28010ec1d03103a0700a81401c034048c756, 0x1b00a9f83757, 0x3a0082758, 0x580940e81c0320600a8775b, 0x6406df8038008575e, 0x1602503a0700c01501c0240109763, 0xf61dc570a81482803903a0700c815026038048e764, 0x690600a81101c0240107765, 0xb41183c0380485768, 0x2ec5b8720ac0e81c02a038048976b, 0x348760600a81101c024010876c, 0x17e2945602c050098676d, 0x3a8760700c015026038010876e, 0x1dc3987a0e816824038060098976f, 0x2b0520c03770, 0x2f45a8380600a85771, 0x2f45083a0700a85773, 0x16e2845d03a0700a86774, 0x10b01a4383779, 0x2cc108b61682c0550a20ec1d01d0380600a81401c024011177d, 0x244388ae05c0385781, 0x1221cc388371640486784, 0xb411830030040578a, 0x2b4528b0030040578b, 0x5a8c016c2a03b03a0700c01501c024010c78f, 0x1c43703a05c0a8140240400709792, 0xe81c0280340205796, 0x2dc5383a05c0a85797, 0xa41e03603801057ae, 0x35c1b8c01702c0540a61400e01401c024010d7ef, 0xc907a0dc1482103806077f1, 0x1e0d81a03004400867f2, 0x324148dc0740e01b03003804897f3, 0xc10420146e0c80740e01b030044070b7f4, 0x1600c0d01202001067f7, 0x30700c01501a020010780c, 0x78030340404811, 0x1c41c8351681b80d01401c0089812, 0x7d0f21c43a01a0280087813, 0xfa1e41c0300540881001a028008a814, 0x3541a8700a00405817, 0x36034190240400106819, 0x780b81202001c010681b, 0xfe1b43702e0480806829, 0x1762c4188ae078090684e, 0x1ec398760200305856, 0x1d83a014018008585d, 0x1c13840183862, 0x1c138401838eb, 0x6c8cf0280084911, 0x660bc3b0700c40c0691e, 0x1482306c070496e, 0x941b0140200305970, 0x2f05b01c018010599a, 0x1b63446901c02401069a8, 0x5a8a71a8320630c009010089bb, 0x15206c088bc16407069ca, 0x1ec3085c0ac07059dc, 0x1e83c0680340205a1c, 0x1cc378620200085a20, 0x1b4318610f00685a39, 0xdd19a31c6b0140200087a3d, 0x7a0c42a0480800806a3f, 0x4c088030100105a7e, 0x1f4348760200085aa0, 0x1a43e01c0240105ab7, 0x4488312c0704aba, 0xee15c1186a0901001c02804c080aac2, 0x690ec0d81101c0080087b0e, 0x2f42e8c20c40085b11, 0x1121a44b0760080086b21, 0xb201c3b0560700700c00c010010ab27, 0x1b00a0083b28, 0xfa1a4350300540886b29, 0xbd1761742401a0280207b2a, 0x710da1a40c0120080007b2c, 0x34028030280205b2d, 0x26014018140200206b31, 0x1742b8480600981001a0280209b3b, 0x15c278d81a43185b3d]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x2c83f090020400e, 0xf61840c8760c80706013, 0x1c10320543017, 0x420742020, 0x1084405c0384022, 0x2643c8440480105024, 0xae1041d038054070605b, 0x1582703605c038505c, 0xe41084405c0105080, 0x2b82b03605c0385082, 0x690b20a4088720900207093, 0x14823038048409e, 0x1dc378b816429850b8, 0x4806c02030b9, 0x10c118090d01881c03203404090ba, 0x1641f84807802050cb, 0x981100602040e6, 0xec1982202000850e9, 0x4a89a07c0e81c02e0540a080f0, 0x5c85909e1142080e00800080fc, 0x6907e0f41b8290d4188710c, 0x10f2200103127, 0x490860f81e0320200087128, 0x2b84f0921042c04a0600b01501a028008c13b, 0x18a0fc1c8250340406156, 0x2643c8a4048010515b, 0x440681a024038517e, 0x13421858030048518c, 0xb210c2402e0580a0618e, 0x224348440480105194, 0x144278580780d00e01a0280209195, 0x2d853020030419d, 0x1e43680400400051a5, 0x1dc378391681602804603005091b1, 0xa90360445e03c06c07071b2, 0x360440500800c00800871de, 0x420340285802403861df, 0x760c42904a0880a861e5, 0x328210f01101e03405c01081fe, 0x17625c3b85b0640486202, 0x1f854098120210400680a08210, 0x850f61d4328251280e81c034050050b218, 0x3704a03c068030700487219, 0x541c02804c0205225, 0x690ec1702b01c0200087230, 0x1d43283504a0e05232, 0x840681a0240385233, 0x23c378b80700605236, 0x2d85715c0d81701a01c0208253, 0x1dc378580a4118525b, 0x4c088580ac1101e03605c0700d01801c008d25d, 0x174248ae0780b81401c01c0209265, 0xdc068050060205266, 0x1301a1602b0440780d81701c030038b267, 0x1742d8580ac0700c01000c008926b, 0x21e1f43885d09e1b82d0580a80680c01001c008e26c, 0x1dc3784f0861605270, 0x13c218580580a01301c0300489273, 0x234448850300405274, 0x268580a41100c0120080008275, 0x340081c0240105278, 0xd91843002a0440841007279, 0x24843038048427c, 0x1a0680a01200c010627f, 0x25c1e82111c1e01c03605c0a09280, 0xf2174258b80780e81c0320540700c012020030e282, 0x3704e0f01001a01c0107283, 0x790ca18c3e05c09c130728e, 0xa610c2402e0580a062a6, 0x4c8790ac1100e00e01801082a9, 0x140d01201c03052aa, 0x421582a0440841001c03605c038a2c4, 0xd907208c1080400400072c5, 0x1b8150780700600800c00882d1, 0xb210c0e00e01801062d9, 0x2f05a0b006842ef, 0x1e4378560a810852f6, 0x17c248ca18830852f7, 0x520d81101000800862fc, 0x7a0844c08a0600106306, 0x1e83102615029040064020830b, 0x3e8790a81082001c01c0308321, 0xb21041f8370060f01301c01c010a324, 0xb21141a02c0280306325, 0xee114108600a41382003a05c0a0a328, 0xba1641e82109c0e017028018010a331, 0x1dc3505a09c1281c03204c0809336, 0xb20dc2e0440780901101c030008a337, 0x1dc2e0560900a00e010010008933d, 0x6e0a81082003805c0700c00e018010b33f, 0x640681c0100085340, 0xf21b4220400080006348, 0x5d0b213c2b03805c0700c00e018010b362, 0x348630ec0704368, 0x1f42e83d06e08431054084100936b, 0x3c8390420b80a004004000836d, 0x3683904211020018008000836f, 0x4b87715c2a04706e05c0a08370, 0x1f43b87307a0842b036050000937a, 0xf61c43781c024010637b, 0x845c0780e00e018028024010937c, 0x224348420440085387, 0x2f4588b80740e01401c024010938e, 0xd21741e83704215021040024010a38f, 0xa90422e01c0300240107397, 0x108b81540e81c030024010839e, 0x1742704a0840e81802e05408893d1, 0x790ec1880e01400800873d8, 0x1b81501e0f01c01c02401083ec, 0xbe1642183f04a0a063f1, 0x518590861701e038038060840d, 0xc20e81c02a038030640f, 0xb81201e0280380206418, 0x7e0f434048038020641c, 0x730c40e817028020008741e, 0x1762dc5c0380640986427, 0x2083d0423585b0600b8000842a, 0x2e84107a084442b, 0x7707a0bc1085206c0a0742d, 0x460341901c024018642e]
private def patchWords6_1 : List Nat := [0x9a11c0f81d02e0540a07433, 0xa807030020443b, 0x1742c84d0f00e00e01801c0309450, 0x1e4328360680b8160280280489451, 0x1642183c05c0b0545b, 0xf81b01c0280405478, 0x164238430b40e81702a0380309479, 0xfa1ec33862020008647c, 0x6f0d01802a04808c1007489, 0xae1782c0380640a01301a020008a4ae, 0x14dc0e81b00e00ea301001001094b4, 0x2842083d0422d854b5, 0x348610360e81c02a03804884b8, 0xc4168210400740c81502404006009010018018e4ba, 0x1dc2e84106e1a02c04e0900e01902a04c070d4c3, 0xb81100e01201c01064cf, 0x6d0c61482003204006874d8, 0xba104108580740e064df, 0x6083f0423602d05809405084e7, 0x690a41281902a02000874eb, 0xb70ee15c5c03a0700c815026020008b4ec, 0x421b83602e0580a064ed, 0x17220c3185907807064f3, 0x20c318b807006054f8, 0x440800480700400400074f9, 0x348b01442803001c02401084fa, 0x2f45c8690421801c030024010950c, 0x7d0c60680c0100100187529, 0x1782a01e03605c0b00e01201c010a537, 0x1920fc1b8290380406556, 0xbe16c0e01802a0380507567, 0x5b1701f01e03a0440700d018010008b56c, 0xbd1742a01d0380680a07583, 0x2fc5282c0500985584, 0x3f09c1302404005c0a07587, 0xb71582a01702c050098758c, 0xb61582202c0500980e010008008a58d, 0xfa1e431054084100658f, 0x338650f00684594, 0x6f0e01b01b0300580987595, 0x1f4388780b41602401c0240109597, 0xec1880a01000800865a0, 0xea1943403805009865a3, 0x3c8650420d81a02e0580a085ae, 0x368780ec1880d01000800885b7, 0x328780e81b03303c0680b014026030040c5b9, 0x5a8b60700c01502603801085ce, 0x30c118b80f006055dd, 0x368650f006845eb, 0xdc1981501e04855f2, 0x6e0940a80f07004865fe, 0x2d42a89c0780705609, 0x310560901081401c0100088617, 0xf21dc2c8430461a0240380640a01301c034040e618, 0x421b8340600b81101d038024010a61c, 0x2b45b0b4028008561e, 0xb90ea1641e0340380507628, 0x3a8780780e01a01c030050862a, 0x37052094078380680487649, 0x2c8570861d83103c0700980e01800c008c65d, 0x11707a0c43670, 0x2f45087d0c21a85689, 0x1e43087c03803056ad, 0x2f45086103803056b2, 0x640683404408056b4, 0x5e85d1701e0380580700c086bc, 0xec1881c02401056c0, 0xb81480e01200c01066c4, 0x1702b01c01801056c6, 0x1c43481c02401056cd, 0x3201426cf, 0x2c45481c02401056dd, 0x2b04207036ea, 0x2c8420780e01101c03000886f5, 0x1781d07c0d8470e]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x7a0842023, 0xee0842026, 0x1bc33876028008502a, 0x550e4198320600a4100702b, 0x16c3c0720d41982c05203804090d8, 0x570921e03906a0b007070de, 0x25c3b85807006050e2, 0x2100a16030e3, 0x281a02401840e5, 0xee1802c0380380600a004004000a0e8, 0x5f0ae124390640c010070f4, 0x21e0240291603404860f5, 0x3b8450f01600d01802001880ff, 0x48f07f240310f, 0xf61dc3001200c0006110, 0x640a80d0380105111, 0xaf0ee13c2c03806c0607112, 0x570961e0340660b00707115, 0xfa1e4300140040006116, 0x770ce1e01702a048068711d, 0x1b43b070020008511f, 0x2b8470721602702a0480688120, 0x3246181c0240105123, 0x3041c8210340605127, 0x390420143c028028008712d, 0x3b8780b01480d018024020812e, 0x3e84500a1e03b0680b00d81401a028008c138, 0x1f42b8780cc1600d0180200189139, 0x17c2282c050098513b, 0xfa1f83c076034040613d, 0x590841000a004004000714d, 0xe4178360280085150, 0x590ae14c370680c01007155, 0x210700d80c00800c0107161, 0xfe0fc118b80f010816028030008a178, 0xb2084008780740e00c014008008a181, 0x34018010380105187, 0xfc1182102a04c0780d01201400aa0234008d18d, 0x2744c8960280085191, 0x1d8340360500205198, 0x3b86f09e1602b0140200088199, 0xa81301a42841b1, 0x790ee1801a02c0500500900e008000b1b2, 0x1642a83c05c09051c6, 0x11c2c05609c0b81502403405091d7, 0x3f8670f01a81502404406881df, 0x760941c01802001861f6, 0x230420e00d00800c0107210, 0x5909c1281702c0540907239, 0xae0dc108190060042c03801c010a251, 0x1642a83c05c090525a, 0xbc1180f0060485260, 0xee1bc3005208c1006264, 0xfe1dc3383a0540886266, 0x338630f00b8150240340508268, 0x843c06e0c01502104007006009010018018d280, 0xdc148210240105285, 0xfa1e43d01a028008629b, 0x108150221601c01a00c01082ad, 0x13c2381a02800852bc, 0x840d01200c01052c4, 0x2a0340081c01401062f1, 0xf21e83a06e0780b81601a028008a2f5, 0xae13c390660c01006306, 0x590780e01101c0300087322, 0x650d01981c02c0500987328, 0x164108780740e00d018028008932b, 0x2106c0303342, 0x2c8410420d84349, 0x1820e41085e0b0060634b, 0x4205403838018008635f, 0x3b83b0621e02c04a0540880d018020018c36a, 0x8406803034038536b, 0x1081b026018436d, 0x1820fc108d80340606372, 0x108150700600900e018010837a, 0xae124108580700c86391, 0xdc17821024018539e, 0xa10ee1045506c0d01281602a050098b3b1, 0x3d85b0361c8330600a01182001c018010c3e7, 0x16c2c84f0e81c81a032020008940d, 0x354688d6038010541a, 0x1f83d06e0a42401c024020841c, 0x2a43481c024010542a, 0x790e41800a012008000742f, 0x3e87909e11c2c0400700c81301c01c030c444, 0xbc3d0740b01402303a0700a01301c024010d451, 0x1742c8570f00e00e018018010945e, 0x31c1b8270380500800c0080089463, 0x1dc5c0380380600a00c008008946f, 0x6c8c11bc0704475, 0x1943c0340580a00d018020018947d, 0x2b8210f01602403805009884b5, 0x490421601c03002401074bd, 0x770d61802404608007074c4, 0x18c3b0580900e01401c02403094c5, 0x108780b00e01802802401084ca, 0xf21b43502a04808864cb, 0x5d8790b60843a0620c01701c026030018c4e5, 0x790da1643a06008410074f9, 0x3446481c02401054fa, 0x1e4328540980d01601802001894fb, 0x1dc36068098128240460580a894fc, 0xca1e02a04c0680b00d018020018a501, 0x1442481c0240105560, 0x35c648c30380485570, 0xfa1d4390380640a865f9, 0x2dc5083a0700a8562b, 0x5485b0922d80e0120180108654, 0x1a42481c024010565b, 0x1921246501c024010665c, 0x2b8580900e81c02a050098865e]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x50380503006, 0xe40880d0b00d80e0180280089012, 0x841016, 0x3e87b0ee0ec1e03604c0708020, 0x3906e04c088780b00700d018028008b022, 0x16c2b8780e41a82c02804c0709023, 0x2c8530a00640985025, 0x2b8540a005c0a05026, 0x1c8320600640905027, 0x7f0ee1a4350320540907028, 0xa00c300580700d86029, 0x1dc2b8780b00e81702a0500709080, 0x4c87911c1b81702a04807080cc, 0xa41283803004050ce, 0x1321e4178290460e00e018028040a0d0, 0xb20f41a8780740e01702a0500900e018028040e0d3, 0x1d0390600680c850d5, 0x3c86f02800840d6, 0x3c86103803040d7, 0x2a0500680c00a050d8, 0x1e4378370c00600a01201801890d9, 0x3c8570720dc148580380680c014020008c0db, 0x4c88f02800840dc, 0x2f42e88204400850e3, 0x1e43985709e1241c83705a1f02c0260380680c01402000910e7, 0x2f0580780c81201a03004080f5, 0x7208c3e06e0d80b860f6, 0x1bc348590ae1e03906a0cc1802702e0500700d01802804110f9, 0xf2164178290460e00e018028040a0fb, 0x5f0921a83206203804870fe, 0x290500240080005103, 0xb20e40d83603806009010018018a10c, 0x2b8520a005c090510d, 0x124228580300405118, 0x190310600480885119, 0xb615c3c0720cc1606127, 0x1e42783906e1c83706a0c01602b02804c0700d0140200091129, 0x370680780e81b02e050070812d, 0x2643c842044008512e, 0xb2014018400700d86132, 0xf20f0170280480700a012018008a133, 0x590720a4098780480700d018028008b138, 0x790720a4118c40f81e8370600b41601701c034008f142, 0x2dc2b8d80f00605144, 0x1e41c837052094118580380680c014020008d14a, 0xd90721f03a03c0380507161, 0x3c8590720d81401c0280088165, 0x1b83206005c090516d, 0xf21b82c03c06c0b81101c01c008a17e, 0xf41c8360280085181, 0x770b215c3504e0700c814026020008b18a, 0x19030044080090518d, 0x7d87b0ce06c088010600988192, 0x190300240080005195, 0xb81200e0080005196, 0x16c238420080085197, 0x9320c42199, 0x16c2b8660c0098519a, 0x613c280f8319c, 0x24843080064098519d, 0x1b83004e0800b851a1, 0x1e42d83906e1b8350600ac13814026038040d1a3, 0xfa1e41c81306c0a00e01a028008a1a6, 0x1382404005c0a051b3, 0x1382204005c09051d7, 0x3f85907e0e4118b80f013816028030008c1f2, 0x1e41c87c0b00d8140260380680c014020008d1fe, 0xf21dc2b8390b00e81702804c0700d014020008e208, 0x16c2b8720cc1805210, 0x3c04e0700b81101801c0088212, 0x1321e41e0220380086214, 0xb01081c0220300086229, 0x1f43c8760280085233, 0x770c0148270460800b87243, 0x4106e1b83505a0b01381c02804c0700d018020008f244, 0x1fc3c8590dc1382003805c0a01301c034050d245, 0x590ac0f01b01c0280087246, 0xee15c1d8310f01601702a0480880d018020018e253, 0x770b40f01d0360500980e01a020008b25d, 0xd21e83a01a028008625e, 0xee1bc2c83906e1e0140260380680c014020008e274, 0x1e43a83c05c0905277, 0x3b8680c01382002e050098827a, 0x16c2b8400640985280, 0x1e43b83906e0a4128580380680c014020008d28e, 0x16c2c85706409852ac, 0x3b8130b00e01b02e0500700d018028008c2ad, 0x3c0660700c81402602000882be, 0x98760b00e01b02e0500700d018028008c2c4, 0x15c3c03c0700d80e01802800892c5, 0x4b8770de15c2704a0800b882e1, 0x5906e0bc098780ec1b81c02804c0700d018028008f2ff, 0x25c3b85709c1001702804c0709311, 0x1e43483f07a0dc148260480700d014020008d31e, 0x3b8590260e01b02e0500700d018028008c325, 0x3b8570f0160190260340608326, 0x5f0d81a03302a0480887329, 0x690b21243c0720e01a8330520800700d018028040f32a, 0x7a0d811014020008632b, 0x590521e01f03806c0c01301c0340600a00e010008f32f, 0xae1e0390660b00e81702804c070a331, 0xbc138360280085335, 0x1241d8310b00a80e0180200089341, 0xee15c1b8780b00b81401c034060a342, 0x720a4128320280486345, 0x2dc2b8680500205348, 0x7a0e41d01a0280086349, 0x3986f020008434a, 0x3785709e1e03b014020008834b, 0x12c2302804c070534d, 0x248780e41a82c01c020008835f, 0x1ac3702e050070536b, 0xbe10c3c0680cc160636d, 0x1642b8390f01b8170280380680c014020008d36f, 0x1243706a0c81602701c0300409378, 0x174248560200085379, 0xee1642b8390f00d80e01801c000a37a, 0x168250700684382, 0x590720dc1a8780ac0f00e018028008b38e, 0x368610f00684391]
private def patchWords8_1 : List Nat := [0x6f0b215c1c8370f01d8140260380680c014020008f397, 0x1e42c8390ec0b81401c028008939e, 0x1dc2d04e0940e01902804c070939f, 0x1dc3582804c07053bb, 0x3b85708e1a82703806409883c2, 0x5d0f41b83406009c12073ed, 0x3c86d0480884413, 0x11707a4683416, 0x5f0b01401c030054098741b, 0x790b20e01802a0440700d01401c008b41d, 0x690ca1d00e014024008741f, 0x1e43e06e0780b8160220380089420, 0xee1a43c0320540900e01a030040a422, 0x3c85907a1f0370680cc170270400700a01301a0300410424, 0xba1642d01a0280086429, 0xf21641c036030000642b, 0x590ae1e01c036030000742d, 0xc4178140240005434, 0x2c84f06e0d4178780dc1581c018028038c445, 0x378780700c813014020008844d, 0x3f8590f01b81f03c0640b8150260480700d014020009045f, 0x790ec0f01b01c0280087477, 0xbc1602b01c034040647a, 0xf20e41b8290260342c0240380680c014020008e47b, 0x720a41182e0380386480, 0x1642b83906e0a4128780380680c014020008d491, 0x2c85c0780b81602203800884a9, 0xda1e01902e0540900e01a020008a4b3, 0x5f0ba1241802202000874b6, 0xb20e41481306c0700d018028008a4b9, 0x1242c0320540900e01802000894bb, 0x2d85706409844bd, 0x16c2883c06409054c2, 0xbe10c360680cc12064c6, 0xdb07a0ec1b85c0ac07074ca, 0x2c85e0ac0700d01402000884cb, 0x1dc2f8780d80c81702a0480880e01a030040d4ce, 0xf21641c83705208c0e01a028008a4d6, 0x3c8590780c81702a04c0900e01a028008c4dd, 0x7d0f61d81802602000874df, 0xf21642b86605c0a81201c028008a4e5, 0x790b20b8150240440700d014020008b4e7, 0x790c21b81702c05407074ec, 0x2c8570f81b83603204c0901101a028008c4f3, 0x3885906e1e01c03205c0a8120220380680c01402000904f7]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x590ac0d0120220380307000, 0xd0380503001, 0x1ac3302804c0705003, 0xae0e43c058038050600b, 0x1ac140260380505011, 0x540800d0140220380487012, 0x7204c3c0580380506013, 0xda18c290400640686016, 0xd01801a02e0500986020, 0x261e02c0380380506022, 0xac1b01c0280085023, 0xf01601c01c0280086025, 0x2b8780b00e015028038050802a, 0x1c82f028008402b, 0x2b82b0f01601c0280380508069, 0x1e02c0380600a81401c0240109080, 0xde0e41a82d0f016015028038050a092, 0xcc1801903005009860bb, 0x60f0170260480700c012008000a0cc, 0xe41a83603801050cd, 0xf20a40d80d0b00e00c012008000a0d1, 0x590800d01201400800070d3, 0x1e02c0380600a81401c02401090db, 0xe41b01c02800850dc, 0x1bc1c8350f01601402603805090dd, 0xf20e41b8580500700d014020008a0e7, 0x248780e01a82c01c02401080e8, 0x6783905e09c2c0520a011880ef, 0x3d86103803040f1, 0x720d81201c02800860f9, 0x1c8350f01b82c0280380508101, 0x4b8770800004103, 0xac3c06a0b00e0180280380509109, 0x2e83d0621e03806a0b01402001c024010c10e, 0x720d40182e04c0700c012008000a116, 0x1bc2d8570f01982c01c0240109127, 0x921601e0240440700c010008008a129, 0x520d81201c0080086131, 0x2b84f0361001d02e0500980e014020008c138, 0x2484a0600a81101c024010813a, 0x16c2881c024010514a, 0x7204c2b01c028008614c, 0x2d0540740d014022038048814d, 0xc41481c0240105150, 0x21e0350580380506159, 0x21e02c0280380506160, 0x490f01a82c04a06c0c01101c024010b161, 0x721e02c0360380506165, 0x1920f41481c0240106166, 0xdc1382003a05c0a81201c020030a177, 0x2e8780e01a82c0500800d01401c024010c17f, 0x720dc148250280486181, 0x1e4098580700a00e01a0280089191, 0xf61a43285a0901101d028048010a194, 0x590821381702c054070719a, 0x5709e10019026028008719c, 0x2b04e05031a5, 0xde0e41a8780b00b015028038050a1a6, 0x1422643c84107807061b2, 0x1ec3383604801051c0, 0x5a0ac1181c02804861c5, 0xd80e01402000851de, 0x1ec2b8490f01a82c01c02401091e1, 0x6f0f01a82c0520a012871e3, 0x921e03505806c0c01101c024010a1e4, 0x1382002e01c00051e6, 0xdc0981102803051f2, 0x1782702800841fe, 0x610dc1a82d04e0981287208, 0x2d82c03806c0605209, 0x1ec3881c0240105211, 0x148200320240005213, 0xf21601c0360300006216, 0x398570f01b83305a0b01381b0300540880e0120180110217, 0x7b06a0bc158250ec1d03205a0a81382501c028048f218, 0x5b8570dc1001e03205c0a81301c028008c219, 0x1ec1b83505e0ac3205a0a8138250380600980e014024039121d, 0x3886f06e0d01401c028048821f, 0xae1043d06e0d416025018024018a226, 0x921e0350580740e01401c024010a22a, 0x560a81201a0280280307231, 0x6f0ce1a81d02a0480887238, 0x1c8300520800c8523c, 0x150290400680c8523f, 0x3785709e1e0330580a01188245, 0x378670740d0150240440708246, 0x1d0300540800d05247, 0x19830046080098524d, 0x720043c0580380506250, 0x600800003251, 0xdc1381702a0500706252, 0xfa1e42786e0d40b815022038008a257, 0x921e0350680b00e81b02e0500700c01200c010e25e, 0x188300420800885261, 0x1a0300480800a05262, 0x150210400680885265, 0x150200340280005268, 0x3d0700540800d05269, 0x150240400680a05272, 0x1b81b01a00c170240080008273, 0x1e0330380600a01301c0240109274, 0x15c2c0480740b814018024018927d, 0x1b235861014008008627f, 0xa01000003282, 0x6e09c1e01a01c0106283, 0x610dc0e81702a0380307284, 0x2b85008e1000b85285, 0x90110040040005286, 0xc0110100040005287, 0xf21d81b0340380506288, 0x220430800500985289, 0xc812012008000528a, 0xa01300800c000528b, 0xc01301000c000528c, 0xc81301200c000528d, 0xd014014010000528f, 0xd0190140240005290, 0x1aa0ec1b83505e0ac3d06e0d41582201c024010e295, 0x800800003297, 0xba3503a0380640c01301c028038a29b]
private def patchWords9_1 : List Nat := [0x1c8780dc1601502803805082a3, 0x220400480800a052a5, 0x2384004e0800b852aa, 0x3d8611b83306303604801082ad, 0x3783705e1e01c01402000882ae, 0x16c2b84805009852bc, 0x1742f05803404052bd, 0xb71422b81d02e05407072c4, 0x15c390360680c81201402401092c5, 0x490b40e81502203804872ca, 0x1c0300500800c052d1, 0xae13c078030b004862db, 0xe43c0700d41601a02803805092e8, 0x570f01982c0460600a81101c024010b2ed, 0x14a16c2a8450740d014022038048a2f0, 0xdc0e81702c0540a00e012008000a2f3, 0xb21042703c05c0b062f5, 0x3a0700480800a052f8, 0xf21b83402e0580a062fe, 0x490600a81101c02401072ff, 0x5b8ae0dc1801d02e054070830d, 0x39870046080098530e, 0x510ac0d01401c028048730f, 0x1580e014020008531e, 0x3d0790e00680c85334, 0x3b86a0b4138250380640988336, 0x240400500800c0533c, 0x54da9c0f8334e, 0x4a594c0c03353, 0x4999340c03363, 0x2b95740b83372, 0x2ab5580b8337c, 0x3c20bc2389, 0x4fa6fc0e81b05c0a0638d, 0x1c833060064098538f, 0x580a4100190260480687395, 0x2b85002e01c000539a, 0x1102104004808853a5, 0x1402104006008853a6, 0x1d0340600680a053a8, 0x1482204006409053a9, 0x1202304005009853aa, 0x1402304006009853ab, 0x1482304006409853ac, 0x2a0530a005009853ad, 0x2d0540a00680a053ae, 0x2d0500740c00d053af, 0x1d03106006808853b0, 0x2b85006e0c00b853db, 0x1c03106006008853dc, 0x1b83406005c0a053dd, 0xa00c000033de, 0x1b83002e01c00053df, 0x1a03306005009853e0, 0x1c03306006009853e1, 0x360c01602602001863e2, 0x2c0500700c00c053e3, 0x2c0530a006009853e4, 0x298500660c009853e5, 0x3f86b0500984415, 0x1d0300340280005427, 0x1c0300300200005436, 0x14020030020000543a, 0x2384002e01c000543c, 0xa9a0fc243d, 0x5b8570c0000443f, 0x1182002600c0005440, 0x110200240080005468, 0x2f84d048088446a, 0x3e879068088446b, 0xb615c28852064090646c, 0xdc1901702a048070649a, 0x2c8560480880e01401c03084ae, 0x2e85906808844b1, 0xbe1102102a04808864b5, 0x1882d0420800e81902a04806009010018018d4ba, 0x2f8540a01081a03005408884c7, 0x2c83905a1381a01c01c03084d7, 0x3d87706409844e3, 0x3b06e0940d82c02001874ed, 0xe61bc1802a04407064ee, 0x970ee2383704e0800b874f8, 0x1ec3b8520800c854f9, 0x1802a0440800d01201802001894fd, 0x770de1682c03204c0687505, 0xb8158120220380306506, 0xb215c2984e05c0a06507, 0xac15012022028030650c, 0x3c87606c0d0120220380308510, 0xa41101902a0480706512, 0x1f43d86b0680a05514, 0x3f86b0500984515, 0x2f4558b40680a05517, 0x6c068320480105519, 0xc80d068088451a, 0xf418854090100551b, 0xf01702401c010551d, 0x1fc3686e05c0905522, 0x3886e0740b8150280480708524, 0x15c2582804c0705531, 0x12c2702e0500705533, 0x1382503a05c0b0150120080009534, 0x278470280084535, 0xdc1a01d02e0580a06537, 0x14c278360600405540, 0x5809c1201702c0500687546, 0x1ac1a02804c070554c]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x501001, 0x2c85708e0d42103c05c0a0130240380680c01000c0090003, 0x1f43c8540841005004, 0x288460800f0140260380188005, 0xae0e40680505c0706006, 0x5907204c0585608c0f01a02e0380680c01000c008f00b, 0x16c2c8570720a41383c0680b80e01a020008d00d, 0xe40680505c0705010, 0x470720342d02e0380687011, 0xba1682b0340440680c010010008a013, 0x1c81b01a0f01701c0200088016, 0x16c2383906a1581e02e0380680c01000c008d01c, 0x2c8740c41800e00e018010801f, 0x790721c01801c01c0307022, 0x590720b80e00e0180107023, 0x1e034028013a80706025, 0x198290200084026, 0x5709c0d81702601c0187028, 0x470720342d03c05c070702a, 0x17c2303e0780981101c00c008902b, 0x12c2a034050070502e, 0x9c1181702601c018603f, 0x3906a06c0680305c070704a, 0x670ca0143405a0a8120704b, 0x5500a1601e02e054090705a, 0x3d8770c00c01301c0240108069, 0xfa1d82b0420580a01301a020008a083, 0x16c1c8350ac1081e02e0380680c01000c008d08d, 0x2d42e85508a0700900e0180109092, 0x1742d8430ac0700c01000c0089094, 0x980d0b415823042044018809f, 0xb41382503c0680b81301c03004808006008000e0aa, 0x7d0ea0a41c01c02401070ae, 0x22e0e41b82723c0f060b8, 0x21c338ba07406850ca, 0x1382301a0f00e01802401880cb, 0x2b03605c0600900e00c00080cc, 0x1e83a06e0d01682403806009890d0, 0x1bc2e85709211c2d0580940f0140260380680c01000c00910d2, 0x1b82d04e0981101702804807090d3, 0x15c238370e41982c03c04c0700d018020018d0d6, 0x438670bc0f840d9, 0x700c41402504208007070da, 0x1f03b01c01801050dc, 0xae13c2c03806409860dd, 0x8e0dc1385a0680b814022038048a0de, 0xb70ee1bc5c0b20f01a870e1, 0xd41384e08810050e2, 0x3785708e0dc2c03e0780d0190260380680c01000c00900e4, 0x1e43b8740d01802d0480700c01301c024010d0e6, 0x1582903801040e7, 0x7a0ec1382202000860e9, 0x3d06a1802c0500800e01401c024010b0ea, 0xa41381b01a00c1e02e03801090ec, 0x530a00600a01301c02401080ee, 0x6c8c103803040f0, 0x2c85701a0142a04c08c0f01702804c070c0f2, 0x470720342d02e04c07070f3, 0x1a40285c0901101e02804807090f6, 0x2e8590ac1381702802000880f7, 0x730740b81602802000870f8, 0x3085a0b00f01b01c03406080f9, 0x20c318a604c01850fb, 0x6d0c206830fe, 0xec1383c03801050ff, 0xb41e0360380105101, 0x590dc1382002e0540900e01a030040b102, 0x2486a0c41682501c0240108104, 0x3e85709e160290460800d0170280380680c01000c0090105, 0x6e09c1282002e0540707107, 0x5204c078360440106109, 0x17c2e05209c1281e03205c0b01501c020008d10a, 0x11c1385a0ac0d0170280440700c012008000d10d, 0xee15c370580940e01902a04c070a112, 0x15c2703005c0980c01200c0009116, 0xde19c2d0540840f019024020008a11b, 0xba1542c0380600a8611c, 0x1f43c8540800d0511f, 0x720c8148250440800707120, 0x11c1f83b0720dc128560a80b80e012014010d129, 0x4f08e0a42b0340600a81101c024028b12a, 0x2c85716c0d81702804c070812c, 0x1385a0ac1381b02e0500700c012008000c12d, 0x12e1dc348980b00e01401c024010a133, 0x1d507e7583138, 0x52158210360380086139, 0x6d8c1038030413c, 0x570921c820032054070713f, 0x3c068053a80705141, 0x1641c83505204c0585a0ac1181e02e0380680c01000c0091142, 0xb41181d0260340186148, 0x8c1081302200c008614c, 0x1642b83300a2d81702804c0709158, 0x2e05a0ac1181e01c0340188159, 0x15829078070415b, 0x53e0ec1c83705209411ab80780d01902e054098e160, 0x15c078030f41b8340580900489165, 0x6f0b41582a0480840f0190260480700c01000c008f16c, 0x2d8570a20e4148270b00f01a02e0380680c01000c0090174, 0x5d0b21581a0280200087181, 0xb81681e03a0380686182, 0x22e0e4148270464b81e034064070a190, 0xb21542901c0240106191, 0x2c85704e2d81e02e0500700c01000c008c19c, 0x1582707807041a4, 0x3b8590ae0e0170280380600900c00c010c1a6, 0xbe150240340580a061bd, 0x2d8570800c01301c02401081be]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x5c0702000, 0xb00702002, 0x6c0702003, 0x1b82f01e0484005, 0x440702006, 0x2b83b0b80700d00e0100108007, 0x13006070300a, 0x141e01c030008500b, 0x11c2e01c024010500c, 0x398710b41201801c024010800d, 0x6a1a03004804c0700900e018010a00e, 0x1e40e00e0180105010, 0x4e87d0800004011, 0xf4098050380605012, 0xf80f81e01c0300186013, 0x1f83d06e0ac250280380288014, 0x1e42e03e0780a81201c0300189016, 0x981c0180104017, 0x3885b09211c3c06e0700d01902804c0700900e0180190022, 0x1d43881c01c0105024, 0x45c2c83a0700700d018010008907b, 0x5c0ac0f01301c00c01070fb, 0x6e0e0130180240186129, 0x4c8790800004156, 0x6d4001c0200185159, 0x49507a0d43160, 0xc80191c0700900c00c0108190, 0x610d00e81c0280380307199]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 11)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 90 768 tree11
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
  checkChunk 12 4095 90 31 tree12
    (CheckpointKernel.BitStream.mk 0 0 trace) patch12

theorem chunkSound12 {trace} (h : chunkCheck12 trace = true) : chunkGoal12 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (checked12 : chunkGoal12) (hv : ∀ c ∈ makeRecipeCore 86577664 0 ps80 [(11, false)] 2588 c80_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c80_n12

private theorem c80_n12 (h0 : CheckpointCase_c80_n12.chunkGoal0) (h1 : CheckpointCase_c80_n12.chunkGoal1) (h2 : CheckpointCase_c80_n12.chunkGoal2) (h3 : CheckpointCase_c80_n12.chunkGoal3) (h4 : CheckpointCase_c80_n12.chunkGoal4) (h5 : CheckpointCase_c80_n12.chunkGoal5) (h6 : CheckpointCase_c80_n12.chunkGoal6) (h7 : CheckpointCase_c80_n12.chunkGoal7) (h8 : CheckpointCase_c80_n12.chunkGoal8) (h9 : CheckpointCase_c80_n12.chunkGoal9) (h10 : CheckpointCase_c80_n12.chunkGoal10) (h11 : CheckpointCase_c80_n12.chunkGoal11) (h12 : CheckpointCase_c80_n12.chunkGoal12) : ReplayGoal 86577664 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps80) permsOK80) (by decide)
    (fun v => CheckpointCase_c80_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop := CheckpointCase_c80_n12.chunkGoal0 ∧ CheckpointCase_c80_n12.chunkGoal1 ∧ CheckpointCase_c80_n12.chunkGoal2 ∧ CheckpointCase_c80_n12.chunkGoal3 ∧ True
def H2 : Prop := CheckpointCase_c80_n12.chunkGoal4 ∧ CheckpointCase_c80_n12.chunkGoal5 ∧ CheckpointCase_c80_n12.chunkGoal6 ∧ True
def H3 : Prop := CheckpointCase_c80_n12.chunkGoal7 ∧ CheckpointCase_c80_n12.chunkGoal8 ∧ CheckpointCase_c80_n12.chunkGoal9 ∧ True
def H4 : Prop := CheckpointCase_c80_n12.chunkGoal10 ∧ CheckpointCase_c80_n12.chunkGoal11 ∧ CheckpointCase_c80_n12.chunkGoal12 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨c80_n12 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
