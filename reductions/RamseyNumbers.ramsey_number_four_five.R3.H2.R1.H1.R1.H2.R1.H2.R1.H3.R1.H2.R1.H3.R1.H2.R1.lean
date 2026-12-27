import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps82 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[1, 0, 2, 4, 3, 5, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK82 : ps82.all (permOK (FixedA 87626240)) = true := by decide +kernel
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

private def c82_n12input : List Nat := [0x310011006002100c004024400804280102808020841004028200820440102088022005004008a008800c01040180201030042801008108201005040204108040121008801201080240200848044005008008a010c0020214004044020808204101020820220084042010808, 0x200c02008180414008080841010028202100840404108080121010801202080240400848084005010008a020c0020414004081400810180102100820408104080820810802102080420402084082a000086100010460002052000402c0008038001044800211080042088008, 0x2a00020c2000411400081180010188002029000402a000802c00100380020448004110800805080104110020062004200c00820180100830020501004022200802440108028020105004010a0080a0201021040200a080420110081022010104402100280400450084006010, 0x21040400a080820110101022020104404100280800450104006020200c04008180814008100841020028204100840804108100121020801204080240800848104005020008a040c0020814004101400820180104100820808104100820820802104080420802084102a00010, 0x180108100821008104200820840802108080421002084202a000202a00040c2000811400101180020188004029000802a001002c00200380040448008110801005080204110040062008200c01020180200830040501008022201002440208028040105008010a0100a02020, 0x830080501010022202002440408028080105010010a0200a0204021040800a081020110201022040104408100281000450204006040200c08008181014008200841040028208100841004108200121040801208080241000848204005040008a080c0021014004201400840, 0x801210080242000848404005080008a100c0022014004401400880180110100822008104400820880802110080422002084402a000402a00080c2001011400201180040188008029001002a002002c00400380080448010110802005080404110080062010200c0202018040, 0x380100448020110804005080804110100062020200c04020180800830100501020022204002440808028100105020010a0400a0208021041000a082020110401022080104410100282000450404006080200c10008182014008400841080028210100842004108400121080, 0x200c20008184014008800841100028220100844004108800121100801220080244000848804005100008a200c0024014004801400900180120100824008104800820900802120080424002084802a000802a00100c2002011400401180080188010029002002a004002c0080, 0x2a00200c2004011400801180100188020029004002a008002c01000380200448040110808005081004110200062040200c08020181000830200501040022208002441008028200105040010a0800a0210021042000a084020110801022100104420100284000450804006100, 0x14044004208800141100402220020444002088802005100008a200800c40040188001031002801200108240005048020109000821200024240100248010049000109200800a40001148018005002800a00280140030028020105000820a00802140080428002085002a00100, 0x10828010025001004a000109400008a800a0030006006000820c005400400540080184010022802002300400310080052010005402000580400070080089010022102000a1040082208000c4100401820040304001060800a0210004442000488401005080020a1000214200, 0x308104011020022204001440801048100089020005204000640800428100025020002a041000c08100181000830200086040c4040014808000b010000e020011204000a1080082210000c420040184004030800106100010a2001082400204480020890000452001006400, 0x200442020088401011080082210004442000288400031084001210400242020048400809080041210004242000148420005082000a10200142020028402005080020a10140081042010201402040840408028081003010208102040820408024081008410200842040088408, 0x14004204400840280108208021021004200a008400c01080840210088042009008400a010800c02108040420408084041010801202108020420804084020810802102108010420802084020410801082100110421001084080210804042100408420011084000a1084002210, 0x80082404010480202090020412000882410008480801090080212004042400208480011090000a120000c24100044810008900801120020224001044800108900009120000a24100024810004901000920100124010024800104903000210500042050008406001082200210, 0x41180c00048140009014001201800240880048050009011001200a0024082004808400900280120030024021004802200900240120028024003004820100901020120104024004804820080902010120082024008404820040902008120081024004204800440900018120, 0x4010180102030008406000880c00030181001030080206004040c00408180011030000a06040020c02004180200830010106000820c00044180002830000306040010c04002180200430008086000410c00042180002430000286040008c04001180400230040046004008c0, 0x1288000151020006202000c401001880008310180006028000c0280018030003011000600a000c02200180140030104006010800c00500180060030042006004400c00480180050030006006040200c02040180208030009006040100c04020180104030010806040080c0, 0x4085000110a02001140100228010045000808a00005140000628040025002004a000209404000a8040015002002a0020054010804401080880030110081022008204408020880804110020822002104404010880022110000c220100444004088800809100400a200041440, 0x446000028c01000980004130080016008002c00200580300028050005005000a00600140220028014005001400a00840140028028010805001100a00120140014028001805010080a00810140082028002405001040a00108140400828040105001020a000441404004280, 0x109032003206408140c804281904030320206064001c0cb00030050006003000c0110018011003000a006000600c00420180044030004806000500c00060180402030008206010020c01004180010830080086004010c00102180400230020046002008c001011800082300, 0x3020032244006444800c905001900e0032602006490400c9048019045003201a006508200c89040191108032809006405200c880c0190058032900806508100ca0420190224032014806490080c86010190902032404406420180c80130190601032082206402440c8104819, 0xa405248040a430081484810290122052100c0a40098148300829041105201220a408241480848290205052010a0a4100c1480818290007053600006720000cd2000198c00033840006648000cc3000199100033120006702000cd0400194840032188006425000ca060019, 0x8c0005384000a6480014c300029910005312000a7020014d040029484005218800a4250014a060029302005224400a482801480b0029301005248200a4824014822802900d005284100a44820148884029404805202900a4406014802c029480405284080a50210148112029, 0x45009201a0125082024890404911080928090124052024880c04900580929008125081024a0420490224092014812490082486010490902092100c12400982483008490411092012212408242480848490205092010a124100c248081849000709360000a7200014d200029, 0x902112100c22418044482088890091112040a224021444820188900071136000127200024d2000498c000938400126480024c30004991000931200127020024d04004948400921880124250024a0600493020092244012444802480b004900e009260201249040249048049, 0x72136000227200044d2000898c001138400226480044c30008991001131200227020044d04008948401121880224250044a060089122011201c0224c040449208089209011208a0224034044a10408912081122210224406044a402089420411281082249008448601089, 0x89002138100426820084a4201090c402121280425030084891010930102124820424824084822810900d02128410424482084888410940482122030425201084a10210940842124804424300884848110908062120c024241044848048909020921202124240814848042909, 0x11084128090824052104880c20948044128408825021104811220900a4412480482430090484812090122412100c8240099048300a09041141201228240425048102a0900854120806824040d048003a09b0002139000426900084c600109c2002132400426180084c880109, 0x10906200320c40814188042831040306202060c4001c18d800209c8004134800826300104e10020992004130c00826440104c480209c0804134100825210104862020909404128180824c081048910209112041260208249041049048209045041201a08250821048904209, 0x112006241400c40580188070031301006248200c4824018822803100d006284100c44820188884031404806202900c4406018802c031480406284080c5021018811203100a406248040c43008188481031202206202440c42018188013031060106208220c40244188104831, 0x24020a21804144240828901105101220a2100c144009828830085104110a20122144082428808485100190a2040a144021428820185101030a2000e146c00018d20003192000630c000c6440018c480031c08006341000c52100188620031094006281800c4c080188910031, 0xa4000a32400146180028c88005189000a34100145210028862005109400a28180144c08028891005111200a24140144058028807005130100a24820144824028822805100d00a28410144482028888405140480a20290144406028802c05142040a281081440890288052051, 0x20a012202c024403804898080912410122412024411404880680911208122221024501204880a4091101812200b0245081048a04209100a41224804244300848848109120221220244244201848801309104111220122244006448804289104031220206244001c48d800051, 0x101822200b0445021088811211100a42224804444300888848111120222220244444201888801311106012220822444024488810491101092220032444081488804291104032220206444001c88c90009186001234100245210048862009109401228180244c080488890091, 0x241082241210441142088904411110882200b1045201208a10241124028224045044009a088048c110109822040b0440216088081c11b0002232200444c08088891011111202224140444058088807011130102224820444824088822811100d02222410444442088a024111, 0x10180c200b0185081030a04206102240c20148184900830860106109020c24044184048830840306100260c20c02184104430804886102090c20212184006430810286100850c20806184040c308003861b0008234801047080208e040411a08082260410448282088070411, 0x205142010a284100c5080818a100071436000186900030c90006186000c32200186240030d04006148400c21880184250030a06006130200c22440184448030905006101600c201c0184c04030920806120900c208a0184034030a10406112080c2221018501203080a4061, 0x3020142244028444805080b00a13010142482028482405082280a100d01422410284442050a0240a101481422030284016050a4020a14204142810828408905080520a12402142180428424085090110a10122142100c28400985083008a104111420122284082450800c8a1, 0x11084428090884052110880c2210058442810888408911080522212402442180488424091090112210122442100c8840099108300a21041144201228840825108084a210019442040a8840215108201a210103442000e886c00050d2000a186001421880284250050a0600a1, 0x588420149084240a10809142100268420c030840246108104c2101098436000886900110e10022192004430c00886440110c480221c080443410088503011098102211220442224088482811080b022100e044260208849041109048221045044201a08850821108904221, 0x101828200b05050810a0a042141022428201485049008a08601141090228240445040488a0840314100262820c025041044a08048941020928200325040814a0804294104032820206504001ca0c88042189008438101084250210a060421016084201a108444221080a4421, 0xc024821204904808920809124100264820c029041045208048a41020948202129040065208102a4100854820806904040d208003a41b00028322005068200a09810141112028202c05040380a09808141241028241205041140a08068141420828224105044420a080a4141, 0x209030200b06050810c0860118109023020806604001cc0d80024192004828180904c08120891024111204824140904058120807024130104824820904824120822824100d04822410904442120a02424101484822030904016120a102241408448204489040291209201241, 0x2407240040e420081c8201039010207200440e400181c8200839020107202020e402041c80088390009072000a0e4000c1ce1006019100c022441804448300a1046014204c020449804808b0080916010026c020c038040427008102e01112090202c1204300a408481481, 0x60007302000e444001c8480039808007281000e482001ca020039084007208800e405001c8060039202007220400e408801c8050039006007240200e440401c8208039009007200a00e500201c8804039020807202100e401201c800c039400407210080e408101c8042039, 0x2080b2021016401202c800c05940040b2100816408102c804205920020b2100416410082c808105900220b2000c16410042c810085900810b2001216400142c8001859c00007340000e640001c9800039880007290000e610001c92000390c0007304000e508001c8900039, 0x30000b3100016520002cc20005924000b2180016608002ca10005912000b20c0016604002c888005909000b3010016502002c904005940400b2108016411002c80a005900c00b2204016408802c805005900600b2402016440402c820805900900b200a016500202c8804059, 0x4080132410026501004c84200990440132028026403004c881009900a0132402026440404c82080990090132801026440204c80240990018132800826420104c81020990084132400426420084c80810990006132080226402044c80048990005133800016680002cc800059, 0x1008232041046404208c80241194004232100846408108c80421192002232100446404088c80031190201232001246400148c8001919c0001332000264c0004cc4000994800133080026490004c86000998200132840026448004c83000998100132220026424004cc040099, 0x90d2000a1a4000c34e0001199000232600046620008ca4001198400232480046430008ca10011912002320c0046604008c88801190900233010046502008c90401194040232108046411008c80a011900c0232204046480408c88081190410232012046401408ca004119, 0x4400d202801a4030034901006902200d201401a4018034880806904100d201201a4014034a00406910080d204101a4042034802406900180d280081a4201034810206900840d240041a4200834820106901020d200441a4001834820086902010d202021a40204348008869, 0x8415240042a420085482010a90102152000c2a410045481008a9010115201022a4000c54e000069a0000d320001a4c00034c40006948000d308001a4900034860006982000d284001a4480034830006981000d222001a4240034c04006940800d241001a50100348420069, 0x300015310002a5200054c2000a9240015218002a508005489000a9060015302002a444005484800a9808015281002a4820054a0200a9084015208802a403005488100a9022015200c02a480405488080a9041015201202a500205488040a9004815200302a500105484020a9, 0x102045204408a40481148050229006045240208a44041148208229009045280108a44021148084229400445210088a40811148042229200245210048a410091480812290022452000c8a41005148100a29010145201028a40045148002a29000345380002a6800054c8000a9, 0x8429240045242008a482011490102292000c5240014a48001949c00045340008a64001149800229880045290008a610011492002290c0045304008a50801148900229060045302008a44401148480229808045281008a4820114a020229044045202808a40301149010229, 0x300029310005252000a4c200149240029218005250800a48900149060029302005244400a48480149808029281005248200a4a020149084029208805240500a4806014900a029240205244040a48208149009029280105244020a48084149004829200305250010a48402149, 0x84004924800924300124c10024942004922400924180124c08024911004921200925020124904024904404922040924088124880824904104928010924402124a00224908044920408924021124900124908024920804924040924800324901014920012924001524c800149, 0x810e200221c4002438800287100030e32000624c000c4a400189840031248006243000c4a10018912003120c006244400c48480189408031241006242100c4822018900c031220106242010c4804218920023120204627000124d00024990004926000926200124a400249, 0x20800e280801c411003880a007100c00e240401c4408038811007101200e201401c4018038900807110100e208201c4024038802807110080e204101c4042038802407100180e204081c4021038801207120020e208041c4040838801107100060e208021c40804388080871, 0xa016200c02c480405888080b1041016201202c401405888040b1020816202102c4012058800c0b1020416201082c400905890010b1040216202042c400885880030b1040116202022c402045880088b1000516200062c4c00038920007142000e224001c41800388880071, 0x52a20006546800218a100431404086208810c4408218809043100a086200c10c48042188808431041086201210c40142188084431004886200490c4800a188003431040186224002c418005888800b1090016241002c411005880a00b1202016220402c408805880900b1, 0x11002a241005441100a8901015110202a204405440480a8805015100602a240205444040a8820815100902a200a05444020a8810415101082a200905440060a8a00215102042a201085440090a8900115101022a200445440018a8820095101012a201025440044a88004951, 0x4104c20120984014130880426102084c20090984006130810226100844c20048984800930820126100224c2000c9841005308100a6101014c201029840045308004a6100054c20006984104248900149100069220c006440480c89008191041032220106449000a88300151, 0x200f200201e400203c800207900020f200021e4088310809062100a0c420049884008b108080e210900942108128500125080034a124004c20c00984440130a04026120804c20880984050130806026120204c22040984088130809026100a04c200c09848041308808261, 0x202b200205640020ac800215900022b2000256600005ca0000b9200017220002e420005c82000b9020017202002e402005c80200b9002017200202e400205c80020b9000217200022e600003ca00007920000f220001e420003c820007902000f202001e402003c8020079, 0x204d200209a4002134800226900024d200029a60000cca000199200033220006642000cc8200199020033202006640200cc8020199002033200206640020cc8002199000233200026660000aca00015920002b220005642000ac820015902002b202005640200ac8020159, 0x2080180010030101006010200c00040180800030080006000000c7e7e017f33e02c80025888004b1040096204012c404025880404b1002096200212c400225880024b1000296200032c6000134a00026920004d220009a4200134820026902004d202009a40201348020269, 0x230038006007010b00e011601c0428038045007010900e011201c0024038084007008800e001001c041c038043807010600e010c01c0018038082807008500e020801c0210038002007008300e010401c0008038080807008100e020001c02000380000070003006020400c, 0x1004808180900830120006024040804804100900020120202024020404800080901000120100024000004800a807009400e002801c024c038049007001200e022201c0244038088007009000e002001c043c038047807010e00e011c01c0038038086807008d00e021801c, 0x4400480480090010012021e024023c048007809010e012011c0240038048086809008d012001a0240430048046009000c0120216024022c048085009008a012021202402240480840090088012020e024021c0480830090086012000c024041404804280901040120108024, 0x48c04805100900a10120240024047c04808f009001e012013a024047004808d809009a0120034024026404800c80901180120130024006004808b8090097012022c024025804808a80900950120228024025004808980900930120224024024804800900901110120122024, 0x43405804680b008c016021602c022c05800580b010a016011402c022405808400b0008016020e02c021c05804300b0006016020a02c021405800280b0084016010602c000c05808100b0082016000402c020405800080b0100016010002c000005801280900a40120048024, 0x407808000f008001e0020034023c06808700d008d01a0218034022c06808500d008901a0110034021c06800380d010601a020a034021406800280d008401a0106034040806804100d010101a0102034020006800000d0011016022002c024005800800b010f016021c02c, 0x24007804780f000f01e021c03c023807800700f008d01e001a03c043007804600f000c01e021603c022807808480f008901e021003c022007808380f008701e020c03c021807808280f000501e020803c021007800200f010301e010603c000c07804100f010101e010203c, 0x2200880438110106022010c044041408804281100050220108044020c088001811010202200040440404088040811000102202000440200088000011001b01e013403c026407800c80f009801e003003c045c07808b00f009501e012803c024c07808900f011101e002203c, 0x4200980440130107026010e04c001c0980430130085026000a04c02100980818130083026000604c04080980010130101026010204c00040980800130080026001e0440438088007011008d022001a0440430088046011000c0220216044022c08808501100890220210044, 0x46009808b8130017026012c04c025409800a8130114026012804c044c0980498130013026022404c02480980888130091026002204c04400980480130010026021e04c023c098087013008e026011a04c0430098085813008b026021404c02280980848130089026001204c, 0x8009808f813011e026023a04c027009804d813009a026013204c]


namespace CheckpointCase_c82_n12
private def coreWords_0 : List Nat := [0x1d0160043, 0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0320043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1d03200c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1501e01c3, 0x1d0160243, 0x1f0160243, 0x130220243, 0x1d0220243, 0x1d02a02c3, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d0360443, 0x1d0320543, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143]
private def coreWords_1 : List Nat := [0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143]
private def coreWords_2 : List Nat := [0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243]
private def coreWords_3 : List Nat := [0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xf91da3843, 0xf91ee3843, 0xfd1f23843, 0xef1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf91de38c3, 0xfb1ce3943, 0xf11d23943, 0xf91da3943, 0xfb1da3943, 0xfb1e23943, 0xf51d639c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xf71e63a43, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0x758e10160044, 0x768e101a0044, 0x7c8e10320044, 0x7d8e10360044, 0x738e300e00c4, 0x748e301200c4, 0x768e301a00c4, 0x738e500e0144, 0x748e50120144, 0x768e501a0144, 0x788e50220144, 0x758e701601c4, 0x778e701e01c4, 0x7d8e703601c4, 0x758e90160244, 0x788e90220244, 0x798e90260244, 0x7a8eb02a02c4, 0x798ed0260344, 0x7c8ed0320344, 0x7d8ed0360344, 0x788ef02203c4, 0x798ef02603c4, 0x7c8ef03203c4, 0x7a8f102a0444, 0x7d8f10360444, 0x7c8f50320544, 0x668c105a0844, 0x6b8c106e0844, 0x6c8c10720844, 0x6d8c10760844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x668c505a0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x658c705609c4, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x688c90620a44, 0x698c90660a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6a8cf06a0bc4, 0x6b8cf06e0bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6d8d30760cc4, 0x6c8d50720d44]
private def coreWords_4 : List Nat := [0x6e8d507a0d44, 0x6c8d70720dc4, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x568a109a1044, 0x5b8a10ae1044, 0x5c8a10b21044, 0x5d8a10b61044, 0x5e8a10ba1044, 0x5f8a10be1044, 0x538a308e10c4, 0x548a309210c4, 0x568a309a10c4, 0x578a309e10c4, 0x598a30a610c4, 0x5c8a30b210c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144, 0x548a50921144, 0x568a509a1144, 0x588a50a21144, 0x5a8a50aa1144, 0x5c8a50b21144, 0x5d8a50b61144, 0x5f8a50be1144, 0x578a709e11c4, 0x5a8a70aa11c4, 0x5b8a70ae11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x558a90961244, 0x588a90a21244, 0x598a90a61244, 0x5b8a90ae1244, 0x5e8a90ba1244, 0x5f8a90be1244, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5e8ab0ba12c4, 0x5f8ab0be12c4, 0x598ad0a61344, 0x5c8ad0b21344, 0x5d8ad0b61344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x5c8af0b213c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5d8b10b61444, 0x5e8b10ba1444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5c8b70b215c4, 0x5d8b70b615c4, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x468810da1844, 0x4b8810ee1844, 0x4c8810f21844, 0x4d8810f61844, 0x4e8810fa1844, 0x4f8810fe1844, 0x438830ce18c4, 0x448830d218c4, 0x468830da18c4, 0x478830de18c4, 0x498830e618c4, 0x4c8830f218c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x448850d21944, 0x468850da1944, 0x488850e21944, 0x4a8850ea1944, 0x4c8850f21944, 0x4d8850f61944, 0x4f8850fe1944, 0x458870d619c4, 0x478870de19c4, 0x4a8870ea19c4, 0x4b8870ee19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x458890d61a44, 0x488890e21a44, 0x498890e61a44, 0x4b8890ee1a44, 0x4e8890fa1a44, 0x4f8890fe1a44, 0x4a88b0ea1ac4, 0x4b88b0ee1ac4, 0x4e88b0fa1ac4, 0x4f88b0fe1ac4, 0x4988d0e61b44, 0x4c88d0f21b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x4c88f0f21bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4d8910f61c44, 0x4e8910fa1c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4c8970f21dc4, 0x4d8970f61dc4]
private def coreWords_5 : List Nat := [0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x768e10da1844, 0x7c8e10f21844, 0x7e8e10fa1844, 0x7f8e10fe1844, 0x738e30ce18c4, 0x748e30d218c4, 0x778e30de18c4, 0x7c8e30f218c4, 0x7a8e50ea1944, 0x7a8e70ea19c4, 0x7d8e70f619c4, 0x758e90d61a44, 0x788e90e21a44, 0x7e8e90fa1a44, 0x7a8eb0ea1ac4, 0x7b8eb0ee1ac4, 0x7e8eb0fa1ac4, 0x7f8eb0fe1ac4, 0x7c8ed0f21b44, 0x7d8ed0f61b44, 0x788ef0e21bc4, 0x7c8ef0f21bc4, 0x7d8f10f61c44, 0x6b8c112e2044, 0x6c8c11322044, 0x6e8c113a2044, 0x6f8c113e2044, 0x678c311e20c4, 0x6c8c313220c4, 0x6e8c313a20c4, 0x638c510e2144, 0x648c51122144, 0x6a8c512a2144, 0x6c8c51322144, 0x6d8c51362144, 0x6f8c513e2144, 0x678c711e21c4, 0x6a8c712a21c4, 0x6f8c713e21c4, 0x688c91222244, 0x6b8c912e2244, 0x6e8c913a2244, 0x6f8c913e2244, 0x6a8cb12a22c4, 0x6b8cb12e22c4, 0x698cd1262344, 0x6c8cd1322344, 0x6d8cd1362344, 0x6f8cd13e2344, 0x688cf12223c4, 0x698cf12623c4, 0x6a8cf12a23c4, 0x6b8cf12e23c4, 0x6c8cf13223c4, 0x6a8d112a2444, 0x6d8d11362444, 0x6b8d312e24c4, 0x6c8d51322544, 0x6e8d513a2544, 0x6c8d713225c4, 0x6d8d713625c4, 0x6e8d913a2644, 0x6e8db13a26c4, 0x6b8c116e2844, 0x6e8c117a2844, 0x6f8c117e2844, 0x678c315e28c4, 0x6e8c317a28c4, 0x648c51522944, 0x668c515a2944, 0x688c51622944, 0x6a8c516a2944, 0x6c8c51722944, 0x6d8c51762944, 0x6f8c517e2944, 0x6a8c716a29c4, 0x6d8c717629c4, 0x6f8c717e29c4, 0x698c91662a44, 0x6e8c917a2a44, 0x6f8c917e2a44, 0x6b8cb16e2ac4, 0x6f8cd17e2b44, 0x688cf1622bc4, 0x698cf1662bc4, 0x6a8cf16a2bc4, 0x6b8cf16e2bc4, 0x6c8cf1722bc4, 0x698d11662c44, 0x6b8d316e2cc4, 0x6d8d31762cc4, 0x6e8d517a2d44, 0x6c8d71722dc4, 0x6e8d917a2e44, 0x6e8db17a2ec4, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0xd8120220080085, 0x740a81101a0140086, 0xd8180220200085, 0xd81a0220280085, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0xf01b0240380105, 0x580a01300c0100186]
private def coreWords_6 : List Nat := [0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x740b81501a01c0286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0xd81802c0200305, 0xd81a02c0280305, 0xf01b02c0380305, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0xf81b03003c0405, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0xf81b03403c0505, 0x7c0e81a01e0340506, 0xf81e03603c0705, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006, 0xa8148200140240006, 0x941102100a0080086, 0x158220420080085, 0xa0128210100140086, 0x158280420200085, 0x1582a0420280085, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0xa0130250100180286, 0xb41382501a01c0286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0x1d8320620080085, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xdc1b03500e0180286, 0xe01b0350100180286, 0xf01c0350180200286, 0xf01c8350180240286, 0xf41e03501a0300286]
private def coreWords_7 : List Nat := [0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x108208400040040006, 0x128208400140040006, 0x11c2104000e0080006, 0x124210400120080006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x258420820080085, 0x258480820200085, 0x2584a0820280085, 0x1342504101a0280086, 0x1382384201c01c0106, 0x1382484201c0240106, 0x2704b0840380105, 0x130220430180100186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x11c2304400e0180206, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206, 0x11c2304500e0180286, 0x130248450180240286, 0x1382384601c01c0306, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705, 0x13c2684c01e0340606, 0x148288500040040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1602985001000c0006, 0x1642985001200c0006, 0x15c2a05000e0100006, 0x1682a0500140100006, 0x1682c8500140240006, 0x2d8520a20080085, 0x2d8580a20200085, 0x2d85a0a20280085, 0x1742d05101a0280086, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x2f05b0a40380105, 0x1702a0530180100186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x15c2b05400e0180206, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x1702c8550180240286, 0x1782b85601c01c0306, 0x2d8580ac0200305, 0x2d85a0ac0280305, 0x2f05b0ac0380305, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x17c2e85a01e0340506, 0x2f85e0b603c0705, 0x17c2e85c01e0340606, 0x188308600040040006, 0x1a0308600100040006, 0x1a8308600140040006, 0x19c3106000e0080006, 0x1a4310600120080006, 0x1a03186001000c0006, 0x19c3206000e0100006, 0x1a8320600140100006, 0x1a8348600140240006, 0x1943106100a0080086, 0x358620c20080085, 0x1a0328610100140086, 0x358680c20200085, 0x3586a0c20280085, 0x1b43506101a0280086, 0x19c3286200e0140106, 0x1a4328620120140106, 0x1b83386201c01c0106, 0x1b83486201c0240106, 0x3706b0c40380105, 0x1b0320630180100186, 0x1a0330630100180186, 0x1b83306301c0180186, 0x1b0340630180200186]
private def coreWords_8 : List Nat := [0x1b0348630180240186, 0x1b83486301c0240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x1b0340650180200286, 0x1b0348650180240286, 0x1b43606501a0300286, 0x1b83386601c01c0306, 0x358680cc0200305, 0x3586a0cc0280305, 0x3706b0cc0380305, 0x1bc3686701e0340386, 0x1bc3706701e0380386, 0x3786b0d003c0405, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x3786b0d403c0505, 0x1bc3686a01e0340506, 0x3786e0d603c0705, 0x1bc3686c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86, 0xbc1702703e0780b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1602903e0700c86, 0xbc1682a03e0740d06, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06]
private def coreWords_9 : List Nat := [0xec1d0360360680b06, 0xf81d83603c06c0b06, 0xfc1e83703e0740b86, 0xfc1d83803e06c0c06, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1e83a03e0740d06, 0xfc1e83c03e0740e06, 0x108208400240440806, 0x120208400300440806, 0x128208400340440806, 0x11c2104002e0480806, 0x1102184002804c0806, 0x11c2204002e0500806, 0x128220400340500806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x1342504103a0680886, 0x11c2284202e0540906, 0x1382384203c05c0906, 0x1382484203c0640906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x1382304303c0580986, 0x130240430380600986, 0x130248430380640986, 0x11c2304402e0580a06, 0x128230440340580a06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x11c2304502e0580a86, 0x120230450300580a86, 0x1342384503a05c0a86, 0x130240450380600a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x12c250460360680b06, 0x1382584603c06c0b06, 0x13c2684703e0740b86, 0x13c2504903e0680c86, 0x13c2604903e0700c86, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x16c290510360480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886, 0x16c2d0510360680886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86, 0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x17c2e05803e0700c06, 0x17c2e85c03e0740e06, 0x1e0388700300440806, 0x1dc3907002e0480806, 0x1e4390700320480806, 0x1e03987003004c0806, 0x1dc3a07002e0500806, 0x1d43907102a0480886, 0x1f43a87103a0540886, 0x1f43d07103a0680886, 0x1f83c87203c0640906, 0x1f83d87203c06c0906, 0x1d83a07302c0500986, 0x1f03c0730380600986, 0x1f03c8730380640986, 0x1e83b0740340580a06, 0x1f43b87403a05c0a06, 0x1f43d07403a0680a06, 0x1dc3b07502e0580a86, 0x1f43b87503a05c0a86, 0x1f43e07503a0700a86, 0x1fc3e87703e0740b86, 0x1fc3f07703e0780b86, 0x1fc3f07903e0780c86, 0x1fc3e87a03e0740d06, 0x1fc3e87c03e0740e06, 0xc8188300440841006, 0xe0188300500841006, 0xe8188300540841006, 0xdc1903004e0881006, 0xe4190300520881006, 0xd01983004808c1006, 0xe01983005008c1006, 0xe41983005208c1006]
private def coreWords_10 : List Nat := [0xdc1a03004e0901006, 0xe81a0300540901006, 0xe81c8300540a41006, 0xd41903104a0881086, 0xec190310560881086, 0xe01a8310500941086, 0xf41a83105a0941086, 0xec1c0310560a01086, 0xec1d0310560a81086, 0xf41d03105a0a81086, 0xdc1a83204e0941106, 0xe41a8320520941106, 0xf81b83205c09c1106, 0xf81c83205c0a41106, 0xd81a03304c0901186, 0xf01a0330580901186, 0xe01b0330500981186, 0xf81b03305c0981186, 0xf01c0330580a01186, 0xf01c8330580a41186, 0xf81c83305c0a41186, 0xdc1b03404e0981206, 0xe81b0340540981206, 0xf41b83405a09c1206, 0xf41d03405a0a81206, 0xf41e03405a0b01206, 0xdc1b03504e0981286, 0xe01b0350500981286, 0xf41b83505a09c1286, 0xf01c0350580a01286, 0xf01c8350580a41286, 0xf41e03505a0b01286, 0xf81b83605c09c1306, 0xec1c0360560a01306, 0xec1d0360560a81306, 0xf81d83605c0ac1306, 0xfc1e83705e0b41386, 0xfc1d83805e0ac1406, 0xfc1e03805e0b01406, 0xfc1d03905e0a81486, 0xfc1e03905e0b01486, 0xfc1e83a05e0b41506, 0xfc1e83c05e0b41606, 0x108208400440841006, 0x120208400500841006, 0x128208400540841006, 0x11c2104004e0881006, 0x124210400520881006, 0x1102184004808c1006, 0x1242184005208c1006, 0x11c2204004e0901006, 0x128220400540901006, 0x128248400540a41006, 0x1142104104a0881086, 0x12c210410560881086, 0x120228410500941086, 0x1342284105a0941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1342504105a0a81086, 0x11c2284204e0941106, 0x124228420520941106, 0x1382384205c09c1106, 0x1382484205c0a41106, 0x1382584205c0ac1106, 0x1182204304c0901186, 0x130220430580901186, 0x120230430500981186, 0x1382304305c0981186, 0x130240430580a01186, 0x130248430580a41186, 0x11c2304404e0981206, 0x128230440540981206, 0x1342384405a09c1206, 0x1342504405a0a81206, 0x1342604405a0b01206, 0x120230450500981286, 0x130240450580a01286, 0x130248450580a41286, 0x1342604505a0b01286, 0x1382384605c09c1306, 0x12c240460560a01306, 0x12c250460560a81306, 0x13c2504905e0a81486, 0x13c2684a05e0b41506, 0x13c2684c05e0b41606, 0x188308600440841006, 0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1a4310600520881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1b43286105a0941086, 0x1ac340610560a01086, 0x1ac350610560a81086, 0x1b43506105a0a81086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1983206304c0901186, 0x1b0320630580901186, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0340630580a01186, 0x1b0348630580a41186, 0x1b83486305c0a41186, 0x19c3306404e0981206, 0x1a8330640540981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x19c3306504e0981286]
private def coreWords_11 : List Nat := [0x1a0330650500981286, 0x1b43386505a09c1286, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1bc3686705e0b41386, 0x1bc3706705e0b81386, 0x1bc3586805e0ac1406, 0x1bc3606805e0b01406, 0x1bc3506905e0a81486, 0x1bc3606905e0b01486, 0x1bc3706905e0b81486, 0x1bc3686a05e0b41506, 0x1bc3686c05e0b41606, 0x1e03987005008c1006, 0x1e43987005208c1006, 0x1dc3a07004e0901006, 0x1e83c8700540a41006, 0x1d43907104a0881086, 0x1e03a8710500941086, 0x1ec3c0710560a01086, 0x1dc3a87204e0941106, 0x1d83a07304c0901186, 0x1e03b0730500981186, 0x1f03c0730580a01186, 0x1dc3b07404e0981206, 0x1e03b0750500981286, 0x1f83b87605c09c1306, 0x1ec3c0760560a01306, 0x1fc3f07705e0b81386, 0x1fc3d87805e0ac1406, 0x1fc3e07805e0b01406, 0x148288500640c41806, 0x160288500700c41806, 0x168288500740c41806, 0x15c2905006e0c81806, 0x164290500720c81806, 0x150298500680cc1806, 0x164298500720cc1806, 0x15c2a05006e0d01806, 0x1682a0500740d01806, 0x1682c8500740e41806, 0x1542905106a0c81886, 0x16c290510760c81886, 0x1602a8510700d41886, 0x1742a85107a0d41886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x1742d05107a0e81886, 0x15c2a85206e0d41906, 0x1642a8520720d41906, 0x1782b85207c0dc1906, 0x1782c85207c0e41906, 0x1582a05306c0d01986, 0x1702a0530780d01986, 0x1602b0530700d81986, 0x1702c0530780e01986, 0x1702c8530780e41986, 0x1782c85307c0e41986, 0x15c2b05406e0d81a06, 0x1682b0540740d81a06, 0x1742b85407a0dc1a06, 0x1742d05407a0e81a06, 0x1742e05407a0f01a06, 0x15c2b05506e0d81a86, 0x1602b0550700d81a86, 0x1702c0550780e01a86, 0x1742e05507a0f01a86, 0x17c2e85707e0f41b86, 0x17c2e05807e0f01c06, 0x17c2e85c07e0f41e06, 0x188308600640c41806, 0x1a0308600700c41806, 0x1a8308600740c41806, 0x19c3106006e0c81806, 0x1a4310600720c81806, 0x190318600680cc1806, 0x1a0318600700cc1806, 0x1a4318600720cc1806, 0x19c3206006e0d01806, 0x1a8320600740d01806, 0x1a8348600740e41806, 0x1943106106a0c81886, 0x1a0328610700d41886, 0x1b43286107a0d41886, 0x1ac340610760e01886, 0x1ac350610760e81886, 0x1b43506107a0e81886, 0x19c3286206e0d41906, 0x1a4328620720d41906, 0x1b83386207c0dc1906, 0x1b83486207c0e41906, 0x1983206306c0d01986, 0x1b0320630780d01986, 0x1a0330630700d81986, 0x1b83306307c0d81986, 0x1b0340630780e01986, 0x1b0348630780e41986, 0x19c3306406e0d81a06, 0x1a8330640740d81a06, 0x1b43386407a0dc1a06, 0x1b43506407a0e81a06, 0x1b43606407a0f01a06, 0x19c3306506e0d81a86, 0x1a0330650700d81a86, 0x1b43386507a0dc1a86, 0x1b0340650780e01a86, 0x1b0348650780e41a86, 0x1b43606507a0f01a86, 0x1b83386607c0dc1b06, 0x1bc3606907e0f01c86, 0x1bc3686c07e0f41e06, 0x148288500841042006, 0x168288500941042006, 0x16c2c0510961202086, 0x16c2d0510961282086, 0x1782c85209c1242106, 0x1582a05308c1102186, 0x1742b85409a11c2206]
private def coreWords_12 : List Nat := [0x1ec3c0710961202086, 0x1ec3d0710961282086, 0x1e03b0750901182286, 0x1f03c0750981202286, 0x1e4390700d21883006, 0x1e0398700d018c3006, 0x1e83c8700d41a43006, 0x1d4390710ca1883086, 0x1e03a8710d01943086, 0x1f43a8710da1943086, 0x1e43a8720d21943106, 0x1f83c8720dc1a43106, 0x1f83c8730dc1a43186, 0x1f03c0750d81a03286, 0x1f03c8750d81a43286, 0x1fc3e0780de1b03406, 0x1fc3f0790de1b83486, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa4100190200240006, 0xa81001a0200280006, 0x88108120220080086, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0x158210360440085, 0xb41081d0220340086, 0x94110150240140106, 0x9c1101702401c0106, 0xa4110190240240106, 0x158220360480105, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0x9c1281702a01c0286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0x158260360580305, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0x158280360600405, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0x1582a0360680505, 0xb41501d0340340506, 0xbc1501f03403c0506, 0x1702b03c06c0705, 0x1782b03e06c0785, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xdc1801702001c0006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0x1d8310360440085, 0xf41881d0220340086, 0xdc1901702401c0106, 0xe4190190240240106, 0x1d8320360480105, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0x1d8360360580305, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x1d8380360600405, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486]
private def coreWords_13 : List Nat := [0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x1d83a0360680505, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0x1f03b03c06c0705, 0x1f83b03e06c0785, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x108200120200080006, 0x10c2001302000c0006, 0x11c2001702001c0006, 0x1282001a0200280006, 0x108208120220080086, 0x120208180220200086, 0x258410360440085, 0x1342081d0220340086, 0x11c2101702401c0106, 0x124210190240240106, 0x258420360480105, 0x1382101e0240380106, 0x110218140260100186, 0x118218160260180186, 0x1302181c0260300186, 0x1382181e0260380186, 0x11c2201702801c0206, 0x1282201a0280280206, 0x1302201c0280300206, 0x1342201d0280340206, 0x11c2281702a01c0286, 0x1302281c02a0300286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x258460360580305, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x258480360600405, 0x1302401c0300300406, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x2584a0360680505, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x2704b03c06c0705, 0x2784b03e06c0785, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2701f03c03c0706, 0x144280110200040006, 0x148280120200080006, 0x14c2801302000c0006, 0x164280190200240006, 0x148288120220080086, 0x160288180220200086, 0x2d8510360440085, 0x1742881d0220340086, 0x15c2901702401c0106, 0x164290190240240106, 0x2d8520360480105, 0x1782901e0240380106, 0x158298160260180186, 0x160298180260200186, 0x164298190260240186, 0x1702981c0260300186, 0x1782981e0260380186, 0x1582a0160280180206, 0x15c2a01702801c0206, 0x1682a01a0280280206, 0x1702a01c0280300206, 0x1742a01d0280340206, 0x1702a81c02a0300286, 0x15c2b01702c01c0306, 0x1602b01802c0200306, 0x1682b01a02c0280306, 0x2d8560360580305, 0x1782b01e02c0380306, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x17c2b81f02e03c0386, 0x2d8580360600405, 0x1702c01c0300300406, 0x17c2c01f03003c0406, 0x1682c81a0320280486, 0x1702c81c0320300486, 0x1782c81e0320380486, 0x2d85a0360680505, 0x1742d01d0340340506, 0x17c2d01f03403c0506, 0x2f05b03c06c0705, 0x2f85b03e06c0785, 0x1742e01d0380340606, 0x17c2e01f03803c0606, 0x17c2f01f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xcc1802304000c0006, 0xd0180240400100006, 0xdc1802704001c0006, 0xe0180280400200006, 0xe4180290400240006, 0xe81802a0400280006, 0xc8188220420080086, 0xd4188250420140086, 0xe0188280420200086, 0xe81882a0420280086, 0x1d8310560840085, 0xf41882d0420340086, 0xdc1902704401c0106, 0xe4190290440240106, 0x1d8320560880105, 0xf81902e0440380106, 0xd0198240460100186]
private def coreWords_14 : List Nat := [0xd8198260460180186, 0xe0198280460200186, 0xe4198290460240186, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe81a02a0480280206, 0xf01a02c0480300206, 0xd81a82604a0180286, 0xdc1a82704a01c0286, 0xe41a82904a0240286, 0xf41a82d04a0340286, 0xdc1b02704c01c0306, 0xe01b02804c0200306, 0xe81b02a04c0280306, 0x1d8360560980305, 0xf81b02e04c0380306, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xfc1b82f04e03c0386, 0x1d8380560a00405, 0xf01c02c0500300406, 0xfc1c02f05003c0406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0xfc1c82f05203c0486, 0x1d83a0560a80505, 0xf41d02d0540340506, 0xfc1d02f05403c0506, 0x1f03b05c0ac0705, 0x1f83b05e0ac0785, 0xf41e02d0580340606, 0xfc1e02f05803c0606, 0xfc1e82f05a03c0686, 0xfc1f02f05c03c0706, 0x104200210400040006, 0x11c2002704001c0006, 0x120200280400200006, 0x124200290400240006, 0x1282002a0400280006, 0x108208220420080086, 0x120208280420200086, 0x1282082a0420280086, 0x258410560840085, 0x1342082d0420340086, 0x11c2102704401c0106, 0x258420560880105, 0x1382102e0440380106, 0x110218240460100186, 0x118218260460180186, 0x1302182c0460300186, 0x1382182e0460380186, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1342202d0480340206, 0x1182282604a0180286, 0x1242282904a0240286, 0x1302282c04a0300286, 0x11c2302704c01c0306, 0x1282302a04c0280306, 0x258460560980305, 0x1382302e04c0380306, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x258480560a00405, 0x1302402c0500300406, 0x13c2402f05003c0406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x2584a0560a80505, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x2704b05c0ac0705, 0x2784b05e0ac0785, 0x1342602d0580340606, 0x13c2602f05803c0606, 0x13c2682f05a03c0686, 0x13c2702f05c03c0706, 0x184300210400040006, 0x188300220400080006, 0x190300240400100006, 0x19c3002704001c0006, 0x1a0300280400200006, 0x1a4300290400240006, 0x1a83002a0400280006, 0x188308220420080086, 0x194308250420140086, 0x1a0308280420200086, 0x1a83082a0420280086, 0x358610560840085, 0x1b43082d0420340086, 0x19c3102704401c0106, 0x1a4310290440240106, 0x358620560880105, 0x1b83102e0440380106, 0x1a0318280460200186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x19c3202704801c0206, 0x1a83202a0480280206, 0x1b03202c0480300206, 0x1b43202d0480340206, 0x1983282604a0180286, 0x19c3282704a01c0286, 0x1a03282804a0200286, 0x1a43282904a0240286, 0x1b03282c04a0300286, 0x1b43282d04a0340286, 0x19c3302704c01c0306, 0x1a03302804c0200306, 0x1a83302a04c0280306, 0x1b83302e04c0380306, 0x1b43382d04e0340386, 0x1b83382e04e0380386, 0x1bc3382f04e03c0386]
private def coreWords_15 : List Nat := [0x358680560a00405, 0x1b03402c0500300406, 0x1bc3402f05003c0406, 0x1a83482a0520280486, 0x1b03482c0520300486, 0x1b83482e0520380486, 0x1bc3482f05203c0486, 0x3586a0560a80505, 0x1b43502d0540340506, 0x1bc3502f05403c0506, 0x3706b05c0ac0705, 0x3786b05e0ac0785, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x1bc3682f05a03c0686, 0x1bc3702f05c03c0706, 0x144280310600040006, 0x148280320600080006, 0x148288320620080086, 0x160288380620200086, 0x1682883a0620280086, 0x2d8510760c40085, 0x1742883d0620340086, 0x15c2903706401c0106, 0x2d8520760c80105, 0x1782903e0640380106, 0x150298340660100186, 0x158298360660180186, 0x160298380660200186, 0x1702983c0660300186, 0x1782983e0660380186, 0x15c2a03706801c0206, 0x1682a03a0680280206, 0x1702a03c0680300206, 0x1742a03d0680340206, 0x15c2a83706a01c0286, 0x15c2b03706c01c0306, 0x1602b03806c0200306, 0x1682b03a06c0280306, 0x2d8560760d80305, 0x1782b03e06c0380306, 0x1742b83d06e0340386, 0x1782b83e06e0380386, 0x17c2b83f06e03c0386, 0x2d8580760e00405, 0x1702c03c0700300406, 0x17c2c03f07003c0406, 0x1682c83a0720280486, 0x1702c83c0720300486, 0x1782c83e0720380486, 0x2d85a0760e80505, 0x1742d03d0740340506, 0x17c2d03f07403c0506, 0x2f05b07c0ec0705, 0x2f85b07e0ec0785, 0x1742e03d0780340606, 0x17c2e03f07803c0606, 0x188300320600080006, 0x18c3003306000c0006, 0x1a0300380600200006, 0x188308320620080086, 0x1a0308380620200086, 0x1a83083a0620280086, 0x358610760c40085, 0x1b43083d0620340086, 0x19c3103706401c0106, 0x1a4310390640240106, 0x358620760c80105, 0x1b83103e0640380106, 0x1b03183c0660300186, 0x1b83183e0660380186, 0x1a83203a0680280206, 0x1b03203c0680300206, 0x1a43283906a0240286, 0x1b03283c06a0300286, 0x1a83303a06c0280306, 0x1b43383d06e0340386, 0x1b83383e06e0380386, 0x358680760e00405, 0x1b03403c0700300406, 0x1bc3403f07003c0406, 0x1a83483a0720280486, 0x1b03483c0720300486, 0x1b83483e0720380486, 0x1bc3483f07203c0486, 0x3586a0760e80505, 0x1b43503d0740340506, 0x1bc3503f07403c0506, 0x3706b07c0ec0705, 0x3786b07e0ec0785, 0x1b43603d0780340606, 0x1bc3603f07803c0606, 0x1bc3683f07a03c0686, 0x1bc3703f07c03c0706, 0x160288480820200086, 0x1742884d0820340086, 0x15c2904708401c0106, 0x2d8520961080105, 0x1702984c0860300186, 0x15c2b04708c01c0306, 0x1682b04a08c0280306, 0x2d8560961180305, 0x1742b84d08e0340386, 0x1782b84e08e0380386, 0x2d8580961200405, 0x1702c04c0900300406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x2d85a0961280505, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x2f05b09c12c0705, 0x1742e04d0980340606, 0x17c2e04f09803c0606, 0xc4180210400440806, 0xc8180220400480806, 0xcc1802304004c0806, 0xd0180240400500806, 0xdc1802704005c0806]
private def coreWords_16 : List Nat := [0xe0180280400600806, 0xe4180290400640806, 0xe81802a0400680806, 0xc8188220420480886, 0xd4188250420540886, 0xe0188280420600886, 0xe81882a0420680886, 0xf41882d0420740886, 0xd4190250440540906, 0xdc1902704405c0906, 0xe4190290440640906, 0xd0198240460500986, 0xd8198260460580986, 0xe0198280460600986, 0xe4198290460640986, 0xf01982c0460700986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe81a02a0480680a06, 0xf01a02c0480700a06, 0xf41a02d0480740a06, 0xd81a82604a0580a86, 0xdc1a82704a05c0a86, 0xe01a82804a0600a86, 0xe41a82904a0640a86, 0xf01a82c04a0700a86, 0xf41a82d04a0740a86, 0xdc1b02704c05c0b06, 0xe01b02804c0600b06, 0xe81b02a04c0680b06, 0xf81b02e04c0780b06, 0xf41b82d04e0740b86, 0xf01c02c0500700c06, 0xe81c82a0520680c86, 0xf01c82c0520700c86, 0xf81c82e0520780c86, 0xf41d02d0540740d06, 0xf41e02d0580740e06, 0x104200210400440806, 0x108200220400480806, 0x110200240400500806, 0x11c2002704005c0806, 0x120200280400600806, 0x1282002a0400680806, 0x108208220420480886, 0x114208250420540886, 0x120208280420600886, 0x1282082a0420680886, 0x1342082d0420740886, 0x114210250440540906, 0x11c2102704405c0906, 0x124210290440640906, 0x110218240460500986, 0x118218260460580986, 0x120218280460600986, 0x124218290460640986, 0x1302182c0460700986, 0x118220260480580a06, 0x11c2202704805c0a06, 0x1282202a0480680a06, 0x1302202c0480700a06, 0x1342202d0480740a06, 0x1182282604a0580a86, 0x11c2282704a05c0a86, 0x1202282804a0600a86, 0x1242282904a0640a86, 0x1302282c04a0700a86, 0x1342282d04a0740a86, 0x1202302804c0600b06, 0x1282302a04c0680b06, 0x1342382d04e0740b86, 0x12c2402b05006c0c06, 0x1302402c0500700c06, 0x1282482a0520680c86, 0x1302482c0520700c86, 0x1e83802a0400680806, 0x1c8388220420480886, 0x1f43882d0420740886, 0x1d4390250440540906, 0x1d8398260460580986, 0x1e0398280460600986, 0x1d83a0260480580a06, 0x1dc3a02704805c0a06, 0x1e83a02a0480680a06, 0x1f03a02c0480700a06, 0x1f43a02d0480740a06, 0x1d83a82604a0580a86, 0x1dc3a82704a05c0a86, 0x1e03a82804a0600a86, 0x1f03a82c04a0700a86, 0x1e83b02a04c0680b06, 0x1f83b02e04c0780b06, 0x1f83c82e0520780c86, 0x1fc3e82f05a07c0e86, 0x144280310600440806, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806, 0x15c2803706005c0806, 0x160280380600600806, 0x1682803a0600680806, 0x148288320620480886, 0x154288350620540886, 0x160288380620600886, 0x1742883d0620740886, 0x154290350640540906, 0x15c2903706405c0906, 0x164290390640640906, 0x1782903e0640780906, 0x150298340660500986, 0x158298360660580986, 0x160298380660600986, 0x164298390660640986, 0x1702983c0660700986, 0x1582a0360680580a06, 0x15c2a03706805c0a06, 0x1682a03a0680680a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86]
private def coreWords_17 : List Nat := [0x15c2a83706a05c0a86, 0x1602a83806a0600a86, 0x1642a83906a0640a86, 0x1702a83c06a0700a86, 0x1742a83d06a0740a86, 0x1682b03a06c0680b06, 0x1742b83d06e0740b86, 0x1702c03c0700700c06, 0x1682c83a0720680c86, 0x1742d03d0740740d06, 0x1702984c0860700986, 0x1682a04a0880680a06, 0x1742a04d0880740a06, 0x1602a84808a0600a86, 0x1682c84a0920680c86, 0x1c8388420820480886, 0x1f43884d0820740886, 0x1e83a04a0880680a06, 0x184300310600841006, 0x188300320600881006, 0x18c3003306008c1006, 0x190300340600901006, 0x19c3003706009c1006, 0x1a0300380600a01006, 0x1a4300390600a41006, 0x1a83003a0600a81006, 0x188308320620881086, 0x194308350620941086, 0x1a83083a0620a81086, 0x1b43083d0620b41086, 0x194310350640941106, 0x19c3103706409c1106, 0x1a4310390640a41106, 0x190318340660901186, 0x198318360660981186, 0x1a4318390660a41186, 0x1b03183c0660b01186, 0x198320360680981206, 0x19c3203706809c1206, 0x1a83203a0680a81206, 0x1b03203c0680b01206, 0x1b43203d0680b41206, 0x1983283606a0981286, 0x19c3283706a09c1286, 0x1a03283806a0a01286, 0x1a43283906a0a41286, 0x1b03283c06a0b01286, 0x1b43283d06a0b41286, 0x19c3303706c09c1306, 0x1a03303806c0a01306, 0x1a83303a06c0a81306, 0x1b43383d06e0b41386, 0x1b83383e06e0b81386, 0x1b03403c0700b01406, 0x1a83483a0720a81486, 0x1b43503d0740b41506, 0x1c8388420820881086, 0x1f83904e0840b81106, 0x1ec3b04b08c0ac1306, 0x1ec3c04b0900ac1406, 0x1e0380680c00a01006, 0x1d4388650c20941086, 0x1d4390650c40941106, 0x1dc3a8670ca09c1286, 0x1e03a8680ca0a01286, 0x1e43a8690ca0a41286, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x760ac0d83, 0x3c0580700604, 0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x400400400004, 0x410420440084, 0x420440480104, 0x4304604c0184, 0x440480500204, 0x4504a0540284, 0x4604c0580304, 0x4704e05c0384, 0x480500600404, 0x490520640484, 0x4a0540680504, 0x960ac0d83, 0x4c0580700604, 0x4d05a0740684, 0x4e05c0780704, 0x4f05e07c0784, 0x500600400004, 0x510620440084, 0x520640480104, 0x5306604c0184, 0x540680500204, 0x5506a0540284, 0x5606c0580304, 0x5706e05c0384, 0x580700600404, 0x590720640484, 0x5a0740680504, 0xb60ec0d83, 0x5c0780700604, 0x5d07a0740684, 0x5e07c0780704, 0x5f07e07c0784, 0x500800400004, 0x510820440084, 0x520840480104, 0x5308604c0184, 0x540880500204, 0x5508a0540284]
private def coreWords_18 : List Nat := [0x5608c0580304, 0x5708e05c0384, 0x580900600404, 0x590920640484, 0x5a0940680504, 0xb612c0d83, 0x5c0980700604, 0x5d09a0740684, 0x5e09c0780704, 0x5f09e07c0784, 0x600600800004, 0x610620840084, 0x620640880104, 0x6306608c0184, 0x640680900204, 0x6506a0940284, 0x6606c0980304, 0x6706e09c0384, 0x680700a00404, 0x690720a40484, 0x6a0740a80504, 0xd60ec1583, 0x6c0780b00604, 0x6d07a0b40684, 0x6e07c0b80704, 0x6f07e0bc0784, 0x700800800804, 0x710820840884, 0x720840880904, 0x7308608c0984, 0x740880900a04, 0x7508a0940a84, 0x7708e09c0b84, 0x780900a00c04, 0x790920a40c84, 0x7a0940a80d04, 0x7c0980b00e04, 0x7d09a0b40e84, 0x1e0380680c01001c02003004004000b, 0x1c0340600a01201802804006008008b, 0x3e0f82, 0x10007c0783, 0x3f03e4003, 0x10103a0f03, 0x809020780704, 0x8083d03a4084, 0x1030360e83, 0x819040740684, 0x8183b0364104, 0x1050320e03, 0x3a0682, 0x1be0380683, 0x1d0366f83, 0xdf9c00380684, 0xdf81d0367004, 0x3820642, 0x1c13840603, 0x1c33880603, 0x1c502a0483, 0xe29c60280484, 0xe28150267184, 0xe39c80280484, 0xe38150267204, 0x1c901a0283, 0xe49ca0180284, 0xe480d0167284, 0xe59cc0180284, 0xe580d0167304, 0x1cd0120103, 0xe69ce0100104, 0xe680900a7384, 0x1cf00e0083, 0xe79d000c0084, 0xe78070067404, 0xe89d20100104, 0xe880900a7484, 0xe99d400c0084, 0xe98070067504, 0x1d507a0e83, 0xea9d60780e84, 0xea83d0767584, 0xeb9d80780e84, 0xeb83d0767604, 0x1d90720d83, 0xec9da0700d84, 0xec83906e7684, 0xed9dc0700d84, 0xed83906e7704, 0x1dd06a0c83, 0xee9de0680c84, 0xee8350667784, 0xef9e00680c84, 0xef8350667804, 0x1e105a0a83, 0xf09e20580a84, 0xf19e40580a84, 0x1e50520903, 0xf29e60500904, 0x1e704e0883, 0x3e0402, 0x27c03c0403, 0x1f0229f03, 0x27d03a0083, 0x13ea7e0380084, 0x13e81d0069f84, 0x27f0360183, 0x13fa800340184, 0x13f81b00ea004, 0x28102a0303, 0x140a820280304, 0x14081501aa084, 0x2830260283, 0x141a840240284, 0x141813016a104, 0x142a8603c0404, 0x14281f022a184, 0x28701e0003, 0x143a8801c0004, 0x14380f002a204, 0x144a8a0280304]
private def coreWords_19 : List Nat := [0x14481501aa284, 0x145a8c0240284, 0x145813016a304, 0x146a8e0340184, 0x14681b00ea384, 0x147a900380084, 0x14781d006a404, 0x148a9201c0004, 0x14880f002a484, 0x29307e0c03, 0x149a9407c0c04, 0x14983f062a504, 0x29507a0883, 0x14aa960780884, 0x14a83d046a584, 0x2970760983, 0x14ba980740984, 0x14b83b04ea604, 0x29906a0b03, 0x14ca9a0680b04, 0x14c83505aa684, 0x29b0660a83, 0x14da9c0640a84, 0x14d833056a704, 0x14ea9e07c0c04, 0x14e83f062a784, 0x29f05e0803, 0x14faa005c0804, 0x14f82f042a804, 0x150aa20680b04, 0x15083505aa884, 0x151aa40640a84, 0x151833056a904, 0x152aa60740984, 0x15283b04ea984, 0x153aa80780884, 0x15383d046aa04, 0x154aaa05c0804, 0x15482f042aa84, 0x2ab0be1403, 0x155aac0bc1404, 0x15585f0a2ab04, 0x2ad0ba1083, 0x156aae0b81084, 0x2af0b61183, 0x157ab00b41184, 0x15885509aac84, 0x159853096ad04, 0x15aab60bc1404, 0x2b709e1003, 0x15b84f082ae04, 0x15c85509aae84, 0x15d853096af04, 0x15eabe0b41184, 0x15fac00b81084, 0x16084f082b084, 0x2c30fe1c03, 0x161ac40fc1c04, 0x2c50fa1883, 0x3e0402, 0x33a03c0403, 0x1f022ce83, 0x33b03a0183, 0x19db3c0380184, 0x33d0360083, 0x19eb3e0340084, 0x19e81b006cf84, 0x67e0642, 0x33f6800603, 0x3416840603, 0x34302a0283, 0x1a1b440280284, 0x1a1815016d104, 0x3450260303, 0x1a2b460240304, 0x1a3b4803c0404, 0x1a381f022d204, 0x34901e0003, 0x1a480f002d284, 0x1a5b4c0240304, 0x1a6b4e0280284, 0x1a6815016d384, 0x34f0120103, 0x1a7b500100104, 0x1a780900ad404, 0x1a8b520380184, 0x1a9b540100104, 0x1a980900ad504, 0x1aa81b006d584, 0x1ab80f002d604, 0x35907e0c03, 0x1acb5a07c0c04, 0x1ac83f062d684, 0x35b07a0983, 0x3e0382, 0x43803c0383, 0x21cc3a0380684, 0x21c81d0370e84, 0x21dc3c0380684, 0x21d81d0370f04, 0x21ec3e0300104, 0x43f8800203, 0x44102a0303, 0x220c420280304, 0x22081501b1084, 0x2218130171104, 0x4450220003, 0x222c460200004, 0x223c4803c0384, 0x224c4a0280304, 0x2258130171304, 0x44d89c0203, 0x2278070071404, 0x228c520300104, 0x2298070071504, 0x22ac560200004, 0x45707e0b83, 0x53603c0383, 0x1f01f4d83, 0x5370320203]
private def coreWords_20 : List Nat := [0x29bd380300204, 0x29b8190134e04, 0x539a740103, 0x53b02a0283, 0x29dd3c0280284, 0x29d8150174f04, 0x53d0260303, 0x29ed3e0240304, 0x29e81301b4f84, 0x53f0220003, 0x29f8110035004, 0x2a0d4203c0384, 0x2a081f01f5084, 0x2a1d440240304, 0x2a181301b5104, 0x2a2d460280284, 0x2a28150175184, 0x2a3d480300204, 0x2a38190135204, 0x549a940103, 0x2a58110035304, 0x54d07e0b83, 0x2a6d4e07c0b84, 0x2a683f05f5384, 0x54f0720a03, 0x2a7d500700a04, 0x55106e0903, 0x2a8d5206c0904, 0x2a883704b5484, 0x55306a0a83, 0x2a9d540680a84, 0x2aad560640b04, 0x5570620803, 0x2ab8310435604, 0x2ac83f05f5684, 0x2add5c0640b04, 0x2aed5e0680a84, 0x2afd600700a04, 0x2b083704b5884, 0x2b18310435904, 0x5650be1383, 0x2b2d660bc1384, 0x5670b21203, 0x2b3d680b01204, 0x2b4d6a0ac1104, 0x56b0aa1283, 0x3e0002, 0x5f403c0003, 0x1f0037d03, 0x5f503a0183, 0x2fadf60380184, 0x2fa81d00f7d84, 0x5f70360083, 0x2fb81b0077e04, 0x5f90320103, 0x2fcdfa0300104, 0x5fbbf80203, 0x5fd0220383, 0x2fedfe0200384, 0x2fe81101f7f84, 0x2ffe000200384, 0x2ff81101f8004, 0x601c040203, 0x301e040380184, 0x30181d00f8104, 0x302e060300104, 0x30381b0078204, 0x304e0a03c0004, 0x30481f0038284, 0x60b07e0803, 0x305e0c07c0804, 0x30583f0438304, 0x60d07a0983, 0x306e0e0780984, 0x60f0760883, 0x30783b0478404, 0x6110720903, 0x6b203c0003, 0x1f003ac83, 0x6b303a0083, 0x359eb40380084, 0x35981d007ad04, 0x6b50360183, 0x35a81b00fad84, 0x6b70320203, 0x35beb80300204, 0x35b819013ae04, 0x6b9d740103, 0x6bb02a0483, 0x35debc0280484, 0x35eebe0280484, 0x6bf0220383, 0x35fec00200384, 0x35f81101fb004, 0x360ec20200384, 0x36081101fb084, 0x6c301a0283, 0x361ec40180284, 0x36180d017b104, 0x362ec60180284, 0x36280d017b184, 0x363ec80300204, 0x363819013b204, 0x36481b00fb284, 0x6cbd980103, 0x366ece0380084, 0x36681d007b384, 0x367ed003c0004, 0x36781f003b404, 0x6d107e0803, 0x368ed207c0804, 0x36883f043b484, 0x6d307a0883, 0x369ed40780884, 0x36983d047b504, 0x36aed60740984, 0x36a83b04fb584, 0x6d70720a03, 0x36bed80700a04, 0x36b839053b604]
private def coreWords_21 : List Nat := [0x36ceda06c0904, 0x36c83704bb684, 0x6db06a0c83, 0x36dedc0680c84, 0x36eede0680c84, 0x6df0620b83, 0x36f83105fb804, 0x37083105fb884, 0x371ee40580a84, 0x372ee60580a84, 0x373ee80700a04, 0x374eea0740984, 0x37583704bbb04, 0x37683d047bb84, 0x37783f043bc04, 0x6f10be1003]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 87626240 0 ps82 [(11, false)] 2536 c82_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 87626240 0 ps82 [(11, false)] 2536 c82_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x35c648370421205000, 0x9a1142403a0700a0601e, 0x1b81d0500804179, 0x1ae3241b84803c010617a, 0x6c8d706e1602b042030008817b, 0x980f3981582101e038010817c, 0x2244189603c070517d, 0x430bc1580f01c034040717f, 0x2c8410380304180, 0x6e09c2d04e0900a06181, 0xb41181d0260340186182, 0xb61442081c0240106183, 0xa6e04c0883a0700a06184, 0x5a08c1d01e0340606186, 0x4e0941181e0340386187, 0x1042704a0740b81602a0340389188, 0x278430700a01301e0300488189, 0xb61042303c058098618a, 0x4c0184e098120518b, 0x2085a0940f01d038054068818c, 0x14c1081f0941081d0380540a0918d, 0x4c078560a0108518f, 0x1ba324600500841006190, 0x6769f40e8540901006194, 0x16c238410380105198, 0x23c3785807006051a4, 0x1cc3785608400851a6, 0x35c1b8ca0b41602704a0900a091a8, 0x1381e0380680b80e018028038925f, 0x53b02a01c3264, 0x5d03a0700d01701a0280388265, 0x2f02c03c0700685276, 0x648c506a0946901e0280488278, 0x3c018380640985279, 0x2743e858070060527c, 0x2785c0780e01a01c030050827f, 0x2584703c0504281, 0x2281301e7302b04203c0708284, 0x132210410040040006289, 0x361702b04c0880706294, 0x1d90720843298, 0x2743e8b00600405299, 0x2743e850060040529e, 0x4c048560a010852b8, 0x720d41701c01c01062dc, 0xa6e1602403805002062dd, 0x3586103c07042f7, 0x6c068d21883005310, 0x1cc3883a05c0a053ac, 0x278d81a43182905002000883ad, 0x14c2785002000853b0, 0x16c2e03c0740c01701a02003893b3, 0x1781401e03003804063c7, 0x5e8bb0ba1641c030030040845c, 0x278bc0780c01701c0200388491, 0xea82103c0680a0120200388492, 0x26c3d84c0580305495, 0x2644a81c01c0105496, 0xea9d80780e8449c, 0x1e0340600b80e01402003884a2, 0x1cc3184e09812054a3, 0x5e85d0b21441c03003004084a7, 0x33b0700c01301c020018751e, 0x2f42e8740680505521, 0xea1c41e02e038038652b, 0x8e1702b01e0380106532, 0x54078d81a03185534, 0x2584103c0704539, 0x7d0c20e81c02a03c070753b, 0x10103a0e8353d, 0xf81d0380380685542, 0x1d42e8500700d0180180280409543, 0x5e85d0700d0180180280408545, 0x244388520640485546, 0x3604c078760e01b06547, 0x840f84c0901181d0380540a09548, 0x370b4160270480740a07582, 0x760bc1e0360440680a012020038a594, 0x2744c8b4144280559a, 0xbd0ba0f01d03805c0a80f01a028038b59c, 0x590a00d81802e020038759f, 0xe61a43081e02003065a0, 0x1085a0980e81c01c03403085a1, 0x498730ac0d845a2, 0x3aa0bc1e03a03c0680a012020038a5a3, 0xc91b83480f01c02401075a4, 0x3085a0940e81501e03803085a5, 0x19230c6901e03804865a6, 0x2e8500780e81c03003404085a7, 0x2e83c0740e01802803404085a8, 0xbd0ba0e81c03403405075a9, 0x1741783c0740e01401a02804095aa, 0xae1046d0d819412865ab, 0x17a2743e85305e08c0c014024040a5ac, 0x1702d03c07406855ad, 0x2743e8b807006055ae, 0x16c298b40740d01901a02804895af, 0xea85c0740e01701a02803885b0, 0xb61442701c01c01065b4, 0x7c2604a0580a856d0, 0x2543a8b807006056e2, 0xa61442403a05c0a066e6, 0x761701e03605c0b01402603c0680a012020038e6eb, 0x5370334e036f1, 0x1f43c85408410056f4, 0x17a1742c83c0700d81701c030038a6fc, 0x2f42e83b1381601e03605c0700c012020038d6fd, 0x790f80f01b02e03803876ff, 0x590901181602804c0807700, 0x5e1701e03806c0680a012020038a776, 0x5e89d0fa1742c01a0280408779, 0xb211c2181e03803867ce, 0xf81d80f01c01801067d4, 0x2c03c0700d81701c03003887d5, 0x2744c85408410057d7, 0x74240400700a05807, 0xd51a43180e0180240187808, 0x9d0fa2e85c0980f00687830, 0x1e00c1c03204c0486831, 0x7c0283a0700a05832]
private def patchWords0_1 : List Nat := [0x5561401f03003c0406833, 0x1ba324650500941086834, 0x2f44e87d170150210400340409835, 0xc91b83380f01c01c0107836, 0x17a1742c83b0780d81702c04c0780d012020038e837, 0x4e87d0f21682c0540340508838, 0x2f44e8910ba2d04c0580340509839, 0x2643c8bc078070589d, 0x6f8dd182084489f, 0x1c003806838a3, 0x2f42e82f0780e81c01a02804098a5, 0x1c502a72038ac, 0xba2f01e03a07006868ae, 0x1722743e85906805068bf, 0x761701e0360440680a012020038a8c1, 0xe8168270360680c80d014024038a961, 0x550ec1c0320620ac10879e8, 0x3e87b0fc0780c01402404089e9, 0xa613c6b0d018410869ea, 0x12e1dc6504a05402869eb, 0x1200c6f0dc1a404869ec, 0x1bc3183806409859ed, 0xc90360346e0d203c07079ee, 0x8e1143d0740d012069ef, 0x26c3d85c07807059f0, 0x5e89d0fa1d45c09803404089f1, 0x220141d03805007069f2, 0x1385a0840e81c01c03400889f3, 0x2343684204400859f4, 0xae13c6c0d218c11869f5, 0xb81601e0360680c80d014024038a9f6, 0x2444489603801059f7, 0xd8056780e81c02803c07089f8, 0x27f03601439f9, 0x2743e8b406805059fa, 0x360540981e03800869fb, 0xdd19213c6c0ca0a012879fc, 0x3f86309c1302403806409889fd, 0xdc1881882a0500840700a010008008b9fe, 0x1842e04c0740e01501e03803099ff, 0xee1bc3c0380640986a00, 0x1d83101e0380500800c0080089a01, 0xf21bc3085c0ac0706a02, 0x12c2385c03c0705a03, 0x5e85d0b20ec1e03605c0680a012020038ca04, 0x26c3d84604c0185a05, 0x6e8c907a0d46d05a0a81088a06, 0x1bc3686c01e0380686a07, 0x17a1f42e8590700606a08, 0xbe12c2903204c0806a09, 0xba1542c0300580a81101e030040aa0a, 0x2f41d83c06c0b01502203c0680a012020038da0b, 0x9d11e1f43785d0b22e059054030048ba0c, 0x13e2144404c0901186a0d, 0x2543a8500600405a0e, 0x2f44e85d0aa1601a0180280409a0f, 0xbd0ba1541a0300280407a11]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x480700a00c4195, 0x1e8290a01081802003c0708196, 0x310060780d01401c0207265, 0x1741a87c0e01602804e0940f01802e0480780d01401c031127f, 0x303c0680a01001c02072b4, 0xba1442a01a028020636c, 0x2e03c0740c01701a02003883b3, 0xfa1ac2a04802802063c2, 0xf41881a02802053ce, 0x278540a00f01a03205c0700a012020038c46a, 0x1e01e0340500901001c0308492, 0x7d0be1742a8410e0160280420780780d014024020f4e8, 0x2f84d06a0c40f01c01c03084f3, 0xa213c1d85c0640680a012020038a4fc, 0x15c1401802e0200386516, 0x17a23c3785d0a21601e03205c0680a012020038e53f, 0x2884f0760d42e03003c0680a012020038c543, 0xa21142a01a028020655d, 0x6a0c42e0520880c86594, 0x5d09e0d42a0500780c81702403c0680a01201c020f59b, 0xa01381802e02003865a3, 0x500780e81c03003404075a7, 0x5e85d0b20cc2803c0740b81402003c0680a01202003905a8, 0x8f0de1582a0500780b80e014020038b5a9, 0x278500640c01701202003885aa, 0x3885c0a40680a01201c02085ac, 0x750e41702c05203404875af, 0x5c0a81401e03205c0700a012020038b5b0, 0xaf0ae154278360680507675, 0x5e85d0b21241c02803002086eb, 0x25c3b8ae05c03856fc, 0x4e87d0721682c05403405086fd, 0xfa1c0350500981282101e030048a705, 0xd42801e0340500800e0180209710, 0xe21bc298511781501c0360600680a012020038e76e, 0x2e85109e1601e03205c0680a012020038c771, 0xa61442701a01c0206774, 0xa81381a02e0280386776, 0xa41381902e0240386779, 0x1f43c8340440805835, 0xd4188560a80780e01401c0309837, 0x7a0c41a01a0280206839, 0xb50aa1401e03003804078a5, 0x4f0761582803003c0680a012020038b8c1, 0x1c4278390a00c81801202003898c4, 0x7208c1e01c01c03068c6, 0x1742881a02802058c8, 0x5a0a01381e03a0640680a012020038b8ca, 0x1c41e03205c0900d01401c02098cc, 0x760e41783c0440680a012020038a8ce, 0x288350b81482703a0600b80d012020038c8cf, 0xec1083c03803058d0, 0x26c3d85006004058d1, 0x1d90720bc38d2, 0x3883c0640900d01401c02089e8, 0x570580ac1401701802003889f1, 0x1dc378380640985a00, 0x2543a84e05c0385a0b, 0xb81401e0300380406a0c, 0x1681401a0300280406a0e, 0x8f0de1602b0500300407a0f, 0xfc1e8500841001802e0400780e00e018020da10, 0xbd0ba1641c0340300507a12, 0x2f42e82f070088100180280409a13, 0x17a2643c85d0680506a14, 0x1f42e8350e01602804e0940f01802e0480780d01401c0311a15, 0x2743e8540680505a16, 0x7d0f01682c0500340407a17, 0xb41401d0300340406a18, 0x2e84f0661602a0500780b81402003c0680a0120200390a19, 0x1662bc2f8450540901102003c040aa1a, 0xf61dc3883204c0806a1b, 0x5f09c1201702c0500807a1c, 0xe81582a0520740b80d014024038aa1d, 0x4e8980b0140250480300208a1e, 0x1c41e87c0b81502701c0280389a1f, 0x24c478560a00405a20, 0x7a0e42a0420800d06a21, 0x2b0420f00f01a01c0307a22, 0x2f0540a00780d0140240408a23, 0x1e4378560a80505a24, 0xe61c42a0520740b80d014024038aa25, 0xec1582a0500780b80e014020038aa26, 0x5e85d0722d0270440740b81001a028038ca27, 0x264478560a80505a28, 0x8f12c1582a0500280407a29, 0xec198560a00405a2a, 0x23c378500600405a2b, 0x5f09c100170280480807a2c, 0xa20d43805c09c0c00f01c0300500800e018020ea2d, 0xbd0ba1401e02e0580a01302003c0680a012020038fa2e, 0xfa1d42c0500780b80e018020038aa2f, 0x6a89d0fa0d42c0500300408a30, 0x5f0901181602804c0807a31, 0x2e8bc0b01401e02e0580a01302003c0680a0120200390a32, 0x13a26c3e85d0b01402103a034040aa33, 0x1f42e05a0a01381801a0200389a34, 0xb10a21701e0340380507a35, 0x1c41e85c0a81381a01c0280389a36, 0x4889c0b81482701c0240388a37, 0xe01602804c04808810018020030aa38, 0x1c43281a0280205a39, 0xec1981c0200305a3a, 0x578590a213c1c0300300408a3b, 0xe21bc2a0520280486a3c, 0x1e4378700881082001e0200309a3d, 0xec1983c0380305a3e, 0x2643c8540680505a3f, 0x4c8790ac0d84a40, 0x620941a01a0280206a41, 0x7d0ba1541a85009c0f01802403c0680a00e018020fa42, 0xfa1c42d0540340506a43, 0x3886f0a62f03e0540700c81301c028048ca44, 0x24c3984e05c0385a45, 0x1c8520a01381e03a0640680a012020038ca46, 0x2743e8750de1c02a05009011821040028020da47, 0x3885c0a41100d01401c0208a48, 0xb81482203c0640b80f01c01c030aa49, 0x17c2683d0720bc1a01e0280309a4a, 0x16c298500200305a4b]
private def patchWords1_1 : List Nat := [0x2b83b0621402703c05c0680a012020038ca4c, 0x1bc3806a0a4140250420640a89a4d, 0x1641681d0320340486a4e, 0x7c0f01d01e0340386a4f, 0x23c378b20640485a50, 0x1442d04e0780e80d0140200389a51, 0x17c268240440805a52, 0x378720b0150290180280488a53, 0x2781e0340500901001c0308a54, 0x15c1501a02e0280386a55, 0xa4140190300240406a56, 0xf41d8330200305a57, 0xa81401a0300280406a58, 0x3d0620bc2a0520280487a59, 0x1602a0520a00e81a02e0500680a012020038da5a, 0x23c378540680505a5b, 0xf60f41887c0b81482801c024040aa5c, 0x15e2543a85909e0f42a034034030aa5d, 0x17c2683f07a0e4178340280309a5e, 0x3c87a0740d01701a0280388a5f, 0x1f82d0881082003a03c0688a60, 0xf60c41786e0b81402701c020038aa61, 0xfa1ec310500841006a62, 0x1e43e0240440800f01c01c0309a63, 0x2f84d07e0bc138340280308a64, 0x5109e0e81c03005c0680a012020038ba65, 0x2c84f0c8188300440380308a66, 0x3d8710b81381c0340640700c014024038ca67, 0xc42e0520880d01901a0280209a68, 0xde1582a0520700c00c014024040aa69, 0xb81501e0340380506a6a, 0x1741401d0300340406a6b, 0xe61c42e04e0740e01a01a028038aa6c, 0x7d0f40e81c0340340507a6d, 0x790be0f41a85c0a81380e01401c030ba6e, 0x1f43c0700b0140250480300209a6f, 0x6e0cc1d01a01c0206a70, 0x2743e8790b0140250480300209a71, 0x1cc3881a01c0205a72, 0x3b05e1401e0380600680a012020038ba73, 0xae14c2701a01c0206a74, 0x7d0a613c2a0500780c81702403c0680a01201c020fa75, 0x7c0e0158280420780c81701c024038ba76, 0x7d0be1043806a0a01080f01c030048ba77, 0x138158280420780c81701c024038aa78, 0x3906a0b43c05809c1300c01401c030ba79, 0xea1bc380580a01186a7a, 0x9d0fa0dc3c05c0b01582401c030020ba7b, 0xcc1881a01c0205a7c, 0x358700b81602b0500941181e01a028020ca7d, 0x3f0a4128220400640907a7e, 0x3f09c1282204005c0907a7f, 0xbd0ba15c238b409c110190240400680a00e018020fa80, 0xfa1e4380500841006a81, 0x7d0ba154380580ac140230420780780d014024020fa82, 0x1f42f83f0e01502804e0941082002e0480780c0140240211a83, 0x720bc2b0440840906a84, 0x5d0b00f01c0340340507a85, 0xfa1143c0700b014025046030020aa86, 0x2c8540780e01a01c0300508a87, 0xfa0d43c0700b01502804a030050aa88, 0x3e85d06a1c02c0540a0108120220400780d0140180210a8a, 0x3541a8780b00605a8c, 0x1f43c0700b01402504603c0509a8d, 0xe4108340280305a8e, 0x1f03c0700b01402504603c0709a8f, 0xe42e0560780901101e0380309a93, 0x16a09c570a40780b81201e038038aa94]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x140f01a0280385050, 0xe41a81c01c010519b, 0x7a1381c03404c0780d01401c020a1d5, 0x720780d01401c0206239, 0x1c0280300540981001e038050923c, 0x3d06a2b83c0700b81582a0500700780d01401c020f24b, 0x2543a8b0060040524f, 0xc40f01a028038525f, 0x23c378420440085265, 0x7d0de0d43c0700b01502801e030050b277, 0xee1bc38038060098627f, 0x4f06a1401e03003c0680a00e018020b283, 0x2d42a87807006052a8, 0x2c42887406805052ad, 0x1f43a8780b01402501a02802092b6, 0x750e20680a00e01001072dc, 0x4e0700d0170180280387311, 0x2544881c01c0105393, 0x5d0aa13c1a8500700c07395, 0xba13c1a8500700780d01401c020a3b3, 0x1321e44e08e0ec1d00e01401c030a3c3, 0xaa13c1c03003004063c6, 0x5e0242c0500780d01901e034050a46a, 0xfa1bc38062094110210380600981001e034050e46f, 0xba154280380600a86470, 0x2d42a8640480105489, 0x1742c83f06a1402703c0700780d01401c020d48e, 0x3b8780e01682c01a0200188494, 0x17c2482a04808854a7, 0x2744485009410854e7, 0x2c8350a01381e03805c0780d01401c020c4fc, 0x6f0be1c0280380600a81302203c050b53e, 0x1b23706201c01c010653f, 0x3c8710f80680a00e0100108543, 0xdc1981a01c0205545, 0x12a1d44c0900f01c02c05003c050a55a, 0x1442281a028020555d, 0x13c1a85c0b0150290440700780d01401c020d56a, 0x1e43a81c01c0105574, 0xfc1a8780b8160280460780c00f01a028020d59b, 0xcc1783002000855a7, 0x1642a81c01c01055a8, 0xf21d41e02e03803865a9, 0x1c8110120f01701a02803885b0, 0xf01c0340340505649, 0xd4178580a41181c0300200089655, 0x1f43c83d0720d0566d, 0x1ac3487c03c0705676, 0x278350f01401e03803c0680a01201c020c6eb, 0xbd0ba1542382b0b01381c0260400780d01401c020f6ec, 0x1c4378380640a81301e02800896ed, 0x6f0e01a81c03005408876f7, 0xb01501c0340300506710, 0x900a00c2c05208c0607726, 0x1642883c0680b80d0140200389734, 0xba12428030054088673d, 0x2c83d0760d42804e0700780d01401c020c75e, 0x1e8290a01282103003c070876e, 0x1d4378580a0118576f, 0x1c901a7303770, 0x7907a2b82c03405c0780d00e018010b771, 0x1dc3981a01c0205774, 0xb915e15c278b002000877c7, 0x2f42e87807006057d5, 0x1741e8780e0150280380600a80f01a028020d7e7, 0x760ac1083c03c0706830, 0xe48d90123700e01401c01088b3, 0x378670e00c01502203c05088bf, 0x1582903c07048c1, 0x3e87907a1c0350500800e01802a034020c8c4, 0x5109c0e81701a01c01078ca, 0x1a82f0e0170270380600680a01001c008c8cf, 0x1702c03c0700685961, 0x1e43780d0e41602a05203005099e8, 0x6883d0620bc2e04e03803889ec, 0x3587c0901182001e03805089f1, 0x12c2485c03c07059fa, 0x3c0720b01482504603c0508a04, 0x4c87916c0d84a0a, 0x1e43805c0b0140230380540780d01401c020da10, 0x790aa13c1a8500700780d01401c020ba11, 0x4786f0700c00c0140200088a13, 0x1a8540a01381e03003c0680a00e018020ca15, 0x3c8350b81602a0500700780d01401c020ca19, 0x1742c8340440805a1d, 0xbe124280300540886a1e, 0xb00f01c0340340506a25, 0xba1641f8350f01401e0380600980f01a028020ea26, 0xb01381c02e0300386a27, 0x790be1642786e0b81401e03803c0680a01201c020fa2e, 0x1e42c83d06a1c03705c0ac1402103803c0680a01201c0211a2f, 0x220243e0720c80706a32, 0x720bc2b0500840c06a36, 0x358700600981001e0380508a42, 0x350b0140270380600a80f018028038ba44, 0x1742c8780a01281e0380600980f01a028020da46, 0xfc1484a0881085a47, 0x1c8bc0b41602a03c0340508a4c, 0x4a8790ea1c42c0500941188a4d, 0xac1383403c0505a51, 0x1641e8090680b80d01401c0109a54, 0x6c83d0720bc2e04e0380388a5a, 0x2c83b06a1402703c0700780d01401c020ca61, 0x17c2c8430580a01301e0380389a6c, 0x3c8700a0118200300580a81101e038050ca6e, 0x2704405c0a81202003c0708a6f, 0x1f42f8590e01402704a0600b815024028020da73, 0x12c3c05c0b01581e01e0340209a7b, 0x1742883a0680a05a85, 0x590780e01a01c0300507a87, 0x3c8610380304a89, 0x3586703c0504a8b, 0x1e0380580a01282301e0380509a8f, 0x2643c84e05c0385a90, 0x7a0d42c05009c0c00f018028038aa91, 0x1c02804a0800c01502003c0709a92, 0x1f43881a0280205a95, 0x3741e8d40a0128210380600a80f01a028020da97, 0x3c0720700c81502603c0508a98, 0x358700a01182001e0380508a99]
private def patchWords2_1 : List Nat := [0x2c84f0a00c0110200380308a9c, 0x2e84f0820d42c0500700c00f01a028030ca9d, 0x5c85d0b213c2681c01c0308a9e, 0x3f06a0ac280460800c07a9f, 0x450b41380f01a01c0207aa3, 0x3c86f0280084aae, 0xce1943101a0280086aaf, 0x2bc5184f07e1c8330620640089ab0, 0x13c238540280085ab1, 0x2c84f0280084ab3, 0xe4178340280085ab4, 0x2e45b0b40680b01401e0280089ab6, 0x770e21bc3c0180240187ab7, 0x19c3704e0941100f01a0280389ab8, 0x2e85009c1001802e0540a01001e038038cab9, 0x258500600981001e0380508abc, 0x7d0be1642804e0740e0150260440780d01401c020fabe, 0x7d0e01981c03004c0807ac0, 0xbe124650c41841106ac4, 0x1f43c85d0b21505ac6, 0x6f0e00e01b0300300407ac8, 0x4e0941a01e0340506acc]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x1ae07c2000, 0x1241802a0480880f01c0240109020, 0xf01a0280384050, 0x3906a0142801e0340507178, 0x1600e01801c0105189, 0x7c1c02804c020518d, 0x1d43883c05c09051d5, 0x6c8730e20fc1c87a0f01b81e02e04c0700c01201c01101de, 0xa6c0f8380540605200, 0x1642a83c05c0905239, 0x3646f0dc038038524a, 0xb21700e00e018010624b, 0x4e0941e01c01c0106253, 0x2e8550f01c02c05005c0a81201e038050c25f, 0x2543a8981201e0380380600a89266, 0x24c398a8050020526e, 0x580700980e01401c010726f, 0x720f00e00e0180106273, 0xbd0ba16c2c87a0f00687277, 0xf8360680084280, 0x1201d0380580a01200c0100109282, 0xbe16c238130121406283, 0x390dc1b03406005c0a07284, 0x2584903c0704285, 0x1500e0780c00a0100107286, 0x1601e01c01c010529e, 0x6a8b50363701c03005c0a81201c01c010c2a1, 0x358780700a01301e03805082a2, 0x4586b16c0d842a5, 0x3e86b0f00780c01401001882aa, 0x4586b0ac0d842ab, 0xd516a0d41381b03803872ac, 0x6a8b511e0d41385402803882af, 0xfc1683600800852b3, 0x2643c84c05803052b4, 0xb21342002404408062b6, 0x990f22703e01c01c01072dc, 0x1442481c0240105361, 0x9207c2201c0080086365, 0x790f80f00e00e00c0107368, 0x5e09c1e01e038010636d, 0x13f81f036a38438e, 0x1b43087803c0685396, 0x6c83904a08c108040040008398, 0x6f83f04a08c1080400400083a8, 0x354670c00300400700800800093ae, 0x2984f02000843b0, 0x3586903c07043b1, 0x1d43881c01c01053b3, 0x35c6985a09c12053b6, 0xa540f81b04c08853b8, 0x5b8590ae11c0c01201001883c2, 0x1542881c01c01053c3, 0x7e0d41383600800863c7, 0x2f42e8600400005447, 0x9d1040e81a0300540881001c01c010b44a, 0x720f01201c01c010644c, 0x9d1282081d034044080744d, 0x320343a0620c00506452, 0x1030364103453, 0x1e43f07c0380385454, 0x7f0f21943e03c0580987459, 0x780d80f01c018010645c, 0x7e0941c0180100186462, 0x12e21c4289c0380386463, 0xf21f03201c01c0106464, 0xbc1702c01e034048646f, 0xf21640e00e018010648e, 0x188290a41282202403c0708492, 0x1e02c0380540a01301e03805094a0, 0x4b0500981001e03805074a2, 0x14c278760e018854b7, 0x1c8270260340e01801c01084dc, 0xb41283c03803854e2, 0x17a2a45c0780e01a864e8, 0x19c3e01c01c01054e9, 0x1c43481c02401054fc, 0x1a01c0e01a03003864fe, 0x808370360f01201c0240108505, 0xe29c80280484511, 0x510b00e81c0340500700a00e018010b512, 0xf01982c0380540a01301e038050a51d, 0x25c3b8480500205528, 0x6b0500981001e038050752e, 0x1502804c0800f01c028028852f, 0xd218c3e01e0380486537, 0xf0bc1702c05003c068753e, 0xc4128c20e019031010008008953f, 0x3a0442540, 0x25c4584808c1005541, 0x1e43a83c05c0905543, 0x12a1d44c0780b01400e01401c010a55a, 0x3c0700700c01502603c050856a, 0xa21241e024038010657e, 0xce1943c01e034060657f, 0x1bc338360680885588, 0xfa1c43c03a0700a0658c, 0x22c358091280700a00e0180109598, 0x3541a8700a0040559b, 0x5c09c0780e00e018010759c, 0x7c0f00f01c0320500980e00e018010b59e, 0x2e42c86404801055aa, 0x1e43281f0680b055ab, 0x2243484404801055ac, 0x2383903e1602403605009085b0, 0x1242181e03804855bb, 0x16c2085e03c0705607, 0xfe1b4320240440806609, 0x790f80f00e01801c010762f, 0x2842089e07c0785637, 0xa6e160240460100186638, 0x5b0820f016026038010764b, 0x1b20e40e00e0180106653, 0x3b06a0c41901c0240107665, 0x720c41281f0100186666, 0x23c5a0b00e81501802e0480500800e010010d66f, 0xd719c3102704a0881007676, 0x740dc1b03406609812076b8, 0xb61342203204808066bb, 0x1181f01001846c2]
private def patchWords3_1 : List Nat := [0x6e8c307a0ec1587a0f01a886cc, 0xe61bc3103606008866e4, 0xc41481f07006056eb, 0x1e01c1b03403c03066ec, 0x1881f0120d846f6, 0x1f0901181202001001876f8, 0x1ba30c1e82b0941082001c01c010a6fb, 0x29b8190260d81a02203c07086fe, 0x2c8340440800e00e0180108705, 0x2e84b0e81801a02003c070870d, 0xf21d0360340640a01001c028030a71c, 0x790f80780e00e0180107722, 0x1f43c06a0b0140250380600a01301c008008d727, 0x1e42c03803c0700c00e0180109729, 0x700d0180240385734, 0x1b23706601c01c030673b, 0xb01281d0380640c01501c01c010a749, 0x520f81a01e0280486751, 0x5a08c1c01e0300486752, 0x258580700a01301e038050875c, 0x9411c230440860580a0775e, 0x168380640780c0120080008771, 0xfe194660c818c1986778, 0x1b0320341a032040050778d, 0x190780b01301e03801877b4, 0x2c8740c41800e00e01801087c2, 0x1c4178090f00f01d0380600a01301c01c010d7ca, 0x2d42a86e05c03857d2, 0x2c0500700c01502603c05087e7, 0xda18c3c01e03004867ef, 0x790e81881b0340440807805, 0x2d42a88e05c0385827, 0x1243c0700d41600f01c024010982c, 0x14c2783905e0c0585f, 0x5109e11c350640c41502501e028048b86f, 0xa61240c85009804068a0, 0x14c278d61a030858ab, 0x770e81801a03205008078ad, 0x2c0520700c81502603c05088b1, 0x3d87302003048b3, 0x3b0740ac1100f01401801088c4, 0x14c2485002000858c5, 0x2d85302003048c7, 0x1cc3487002000858c9, 0x298490780900e01000800888ca, 0x2543a8981201e03803806009898cb, 0x9e11c2e01e03801068cc, 0x1b83380e00e01801068cd, 0x2383b0740b00d00e01401c01098ce, 0xfa1c43a05a0a812068cf, 0x2383b0740b00700a00e01801098d1, 0x1682103a0784915, 0x1fc328cc1903185916, 0x2d4578180200185917, 0x2d4528180200185918, 0x5a8ae05c0b01502403004007008008000c919, 0x1ba3546f01e030040691a, 0x214328b0060040591b, 0x354608350620840e81e030040991c, 0x4888f0e22d03a05405c0900a00e010010c91d, 0x8f06a0c41381d0e81500a01001c010b91e, 0x710ca00c3a0540540901101e028020b91f, 0xd519e1bc1f8210e81c01802a0440780c014020000f920, 0x1823786801e0300406921]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x74028038301d, 0x1d02a0783021, 0x1c82f088108200240380308027, 0xe42e04e088108200240380309028, 0xd8050e80384061, 0x2e42c84515c1580e01401c0109063, 0x5a8590aa0bc4c03402803880e8, 0x154228180200185179, 0x143a0720c00385188, 0x2d84700a1d03706c0d01983004204c038c18c, 0x14982503a06c1c01e02803081a0, 0x13220c4701c01c03061a4, 0x33c1786608c01851c2, 0x287401c0304242, 0x2c84d0e8188220420680880e010018018c249, 0x2bc27898070060524a, 0x850ca1d01a030028040725f, 0x13c260440580540901101e030020a271, 0xae13c4c086070098627a, 0x182c1b81d040078527e, 0xb612c2381e038040627f, 0x3c86409c110210400380308288, 0x3641c86e09c038528a, 0xcec1a82f020018528c, 0x1ec310440841000e010018018928d, 0xb20dc178030680700c014020018a28f, 0x1dc378580a41185290, 0x2dc578380640985293, 0x2942288805002052a1, 0x1542783806009852a4, 0x1e43181c01c03052a7, 0x3105c0b00e00e01802072ac, 0x3702c04808c0700900e01801092af, 0x3105e08c1c01802401872b0, 0x33c6e0c603c0700900c00c01092b2, 0x7a0c43d0740d00d062c2, 0xb21541184e0880e81702403c07009010018018e2f6, 0x1a43186e038038530b, 0xd41781b00a0785311, 0x370620bc1c018024018732a, 0x780b80e00e018010632b, 0x6769f42f85908a0742a03c058098a358, 0x214328500600405359, 0x1010360f01201c024010735c, 0x1c8540841001a01c01c030835d, 0x2c84908206c2a01e0380508362, 0x3b8731280d81a0320280488369, 0x1e42d86e0cc1381101c0340600800e00c008d36e, 0xf41582703c0505370, 0x14c2484c0200305371, 0x4189e11c0700d0180200388375, 0xb615c2881c0240186384, 0x1d8210380304385, 0x2bc2786604c0185395, 0xe41083603803053ae, 0x688cf11e0c4128dc03c0700800c008008c3b9, 0x1b83100e01201c01063ba, 0x2d8720c81800e01001801883c4, 0xde18c3c01802401863ca, 0x230700c00f0180200187441, 0xe41181c01c0305442, 0x2d8410380304443, 0x4a0740d83e0700786448, 0x1081d01a0240280106449, 0x410361702b04403c070744a, 0x27d03a0243450, 0x1a43181e0380485451, 0x12c2400f0100180086452, 0xb61642104004808810010018018a455, 0x2f05a0f00e01201c0107459, 0x1f43d86204808810010018018945a, 0x3d8740a81482001c020030845b, 0x921142c01e030040645e, 0x1ec32810018018545f, 0x3606406eb80380386460, 0x6760d41281c0200186461, 0x1642181c01c0305463, 0x13c3a0720680c80c01000c0089465, 0xb21381e02e0580a00e00e008000a480, 0x1e83b06c0780c01000c0088491, 0x3d861038030449e, 0x208420740a81101e038030849f, 0x630f01c80f01802401874d6, 0xaf14a17c278451681400f014020030b4e1, 0xcec1a82f02001854f3, 0x4f086024028030b006074f5, 0x430b01480f0180240187505, 0x3b07406c0900f0140180108506, 0xc61b80e01a0300400700c010018a516, 0xbc128190b00d00e01401c010951f, 0x1fc368240440805520, 0x3641c86c0980305523, 0x1fc368240440805537, 0xb61142c0180200186541, 0x5e0f01201c0240106598, 0x1d0390640c014820018020018959d, 0x16c22810018018559e, 0xd41881c01c010559f, 0x5f0861b03406609c0700d018020038b5a3, 0x1982f02000845a7, 0x1d87c0e01981301c02001885d9, 0x3187a0380680c00e0180208609, 0x6783105e08c0c01000c0088625, 0x1d8720c01482001c0200308626, 0xbb0b615c2884d0200307628, 0x470861400e018020038763a, 0x9c1181c0340600800e00c008963c, 0xfa1e437870020008663e, 0x470860700d018020038763f, 0x5f0dc1b03406009c1207642, 0xec1d00f0140180086658, 0x1ec3185c0780e81101c0340089662, 0x39a0f41882100a0e80d01800c008a664, 0xbc138300200085667, 0x154278180200185668, 0x5d0f00f01d038034060766c, 0x19e3786e01e038048666f, 0x630f01c00f01802001876b6, 0x288460780e81301c03401886b7, 0x1f43187a0580a01301e03406096b9]
private def patchWords4_1 : List Nat := [0xf01c02d05803c0680c01000c008a6bc, 0x16c2083c06c0b056bf, 0x3d8780e00780c01000c00886c6, 0x39a024029d200c00866c7, 0x1f43d85f09c0600800e00c00896c8, 0x7b0f80f01b02603801876cd, 0x1e43787002000856d1, 0x7a08c1d01a03002066d4, 0x1e43783604400856d7, 0x2ec2d87c07807056dc, 0xe618c288600b41582701c0340600800e00c008e6f0, 0x5e0f81e01e03804866f9, 0x16c2083c06c07056fe, 0xca08c360680cc1682701c0340600800e00c008e6ff, 0xa717c2b80e01a0200387701, 0x1c43a0720740d01401c0240109706, 0x1b43281e0340605708, 0x218780d81a03304e0380680c01001c018c70d, 0x1e43187e038038571e, 0xfe1e0360680cc1381101c0340600800e00c008e728, 0xda382c0e8260400786737, 0x1540e01801c0105773, 0x6c02b3e03c0705836, 0x6f0da18c3a01e028048789f, 0x27c4284c09011858ab, 0xd8050f01c03301e0380408919, 0x1c82d0c818830034028030891c, 0x1ba35463018020018691f, 0x2c42886e05c0385920, 0x3606406eb603c0706922, 0x2c428864048010592f, 0x10a2784b01e02804069d2, 0x9e1702201c02401069d3, 0xdd18c3002804808c10079d6, 0x9e1782e01e03804869d9, 0x3541a86e09c03859e0]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x1c8240380384016, 0x1100a038301a, 0xe8038201d, 0x3a0542021, 0x3741e8680c00700900e0180109061, 0xe41201c01c01050e0, 0x2c01c01c01040f5, 0x8e1401d0380600a81101c01c010a104, 0x2744a84a0880a8120180200189108, 0x1442403a0680a00e01201c0109117, 0x34c678d60200085152, 0x1e8500700c01101c01c0108157, 0x20823d7c0d00e01201c010817e, 0xa41181e0380485187, 0xfa1c43c01a0300206188, 0x5e09c2b0540840d06189, 0xc21f83801e030040618c, 0x3742883d0c00700900e0180109190, 0xb0150210380680880e01801c030a1a4, 0x14dc0a81300601051a8, 0xe68050b81581b02203c0700c01000c008c1a9, 0x2c8410e01b03505003c07081ab, 0x46140260340600800e01201c010a1c1, 0x3a83900a0f01201c02001881d4, 0x5fdc0003831de, 0x1ba3546c0580a01286209, 0x1b43181e0300485226, 0x3a8390420141201c0200188236, 0x1fc3380a0080085242, 0x770ac1502702e028038724c, 0xb80f01c0350680700c01401c024010b24d, 0x9a08c350680600700900e018010a25a, 0x2945a0ae1582a0530560a0108200280380600900e0080011266, 0xb90362b85201c01c010726f, 0x5107a0c40e01201c0107275, 0x1e4368040040005286, 0x5d0f41b83406009c120728a, 0x5e08c14018010018628b, 0x9e10c04805006060628e, 0x9d1122501d0340440807291, 0x1e44a0820b01582a0520881080e018024030d292, 0x9006160290460300487295, 0x2543a84604c0185296, 0x1b43083a0540880f01c030048929b, 0xe01a024038429c, 0x5709e024028030b0060729e, 0xe61643706a0c81382502a048088a2a3, 0x1e43a83900a0900e01202001892a6, 0x450760b43d0780d80680c010018018b2a9, 0xf81b83606409c0d0170240440800e01a020018e2aa, 0x3746c85408410052ae, 0x17a13c3c03803c0700c012018010a2af, 0x3d0421682c04a03803072b1, 0xdc0380480700c00c01072b2, 0x7d0ea18c0f01802001872b7, 0x3484a0840a81101e03804882dc, 0x2204203c0700500400400082f9, 0x29d815022006a301201c03082fb, 0xdd0c20f46c0780d00e01401e038030b2ff, 0xba0e42a0400680a01001c01c030a30b, 0x1ba32c610540841006343, 0x2e42c86c0580305345, 0x5a0f00e01201c010634c, 0x8d1240780c012008000735a, 0x5d09e10c2002804c080735d, 0x3e06e0480881001c01c0308366, 0x2785c0ac0780e0120180108368, 0x148700d41881801e038048836b, 0x26441896038030536e, 0x2543a85c078070536f, 0x2e0560480881001e0380308370, 0x7c0e4190150240440780e014024018b374, 0xe284f0a80d81a0180240188375, 0x4f0861600f0180240187380, 0x1f43a82a0480880f0180200189390, 0x4c8970f21602b0520300488393, 0x15c268240440800d018024040939d, 0x16c2981b02a01453b7, 0x2544889603801053b9, 0xe4168440841001001e03004893c3, 0x720d81201c00800863c8, 0x700a03833cf, 0x1923706b01e038010643b, 0xfa1a4308860780a013020038018a445, 0x13c2c0360680880c0120200189447, 0x34302ad10344b, 0x1d437818020018544c, 0xea1943c018020018644d, 0x13c23836044008544e, 0x164278360440085454, 0x1d43b03c06c0901101c0200189455, 0x7b0ee1c43e01c0240187459, 0x590dc1b03506409c0b81202003c070b460, 0x2c42887c0780705464, 0x1e43a83906e0141201c020018946a, 0x2935280c03494, 0x5a0b01501d0340500880f01a030008b496, 0x1a43c0380600a80f01c02401094d5, 0x470f81d8350620380680c01001c008b4dd, 0x16c380600600800e01201801094e2, 0x3986f0c41602904602000884ef, 0xc2164208620440700c01201c010a501, 0xf01601c0300540a00f01c024010a502, 0x2d8510d4190310420780980f01c020018c503, 0x158540981202302c03c0708514, 0x18c3085908206c2701c01c0109517, 0xced3e819038018551f, 0x4f0f01c83806a0b01287525, 0x1842081e0380305545, 0x64068500841000e01201c0109553, 0xd677d69d819013af80e012008008a559, 0x6e86b07a0700900e0180108571, 0xbe1702b01c0180106572, 0x19d83d07608c1301c020018859a, 0xc21f80f01c03406065a3, 0x1582403605002055cb, 0x761f03b03603c0700c01000c008a5d9, 0x1fc3687803c060090040040009612, 0xbe11416026018018662f, 0x28c2187c07807056d4]
private def patchWords5_1 : List Nat := [0xb41181e03004856f0, 0x14c218540680b01401e0380489706, 0x1ec39862020008570d, 0x30c1186e09c0385724, 0x16c2881c0240105727, 0xf01c0340580700c01401c024010a729, 0x2c8430580a01301c024038872f, 0x5b0a6114160260180187731, 0x2d0580740e01502803c0708752, 0x610b41602501e0380307754, 0xf81d83a06e0d81a8340660980780e018020018e75e, 0xe81a02c0480700d014020038030a768, 0xae13c3c066030018676b, 0x690921400f01c0240107772, 0x760e81b0310560a80780e01a020008b775, 0x3c0760e00780c01000c0088777, 0x380660700c0130200380308779, 0x308700700c01501e03803087bc, 0x16c2384200800857c8, 0x248560840f81b01e00800887ca, 0x520d8110100080086830, 0xdd1a83003a0680c418078bb, 0x1ec3881c02401058c6, 0xc91ac0780e0100080087934, 0xd31920780e0100080087938, 0x2c86e0c81102100e0080088950]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x3d86508a1682c0240340108001, 0xec1c8190440505005, 0x981a0180104028, 0x4d0420303029, 0x2000f8204f, 0x2103403030d4, 0x11a1dc3385709e064098011301602003804c0800e00c00800920d6, 0x1641081e03003050e1, 0x630d41901902e05409070e2, 0x2103a03030e3, 0x2384a0840e81c0300540880e01201c010c0f3, 0x750720141201c02001870fa, 0x3003a0700c01501e0380500900e018010c104, 0x2e4508b6038030510c, 0x5d8a1038030410d, 0x7d0f61943c0580a01187110, 0x1d4328590700b00f0180200309118, 0x1bc3183705e0e05119, 0x1ec3a83204c0901001c020030911b, 0x2ac538b603c0505129, 0x2ac548b603c0705130, 0x5905e0845c06e03c0307131, 0xf0bc1602905003c0607133, 0x4d0b01281d0380640a87138, 0x248300540880f01c024010813c, 0x1e82101e1f03305c09011820014004000c14a, 0x2103204c07807524030714d, 0x698cf0200084152, 0x6c8cf0280084153, 0x18a3706b01e038030615c, 0x3246f0d6038040516a, 0xce1643b04401c0106170, 0x2643c8530e01802c04808c1001d0300540880f01c0300500900c00c011519e, 0xb01301c02c03003061a0, 0x1722f05b01c01801061a4, 0x7506a0bc3c0700b41502103a0700a8b1a8, 0x7b04a1682603a03403071b3, 0x36c1d86408801051bf, 0x1c82103803041d4, 0x9a1801d0380600a81401e0380500900c008008e1d6, 0x6d83d0760dc0f01c01801081e2, 0xc616c228130c81800e00c008008a1f7, 0x172164108190280306207, 0x8a1501a0320600900a012020010a213, 0x18c2c84f0720900e0120200189236, 0x261682c01a0180106242, 0x5e09c2d0540840e86249, 0xea1943c0580a0118625d, 0x6e0c0138200300540880f01c024010b26d, 0x29507a0e4327a, 0x1c9398028327b, 0x148230420704292, 0x16c2d00f0140180086293, 0x17c2d00f01a0280486297, 0x1dc2d84504a04c008c00dc188300580780980e00c00800912a0, 0x3c8750720141201c02001882a6, 0xda18c1780f0c818012020030040a2aa, 0xe0180280420800b81602803c0700c01200c010e2b1, 0xa40f82a00800852c4, 0x2e8510421502103a06807082d6, 0x3c3c0700700c01502603c06092db, 0x17203c038b616803062e0, 0xbc1580f01c028040631a, 0x3e02c232d, 0x590421701701e018018733e, 0x1841081e038030535d, 0xe219430054090100636a, 0x16e29c5c03a0700a8636d, 0x9a114108680c01602003a0700b80f01c028008e37b, 0x9e10c0f0180240186380, 0x3d8640a41102001c020030838a, 0x1085c078030438c, 0xf81b520008438e, 0xc8188300580840e81c02a0500780e010018018e38f, 0x3d06e0740b81502803c0708393, 0x2d4528be0300405394, 0x9e10c0f018024018639d, 0xa4c1482106007053a1, 0x3d85b0261180e00c00800883a5, 0x7a0843e05c09c1000e014004000a3a9, 0x3786702800843aa, 0x27c3f8a604c01853ab, 0x248450ac04043ae, 0x1641085602803053af, 0x3881c01c01043b3, 0x5708e0e81702a03c05073b9, 0x1bc3181802401853ca, 0x730de16029046020008743d, 0x114370600bc1502704c0941001f0380600980e0140200311456, 0x6a0bc1180f0060e06457, 0x5904201c3703003c030745d, 0x770de1e00c0120200187460, 0xdc1780f0060e05468, 0xae1e83c06e0d41a02d04e03c070a46a, 0xa31482801902e048080746d, 0xbe11c320620480886473, 0xdc148210360f81c01e0380609478, 0x28c2189c078070547c, 0x5907a0845b06e03c030747f, 0x1e4368240440805497, 0xe41186e0d81a01701e038048949b, 0x3c018580a411854a4, 0x20c3184604c01854a5, 0x5d85b0ec0d844a6, 0xd211c3d06e0b41380e01a020008a4d4, 0x380600881082003a0680b81602803c0700c01200c01104d8, 0xe41085c0ac07054dc, 0xe42b0540840d81202203801094e0, 0xfc1284c09011854e1, 0x1c86e0c01382003e07807084e5, 0x1f43a8700a8108200380600a894e6, 0xb90322901e02404400874e8, 0x2a87c0dc1a83201802001884eb, 0x1a0043f07a0f007864ed, 0x7b0c20e41b8780ac0d011020038060b4f1, 0x7a0ac1101400400064f2, 0x3f0780740b81401802404084f5, 0x570f41e0370680b412074f6, 0xc83c03c0700900e01801884f7, 0x25c3b84604c01854f8]
private def patchWords6_1 : List Nat := [0x3705e0e00e01202001874f9, 0xbe114340660c0100650b, 0x6b0f40e81c02e0500980f01c028008b510, 0xda0e81702804808810018024040a512, 0x1a4300500841000f01c0240109518, 0xf41b8da1b01682c04804c0800f01c028010d526, 0xba14420034050080652b, 0x130ec1900e00c008008753e, 0xf61941c85a0b01302201a018010a54d, 0x1762dc500720cc180654f, 0x1ac288490f41b83403c06c0c017028038040d551, 0x1582103c070455a, 0xae13c390660c0100655b, 0x20c318bc078070555f, 0x9fc0a80f0340305560, 0x3d87c03c0700900c00c0108564, 0x5f0a81001a0280440807565, 0xda1843503a0700a86568, 0x3486507c0f01101e038008856c, 0x3042d84504a04c370640c00980e00c008008d56d, 0xbc13824008008556f, 0x2f8560980700a0100180108572, 0x1e43087e03c0705573, 0x3e0680cc180240460740e01501e038018c575, 0x5d0b613c2285e0200187579, 0x750720bc1201000c0087580, 0x860ec3e0640c418012022038008a585, 0x3a865020018458f, 0x2c03a0700b00f01a0280308599, 0x640a86003c03055a1, 0x1d8740e41b02a0520980d085a2, 0x36c1d83505a1d03606a0a81482604a088090d5a5, 0x2b0e81a03003403c07075a9, 0x2984902000845b4, 0x3d0521402504203c07075b5, 0x5703e03c018580700a875d2, 0x3d0521402504203c07075da, 0x1083e07807045f3, 0x770b00e00f01c0300500800c008008b5f4, 0xcc1482c0200305609, 0xd81301e01d4901c018008860c, 0x1b82704a0800b81502003c0709610, 0x3b8610dc1682704a03c0708619, 0x348700600a81101e0380488628, 0x1b43283e0740e0562a, 0x9a1146f0da1b01606638, 0xf21bc0c8640c4010663c, 0x3c81c01c0104653, 0x2543a8a40480105659, 0x9c1281e034050565e, 0x5260fc1ea9a0740b06673, 0x1141f0340600b013014020030969a, 0x2f03e0780d01801c028040869d, 0xe41181b0dc1903106007c0700a00c008008d6a2, 0x3087e0f80e81c02a03c07086a3, 0x29552c08836a6, 0xd01983005a0a81000f01a028008a6b3, 0x29552c08836c5, 0x1c81900609046c8, 0x1501a0320580880a01201800896cc, 0x1a0320600b81602804c0881001e0380500900c00800906ce, 0x24c3984204400856d2, 0x3986305c0b01401e03804886d3, 0x340440800e00e01801076d8, 0x134218320600780e01402404096da, 0x314128780b006056db, 0x961582601c02803066e3, 0xbe1141602804c08066e5, 0x3d06a0740e01702a02800886e7, 0x2d84d0920bc0786e0d41903104a0800981001e03800906e8, 0x1c82f02800846e9, 0x3b0721601a03004c0901101e0380500900c008008f6fb, 0x648370900780e01000800886ff, 0x2d832060070090100180108701, 0x6c0b00e0140200306702, 0xf41a01d03805c0a00d018028008a703, 0x421382502e0580a81201e038060a704, 0xdb07a0ec1b82d0380307705, 0x371b43602d0580900780e010008008b70c, 0x6c83d0720dc0f01c018010871b, 0xdd1863002704808c100771e, 0xa50ea1945c0b00600981001e038050b71f, 0xc81382604806409011012008008a720, 0x3a7002722, 0x320142725, 0xbe124350640c41286726, 0x2942287e07c0785728, 0x2343685e07c078572b, 0x37c1f8620840085732, 0xa50820c43f05207c0981202003c070b733, 0xfe1943002804c0806734, 0x2c3005209c1302304005809810010018008d73a, 0xbe1143a06e0d81a033024044080a73b, 0x1b02a04c2c01e030030773c, 0x770c81801902e048080773e, 0x398690200084748, 0x1b83506809c1282402e03c0709749, 0x620943d0740d00d0674f, 0x27f0ca164228740d01481a032038040b750, 0x4502a1e83a0680b00407755, 0x168210780704756, 0x6e0bc2c046030018675a, 0xda1840f01c0340606760, 0x1342081e0340605767, 0x134248450300405769, 0x370521502904a0881001a02a038068b76c, 0x1482506c040476e, 0x88100170240440800f018024018a774, 0x1e43083c06c0705778, 0x7f0f01c03502a0480880f018020018b77a, 0x1cd0127383785, 0x248320440780e012020008879c, 0xb611c2181c03404067a2, 0x390521d03106007c0c81001e038048b7ab, 0x3906a0143d03a0640780e01a030048b7ae, 0x5b05c0901102003806009010018018b7c2, 0x1541702a0480800e01802001897c4, 0x10c0e00e01801057c7, 0x1241482e0580900e01802404097cb, 0x1642681b02a1801c01e01c03097d0]
private def patchWords6_2 : List Nat := [0x9e1342281802404067d2, 0x520841f01c03004067d3, 0x720840d83c04807067d8, 0x3a83c05c0a81201802001887ef, 0x208580940f01d03805406887f5, 0xe281501e034048053a800887ff, 0x26c3d8bc0780705801, 0x2e81f00a0042d0580340608802, 0xbe1143806c0cc1406803, 0x3906e0c8180220400200088806, 0x3e04c280a, 0x36c1d86c098030580c, 0x17c2c8450261901201e0340109811, 0xbe10c340660c01006812, 0x76094160100180186814, 0x16c2c84505a1e83c0640340109827, 0x16c2c84d04a1e83c06c0340309828, 0x4c08d3c034010582b, 0x208580740e01501e038030882d, 0xb611c0d010008008682f, 0x2d04a0683834, 0xce1943d01e0340506837, 0xca1f83d01e0340506873, 0x840f818028030587f, 0x3d8650a41182001c0200308891, 0x4d0861600f0180240187896, 0x2b84709c0e81702a03c05088a4, 0x2d04e0740b81502803c07088b0, 0xf21941702c0540a00f01c028008a8b2, 0x3d0780740e01502803c07088c3, 0x5909a09c1d0280440700a012008008b8c4, 0x570a61342703a05c0a078c5, 0x3c03a0700c81502804c0780e014020030c8ca, 0xd21941f03003c04068cb]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x3e0302000, 0x443f0740e40785008, 0x7b0f21dc23822038030700b, 0xf61e4178600380306013, 0x54d07f5383015, 0x25018018301a, 0x420302029, 0x250700303051, 0x38580380384088, 0x1ec3b82f01e0981001c0080089089, 0x1dc3582804c08050bf, 0x29307a0a430c0, 0x1281c02403040d4, 0x178680900e81c02803803080d6, 0xf61dc2c8290b41381d02e0440700a010018008e0e0, 0x1a83103a0600a81101c02401090e1, 0x4808c0e01602804c08070e3, 0x5d0700700c00e01801070f4, 0x3d8790ee03c038220380308109, 0xf21d831014008008610e, 0x1ec3b84b0524082d05809c0f0170220380500800c0080091110, 0x3d8790ee03c3e0220380308116, 0x4904a160140260180107118, 0x1ec2d8780cc1601c02a0500780e014024008d119, 0x1d03c018311a, 0x6504e06c3103e0740e01a02c018018b11e, 0xf61e439876038030612d, 0xb21141a02c0280306131, 0xd219c3281103c0506141, 0xb210c1e02c0380306143, 0x3203c0680c0160240400380309146, 0x324148480440780e0100080089148, 0x29307ea50314d, 0xf619416026018018614e, 0xd20bc028380600b0140260380680a012018008e151, 0x1a42283f04a1b8320620c01782c0500840a01300c008009116c, 0x1241f83104a1f83c0720e01a83104e0941102104003c0700a0100080095174, 0x690ca0441c03004c0700a012018010b17a, 0xb204c078720dc19830040040050a185, 0x3406005c0a013020028008818d, 0x7a04c078075240f81d022038030a193, 0x690ca1881c03004c0700d014018008b195, 0x12815038030419c, 0x660a42b050084088619e, 0x2503a03031a4, 0x610d00e81c02803803071a8, 0x6d0dc1a82d04e09411071aa, 0x2184005c0a01301c02403081b3, 0x238680700c0140260380500900c008008c1cd, 0x330680a00d01401802071d4, 0xde18c3403805009861d6, 0x690920941402601801071e5, 0x8a0d01602804c0680a012018018a1ec, 0x630861b80f01802401871ed, 0x3a86d0ca18c1285c0881081e00c008008c1f7, 0x7d0f209c320600440807200, 0x2d84703c0700a0100080088207, 0x2404005c0a0130200280088209, 0x921141f03003c040620d, 0x450bc1680f01a0300507210, 0x450640b0140260380680c014020030b211, 0x1c8370600a4138200200200089227, 0x1e00c3e0720cc0706235, 0x2984f08209c1101c018008823b, 0x410700b00e01a0300307242, 0x7e0cc188250461f83e0700a4128220420800780e010008009224d, 0x6184507e08c2f05c0b01401601c020030c254, 0x1ec078050700c0150240440700a012018018d257, 0x1ec3c87704e03c038220380309261, 0x6283f0620942f05003c040826b, 0x5407b3c03c070526c, 0x6a0f81b01e0380406270, 0xb20941400e0180106273, 0x2845e0b6038030527b, 0x3d06e3602f05a0b01402404607c0780e010008008f280, 0x370680b4138200300540880e012018010c288, 0x2183a05c0a00c012018018828e, 0x10c028680700b0140260380680a012018008d29a, 0x7609c1f01e038040629d, 0x79036054048050700b81600e018018b29e, 0x6f83f04a08c2204200800882a0, 0x1582703c05042a5, 0xf01b8350680940e01702a0500700c012018010e2af, 0xf21941a02c02803062b4, 0x1e43b80f0f80e81702a0500880e014018008d2b5, 0x5d0aa13c268410f81d03706c0c00d01701c028030f2c4, 0xde1f01d03405c0a8140220380500800c008008e2c6, 0x6f0d00e01402602800872cf, 0xc60dc1c02c0500980f018024018a2d1, 0x2784702800842dd, 0x4f0f01c83301402000872df, 0xf40e81c02e0540a00f01c028008a2e0, 0x2682f0d4188250380540980f018024018c2e1, 0x3904e0e8190220380680a00c008008b300, 0x5305c0b0140260340600a010018008b304, 0x6e0d00e8170280380307306, 0x6907a0a40d80f00e1c01101c018008b312, 0x1b4320240440700d0180240309313, 0x3487a0740a81101e0380488314, 0x3d0640c00e81201c0340308315, 0x9a10c0f018024018632a, 0x610700b00e01a030030732b, 0xa8110340304333, 0x2950f21701a0220400707339, 0x370680cc18024040028008833e, 0x790ca1881a0220380307344, 0x2b42687a0740685347, 0x20c318580700605348, 0xd218c2f05c03c070634c, 0xf01b01c02c030030635d, 0x1041283a0340305365, 0x6c0281e038008536d, 0xaa11c3706a0c8128636e, 0xc60540783e0740e014012018018a373, 0x1e0340580900e01802a04c0780e014024010d385, 0xf41b01d02c034030638c, 0x190310600b00e81c02c0540a00c012018018d38e, 0x610c40e815022038030738f, 0xba154238640c41802d04003c068a392, 0xd21240f01c024010639b]
private def patchWords7_1 : List Nat := [0x29c23862044008539c, 0x590921141f03403c05073a4, 0x1b02a0441a02203803073ab, 0x3d8790ce0780e00c00800883af, 0x148250fc1880f01c02400883b8, 0xce1941f03403c05063bc, 0x7a0e43a06202800863c4, 0x328620740d01101001801883c9, 0x610740e015028038030743f, 0x17827028008445d, 0x1a41d0340500700900e0180109462, 0x1643106005c0a01101c024030946b, 0x1701e0330380540a01301e038050a47f, 0x7a06c0a86206804806006008008a487, 0x3d0680c01201d028038030848f, 0x154350640c41281702c0500780c012020018d490, 0x430901001702804c08074a6, 0x7a0e81c0340500480700c00c010a4de, 0x6c0a80f012015ac01201801894df, 0x2182e0580a00f01802401884ea, 0x1141f03a0680a00c01001801894ec, 0x4107c0e01601c03003074fa, 0x520941a01e02804864fb, 0xe01802a04c0780e01401c0109508, 0x2d8450600980e0120180108530, 0x11c3d06e0d4128210140080089534, 0x1ec3b8380600980e0120180109547, 0x620840e815022038030754c, 0x1142103a0680880c0100180189550, 0x3182e0580a00f0180240188552, 0x4e0900e8170280380307558]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x301000, 0xc80703c0704005, 0xc0160200380500981001e0380600a010008008e009, 0xc4180200380500981001e0380600a010008008e00b, 0xf218c2c8130d4180250400500981001e028008e00e, 0x36c608de03c070500f, 0xfe1943302c0500986012, 0xc21e02e0560740e01502803c070a013, 0xec138210380105019, 0x7b0c61a0320600900e01702803805009004004000f01a, 0xf2184310140080086025, 0x981103c0504026, 0x390420880e0140080087027, 0x248410361a83101e0380108028, 0xc61a0300480800e014026028008a029, 0x1d03c0083051, 0x4d08a1780f01a0300507061, 0x1583803c0700c014010018806d, 0x9e0bc018380680700c014020018a088, 0xc01382304005009810014020008a089, 0x3d8610780b01301e03801080a5, 0xc21041c8210360780e014008008a0d1, 0xf61943c0600500981001e030040a0d2, 0x1982902000840d3, 0x5209c1281e02804860d4, 0x164248410360780e01400800890d5, 0x843e05c09c1000e01400400090d6, 0x2384509c0e81702a03c05080e0, 0x63082180240380500981001e03805009004004000f0e2, 0x1e4318610d00b01402603c07090f4, 0x1782301e00c4104, 0x2043085c0780705106, 0x590820f01702c0280087107, 0xde1e0310360680c011018024018a109, 0xb61242081b03c070610c, 0x2784006409810014020008810d, 0x8a1681602804c0800f01a030050a10e, 0x16c2587c0f41c8350660a41181e03a054070d110, 0x590841000a0040040007116, 0x220141d0340500506118, 0x7209c1181b03c0706119, 0x390440800a004004000711b, 0x1e03505a0b01402501c024010911e, 0x2f0700980c0120200187126, 0x590a61881c0320540981101e028008b12c, 0xee1bc0c012020018612d, 0x921040d8780d40780e014008008a131, 0x184208210360e01402603c0700a004004000d136, 0xc6184208580900e0140260400780e012008000e139, 0x19c3281e034050513f, 0x13c390600b01182003004c0800d014024020d143, 0x1602503a0700c01501c0240109144, 0x3186108209c2c0480700a01001e038050090040040010145, 0xc4088050740e01a01c0340509146, 0xc61041081b0c01601c02803c0700a004004000e147, 0x690ca1701e03a0500780e01a028020b148, 0xec1085c0ac130514a, 0x620a41201c024010614e, 0x760dc1c018024018615c, 0x470740b81502803c0700a010008008b16c, 0x3986f0200084193, 0x13c3f0740e41c02f05203c040919c, 0xe4180270400640b813020028008a19d, 0xc610c0f01802401861a4, 0x1843806a0bc1402604a03c04091dc, 0x760c41783803405061f7, 0x690921a83205a0940780e014024008b24d, 0x4f05e16013014020008727b, 0x398690600a81101e03804882b4]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1c502a03c048053a80087000, 0x703c0703001, 0x1903c0703002, 0x360042003, 0x3e0042004, 0x703c0703005, 0x82014300280400780e018028008a008, 0xac1281e0380505009, 0x1642a856038010500b, 0x2600c200c, 0xd81e038008400d, 0x4203c028600500780e018028008a00e, 0x4904a06c2001e0380507011, 0xc2084028400500780e018028008a013, 0x360142017, 0xb01001c020030000601a, 0x1b0d41882c0380500981001e038048b01b, 0x248470660941181b0d41001502803c070c01c, 0x3604c2022, 0x350620c01282103c0680b013020038050090060080010025, 0x2904a180200260400780c014020008b027, 0x520941c01e0300406029, 0x1083e0380684035, 0x9a1140f01a0300506061, 0x6e83d0760d41481a0280208063, 0x250361001301e038050706d, 0x1241281b0d41281c02c0500981102003c070d073, 0x124200300440800f01c0240109089, 0x920a40d82a03c070608a, 0x338530920940d86a0680b81602a03c070c090, 0x18c350500981281d02e0540a00f01c024010d0a9, 0x2500a1a83104a0881081a02804c0780d018028018f0ab, 0x1fc3282c0500980f01a03005090d1, 0x490f01c835060094110140260400780d018020008f0d2, 0xca0ac1e02c03c0700d014024040a0d5, 0xf2164248450940e01602a0500780d018028008e0d6, 0x1c82100a1802c0400500780e018028008c0d9, 0x178230360a81301e03805080dd, 0xb21242081c02001060e2, 0x178050700a01301802401880e3, 0x1882903607040e4, 0x2486a0c81802504005c0b01401e0340600a01202001900e5, 0xde1a40780e01802804870e6, 0xa41081902202400860e7, 0x1b83502e0580a81201e03406090e9, 0xbc1482303c0680c01402000890ee, 0x3283404c0780d01402001880ef, 0xaa11c3506409411021018024018a0f4, 0x2302604a0900b01502803c07090f7, 0x258680cc1802401e03805080f9, 0x1ac370600901000f01c0280089100, 0xb01081c0220300086102, 0x248450d4190310540940780d014024040c107, 0x14c238430d41682704a0900f01b0340600b0150280440780e0120080015109, 0x2382500a1a82604a0881081402603c0680c014024019010d, 0x1b0d41602403806c0a01302003c070b10e, 0xca1a82602c0540980f01a030050a10f, 0x1141802c04c0780d0180280209116, 0x3704e0940d86a0a01282404005c0a81402203c070f11b, 0x658c903c0704121, 0x308410dc1380f01c0340608127, 0x558a703c0504129, 0x790ca1881b034044080712c, 0x821602403a0700a01301e038010a12e, 0x208210700a00f01c0340600a010008008c131, 0xa10820e00e01801c0107133, 0xb2124228780700b01502803c0700d018028008e136, 0x7b0c206c1b0300580707139, 0x14c248400600881001e0380489143, 0x3906e0d4190250440200088145, 0x8a1c0330600800780d018028020a146, 0xd21943c01e0300406147, 0xfe18c3604c0901186149, 0x8e10c028580900d81401e038068a14b, 0x3d0521f0250480841001802003c0700d014024020f14e, 0x480800d01702804c0807150, 0xde1881b03406008810018024018a151, 0x420c81301e0380486153, 0x1243906a0640a80f01c0200089154, 0x1a42904a0640a80f01c020008915a, 0x2707c0e00f01c034040715b, 0xb6164268120080006164, 0x1943404c0901180f01a0300509165, 0x1b0350660980b01502603c0509166, 0x1943402c0500980f01a0300509167, 0x3141f83904a0780e01a0300409168, 0xd86a0c41682804a0840708172, 0x2d84d0361004173, 0x9e1b8320600b0100140260400780c014020008e174, 0x18c3704e0981200f01c0300489176, 0x9206c3504c0740b81502203c070a17a, 0x3385304206c350620b4128240420680b815028038051017b, 0x308213980e01401e0380680c014008008c17c, 0x6c1902603c0705180, 0x14c2583704e0943505a0901001702a0500880f01c0240011181, 0x2504606c2001e0380507185, 0x8e1140f01a030050618b, 0x11c0d852080050518d, 0xa60941081b0d41882d04a0901081c03405c0a01301e038051218e, 0x11c2604a0900d01702c0540a09190, 0xed1c20043192, 0x284208780700605195, 0x304198230421e8340620b41202101e038048d196, 0x670d41882d04a0881087197, 0xed1ca014319a, 0x1e8350620b41502103a0700b81502803c070d19b, 0x1ac370600500800f01c028008919c, 0x120200380680b814020030000919d, 0x1582303604c018519e, 0x8e0942804c0941201702c0540a0a1a0, 0xf31da04c31a3, 0xa608c1081b0d4168250480600b81502603c070e1a5, 0x6e0c01382504005c0b01502803c0700d018028008f1a6, 0x3704e1682403a0700d01502803c070b1a8, 0x810c21a82604a0900b01502803c070b1aa, 0x6a0940b81602a0500880f018024018b1ac, 0x308050800e0140260400780e018028008c1b3, 0x2581b0d4130240460800e81a02e0580a81402203c07101b4, 0x2186a0b4128240300580a81402203c0700a01200800101b6, 0x5d08e10c1f03803c06071b7]
private def patchWords9_1 : List Nat := [0x820141c0280400780e018028008a1b8, 0xa613c250300540880f018024018a1b9, 0x1986a09c1281802e0540880f01c024010c1bb, 0x1cd39c01031c1, 0x590dc1b03506409c12871cd, 0xc61582804c0901181d02e0540a00f01c024010e1cf, 0x248391881601602a0500980f01c0340600a01000800901d3, 0xd01802704a0881001c02c0500780d018028008e1e3, 0x410bc1600f01c03406071ee, 0x3706a0c01382604a05c0901001e034060c211, 0x1142402c0500980f01a0300509216, 0x730c0138240400200087242, 0x821502101a028008624b, 0xe4128210dc190310600881001702803c0700d018020009124d, 0x18c3302c0500980f01c0300489257, 0xb61043e0760d8130625a, 0x3920282261, 0x28102aa083264, 0x6c5017b18326c, 0x6c3017b103273, 0x28902aa283279, 0x53d0274f8327a, 0x543027510327d, 0x392730227e, 0x3641c862084008528d]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x38a054078093a80086000, 0x2503c0703009, 0x6c1402003c070500b, 0x1401e038040400e, 0x760c41301c0240186011, 0xf01900f01c01c0106013, 0x1041781b0c80800f01c0240409015, 0x114210400680c011020028000901b, 0x1ec30864038010501c, 0xe284f06c0d00c0120200188025, 0x921040d83a0700a81401e038050a027, 0x650680981201400c0107028, 0x2a84a05c0a812018020018802a, 0x640680981201400c010702c, 0xf61943001000c0006038, 0xb61142001000c000603a, 0x4e0941102002e03c070703e, 0xf41682403a0540a01101e038048a041, 0x378360680600a0120200188044, 0x1141802804c0800f01c0280209046, 0x921142081e0300406048, 0x6508a120200360680c0150220400780e014024000f049, 0xea194208270361181a01e038050a04a, 0x2c8410700d81301e038010804b, 0xca1542282f04e06c1001e038050a055, 0xca0cc0887408c0b8140260480780a01200c010e05f, 0x4108c0e01b0260300187061, 0x9a06c250400740a81101e030018a06d, 0x8a0d41381b0e81982504605c0a81401e038050e06f, 0xf41d01d0340540a01101e038048a072, 0x214328a604c0185073, 0x380620600a81102003c0708074, 0x6e0c80b81502003c0707089, 0x3381b0740e01501e03803880ab, 0x2344281e03406050c3, 0x1d03506009c130250440680c80f01c020008d0d2, 0x2482f0dc1a8320540800d00f01c020008c0d4, 0xd4130250420580a81101e030048a0d6, 0x1b82f01e00c40d8, 0xb211c2081e03801060d9, 0xd21943081e03004060db, 0x1b83602e0580a81401e03806890df, 0x550c8180200360680600a012020018b0e3, 0x54350380600a81301e03801090e5, 0x5b08a1041e02603801870f1, 0xba1041d03803406060fd, 0x4f08e1142081e0380687100, 0x690ca0b43a06e0cc1502604a0540880f01c020008f106, 0x408610ac0d84109, 0x2b03606a0d00b01502803c0709115, 0x3d86f0ca0780c01000c0088117, 0x1342281e034060511b, 0x6309c1302401e0380487120, 0x740c0120200340640800c01000c008b122, 0xe417830020008512e, 0xaa11c370640c01006131, 0xb21542083c06c0706132, 0xa43806a0600b01501e0380489136, 0x3282f03c0680a01000c0088138, 0x16821038068413a, 0x9e1242281e0300406142, 0x2d84f08a1040c01000c0088143, 0x1641d0390640680c812018020018a14b, 0x1242286e0d81a82501e0300409163, 0x3083b05e08c3301e0380408168, 0x14c268b40e81c8360340640b0916f, 0x1e83b05e0780c01000c0088171]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 114 768 tree10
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
  checkChunk 12 4095 114 463 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 87626240 0 ps82 [(11, false)] 2536 c82_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c82_n12

private theorem c82_n12 (h0 : CheckpointCase_c82_n12.chunkGoal0) (h1 : CheckpointCase_c82_n12.chunkGoal1) (h2 : CheckpointCase_c82_n12.chunkGoal2) (h3 : CheckpointCase_c82_n12.chunkGoal3) (h4 : CheckpointCase_c82_n12.chunkGoal4) (h5 : CheckpointCase_c82_n12.chunkGoal5) (h6 : CheckpointCase_c82_n12.chunkGoal6) (h7 : CheckpointCase_c82_n12.chunkGoal7) (h8 : CheckpointCase_c82_n12.chunkGoal8) (h9 : CheckpointCase_c82_n12.chunkGoal9) (h10 : CheckpointCase_c82_n12.chunkGoal10) (h11 : CheckpointCase_c82_n12.chunkGoal11) : ReplayGoal 87626240 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps82) permsOK82) (by decide)
    (fun v => CheckpointCase_c82_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := CheckpointCase_c82_n12.chunkGoal0 ∧ CheckpointCase_c82_n12.chunkGoal1 ∧ CheckpointCase_c82_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c82_n12.chunkGoal3 ∧ CheckpointCase_c82_n12.chunkGoal4 ∧ CheckpointCase_c82_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c82_n12.chunkGoal6 ∧ CheckpointCase_c82_n12.chunkGoal7 ∧ CheckpointCase_c82_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c82_n12.chunkGoal9 ∧ CheckpointCase_c82_n12.chunkGoal10 ∧ CheckpointCase_c82_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨c82_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
