import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps49 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[1, 0, 3, 2, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK49 : ps49.all (permOK (FixedA 45434016)) = true := by decide +kernel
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

private def c49_n12_28input : List Nat := [0x2240010062002200c00420180080488011005002010a0040a0200821040100a080220110041022008104401100280200450044006008200c01008180204208040141008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0xa10020822004020c00814040100888020105004050100810820100504021008804081100808220108014020022804200300802060105002021008404041080801210108012020802404200280814008101801021008204020840830800082300010290002016000401c0008, 0x800c04040180801030102801020108204005040820108100821020024204100240810048100109020800a04001140818004102800820280104030020820104101020820104104100420810084100410820540002054000418400082280010188002015000401600082210010, 0x5400040540008184001022800202300040310008052001005400200580040070008089001022100200a1004082200800c4010401802040300401060080a0201004440200488041005008020a010021402014040404208080141010402202020440402088082005010008a020, 0x14040804208100141020402204020440802088102005020008a040800c08040181001030202801040108208005041020108200821040024208100241010048200109040800a08001141018004202800840280108030021020104201020840104108100421010084200410840, 0x2801100300220201044010208801041101004220100844004108805400080540010184002022800402300080310010052002005400400580080070010089002022100400a1008082201000c4020401804040300801060100a0202004440400488081005010020a0200214040, 0x40301001060200a0204004440800488101005020020a040021408014041004208200141040402208020441002088202005040008a080800c10040182001030402801080108210005042020108400821080024210100242010048400109080800a10001142018004402800880, 0x24220100244010048800109100800a200011440180048028009002801200300240201048010209001041201004240100848004109005400100540020184004022800802300100310020052004005400800580100070020089004022100800a1010082202000c40404018080, 0x580200070040089008022101000a1020082204000c4080401810040302001060400a0208004441000488201005040020a080021410014042004208400141080402210020442002088402005080008a100800c20040184001030802801100108220005044020108800821100, 0x11440100188008031000206200500240021048000a09004021200104240004848020049002009200021240100148000229003000a00500140050028006005004020a00204140020828020085002010a000821400a800400a800803080100230020031004005200800540100, 0x821800a800800a801003080200450040046008006201000a402000a804000b008000e010011202004420400142080104410001882008030400806080020c10014042000888400091080200a100041420004284002808800841100028220080444004088800411100400a200, 0x310801006100100c20004184002808800091100200a2000414400042880028090001412004022400204480020890000452000206400500280021050000a0a00082140080128008025000084a004005400008a800c0030014006000c00c00804180020830020086002010c00, 0x11021000604208020840204108008821000504208010840202108010421000884200050840006108400221020044200808840041108004221000244200028841000908100121000824200084842a00400230080031010005202000540400058080007010008902002088400, 0x888100051020101204002240800148100019021000a04080140800428100025020002a041000c08100181000830200086043000108140021044004208400840280108030021021004201200840140108018021040804204100840120108402021008404220040840108108, 0x4412000282400030484001090400212020042400808480041090001212000142420004482000890080112000822418002040a00408220081042010201402040180408108081009010200a020400c04082040810048102100820402104080210810022102000c2041004408, 0x280012030002411000480a000900a00120820024084004802800900300120110024012004800c0090804012040802404100480120090802012080402402080480210090801012080202402040480088090800812010102401020484002090200412020082401010480082090, 0x402042010408401081084008210401042010208400441084004210080842008108420011081002210100442008088400411080022210001442000188420009082001210100242004048400209080021210001242000148420005082000a10080142000828418000482800090, 0x80020c08004180400830010106000820c00024180002830400086040010c04002180400430040086000410c0c0008414001081400210180042088008405001080500210410042042008401401080180210088042009008400601084020210204042020808400901084010210, 0x10800c01100180120030014006001800c10080180810030082006002400c10040181008030041006004200c10020181004030040806002100c00220182002030100406008080c00810180022030001406080040c04008180401030020206001040c000881800050300006060, 0x20088401011080102210004442020048402009080041210002242000148400019082000a10080142002028400105080004a100005420800184040030804006100020c2060000c0a000180a000300c0006044000c02800180880030050006041000c042001801400300180060, 0x200448020089001011200082240004448000289000031204001240100248100029010005200800a40080148050010811002100a00420030084021010801202100140420018084020810800902104010420402084010410820042102008420081084004210800442104004420, 0x800830040086001010c00082180008230100026002004c000209806000480a000900a001200c00240440048028009008801200500240410048042009001401200180240088048005009000601204020240402048100209010041200408240021048100109002021204002240, 0x2022032024406400980c83008190411032012206408240c80848190019032040a06402140c82018190103032000e065400180012030008206001010c000031800005300200160100812008102403000180500030044006008400c00840180018030100806020040c02008180, 0x7053600006690000ce10001992000330c0006644000ce040019a0800328180064c0800c8910019112003202c006403800c98080192410032412006411400c80680194208032241006444200ca0240190148032203006401600ca1020194084032044806402900c9201019, 0x209005208a00a4034014a104029120805222100a501201480a4029101805200b00a5201014a102029408405204480a402901492010290c0205212040a480881480910290806052004c0a41804148208829009105204120a4042414800c8290205052010a0a4100c148081829, 0x411092012212408242480848490205092010a124100c248081849000709360000a7200014d2000298c0005384000a6480014c300029910005312000a7020014d040029484005218800a4250014a060029302005224400a44480149050029016005201c00a4c040149208029, 0x9400928180124c08024891004911200924140124038024980804924100924120124114024806804942080922410124442024a02404901480922030124016024a4020494204092810812408902480520492402092180412424082490110490122092100c1240098248300849, 0x40481120290224406044802c08948041128408225021044811208900a4112480422430084484810892022112100c22418044481048890109112040a224021444d800049c8000934800126300024e10004992000930c00126440024c480049c08009341001252100248620049, 0x2244124804824300904848120908064120c028240825048102a0900854136000227200044d2000898c001138400226480044c30008991001131200227020044d04008948401121880224250044a060089122011260202249040449048089045011201a02244820448884089, 0x70636000827200104d2002098c004138400826480104c30020991004131200827020104d04020948404121880824250104a06020930204122440824c041049208209209041208a0824034104a1042091208412221082501210480a4209101841200b0825201104a102209, 0x16006201c00c4c040189208031209006208a00c4034018a104031120806222100c501201880a4031101806200b00c5081018a042031022406201480c490081890110310122062004c0c41804188208831009106204120c4042418800c8310205062010a0c4100c188081831, 0x1480a22030144016028a10205140840a20448144029028920105120220a20244144009828830085104110a20122144082428808485100190a2040a144021428820185101030a2000e146c00018d200031860006322000c6820018a060031302006224400c44480189050031, 0x912220412444042488800c9110205222010a444100c88808191100072236000146900028c90005186000a32200147020028d04005140c00a26040144488028889005120a00a202c0144038028980805124100a24120144114028806805142080a22410144442028a024051, 0x91002238100446820088a060111302022224404444480889050111016022201c0444c040889208111209022208a0444034088a1041111208222221044501208880a4111101822200b0445081088a0421110224222014844490088890111110122222004c4441804888208911, 0xe082260210449042089048411045082201a1045082208890441111088228091044052208880c41100588220449044029208901141101228220c030441046088048c11020982202130440066088102c1100858220807044040e08d800111a4002238400446480088c300111, 0x4084142044828402905092010a10c02142120428480885080910a10806142004c28418045082088a100911420412284042450800c8a10205142010a284100c5080818a100071436001046480208c3004119100823810104503020898104111220822224104482820880b0411, 0x19242040a48402149082019210103242000e486c00050d2000a18600142908028431005084a00a140c0142604028448805088900a120a014202c028403805098080a12410142412028411405080680a14208142241028444205080a40a1101814200b0285201050a1020a1, 0x11202424140484058090807012130102424820484824090822812100d02428410484482090888412140482420290484406090802c12148042428408485021090811212100a424248044843008908481121202224202444842018908013121060124201224840824908084921, 0x2244420148884900910860122109024424044884048910840322100264420c028841045108048a21020944202128840065108102a2100854420806884040d108003a21a4002430c00486440090c480121c0802434100485210090862012109402428180484c080908910121, 0x109182003230402146080818c100071836000886900110c30022191004421880884250110a060221302044224408844481109050221016044201c0884c041109208221209044208a0884034110a1042211208442221088501211080a4221101844200b0885081110a042221, 0x9100183410030431006084a00c13020182244030444806090500c1016018201c0304c0406092080c1209018208a030403406089040c111081820290304406060802c0c14204182044830402906086010c10902182404430404886084030c100261820c0230402446081048c1, 0x45028201a05044820a08884141404828202905044060a0802c141480428281085040890a08052141240228218045042408a090111410122282100c5040098a08300941041128201225040824a080849410019282040a5040214a082019410103282000e506900060c3000c1, 0x41188201231040066208102c4100858820807104040e208003c41b00028390005069000a0c600141c20028324005061800a0c880141890028381005068200a0a4201410c4028212805050300a09810141122028222405048280a080b014100e028260205049040a09048141, 0xa4008838401106440220c480441a0808828181104c08220891044111208824141104058220807044130108824821104824220822844112088822211105012220880c44100588829009105081220a04244102248824805104240a2090114410122882100d104009a208300c41, 0x148a02900940408928092015010122a02100d4041046808048d010109a020207404001e80d04028148405026040a04488140807028130105024120a04052140880c28100585028108a0408914080522810c02502004ca041805408208a8101095020032a06c00220e400441, 0x10207200440e400181c8200839020107202020e402041c80088390009072000a0e4000c1cc480601b000a038401406480280c3005018900a03810140521028086205010940a028181404c0828090505010160a0201c1404c0428092085012090a0208a1404034280a104501, 0x810007222000e602001ca040039208007280800e411001c80a003900c007240400e440801c8110039012007201400e401801c9008039101007208200e402401c8028039400807220100e408201c8084039004807200300e500101c8102039008407200480e480081c8201039, 0x40080b2201016408202c808405900480b2003016500102c810205900840b2400416410082c808105900220b2000c16410042c810085901010b2010216400442c800485900050b2000616700001cd000039900007260000e610001c9200039820007284000e448001c8300039, 0x9152000a2a700002cd00005990000b2600016610002c920005982000b2840016448002c830005981000b2220016602002ca04005920800b2808016411002c80a005900c00b2404016440802c811005901200b2014016401802c900805910100b2082016402402c8028059, 0x408015241002a501005484200a9044015202802a440805481100a900a015200c02a480405488080a9041015201202a4014054a0040a9100815202102a4012054800c0a9400415210082a408105480420a9002415240042a420085482010a9010215208022a408045480408a9, 0x80445204088a40211148012229200245210048a41009148081229000645208028a40805148080a29008145200128a4001514e0000a9a00015320002a4c00054c4000a9480015308002a490005486000a9820015284002a448005483000a9810015222002a4240054c0400a9, 0x480045308008a49001148600229820045284008a44801148300229810045222008a4240114c040229408045241008a50101148420229044045202808a40301148810229022045202408a48041148808229009045200a08a50021148804229020845202108a4006114a002229, 0x81001922200324240064c0400c92080192108032403006488100c900a019200c032480406488080c904101920120324014064a0040c91008192021032420106481020c90084192004832480086484010c900061920802324001464e000229a00045320008a4c00114c400229, 0x6005121200a26020144904028908405122040a24028144900828910105120120a24402144800c28908045124004a24200944808128902015120102a24002544e0000c9a0001932000324c00064c4000c94800193080032490006486000c98200192840032448006483000c9, 0x400826220104c40820988084131004826200304c50010988102131008426200484c480089880811310022262000c4c41004988100931010126201024c40044988004931000526200064c7000144c80028930005131000a25200144c2002890c005130400a250801448900289, 0x2012a202025440204a8800895100092a2000a544000ca89800131240026304004c50800988900131060026222004c6020098a040131208026280804c411009880a013100c026240404c44080988110131012026201404c40180989008131101026208204c40240988028131, 0x11002a301005448200a8a02015104402a202805440300a8901015110202a204405440480a8805015100602a240205444040a8820815100902a200a05450020a8880415102082a202105440120a8800c15102042a201085440090a8900115101022a200445440018a88200951, 0x2208a20241144028228803045120108a22021144104228804845100508a28011144006228a00245100248a24005144040a28801145100068a208031440806288080c5100818a200231440026288002c5100038a32000544c000a8c20015124002a304005450800a88300151, 0x140a22404144408828880905110060a22402144440428882085114008a22021144401228890015110401a2204034440406888040d110011a220013444001688980045184008a24801145080228830045111008a30101145010228822045101408a201811448082288810451, 0x6005422200a8421015082202a120205422040a8408815080502a100605424020a8440415088042a102085420030a8400915090012a10022542000ca840805508080aa100815420022a840025508002aa100035426001444900288a1005110600a2302014444402888220511, 0x2400a8304015041802a0c0805411100a8212015048202a082205410140a8201815048082a081105410120a8200c15048042a088085410090a820031504200aa080815410022a82000d5041006a08100d410101a8201035040046a08004d410005a82000750640015098002a1, 0x4000aa240015444002a882005510200aa202015440202a880205510020aa200215440022a880025510002aa20003546000154a0002a920005522000aa420015482002a902005520200aa402015480202a900205520020aa400215480022a900025520002aa68002a09800541, 0x24038084007008800e001001c041c038043807010600e010c01c0018038082807008500e020801c0210038002007008300e010401c0008038080807008100e020001c02000380000070003006020400c00080180808030081006000200c040001804000300000064000551, 0x25c03808b007009600e022a01c025403800a807011400e012801c0050038089807009300e022401c0248038009007011100e012201c0440038048007001000e021e01c0438038086807008d00e021801c0230038006007010b00e011601c0428038045007010900e011201c, 0x2280480848090089012021002402200480838090087012020c02402180480030090105012010a024041004804200900040120206024020c0480018090102012010402400080480808090081012000202404000480400090000012003401c026403804c007001800e022e01c, 0x6404808c00900980120030024045c04804b8090096012012a024045004804a009011301201260240448048049009011101202200240240048008009010f012011e024003c048047009000e012021a0240234048006809010c01201180240030048085809008b0120214024, 0x42005800400b0087016020c02c021805800300b0105016010a02c001405804200b0083016000602c040805804100b0002016010202c000405804000b00240120246024028804809080900a0012013e024047804808e809009c0120136024046804800d00901190120132024, 0x48005801000b009f016023c02c047405804e00b011b016013402c026405804c00b0097016012c02c025405808a00b0113016022402c004805804880b0011016022002c024005808780b010e016011c02c043405804680b008c016021602c022c05808500b0109016011202c, 0x46006808b80d009601a012a034045006804980d009201a0122034004406808800d001001a011e034043806804680d010c01a0116034042806804480d008801a010e034041806804280d000501a0108034020c06808100d008201a0202034020406804000d000001a004202c, 0x42c07804500f010901e011203c042007804400f010701e010e03c041807804300f010501e000a03c041007804200f000401e020603c020c07800180f008201e020203c020407800080f010001e010003c008006808f80d009e01a013a034027006808d80d009a01a0132034, 0x2100880418110003022020404402080880010110101022010204404000880400110000022003203c026007800c00f011701e022c03c025407804a00f009301e022403c044407804800f008f01e001e03c043807800700f010d01e011a03c003407808600f008c01e001803c, 0x41c0980038130086026010a04c02100980818130003026020404c00080980808130081026020004c020009800881101100220020044023c088047011010d022011a0440034088086011008c0220018044022c08808501100890220210044021c0880430110085022000a044, 0x15026022804c024c0980490130012026022204c02440980088130090026002004c043c098047813008e026011a04c0430098085813010a026011404c04240980448130009026021004c]


namespace CheckpointCase_c49_n12_28
private def coreWords_0 : List Nat := [0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x1f01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1f01601c3, 0x1501e01c3, 0x1d0160243, 0x1f0160243, 0x130220243, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d0360443, 0x560842, 0x3f05a0843, 0x720842, 0x760842, 0x3f04e08c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3d07208c3, 0x3504e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x5609c2, 0x5e09c2, 0x7609c2, 0x560a42, 0x3d0620a43, 0x660a42, 0x3d06a0ac3, 0x350620bc3, 0x660bc2, 0x720bc2, 0x3d06a0c43, 0x3d0760c43, 0x760cc2, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3]
private def coreWords_1 : List Nat := [0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543]
private def coreWords_2 : List Nat := [0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xf71d63843, 0xfd1d63843, 0xff1d63843, 0xf91da3843, 0xff1da3843, 0xf91ee3843, 0xfd1f23843, 0xfd1f63843, 0xef1ce38c3]
private def coreWords_3 : List Nat := [0xff1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf91da38c3, 0xf31de38c3, 0xf91de38c3, 0xfd1f238c3, 0xf51ce3943, 0xf11d23943, 0xf91da3943, 0xfb1da3943, 0xff1da3943, 0xf51e23943, 0xf91ea3943, 0xf51d639c3, 0xf71d639c3, 0xff1d639c3, 0xf51de39c3, 0xfb1ee39c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf71e63bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0xfb1e63c43, 0xfd1f23d43, 0x558a10160044, 0x568a101a0044, 0x5c8a10320044, 0x5d8a10360044, 0x538a300e00c4, 0x548a301200c4, 0x568a301a00c4, 0x578a301e00c4, 0x598a302600c4, 0x5c8a303200c4, 0x5e8a303a00c4, 0x538a500e0144, 0x548a50120144, 0x568a501a0144, 0x588a50220144, 0x5a8a502a0144, 0x5d8a50360144, 0x558a701601c4, 0x578a701e01c4, 0x5a8a702a01c4, 0x5d8a703601c4, 0x558a90160244, 0x588a90220244, 0x598a90260244, 0x5f8a903e0244, 0x5a8ab02a02c4, 0x5e8ab03a02c4, 0x598ad0260344, 0x5c8ad0320344, 0x5d8ad0360344, 0x588af02203c4, 0x598af02603c4, 0x5a8af02a03c4, 0x5c8af03203c4, 0x598b10260444, 0x5a8b102a0444, 0x5d8b10360444, 0x5d8b303604c4, 0x5c8b50320544, 0x5e8bb03a06c4, 0x758e10160044, 0x768e101a0044, 0x7c8e10320044, 0x7d8e10360044, 0x738e300e00c4, 0x748e301200c4, 0x768e301a00c4, 0x7c8e303200c4, 0x7e8e303a00c4, 0x738e500e0144, 0x748e50120144, 0x768e501a0144, 0x7a8e502a0144, 0x758e701601c4, 0x778e701e01c4, 0x7d8e703601c4, 0x758e90160244, 0x788e90220244, 0x798e90260244, 0x7a8eb02a02c4, 0x7e8eb03a02c4, 0x798ed0260344, 0x7d8ed0360344, 0x788ef02203c4, 0x798ef02603c4, 0x7a8ef02a03c4, 0x7c8ef03203c4, 0x798f10260444, 0x7a8f102a0444, 0x7d8f10360444, 0x7d8f303604c4, 0x7c8f50320544, 0x7e8fb03a06c4, 0x4688105a0844, 0x971020843, 0x4e88107a0844, 0x4f88107e0844, 0x4388304e08c4, 0x4488305208c4, 0x4788305e08c4, 0x4988306608c4, 0x4c88307208c4, 0x4e88307a08c4, 0x4f88307e08c4, 0x4388504e0944, 0x448850520944, 0x4688505a0944]
private def coreWords_4 : List Nat := [0x488850620944, 0x4a88506a0944, 0x4c8850720944, 0x4d8850760944, 0x4f88507e0944, 0x4a88706a09c4, 0x9710e09c3, 0x4f88707e09c4, 0x488890620a44, 0x971120a43, 0x4e88907a0a44, 0x4f88907e0a44, 0x4a88b06a0ac4, 0x971160ac3, 0x4e88b07a0ac4, 0x4f88b07e0ac4, 0x4988d0660b44, 0x4c88d0720b44, 0x4d88d0760b44, 0x4f88d07e0b44, 0x4888f0620bc4, 0x4a88f06a0bc4, 0x9711e0bc3, 0x498910660c44, 0x4a89106a0c44, 0x4d8910760c44, 0x4e89107a0c44, 0x971260cc3, 0x4c8950720d44, 0x4e89507a0d44, 0x9912e0e43, 0x9b12e0ec3, 0x4e89907a0e44, 0x4e89b07a0ec4, 0x668c105a0844, 0xd71820843, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x668c505a0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x6a8c706a09c4, 0xd718e09c3, 0x6f8c707e09c4, 0x688c90620a44, 0xd71920a43, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0xd71960ac3, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x6a8cf06a0bc4, 0xd719e0bc3, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0xd71a60cc3, 0x6c8d50720d44, 0x6e8d507a0d44, 0xd91ae0e43, 0xdb1ae0ec3, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x3686109a1044, 0x3b8610ae1044, 0x3c8610b21044, 0x3d8610b61044, 0x3e8610ba1044, 0x3f8610be1044, 0x3386308e10c4, 0x3486309210c4, 0x3786309e10c4, 0x398630a610c4, 0x3c8630b210c4, 0x3e8630ba10c4, 0x3f8630be10c4, 0x3386508e1144, 0x348650921144, 0x3686509a1144, 0x388650a21144, 0x3a8650aa1144, 0x3c8650b21144, 0x3d8650b61144, 0x3f8650be1144, 0x3586709611c4, 0x3786709e11c4, 0x3a8670aa11c4, 0x3b8670ae11c4, 0x3d8670b611c4, 0x3f8670be11c4, 0x388690a21244, 0x398690a61244, 0x3b8690ae1244, 0x3e8690ba1244, 0x3f8690be1244, 0x3a86b0aa12c4, 0x3b86b0ae12c4, 0x3e86b0ba12c4, 0x3f86b0be12c4, 0x3986d0a61344]
private def coreWords_5 : List Nat := [0x3c86d0b21344, 0x3d86d0b61344, 0x3f86d0be1344, 0x3886f0a213c4, 0x3986f0a613c4, 0x3a86f0aa13c4, 0x3b86f0ae13c4, 0x3c86f0b213c4, 0x398710a61444, 0x3a8710aa1444, 0x3d8710b61444, 0x3e8710ba1444, 0x3b8730ae14c4, 0x3d8730b614c4, 0x3c8750b21544, 0x3e8750ba1544, 0x3c8770b215c4, 0x3d8770b615c4, 0x3e8790ba1644, 0x3e87b0ba16c4, 0x768e109a1044, 0x7c8e10b21044, 0x7d8e10b61044, 0x7f8e10be1044, 0x738e308e10c4, 0x748e309210c4, 0x778e309e10c4, 0x798e30a610c4, 0x7c8e30b210c4, 0x7f8e30be10c4, 0x738e508e1144, 0x748e50921144, 0x768e509a1144, 0x788e50a21144, 0x7c8e50b21144, 0x7d8e50b61144, 0x778e709e11c4, 0x7a8e70aa11c4, 0x7b8e70ae11c4, 0x7d8e70b611c4, 0x7f8e70be11c4, 0x788e90a21244, 0x798e90a61244, 0x7b8e90ae1244, 0x7e8e90ba1244, 0x7f8e90be1244, 0x7b8eb0ae12c4, 0x7e8eb0ba12c4, 0x7f8eb0be12c4, 0x798ed0a61344, 0x7c8ed0b21344, 0x788ef0a213c4, 0x798ef0a613c4, 0x7a8ef0aa13c4, 0x7c8ef0b213c4, 0x798f10a61444, 0x7c8f50b21544, 0x7e8f50ba1544, 0x7d8f70b615c4, 0x6b8c10ee1844, 0x6c8c10f21844, 0x6e8c10fa1844, 0x6f8c10fe1844, 0x6c8c30f218c4, 0x6f8c30fe18c4, 0x638c50ce1944, 0x648c50d21944, 0x668c50da1944, 0x688c50e21944, 0x6a8c50ea1944, 0x6c8c50f21944, 0x6d8c50f61944, 0x6f8c50fe1944, 0x6b8c70ee19c4, 0x6f8c70fe19c4, 0x698c90e61a44, 0x6b8c90ee1a44, 0x6e8c90fa1a44, 0x6f8c90fe1a44, 0x6e8cb0fa1ac4, 0x6f8cd0fe1b44, 0x688cf0e21bc4, 0x698cf0e61bc4, 0x6b8cf0ee1bc4, 0x698d10e61c44, 0x6a8d10ea1c44, 0x6d8d10f61c44, 0x6e8d10fa1c44, 0x6b8d30ee1cc4, 0x6d8d30f61cc4, 0x6c8d50f21d44, 0x6e8d50fa1d44, 0x6c8d70f21dc4, 0x6d8d70f61dc4, 0x6e8d90fa1e44, 0x6e8db0fa1ec4, 0x568a111a2044, 0x5b8a112e2044, 0x5f8a113e2044, 0x578a311e20c4, 0x588a51222144, 0x5a8a512a2144, 0x5d8a51362144, 0x5f8a713e21c4, 0x5e8a913a2244, 0x5f8a913e2244, 0x5f8ad13e2344, 0x588af12223c4, 0x5c8af13223c4, 0x5d8b11362444, 0x5d8b313624c4, 0x5e8b913a2644, 0x5e8bb13a26c4, 0x7d8ed1362344, 0x7f8ed13e2344, 0x6d8c11762844, 0x638c314e28c4, 0x638c514e2944, 0x6b8c716e29c4, 0x6b8cb16e2ac4]
private def coreWords_6 : List Nat := [0x698cd1662b44, 0x6e8d917a2e44, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0x600a8110100140086, 0x740a81101a0140086, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0x7c0e81a01e0340506, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0x901182000800c0006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006, 0xa8148200140240006, 0x941102100a0080086, 0x158220420080085, 0xa0128210100140086, 0xb41282101a0140086, 0x158280420200085, 0x1582a0420280085, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xa0130250100180286, 0xb41382501a01c0286, 0xb0140250180200286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0x1d8320620080085, 0xe01a8310100140086, 0xf41a83101a0140086, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086]
private def coreWords_7 : List Nat := [0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xdc1b03500e0180286, 0xf41b83501a01c0286, 0xf01c0350180200286, 0xf01c8350180240286, 0xf41e03501a0300286, 0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x11c2104000e0080006, 0x124210400120080006, 0x1202184001000c0006, 0x1242184001200c0006, 0x128248400140240006, 0x258420820080085, 0x1342284101a0140086, 0x258480820200085, 0x2584a0820280085, 0x1342504101a0280086, 0x11c2284200e0140106, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x2704b0840380105, 0x1182204300c0100186, 0x130220430180100186, 0x120230430100180186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x11c2304400e0180206, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206, 0x130248450180240286, 0x1382384601c01c0306, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705, 0x13c2684c01e0340606, 0x19c3106000e0080006, 0x1a4310600120080006, 0x1a43186001200c0006, 0x1a8348600140240006, 0x358620c20080085, 0x358680c20200085, 0x3586a0c20280085, 0x1b43506101a0280086, 0x1a4328620120140106, 0x1b83486201c0240106, 0x3706b0c40380105, 0x1983206300c0100186, 0x1b0320630180100186, 0x1a0330630100180186, 0x1b83306301c0180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x1b83486301c0240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x1b0348650180240286, 0x1b43606501a0300286, 0x1b83386601c01c0306, 0x358680cc0200305, 0x3586a0cc0280305, 0x3706b0cc0380305, 0x1bc3686701e0340386, 0x1bc3706701e0380386, 0x3786b0d003c0405, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x3786b0d403c0505, 0x1bc3686a01e0340506, 0x3786e0d603c0705, 0x1bc3686c01e0340606, 0x88108200240440806]
private def coreWords_8 : List Nat := [0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xa0128210300540886, 0xb41282103a0540886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xbc1682703e0740b86, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1682a03e0740d06, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xfc1e83703e0740b86, 0xfc1f03703e0780b86, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1e83a03e0740d06, 0xfc1e83c03e0740e06, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782c85203c0640906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1602b0530300580986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86]
private def coreWords_9 : List Nat := [0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x17c2e85703e0740b86, 0x17c2f05703e0780b86, 0x17c2e05803e0700c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0x17c2f05903e0780c86, 0x17c2e85a03e0740d06, 0x17c2e85c03e0740e06, 0x1e0388700300440806, 0x1e8388700340440806, 0x1dc3907002e0480806, 0x1e4390700320480806, 0x1d03987002804c0806, 0x1e03987003004c0806, 0x1e43987003204c0806, 0x1dc3a07002e0500806, 0x1e83a0700340500806, 0x1e83c8700340640806, 0x1e03a8710300540886, 0x1f43a87103a0540886, 0x1dc3a87202e0540906, 0x1e43a8720320540906, 0x1d83a07302c0500986, 0x1f03a0730380500986, 0x1e03b0730300580986, 0x1f83b07303c0580986, 0x1f03c0730380600986, 0x1f03c8730380640986, 0x1f83c87303c0640986, 0x1dc3b07402e0580a06, 0x1e83b0740340580a06, 0x1f43b87403a05c0a06, 0x1f43d07403a0680a06, 0x1f43e07403a0700a06, 0x1dc3b07502e0580a86, 0x1e03b0750300580a86, 0x1f43b87503a05c0a86, 0x1f03c0750380600a86, 0x1f03c8750380640a86, 0x1f43e07503a0700a86, 0x1f83b87603c05c0b06, 0x1fc3f07703e0780b86, 0x1fc3e07803e0700c06, 0x1fc3d07903e0680c86, 0x1fc3e07903e0700c86, 0x1fc3e87c03e0740e06, 0x108208400440841006, 0x120208400500841006, 0x128208400540841006, 0x11c2104004e0881006, 0x124210400520881006, 0x1102184004808c1006, 0x1202184005008c1006, 0x1242184005208c1006, 0x11c2204004e0901006, 0x128220400540901006, 0x128248400540a41006, 0x1142104104a0881086, 0x12c210410560881086, 0x120228410500941086, 0x1342284105a0941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1342504105a0a81086, 0x11c2284204e0941106, 0x124228420520941106, 0x1382384205c09c1106, 0x1382484205c0a41106, 0x1382584205c0ac1106, 0x1182204304c0901186, 0x130220430580901186, 0x120230430500981186, 0x130240430580a01186, 0x130248430580a41186, 0x1382484305c0a41186, 0x11c2304404e0981206, 0x128230440540981206, 0x1342384405a09c1206, 0x1342504405a0a81206, 0x1342604405a0b01206, 0x11c2304504e0981286, 0x120230450500981286, 0x1342384505a09c1286, 0x130240450580a01286, 0x130248450580a41286, 0x1342604505a0b01286, 0x1382384605c09c1306, 0x12c240460560a01306, 0x12c250460560a81306, 0x1382584605c0ac1306, 0x13c2504905e0a81486, 0x13c2684a05e0b41506, 0x13c2684c05e0b41606, 0x148288500440841006, 0x160288500500841006, 0x168288500540841006, 0x15c2905004e0881006, 0x164290500520881006, 0x1502985004808c1006, 0x1602985005008c1006, 0x1642985005208c1006, 0x15c2a05004e0901006, 0x1682c8500540a41006, 0x1542905104a0881086, 0x16c290510560881086, 0x1602a8510500941086, 0x1742a85105a0941086, 0x16c2c0510560a01086, 0x16c2d0510560a81086, 0x1742d05105a0a81086, 0x15c2a85204e0941106, 0x1642a8520520941106, 0x1782b85205c09c1106, 0x1782c85205c0a41106, 0x1782d85205c0ac1106]
private def coreWords_10 : List Nat := [0x1582a05304c0901186, 0x1702a0530580901186, 0x1602b0530500981186, 0x1782b05305c0981186, 0x1702c0530580a01186, 0x1702c8530580a41186, 0x1782c85305c0a41186, 0x15c2b05404e0981206, 0x1682b0540540981206, 0x1742b85405a09c1206, 0x1742d05405a0a81206, 0x1742e05405a0b01206, 0x15c2b05504e0981286, 0x1602b0550500981286, 0x1742b85505a09c1286, 0x1702c0550580a01286, 0x1702c8550580a41286, 0x1742e05505a0b01286, 0x1782b85605c09c1306, 0x16c2c0560560a01306, 0x16c2d0560560a81306, 0x1782d85605c0ac1306, 0x17c2e85705e0b41386, 0x17c2f05705e0b81386, 0x17c2d85805e0ac1406, 0x17c2e05805e0b01406, 0x17c2d05905e0a81486, 0x17c2e85a05e0b41506, 0x188308600440841006, 0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1a4310600520881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1b43286105a0941086, 0x1ac340610560a01086, 0x1ac350610560a81086, 0x1b43506105a0a81086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1b83486205c0a41106, 0x1983206304c0901186, 0x1b0320630580901186, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0340630580a01186, 0x1b0348630580a41186, 0x1b83486305c0a41186, 0x19c3306404e0981206, 0x1a8330640540981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x19c3306504e0981286, 0x1a0330650500981286, 0x1b43386505a09c1286, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1ac340660560a01306, 0x1ac350660560a81306, 0x1bc3606805e0b01406, 0x1bc3506905e0a81486, 0x1bc3686a05e0b41506, 0x1bc3686c05e0b41606, 0x108208400640c41806, 0x120208400700c41806, 0x11c2104006e0c81806, 0x110218400680cc1806, 0x120218400700cc1806, 0x124218400720cc1806, 0x11c2204006e0d01806, 0x128248400740e41806, 0x1142104106a0c81886, 0x12c210410760c81886, 0x120228410700d41886, 0x1342284107a0d41886, 0x12c240410760e01886, 0x12c250410760e81886, 0x11c2284206e0d41906, 0x124228420720d41906, 0x1382484207c0e41906, 0x1182204306c0d01986, 0x130220430780d01986, 0x120230430700d81986, 0x130240430780e01986, 0x130248430780e41986, 0x11c2304406e0d81a06, 0x128230440740d81a06, 0x1342384407a0dc1a06, 0x1342504407a0e81a06, 0x1342604407a0f01a06, 0x11c2304506e0d81a86, 0x120230450700d81a86, 0x1342384507a0dc1a86, 0x130240450780e01a86, 0x130248450780e41a86, 0x1342604507a0f01a86, 0x12c240460760e01b06, 0x12c250460760e81b06, 0x13c2684707e0f41b86, 0x13c2604807e0f01c06, 0x13c2504907e0e81c86, 0x13c2684a07e0f41d06, 0x148288500640c41806, 0x160288500700c41806, 0x168288500740c41806, 0x15c2905006e0c81806, 0x164290500720c81806, 0x150298500680cc1806]
private def coreWords_11 : List Nat := [0x160298500700cc1806, 0x164298500720cc1806, 0x15c2a05006e0d01806, 0x1682a0500740d01806, 0x1682c8500740e41806, 0x1542905106a0c81886, 0x16c290510760c81886, 0x1602a8510700d41886, 0x1742a85107a0d41886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x1742d05107a0e81886, 0x15c2a85206e0d41906, 0x1642a8520720d41906, 0x1782b85207c0dc1906, 0x1782d85207c0ec1906, 0x1582a05306c0d01986, 0x1702a0530780d01986, 0x1602b0530700d81986, 0x1782b05307c0d81986, 0x1702c0530780e01986, 0x1702c8530780e41986, 0x15c2b05406e0d81a06, 0x1682b0540740d81a06, 0x1742b85407a0dc1a06, 0x1742d05407a0e81a06, 0x1742e05407a0f01a06, 0x15c2b05506e0d81a86, 0x1602b0550700d81a86, 0x1742b85507a0dc1a86, 0x1702c0550780e01a86, 0x1702c8550780e41a86, 0x1742e05507a0f01a86, 0x1782b85607c0dc1b06, 0x16c2c0560760e01b06, 0x16c2d0560760e81b06, 0x1782d85607c0ec1b06, 0x17c2e85707e0f41b86, 0x17c2f05707e0f81b86, 0x17c2d85807e0ec1c06, 0x17c2e05807e0f01c06, 0x17c2d05907e0e81c86, 0x17c2e05907e0f01c86, 0x17c2f05907e0f81c86, 0x17c2d85a07e0ec1d06, 0x17c2e85a07e0f41d06, 0x17c2f05b07e0f81d86, 0x17c2e85c07e0f41e06, 0x1c8388700640c41806, 0x1e0388700700c41806, 0x1e8388700740c41806, 0x1dc3907006e0c81806, 0x1e4390700720c81806, 0x1d0398700680cc1806, 0x1dc3a07006e0d01806, 0x1e83a0700740d01806, 0x1e83c8700740e41806, 0x1d43907106a0c81886, 0x1ec390710760c81886, 0x1e03a8710700d41886, 0x1f43a87107a0d41886, 0x1ec3c0710760e01886, 0x1f43d07107a0e81886, 0x1e43a8720720d41906, 0x1f83b87207c0dc1906, 0x1f83c87207c0e41906, 0x1f83d87207c0ec1906, 0x1d83a07306c0d01986, 0x1f03a0730780d01986, 0x1f83b07307c0d81986, 0x1f03c0730780e01986, 0x1f03c8730780e41986, 0x1e83b0740740d81a06, 0x1f43b87407a0dc1a06, 0x1f43d07407a0e81a06, 0x1f43e07407a0f01a06, 0x1dc3b07506e0d81a86, 0x1e03b0750700d81a86, 0x1f43b87507a0dc1a86, 0x1f03c0750780e01a86, 0x1f03c8750780e41a86, 0x1f43e07507a0f01a86, 0x1f83b87607c0dc1b06, 0x1fc3e87707e0f41b86, 0x1fc3d87807e0ec1c06, 0x1fc3e07807e0f01c06, 0x1fc3f07907e0f81c86, 0x1fc3e87a07e0f41d06, 0x1fc3f07b07e0f81d86, 0x1fc3e87c07e0f41e06, 0x1903186008810c2006, 0x1a03186009010c2006, 0x1a8320600941102006, 0x1a8348600941242006, 0x1943106108a1082086, 0x1ac350610961282086, 0x19c3286208e1142106, 0x1a4328620921142106, 0x1b83386209c11c2106, 0x1983206308c1102186, 0x1b0320630981102186, 0x1a0330630901182186, 0x1b43386409a11c2206, 0x1b43606409a1302206, 0x19c3306508e1182286, 0x1b0348650981242286, 0x1b43606509a1302286, 0x1b83586609c12c2306, 0x1bc3686709e1342386, 0x1c8388700a41442806, 0x1e0388700b01442806, 0x1e0398700b014c2806, 0x1dc3a0700ae1502806, 0x1e83a0700b41502806, 0x1ec390710b61482886, 0x1e03a8710b01542886, 0x1f43d0710ba1682886, 0x1e43a8720b21542906, 0x1f83d8720bc16c2906, 0x1e03b0730b01582986]
private def coreWords_12 : List Nat := [0x1f83c8730bc1642986, 0x1dc3b0740ae1582a06, 0x1e83b0740b41582a06, 0x1f43b8740ba15c2a06, 0x1f43d0740ba1682a06, 0x1f43e0740ba1702a06, 0x1dc3b0750ae1582a86, 0x1e03b0750b01582a86, 0x1f43b8750ba15c2a86, 0x1f43e0750ba1702a86, 0x1f83b8760bc15c2b06, 0x1ec3c0760b61602b06, 0x1ec3d0760b61682b06, 0x1f83d8760bc16c2b06, 0x1fc3f0770be1782b86, 0x1fc3d8780be16c2c06, 0x1fc3d0790be1682c86, 0x1fc3e0790be1702c86, 0x1fc3f0790be1782c86, 0x1fc3e87c0be1742e06, 0x1fc3d8780de1ac3406, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa4100190200240006, 0xa81001a0200280006, 0x88108120220080086, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0xb41081d0220340086, 0x94110150240140106, 0x9c1101702401c0106, 0xa4110190240240106, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0x9c1281702a01c0286, 0xa01281802a0200286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0xb41501d0340340506, 0xbc1501f03403c0506, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xd0180140200100006, 0xdc1801702001c0006, 0xe0180180200200006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0xf41881d0220340086, 0xdc1901702401c0106, 0xe4190190240240106, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286, 0xe01a81802a0200286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xf41a81d02a0340286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486]
private def coreWords_13 : List Nat := [0xf41d01d0340340506, 0xfc1d01f03403c0506, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x108200220400080006, 0x10c2002304000c0006, 0x11c2002704001c0006, 0x124200290400240006, 0x1282002a0400280006, 0x120208280420200086, 0x1282082a0420280086, 0x258410560840085, 0x1342082d0420340086, 0x114210250440140106, 0x11c2102704401c0106, 0x124210290440240106, 0x258420560880105, 0x1382102e0440380106, 0x110218240460100186, 0x118218260460180186, 0x120218280460200186, 0x1302182c0460300186, 0x1382182e0460380186, 0x118220260480180206, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1342202d0480340206, 0x1182282604a0180286, 0x11c2282704a01c0286, 0x1242282904a0240286, 0x1302282c04a0300286, 0x1202302804c0200306, 0x1282302a04c0280306, 0x258460560980305, 0x1382302e04c0380306, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x258480560a00405, 0x1302402c0500300406, 0x13c2402f05003c0406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x13c2482f05203c0486, 0x2584a0560a80505, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x2704b05c0ac0705, 0x2784b05e0ac0785, 0x1342602d0580340606, 0x13c2602f05803c0606, 0x13c2682f05a03c0686, 0x13c2702f05c03c0706, 0x188300220400080006, 0x18c3002304000c0006, 0x19c3002704001c0006, 0x1a0300280400200006, 0x1a4300290400240006, 0x1a83002a0400280006, 0x188308220420080086, 0x1a0308280420200086, 0x1a83082a0420280086, 0x358610560840085, 0x1b43082d0420340086, 0x194310250440140106, 0x19c3102704401c0106, 0x1a4310290440240106, 0x358620560880105, 0x1b83102e0440380106, 0x190318240460100186, 0x1a0318280460200186, 0x1a4318290460240186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x198320260480180206, 0x19c3202704801c0206, 0x1b03202c0480300206, 0x1b43202d0480340206, 0x1a03282804a0200286, 0x1a43282904a0240286, 0x1b03282c04a0300286, 0x19c3302704c01c0306, 0x1a03302804c0200306, 0x1a83302a04c0280306, 0x358660560980305, 0x1b83302e04c0380306, 0x1b43382d04e0340386, 0x1b83382e04e0380386, 0x1bc3382f04e03c0386, 0x358680560a00405, 0x1b03402c0500300406, 0x1bc3402f05003c0406, 0x1a83482a0520280486, 0x1b03482c0520300486, 0x1b83482e0520380486, 0x1bc3482f05203c0486, 0x3586a0560a80505, 0x1b43502d0540340506, 0x1bc3502f05403c0506, 0x3706b05c0ac0705, 0x3786b05e0ac0785, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x1bc3682f05a03c0686, 0x1bc3702f05c03c0706, 0x108200320600080006, 0x1282003a0600280006, 0x108208320620080086, 0x258410760c40085, 0x1342083d0620340086, 0x114210350640140106, 0x11c2103706401c0106, 0x124210390640240106, 0x258420760c80105, 0x120218380660200186, 0x1302183c0660300186]
private def coreWords_14 : List Nat := [0x1382183e0660380186, 0x118220360680180206, 0x11c2203706801c0206, 0x1282203a0680280206, 0x1302203c0680300206, 0x1342203d0680340206, 0x1182283606a0180286, 0x11c2283706a01c0286, 0x1302283c06a0300286, 0x11c2303706c01c0306, 0x258460760d80305, 0x1342383d06e0340386, 0x13c2383f06e03c0386, 0x258480760e00405, 0x1302403c0700300406, 0x13c2403f07003c0406, 0x1282483a0720280486, 0x1302483c0720300486, 0x1382483e0720380486, 0x13c2483f07203c0486, 0x2584a0760e80505, 0x1342503d0740340506, 0x13c2503f07403c0506, 0x2704b07c0ec0705, 0x2784b07e0ec0785, 0x1342603d0780340606, 0x13c2603f07803c0606, 0x13c2683f07a03c0686, 0x13c2703f07c03c0706, 0x18c3004308000c0006, 0x19c3004708001c0006, 0x1a4300490800240006, 0x1a0308480820200086, 0x358610961040085, 0x1b43084d0820340086, 0x358620961080105, 0x190318440860100186, 0x1b03184c0860300186, 0x19c3204708801c0206, 0x1b03204c0880300206, 0x1b43204d0880340206, 0x19c3284708a01c0286, 0x1b03284c08a0300286, 0x358660961180305, 0x1b43384d08e0340386, 0x1bc3384f08e03c0386, 0x358680961200405, 0x1a83484a0920280486, 0x1b03484c0920300486, 0x1b83484e0920380486, 0x1bc3484f09203c0486, 0x3586a0961280505, 0x1bc3504f09403c0506, 0x3706b09c12c0705, 0x3786b09e12c0785, 0x1b43604d0980340606, 0x1bc3604f09803c0606, 0x1bc3704f09c03c0706, 0x144280210400440806, 0x148280220400480806, 0x14c2802304004c0806, 0x150280240400500806, 0x15c2802704005c0806, 0x160280280400600806, 0x164280290400640806, 0x1682802a0400680806, 0x148288220420480886, 0x154288250420540886, 0x160288280420600886, 0x1742882d0420740886, 0x154290250440540906, 0x15c2902704405c0906, 0x164290290440640906, 0x1782902e0440780906, 0x150298240460500986, 0x158298260460580986, 0x160298280460600986, 0x164298290460640986, 0x1702982c0460700986, 0x1782982e0460780986, 0x1582a0260480580a06, 0x15c2a02704805c0a06, 0x1682a02a0480680a06, 0x1702a02c0480700a06, 0x1742a02d0480740a06, 0x1582a82604a0580a86, 0x15c2a82704a05c0a86, 0x1602a82804a0600a86, 0x1642a82904a0640a86, 0x1702a82c04a0700a86, 0x1742a82d04a0740a86, 0x15c2b02704c05c0b06, 0x1602b02804c0600b06, 0x1682b02a04c0680b06, 0x1782b02e04c0780b06, 0x1742b82d04e0740b86, 0x1782b82e04e0780b86, 0x17c2b82f04e07c0b86, 0x1702c02c0500700c06, 0x1682c82a0520680c86, 0x1702c82c0520700c86, 0x1782c82e0520780c86, 0x17c2c82f05207c0c86, 0x1742d02d0540740d06, 0x1742e02d0580740e06, 0x144280310600440806, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806, 0x15c2803706005c0806, 0x160280380600600806, 0x164280390600640806, 0x1682803a0600680806, 0x148288320620480886, 0x154288350620540886, 0x160288380620600886, 0x1742883d0620740886, 0x154290350640540906, 0x15c2903706405c0906, 0x164290390640640906]
private def coreWords_15 : List Nat := [0x150298340660500986, 0x158298360660580986, 0x160298380660600986, 0x164298390660640986, 0x1702983c0660700986, 0x1782983e0660780986, 0x1582a0360680580a06, 0x15c2a03706805c0a06, 0x1682a03a0680680a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86, 0x15c2a83706a05c0a86, 0x1602a83806a0600a86, 0x1642a83906a0640a86, 0x1702a83c06a0700a86, 0x1742a83d06a0740a86, 0x15c2b03706c05c0b06, 0x1602b03806c0600b06, 0x1682b03a06c0680b06, 0x1782b03e06c0780b06, 0x1742b83d06e0740b86, 0x17c2b83f06e07c0b86, 0x1702c03c0700700c06, 0x1682c83a0720680c86, 0x1782c83e0720780c86, 0x17c2c83f07207c0c86, 0x1742d03d0740740d06, 0x17c2d03f07407c0d06, 0x1742e03d0780740e06, 0x17c2e03f07807c0e06, 0x1c4380310600440806, 0x1c8380320600480806, 0x1cc3803306004c0806, 0x1d0380340600500806, 0x1dc3803706005c0806, 0x1e0380380600600806, 0x1e4380390600640806, 0x1e83803a0600680806, 0x1c8388320620480886, 0x1d4388350620540886, 0x1e0388380620600886, 0x1f43883d0620740886, 0x1d4390350640540906, 0x1f83903e0640780906, 0x1d0398340660500986, 0x1f83983e0660780986, 0x1d83a0360680580a06, 0x1dc3a03706805c0a06, 0x1e83a03a0680680a06, 0x1f03a03c0680700a06, 0x1f43a03d0680740a06, 0x1d83a83606a0580a86, 0x1dc3a83706a05c0a86, 0x1e03a83806a0600a86, 0x1e43a83906a0640a86, 0x1f03a83c06a0700a86, 0x1f43a83d06a0740a86, 0x1dc3b03706c05c0b06, 0x1e03b03806c0600b06, 0x1e83b03a06c0680b06, 0x1f83b03e06c0780b06, 0x1fc3b83f06e07c0b86, 0x1f03c03c0700700c06, 0x1e83c83a0720680c86, 0x1f83c83e0720780c86, 0x1f43d03d0740740d06, 0x1fc3d03f07407c0d06, 0x1f43e03d0780740e06, 0x1c8380520a00480806, 0x1cc380530a004c0806, 0x1d0380540a00500806, 0x1dc380570a005c0806, 0x1e0380580a00600806, 0x1e4380590a00640806, 0x1e83805a0a00680806, 0x1f43885d0a20740886, 0x1d8398560a60580986, 0x1e0398580a60600986, 0x1f83985e0a60780986, 0x1e83a05a0a80680a06, 0x1f03a05c0a80700a06, 0x1f43a05d0a80740a06, 0x1d83a8560aa0580a86, 0x1e03a8580aa0600a86, 0x1e43a8590aa0640a86, 0x1f43a85d0aa0740a86, 0x1e03b0580ac0600b06, 0x1e83b05a0ac0680b06, 0x1f03c05c0b00700c06, 0x1fc3c05f0b007c0c06, 0x1e83c85a0b20680c86, 0x1f83c85e0b20780c86, 0x1f43d05d0b40740d06, 0x1f43e05d0b80740e06, 0x184300410800841006, 0x188300420800881006, 0x18c3004308008c1006, 0x190300440800901006, 0x19c3004708009c1006, 0x1a0300480800a01006, 0x1a4300490800a41006, 0x188308420820881086, 0x194308450820941086, 0x1b43084d0820b41086, 0x194310450840941106, 0x190318440860901186, 0x1a4318490860a41186, 0x1b03184c0860b01186, 0x1b03204c0880b01206, 0x1b43204d0880b41206, 0x1983284608a0981286, 0x19c3284708a09c1286, 0x1a43284908a0a41286, 0x1b03284c08a0b01286, 0x1b43284d08a0b41286, 0x1a83304a08c0a81306, 0x1ac3304b08c0ac1306, 0x1b03404c0900b01406, 0x1a83484a0920a81486]
private def coreWords_16 : List Nat := [0x1b43604d0980b41606, 0x1bc3604f0980bc1606, 0x1c4380510a00c41806, 0x1c8380520a00c81806, 0x1cc380530a00cc1806, 0x1d0380540a00d01806, 0x1dc380570a00dc1806, 0x1e0380580a00e01806, 0x1e4380590a00e41806, 0x1e83805a0a00e81806, 0x1c8388520a20c81886, 0x1d4388550a20d41886, 0x1e0388580a20e01886, 0x1ec3885b0a20ec1886, 0x1d0398540a60d01986, 0x1dc3a0570a80dc1a06, 0x1f03a05c0a80f01a06, 0x1f43a05d0a80f41a06, 0x1d83a8560aa0d81a86, 0x1e03a8580aa0e01a86, 0x1e43a8590aa0e41a86, 0x1f43a85d0aa0f41a86, 0x1dc3b0570ac0dc1b06, 0x1e03b0580ac0e01b06, 0x1e83b05a0ac0e81b06, 0x1f43b85d0ae0f41b86, 0x1ec3c05b0b00ec1c06, 0x1f03c05c0b00f01c06, 0x1fc3c05f0b00fc1c06, 0x1e83c85a0b20e81c86, 0x1fc3c85f0b20fc1c86, 0x1f43d05d0b40f41d06, 0x1f43e05d0b80f41e06, 0x1fc3e85f0ba0fc1e86, 0x600800800004, 0x610820840084, 0x620840880104, 0x6308608c0184, 0x640880900204, 0x6508a0940284, 0x6608c0980304, 0x6708e09c0384, 0x680900a00404, 0x690920a40484, 0x6a0940a80504, 0xd612c1583, 0x6c0980b00604, 0x6d09a0b40684, 0x6e09c0b80704, 0x6f09e0bc0784, 0x700a00c00804, 0x710a20c40884, 0x720a40c80904, 0x730a60cc0984, 0x740a80d00a04, 0x750aa0d40a84, 0x760ac0d80b04, 0x770ae0dc0b84, 0x780b00e00c04, 0x790b20e40c84, 0x7a0b40e80d04, 0x7c0b80f00e04, 0x7d0ba0f40e84, 0x7e0bc0f80f04, 0x7f0be0fc0f84, 0x3e0f82, 0x10007c0783, 0x3f03e4003, 0x10103a0f03, 0x809020780704, 0x8083d03a4084, 0x1030360e83, 0x8183b0364104, 0x1050320e03, 0x3a0682, 0x1fe0380683, 0x1d0367f83, 0xffa000380684, 0xff81d0368004, 0x4020642, 0x2014040603, 0x2034080603, 0x20502a0483, 0x102a060280484, 0x1028150268184, 0x103a080280484, 0x1038150268204, 0x20901a0283, 0x104a0a0180284, 0x10480d0168284, 0x105a0c0180284, 0x10580d0168304, 0x20d0120103, 0x106a0e0100104, 0x10680900a8384, 0x20f00e0083, 0x107a1000c0084, 0x1078070068404, 0x108a120100104, 0x10880900a8484, 0x109a1400c0084, 0x1098070068504, 0x21507a0e83, 0x10aa160780e84, 0x10a83d0768584, 0x10ba180780e84, 0x10b83d0768604, 0x2190728683, 0x21b0728703, 0x21d06a0c83, 0x10ea1e0680c84, 0x10e8350668784, 0x10fa200680c84, 0x10f8350668804, 0x22105a0a83, 0x110a220580a84, 0x11082d0568884, 0x111a240580a84, 0x11182d0568904, 0x2250520903]
private def coreWords_17 : List Nat := [0x112a260500904, 0x11282904a8984, 0x22704e0883, 0x113a2804c0884, 0x1138270468a04, 0x114a2a0500904, 0x11482904a8a84, 0x115a2c04c0884, 0x1158270468b04, 0x22d0ba1683, 0x116a2e0b81684, 0x117a300b81684, 0x2310b21583, 0x3e0402, 0x2bc03c0403, 0x1f022af03, 0x2bd03a0083, 0x15eabe0380084, 0x15e81d006af84, 0x2bf0360183, 0x15fac00340184, 0x15f81b00eb004, 0x2c102a0303, 0x160ac20280304, 0x16081501ab084, 0x2c30260283, 0x161ac40240284, 0x161813016b104, 0x162ac603c0404, 0x16281f022b184, 0x2c701e0003, 0x163ac801c0004, 0x16380f002b204, 0x164aca0280304, 0x16481501ab284, 0x165acc0240284, 0x165813016b304, 0x166ace0340184, 0x16681b00eb384, 0x167ad00380084, 0x16781d006b404, 0x168ad201c0004, 0x16880f002b484, 0x2d307e0c03, 0x169ad407c0c04, 0x16983f062b504, 0x2d507a0883, 0x16aad60780884, 0x16a83d046b584, 0x2d70760983, 0x16bad80740984, 0x2d906a0b03, 0x16cada0680b04, 0x16c83505ab684, 0x2db0660a83, 0x16dadc0640a84, 0x16d833056b704, 0x16e83f062b784, 0x16fae005c0804, 0x16f82f042b804, 0x170ae20680b04, 0x17083505ab884, 0x171ae40640a84, 0x171833056b904, 0x172ae60740984, 0x173ae80780884, 0x174aea05c0804, 0x17482f042ba84, 0x2eb0be1403, 0x175aec0bc1404, 0x17585f0a2bb04, 0x2ed0ba1083, 0x176aee0b81084, 0x17685d086bb84, 0x2ef0b61183, 0x17785b08ebc04, 0x178af20a81304, 0x179af40a41284, 0x17a85f0a2bd84, 0x17b84f082be04, 0x17cafa0a81304, 0x17dafc0a41284, 0x17e85b08ebf84, 0x17fb000b81084, 0x18084f082c084, 0x3030fe1c03, 0x37a03c0403, 0x37b03a0183, 0x1bdb7c0380184, 0x37d0360083, 0x1beb7e0340084, 0x1be81b006df84, 0x6fe0642, 0x37f7000603, 0x3817040603, 0x38302a0283, 0x1c1b840280284, 0x1c1815016e104, 0x3850260303, 0x1c2b860240304, 0x1c281301ae184, 0x1c3b8803c0404, 0x38901e0003, 0x1c480f002e284, 0x1c5b8c0240304, 0x1c581301ae304, 0x1c6815016e384, 0x1c7b900100104, 0x1c780900ae404, 0x1c8b920380184, 0x1c9b940100104, 0x1c980900ae504, 0x1cab960340084, 0x1ca81b006e584, 0x1cb80f002e604, 0x1ccb9a07c0c04, 0x1cc83f062e684, 0x39b07a0983, 0x1cdb9c0780984, 0x39d0760883]
private def coreWords_18 : List Nat := [0x1ce83b046e784, 0x39f072e803, 0x3a1072e883, 0x1d1ba40680a84, 0x1d2ba60640b04, 0x1d3ba807c0c04, 0x1d4baa05c0804, 0x1d5bac0640b04, 0x1d6bae0680a84, 0x1d782904aec04, 0x1d8bb20780984, 0x1d982904aed04, 0x1da83b046ed84, 0x1dbbb805c0804, 0x3b90be1403, 0x1dc85f0a2ee84, 0x3bb0ba1183, 0x3e0382, 0x47803c0383, 0x23cc7a0380684, 0x23c81d0371e84, 0x23dc7c0380684, 0x23d81d0371f04, 0x23ec7e0300104, 0x47f9000203, 0x48102a0303, 0x240c820280304, 0x2418130172104, 0x242c860200004, 0x243c8803c0384, 0x244c8a0280304, 0x2458130172304, 0x48d91c0203, 0x2478070072404, 0x248c920300104, 0x2498070072504, 0x24ac960200004, 0x49707e0b83, 0x24b83f05f2604, 0x49907a0e83, 0x24cc9a0780e84, 0x24dc9c0780e84, 0x24ec9e0700904, 0x49f0532803, 0x250ca20680b04, 0x251ca40640a84, 0x2528310432984, 0x25383f05f2a04, 0x254caa0680b04, 0x255cac0640a84, 0x4ad0532b83, 0x257cb004c0884, 0x258cb20700904, 0x259cb404c0884, 0x25a8310432d84, 0x4b70be1383, 0x57603c0383, 0x1f01f5d83, 0x5770320203, 0x2bbd780300204, 0x2bb8190135e04, 0x579af40103, 0x57b02a0283, 0x2bdd7c0280284, 0x2bd8150175f04, 0x57d0260303, 0x2bed7e0240304, 0x2be81301b5f84, 0x57f0220003, 0x2bf8110036004, 0x2c0d8203c0384, 0x2c081f01f6084, 0x2c1d840240304, 0x2c181301b6104, 0x2c2d860280284, 0x2c28150176184, 0x2c3d880300204, 0x2c38190136204, 0x589b140103, 0x2c58110036304, 0x58d07e0b83, 0x2c6d8e07c0b84, 0x2c683f05f6384, 0x58f0720a03, 0x2c7d900700a04, 0x2c78390536404, 0xb220902, 0x59104b6483, 0x59306a0a83, 0x2c9d940680a84, 0x2cad960640b04, 0x2cb8310436604, 0x2cc83f05f6684, 0x2cdd9c0640b04, 0x2ced9e0680a84, 0x2cfda00700a04, 0x5a104b6883, 0x2d18310436904, 0x5a50be1383, 0x2d2da60bc1384, 0x5a70b21203, 0x3e0002, 0x63403c0003, 0x1f0038d03, 0x31ae360380184, 0x31a81d00f8d84, 0x6370360083, 0x31be380340084, 0x31b81b0078e04, 0x6390320103, 0x31ce3a0300104, 0x63bc780203, 0x63d0220383, 0x31ee3e0200384, 0x31fe400200384, 0x641c840203, 0x32181d00f9104, 0x322e460300104, 0x32381b0079204, 0x324e4a03c0004]
private def coreWords_19 : List Nat := [0x64b07e0803, 0x325e4c07c0804, 0x32583f0439304, 0x64d07a0983, 0x326e4e0780984, 0x32683d04f9384, 0x327e500740884, 0x328e520700904, 0xca60a02, 0x6530539503, 0x6550620b83, 0x6f203c0003, 0x1f003bc83, 0x379ef40380084, 0x37981d007bd04, 0x6f50360183, 0x37a81b00fbd84, 0x6f70320203, 0x37b819013be04, 0x6f9df40103, 0x37defc0280484, 0x37eefe0280484, 0x6ff0220383, 0x37f81101fc004, 0x38081101fc084, 0x70301a0283, 0x381f040180284, 0x38180d017c104, 0x382f060180284, 0x38280d017c184, 0x383819013c204, 0x38481b00fc284, 0x70be180103, 0x386f0e0380084, 0x387f1003c0004, 0x38781f003c404, 0x71107e0803, 0x388f1207c0804, 0x71307a0883, 0x389f140780884, 0x38983d047c504, 0x7150760983, 0x38af160740984, 0x38bf180700a04, 0x71904bc683, 0x71b06a0c83]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 45434016 0 ps49 [(11, false), (27, true)] 2326 c49_n12_28input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 45434016 0 ps49 [(11, false), (27, true)] 2326 c49_n12_28input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x3d04e0743008, 0x3a024201c, 0x270dc1901202003c0707081, 0x3183d05a09c0780d0160248082, 0xc83801c018415f, 0x1901c0183161, 0x32044058090023803c0700d41a030038050080e163, 0x1421f4308190160046168, 0xc21d83a01e028030616b, 0x15e29c50034044080616f, 0x790c60bc0a80f0dc0807170, 0x3a1c82171, 0x3a1902173, 0x3a0542174, 0xe618c1702c01c0306175, 0x7e09c1100a0080086176, 0x5a09c1181e034060617d, 0xe91f43b83f07a0dc1a8717e, 0x5081b0160045703a05c0a8817f, 0x7d0d60743184, 0x1f43083a0700a85186, 0x1401c0370600680c81802e044080a187, 0x3f87b0f21842081e0340608193, 0x3d8730ca16c2003204808081a3, 0x2f0d01981402003803071af, 0x6b0ce07431b0, 0x1e43185a0740e01101a03000891b7, 0xa10320043f07a0f01a871b8, 0x971020cc430580a411871b9, 0x1e83512c1f03b07403805081c5, 0x3d86307a09c390400700881001e0380680c01402000901cb, 0xee1cc3403a05c0a061cd, 0x15e29c5d03a06808861d0, 0xfe1ec3986504e1602003e0700780c012008000e1d1, 0xa103202c0083a0700a87445, 0x5881b0220243d0740dc1a08446, 0x7881b0220247c03a0700a0844a, 0x7d0c2074344f, 0x580800e81c0320600901001a030040b450, 0x3c8650c6164200240440808457, 0x7b0ea19c3500e0140107462, 0xa11742b83f07a0dc1a87467, 0x760742469, 0x202074246a, 0x730c40e81101a020008750e, 0xa91602883b0700d41887531, 0xea1bc380380600986539, 0x3c861038030454d, 0x328780740e01801a0300408556, 0x1387a0dc1a84557, 0x194318400740e0190300480881001a030040d558, 0xec1881c024018555d, 0x5981301e0345506e0d81a8855e, 0x1a82b0380480700c00c010855f, 0x2a04c078e00e81c83706005c080a560, 0x17606c088a00fc1d8380660c4180a565, 0x3c86503a0304568, 0x16c2c04a0700c81802a0300409569, 0x184208270e01982f05a0500780c012020018d56a, 0xa103202c0087a0f01a8756c, 0x1501e0340580900a850756d, 0xaf10007e0f81c8556e, 0x3bc718780e4198556f, 0xf81d80f01c0180106572, 0x2d30fc1f01801c0300407573, 0x2d507a0e43578, 0x1ec3b0740c00d0190200280309579, 0x5981301e0243d06e0d81a0857a, 0x3a47d0f01c41e83b0700d4188957c, 0x5580b0120041a02804c080857d, 0x4104e1601c0320600780e01a030040b580, 0x3d8730ca16c2002e04808810018024018c595, 0x790dc1a80700c0140107596, 0xe102603c0680b0022a83906e0d81a8b598, 0x758150160043a0600680808599, 0x57d03604c359c, 0xe41a81c01c01055a0, 0xa4118be1782c855a3, 0x1ec3986c02003055a4, 0x2bf03601435a5, 0x15f81501e03045a6, 0x10281502682045a8, 0x2103402835a9, 0x2e85c03e0740e01a02e0540a095ae, 0x7981301e0340482e0580a085af, 0x1fa0e4770e80740a065b2, 0xfe1ac3302804c08065b3, 0x3f8650c617c200240440808704, 0x17a2e4528340440806710, 0x2c40d8110120e81c03405c0a09724, 0xec1d00f0140180086726, 0x14e2947f0f41e42c8672d, 0x3a028272e, 0x6a0c41701c01c0106730, 0x44048030e01a0310300500889731, 0x10281101e8204732, 0x3586103c0704736, 0x3b87c0380480700c00c0108738, 0x1d04c0803739, 0xca18c228270e01982f05a0800a0120220400780c012020019273e, 0xf61cc328270800e0120220400680c012020018e745, 0x1d4328180200185749, 0x1385e0b41601c02803c070874a, 0x7f0c617c208270b4088774c, 0xf21942c841038010674d, 0xf61942d841038010674e, 0x1642085e03c070574f, 0x3d8730ca16c200120080008750, 0xa71542901702a0480887752, 0x578a00680c8180260440808753, 0x1e01c1a0220400006754, 0xf21f03b01c0180106756, 0xb209c2d0420800f81a028044080a757, 0xb209c2f05a07c0d06758, 0x270440800a0040040007759, 0x1385a0b00f81c02803c060875a, 0x5904e1782d03e03c050775c, 0x9706609c1081200c000775e, 0x16827040050090040040008761, 0x9706609c1085208c1007762]
private def patchWords0_1 : List Nat := [0x148700d41880f01c0240108765, 0x9706609c2c05208c1007766, 0xb20f41380f0bc1681f03803c060a782, 0x9706609c108700d019830012008000b783, 0x3f8650c617c200040040008785, 0x7f0c61041e8270e40f81c01e03805009004004000f786, 0x270bc1681f03803c0507787, 0x630e41980e0180240187788, 0x3d8730c609c2003e0700c81801e038050090040040010789, 0xfe1ac2904007c0e01902a0480780a012008000e78c, 0x208270b40f81c02203c050878d, 0x7f0f618c208270700c01102003c0700d018020008f790, 0xfe1ec388630b61040f01c020008a791, 0x1d63a47807e0ec1c06793, 0x25c198270e4198300580a41189795, 0x7881b0220243d0740dc1a08799, 0x3d8630820f4138720700881001e0380680c014020009079a, 0x9706609c3c0720cc180779b, 0xfe1ec3083d0421f02001e038000a79c, 0x1dc3782f02401857a0, 0x6301e0240187203c06077a1, 0xa41181e03804857c0, 0x9c2f04007c0e01a01e0380600a012008000d7c4, 0x138720c80e00e01200800087c6, 0x40006827cb, 0x1d03680037cc, 0xbc1c01802401857cd, 0xbb16e2bc5403805009877ce, 0x7b0ca09c2f04007c0e00f01c03005009004004000f7d4, 0x630fc1c80f01c03004877d6, 0x36df80f01c0200186806, 0xf01c8350660700c86853, 0xa80f01a02c04a140300088895, 0x790ca18c1387a0e40780e014024000b897, 0x58db1c0b838c1, 0x320620540901102003c07088c8, 0x7d0f61942d81c02401078dd, 0xbe09c2d0440800a009004004000a8e9, 0x1012040f03916, 0x5780402919, 0x7d0f41a01d0380680a0791a, 0x1662c45507a0dc1a8691b, 0x1622a4550720d4190691d, 0xe21a43901c024010691e, 0x1682a0500740e41801d0340580a0a920, 0xa4590aa0e41a85922, 0xab1502801a02804c0807925, 0xbc390660240185926, 0xa81400d01702804c0807927, 0x7d0f21a4300340440807928, 0x690f81c80f01c0240107929, 0xe41181c01c030592a, 0x2bc558a00e81c8380660c4180992c, 0xc41481c024010592d, 0xba1500e81c03405c0a07930, 0x2bd8110036180900e0180288932, 0x74811016024018700d41888933, 0x44058090061c0350680c40a09934, 0xe9152044058090e01a87935, 0xf81b80e00e0180106936, 0x770ea1bc3e01c0240187937, 0x1f43a8380600a85938, 0xfa1e43b8340440806939, 0xe103202c0087a0f01a8793a, 0x1662bc50030044080693b, 0xb21400d019026048080793c, 0xcc3d0780d00e05942, 0xf41887a0f01a01c01c0240109943, 0x2e03f0780d41a01f0380540a09945, 0xd41881c01c0105946, 0xa81401d0370680cc1807947, 0xee1843d03a0700a8694c, 0x7d0f41a81d038054088794e, 0xb01540e01802c054088794f, 0xa11602883b0700d41887952]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x5a09c0780d0160246082, 0x4e03c0680b01206061cb, 0x1dc3983a05c0a051cd, 0xe41390203c0700a00400400091d1, 0x5b04e4081601e03805009004004000b20f, 0xb60fc1c82d02a04c0780d0161e81e02603c0700d018020009226e, 0x7c0f01d03803c0606294, 0xf40f01d03805c0b01101a030008a2ac, 0x18c078090060b81602803c0609457, 0x7a0e41d01a02800864e0, 0x1ec3706a0c40b81602a0480889542, 0x9c0780d0160245558, 0x3f06a09c2301e028018756a, 0xf618c2d8510780980e018020018a57f, 0x3d05a0740e01101a0300088580, 0x5580b0021d0390700dc1983106005c080c595, 0x1fc3582804c08055b3, 0x5f04e1681c028028008761f, 0x1020fc1e82103c0706652, 0x1ec328630780b8160180200189663, 0x1e8270b40e01601e03805009004004000c689, 0x961782b01e0380506690, 0x16c1c81502603c0680b0120f01601a030008d6ad, 0x16c2b83204c0805731, 0x970720a4138780d0198773e, 0x1480b0022c82904a0800808745, 0xb61542384005c0b015012008000a74a, 0x16c1483c04c0901102003c0700c01000c008d74c, 0x2d83c0640a0130240400780e01000c008c74e, 0x1120fc1e82903c070675e, 0x5b0b20fc1384e0940b0776e, 0xbe154228180200186782, 0x1fc358270b40f81c02203c0509783, 0x16c208300580a80f01c0240109785, 0x9c2d04a0700885786, 0x10aa180780e84789, 0x5281501a024028340580a0878c, 0xbe16c288b21542901e026038018a78d, 0x790ee1d4318590280087790, 0x9c1281e0340505791, 0xbe16c23856008008679a, 0xb60fc1c82d02a04c0780d0161881e02603c0700d018020009279c, 0x2a02c028f21642a83a0720d4190a79d, 0x1b20f41c82503801067c4, 0x1fc3182c05009857d4, 0x2f85109e11c1c81502603c0680b0f41881e03a0580a01302403c0700d01802000987e7, 0xf20e43706407809067e9, 0x21907287037eb, 0xbe16c2382a04808867ec, 0x21d4400c837ee, 0x21d06a88037ef, 0xd70423182904808c10077f0, 0x20f01e01c37f1, 0x8741482c05409057f3, 0x1ec0a81301e034058010e01b03103c05c0b01402003004117f5, 0x3f8650680b01401802001887f7, 0x54058b20a8148250340640a897f9, 0xec1880a01000800867fa, 0x1ec3883c06409057fc, 0xf618c2f84b0ec0f01c03205c0b01502403c040e7fe, 0xb210c2703c05c0b06800, 0x17c2d8450780a0130200380189897, 0x16c1c81502603c0680b0120f81e01a030008d8e9, 0x40a0440780d01602468ed, 0x208270b41601c02803c07088f0, 0xf218c3203c05c09068f6, 0x1102002e048088100180240189917, 0xf61e4328630b60cc138400480881001c028040e918, 0xf61c031010004000691c, 0x3c8650e41880a012004000891f, 0x254428780e01985921, 0xd70720cc138180240187923, 0xb209c250440480886924, 0x1641385a094088592b, 0x5a0941e03a03c060692e, 0x6f0f01980c012020018792f, 0x1cc388270f40a05931, 0x440800c817024044080793d, 0xd70720cc138580a4118793e, 0xe61ac3486503c070693f, 0x34c648d60200085940, 0xd218c1702c05208c1007941, 0x18e0fc1a82703c0506944, 0x17c1385a09c0a05948, 0xc818c1602604808c1007949, 0xb61442703c05c090694a, 0x2d84f0a01080c01000c008894b, 0xf21bc1c83506609c118640c40600a012020018e94d, 0x2b84b04e1681401200c0008950, 0x698330620b4630500981188951, 0x970720cc138180240187953, 0x7f0c63586a01e0280087954, 0xd51983182e0500981187955, 0x9c3d06e0500901001e0380409956, 0x7b0e41901e0320480807957, 0x16c2885e0840901102003c0709958, 0x16c2883c0640905959, 0xf61f83e01e038048695a, 0x6b0be15c2581e038050795b, 0x3d87e0f01d80f01c030040895c, 0x17c2d8390a00f0140260480700c01000c008d95d, 0x1ec3187e07c0f00f01c030040995e, 0xc61f83d03c05c0900f01a030050a95f, 0x1e4318590800f0170240440809960, 0x3f8630b60d42f04205c0901102003c0700c0140200090962, 0x390640640a81202003c0708963, 0xb61782b01e0380406964, 0x1ec3b0620780b8120140200089965, 0x6f0e01880c01000c0087966, 0x55815016004590540a41008967, 0xfe18c3702e0580a06968, 0x16c218440780c8170240440809969, 0x790ee0cc138720cc1802c0560a4118b96a, 0x5b09c1101e02e048080796b, 0x3506225841014020008796c, 0x5f0b61102102a04808810014020008b96d, 0xc706a09c6b01e028008796e, 0x5a0941d01e034060696f, 0x2f85b09e1400c01000c0088970, 0x3f86b0ca17c2102a0480888971]
private def patchWords1_1 : List Nat := [0xcc1385a0700700c01200c0009973, 0x16c298430bc0b81402003c0709974, 0xd61f83b01e0380506975, 0x970720a4138580901187976, 0x5b09c1201702c0500807977, 0x3f85f0720cc138780e41982c0560a4118c978, 0xbc168170240400780e01a030050a979, 0x750de1880c01000c008797a, 0x5f04e16827044048080797b, 0x1e43183c05c0b0597c, 0x3d87e03c0700c014024040897d, 0xf61dc0a81301e034058010e81b83602e050080e97e, 0xd10e21bc1f8350660c41685e0a81482704c094100f97f, 0x3c8650b6114280180200188980, 0xb61442301c0240186981, 0x9e158210140200086982, 0x1c43d06c0d00e81a02e0580a09983, 0x3785109e1880c01000c0088984, 0x10e09c118760c40086985, 0x17c2d84e0780b8160280480809986, 0x2d8470540901101e0380408987, 0xbe10c2804e0780b816018020018a988, 0xae13c280180200186989, 0x5f09e1400c01000c008798a, 0xb302603c0686e0c00f01702c054080b98b, 0xd907209411856088108798c, 0x99072094118760c8188798d, 0x9907209411856088108798e, 0x1fc3282c050098598f, 0x7209c128230ac1102101800c008a990, 0xbe054058b20a81481a032054080a991, 0x17c2c84907e09c5992, 0x16c2b81200c0005993, 0x9c2f05a0700a01101e0380509994, 0x3d87104e0e00e0120080008995, 0x7b0c40c0150240440800f01c020008b996, 0x5981301e0340482e0580a08997, 0xde054058051e42c85506a0c81880c01000c008e998, 0xc609c350640640906999, 0x3f07a0842001e038000799b, 0x198270421582904808c100899d, 0x1cc3182e0580a0599e, 0x11c1385a09408859a0, 0x198270ac0700c01200c00089a1, 0x590981201a02e0580a079a2, 0x1920fc1e82903c07069a3, 0xb61782e01e03804869a4, 0x2e8590680901101400800889a5, 0x1182002e0500800901000c00099a6, 0x2c84f02800849a7, 0x1820fc1e82103c07069a8, 0xba1642001400400069aa, 0xbe1341202200800869ab, 0x9c1c0320400780c01200800099ac]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x17c1c81301e0340580909c0f01d01a030008d10c, 0x540980f01a02c0481a0300089170, 0x11c0980f01a02c0481a0300089270, 0x390520941d01e0340507271, 0x4c0780d0160241e01a0300089272, 0x720a40980f0160042904e094100a275, 0x1742c8510720540680b012014008400780c8140260480680c01000c0095279, 0x1301e0340483a0640b816028020008b27a, 0x13c2381e0380680c0140200089290, 0x2385e0b00780e01a030040841b, 0x2c82e0520941001e0320540809420, 0x720a40980f01a02c0086609c128210400680c81802c04c0892428, 0x291642901e0320480807429, 0x5283d06603c0680900a0e016026030040c442, 0x14c288291641d03606a0cc0d019030058098d450, 0xf21642a8411682c8540a0020008a45b, 0x39d0720a41281502603c0680b0c41681e02603c0700d0180200093466, 0x17c2e05907e0f00780e01a030040a552, 0x2940680900a0d01702c0500989554, 0xce15c2a8470580a01301e028008a57f, 0x1542887e07c0d01801e0280409598, 0x510881001902e048080759d, 0xbe13c2381402000865af, 0x14c2781402000855b0, 0x790b21542087e0680c81402003c050b5b1, 0x2d35a80c035b2, 0x3f8710ba14c288291642a81e026038018c6ad, 0x3c038a809c1202302e05009896e1, 0x310420680c01101402000886e2, 0x2c82a0520941181a03205409896f3, 0xfe17c238410cc0c81802804c080a6f4, 0x2f8470f00e81c02603c0700d018020018c719, 0x1742883a0680a05721, 0x5f08e0ec1c82902603c0680b09c1001e02603c0700d0140200093727, 0x14c24842020008572d, 0x1742c8660780e01301c030018972f, 0x670be15c2a84703c050773f, 0x3f85f08610411020004000874c, 0x1f83c03c0640900f01a0300409764, 0x5e0b01181c03204c0780e01a030040b78d, 0x390fc0f0190260480780d018028040b794, 0x1c80b0022b82704a0800a8879c, 0xa20e427040050090679d, 0xac1500d01702c050098779e, 0xb611c2f01e03804067bd, 0x5380f01601c2704a05c0a887ce, 0x5f0a20e40a81301e0340585a0780a01302403c0700d01802000937e7, 0x5a60fc1882d5ac0f067f7, 0x5f0ba10c2303805009877fe, 0x1642183c05c0b05800, 0xaf14604c078380640987824, 0x3885b0a21243703a05c0a0882d, 0x2f83d06604c0780d0160240285c09c130250440700b010018020009482f, 0xe61442486e0c40e817028020008a830, 0x19c2e85b0b215c268ac1540e81c02c0540780e01a0300411831, 0xe41684e0881081e03a0340089832, 0xbe1142302c0500986833, 0x19c2f85107c0f01c0340640a0130240400780e0180200191834, 0x3c8590ae154218b61682888835, 0x3d0660b4250440840780d018028008b836, 0xbe15c2382109c0b86837, 0x1541c82904a04c0780d0161782704a0800d01903004c0880f0140200095838, 0x5580b01201c0082804c0808839, 0xa501a024028560a81081702c050098b83a, 0x1301e2a85204e09411021038064098b83b, 0x1fc3382a048088583c, 0x3c85d0b21343703c05c0b0883d, 0xb21481702904a088100783e, 0x78071582a01702c050098883f, 0xf41484a0881081c01e0300409840, 0xb2144228340580a06841, 0x15c2387e0f80f01301e0380189842, 0x2b0540560a81081702c0500989843, 0xba1442703a05c0a06844, 0x3987e0f00780e01a0300408845, 0x17c2e85709211c2087c0cc0a01302003c070d846, 0x5981301e0342704c05c0b08847, 0x5280d01201c0284c0901188848, 0x1c80f00e280270460800988849, 0x3c038ac09c1302302e058098984a, 0x3f85f09a1243302c050098884b, 0x9a1142f01e034060684c, 0x2d8570c40f01d02e0480880d014020008c84d, 0xc61f83c03e0780780e01a030040a870, 0x670b21440a80d012014200380640b814026048080f871, 0x5f0a211c1902e0540907872, 0x1fc3885d0a20e41e0320540981201e038018d873, 0x1fc3e06e0780b8130240380189874, 0xfe1942f8510dc0c81702c054090a875, 0x390dc1901502403c0707876, 0xb41281e0340605877, 0xde1c00c01000c0086878, 0x1f8290b4110210400340088879, 0x5f09c1281702c054090787a, 0x3785f08e0f81e0380680c81302003c0700c01000c009087b, 0x3b87305204c0780b0120043a06e0d81802904a08c099087c, 0x5281501a02402854098120887d, 0xe742f8390520942d0500780980c01000c008d87e, 0x58011642901902a048080887f, 0x17c2e04e0780b8130240380189880, 0x5981301e0340484e0981208895, 0x1fc2f85108e0e41482502a04c0780b0021381e02603804118e9, 0x558150160042a040068080895d, 0xfe17c228430721381902a04c0900f01c008008e95e, 0x2e85e07c0d01801e028040895f, 0x5981301e0345502e0580a88961, 0xbe0e4270440540906966, 0xa50be15c0680b0022c82a05208c1001d0320580a81301e038051396d, 0x1fc2f8470820e42702804c0909972, 0x1fc2884f0720b01502804c0900c01000c008d984, 0x17c1c81301e0340580909c1081901a030008d996, 0x1c8a00a8138230400680988998, 0x2d30521782e05a0780b81301e038018b99a, 0x3f85d0b21441c83c0640a81302403c0700c01000c009099c, 0x6f0a213c0c01000c008799f, 0x3f85f0ba1041c8520780c815026048088c9a9, 0xe21943703a05c0a069ad, 0x1bc2e8510780c81302403c0700c01000c008d9ae, 0x710ba1441c86e0780c8140260480780e01a030018f9af, 0xfe17c1c8700dc1201e02804c0900e018020018e9b0]
private def patchWords2_1 : List Nat := [0x5f0a20e40a81301e0340583c0640a01302403c0700d01802000939b1, 0x710dc0f01d02e05009079b2, 0x2f8470f01c00f01802001889b3, 0xbe0e42704005009069b4, 0x2e8410e41901e03204808089b5, 0x3f85f08e1043402804c08089b6, 0x260340580900a004590720d01802804c0940f01902804808129b7, 0x2603c058011480c81702a048080a9b8, 0x5d0820e43706407809079b9, 0x2f85d0ae11c208390dc1a01402603c070c9ba, 0x3f85f09211c2082804c08089bb, 0x610ba15c2087e03c07079bc, 0x3787e0f80f01301e03801889bd, 0x5280d012014360680580a089be, 0x16004590a40e419030052094110a9bf, 0x3995a68542c8390bc1701e0320500981201e038018f9c0, 0xb307204c0780d0160042704c094100b9c2, 0x17c2387207c0f01c0340640a8130240400780e01802001919c3, 0xde1441c8400500900c01000c008a9c4, 0x1782d03c0740e01902a04c0901101e0380680c01000c00919c5, 0x790b21141c86e07809079c6, 0x7f0ba1642984d1782b8560aa0780e01a0320540981202003c0700c01000c00979c7, 0x58011642902904a08810089c8, 0x2d30e217429851052b581e0260480780e018020018f9c9, 0x2a02c028011640f81e0380680c815026048080e9ca, 0x1661fc2f84d02603c068aa1501b8a9cb, 0x78071582a02704c09011889cc, 0xbe164208500780980e01000c008a9cd, 0x570a81001a03205008079ce, 0x3303c0700c8140260400700c01000c008c9cf, 0x3385f08e1401f03c0700d0190280400780e01802000909d0, 0x3c8590861041102000400089d1, 0xad1642a82c05209411079d2, 0x2c038b20a41282303205409899d3, 0x2a4078071582a82e05009c13025046078098d9d4, 0x3f85f08a10c2082404408089d5, 0x2e83b0720942f04e0800780c014020008c9d6, 0x2d85e0640981001e03804089d7, 0x16c2b87e0f00780e01a03004099d8, 0x3b8590ae1243303805009889d9, 0x16c2c85707204c0780b012170270460780e8140260480680c01402000959da, 0x14e2945905e0a814869db, 0x14e2945903e0680c869dc, 0x34008a60981182002c04c08099dd, 0x3f8aa1482881602804c08089de, 0x3885109e0f01d02e05009089df, 0xb91522945907e0e81c879e0, 0x5981301e0345504e09812889e1, 0x2c82f05c0b01502904a08c1102003c04c080d9e2, 0xb91522945505009812879e3, 0x1722b45202404408069e4, 0x5309a034008b214c1981902c04c080b9e5, 0x1660e40980f01a1382003c0580a8a9e6, 0x3f8ac1542983602c05409889e7, 0xfe1943002804c08069e8, 0x5380f01601c5204e09411089e9, 0xa6144590a60d819819030058098a9ea, 0xbe10c1c82501a168270460800d0180260440780d01402000929eb, 0x3f85f08a10c1202200800889ec, 0x3c85908a10c1202200800889ed, 0x3c8620680901101400800889ee, 0xa61502101a02800869ef, 0xfc1484a08810859f0, 0x528a80b41201d02c05009889f1, 0x1e43787e03c05059f2, 0xfc168440841001001e03406099f3, 0x2d8530840c81302002000889f4, 0x3b8590ae14c3303806409889f5, 0x1e02c048071702c82e05a09c120230440800e01902c05009929f6, 0x2a02d04c0901001d02c05008099f7, 0xa505e034048050700b014026030040b9f8, 0x790b215c2a87e03c05079f9, 0xb215c2a87e0cc0e01902603c0700d018028040e9fa, 0xa51582a02a04c09011879fb, 0xb614c2384202000869fc, 0xf01601c590a80b81682704808c1102003a0700c81602a05009939fd, 0x558a7016004590540a410089fe, 0xb215c2a8530cc0e01902c0500980f01c0340600a01000800929ff, 0x1fc2f84d1582a85302c0540989a00, 0x19c2c8570aa1f81d03803c0700d018028040da01, 0xb91522942f85309a0245505c0880e81c0320580a81402603c0680c0140200097a02, 0xb90fe17c2684b1542901602a050098ba03, 0xb915c2902e04e0881007a04, 0x1742d0420740e00d0180280089a05, 0x1fc2f8430820a0130240440809a06, 0x538a501e01c5505a09c1288a07, 0x1fc2f8411482885002c0500989a08, 0x9c1282204005c0906a09, 0x1301e2905004e08810820038064098ba0a, 0x2945903e0780e01a03204c0809a0b, 0xb214c0f01c03204c0807a0c, 0x5f0a61341d0220340087a0d, 0xba16c238420200086a0e, 0x17c298490200085a0f, 0x17c2381301e0340580909c0f01901a030008da10, 0x1f81f03c0700d00f01c0300509a11, 0x3b0520941c01e0300407a12, 0x538a501e02c0385a09c1288a13, 0x1e03303a0700c8180260340609a14, 0x1742d8460840c8130200200089a15, 0x17c2d85702603c0680b002290270460841001d0380640b01502804c0780e01a0300519a16, 0xfc1982d0881082003c03c0609a17, 0x298510522c8580aa0d40c08a18, 0x5580b00e0045905208c1008a19, 0xbe15c2985109610c148b21540780e014020008ea1a, 0xa914a1642284301a024038b21541f82804c094120230240440780d0180200097a1b, 0x1fc2f8590ae154248660c40e014026028008da1c, 0x2f85708e1382404005c0a08a1d, 0x3b8590ae1981c0320500988a1e, 0x3d07c0e00f01a0300407a1f, 0x670aa11c3f01e0340507a20, 0x670ae154238430280087a21, 0xfc1e0190240400780e01a030040aa22, 0x5f0721382604a0880a87a23, 0x47042160250420700c80d018020008ba24, 0x7f0c617c2082804c0807a25]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x238150261684018, 0x8140f81100e838501a, 0x3586903c07040a8, 0x980f01a02c0481a0300088101, 0x2ec5b82b1400c85115, 0x4305a0ac0a81309c0687124, 0x1902a0e0315f, 0xeb172294148f20f80f01a03204c080b160, 0x1902600c3164, 0x160243c0700d41a030038060060a165, 0x7e0a42d04a0840e8616a, 0xf01a02c0481a0300087170, 0xe61a4580aa1441a86177, 0x1f82b0461782704a0881082002e040078c178, 0xba1441c82902a04c0785a0a8138220420800f0190260400612179, 0xe81c00d01702804c080717a, 0x8e0540985e0b4060617c, 0xe10a213c2484701a02c0087e0f41c03706a0c40f01702c050099317e, 0x5109e1242381502603c058010e81c83806e0d41883003c0680b81602804c0817180, 0x710f81901e03205c0907182, 0x16604c0780d1581702704c094120a183, 0x4f83f0560941184a08810881c9, 0x5f02603c0680b0121381901a030008b235, 0x10213c1682b02a04c6236, 0xaa1481b83606a0a412822042048088b26e, 0x15dc0d815026060526f, 0x670be1542381e0340507272, 0x238190261684278, 0x9e0b4158150261006279, 0xe416804004000527a, 0x7781502603c700340640808281, 0x5309e0780c01000c0087285, 0x378590a213c238380600988287, 0x8e0e41482502616862b9, 0x961242385e03c07062ba, 0x390660700c81302003803082bf, 0x2e8510cc0e01903004c0800e00e018010c2c3, 0xcc2d04e03403852c5, 0x3b85b0b215c1d03803406082cc, 0x410bc0780e01a03004072cd, 0x118210400640a01302002000892ce, 0x22c1e82b0b81585373, 0x2a03c590a00a81482704005c080a41a, 0x770720a43202403c0707428, 0x2383905204c2d04e0680888430, 0x5e0a40780e0180280487442, 0x6f0c61f80f01c0300487449, 0xec1881c024010544d, 0x1e42c85503e0780d01902a04c080a44e, 0x110a1d07e0a44450, 0x7d81b022034038300580988455, 0x1f83d07803c0685459, 0x4d0820780e01a030040745f, 0x328590a211c228380600988460, 0x23e815026158220420300108463, 0x8542f8470700d01902804c0800f01c0340600800e00c0091466, 0x3387603c0700a0100080088481, 0x9907a0e41685c0ac1307496, 0x278420680c011014020008849e, 0x8e1582101400800864a3, 0x3b8570921781d03805c0a01301e034060c4ae, 0x19c2b84703c0700a01000800894c2, 0x4308c1001902804c08074c7, 0x3646185c09c13054f4, 0x2c84102614026042038040850b, 0x238290bc1682503804c0880f01c0280400700c008009052b, 0x961242f01e0380506537, 0x580115c2b03e06e0d81a81a02804c080c549, 0x6f09e0780c01000c0087551, 0x154288620680c0110140200089552, 0x55815016004590340640808559, 0x620a42904a0880c8655e, 0x470520540985a05c0607574, 0x19c2f8470dc0780e01a020038957e, 0x1660540980d0160240284e094110210340580a0e593, 0xbc1580f01c0280406599, 0x17c2784702a04c058090640b814026030038d59f, 0x9611c2f01e03805065a1, 0xb3026034048560a81081702c050098b5ab, 0x1dc2383906a0a40d81309c09812022030050d5ac, 0xb41183803004855ad, 0x951182202704c0901187631, 0x38302ae103666, 0xfa1e4158600680886691, 0x2044f01e03806856a9, 0x1440a8130221682704403403896ad, 0x1d82f0522c8250440840980f018020018c6f4, 0x690be15c2481e03804076ff, 0xa51642801a03204c0807700, 0x3b8570a611c2083204c0808710, 0x690be15c2884903c0407722, 0x278470680881001e0280308727, 0x2e4568640c4180572c, 0x44048ec0e01b0340300580a09737, 0x1722b45502a048088673a, 0x70dc1a8320620140107743, 0x3c85f09211c0a81301e0043f0720dc1801f03c0680b81602804c0814746, 0x2385603c0700a010008008874b, 0xf21bc1385a07c0e01401e030050a75a, 0x23827026168475c, 0x1dc378570cc138240320500989763, 0x2182b0bc1380f01a020038877d, 0x7380b00e00c550a20d4188878b, 0xcc2d04e0900a05798, 0x12c2381e03805057b9, 0x72094570ac1540a867bf, 0x1030320e037c8, 0x3e04c27c9, 0x20941802837d8, 0x2bf02a04c0381e03001077da, 0x20d41c01037dd, 0x1dc178660640a01302003803097e7, 0x842d04a08408857f7, 0x7f0be104158600480887802, 0x1b20f41c85c0ac0706803, 0x410561181e0380300187804, 0x2c702a04c0780d0160056901c034018b81a, 0xee15c248470820ac681d, 0x13c0f01c0340600901000c0089824, 0x2d55ac0883827]
private def patchWords3_1 : List Nat := [0xb31542902704a088108782f, 0x3901e034058090300087831, 0xb614c2f01e0380406836, 0x3b01e0380500800c008008883b, 0x5f0901181602804c080783f, 0xfa18c330380500986842, 0x561f83e03c01c0186846, 0x3387e0e00f81d01e0340408859, 0x6c0a813030018585a, 0xbe144238680500980f01c0340600800800c008e85c, 0xd21f83b01e0380406861, 0x770ae1a03305a0940e014026038030b863, 0x11c0d81301e1982704a05c0a813024044070d866, 0x5f0a20e41a81502603c2d02804c060b868, 0x5f0a20540980f0dc168250440840a013024030020f86b, 0x2d307a0e42d04204c0680c00800c008b86e, 0x1781f03c0680c00f01c028040986f, 0x16983b04a1f8390600680800f01c030040c870, 0x18e30c2f04e03c0386871, 0x5a61f83803003c040687e, 0xa21041e82b02a04c0786e048088a94b, 0xee1642b83a0700c814026034060a95e, 0x5f09c1201702c0500807961, 0xa21142101a028008696d, 0x1fc338760080085984, 0xf4148500941085996, 0x1dc2f83909c0a0130040040009997, 0x720c80a01200800069a6, 0x6f0c81801902404408079b1, 0x6a0bc1301802001869b7, 0xee1642b8490740e014026034060a9c1, 0x5f08a0fc2304005009879cb, 0xfc1d80f01c02804069eb, 0x6a0941301802001869f4, 0x4e0900e81702c05008079fd, 0xae1041d03803406069ff, 0x1742b8490821f83b02e0500981001e038050da01, 0x1f83d0520842404003c0708a02, 0x17c278480580a0130200080089a03, 0x7f0ec0b0140260080087a0a, 0x19c328ba1682a0340180200189a15, 0x5d0aa1d81602804c0780e014008008ba16, 0x2e8410e41900e0120080008a1a, 0x11e0d4178560a80506a1b, 0x3b85709e1242082e0500808a26, 0x5580b01201c240460500988a27, 0x2f8411902204005a09c1201d0380580a812022038050090040040014a28, 0x1042f05a0740e01501e0380509a29, 0x4c0780b0022902704a08810820038064098da2a, 0x2940980f00e2c85504e098128240460700c81802a04c0891a2b, 0x560540983803c0106a2c, 0x378590a213c238180200188a2d, 0xa213c200340640806a2e, 0x4f0a00780c01000c0087a2f, 0x17c2182b0800c85a30, 0x2bf036b003a32, 0x36054098050380406a34, 0x13c2182b0800c85a35, 0x16c2b8700c40e81101a0200089a36, 0xfe1942f8470820ac6a37, 0x2782f05c0b41400f01c0340409a38, 0xea1c43e01c01c0106a39, 0x17c2282b0100185a3a, 0x261582804c0840406a3b, 0x6a0cc1889e0bc1502905003c040aa3c, 0x1e43a81c01c0105a3d, 0x13e2244084a0881086a3e, 0x688350660c44a0920a81488a3f, 0x2b0d01801a02e0100187a40, 0x690be1442487603c0407a41, 0x36044048031741d83806a0c40e81c03405c0a0ea42, 0xc21f80f01c0340406a43, 0x3c8610fc0704a44, 0x5e0541c02a0300486a45, 0x1e4318270d40b05a46, 0x961040f01c0340406a47, 0x5f0561382304005c0907a48, 0x5d0861044d0981141287a49, 0x41a02402a1200c0086a4a, 0x16c2182b0bc1380f01a0200389a4b, 0x618d00bc1402301e0200188a4c, 0x610be1040f01c0340407a4d, 0xe209c350620480886a4e, 0x17c2182b09c1005a4f, 0x310e8190310600440807a50, 0x2f8510820f415815026180230240440600800800c0090a51, 0x198fa1dc3a04a52, 0x23c438560840085a53, 0x21507a0c43a54, 0x660b42d0420340086a55, 0xafc0a81300e0605a56, 0x1b60ec188c20200086a57, 0x1685a0840e81c01e0340088a58, 0xb91602981802c04c0807a59, 0x3d0722b05402c0500987a5a, 0x4c078760e01885a5b, 0x2b40980d0020d0190260480809a5c, 0x2cc0981101a1d83806c0d41989a5d, 0x7d0c61843401a0300207a5e, 0x630f41a00d01801c0207a5f, 0xac14c1f03806c0d01987a60, 0xcc3706801c0205a61, 0xad164298370680640a00d01801c020ba62, 0xb41081e0340605a63, 0x7a0c41701a01c0206a64, 0xb61145b0b01581586a65, 0xa71542883d06a0c81887a66, 0x15e29c0d81301e0706a67, 0x7a08c130180100186a68, 0x1cc348620200085a69, 0x1ec3103c064098120200200089a6a, 0x3a8660780e01301c0300188a6b, 0x28c098070060f01c03204c0809a6c, 0x538a301601c5d07a0dc1a88a6d, 0x720cc0f01c03204c0807a6e, 0x16628c5d07a0dc1a06a6f, 0x1cc378620200085a70, 0x7a0a4350640c40906a71, 0x662e8540380680a06a72, 0xee1cc5d0ae1541a86a73]
private def patchWords3_2 : List Nat := [0x2a0441402603c0686a74, 0x2ac1d80b01201c1a02804c0489a75, 0x358670c00d01402003c0708a76, 0x1c43481c0240105a77, 0xd016005060180280487a78, 0x1422c0550780e01a83103c05c0b0aa79, 0x190060183a7a, 0xf61dc3883204c0806a7b, 0x1f03c0740e04a7c, 0x8183e0740e04a7d, 0x7c0e81c0320600606a7e, 0xbb1482883b0640c41807a7f, 0x5d8a20ec1c0350640c41808a80, 0x2c8410380304a81, 0x2584103c0704a82, 0x148232040784a83, 0x258470820784a84, 0x410bc1682a03e0740787a85, 0x1f85a0901081d01a0100088a86, 0xd815026158220420700708a87, 0xba1243702e0500700700c010010aa88, 0x17c2487807c0e01401e0300209a89, 0x250700980c0100100187a8c, 0x19c0980f0ec1c05a8d, 0xba1643303c04c0700c010010018aa8f]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x470261683018, 0x640a80703c0105022, 0x238130b4068410c, 0xbc0980f03c0505118, 0x2082f0260784120, 0x17813050078414e, 0x15c1785808c0a81401e0380509160, 0x17c230440800a0130240440809166, 0x1ec39862020008516d, 0x2cc0980f01a1702704c0941209183, 0xce1901682704c0901007188, 0x1be33c638d60280086191, 0x7e0680c8120220400780d014020038b193, 0x7f0f21642a83f0ec1102002804c0780d018028008f1b7, 0x7a0e80780d01401000871c3, 0xf01a0330380640c01301a030020a1cc, 0xb60bc0981e02800861e8, 0xbc128660c00c01001e030040926d, 0x6c0a81303c060526f, 0x338570aa11c0f01a0280088276, 0x1fc3485f08c0a013024044080927c, 0x3d0680340600a00e010008827e, 0x3c86f0280084280, 0x2d85107e0a41085209c1001901e038038c289, 0x238560a00780e014020008828f, 0xbc1600e01a0280406292, 0xdf05e3202d04e09812023040028008b2b9, 0x4f05e0a80f01402000872cb, 0xc10b61781d02e0500700d014020008b2cd, 0x230400640a01302002000882ce, 0x59086104178090500780d014020008b343, 0xc91ac1702b01c0200087344, 0x1782d03e0780780e01a030050934d, 0x17c2c84308c1001402603c068935a, 0x3782f01e0340505376, 0x5b06a0bc0981e0340507384, 0x6f8c90520e00f018020008838c, 0x1d8311841682101a02000883aa, 0x6a8cc1941402704c09411883af, 0x2085e03c06843bc, 0xbc1682b01e0340506430, 0x2c8210a4120230440800780d014020008c432, 0x3b85b0ae13c3403a05c0a08447, 0x548130160243906a0640a88452, 0xa61300800e018020645b, 0x3f0760700c01501e038050845e, 0x2083900e01416026020030845f, 0x470820bc2c0560500780d014020008b464, 0xdf0fe19c108520a01202304003c068b466, 0x770f01981c0320500987468, 0x620c00a4138220400200088481, 0x9f11c2202704c0901007488, 0xa61300800e0180206493, 0x2984902000844a2, 0x3f86309e10c3002e05008084ae, 0x14e02c0385a09c12822042054090a4bb, 0x37c178210a4138250440800780d018020008d4c5, 0x3986902000844c6, 0x8907e0a40f01c02804074f4, 0x6f0c00a81482804e090118220420800780d01001c0090526, 0x1642a87a0c40e81c01a028008952b, 0x12c2481e0380505537, 0x5380b00e00c2d04a088108853b, 0x291901682403803c0700d014020020b549, 0xc206c09876038040654a, 0x16c1d85e038040554b, 0x1dc2b82f03604c058070b414823040054040d54e, 0x16c1f82f0260c01001e0380509553, 0x6f85707e1482704608810017028020008c556, 0xee0bc3c03a050068655a, 0x17c2a8510821d8140260400780e014020008d55b, 0x1742c856028008555e, 0x5e1782c01c034040656f, 0x318660780e01301c0300188570, 0x57e0540981a0300306571, 0x374608de03c0685573, 0x16c250440640c01602a048088957a, 0xde0800780d0140200087583, 0x2b01e0380500800c0080088584, 0xba1642d01a028008658a, 0xd70760a46705a09c120758d, 0x18a3786d01e034050658e, 0x540980d016024028011481482704a088108200340580a11593, 0x16c228300580985594, 0x5b0a21243b0620740b814014020008b59a, 0xa41d0380680780d018028008959c, 0x5208c2f05c03c07065a2, 0x3d87302003045a4, 0x3b8570a61982d04a0700c815026038030c5a7, 0xee1642b85305e0a865aa, 0x3b05e0a42b01a01c02075ac, 0x5807006004530a20d41983106004c080c5d3, 0x6a2082f0540a41402604a08c1080f01a020008e624, 0xdd19227c1f82f0b81382604808c1000f01a028008f631, 0xac1300e014020030663a, 0x770ae11c3405a0940e014026038030b63d, 0x9705e1702704a0881080f01a01c020b63f, 0x6f8330261782a0520a0130250420740b80f01a0200090658, 0x2f0521582704801c0207667, 0x5b06a0bc0982003c0507669, 0x5b05604c068091a03286105e0a01382501a020008f66a, 0x1dc358570a60bc2d02a0380309692, 0x4105e1f8140240400780d014020038b6b0, 0x7b0ce1c81e03204808076b2, 0x2604808c1001402603c06886b8, 0xc907e0a40f01c02804076bc, 0x3986308e0a42f05a0480780e01a030050c6f4, 0x2704c0901001702803c068870f, 0x3746c8d6028008571d, 0xc61b8330380580a01301e038038a728, 0x1d82d0bc1602603803c0680c01401c030c730, 0x5380b00e0143706a0c81888734, 0x1cc2d8530920680a00e0100089748, 0x5f05e16023028020008775d, 0x8a1081482704a088108776b, 0x1a220c198311801502904a08c1082002003c068e76d, 0x6a83506209c66050098118877c, 0x5b0ae1881e03a0640901101a020008b77f, 0x2600c1d02e050068678d, 0x1dc3981a01c020578f]
private def patchWords4_1 : List Nat := [0x2583f0520780e0140200208796, 0x29c0580700a1582704a0881089797, 0xd81300e1d80f01c03000887da, 0x3385f0921f8250440840e01401e0340600a00e0180210834, 0x15e29c520560881086838, 0x111bc1781701e0340507871, 0x1cc3786c0200305873, 0x730a61340800e018020787b, 0x338470b40780d0140200088884, 0x2f8570cc1381702c0500981001e034040c886, 0x3087e03c068488a, 0x610ec0780e014020030788b, 0xd87603c0700a010018008888c, 0x2cc0980f01201c2d04e098120988d, 0x7209414014018020688e, 0x2f8410fc1981902804c0800f01a028040c88f, 0x920ec3f0660c0110140260480800f01a01c020e890, 0x660c00c81802804c0807891, 0x1320e41a82d0280306892, 0x1320e41a8310a81300a010018008a893, 0x2241a83112c0780e0140200089894, 0x3b8570cc1682704a0740e014026038030c896, 0x5f08e0e4098030500980e014020030b898, 0xf61dc3402804c0806899, 0x1c8250f41e0340660740a01301e030040c89b, 0x6c0980f0160056901c028008989c, 0x1fc3b86f0be15c1c868050098989d, 0x3f8690be0e42302804c088889e, 0x5e0843c06a020030689f, 0x6683f0660b42f05203c04888a0, 0x3905a1602b04c03003078a1, 0x8e0e42204004808868a2, 0x15c098400640a01302002000898a3, 0x4e0d00f01a02800868a4, 0x1e8390521302502c02803088a5, 0x1782e03e0740780e01a02800898a6, 0x3c038bc0b81382303c05c09898a7, 0x3b85b0ae13c2483a05c0a088e9, 0x1b635c6885208c1006918, 0x2b02a04c0941181a02c0540989925, 0xd51a21d8310140200087952, 0x8e04c1e0320480780d014020008a957, 0x16c158de0bc0e80f01a0280409958, 0x2109c1302502e03c0687962, 0xd51a216c660ca09c1287968, 0x6383504e3581901e034050896e, 0x2f8430560b0496f, 0x1be15c2904e08c1102003a05c0a00d014020008e997, 0xea1d83601c020030699a, 0x5380b00e01425044054090899c, 0x1ec3987c03803059af, 0x1be3041083a03c06869b0, 0x16c2084c03803059bf, 0x1782901e03404859c0, 0xb610c158110bc0e81701e034050a9c3, 0x13e20c4406c0d019869c5, 0x350620ac1901c02401079c7, 0x1bc3580f01c02804069c9, 0xd91bc3480f01c02804879ca, 0x620e00d01201001069d0, 0x1c82902603c008520a013825042080040c9d2, 0xba1782d01e03405069d4, 0x18e0d41381e02800869d6, 0x1642b8110bc1701701e03405099da, 0x520941c01e03004869dc, 0xb41382404005c0a069e1, 0x1b63346305208c10069e2, 0x1060fc1782319c3002704003c068a9e5, 0x9705e084670c009c10079f6, 0x270060f81e03203c0687a00, 0x2041f82103c0685a05, 0x1ae17c2d8ce1883002704003c068aa0d, 0xbc2c05208c0e05a10, 0x5c09c0780e00e0180107a13, 0x1ae17c620c00b014823040070098aa1d, 0x2600c2a04c0900506a2a, 0x1e42e85b0b204c0e0100180109a2b, 0x17c2382f0ac0c01602803c0680c014010008da2c, 0x188291983182804c0901188a31, 0x334608da03c0685a33, 0x31052368630500981202304003c068ba38, 0x6a09c2704a0881006a3f, 0x368640c60981202304003c0689a43, 0xc918c3002905008c1007a4b, 0x1a84e094110200180200188a4c, 0xb81580f01c0180106a4d, 0x138230a01302503003c0688a55, 0x2804c08c1001802603c0688a58, 0x1402604a08c1082003003c0689a5d, 0x1820846e03a03c0686a62, 0x14e02c0385c0ac1282202a048070aa84, 0xb614c098560840406a87, 0x1823786e0da03c0686a8a, 0x16c2f0560a80f01702403c0709a8b, 0x5d0b60f01d0380640b8160240440680800e00c008fa8e, 0x1742d8590ae1f83b01e0340409a90, 0x2b8470260684a91, 0x4e1c83204e0981281902403c068aa94, 0xac290460800c85a95, 0x1cc138640540901102003c0709a96, 0x650b61642283a0700687a97, 0x15c248380640a81202003c0689a98, 0x2b0bc1682903203c0687a99, 0xfe17c2082b0480886a9a, 0x760bc1682b1141682b04e098128aa9b, 0x6c068320480805a9c, 0x3c85908a10c300240440808a9d, 0x374648d60200085a9e, 0x33c1a82f0981202301e0280089a9f, 0x16604c068091541402704c094120aaa0, 0x8140a81301a01c5aa1, 0x250440840e81c01e0340208aa2, 0x2f0b01481501e0380507aa3, 0x164178110b8158250440840780d00e010008daa4, 0x5b05e06c098580540780e01801c020baa6, 0x1923146d01e0340506aa7, 0x2f84908e0bc1401e0340600a00e018020caa8, 0x19c2f85b08e0780d0140200389aa9, 0x2f0cc0c0140200380307aab, 0xb60bc230400600806aac]
private def patchWords4_2 : List Nat := [0x37c2f0580ac1281c01e0300289aad]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x82068200e, 0x250221281d02e044068701d, 0x3a0442024, 0x290221281d02e0440687049, 0x390521901202203c070704f, 0x1486405c0901102003c0708098, 0x1782d04a0740b81502203c0689111, 0x2f0260783118, 0x5b0b213c228290bc1281702403c070b120, 0x2a0441d02e0500686126, 0x2f8460800a0130240440808166, 0x1320f41c825038010616d, 0x20d03e024317b, 0x220241e032048070617e, 0x970720cc158580a41287183, 0x2d8410380304187, 0x650f41d00f01a0280207193, 0x7ec501801001051a2, 0x178110b41081101e01c02081b0, 0xba1641584606009861e8, 0x2d8470721b83606a05c0a81201e038040c219, 0x6a0940a82803c0686223, 0x4a0880c81702a0480887236, 0x2a0441e02e048070626e, 0xfe0340580900e014018660941102102c050098e27d, 0xd90721702b01c028008727f, 0x834048070068485281, 0x5905e0ac2303c0600b07289, 0x1e83a02a0480880f01a02802092a4, 0x1943d02a0480880f01a02802092b7, 0x1581b0680c81601402402082ba, 0xf61943003004c08062c0, 0x3406005c0a01302002800882c5, 0x3f04a2704b01e03801072c7, 0xa610c2d01a01c02062cb, 0x4020a41283203c04862d0, 0x2f8390800b01402604808882d1, 0x20901a830333c, 0x1c8350b81602b01a028008833d, 0x20105e0340481e0280087343, 0x2c84c0680b81601401c030835b, 0x248470820fc1a82f04a06c2d0580ac128220300500800f01401c011436d, 0x8240a80703c0605384, 0x7a0e42e0580ac0686388, 0x970760bc2d04e03403873b0, 0x1642a81c01c01053bc, 0xfe17c208600b41282103a048088a411, 0x5380b00e00c5202a0480888422, 0x5380b00e0140184a0881088427, 0x5480b01200c5204a0881088441, 0x21d07e0a43450, 0x12a2144c018020018645f, 0xfc1288e0fc1b83201e01c0109464, 0x9705209c240460100187477, 0x3f03a05c0a00f01a024040847f, 0x4883d0660c41285c0a41108480, 0x83404a1200c0085487, 0x5109c1281d02e054090748e, 0xca17c2283b0121801201e034050a49e, 0x19831130160290500941180f018028048c4ac, 0xbe1682c04a0740b014024044068a4ae, 0x4c8960ac1100e01401801084b6, 0x4e0442d0580940e8140240440780d014024030e4c0, 0x9a0fc1e8250b01281d03803c0680a012018010e4c4, 0x7d0ba16c2c83a07006874e8, 0xf80e01402603c0700900e018010a502, 0x970720cc2c0520941187504, 0x278430c818017024044080850b, 0x1f42d85909a0e81c01a024010950e, 0x7e03c0680a0120200387511, 0xb61701602804c0780e012018010a520, 0x2c84f0980700a00e018010852c, 0x8140880d012050552d, 0x1d4378380600985539, 0x5c8a50120145304c090118853e, 0x7c0740b81602804c0780e012018010b543, 0x2984907e0a40f01c028040854e, 0xb41200d01401c0206553, 0xde19c2f84703c050655b, 0x4b0720d46c0580ac0f00d014018018b562, 0x4b0720d42d0580ac0f00d014018018b566, 0x298490600a81101e0380508568, 0x7f0be0340580900e014018600981281c02c050098f56b, 0x7e0bc1287e0ec1b83201e01c010a570, 0x1c83505a3582c018028030858f, 0x1682303004845ad, 0x4a0e81401a02802065b1, 0x640c00c81702404408075d3, 0x4f83f056094250440140108627, 0x6a83906a0c4630580a0118862c, 0x5680d00a00c530560941102102804c080c632, 0x6f0d01801a02804c080763f, 0x970720cc3c0720300487649, 0x264418960380305657, 0x1322584601c0280306660, 0x2c84908e128210300440800f012014010c669, 0x9707209c2c046030018768e, 0x10687f0be0340580900e00c3005c0981281d02a048089069f, 0xe41a8960ec1d02c05603005096a1, 0x17c2282c05009856ab, 0x12e0e41984a0881080f018024018a6ac, 0x3505e1582a04e02803876ad, 0x13e1e41f839046210350640c00b0a6b0, 0x570921041c03203004876d2, 0x20d01283836d7, 0xbe1246b0c418415866dd, 0x20d02202436ee, 0x4e89907204c1601c02803086f3, 0x102a0802804846fb, 0x3f80900e014540a614828833064048088c701, 0x7f1d02a0320600b0130240380580a0b706, 0x1ae0e41984a0881080f018024018a70b, 0xae13c2c0180240186728, 0x3641c8271ac3080f01a028008972b, 0x6a0bc1288e0a81382201401c010a72d, 0x650be16c2281e0340507739, 0x4121cc1d87e0f01a8340600700c01402403c068e75d, 0x5480b01200c5202a04808887d9, 0x1320e41a82302800867db, 0x3f07a0a42401e03802077ec]
private def patchWords5_1 : List Nat := [0xce1943f01e034050680a, 0x16c178460800800e014020030980d, 0x3d85d0b614c2283c0640908817, 0xce11c1f83505e0943f05409c1100f01401c010e81c, 0x164208440380105821, 0xa21241e0320380486829, 0x3b05e1682b04e034038785a, 0x19e0fc1a82f04a1582201e028010a866, 0x150161702d03c04c0687868, 0x1781e0300184870, 0x8e0bc0d80d0900800f018010010a879, 0x821582a01e028030687b, 0x3285f08a180190260480800f01a028040c87f, 0x2583f06a0bc128210a81382204203c0700a00e0180110895, 0x590901000a00e010000789a, 0x44028ac14c1702904a0881001802c050098d89f, 0x7f0be180250420640b815024044080b98b, 0xbe10c2602c050098698d, 0x6f0be1442483b0c00d01802803c068b9b5, 0x971020bc1585a09c1287a0b, 0xe40e01a0320380600a01201c010aa11, 0x1101a02c038050060042e05a0a4128220420800c01602804c0893a24, 0xb21242081e0380106a47, 0x761a03003405c0a06a57, 0xec1a81a0240185a65, 0x7a0ec118110300186a6a, 0x970760bc1587a0dc1a87a6c, 0x10081500e0784a93, 0x378670280084aa1, 0xfa1a42f83b08c0f016028038018aaa4, 0x7f0d219c2f83b0580a07aa5, 0x941187e0f01d83806e0d4190310600700c81801e0340511aa6, 0x5f0ae124250320540907aaa, 0x2904a0c80f0180280487aae, 0x1bc3387e03c0505aaf, 0x14e02c038050dc1a832056088108aab0, 0xce1f83a01e0340506ab1, 0x1dc3384700e1f82a04203c0689ab2, 0x920ec2b04c08c1101601c024010aab3, 0x4f83f0560941186a0c81888ab4, 0x1107c0f01902e03c0707ab5, 0x1dc3385f08e01c3f04203c0689ab6, 0xbe11c2502a0480886ab8, 0xbe1242502a0480886aba]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x3e02c2000, 0x4e0340483003, 0xf61c43706405c0906013, 0x221281d02e0440686015, 0x10281f02201c401a, 0x2c84507604417028034030801d, 0x2584903c0704070, 0x4601c2d0580941181701a028040a0eb, 0xf61c43202e0480686111, 0x668c103c068412b, 0x9c2501e0340485130, 0x1f8230ac1282201a028040814e, 0x15c27818024018517b, 0x7b0de07c3e0720c8090717c, 0xca16c2a8450720442c0560980a01301e034050e193, 0x3d8710920843202e0480408195, 0x4e08c0f01a02400861a3, 0xc707e09c0f01c02804071b7, 0x1742a8530921141882f0981181602804c0901001a02402111ba, 0x1d61642680b01201c1c02c050098a1be, 0x1e0330380640c01301a02402091cc, 0x221281702804406861ec, 0x1342181e03404851f9, 0x4d09202c038760940e81702c0500981201a024040f21c, 0x4e08c0f01a024040622a, 0x1be1241f84e0881081201a028040a276, 0x2484506208c1902e04c0900f01a024020c277, 0x17c2482a0480885279, 0x420740d00f01a0240407296, 0x8a1682401a02802062a3, 0x1c4378de0bc1402701e02003892a9, 0x421382502e05809062ae, 0x2f0901181401e03404872b1, 0x2d85109e124310420740b814014020008c2b2, 0x17c2d84501e0e8140240440780d014024020d2b5, 0x3f85f09a1242382c05009882b9, 0x650be114190260480800f01a028040b2c0, 0x461682502e034040630d, 0xca16c2282a0480880f01a028020a324, 0x118070bc1281701a0200088327, 0x1ec388210ec19017024020030933d, 0x35c630540981202303403c0689347, 0x8c2f0540a01282102e0500800d014020008d34d, 0x221682502e044068635a, 0x1c87e05c0900f01a024040836a, 0x8e0d40384a0740b80f01a024040a384, 0xfc0b81401a0240406385, 0x4507e0d41484808c1080f01a024040b394, 0x3d85d0b614c1e0320380488396, 0x5480b0120140184a08810883a6, 0x9e0fc178230941102101a028040a3ab, 0x521c83202404007863ac, 0xe41a8230b01582101802800893ad, 0xb615c2884f01200c250440580a01301a028040e3b0, 0x2109c1281702403c06873b4, 0x2bd0f60840d87c0e41901e02e048078b3e7, 0x3b0461682502e034040741b, 0x1d82309c1281701a0280408420, 0xfc118a814c0a01301a0240409433, 0xec1181a024018543e, 0x1a8070a0130250420740b80f01a024040c453, 0x5f08e0a42501e0340487454, 0xbe154288470640c01702c0500981001e034050e457, 0x8410014827044084100746f, 0x3d86d09c1201d02e0580a0847f, 0x5b0520441902e04c0881001e034048b497, 0x5f0760a42d04805c0901101e034050b49e, 0xc704e01c0f01a02804074ae, 0x1120fc148110901081001e034050a4bb, 0x1ec3285f0862583e07603c0680a012010008d4c0, 0x17c2483b04a1182003204c08894c5, 0x1be0fc1282108c1102101e034050a4cd, 0x2182309c1281701a02804084d6, 0xc818c1302404603c06874e2, 0x148480840e80f01a02404084e5, 0x7e120230440840a00f01a024040a4fc, 0x6f0e40e0190260280087505, 0x174280400600b814026044080950a, 0xf21941a02c028030650e, 0x891060fc1181e038048752b, 0x710de0cc158130bc1502905009c1302503a05c0780d01001c0093537, 0x1ec378210f8140240440780b81301e0380680800e00c009153e, 0x1085a0940e81701a0280088549, 0x298490840c01101e034050856b, 0x9e0a4138230161681d02e034040a56d, 0x37c1f82118c12023044084100956f, 0x1083e03c0684574, 0x488350660c46a0d20280488582, 0x5f0800a0130240440807585, 0x2283f072120230420740800f01a024040c587, 0x2d8530f00e81c032034048858b, 0x1283e034048458e, 0x260441d02e0500686595, 0x3f85f07e1b8360680840b81401e034048c59a, 0x361f0390660c804865a1, 0x941184a0881081301a02404095a2, 0xbe1141f84005009865af, 0x440487c0e419055d6, 0x3d8710de0840a81305c0a01201e038068c624, 0x1242181e0340485626, 0x4121fc0680b01201c018680941102102c050098e631, 0xdf07e084620480881080f01a024040b633, 0x1742482f0060e81a02804c0780d012018010d635, 0x5d0b61542984908a04c0880d0780c81201e034050f638, 0x3446484f06a0c46b054028048963b, 0x20901a024028030ac150250440841001702c050098f63e, 0x17c2182c0500985642, 0x2d8530e80e81a032034048864d, 0xb0140260380600a81301e034050a64f, 0xa0128210400600886650, 0x8507e0ec1281e034050765b, 0x194248450740a01301a0100189663, 0x1160fc1e82b03c0706668, 0x3d8710421902502e048040866a, 0x540981201a02803c068766d, 0x7f0920fc1185605c0700a01001c030b672, 0x488350660c42a052028048867d, 0x5b0763782701a0280407683, 0x16c2283906a03c290280480880f01a028048d691, 0x27c4186c0d01985694]
private def patchWords6_1 : List Nat := [0x3f85f09e1241d03405c0b0140260400780e014020031069f, 0x4c8920b81502901c02804886bf, 0xe21442783906a0cc66c5, 0x970660ac4c01802402876d9, 0x13c2f01a02804056da, 0xfe17c2383b01601c0185a0940c016028038048e6df, 0xb41183a03c06856f0, 0x1162784b01e03805066f4, 0xd018c1402604603c0687704, 0x41207c0882e0300106719, 0x2d04a0840e81702a0340408728, 0xfc1e80f01a0280386748, 0x1ec3081b0f81905752, 0x9411021040048088675c, 0x3d86f04206c3e0780e41983204808c0b812010018019076d, 0xdf0de16c2984f08a0e40785e0840f0150240440780d0140240213773, 0x6f04206c098050f01c8330640900b81201e020030f77d, 0x2600c3c0680700a06788, 0xc50760946f01e034050778a, 0x5f07a0a410824038068778b, 0x5b08a0e43703a05c0a81402403c070b78e, 0x40213c0a80d00a1406797, 0xb012014018a40d019015028048088b7b4, 0x6b0d40ac1300f01401800887d3, 0xb61442901c02401067d5, 0x57a05404a140740b81401e038068a7d8, 0x7e0d4188270061180f01c028010a7de, 0x3e85d0b61a01d0380680a087e1, 0xb0140250460700c067e3, 0xbe0ec2804006008867f4, 0x3d85d0b614c2281c02401087f5, 0x790f81e81d02e0500780e012018010b7f6, 0x13c218390c80a81202203c07097f8, 0x6f0ae154278430680881001e028030b7f9, 0xf4188480700b80c01401c02097fb, 0x3e85d0b61241d02803402087fd, 0x1e83c03a0500880f01a01000897ff, 0xb61441602804c0780e012018010a801, 0x3485d0a61241e0320380488802, 0x3e0342804, 0x960f41081300e00c2402e03c0700c014020030e80d, 0x1742d8590761001402203c0509820, 0xafc0a81301e02d0a01e034010982f, 0x2d8570a41382203a05c0a00d014020008c830, 0x6f83f0560941184a0881088832, 0x2307c0a01301a0240407835, 0xbe1642a8510640c01702c0500981001e034050e838, 0x4a0f81d01e034050683d, 0x5f07208c2b04a0840a00f01a024018b845, 0x1242f01a0240405846, 0x158250240440780e014020030984b, 0x2684503c068484c, 0x4601c2704a05c0a01001a020008a852, 0x6e0d00e81702c0500807859, 0x540980f0160056901c034040985a, 0x1fc2f84d0920d01702c050098986b, 0x6f83f04a08c25044084100886e, 0x37c1f83b04a1100f01a0280109871, 0x1642785e03c050587c, 0xf61c4278490421781801e038050a884, 0x5f092198190300580a01302003c068b886, 0x1bc0a01301a028040688d, 0x1bc3480f01a028048688f, 0x3385f08e01c3e04203c0688894, 0x1e43e0680cc0f01602804c080989d, 0x278d81a43180d01402000888ed, 0xfc1184e0941101701a0280409920, 0x1c43784f0700c00c014020008994b, 0x3d86b0361f03906403c048894d, 0xdf1ae31c6104a0881087958, 0xfe19c3402e0580a013024028008a95c, 0x6c0a8130700785965, 0x842704c05c0a00f01c0340509969, 0x598a101a02c008a60a01282102c050098c970, 0xa613c1f8230941102101a028040a986, 0x4b0500981001e034050798d, 0xdf19c3202704c0901007991, 0xbc1f01e03004859a9, 0x1781802401849b7, 0x2283d0720a42104004408089c3, 0x27c4482f0ec1882704a08800899c5, 0xfc108c81101200f01a02804099cf, 0xfc148210220242402403c06899da, 0x4509c1201702803c06879e0, 0x11c2281e03405059e7, 0x7f0be1140680b01201c0280309011815026048088f9e9]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xf803b140104009, 0x1cc3882b036044058070d41a03202c024010d00d, 0x3c8610c80104010, 0x7b0e21903013, 0x6c0681e0380185014, 0x1360f41d81c0180106080, 0x1d83103e0704084, 0x2a01c3706a0c801060a6, 0x360980f01c03001860b9, 0x29c0d80b00e1e83706a0c818890c1, 0x1985a09c0e81702a03c07080c2, 0x174138110b40f01c02e0580a00f01c018018d0db, 0x6c0981e03801850dc, 0xcc1942282d0500981280e012008000b0e5, 0x208270b40e01401e03803080e7, 0x5b0361700f01c00c01070f7, 0x7f0da1582801e0200307111, 0xba1241581b0740e01702c0500980f01c00c010e127, 0x13c218180240185128, 0x2f84d1ac0780e014020030812c, 0x16c198560a81081e03804c0780e018018018d12e, 0x490821580f01c0200307132, 0x198270700700c01200c0008134, 0x921142c01e0300406136, 0xcd1941682c0500941102101c024010b137, 0x3d0720942c01c030010713d, 0x3d0720b42c01c030030713e, 0x6b0cc0ac1502804c0380108144, 0x36c6881c0240105145, 0xb204c1902e04c090110200380500800e018020e154, 0xb614c278560200306155, 0x698cc0380500800e0180208157, 0x1b20e41681c028030615e, 0x3b03601c340280100007162, 0x360640381c0100006169, 0x2485e0a80780e018028048817c, 0x54038180100105181, 0x9907a0e4168960380307183, 0xcb07e0d4158d603c0507185, 0x510b41201d03405c0a07195, 0xfc1e83b0561e83c06e0d41880f01c018010d1a2, 0x720cc2b04a0881080f018024018a1bb, 0xf61c42486405c07861bc, 0x1985a09c12041bf, 0x1be25c1f82f02a3380c01201c028a1ce, 0x562c0530380600b061f2, 0x1662c45d07a0dc1a06201, 0x1b01a03005c0b00a01001c0309208, 0x25c47818024018521d, 0xfa09c3c06a0700c06222, 0xe44b0580ac130220180180109231, 0x270b41601c02803c0707283, 0x2907c0e81c01e0300407294, 0x4b09c0b81402003c0707295, 0x2785e0b01580f0180240408299, 0x2c8560880d011020038010829b, 0xa41383803c0700c012008000929c, 0x3e85d0b2134198270360441f0380600b00f01802401902a1, 0xa41702c04c0700800e01801892a6, 0x2b85a0901001d02e05009882a8, 0x5909e0cc0d8110f80e00f01c030018b2b8, 0x2c41581b0222983d06e0d00e01902c028048d2bb, 0x5881b0220242d0480740a082c1, 0x1d03c01832c2, 0x1ac3300e01402003062c9, 0x5908209c1802c0540880f01c024010b2ca, 0x27c1f82b04a1482704a08810892d7, 0x360440487c0740b81401e038018a2d9, 0x7d0ba164198270360442d0380600b00f018024018f2e7, 0x970720ac4d05a0b01287304, 0x6c008ae0b41382003a05c0809306, 0x1160fc1581e038050633d, 0x3982f05606c0880b00e1e83706a0d01903102c024011035d, 0x1d85208c100435e, 0xfa1ac2e85b07a1601d0380540a0a36e, 0xb215c1985a09c1102002e04c0881001c024010e36f, 0x941e03a04c0780e0180180189370, 0xaf1602a82c0500941087379, 0xd8680740e01a02e0580a013020038030c37a, 0x164278340640c011020038030937c, 0x520941c01e030040637e, 0x5909e1343f0680740e01702c0500780c012020030f381, 0x1320e41681c0280306382, 0xc51943082d0500941087383, 0x670b206c088090f01c0340500940e81c0300580a81401e0300493387, 0x428390620940f018020018838f, 0x1ec3385f09e11c3c06805c0b01401e030048d399, 0x5b08e0cc0d87c0a00b80f01c020018b3a4, 0x680c00d01702804c08073a5, 0x1e83904a1582201c03001083a9, 0x670d81a01a02e0580a073af, 0x930660b40e01402003073b1, 0x13c2f0560700980f01802801893b5, 0x1a83304a3786c0560880780c014024010c3b7, 0x6c0887c0e419053e7, 0x3d87105e0a00f01c0340408403, 0xb613c1e83904c0700c012018018a410, 0x921141c82d03c0700c014024030a434, 0x411b43606501e038030744b, 0x5309c1201d02e0580a0745b, 0x14c2703a05c0b01502803c0709467, 0xba1241c81b0b41401d02e0580980f01c00c010e47e, 0xec12810018018547f, 0xfe1241d82f0600a00f01c034050a4ab, 0xa81301a02c048050021482704a088108200340580a104b5, 0x124228210940b80f01a02804094ca, 0x920e44d05e0b4160280300440780e018024010e4cc, 0x9c0e81702c0540a01301e0380600a012008000e4d8, 0xaa1142003004c08064da, 0x885409c1301a02e05803084dc, 0xaa1140f01802001864ea, 0x1342283f07a0e41589a0b41282101e038030d4ee, 0x278450720ac4d05a0b01582502c04c0780e01802401104f0, 0x442f04e07c0d01902e03c04894f6, 0x3904a0340580115c1382002e054080b50b, 0xd8011541682c04e0941081a0320600b8150260440810512, 0x5d81b02601c008720cc1808529, 0x3f04a08c2f0560941081801e034050b535, 0x3f8710760a4128150e41682704808c0b80f01c034041053e, 0x13c2580f01c0280406540]
private def patchWords7_1 : List Nat := [0x15602c008340580a013020018018a541, 0x3646283f0660940f01c0280489545, 0x2a02c008b20a41281a032054080a549, 0x3d0521782702e03c0700a01001c020b555, 0x3f86b0e40c81302003c070855c, 0xb61702201c024010655f, 0x188250260b8140220340508561, 0x3606505a0b01402501c0240109564, 0x7d0ba16c1d0380680a81402203c070b565, 0x5e07c390680c80606567, 0xf41c854084100557b, 0x5081b0160045107a0d41888581, 0x9912e214490140240007586, 0x21188158220400080007588, 0x22c1585e0b41582a03a0700789589, 0x124228410a40780e0180240109590, 0xaa13c1c0260300186591, 0x174208480880e81c0280380109592, 0x1c82904a2b0550720d40b08593, 0x188251ac158280440200108597, 0x3d8710520942d04e0900b80f01c034040c59a, 0x28c048030b0130240380580a0959b, 0x520943904e0740b80f01c034040a5a1, 0x1882512c1582804402001085a5, 0x250220e81702803402075a6, 0x7d0ba16c2c83a0700d01502803c070b5b6, 0x16c2c81b0740e01a02e0540a00f01c00c010d5d6, 0x330fc1f01701e03804875eb, 0x6883d0660c42e05203804885ed, 0x9e11c2285603c0506604, 0x5709211c2082b0880b81402603c0700c014024010f60a, 0x3d85b0a2134238100180188619, 0xfa1e81d0380680a81402203c070a621, 0x5b08e0f4198310361701c02e0540880f01c020018f622, 0x1a8251ac1582a0440280108630, 0x1cc1781f0f81e8370680c80609643, 0x2f83f04a1201d02e0500780e01a024040c66a, 0x5d04a150280420800b814026044080b67c, 0xc51ac3082b0540a01087687, 0x1742a0500881082002e05009811020008000d6a6, 0x10081f05c0104719, 0xd85603c0700800c008008876d, 0x2600c1702c050030677d, 0x4a04c0184805c0a00f014020030a85f, 0x1fc3684e07c0b81601e01c0309860, 0xb1c0d81301e02d6901c0280089865, 0x921782b01e0380406875, 0x3f86d0921580f01c020030887f]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x181009, 0x6c0883c0740e01301c030048900c, 0x3e85d09e1242384105c0a01302001c000c012, 0x5709e124250180240287014, 0x410700b01502804c0780e018014010b016, 0x104178150780e81c0260400780e018024010d017, 0x1240d83c0740e01301c0300489021, 0x3e85d042140250420740e01402203c0700c00e01401100aa, 0xfa1742484105c0a013020028008a0b9, 0x4908e1142901e02804870c0, 0x280400700c00c01001400080c1, 0x6c1e03a0700b81301c03004890cc, 0x490881000900400400070db, 0x8e04c190240400780e01a028040a0dc, 0x4d05a09c120170280400780e014018008c0e0, 0x7d09e11c3403a0700b81602804c080b0e2, 0x3385d0ae1242082b05c0780e014008008c0e7, 0xf80e81702c0500980f01c024010a0ef, 0xcc0980305c06850f7, 0x3b8590ae1242383805009880fb, 0x5d09211c178340580a01001e0380500900c008008f0ff, 0x3e85d0b614c0d81101a3e82803a0600b0c101, 0x1f8250461582703c0640c01702003c0700d01401c0090102, 0xfa164278440800e81c02a0500980f01c0300480700a0080012106, 0xfc1782502a120220400700980f018024010d11d, 0x250221681902e0440800f01c034050b120, 0x441702804c0881001e0340509124, 0xb60ec148130221382003e0700c81802e0580981101e0380512125, 0x17c2487a03c0680a00e0100089126, 0x33090100130200280087127, 0x11c2204005c0900f01c0280089128, 0x8e04c150240440780e01a028040a12e, 0x3e85d09e1242383a0700b81602804c080c131, 0x5781902203c2f0580a012823042070098c134, 0x1b60f41d81c0180106142, 0x3786c05e0b41602801c0240109145, 0xb611c4205209c1280f01c034040a147, 0xb611c21014008008614a, 0x198311a0158290500240408158, 0x1981b0221f01d02e0580a01301e038048c15c, 0x238450900e8170280280088160, 0x2102904e0941102101e0380689161, 0x92140230380600981001e038010a165, 0x174278470660940d81101a0242d0400740e01702c0500981001e0380495170, 0x850760e4148250340207179, 0x6c2203c0740e01301c030048917b, 0x2d83b1081382203e0640c0170260440780e01a0280390180, 0x2382e0480800f01a0280088182, 0xba11c2d0580700c81802e0540a01302003c0700a00c0080092190, 0x1f42e8680b01402503a0700a81401c01c010d193, 0xce1642b8470361902f04c0800e01802003c0700c01001c0292196, 0x388550a61445a0b20680c88198, 0x9a1101682c05409c1207199, 0x530a81201d0340580a071a0, 0x921702201c02401061a4, 0x680cc0e01602804c08071a9, 0x248470b81580f01c02401081ab, 0xb61042303c05809861b2, 0x2483f0561782c04a0700c80f018024028c1bb, 0xfa1742483a0700d01702804c080a1bc, 0x4f83f05209c1084808c10081eb, 0xba1042403a0700a061f1, 0xce1d81c0300540780e014008008a206, 0x1f42e85b0920cc1d0380280089216, 0xcc3706c05c0b01502003c0709219, 0x790661f83d03e0740d01701e038048b21d, 0x1682703a05c0a81402003c0709223, 0x1742d84707a0bc108480700c81501e0380500900c0080091225, 0x1782b1141582704a01c0288227, 0x104240440740e01401c024010922b, 0x174198540a41402104004c0881001e028048d232, 0x198130bc150290500981282304205c0881001e034041024e, 0x2b84908e06c2604a0800c81001201c028c258, 0x4c88f0280084259, 0x7e0ac2f0580ac1281c01e030028a262, 0x8f06a0bc118560a8108726e, 0x2d8590520e81c03205c0901001e038068c270, 0x1160fc1585e0ac0786276, 0x248470820fc1781b0880f01c0260400780e0180280490285, 0x15c2383f05e094240440800e81c0280400780e01401c0111290, 0x598a009c1001802e0440808299, 0x16c238480800d01702c05008092a1, 0x2383f06a0bc158250ac140250440841000f01401c01102a2, 0xf619c1f82f04a1f8370680500981001e01c010e2a6, 0x4707e0d4178250b01582804a0881001c02c0500980f01401c01132a9, 0x1f42e8590a20f81c03005409892af, 0x270780c80f01c02401072b8, 0x1f43985d0aa0245507a0b01302403a0700d01602803c0700a01201801152c2, 0x1882f12c2283f0780ec1c03506209c130250480881000f01c01800942d9, 0x2e85b0ec0e81c02a03c0700a00c008008c2e5, 0x1f83505e094470580ac1402704a0880e00f01c02801102e6, 0x7d0ba164258270700c072e7, 0xd41789e0bc1502701e02803892e8, 0x62094108560a011020010008000a2e9, 0x660700c81802c0500981001c024010b2ea, 0x15c248460700c81302003004892eb, 0x8e1202203a0700c81802c0540a01301e0380600a0120080092305, 0x2e85907e0d41782504206c220420800e81c02c0500980f01c0280494316, 0x8e1702201c01c0106318, 0x1f42e8590960e81c0320600a89319, 0x3b0380600b01502804c0780e014008008c31a, 0x670b21141482e0480881001e038068b31b, 0x1dc2d8570920cc1d038028008931c, 0x1502403a0680c816028028048934d, 0x2c80b0f01b03505c0780e01a02c0540a01301c028031034e, 0x27847028008434f, 0xfc1e8291b42682d04803c0709350, 0x11e0c41787e0ec1c03606203c008a351, 0xa61582a0140180086352, 0xe619c2e84907e0bc1281101600c3b0680a80e81c0340580a01301e0380500900e018011a353, 0x1f43385d0921b81d0380680a81400e008000d359, 0x11e0c4178580ac14023042028008a36c, 0xee0cc3403a0700a813020028008a36f, 0x3f04a084320600bc1582001e008000b370, 0x2f8470d00e81c02e0580a01302003c050c371, 0x670ae11c1c0300540780e014008008b37f, 0x3f07c0740b81401e0380488381, 0xae0f4158540800c8638e, 0x3e85d0960a4138380600880f01c024010c3a3, 0x1f82512c1f83b06403c01083a4]
private def patchWords8_1 : List Nat := [0x9705209c1084808c10073a7, 0x330f41a01d03802800873a8, 0x15c270480700c81802e0540a01302003c0700a00c00800913b6, 0x2b84705e1682a0400700a81401e0380500900c00800903f4, 0x2684705a09c1282401e0380509415, 0x770b615c198480740e01502603c070b41f, 0x4b05e0ac1302101e0180088439, 0x1dc2d85709e09c1d02803c070943a, 0x3d0680740e0170280280088447, 0x3d0720740e01902e0540a00f01c028008c474, 0x5d07a0a42804a0700a8747c, 0x1742a87603c0700a00c008008948b, 0xfa1742d83d04e1001c030050088a496, 0x3485d0921c80f01c0240108499, 0x3e85d0921e81d0380680a0849a, 0x4b07e0ec1b03201e01801084ad, 0x5d0920e41589a1141682c01e038030b4c8, 0x8a1702b01e03803064d0, 0x5081b0320042d0580740e084d5, 0x348530921f00f01c02401084dc, 0xee16c2b84b0740e01702a028008a4f9, 0x3386a0740e01802e0540780e014008008c515, 0x470b81681c0320600a81301e0380500900c008008f541, 0x1f82512c1782b04403c010856e, 0x2e83d0721402604a0800c01501c030030c59e, 0x25c1882f0423004006e0c81802804e090100d5a7, 0x4b05e0ac1302201e01801085c7, 0x150260400680c81402002803095c9, 0x3d8960ec1883002804c0800f00c008008c5e3, 0x44048a00a01202003005008095ec, 0x2e8530861044d05a0b01200f01c028008c619, 0x530b41281d02e0540887622, 0x1742c83d072100562d, 0x7d0d20c01502203c070762f, 0xa104e06c058010f41a87641, 0xec0e01802a03c0700a00c008008a64b, 0x7d0e21a01d0380680a07661, 0x7209c1190203c0706665, 0x2e8490b40e81502203c0708666, 0x3e85d0aa10c1a022028008866b, 0x5d0ae10c2085a0900e81a02e0500881001e0380500900c008009366e]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1e00c2005, 0x3e00c2006, 0xa8180100104009, 0xd83a038060400c, 0x6c2c03a04c070500d, 0x36014200f, 0xf61c42013, 0x9207c2201c0240106016, 0x1960fc1e82b03c0706017, 0x2a02c2019, 0x20503e044301a, 0x2a03c201b, 0x921601c0320600a81101e038050a021, 0xc81503c0104022, 0x16c2e02c0500980f01c0240109086, 0x2c84908a0780e0180280488090, 0x360341d02603c070609e, 0x3c03a0700c01502804c0780e014024010c0a2, 0x270dc0e81702c0500901001e038040b0a3, 0x543706a0c801050a6, 0xfc1a8271902202404603c05090a7, 0x530b80780e00e01801070aa, 0x49072064088010880e81a02804c0780e012008008f0af, 0x6ff023c0830b3, 0x278270c8180220400700700900e008000c0b5, 0x214138250b01402604808c10090bb, 0x1e03a0700b80e00e01801080c9, 0x1101902e0540901102003c07090cc, 0x3e8570aa11c1882f1001f83b0700d81802d04e0901102002c0500980f01c02800980ce, 0x270422103203a0700a00e012008000b0d0, 0x730f80780e00e01801070d5, 0x270b41381d02803c07070d7, 0x4907206c2003a0500980f01c024000b0d8, 0x5b0921141c9020740a01301e0380500900c008008f0d9, 0x570b01201d03805009870da, 0xb014c1e03806c0cc1582804a084100b0e2, 0x2604b08c0f01c03501c02803090e4, 0x8c2d0580941181701a02804090eb, 0xac0d8030940e81c02603c07090ef, 0xb01441582804a08410070f0, 0xac2404608009850f2, 0x1641c82e0480780e00e0180109100, 0x3505e1782c0560a0138250440700780e014024010f101, 0x7a0d42804a0840886104, 0x3e8650ba0f4138580940e81c02803c0700a01201c0110105, 0x11c228580740e01501e0380509106, 0x2c82f05606c058480740d01602804c0800f01c0280490109, 0x2483903200c2003a0500980f01c024010c10b, 0x3b8570b00e81c02e0500980f01c028008c10f, 0x2c83d0721100e01201c0108115, 0x770ca14c258380680c81501e0380500900c008008f116, 0x5b09609c128580880e81a02803c0700a012008000f11b, 0xb41501d0340640b011014024030a11c, 0xca1d01d0340640b011014024030a122, 0x3f05a09c22042080090712a, 0x124238450840780a0120080089134, 0x9010c1602804c08c100713b, 0xd90720700a00c0080087141, 0x2b84908e0fc1a82f0560944505a0941102101e0280490144, 0x13c6c05e0b41602504808c0780e014024010d145, 0x921700f01c0240106146, 0xd71b03482c0520941187148, 0xb20ac2904a0740e01301e0380500900e018010e14c, 0x16c2287c0740e01702803c0700a012008008d153, 0x16c2483a0700b81401e03805009004004000d154, 0x770b615c2c03a0700c81702a028008b157, 0x3905a1600e0180280307158, 0xe4198270b015829046030048915b, 0x3f0563602f05a0b01402501c024010b15c, 0x1ae34c3b8571b01602302e05009810014020008e15d, 0x970720cc2c0520300487160, 0x7606c340280100006162, 0x590b80780e00e0180107163, 0x921782e01e0380486167, 0x6c0c81c0100005169, 0x1387a0d41a01d038050088816a, 0x9e1782a01e028048616c, 0x6c0c80bc1682c0500941202301c024010c16e, 0x1960fc1a82b03c050616f, 0xd90720d40f0140180087170, 0x670b21142e0480700c01602a0500980f01c028010f172, 0x530b01281d0380600a87177, 0x2485e0a81080f014024008817a, 0xae13c2f01e030048617b, 0x8e1142403a0680a06181, 0x1f01c03204c0780e00e0180109185, 0x2c8090a41281d0380540a01301e0380500900e018011018c, 0xa714600c318d, 0x128130061501c0280380600a010018010c18f, 0xa714a0143194, 0x3385d0b215c2384505e2101c0300380600901001c0110196, 0xab14e02c319a, 0xaf14e03c319b, 0xb514e054319c, 0xbb14e06c319d, 0x3e8650ba16c1e8270b00e81c0300500700a01201801101a1, 0x3e03a0700b8140260400780e012018010c1a4, 0x19c2f85909e134248090f01d81c03405c0b01502804c0780e01401c03151a5, 0x1dc2c8570a61382403a0540a091a6, 0xca1742784b07a09c2c03a0700c01401e0380500900e01801121ab, 0xca16c2c8450740e01502803c070a1b5, 0x13e0fc148270901180f01c028040a1b7, 0xba1642003404408061b9, 0x7e0e41585e0b01582501e030028a1bd, 0x3ac2c84d0160241c02c05009891be, 0xfb1ce06c31c0, 0x2bc3280f0160043c0760680c0150220400780e01401801111c1, 0x14872070098120220400780e014024030c1c2, 0x3e40021c4, 0x3b8570921601d03405c0b0140260480800f01c03004101c5, 0xca1141c82902600c2402c0480700a010018010e1c7, 0x4908e0fc1a82f0560940d88a0b41602804a0840a00f01402403931c8, 0x6f5037bd831ca, 0x63503b8d831ce, 0x1242c03a0700b81402603c0700a012018010d1cf, 0x521c0310300440800f01c024010a1d0, 0xba1241c82b1141682c05209c1100f01c028030e1d2, 0x1e8211b81702b04003800081d4, 0xa40d81901bc481902003c07091d5, 0x64303b91031da]
private def patchWords9_1 : List Nat := [0x580940e81c0320600a871db, 0x450a4100190260400780e018028048b1ee, 0xa40d80d0bc168270480800e81c02e03c070d1f0, 0x1bfc2f84b0860a43e04e0740e00f01c0280480700400400111f3, 0x1f43a85509e1141d02e05009011020008008d1f7, 0x1f42e85b0740e01a02e0540a00f01c028008d1fd, 0x3203c058011601c03306009c1281d03805c0a8e200, 0x1642583a0700a01301e03805009004004000d201, 0x590841000a0040040007204, 0xfc148210901000f01c0240109205, 0x41e0082209, 0x7d0a610c1d0380600a80a012004000b20c, 0x3f03e0700b80f018028038820e, 0x5b0920bc2c03a0700a01301e0380500900e018010f210, 0x163839038050060040040008219, 0x9a124058760940e81702c0500981201a024040e21c, 0x5708e04c321f, 0x6b01e0380500800c0080088225, 0x2b8530740b814014020008822d, 0x14c2686a0640b0150120180289241, 0x14c268740680c8160140240309242, 0x590a41000a012008000726c, 0x1941982704a1602203a0700d01401e0380500900e0180111273, 0xfa1942e8270b00e81c0340500780e014024010e274, 0x598aa0a01382503005c0a88275, 0x1fc0680b012014018660941102102c050098d27d, 0x1068090068484281, 0xb81100e01201c0106284, 0x213006850328b, 0x3285b08a09c2e03a0700c01401e0380500900e018011028d, 0x340600901001a02e050080829e, 0x3d0901101d03805c0a01302003c0700c014024010f2a7, 0x3284507a09c2c03a0700c01401e0380500900e01801102a8, 0x3e0640740b81401c02401082b6, 0x2cd036b3832cb, 0x5d0941081d03005408872cf, 0x709037c2832d8, 0x650b61141383a0700a00f01c028008b2d9, 0x270f41901d0380500900f01c028008b305, 0x1a43c0380600a80f01c0240109313, 0x211281d83a0600280007316, 0x230bc1281701a0200087327, 0x41e03c2338, 0x254428580a01185341, 0x3901e280270460800987347, 0xfa1742403a0700c01502804c0780e014024010e35c, 0xab0160240082804c0807362, 0x450b01201d0380500987371, 0xa701e02c2704a05c0a87377, 0x58b20a412823032054098837d, 0xab016024240460500987380, 0x11c1a84a0740b80f01a0240409384, 0xa501a0240284c0901187386, 0x1642284805c0b01402603c0509387, 0x78ac09c1302302e058098838f, 0x5583b0160241a02804c0488399, 0x78bc0b81382303c05c098839f, 0xa701600c2d04a08810873a9, 0xfb0360440683005809873aa, 0x5d0b41201d0380680a073ae, 0x8c2704a05c0a01001a02000893b7, 0x20102a07833be, 0x1fc2f84707602c0185a0940c016028038048d3d0, 0x29c058050dc1a83205608810893e7, 0xa701600c5202a048088740f, 0xa70160140184a0881087410, 0x3b8670be11c3f04203c0688413, 0x3b86708e1f82a04203c068841a, 0xfe17c2280d0160240280309011815026048088e421, 0x7f012014540a614828833064048088b422, 0x8243f80d016024018680941102102c050098d426, 0x670be11c3e04203c0687427, 0x18e09c0f01a0280406429, 0x350a0130250420740b80f01a024040b430]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x360702000, 0x5803c0703001, 0x341c02803c0705002, 0x441c02803c0705006, 0x440700b81402603c0707009, 0xec0884405c0a01301e038030900b, 0x1be3102904e09411021040020008a00c, 0x250880e01402603c070700d, 0x7e034048440740a01301e038040a010, 0x3f04a1101d02e0500980f01c020008b012, 0x178640740e01602803c0708014, 0x5f07e1582202804c0901001e034040b015, 0xb614c278540280306016, 0x7e1202203a05c0a00f01c024040a017, 0xec1b00e0140200306034, 0x2404005c0a0130200280088035, 0x9210c098320580a01302003c070a055, 0x5208c0882e03c070605d, 0xd907209c6101e034008705f, 0x298511682c82103e0680c81802c04c0880f01a0200090063, 0x17c298510720940683e0640c01702a04c0880f01a0200091064, 0x37c6404e0981202301e0340089069, 0x5d0b21281d03005408870bf]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 100 768 tree10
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
  checkChunk 12 4095 100 143 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 45434016 0 ps49 [(11, false), (27, true)] 2326 c49_n12_28input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c49_n12_28

private theorem c49_n12_28 (h0 : CheckpointCase_c49_n12_28.chunkGoal0) (h1 : CheckpointCase_c49_n12_28.chunkGoal1) (h2 : CheckpointCase_c49_n12_28.chunkGoal2) (h3 : CheckpointCase_c49_n12_28.chunkGoal3) (h4 : CheckpointCase_c49_n12_28.chunkGoal4) (h5 : CheckpointCase_c49_n12_28.chunkGoal5) (h6 : CheckpointCase_c49_n12_28.chunkGoal6) (h7 : CheckpointCase_c49_n12_28.chunkGoal7) (h8 : CheckpointCase_c49_n12_28.chunkGoal8) (h9 : CheckpointCase_c49_n12_28.chunkGoal9) (h10 : CheckpointCase_c49_n12_28.chunkGoal10) (h11 : CheckpointCase_c49_n12_28.chunkGoal11) : ReplayGoal 45434016 0 [(11, false), (27, true)] :=
  recipe_sound (pairPermsOK (ps := ps49) permsOK49) (by decide)
    (fun v => CheckpointCase_c49_n12_28.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c49_n12_28.chunkGoal0 ∧ CheckpointCase_c49_n12_28.chunkGoal1 ∧ CheckpointCase_c49_n12_28.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c49_n12_28.chunkGoal3 ∧ CheckpointCase_c49_n12_28.chunkGoal4 ∧ CheckpointCase_c49_n12_28.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c49_n12_28.chunkGoal6 ∧ CheckpointCase_c49_n12_28.chunkGoal7 ∧ CheckpointCase_c49_n12_28.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c49_n12_28.chunkGoal9 ∧ CheckpointCase_c49_n12_28.chunkGoal10 ∧ CheckpointCase_c49_n12_28.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c49_n12_28 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
