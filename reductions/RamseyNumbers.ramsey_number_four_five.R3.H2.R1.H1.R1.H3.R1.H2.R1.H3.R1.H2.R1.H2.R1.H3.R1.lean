import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps90 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 2, 1, 3, 5, 4, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 2, 1, 3, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK90 : ps90.all (permOK (FixedA 104368432)) = true := by decide +kernel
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

private def c90_n12_28_n44input : List Nat := [0x5800100700021810004222000804c00102840020128004180800811100102060020882004028400803080104090020112004100c008011801088080201090040206008020c01003040210108040061008011201060020208804040140808204101001820204084040050808, 0x4440020098004050800804500102810020222004020c00802840100308021009004081200802240108018020023004120100805020100824021001804010300824010100882021008404020480818008108041020408204003040840108101021020e0000215000040a80008, 0x20480400890082006010100c020011804088080820090100212020800c040081808008301000c102080420408084080030810400902001120406002080880410014082080410404082080030410401082010210400142081a000082a000102a000202a000402a000802c0010, 0x40c08004181012008200441040018208100841020048200089040300108044021000a0420402084000c10810042101c000102a0002015000400b000800e001030200204440040098008050801002500203010040222008200c010081802022080400a100800c20104024020, 0x6800080a800100a800200a800400a800800b001000e0020302004044400800980100508020045004004a00806020100a04020088804080300801060100882020028404003080810090100112020400c0402018080023010120102022020400a0408100481001090204006040, 0x4481010030200806040008c080480410088082002810404012080082410008482020030400206080020c100900420022084000c108080421008084200030840400908008121000224200c004401100880028110100822008104400060880802110020422000284403800040, 0x281201008240081048000609008021200204240002848038000806800100a800200a800400a800800a801000b002000e0040302008044401000980200508040045008004a01006020200a0404008880808030100206020020c0401104080050810006102020120401024080, 0x8030200206040020c080110410005082000610402012080102410004482010030400806080008c100480420088084002810804012100082420008484020030800206100020c200900440022088000c110080422008084400030880400910008122000224400c004801100900, 0x80424008084800030900400920008124000224800c005001100a00028140100828008105000060a008021400204280002850038001006800200a800400a800800a801000a802000b004000e0080302010044402000980400508080045010004a02006020400a040800888100, 0x44404000980800508100045020004a04006020800a0410008882008030400206080020c100110420005084000610802012100102420004484010030800806100008c200480440088088002811004012200082440008488020031000206200020c400900480022090000c1200, 0x82480008490020032000206400020c8009005000220a0000c140080428008085000030a00400940008128000225000c006001100c00028180100830008106000060c008021800204300002860038002006800400a800800a801000a802000a804000b008000e01003020200, 0x6800800a801000a802000a804000a808000b010000e0200302040044408000981000508200045040004a08006021000a0420008884008030800206100020c200110440005088000611002012200102440004488010031000806200008c400480480088090002812004012400, 0x4040410408082011010400602081020410084082002810410082081010410022082000c104020420802084100210820012104000c208400441008088200811040012208000c41080048200409040041208004241000248204005040100a08008141000828200085043800400, 0x1108100061020102204010440801088100091020006204200240804048100409020009204200140801028100105020010a040009408100181004030200206040020c080021810a000820c001042200208140041044008204401040280208030041009008200a010400c0208, 0x8040a00808140003028400105008020a00204142000428100085010010a00402140020428002085000210a0a001020c002042200408140081044010204402040280408030081009010200a02042020408204081008810200302040810408042081001410208042040808408, 0x21220a000140c00028240005028000a08800140500028050005011000a00a001400c0028044005004800a00300142010028102005000c00a10040140208028021005080100a02020140204028008805080080a04010140102028010405001080a000901400060284002050, 0x204022008804400300884010110102022010404401080884008110101022010204400440884004110200822008104400820880084110004822000304420010880402110040422000184420008880401110010222000844420004881000910100122004024400204880020910, 0x1100c10010180802030020406080040c08008180101030010206080020c08004180040830004106080010c04002180400430010086000810c0a000440c00088240011028002208800440500088050011011002200a004400c00880440110048022003004420100882020110, 0x24141000428100085000810a00082141000228080045008008a002011400102280008450300006050000c060001811000300a0006022000c02200180140030018006004800c00500180060030402006040400c04080180110030006006080200c008401800280304008060, 0x4400140280028088005008800a00500140060028012005001400a00180141008028101005010200a00440140018028200805008100a00420140014028200405010080a01010140022028000c05040040a02008140081028008205000840a08004140800828010105001020a0, 0x80109000061200006240400248040049000809200003240400148080019000403201400140110028001805010080a00810140006028080205000140a00804140080828001105000060a00012140000c28040045000408a0000314020012800012500c00028140005018000a0, 0x10206001040c00108180005030080106004020c00404180040830001106000060c02002180020430002086000210c00012180000c30000246000018c02000980040130020016002002c00c00240110048008809000501202010240202048000c090100412001082400050480, 0x8008a00401140010228001045000108a00009140000628040025000804a000019402000a8020015000802a000205400020a8000095008001a000043401400180240030028006002800c00440180044030004806000500c00060180402030020406000880c000301804010300, 0x602032404406440280c80150192006032200c06504040ca0088190411032801206404140c8201819000b032000e06540028022005001400a00140140012028040205002040a00018140200828008105000820a00084140002828040085002010a0020214002042800088500, 0x7053480006708000cc9000198600033820006684000ce040019a080033210006449000ca1100194120032424006409800c80b001942100320c2006502400c81280194088032211006500a00c90820192084032210806441100c80a2019009403200a806490080c8901019, 0x409005204a00a4602014a044029108805280500a48410149042029108405220880a4051014804a029005405248040a44808148301029202205204440a440281480150292006052200c0a4300414a080829090105280220a4104414a0048290809052020a0a40054148005829, 0x14409201281240150249201049120209240441244028248015049200609218021250404248480849041109210121240414248201849000b092000e126600014c600029890005341000a46100148920029094005284400a50480149090029026005202c00a50840148308029, 0x151120806224002c44800388998000934800126300024e10004992000930c00127040024d08004989000938100126820024c84004918400921280125088024a090049212009204c0124058024a04804918080928110124422024a014049210409241081244210248822049, 0x26011202c0225084044830808940901123010225022044884408940281124208224821044884208910441120288224025044802a089240211224042241808449011089100a112005422480184488030890c011128202224240444a008889041111280122242024448082889, 0x100a212005442480188488031090c012128202424240484a008909041121280124242024848201909000b212000e426600044d2000898c001138400226480044c300089c1001134200226240044e040089a08011321002246100448920089094011284402250480449090089, 0xa1002131200427020084d0401099080212308042449008484a010942202128240424848084813010901602128420424184084a04810918082128110424422084a01410921042124108424421084882210901442120128424015084920110912022120c044248088848111109, 0x210406241080c44210188822031014406201280c4015018920103112020620c040c48088188111031100a06200540c48018188803031410106280220c4104418a0048310105062002a0c4100c18800583100070633000426900084c600109c2002132400426180084e080109, 0x2006122200c245040448a00889104111228012244041448800a89104031220016244001c48d200031c20006324000c6180018e080031a10006381000c64200188920031422006282400c48480188130031016006284200c4184018a048031025006281100c4422018a014031, 0x86001238200246840048e04009190801222480245088048a090091212012204c0244058048a10809106101228120244094048a04409110881228050244841048904209110841222088244051048804a091005412248042444808488301091202212204442444028488015091, 0x2504228110844422108a01421121044224108844421108882221101444220128844015108920121112024220c048448089088111211100a4220054844801908880321141014228022844104508a004a110105422002a844100d088005a1100074234800247080048c900091, 0x20228220445044402a0880154112006822200d045040608a008c1104118228013044041608800ac1104038220017044001e08d200211c2004232400846180108e080211a1004238100846820108c84021112404228440844848108813021101604228420844184108a048211, 0xa4008238401046480208c300411c1008234201047020208d04041190808222481045088208a090411212082204c1044058208a10841106108228121044094208a04441110888228051044841208904241110848222089044051208804a41100548224805044480a088301411, 0x18082428110484422090a01412121042424108484421090882212101442420128484015090920112112022420c044848088908111121100a242005448480189088031210c012428202484240490a00892104112428012484202490808292100152420806484002c908003921, 0x544424804884480910830122120224420444884402910801522110064421802884240510a008a21041144280128842025108082a2100154420806884002d108003a2118402422480484250090a1101214120242424048409809080b012142102420c204850240908128121, 0x4038420017084001e10cc002218c004432400886840110c480221a08044321008846101108920221094044284408850481109090221026044202c08850841108308221409044204a0884602110a04422110884428050884841110904222110844422088884051110804a221, 0x1608428421084184210812842118088428111084422210a01442121048424109084421210882242101448420129084015210920142112028420c05084808a108111421100a8420055084801a1088034210c0184282030842406108208c2140098421013084041610800ac21, 0x20841822088304025060802a0c12402182240430480886081110c1100a182005430480186088030c10c011828202304240460a0088c10411182801230420246080828c100151820806304002c6080038c18c0084321010846102108920421094084284410848482108130421, 0x108428220885040510a0804a141005428248045044808a083011412022282044450400a8a09003141100628282025042404a0a008941041128280125042024a0808294100152820806504002ca080039411840182128030409806080b00c1061018204a030442206090820c1, 0x222302201460400a8c09003181100630218026050404c08480981401130208226050024c084049810105302002a604100cc0800598100073032401104821220900344100158820c20904801920a090141212028204c05050240a08128141408828280505048410a09042141, 0x860030382006070200c0d040181908030230806044900c084a0181422030282406048480c08130181016030284206041840c0a048181025030230106050220c08844181402830242086048210c08842181104430202886040250c0802a181240230224046041808c09011181, 0x260c0202c1804602300a0446011088c02805180484130090426011044c020289804025300802a6012402c022405804180b008805601002ac02200d804300700a080e010901c028023804104700a004e010809c02020b8040057008201e01000bc0318006070800c0c900181, 0x2807240080e440101c8082039008407200880e400501c9001039100207208040e408081c8011039000a072000c0e500041c8008839000507200060e6600300c600601c200c032401806180300e080601a100c0312018070203008c206011240c0212818050483009090601, 0x401132002226400244c8002899000313380000e680001c9200039820007284000e448001c8300039410007242000e602001ca040039208007221000e409001ca010039202007204400e404801c8030039401007208200e408401c8048039005007280100e440201c8044039, 0x2080132210026441004c81200990140132804026480804c81100990060132802026410404c8108099009013200a026500204c88040990088132005026480104c88020990104132010826401104c800a0992002132200426410084c81010990022132001426400184ca000899, 0x200425220084a40410948042129004425200284a48008948801129040225204044a40088948005129000625280024a420049480089290009252000a4a4000c94e000099a000133200026610004c92000998200132840026448004c83000994100132420026602004ca040099, 0xa00025310004a460009492001290c0025304004a50800948900129060025282004a48400948480129808025281004a48200948840129084025204804a50080949010129022025202404a4018094a008129041025204204a40240948028129400825210104a40220948014129, 0x4080192410032442006488200c90840192048032500806490100c9022019200c032500406482080c90210192012032500206488040c90808192011032400a06488020c90104192010832400506488010c904021920014324001864a0008c90801192080232404046480088c9, 0x402029240405240480a48030149041029201205240140a4a004149080829201105240410a48022149200229200145242004a4800894900092938000326800064c8000c98800192300032610006492000c90c00193040032508006489000c906001924200324240064c0400c9, 0x2831220086240410c48042189200231208046240028c48003189400131210026241004c480089890009312000a624000cc4e000149a00029320005262000a48c00149240029218005250800a48900149060029282005248400a48480149808029241005244200a48420149, 0x840031248006243000c4c100189420031224006241800c4a080189210031212006260200c4a040189208031221006244100c48420189024031202806250080c49010189022031202406240180c4a008189041031204206240240c48028189400831220106242020c48044189, 0x401046208208c40841188048231005046280108c44021188044231002846240088c44011188082231008446200888c40051189001231100246208048c40089188005231000646280028c41005188080a31001146200128c4001518e000189a00031320006262000c48c00189, 0x40286204050c4008a188005431000686280030c41006188008c310009862000b0c4000e18e000231a00046320008c61001189200231820046224008c4180118c080231410046242008c60201189040231108046220808c4090118a010231202046204408c40481188030231, 0x3c2248010c44802188300431210086241010c44202188820431024086202810c50082189010431022086202410c4018218a008431041086204210c40242188028431400886220110c40222188014431200486220090c40412188042431004486200290c4800a188801431, 0xc000c234001846400308c2006112400c23040184508030889006110600c23020184504030890806118080c224101844420308a0106112020c22044184500430882086110210c22012184402230880146111002c220805844080b0880036114001c2208038440047088004e11, 0x1040c42108188409031080a06212020c42044188404831080306210410c420421884014310a0046211008c42101188402231080146212004c42200988404131080426210044c420029884800b1088016210402c420045884002b108400e210401c4202038840027108002e21, 0x1008c8240099040017208001e41104038210807040900e0a0101c1006038204207040240e080281c1002838240087044010e080821c1001438204047040088e080051c1000638200227040024e080029c10003382300188490031086006211200c420c018848403108480621, 0xd30701500018c500031890006311000c6208018c408031880806310080c6200818c400831880086310008c6200098c4000b188000e31800039280007248000e488001c9080039208007240800e480801c9008039200807240080e480081c9000839200087240008e480009c9, 0x408038041007000200e020201c0204038000807010000e010001c0000038001005010100a01020140004028080005008000a000001400100180818030083006000600c04080180410030002006020200c02040180008030100006010000c0000019a60e40b4c1c416983822, 0x6800880b0090016002002c043c05808700b008d016021802c042c05808500b000a016011202c022005804380b0007016020c02c041405804280b0005016010802c020c05804100b0002016020202c020405800080b0080016000002c0010038081807008300e000601c, 0x8088080811008102200020440200088000011000601e010a03c001407804200f010301e000603c020807800100f008101e010003c000007800400d008701a000e034021806804280d000501a0108034040c06804180d000301a0104034000806804080d000101a0100034, 0x409804001300000260024044024408800881100900220020044043c088087011008e022011a0440430088046011010b02201160440428088045011000a022011204402200880838110087022020c044041408804281100050220108044040c08804181100030220104044, 0x280a8044815008802a010e05404180a8003015010502a010a05400140a8042015008302a000605402080a8001015010102a010205400040a8040015000002a001204c02200980838130106026000c04c02140980420130103026010604c02080980010130101026010204c, 0x2240b8044017010702e000e05c04180b8003017008502e000a05c02100b8081817008302e000605c04080b8041017000202e020205c02040b8000817008002e000005c004c0a8089015001202a012205402400a8008015010f02a021c05402340a8086015010b02a0214054, 0x1c05c04340b8046017008b02e011405c]


namespace CheckpointCase_c90_n12_28_n44
private def coreWords_0 : List Nat := [0x3c02c0043, 0x6402c0043, 0x3c0340043, 0x6c0340043, 0x4c03c0043, 0x6c04c0043, 0x6c0640043, 0x4402400c3, 0x3c03400c3, 0x7403400c3, 0x4403c00c3, 0x4c01c0143, 0x5401c0143, 0x5402c0143, 0x740540143, 0x4402401c3, 0x6c02401c3, 0x5403401c3, 0x6c03401c3, 0x4c04401c3, 0x5404401c3, 0x6c04c01c3, 0x6402c0243, 0x640440243, 0x6c0640243, 0x5403c02c3, 0x6405402c3, 0x5403c0343, 0x740540343, 0x7406c0343, 0x4c04403c3, 0x5404403c3, 0x640540443, 0x740640543, 0x7406c0643, 0xe40ac0843, 0xfc0ac0843, 0xbc0b40843, 0xec0b40843, 0xfc0b40843, 0xec0e40843, 0xa408c2, 0xfc0b408c3, 0xbc08c2, 0xf408c2, 0xd409c0943, 0xfc09c0943, 0xac0942, 0xcc0942, 0xf40942, 0xc40a409c3, 0xfc0a409c3, 0xd40b409c3, 0xec0b409c3, 0xfc0b409c3, 0xcc0c409c3, 0xd40c409c3, 0xac0a42, 0xe40c40a43, 0xec0a42, 0xbc0ac2, 0xe40d40ac3, 0xd40bc0b43, 0xf40d40b43, 0xd40c40bc3, 0xcc0bc2, 0xe40d40c43, 0xec0cc2, 0xf40e40d43, 0xf40ec2, 0x13c12c1043, 0x16412c1043, 0x17c12c1043, 0x13c1341043, 0x16c1341043, 0x17c1341043, 0x14c13c1043, 0x16c14c1043, 0x16c1641043, 0x14412410c3, 0x17c12410c3, 0x13c13410c3, 0x17413410c3, 0x17c13410c3, 0x14413c10c3, 0x14c11c1143, 0x15411c1143, 0x17c11c1143, 0x15412c1143, 0x17c12c1143, 0x1741541143, 0x14412411c3, 0x16c12411c3, 0x17c12411c3, 0x15413411c3, 0x16c13411c3, 0x17c13411c3, 0x14c14411c3, 0x15414411c3, 0x16c14c11c3, 0x16412c1243, 0x17c12c1243, 0x1641441243, 0x16c1641243, 0x15413c12c3, 0x16415412c3, 0x15413c1343, 0x1741541343, 0x17416c1343, 0x14c14413c3, 0x15414413c3, 0x1641541443, 0x1741641543, 0x17416c1643, 0x1fc1ac1843, 0x1bc1b41843, 0x1fc1b41843, 0x1cc1bc1843, 0x1ec1cc1843, 0x1ec1e41843]
private def coreWords_1 : List Nat := [0x1c41a418c3, 0x1fc1a418c3, 0x1fc1b418c3, 0x1c41bc18c3, 0x1dc1bc18c3, 0x1f41dc18c3, 0x1cc19c1943, 0x1d419c1943, 0x1fc19c1943, 0x1d41ac1943, 0x1fc1ac1943, 0x1dc1cc1943, 0x1f41d41943, 0x1f41dc1943, 0x1c41a419c3, 0x1ec1a419c3, 0x1fc1a419c3, 0x1d41b419c3, 0x1fc1b419c3, 0x1cc1c419c3, 0x1d41c419c3, 0x1ec1cc19c3, 0x1dc1ac1a43, 0x1fc1ac1a43, 0x1e41c41a43, 0x1ec1dc1a43, 0x1ec1e41a43, 0x1d41bc1ac3, 0x1dc1bc1ac3, 0x1e41d41ac3, 0x1d41bc1b43, 0x1f41d41b43, 0x1f41ec1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x1f41ec1dc3, 0x1f41ec1e43, 0x23c22c2043, 0x26422c2043, 0x27c22c2043, 0x23c2342043, 0x26c2342043, 0x27c2342043, 0x24c23c2043, 0x26c24c2043, 0x26c2642043, 0x24422420c3, 0x25c22420c3, 0x27c22420c3, 0x23c23420c3, 0x27423420c3, 0x27c23420c3, 0x24423c20c3, 0x25c23c20c3, 0x27425c20c3, 0x24c21c2143, 0x25421c2143, 0x27c21c2143, 0x25422c2143, 0x25c22c2143, 0x27c22c2143, 0x25c24c2143, 0x2742542143, 0x27425c2143, 0x24422421c3, 0x26c22421c3, 0x27c22421c3, 0x25423421c3, 0x26c23421c3, 0x27c23421c3, 0x24c24421c3, 0x25424421c3, 0x26c24c21c3, 0x25c22c2243, 0x26422c2243, 0x27c22c2243, 0x2642442243, 0x26c25c2243, 0x26c2642243, 0x25423c22c3, 0x25c23c22c3, 0x26425422c3, 0x25423c2343, 0x2742542343, 0x27426c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x2642542443, 0x26c25c24c3, 0x2742642543, 0x27426c25c3, 0x27426c2643, 0x2bc2ac2843, 0x2e42ac2843, 0x2fc2ac2843, 0x2bc2b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2cc2bc2843, 0x2ec2cc2843, 0x2ec2e42843, 0x2c42a428c3, 0x2dc2a428c3, 0x2fc2a428c3, 0x2bc2b428c3, 0x2f42b428c3, 0x2fc2b428c3, 0x2c42bc28c3, 0x2dc2bc28c3, 0x2f42dc28c3, 0x2cc29c2943, 0x2d429c2943, 0x2fc29c2943, 0x2d42ac2943, 0x2dc2ac2943]
private def coreWords_2 : List Nat := [0x2fc2ac2943, 0x2dc2cc2943, 0x2f42d42943, 0x2f42dc2943, 0x2c42a429c3, 0x2ec2a429c3, 0x2fc2a429c3, 0x2d42b429c3, 0x2ec2b429c3, 0x2fc2b429c3, 0x2cc2c429c3, 0x2d42c429c3, 0x2ec2cc29c3, 0x2dc2ac2a43, 0x2e42ac2a43, 0x2fc2ac2a43, 0x2e42c42a43, 0x2ec2dc2a43, 0x2ec2e42a43, 0x2d42bc2ac3, 0x2dc2bc2ac3, 0x2e42d42ac3, 0x2d42bc2b43, 0x2f42d42b43, 0x2f42ec2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x2f42ec2dc3, 0x2f42ec2e43, 0x33c32c3043, 0x36432c3043, 0x37c32c3043, 0x33c3343043, 0x36c3343043, 0x37c3343043, 0x34c33c3043, 0x36c34c3043, 0x36c3643043, 0x34432430c3, 0x35c32430c3, 0x37c32430c3, 0x33c33430c3, 0x37433430c3, 0x37c33430c3, 0x34433c30c3, 0x35c33c30c3, 0x37435c30c3, 0x34c31c3143, 0x35431c3143, 0x37c31c3143, 0x35432c3143, 0x35c32c3143, 0x37c32c3143, 0x35c34c3143, 0x3743543143, 0x37435c3143, 0x34432431c3, 0x36c32431c3, 0x37c32431c3, 0x35433431c3, 0x36c33431c3, 0x37c33431c3, 0x34c34431c3, 0x35434431c3, 0x36c34c31c3, 0x35c32c3243, 0x36432c3243, 0x37c32c3243, 0x3643443243, 0x36c35c3243, 0x36c3643243, 0x35433c32c3, 0x35c33c32c3, 0x36435432c3, 0x35433c3343, 0x3743543343, 0x37436c3343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x3643543443, 0x36c35c34c3, 0x3743643543, 0x37436c35c3, 0x37436c3643, 0x3bc3ac3843, 0x3e43ac3843, 0x3fc3ac3843, 0x3bc3b43843, 0x3ec3b43843, 0x3fc3b43843, 0x3cc3bc3843, 0x3ec3cc3843, 0x3ec3e43843, 0x3c43a438c3, 0x3dc3a438c3, 0x3fc3a438c3, 0x3bc3b438c3, 0x3f43b438c3, 0x3fc3b438c3, 0x3c43bc38c3, 0x3dc3bc38c3, 0x3f43dc38c3, 0x3cc39c3943, 0x3d439c3943, 0x3fc39c3943, 0x3d43ac3943, 0x3dc3ac3943, 0x3fc3ac3943, 0x3dc3cc3943, 0x3f43d43943, 0x3f43dc3943, 0x3c43a439c3, 0x3ec3a439c3, 0x3fc3a439c3, 0x3d43b439c3]
private def coreWords_3 : List Nat := [0x3ec3b439c3, 0x3fc3b439c3, 0x3cc3c439c3, 0x3d43c439c3, 0x3ec3cc39c3, 0x3dc3ac3a43, 0x3e43ac3a43, 0x3fc3ac3a43, 0x3e43c43a43, 0x3ec3dc3a43, 0x3ec3e43a43, 0x3d43bc3ac3, 0x3dc3bc3ac3, 0x3e43d43ac3, 0x3d43bc3b43, 0x3f43d43b43, 0x3f43ec3b43, 0x3cc3c43bc3, 0x3d43c43bc3, 0x3dc3cc3bc3, 0x3e43d43c43, 0x3ec3dc3cc3, 0x3f43e43d43, 0x3f43ec3dc3, 0x3f43ec3e43, 0x32c30402c0044, 0x3343040340044, 0x33c30403c0044, 0x34c30404c0044, 0x3643040640044, 0x32430c02400c4, 0x33430c03400c4, 0x33c30c03c00c4, 0x34430c04400c4, 0x37430c07400c4, 0x31c31401c0144, 0x32c31402c0144, 0x34c31404c0144, 0x3543140540144, 0x3743140740144, 0x32431c02401c4, 0x33431c03401c4, 0x34431c04401c4, 0x34c31c04c01c4, 0x35431c05401c4, 0x32c32402c0244, 0x3443240440244, 0x3643240640244, 0x36c32406c0244, 0x33c32c03c02c4, 0x35432c05402c4, 0x36432c06402c4, 0x33c33403c0344, 0x3543340540344, 0x36c33406c0344, 0x3743340740344, 0x34433c04403c4, 0x34c33c04c03c4, 0x35433c05403c4, 0x34c34404c0444, 0x3543440540444, 0x3643440640444, 0x36c34c06c04c4, 0x3643540640544, 0x3743540740544, 0x36c36406c0644, 0x3743640740644, 0x3ac38402c0044, 0x3b43840340044, 0x3bc38403c0044, 0x3cc38404c0044, 0x3e43840640044, 0x3a438c02400c4, 0x3b438c03400c4, 0x3bc38c03c00c4, 0x3c438c04400c4, 0x3f438c07400c4, 0x3ac39402c0144, 0x3cc39404c0144, 0x3d43940540144, 0x3f43940740144, 0x3a439c02401c4, 0x3b439c03401c4, 0x3c439c04401c4, 0x3cc39c04c01c4, 0x3d439c05401c4, 0x3ac3a402c0244, 0x3c43a40440244, 0x3e43a40640244, 0x3ec3a406c0244, 0x3bc3ac03c02c4, 0x3d43ac05402c4, 0x3e43ac06402c4, 0x3bc3b403c0344, 0x3d43b40540344, 0x3ec3b406c0344, 0x3f43b40740344, 0x3cc3bc04c03c4, 0x3d43bc05403c4, 0x3cc3c404c0444, 0x3d43c40540444, 0x3e43c40640444, 0x3ec3cc06c04c4, 0x3e43d40640544, 0x3f43d40740544, 0x3ec3e406c0644, 0x3f43e40740644, 0x1ac1840ac0844, 0x1b41840b40844, 0x1bc1840bc0844, 0x1cc1840cc0844, 0x1e41840e40844, 0x1ec1840ec0844, 0x1fc1840fc0844, 0x1c418c0c408c4, 0x1dc18c08c3, 0x1fc18c0fc08c4, 0x19c19409c0944, 0x1d41940d40944, 0x1dc1940943]
private def coreWords_4 : List Nat := [0x1fc1940fc0944, 0x1a419c0a409c4, 0x1b419c0b409c4, 0x1c419c0c409c4, 0x1cc19c0cc09c4, 0x1d419c0d409c4, 0x1ec19c0ec09c4, 0x1fc19c0fc09c4, 0x1c41a40c40a44, 0x1dc1a40a43, 0x1e41a40e40a44, 0x1fc1a40fc0a44, 0x1d41ac0d40ac4, 0x1dc1ac0ac3, 0x1fc1ac0fc0ac4, 0x1bc1b40bc0b44, 0x1ec1b40ec0b44, 0x1fc1b40fc0b44, 0x1c41bc0c40bc4, 0x1d41bc0d40bc4, 0x1dc1bc0bc3, 0x1cc1c40cc0c44, 0x1d41c40d40c44, 0x1e41c40e40c44, 0x1dc1cc0cc3, 0x1e41d40e40d44, 0x1f41d40f40d44, 0x1ec1dc0ec3, 0x1f41dc0f43, 0x1ec1e40ec0e44, 0x1f41e40f40e44, 0x2ac2840ac0844, 0x2b42840b40844, 0x2bc2840bc0844, 0x2cc2840cc0844, 0x2e42840e40844, 0x2ec2840ec0844, 0x2fc2840fc0844, 0x2b428c0b408c4, 0x2c428c0c408c4, 0x2dc28c08c3, 0x2fc28c0fc08c4, 0x29c29409c0944, 0x2d42940d40944, 0x2dc2940943, 0x2fc2940fc0944, 0x2a429c0a409c4, 0x2b429c0b409c4, 0x2c429c0c409c4, 0x2cc29c0cc09c4, 0x2d429c0d409c4, 0x2ec29c0ec09c4, 0x2fc29c0fc09c4, 0x2c42a40c40a44, 0x2dc2a40a43, 0x2e42a40e40a44, 0x2fc2a40fc0a44, 0x2d42ac0d40ac4, 0x2dc2ac0ac3, 0x2e42ac0e40ac4, 0x2fc2ac0fc0ac4, 0x2bc2b40bc0b44, 0x2d42b40d40b44, 0x2ec2b40ec0b44, 0x2f42b40f40b44, 0x2fc2b40fc0b44, 0x2c42bc0c40bc4, 0x2d42bc0d40bc4, 0x2dc2bc0bc3, 0x2cc2c40cc0c44, 0x2d42c40d40c44, 0x2e42c40e40c44, 0x2dc2cc0cc3, 0x2e42d40e40d44, 0x2f42d40f40d44, 0x2ec2dc0ec3, 0x2f42dc0f43, 0x2ec2e40ec0e44, 0x2f42e40f40e44, 0x1bc18413c1044, 0x1cc18414c1044, 0x1e41841641044, 0x1ec18416c1044, 0x1fc18417c1044, 0x1bc18c13c10c4, 0x1c418c14410c4, 0x1f418c17410c4, 0x1fc18c17c10c4, 0x1cc19414c1144, 0x1d41941541144, 0x1f41941741144, 0x1fc19417c1144, 0x1d419c15411c4, 0x1ec19c16c11c4, 0x1fc19c17c11c4, 0x1c41a41441244, 0x1fc1a417c1244, 0x1bc1ac13c12c4, 0x1d41ac15412c4, 0x1fc1ac17c12c4, 0x1bc1b413c1344, 0x1d41b41541344, 0x1ec1b416c1344, 0x1f41b41741344, 0x1fc1b417c1344, 0x1c41bc14413c4, 0x1cc1bc14c13c4, 0x1d41bc15413c4, 0x1cc1c414c1444, 0x1d41c41541444, 0x1e41c41641444, 0x1ec1cc16c14c4, 0x1e41d41641544, 0x1f41d41741544, 0x1ec1e416c1644, 0x1f41e41741644, 0x1f41ec17416c4, 0x22c20412c1044, 0x23c20413c1044, 0x24c20414c1044]
private def coreWords_5 : List Nat := [0x2642041641044, 0x26c20416c1044, 0x27c20417c1044, 0x23c20c13c10c4, 0x24420c14410c4, 0x27420c17410c4, 0x27c20c17c10c4, 0x22c21412c1144, 0x24c21414c1144, 0x2542141541144, 0x2742141741144, 0x27c21417c1144, 0x24421c14411c4, 0x24c21c14c11c4, 0x25421c15411c4, 0x26c21c16c11c4, 0x27c21c17c11c4, 0x22c22412c1244, 0x2442241441244, 0x2642241641244, 0x26c22416c1244, 0x27c22417c1244, 0x23c22c13c12c4, 0x25422c15412c4, 0x26422c16412c4, 0x27c22c17c12c4, 0x23c23413c1344, 0x2542341541344, 0x26c23416c1344, 0x2742341741344, 0x27c23417c1344, 0x24423c14413c4, 0x24c23c14c13c4, 0x25423c15413c4, 0x24c24414c1444, 0x2542441541444, 0x2642441641444, 0x26c24c16c14c4, 0x2642541641544, 0x2742541741544, 0x26c26416c1644, 0x2742641741644, 0x27426c17416c4, 0x32430c22420c4, 0x37430c27420c4, 0x31c31421c2144, 0x34c31424c2144, 0x3743142742144, 0x32431c22421c4, 0x33431c23421c4, 0x32c32422c2244, 0x3443242442244, 0x3643242642244, 0x36c32426c2244, 0x33c32c23c22c4, 0x37c32c27c22c4, 0x33c33423c2344, 0x36c33426c2344, 0x37c33427c2344, 0x34433c24423c4, 0x36c34c26c24c4, 0x3743642742644, 0x3cc38424c2044, 0x3fc38427c2044, 0x3fc38c27c20c4, 0x39c39421c2144, 0x3d43942542144, 0x3f43942742144, 0x3fc39427c2144, 0x3a439c22421c4, 0x3ac3a422c2244, 0x3fc3a427c2244, 0x3bc3ac23c22c4, 0x3d43ac25422c4, 0x3fc3ac27c22c4, 0x3bc3b423c2344, 0x3f43b42742344, 0x3fc3b427c2344, 0x3cc3bc24c23c4, 0x3dc3bc25c23c4, 0x3ec3cc26c24c4, 0x3ec3e426c2644, 0x3643042e42844, 0x36c3042ec2844, 0x35c30c2dc28c4, 0x37c30c2fc28c4, 0x31c31429c2944, 0x32c3142ac2944, 0x32431c2a429c4, 0x33431c2b429c4, 0x34431c2c429c4, 0x34c31c2cc29c4, 0x35431c2d429c4, 0x37c31c2fc29c4, 0x32c3242ac2a44, 0x3443242c42a44, 0x35c3242dc2a44, 0x3643242e42a44, 0x36c3242ec2a44, 0x37c3242fc2a44, 0x33c32c2bc2ac4, 0x35432c2d42ac4, 0x35c32c2dc2ac4, 0x36432c2e42ac4, 0x37c32c2fc2ac4, 0x33c3342bc2b44, 0x3543342d42b44, 0x36c3342ec2b44, 0x37c3342fc2b44, 0x34433c2c42bc4, 0x34c33c2cc2bc4, 0x35433c2d42bc4, 0x35c33c2dc2bc4, 0x3643442e42c44, 0x3643542e42d44, 0x36c35c2ec2dc4, 0x37435c2f42dc4, 0x3743642f42e44, 0x3ac3842ac2844, 0x3fc3842fc2844]
private def coreWords_6 : List Nat := [0x3a438c2a428c4, 0x3bc38c2bc28c4, 0x3c438c2c428c4, 0x3dc38c2dc28c4, 0x3f438c2f428c4, 0x3fc38c2fc28c4, 0x39c39429c2944, 0x3dc3942dc2944, 0x3fc3942fc2944, 0x3a439c2a429c4, 0x3b439c2b429c4, 0x3c439c2c429c4, 0x3cc39c2cc29c4, 0x3d439c2d429c4, 0x3ec39c2ec29c4, 0x3fc39c2fc29c4, 0x3c43a42c42a44, 0x3dc3a42dc2a44, 0x3e43a42e42a44, 0x3ec3a42ec2a44, 0x3fc3a42fc2a44, 0x3bc3ac2bc2ac4, 0x3d43ac2d42ac4, 0x3dc3ac2dc2ac4, 0x3e43ac2e42ac4, 0x3fc3ac2fc2ac4, 0x3bc3b42bc2b44, 0x3ec3b42ec2b44, 0x3fc3b42fc2b44, 0x3d43bc2d42bc4, 0x3dc3cc2dc2cc4, 0x3e43d42e42d44, 0x3f43d42f42d44, 0x3f43e42f42e44, 0x900880800100080006, 0x980880800180080006, 0xd00880800500080006, 0xc00900800400100006, 0xf00980800700180006, 0xd00a00800500200006, 0xf00a00800700200006, 0xf00c00800700400006, 0xe00900880600100086, 0xe80900880680100086, 0xa80980880280180086, 0xe00980880600180086, 0xe80a80880680280086, 0xd00c80880500480086, 0xe00c80880600480086, 0xe80d00880680500086, 0xb00a00900300200106, 0xb80a00900380200106, 0xc00b00900400300106, 0xe00b00900600300106, 0xe00b80900600380106, 0xe80b80900680380106, 0xe80c00900680400106, 0xf00a80980700280186, 0xe00b80980600380186, 0xf00b80980700380186, 0xc80b00a00480300206, 0xf00b80a00700380206, 0xd00c80a00500480206, 0xf00c80a00700480206, 0xc00b00a80400300286, 0xc80b00a80480300286, 0xe80c00a80680400286, 0xf00c00a80700400286, 0xf00c80a80700480286, 0xe00c80b00600480306, 0xf80e00b80780600386, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80e80c00780680406, 0xf80f00c00780700406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80e80d00780680506, 0x1101081000100080006, 0x1181081000180080006, 0x1201101000200100006, 0x1401101000400100006, 0x1181000180004, 0x1701181000700180006, 0x1501201000500200006, 0x1701201000700200006, 0x1401000400004, 0x1701401000700400006, 0x1501000500004, 0x1601101080600100086, 0x1681101080680100086, 0x1281181080280180086, 0x1601181080600180086, 0x1481281080480280086, 0x1681281080680280086, 0x1501481080500480086, 0x1601481080600480086, 0x1681501080680500086, 0x1301201100300200106, 0x1381201100380200106, 0x1401301100400300106, 0x1601301100600300106, 0x1601381100600380106, 0x1681381100680380106, 0x1681401100680400106, 0x1701281180700280186, 0x1601381180600380186, 0x1701381180700380186, 0x1601180600184, 0x1481301200480300206, 0x1701381200700380206, 0x1501481200500480206, 0x1701481200700480206, 0x1401301280400300286, 0x1481301280480300286, 0x1681401280680400286, 0x1701401280700400286, 0x1701481280700480286, 0x1401300400304]
private def coreWords_7 : List Nat := [0x1601481300600480306, 0x1601300600304, 0x1781681380780680386, 0x1781400780404, 0x1781500780504, 0x1781600780604, 0x1901881800100080006, 0x1981881800180080006, 0x1d01881800500080006, 0x1c01901800400100006, 0x1d81981800180005, 0x1d01a01800500200006, 0x1d81c01800400005, 0x1f01c01800700400006, 0x1d81d01800500005, 0x1e81901880680100086, 0x1a81981880280180086, 0x1e01981880600180086, 0x1e81a81880680280086, 0x1e01c81880600480086, 0x1e81d01880680500086, 0x1b01a01900300200106, 0x1b81a01900380200106, 0x1c01b01900400300106, 0x1e01b01900600300106, 0x1e01b81900600380106, 0x1e81b81900680380106, 0x1e81c01900680400106, 0x1f01a81980700280186, 0x1e01b81980600380186, 0x1f01b81980700380186, 0x1e01d81980600185, 0x1f01b81a00700380206, 0x1c01b01a80400300286, 0x1c81b01a80480300286, 0x1e81c01a80680400286, 0x1f01c01a80700400286, 0x1f01c81a80700480286, 0x1d81c01b00400305, 0x1e01d81b00600305, 0x1f81e01b80780600386, 0x1f81e81b80780680386, 0x1f81f01b80780700386, 0x1f81d81c00780405, 0x1f81e81c00780680406, 0x1f81f01c00780700406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81f01c80780700486, 0x1f81d81d00780505, 0x1f81e81d00780680506, 0x1f81e01d80780605, 0x2102082000100080006, 0x2182082000180080006, 0x2502082000500080006, 0x2202102000200100006, 0x2402102000400100006, 0x2582182000180005, 0x2702182000700180006, 0x2502202000500200006, 0x2702202000700200006, 0x2582402000400005, 0x2702402000700400006, 0x2582502000500005, 0x2602102080600100086, 0x2682102080680100086, 0x2282182080280180086, 0x2602182080600180086, 0x2682282080680280086, 0x2502482080500480086, 0x2602482080600480086, 0x2682502080680500086, 0x2302202100300200106, 0x2382202100380200106, 0x2402302100400300106, 0x2602302100600300106, 0x2602382100600380106, 0x2682382100680380106, 0x2682402100680400106, 0x2702282180700280186, 0x2602382180600380186, 0x2702382180700380186, 0x2602582180600185, 0x2702382200700380206, 0x2502482200500480206, 0x2702482200700480206, 0x2402302280400300286, 0x2482302280480300286, 0x2682402280680400286, 0x2702402280700400286, 0x2702482280700480286, 0x2582402300400305, 0x2602482300600480306, 0x2602582300600305, 0x2782602380780600386, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780405, 0x2782682400780680406, 0x2782702400780700406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780505, 0x2782682500780680506, 0x2782602580780605, 0x2902882800100080006, 0x2982882800180080006, 0x2d02882800500080006, 0x2d82982800180005, 0x2f02982800700180006, 0x2d02a02800500200006, 0x2f02a02800700200006, 0x2d82c02800400005, 0x2f02c02800700400006, 0x2d82d02800500005, 0x2e02902880600100086, 0x2e82902880680100086, 0x2a82982880280180086, 0x2e02982880600180086]
private def coreWords_8 : List Nat := [0x2c82a82880480280086, 0x2e82a82880680280086, 0x2d02c82880500480086, 0x2e02c82880600480086, 0x2e82d02880680500086, 0x2b02a02900300200106, 0x2b82a02900380200106, 0x2c02b02900400300106, 0x2e02b02900600300106, 0x2e02b82900600380106, 0x2e82b82900680380106, 0x2e82c02900680400106, 0x2f02a82980700280186, 0x2e02b82980600380186, 0x2f02b82980700380186, 0x2e02d82980600185, 0x2f02b82a00700380206, 0x2d02c82a00500480206, 0x2f02c82a00700480206, 0x2c02b02a80400300286, 0x2c82b02a80480300286, 0x2e82c02a80680400286, 0x2f02c02a80700400286, 0x2f02c82a80700480286, 0x2d82c02b00400305, 0x2e02c82b00600480306, 0x2e02d82b00600305, 0x2f82e02b80780600386, 0x2f82e82b80780680386, 0x2f82f02b80780700386, 0x2f82d82c00780405, 0x2f82e82c00780680406, 0x2f82f02c00780700406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82f02c80780700486, 0x2f82d82d00780505, 0x2f82e82d00780680506, 0x2f82e02d80780605, 0x1101081000900880806, 0x1181081000980880806, 0x1501081000d00880806, 0x1201101000a00900806, 0x1401101000c00900806, 0x1701181000f00980806, 0x1501201000d00a00806, 0x1701201000f00a00806, 0x1701401000f00c00806, 0x1601101080e00900886, 0x1681101080e80900886, 0x1281181080a80980886, 0x1601181080e00980886, 0x1481281080c80a80886, 0x1681281080e80a80886, 0x1501481080d00c80886, 0x1601481080e00c80886, 0x1681501080e80d00886, 0x1301201100b00a00906, 0x1381201100b80a00906, 0x1401301100c00b00906, 0x1601301100e00b00906, 0x1601381100e00b80906, 0x1681381100e80b80906, 0x1681401100e80c00906, 0x1701281180f00a80986, 0x1601381180e00b80986, 0x1701381180f00b80986, 0x1481301200c80b00a06, 0x1701381200f00b80a06, 0x1501481200d00c80a06, 0x1701481200f00c80a06, 0x1401301280c00b00a86, 0x1481301280c80b00a86, 0x1681401280e80c00a86, 0x1701401280f00c00a86, 0x1701481280f00c80a86, 0x1601481300e00c80b06, 0x1781601380f80e00b86, 0x1781701380f80f00b86, 0x1781681400f80e80c06, 0x1781701400f80f00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781701480f80f00c86, 0x1781681500f80e80d06, 0x2102082000900880806, 0x2182082000980880806, 0x2502082000d00880806, 0x2202102000a00900806, 0x2402102000c00900806, 0x2702182000f00980806, 0x2502202000d00a00806, 0x2702202000f00a00806, 0x2702402000f00c00806, 0x2602102080e00900886, 0x2682102080e80900886, 0x2282182080a80980886, 0x2602182080e00980886, 0x2482282080c80a80886, 0x2682282080e80a80886, 0x2502482080d00c80886, 0x2602482080e00c80886, 0x2682502080e80d00886, 0x2302202100b00a00906, 0x2382202100b80a00906, 0x2402302100c00b00906, 0x2602302100e00b00906, 0x2602382100e00b80906, 0x2682382100e80b80906, 0x2682402100e80c00906, 0x2702282180f00a80986, 0x2602382180e00b80986, 0x2702382180f00b80986, 0x2482302200c80b00a06, 0x2702382200f00b80a06, 0x2502482200d00c80a06, 0x2702482200f00c80a06, 0x2402302280c00b00a86, 0x2482302280c80b00a86, 0x2682402280e80c00a86]
private def coreWords_9 : List Nat := [0x2702402280f00c00a86, 0x2702482280f00c80a86, 0x2602482300e00c80b06, 0x2782602380f80e00b86, 0x2782702380f80f00b86, 0x2782682400f80e80c06, 0x2782702400f80f00c06, 0x2782502480f80d00c86, 0x2782602480f80e00c86, 0x2782702480f80f00c86, 0x2782682500f80e80d06, 0x3103083000900880806, 0x3183083000980880806, 0x3503083000d00880806, 0x3203103000a00900806, 0x3403103000c00900806, 0x3703183000f00980806, 0x3503203000d00a00806, 0x3703203000f00a00806, 0x3703403000f00c00806, 0x3603103080e00900886, 0x3683103080e80900886, 0x3283183080a80980886, 0x3603183080e00980886, 0x3483283080c80a80886, 0x3683283080e80a80886, 0x3503483080d00c80886, 0x3603483080e00c80886, 0x3683503080e80d00886, 0x3303203100b00a00906, 0x3383203100b80a00906, 0x3403303100c00b00906, 0x3603303100e00b00906, 0x3603383100e00b80906, 0x3683383100e80b80906, 0x3683403100e80c00906, 0x3703283180f00a80986, 0x3603383180e00b80986, 0x3703383180f00b80986, 0x3483303200c80b00a06, 0x3703383200f00b80a06, 0x3503483200d00c80a06, 0x3703483200f00c80a06, 0x3403303280c00b00a86, 0x3483303280c80b00a86, 0x3683403280e80c00a86, 0x3703483280f00c80a86, 0x3603483300e00c80b06, 0x3783603380f80e00b86, 0x3783683380f80e80b86, 0x3783703380f80f00b86, 0x3783683400f80e80c06, 0x3783703400f80f00c06, 0x3783503480f80d00c86, 0x3783603480f80e00c86, 0x3783703480f80f00c86, 0x3783683500f80e80d06, 0x3903883800900880806, 0x3983883800980880806, 0x3d03883800d00880806, 0x3a03903800a00900806, 0x3c03903800c00900806, 0x3f03983800f00980806, 0x3d03a03800d00a00806, 0x3f03a03800f00a00806, 0x3f03c03800f00c00806, 0x3e03903880e00900886, 0x3e83903880e80900886, 0x3a83983880a80980886, 0x3e03983880e00980886, 0x3c83a83880c80a80886, 0x3e83a83880e80a80886, 0x3d03c83880d00c80886, 0x3e03c83880e00c80886, 0x3e83d03880e80d00886, 0x3b03a03900b00a00906, 0x3b83a03900b80a00906, 0x3c03b03900c00b00906, 0x3e03b03900e00b00906, 0x3e03b83900e00b80906, 0x3e83b83900e80b80906, 0x3e83c03900e80c00906, 0x3f03a83980f00a80986, 0x3e03b83980e00b80986, 0x3f03b83980f00b80986, 0x3c83b03a00c80b00a06, 0x3f03b83a00f00b80a06, 0x3d03c83a00d00c80a06, 0x3f03c83a00f00c80a06, 0x3c03b03a80c00b00a86, 0x3c83b03a80c80b00a86, 0x3e83c03a80e80c00a86, 0x3f03c03a80f00c00a86, 0x3f03c83a80f00c80a86, 0x3e03c83b00e00c80b06, 0x3f83e03b80f80e00b86, 0x3f83e83b80f80e80b86, 0x3f83f03b80f80f00b86, 0x3f83e83c00f80e80c06, 0x3f83f03c00f80f00c06, 0x3f83d03c80f80d00c86, 0x3f83e03c80f80e00c86, 0x3f83f03c80f80f00c86, 0x3f83e83d00f80e80d06, 0x2902882801101081006, 0x2982882801181081006, 0x2d02882801501081006, 0x2a02902801201101006, 0x2c02902801401101006, 0x2d82982801181005, 0x2f02982801701181006, 0x2d02a02801501201006, 0x2f02a02801701201006, 0x2d82c02801401005, 0x2f02c02801701401006, 0x2d82d02801501005, 0x2e02902881601101086, 0x2e82902881681101086, 0x2a82982881281181086, 0x2e02982881601181086]
private def coreWords_10 : List Nat := [0x2c82a82881481281086, 0x2e82a82881681281086, 0x2d02c82881501481086, 0x2e02c82881601481086, 0x2e82d02881681501086, 0x2b02a02901301201106, 0x2b82a02901381201106, 0x2c02b02901401301106, 0x2e02b02901601301106, 0x2e02b82901601381106, 0x2e82b82901681381106, 0x2e82c02901681401106, 0x2f02a82981701281186, 0x2e02b82981601381186, 0x2f02b82981701381186, 0x2e02d82981601185, 0x2c82b02a01481301206, 0x2f02b82a01701381206, 0x2d02c82a01501481206, 0x2f02c82a01701481206, 0x2c02b02a81401301286, 0x2c82b02a81481301286, 0x2e82c02a81681401286, 0x2f02c02a81701401286, 0x2f02c82a81701481286, 0x2d82c02b01401305, 0x2e02c82b01601481306, 0x2e02d82b01601305, 0x3103083001101081006, 0x3183083001181081006, 0x3503083001501081006, 0x3203103001201101006, 0x3403103001401101006, 0x3583183001181005, 0x3703183001701181006, 0x3503203001501201006, 0x3703203001701201006, 0x3583403001401005, 0x3583503001501005, 0x3603103081601101086, 0x3283183081281181086, 0x3603183081601181086, 0x3483283081481281086, 0x3683283081681281086, 0x3503483081501481086, 0x3603483081601481086, 0x3683503081681501086, 0x3303203101301201106, 0x3383203101381201106, 0x3403303101401301106, 0x3603303101601301106, 0x3603383101601381106, 0x3683383101681381106, 0x3683403101681401106, 0x3703283181701281186, 0x3603383181601381186, 0x3703383181701381186, 0x3603583181601185, 0x3483303201481301206, 0x3703383201701381206, 0x3503483201501481206, 0x3703483201701481206, 0x3403303281401301286, 0x3483303281481301286, 0x3683403281681401286, 0x3703403281701401286, 0x3703483281701481286, 0x3583403301401305, 0x3603483301601481306, 0x3603583301601305, 0x3783603381781601386, 0x3783683381781681386, 0x3783583401781405, 0x3783683401781681406, 0x3783603481781601486, 0x3783583501781505, 0x3783603581781605, 0x3903883801101081006, 0x3983883801181081006, 0x3d03883801501081006, 0x3a03903801201101006, 0x3c03903801401101006, 0x3d83983801181005, 0x3f03983801701181006, 0x3d03a03801501201006, 0x3d83c03801401005, 0x3f03c03801701401006, 0x3d83d03801501005, 0x3e03903881601101086, 0x3e83903881681101086, 0x3a83983881281181086, 0x3e03983881601181086, 0x3c83a83881481281086, 0x3e83a83881681281086, 0x3d03c83881501481086, 0x3e03c83881601481086, 0x3e83d03881681501086, 0x3b03a03901301201106, 0x3b83a03901381201106, 0x3c03b03901401301106, 0x3e03b03901601301106, 0x3e03b83901601381106, 0x3e83b83901681381106, 0x3e83c03901681401106, 0x3f03a83981701281186, 0x3e03b83981601381186, 0x3f03b83981701381186, 0x3e03d83981601185, 0x3c83b03a01481301206, 0x3d03c83a01501481206, 0x3f03c83a01701481206, 0x3c03b03a81401301286, 0x3c83b03a81481301286, 0x3e83c03a81681401286, 0x3f03c83a81701481286, 0x3d83c03b01401305, 0x3e03c83b01601481306, 0x3e03d83b01601305, 0x3f83e03b81781601386, 0x3f83d83d01781505]
private def coreWords_11 : List Nat := [0x2102082001901881806, 0x2182082001981881806, 0x2502082001d01881806, 0x2202102001a01901806, 0x2402102001c01901806, 0x2582182001d81981806, 0x2702182001f01981806, 0x2502202001d01a01806, 0x2702202001f01a01806, 0x2582402001d81c01806, 0x2702402001f01c01806, 0x2582502001d81d01806, 0x2602102081e01901886, 0x2682102081e81901886, 0x2282182081a81981886, 0x2602182081e01981886, 0x2482282081c81a81886, 0x2682282081e81a81886, 0x2602482081e01c81886, 0x2682502081e81d01886, 0x2302202101b01a01906, 0x2382202101b81a01906, 0x2602302101e01b01906, 0x2682382101e81b81906, 0x2682402101e81c01906, 0x2602382181e01b81986, 0x2482302201c81b01a06, 0x2502482201d01c81a06, 0x2402302281c01b01a86, 0x2482302281c81b01a86, 0x2582402301d81c01b06, 0x2602582301e01d81b06, 0x2902882801901881806, 0x2982882801981881806, 0x2d02882801d01881806, 0x2a02902801a01901806, 0x2c02902801c01901806, 0x2d82982801d81981806, 0x2f02982801f01981806, 0x2d02a02801d01a01806, 0x2f02a02801f01a01806, 0x2d82c02801d81c01806, 0x2f02c02801f01c01806, 0x2e02902881e01901886, 0x2e82902881e81901886, 0x2a82982881a81981886, 0x2c82a82881c81a81886, 0x2e82a82881e81a81886, 0x2d02c82881d01c81886, 0x2e02c82881e01c81886, 0x2e82d02881e81d01886, 0x2b02a02901b01a01906, 0x2b82a02901b81a01906, 0x2c02b02901c01b01906, 0x2e02b02901e01b01906, 0x2e02b82901e01b81906, 0x2e82b82901e81b81906, 0x2e82c02901e81c01906, 0x2f02a82981f01a81986, 0x2f02b82981f01b81986, 0x2c82b02a01c81b01a06, 0x2f02b82a01f01b81a06, 0x2c82b02a81c81b01a86, 0x2e82c02a81e81c01a86, 0x2f02c02a81f01c01a86, 0x3683103081e81901886, 0x3503483201d01c81a06, 0x3a03903801a01901806, 0x3e83903881e81901886, 0x3e83b83901e81b81906, 0x3f83e03c81f81e01c86, 0x2902882802102082006, 0x2982882802182082006, 0x2d02882802502082006, 0x2a02902802202102006, 0x2c02902802402102006, 0x2d82982802582182006, 0x2f02982802702182006, 0x2d02a02802502202006, 0x2f02a02802702202006, 0x2d82c02802582402006, 0x2f02c02802702402006, 0x2d82d02802582502006, 0x2e02902882602102086, 0x2e82902882682102086, 0x2a82982882282182086, 0x2e02982882602182086, 0x2c82a82882482282086, 0x2e82a82882682282086, 0x2d02c82882502482086, 0x2e02c82882602482086, 0x2e82d02882682502086, 0x2b02a02902302202106, 0x2b82a02902382202106, 0x2c02b02902402302106, 0x2e02b02902602302106, 0x2e02b82902602382106, 0x2e82b82902682382106, 0x2e82c02902682402106, 0x2f02a82982702282186, 0x2e02b82982602382186, 0x2f02b82982702382186, 0x2e02d82982602582186, 0x2c82b02a02482302206, 0x2f02b82a02702382206, 0x2d02c82a02502482206, 0x2f02c82a02702482206, 0x2c02b02a82402302286, 0x2c82b02a82482302286, 0x2e82c02a82682402286, 0x2f02c02a82702402286, 0x2f02c82a82702482286, 0x2d82c02b02582402306, 0x2e02c82b02602482306, 0x2e02d82b02602582306, 0x2f82e02b82782602386, 0x2f82e82b82782682386, 0x2f82f02b82782702386, 0x2f82f02c02782702406, 0x2f82d02c82782502486]
private def coreWords_12 : List Nat := [0x2f82e02c82782602486, 0x2f82f02c82782702486, 0x2f82d82d02782582506, 0x3983883803183083006, 0x3d03883803503083006, 0x3a03903803203103006, 0x3c03903803403103006, 0x3d83983803583183006, 0x3f03983803703183006, 0x3d03a03803503203006, 0x3f03a03803703203006, 0x3d83c03803583403006, 0x3f03c03803703403006, 0x3d83d03803583503006, 0x3e03903883603103086, 0x3a83983883283183086, 0x3e03983883603183086, 0x3d03c83883503483086, 0x3e03c83883603483086, 0x3e83d03883683503086, 0x3b03a03903303203106, 0x3b83a03903383203106, 0x3c03b03903403303106, 0x3e03b03903603303106, 0x3e83b83903683383106, 0x3e83c03903683403106, 0x3f03a83983703283186, 0x3e03b83983603383186, 0x3f03b83983703383186, 0x3e03d83983603583186, 0x3c03b03a83403303286, 0x3c83b03a83483303286, 0x3e83c03a83683403286, 0x3f03c03a83703403286, 0x3d83c03b03583403306, 0x3e03c83b03603483306, 0x3e03d83b03603583306, 0x3f83f03b83783703386, 0x3f83d83c03783583406, 0x3f83e83c03783683406, 0x3f83f03c03783703406, 0x3f83d03c83783503486, 0x3f83e03c83783603486, 0x3f83f03c83783703486, 0x3f83d83d03783583506, 0x3f83e03d83783603586, 0x1081000880800080006, 0x1101000900800100006, 0x1201000a00800200006, 0x1701000f00800700006, 0x1101080900880100086, 0x1181080980880180086, 0x1281080a80880280086, 0x1481080c80880480086, 0x1501080d00880500086, 0x1601080e00880600086, 0x1681080e80880680086, 0x1201100a00900200106, 0x1301100b00900300106, 0x1381100b80900380106, 0x1401100c00900400106, 0x1601100e00900600106, 0x1681100e80900680106, 0x1281180a80980280186, 0x1381180b80980380186, 0x1601180e00980600186, 0x1701180f00980700186, 0x1301200b00a00300206, 0x1381200b80a00380206, 0x1481200c80a00480206, 0x1501200d00a00500206, 0x1701200f00a00700206, 0x1301280b00a80300286, 0x1401280c00a80400286, 0x1481280c80a80480286, 0x1681280e80a80680286, 0x1701280f00a80700286, 0x1481300c80b00480306, 0x1601380e00b80600386, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1681400e80c00680406, 0x1701400f00c00700406, 0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1681500e80d00680506, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x2082000880800080006, 0x2102000900800100006, 0x2182000980800180006, 0x2202000a00800200006, 0x2502000d00800500006, 0x2702000f00800700006, 0x2102080900880100086, 0x2182080980880180086, 0x2282080a80880280086, 0x2482080c80880480086, 0x2502080d00880500086, 0x2602080e00880600086, 0x2682080e80880680086, 0x2202100a00900200106, 0x2302100b00900300106, 0x2382100b80900380106, 0x2402100c00900400106, 0x2602100e00900600106, 0x2682100e80900680106, 0x2282180a80980280186, 0x2382180b80980380186, 0x2602180e00980600186, 0x2702180f00980700186, 0x2302200b00a00300206, 0x2382200b80a00380206, 0x2482200c80a00480206, 0x2502200d00a00500206, 0x2702200f00a00700206, 0x2302280b00a80300286]
private def coreWords_13 : List Nat := [0x2482280c80a80480286, 0x2682280e80a80680286, 0x2702280f00a80700286, 0x2402300c00b00400306, 0x2482300c80b00480306, 0x2602300e00b00600306, 0x2602380e00b80600386, 0x2682380e80b80680386, 0x2702380f00b80700386, 0x2782380f80b80780386, 0x2682400e80c00680406, 0x2702400f00c00700406, 0x2502480d00c80500486, 0x2602480e00c80600486, 0x2702480f00c80700486, 0x2782480f80c80780486, 0x2682500e80d00680506, 0x2782500f80d00780506, 0x2782600f80e00780606, 0x2782680f80e80780686, 0x2782700f80f00780706, 0x2882801081000080006, 0x2902801101000100006, 0x2982801181000180006, 0x2a02801201000200006, 0x2d82801000004, 0x2f02801701000700006, 0x2902881101080100086, 0x2982881181080180086, 0x2a82881281080280086, 0x2c82881481080480086, 0x2d02881501080500086, 0x2e02881601080600086, 0x2e82881681080680086, 0x2a02901201100200106, 0x2b02901301100300106, 0x2b82901381100380106, 0x2c02901401100400106, 0x2e02901601100600106, 0x2e82901681100680106, 0x2a82981281180280186, 0x2b82981381180380186, 0x2d82981180184, 0x2f02981701180700186, 0x2b02a01301200300206, 0x2b82a01381200380206, 0x2c82a01481200480206, 0x2d02a01501200500206, 0x2f02a01701200700206, 0x2b02a81301280300286, 0x2c02a81401280400286, 0x2c82a81481280480286, 0x2e82a81681280680286, 0x2f02a81701280700286, 0x2c82b01481300480306, 0x2d82b01300304, 0x2e02b81601380600386, 0x2e82b81681380680386, 0x2f02b81701380700386, 0x2f82b81781380780386, 0x2d82c01400404, 0x2e82c01681400680406, 0x2f02c01701400700406, 0x2d02c81501480500486, 0x2e02c81601480600486, 0x2f02c81701480700486, 0x2f82c81781480780486, 0x2d82d01500504, 0x2e82d01681500680506, 0x2e02d81600604, 0x2f82d81780784, 0x2f82e81781680780686, 0x2202001a01800200006, 0x2402001c01800400006, 0x2502001d01800500006, 0x2582001d81800005, 0x2702001f01800700006, 0x2102081901880100086, 0x2182081981880180086, 0x2502081d01880500086, 0x2602081e01880600086, 0x2202101a01900200106, 0x2382101b81900380106, 0x2402101c01900400106, 0x2602101e01900600106, 0x2282181a81980280186, 0x2382181b81980380186, 0x2582181d81980185, 0x2602181e01980600186, 0x2702181f01980700186, 0x2382201b81a00380206, 0x2482201c81a00480206, 0x2502201d01a00500206, 0x2702201f01a00700206, 0x2302281b01a80300286, 0x2482281c81a80480286, 0x2682281e81a80680286, 0x2702281f01a80700286, 0x2482301c81b00480306, 0x2582301d81b00305, 0x2602301e01b00600306, 0x2602381e01b80600386, 0x2682381e81b80680386, 0x2702381f01b80700386, 0x2782381f81b80780386, 0x2582401d81c00405, 0x2682401e81c00680406, 0x2502481d01c80500486, 0x2602481e01c80600486, 0x2702481f01c80700486, 0x2782481f81c80780486, 0x2582501d81d00505, 0x2682501e81d00680506, 0x2782501f81d00780506, 0x2602581e01d80605, 0x2782581f81d80785, 0x2782601f81e00780606, 0x2782681f81e80780686, 0x2782701f81f00780706, 0x2982801981800180006]
private def coreWords_14 : List Nat := [0x2a02801a01800200006, 0x2d82801d81800005, 0x2982881981880180086, 0x2e82881e81880680086, 0x2b02901b01900300106, 0x2c02901c01900400106, 0x2b82981b81980380186, 0x2d82981d81980185, 0x2f02981f01980700186, 0x2b02a01b01a00300206, 0x2b82a01b81a00380206, 0x2d02a01d01a00500206, 0x2b02a81b01a80300286, 0x2c02a81c01a80400286, 0x2e82a81e81a80680286, 0x2f02a81f01a80700286, 0x2d82b01d81b00305, 0x2e02b81e01b80600386, 0x2e82b81e81b80680386, 0x2f82b81f81b80780386, 0x2d82c01d81c00405, 0x2e82c01e81c00680406, 0x2f02c01f01c00700406, 0x2d02c81d01c80500486, 0x2e02c81e01c80600486, 0x2f02c81f01c80700486, 0x2d82d01d81d00505, 0x2e82d01e81d00680506, 0x2e02d81e01d80605, 0x2f82d81f81d80785, 0x2f82e01f81e00780606, 0x2f82e81f81e80780686, 0x2f82f01f81f00780706, 0x2882802082000080006, 0x2902802102000100006, 0x2982802182000180006, 0x2a02802202000200006, 0x2d02802502000500006, 0x2d82802582000005, 0x2f02802702000700006, 0x2902882102080100086, 0x2982882182080180086, 0x2d02882502080500086, 0x2e82882682080680086, 0x2b82902382100380106, 0x2c02902402100400106, 0x2e02902602100600106, 0x2a82982282180280186, 0x2b82982382180380186, 0x2d82982582180185, 0x2e02982602180600186, 0x2f02982702180700186, 0x2b02a02302200300206, 0x2b82a02382200380206, 0x2c82a02482200480206, 0x2d02a02502200500206, 0x2f02a02702200700206, 0x2b02a82302280300286, 0x2c02a82402280400286, 0x2c82a82482280480286, 0x2e82a82682280680286, 0x2f02a82702280700286, 0x2c02b02402300400306, 0x2c82b02482300480306, 0x2d82b02582300305, 0x2e02b02602300600306, 0x2e02b82602380600386, 0x2e82b82682380680386, 0x2f02b82702380700386, 0x2f82b82782380780386, 0x2d82c02582400405, 0x2e82c02682400680406, 0x2f02c02702400700406, 0x2d02c82502480500486, 0x2e02c82602480600486, 0x2f02c82702480700486, 0x2f82c82782480780486, 0x2d82d02582500505, 0x2e82d02682500680506, 0x2f82d02782500780506, 0x2e02d82602580605, 0x2f82d82782580785, 0x2f82e02782600780606, 0x2f82e82782680780686, 0x2f82f02782700780706, 0x3103001101000900806, 0x3183001181000980806, 0x3203001201000a00806, 0x3403001401000c00806, 0x3503001501000d00806, 0x3703001701000f00806, 0x3103081101080900886, 0x3183081181080980886, 0x3283081281080a80886, 0x3503081501080d00886, 0x3603081601080e00886, 0x3683081681080e80886, 0x3203101201100a00906, 0x3303101301100b00906, 0x3383101381100b80906, 0x3403101401100c00906, 0x3603101601100e00906, 0x3683101681100e80906, 0x3283181281180a80986, 0x3383181381180b80986, 0x3603181601180e00986, 0x3703181701180f00986, 0x3303201301200b00a06, 0x3383201381200b80a06, 0x3483201481200c80a06, 0x3503201501200d00a06, 0x3703201701200f00a06, 0x3303281301280b00a86, 0x3403281401280c00a86, 0x3483281481280c80a86, 0x3683281681280e80a86, 0x3703281701280f00a86, 0x3483301481300c80b06, 0x3603301601300e00b06, 0x3603381601380e00b86]
private def coreWords_15 : List Nat := [0x3683381681380e80b86, 0x3783381781380f80b86, 0x3683401681400e80c06, 0x3703401701400f00c06, 0x3783401781400f80c06, 0x3503481501480d00c86, 0x3603481601480e00c86, 0x3783481781480f80c86, 0x3683501681500e80d06, 0x3783501781500f80d06, 0x3783601781600f80e06, 0x3783681781680f80e86, 0x3783701781700f80f06, 0x3883801081000880806, 0x3903801101000900806, 0x3983801181000980806, 0x3a03801201000a00806, 0x3d03801501000d00806, 0x3f03801701000f00806, 0x3903881101080900886, 0x3983881181080980886, 0x3a83881281080a80886, 0x3c83881481080c80886, 0x3d03881501080d00886, 0x3e03881601080e00886, 0x3e83881681080e80886, 0x3a03901201100a00906, 0x3b03901301100b00906, 0x3b83901381100b80906, 0x3c03901401100c00906, 0x3e03901601100e00906, 0x3e83901681100e80906, 0x3a83981281180a80986, 0x3b83981381180b80986, 0x3e03981601180e00986, 0x3f03981701180f00986, 0x3b03a01301200b00a06, 0x3b83a01381200b80a06, 0x3c83a01481200c80a06, 0x3d03a01501200d00a06, 0x3f03a01701200f00a06, 0x3b03a81301280b00a86, 0x3c03a81401280c00a86, 0x3c83a81481280c80a86, 0x3e83a81681280e80a86, 0x3f03a81701280f00a86, 0x3c03b01401300c00b06, 0x3c83b01481300c80b06, 0x3e03b01601300e00b06, 0x3e03b81601380e00b86, 0x3e83b81681380e80b86, 0x3e83c01681400e80c06, 0x3d03c81501480d00c86, 0x3e03c81601480e00c86, 0x3e83d01681500e80d06, 0x3883803083000880806, 0x3983803183000980806, 0x3a03803203000a00806, 0x3d03803503000d00806, 0x3f03803703000f00806, 0x3903883103080900886, 0x3c83883483080c80886, 0x3d03883503080d00886, 0x3e03883603080e00886, 0x3a83983283180a80986, 0x3b83983383180b80986, 0x3b83a03383200b80a06, 0x3c83a03483200c80a06, 0x3d03a03503200d00a06, 0x3f03a03703200f00a06, 0x3c83a83483280c80a86, 0x3e83a83683280e80a86, 0x3f03a83703280f00a86, 0x3e03b83603380e00b86, 0x3e83b83683380e80b86, 0x3f83b83783380f80b86, 0x3e83c03683400e80c06, 0x3f03c03703400f00c06, 0x3f83c03783400f80c06, 0x3d03c83503480d00c86, 0x3e03c83603480e00c86, 0x3f03c83703480f00c86, 0x3f83c83783480f80c86, 0x3e83d03683500e80d06, 0x3f83d03783500f80d06, 0x3f83e03783600f80e06, 0x3f83e83783680f80e86, 0x3f83f03783700f80f06, 0x3903803103001101006, 0x3983803183001181006, 0x3c03803403001401006, 0x3d03803503001501006, 0x3d83803583001005, 0x3983883183081181086, 0x3a83883283081281086, 0x3d03883503081501086, 0x3e03883603081601086, 0x3e83883683081681086, 0x3a03903203101201106, 0x3b03903303101301106, 0x3b83903383101381106, 0x3c03903403101401106, 0x3e03903603101601106, 0x3e83903683101681106, 0x3a83983283181281186, 0x3b83983383181381186, 0x3d83983583181185, 0x3e03983603181601186, 0x3f03983703181701186, 0x3b03a03303201301206, 0x3c83a03483201481206, 0x3d03a03503201501206, 0x3b03a83303281301286, 0x3c03a83403281401286, 0x3c83a83483281481286, 0x3e83a83683281681286, 0x3c03b03403301401306, 0x3c83b03483301481306, 0x3d83b03583301305, 0x3e03b03603301601306]
private def coreWords_16 : List Nat := [0x3d83c03583401405, 0x3e83c03683401681406, 0x3d03c83503481501486, 0x3e03c83603481601486, 0x3d83d03583501505, 0x3e83d03683501681506, 0x3e03d83603581605, 0x2882802082001881806, 0x2902802102001901806, 0x2982802182001981806, 0x2a02802202001a01806, 0x2902882102081901886, 0x2982882182081981886, 0x2a82882282081a81886, 0x2c82882482081c81886, 0x2a02902202101a01906, 0x2c02902402101c01906, 0x2e02902602101e01906, 0x2e82902682101e81906, 0x2a82982282181a81986, 0x2b02a02302201b01a06, 0x2b82a02382201b81a06, 0x2c82a02482201c81a06, 0x2b02a82302281b01a86, 0x2f02a82702281f01a86, 0x2c82b02482301c81b06, 0x2d82b02582301d81b06, 0x2e02b02602301e01b06, 0x3883803083001881806, 0x3903803103001901806, 0x3e83903683101e81906, 0x3e03983603181e01986, 0x2802001800004, 0x2882081880084, 0x2902101900104, 0x2982181980184, 0x2a02201a00204, 0x2a82281a80284, 0x2b02301b00304, 0x2b82381b80384, 0x2c02401c00404, 0x2c82481c80484, 0x2d02501d00504, 0x2d82581d83, 0x2e02601e00604, 0x2e82681e80684, 0x2f02701f00704, 0x2f82781f80784, 0x3803001000804, 0x3883081080884, 0x3903101100904, 0x3983181180984, 0x3a03201200a04, 0x3a83281280a84, 0x3b03301300b04, 0x3b83381380b84, 0x3c03401400c04, 0x3c83481480c84, 0x3d03501500d04, 0x3e03601600e04, 0x3e83681680e84, 0x3f03701700f04, 0x3f83781780f84, 0x7c07406404c04401400c0048, 0x17c17416414c14411410c1048, 0x27c27426424c24421420c2048, 0x2fc2f42e42cc2c429428c2848, 0xfc1782, 0x4001780f83, 0x17c0fc4003, 0x4040f41703, 0x4044081700f04, 0x4041740f44084, 0x40c0ec1683, 0x40c4101680e84, 0x40c16c0ec4104, 0x4140e41603, 0x4144181600e04, 0x4141640e44184, 0x41c1, 0x37c3f82, 0x5f83f83783, 0x3fc37c5f83, 0x5fc3743f03, 0x5fc6003f03704, 0x5fc3f43746004, 0x60436c3e83, 0xfc1782, 0x6f01780f83, 0x17c0fc6f03, 0x6f40f41703, 0x6f46f81700f04, 0x6f41740f46f84, 0x6fc0ec1683, 0x6fc7001680e84, 0x6fc16c0ec7004, 0x7040e41603, 0x7047081600e04, 0x7041640e47084, 0x70c1, 0x7c0602, 0x9e80780603, 0x9ec0740483, 0x9ec9f00700484, 0x9ec07404c9f04, 0x9f406c2, 0x9f49f80683, 0x9fca000600104, 0xa04a080383, 0xa0c0540183, 0xa0ca100500184, 0xa0c05401ca104, 0xa1404c00ca184, 0xa1c0440783, 0xa1ca200780404, 0xa24a280380304, 0xa2ca300680304, 0xa3402c0503, 0xa3405402ca384, 0xa3c02c024a404]
private def coreWords_17 : List Nat := [0xa4402401ca484, 0xa4ca500400104, 0xa5400c004a584, 0xa5c074004a604, 0xa640fc0e03, 0xa64a680f80e04, 0xa6c0f40c83, 0x7c0482, 0xde00780483, 0xde40740783, 0xde4de80780704, 0xdec06c0203, 0xdecdf00680204, 0xdf40640083, 0xdf4df80600084, 0xdf406400cdf84, 0xdfce000283, 0xe040540303, 0xe04e080500304, 0xe0ce100600484, 0xe140440703, 0xe14e180700404, 0xe1c03c0503, 0x7c0702, 0x11d80780703, 0x11dd1e00700404, 0x11e406c0183, 0x11e51e80680184, 0x11ec0640483, 0x11ec06404d1f04, 0x11f51f80203, 0x11fc0540383, 0x11fd2000500384, 0x120404c0783, 0x7c0102, 0x15d00780103, 0x15d40740083, 0x15d55d80700084, 0x15d407400d5d84, 0x15dc06c0383, 0x15dd5e00680384, 0x15e40640403, 0x15e55e80600404, 0x15e40640455e84, 0x15ed5f00303, 0x15f40540203, 0x15f55f80500204, 0x15f40540255f84, 0x15fc04c0056004, 0x16056080600404, 0x16040640456084, 0x160d6100680384, 0x16156180303, 0x161c02c0183, 0x161d6200280184, 0x161c02c01d6204, 0x16256280500204, 0x16240540256284, 0x162d6300280184, 0x162c02c01d6304, 0x16356380780104, 0x163d6400700084, 0x163c07400d6404, 0x164404c0056484, 0x164c0fc0903, 0x164d6500f80904, 0x16540f40883, 0x16556580f00884, 0x165c0ec0b83, 0x7c0082, 0x19c80780083, 0x19cc0740603, 0x19cd9d00700604, 0x19cc0740659d04, 0x19d406c0283, 0x19d59d80680284, 0x19dd9e00600004, 0x19dc0640059e04, 0x19e59e80503, 0x19ed9f00680504, 0x19f404c0103, 0x19f404c0159f84, 0x19fc04c045a004, 0x1a05a080380184, 0x1a0c0340203, 0x7c0402, 0x1dc00780403, 0x1dc40740003, 0x1dc5dc80700004, 0x1dc4074005dc84, 0x1dcc06c0303, 0x1dcddd00680304, 0x1dd40640783, 0x1dd5dd80780604, 0x1dddde00683, 0x1de40540283, 0x1de5de80500284, 0x1de405402dde84, 0x1dec04c0703, 0x1dec07404ddf04, 0x1df5df80400104, 0x1dfde000383, 0x1e05e080380304, 0x1e0c02c0203, 0x1e0c02c025e104, 0x1e1402401de184, 0x1e1c05401de204, 0x1e25e280600104, 0x1e2c04c00de304, 0x1e3400c005e384, 0x1e3c0fc0c03, 0x1e3de400f80c04, 0x1e45e480f00804, 0x1e4c0ec0b03, 0x1e4c0ec0b5e504, 0x1e540e40f83, 0x7c0002, 0x21b80780003, 0x21bc0740103, 0x21be1c00700104]
private def coreWords_18 : List Nat := [0x21bc0740161c04, 0x21c406c0503, 0x21c61c80680504, 0x21c406c0561c84, 0x21cc0640703, 0x21ce1d00700604, 0x21cc0740661d04, 0x21d61d80183, 0x21dc0542, 0x21de1e00503, 0x21e404c0403, 0x21e404c0461e84, 0x21ec0440083, 0x21ec04400e1f04, 0x21f61f80380204, 0x21fe2000300284, 0x22062080680284, 0x220e2100300204, 0x22162180380184, 0x221c04c0162204, 0x222400c0783]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 104368432 0 ps90 [(11, false), (27, true), (43, false)] 2181 c90_n12_28_n44input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 104368432 0 ps90 [(11, false), (27, true), (43, false)] 2181 c90_n12_28_n44input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0xf40bc1780b00105003, 0x74034168140128040601d, 0x1840fc0840680600500480388075, 0x27c24c21c17c17414c2402001901801600e00980880700400391078, 0x1fc08c084068060050048040038907e, 0x1dc2c82602502382302282202001b0180170150148060050048039208e, 0x1f8068060050048040038709d, 0x35432c1601381105145, 0x1781680e80704147, 0x1940fc0d409405051de, 0xf80e00b80600385316, 0xf80e80b80680385317, 0xf80f00b80700385318, 0xf80e80c00680405319, 0xf80f00c0070040531a, 0xf80d00c8050048531b, 0xf80e00c8060048531c, 0xf80f00c8070048531d, 0xf80e80d0068050531e, 0x178168138068038534a, 0x178140040334b, 0x178150050334c, 0x178160060334d, 0x1f81e01b80600385370, 0x1f81e81b80680385371, 0x1f81f01b80700385372, 0x1f81d81c00404373, 0x1f81e81c00680405374, 0x1f81f01c00700405375, 0x1f81d01c80500485376, 0x1f81c80600500485377, 0x1f81f01c80700485378, 0x1f81d81d00504379, 0x1f81e81d0068050537a, 0x1f81e01d8060437b, 0x27826023806003853a6, 0x27826823806803853a7, 0x27827023807003853a8, 0x27825824004043a9, 0x27826824006804053aa, 0x27827024007004053ab, 0x27825024805004853ac, 0x27826024806004853ad, 0x27827024807004853ae, 0x27825825005043af, 0x27826825006805053b0, 0x27826025806043b1, 0x2f82e02b806003853db, 0x2f82e82b806803853dc, 0x2f82f02b807003853dd, 0x2f82d82c004043de, 0x2f82e82c006804053df, 0x2f82f02c007004053e0, 0x2f82d02c805004853e1, 0x2f82e02c806004853e2, 0x2f82f02c807004853e3, 0x2f82d82d005043e4, 0x2f82e82d006805053e5, 0x2f82e02d806043e6, 0x17c16c1241180e00980887414, 0xd40bc09c3c03903800807475, 0x17816815007044f7, 0x3b41781680d007054fb, 0x1541343f03b8398551a, 0x1781680700404526, 0x740540c00b00905527, 0x27c23c17c0841601480f00c80b00a80a00900680600500480411548, 0x17c0c409c1480f00b00a80a0050048a550, 0x2d41fc0d40c4288260250240230228200188180060040f555, 0x17c16c1480f00c80b00a80a0048955c, 0xec0f807004845a7, 0x5fc3ec3b439831830065a8, 0x3fc3f03c80f00c80b00a80a008895a9, 0xbc3c83a838808855ac, 0x16412c3d83d038055ad, 0x3f43b436835030855b3, 0x7403c25b5, 0x6c04c3d03880e80d00c808885c2, 0x37436c3e03d83b055c4, 0x36c3243f83e03d855cd, 0x1781380f80b803855f1, 0x1781480f80c804855f7, 0x1781680e806845f9, 0x17817007035fa, 0x2782380f80b80385621, 0x2782480f80c80485627, 0x2782500f80d00505629, 0x2782600f80e0060562a, 0x2782680f80e8068562b, 0x2782700f80f0070562c, 0x2f82b81781380385653, 0x2f82c8178148048565a, 0x2f82d8178365e, 0x2f82e8178168068565f, 0x2782381f81b80385680, 0x2782481f81c80485686, 0x2782501f81d00505689, 0x2782581f81d8468b, 0x2782601f81e0060568c, 0x2782681f81e8068568d, 0x2782701f81f0070568e, 0x2f82b81f81b803856a3, 0x2e826825024023806805004003896a8, 0x2f82d81f81d846ad, 0x2f82e01f81e006056ae, 0x2f82e81f81e806856af, 0x2f82f01f81f007056b0, 0x2f82b827823803856d5, 0x2f82c827824804856dc, 0x2f82d027825005056df, 0x2f82d827825846e1, 0x2f82e027826006056e2, 0x2f82e827826806856e3, 0x2f82f027827007056e4, 0x30c3481601300f80f00e00c80b00a80a0b6f3, 0xbc3483283080c85713, 0xbc3483280f00b05714, 0x3fc3b43ac06c0641601381180e80d0088b742, 0x3fc39404c0140f00c80b00a80889745, 0x1740540441780e85750]
private def patchWords0_1 : List Nat := [0x3481601300f80f00e00d00c80b00a80a0088c755, 0xf40880380100085785, 0x1f81d8060050040579b, 0x2f82781f837af, 0x3f817827be, 0x16c1780e80c80c004067bf, 0x41416027cc, 0xcc09c1401301100b067cd, 0x4140e427ce, 0x70416027cf, 0x5fc6003f037d4, 0x6f017827d8, 0x6fc70016837de, 0x38c15413c0bc0443b03a81300d0050000b7e0, 0x7041640e437e1, 0x9e806027e2, 0xa1c04427e3, 0x3f438c07405447e4, 0xa1ca2004037e5, 0x9ec9f004837e7, 0xde004827f1, 0xde407427f2, 0x11e406c04c37ff, 0xde4de80703800, 0x11d80702801, 0x120404c2802, 0x15d0010280f, 0x16356380103810, 0x19c80082819, 0x1dc0040281a, 0x1dd4064281b, 0x1dd5dd80603834, 0x21b8000283d, 0x222400c283e, 0x35433c1781501380b8684d, 0x3cc3c43340bc3d03b83981781501380f0070c84e, 0x1dc5dc80003850, 0x3fc3b43940bc1181006852, 0x1601300f80e80c00700407854, 0x540440f80e80b80700487855, 0xb40440f80c80b8070048786c, 0xf80f00c8048486d, 0x19cc0d40b40440f80e80c87884, 0x6c01c1601304885, 0x3c02c1501004886, 0x1741543e03b03905887, 0xec3f03c83a04888, 0x15412c3e03b83905889, 0x16c1043e03d83b0588a, 0xec3f03a0380178160148788b, 0x36c3343f0398380588c, 0x178160060388d, 0x3c41740640443b0390178788e, 0x1dc405404c03ddd0070068788f, 0xf40d41601301105890, 0x36c3d83b03a03301301207891, 0x3d83b03a83a03301301281208892, 0x3343041401301000406893, 0x33431c0340f00b80980800708894, 0x3e43c41601401300306895, 0x36c35c0ec3896, 0x36c32406c04c0340e00c80b08897, 0x3c43d83b01601401300307898, 0x9c3d03b03a01501301200a08899, 0x14411c1780d00c8589a, 0x178168070048489b, 0x3cc04c03c0143e8168138110889c, 0x35c32c3b83a00b80a0689d, 0xac3b83a0338320589e, 0xac3b83a0390489f, 0x3e83b83a03900b809068a0, 0x17c11c3b03a039013068a1, 0x36c3d83b039835813011878a2, 0xcc3e83b839048a3, 0xec0b407001800058a4, 0x1641443c83b83b03a01300b80a098a5, 0xd40c417816013858a6, 0x3cc34c04c03c01413811078a7, 0x3343581781601501181000d088a8, 0x14411c3c83b03a013068a9, 0x34c31c0641781500f00c80a8098070a8aa, 0x30c3483280f00c80b00a878ab, 0x32c3483301601300e00c80b00a098ac, 0x6c0440255d817807068ad, 0x3cc06c04c0440140e80c009088ae, 0x3c83a80f00c80b00a808878af, 0x3ac3e039816013811868b0, 0x3f43b43900e809008868b1, 0xbc06c04c3a83880e868b2, 0xc40f008007002001800078b3, 0xec0b808007002058b4, 0xbc1780c00b009004068b5, 0x17c11c0ec0e40ac15068b6, 0x3ec0bc06c06404c3983881601381180e8b8b7, 0x1741340f411008858b8, 0x3e83c03903803403100e00c80b098b9, 0x6c05404e1c807001068ba, 0xd40c43e03b839858bb, 0x3dc38c08c38bc, 0x1781501400e848bd, 0x7405404c17816813868be, 0x33c32c15010048bf, 0x14c13c3d83c038058c0, 0xc40bc3d03c83880c868c1, 0xcc36833831048c2, 0x8c3783703380f858c3, 0x5404dde017816804068c4, 0x7405404ca0006058c5, 0x3c43f03a00f00c80b80a078c6, 0x4c16011811010806000878c7, 0xb408406803848c8, 0xb41681501380e806805003888c9, 0x3cc39c3a816814012868ca, 0x3c00c14013048cb, 0x3fc3941281180a809868cc, 0x3b43a83980f00a809808878cd, 0x3dc3a43980a809808868ce, 0x6043e81680e848cf, 0x35c3243483280a808868d0, 0x17c34833032832014813078d1]
private def patchWords0_2 : List Nat := [0x5416013011806058d2, 0x12c0cc3503201201100d00a088d3, 0x3ec3cc11810048d4, 0x6c05403c38d5, 0xf80c807006804801000878d6, 0x35c3143480f00c80a868d7, 0x33c32c15010048d8, 0x3c43bc3e80e80d008868d9, 0x36432c3480d00c80a068da, 0x17416c36035833058db, 0xf416810806800858dc, 0x3e43a41401280c00a868dd, 0x4c01c16814011006868de, 0x4c16814013811006801078df, 0x1440f41681100b808868e0, 0x17415436035833058e1, 0xb40843f83e83b80e868e2, 0x34433c35015014810868e3, 0x8c3f03b83a00a058e4, 0xcc3b83a03900a058e5, 0x35431417012811858e6, 0x7405404438e7, 0x3f43d43c816014813068e8, 0x12405417816804058e9, 0x3703483383200f00a068ea, 0x3a438c3e037837033816013088eb, 0x3cc3bc38c14013058ec, 0x3b438c37837033858ed, 0x3fc3b43ac3a012011010078ee, 0x4c1781680e848ef, 0x3243683400f80e80c00a878f0, 0x16c14c35831830058f1, 0x5404c03c07006058f2, 0x1040f40d41381301100b878f3, 0x3fc3c83b014813012812078f4, 0x18416414c1040fc08406004888f5, 0x20417c16414c10406004878f6, 0x1741642480f00e00c806004888f7, 0x22420c04038f8, 0x27c23c14c0841600f00c8068060050048040038d8f9, 0x1fc0fc09408c21020820018088fa, 0x27c24c23c17c14c0e40cc7000f00b00a808807006805004003918fb, 0x27825806005004058fc, 0x14c08c1700c007004003878fd, 0x1cc19c1f806804058fe, 0x8c2380e80e007006806003888ff, 0x40c0ec4103900, 0x16408c1380e80700680387901, 0x2c40ec0d40c408c1681501080509902, 0x27c23c1fc13c0fc0cc0c408c2482282001801701200b00a80980900413903, 0x17416408c2382200e00600388904, 0x23c20c2480c80b00a00407905, 0x2dc16c16414c0ec2682502381701400680600500480400390906, 0x27c25423c1fc2001881800f00b00a80a0098090040e907, 0x28c0c408c1400405908, 0x16c14c2380f00e80c80b80b00a80a00700680600500400390909, 0x2e8268250238168140068050040038a90a, 0x17416408c2380e0070060038890b, 0xd40c42d8258250140050040890c, 0x14c13c1f8068060050048038890d, 0x2ec2dc2842f8048590e, 0xd40c42e8268250240068050040990f, 0x25423c2480f00e00b00a80a0098090048b910, 0x2d82602582502400600500408911, 0x2c40e40cc0c41601480600488912, 0x2dc0fc0d40c40940842881901881801681501080680480410913, 0x1fc0fc0942602402302202102001801480b00a0d914, 0x17c10c1480c80b00a06915, 0xd40c42d82582502400500408916, 0xd40c42d82582401500500408917, 0x2c42e82682502380680500388918, 0x23c14c13c0e408c0e80c80b00a8068060050048040038f919, 0x944101700f00d00b80b00a80a0068060050048040038f91a, 0xfc0ec094084288258250240190188180168150138068060050040039391b, 0x1940fc094060050040691c, 0x28c0c408c258240040691d, 0x2e8268240168150138068050040038a91e, 0x2ec0ec084260258240200150060050a91f, 0x17c1481300c80b00a80a07920, 0x23c14c08c1600e00d00c8060050048038b921, 0x23c2480d00c80b00a80500488922, 0x23c14c13c08c0e80c80c00b00a8068060050048040038f923, 0x24c23c16c14c0e80c00680408924, 0x27c1fc17c16c14c12c268248208188a925, 0x25423c0e40cc0c42480f00b00a80a0090060048040e926, 0x2741741640ec084258240200138090068060050040038f927, 0x23c14c0e40bc2701600f00c8068060048040038d928, 0x27c1fc17c1142082001881808929, 0x24c23c17c1881801480f00c00b00a80a0090070068060050041192a, 0x27425423c0e00b0090692b, 0x27c25423c2700f00b00a80a0098090a92c, 0x23c0cc0c42c8288260250248188180168140068060050048041192d, 0x2cc0cc0c4140040592e, 0x1741541600e00b0090692f, 0x2ec0ec0841601501401000600409930, 0x27c2341fc17c2001881801600e00b0090b931, 0x23c16c14c0cc0c4268248210190188140048040d932, 0x17c1400f00e80c00b00a8090070068040b933, 0x2c82502481701601480600500489934, 0x17c1401300c00b00a80907935, 0x2c82702502481601480600500489936, 0x27c2241fc17c2001881801380b80a0090040c937, 0x2ec2cc1181004938, 0xe40c42d81601400600407939, 0x2ec2dc0fc0842c82202001a0180048a93a, 0xe40c42d8258240160060040893b, 0x27423c2680e80d00b00a80a0090088068050040d93c, 0x2dc2840fc0e4084060048038893d, 0x27c2042480c80b00a8693e, 0x2c8270260250248060050048893f, 0x23c16413c0cc0c408c260250248228060050048040e940, 0x25423c0c00b00a85941, 0x27c17c2481480c80b00a80a08942, 0x2e42c82702502480500487943, 0x27c2400f00e80c00b00a8090070068040b944, 0x16c0e42c82502481601480e8068060050048c945, 0x17c16c1400f00c00b00a8090070040a946, 0x23c1fc16c0c408c2481801601480e00b00a80900680600500480400393947, 0x27c22c2300b00a00906948, 0x23c0cc0c42702502481601480e00b8060050048040038f949]
private def patchWords0_3 : List Nat := [0x24c1fc16c0c42882582502402001881801601480f00e00b80b00a80a0090068060050048040039a94a, 0x27c21c0b00a0090594b, 0x17c1480f00d00c80b00a80a0050048a94c, 0x27c23c22c2501881800b00a0090994d, 0x27c22c2502182001881800b00a0090a94e, 0x2dc2d0168150148068050048894f, 0x2741fc0c42882582502402282001881801681480f00e80e00b80b00a80a0090068060050048040039b950, 0x27c1fc17c1142302001881800b00a0090040c951, 0x27c1fc17c1142001881801600e00b00a0090040d952, 0x2740d40cc0c42502482401601501481181000680600500480411953, 0x27c2742341fc17c2001881801200b00a0090c954, 0x17c1141700f00a80986955, 0x17c1241700f00a80986956, 0x2c81701601501480600500488957, 0x1fc0cc0842302281701601481100f00b80b00a00980900600500480393958, 0x6f427c27424c23c17c14c0e47000f00e80b00a80a00900880700680500414959, 0xe40d40cc260258248150148060050048b95a, 0x1fc17c16c16413c0cc0842602582382302281481100f00b00a80a0098090060050048039895b, 0xe40d42c8160150148060050048995c, 0x1741640e80d0068050695d, 0x17c0e42602381601480f00c80b00a80a0068060050048039095e, 0x1440e40cc1681601480e80b8068060050048038d95f, 0x2c82602481701501480600500489960, 0x1fc0e40d40cc08c2602582382302281b01501481080600500480392961, 0x1fc0e408c2602582382302281b01501481181081000c80b00a80680600500480396962, 0x27c2682482080e80c80a80900889963, 0x27c1fc17c2702582001981801600e00b00a0090088040f964, 0x23c0e40cc0c42682480f00b00a8068060050048040e965, 0x6f41681600f00e80e00d00b0090068050b966, 0x27c23c0bc2682500f00e80c80b00a80900880700680500410967, 0x27c24c23c20c17c14c1600e00b00a0090088040d968, 0x1fc0fc0ec09c084268258218200180068b969, 0x2740fc0e40940842682582402001600e8068060050048040039196a, 0x1740fc0e40c40940842582401681601380e8068060050048040039296b, 0x27c1fc2482082001901800c80a8088a96c, 0x2dc0ec0bc168138068038796d, 0x27c24c22c1fc17c1742402182001901801680e80a8088070040039296e, 0x27c23c1fc0fc2481901800c80b00a8088040c96f, 0x27c23c0e40cc2682480f00b00a8088068060050048040f970, 0x27426c0cc0c4250248240060050048040b971, 0x27c23c1fc17c14c0e40cc2482401800f00b00a80880680600500480413972, 0x2e40e40cc09c084270250248218200198180050048e973, 0xcc2e02482282081601380600389974, 0x27c26c14c0e40cc0842502482282081600f00680600500480400392975, 0x27426c0cc1380f00700680388976, 0x27c22c1fc0fc09c2702582502001800b0090c977, 0x14c1281080e80a80980887978, 0x27c23c22c1fc17c14c0fc2702502081800e80b00a80900890979]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2 ++ patchWords0_3
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x840680600500480400387078, 0xf00680600500480400387079, 0x2fc0fc0ac09c2282181a8198807b, 0x2fc2b42d8118100507c, 0x68060050048040038607e, 0x2c0040680500480406082, 0x27c17c2702282201080f00a80a0098088080c083, 0x278248060050048508e, 0xf42702280e80b8068048040038028a094, 0x2280f00a80680600480300288099, 0x6fc174160060030509d, 0xc06806005004804003002881d3, 0x2742541742d825824006005004091f9, 0xc00406806005004804071fe, 0xcc00c0040f00680500480408247, 0x27426c17c1240f00e80a8098068028a249, 0x1d40d40c40ac070040030028836c, 0x17c0e42402302281481300c80b00a8a52a, 0x16c1640f00a00805533, 0x2682482282182081a81887538, 0x2fc17c14c11c2e82901087539, 0x1280f00e80a8070068060030028953b, 0x17c1181080a8098088080753e, 0xa80680500480400380287541, 0x17c1040e80c80b80b00a80a0068038a542, 0x17c1181080a80980900880808543, 0x17c1041400c00b00a86544, 0x2940fc0940600500406545, 0xcc00c0a80680500480400300289547, 0x27c24c17c2702280f00e80b00a80a0090088080040e548, 0x2782700480400385550, 0x2ac0fc0ac0600500406553, 0xf80e80680500400386555, 0x2742202000d00a00900807556, 0x27c22c17c0b00a80980880300289557, 0x2e40cc270260258250248060050048a559, 0xec0a8048028455c, 0x2742542440ac2680e86562, 0x2902881681601101081007564, 0xcc1f80600500480406594, 0x2f42d42d8260258230659a, 0x17c12c1080900880806658, 0x40c27c27426c17c1742280e80a8098090088c677, 0xfc0cc00c0040680500480408679, 0xe40d42d8258250160060050867d, 0x1dc0f40bc270238070038767f, 0x2fc0fc0a42901301201101008681, 0x2fc1fc0fc0b42a82302281a88682, 0x2740f40cc0ac0040680500480409683, 0x27c21c17c2280e80e00a8098090088080b684, 0x2f82e80680500400386685, 0x17c1381080e80a80a0098090088080a6a6, 0x17c1481080c80a809008808086a7, 0x2fc2ac29022021020066a8, 0x2fc28c29023022021066a9, 0xfc0cc0842d827826025824823017015012011811010810005004926ca, 0x1380f00e80e00b807006806003896d2, 0x24c1fc0fc0f409c2702302202182001800b0c6d8, 0x24c2282080e80a809808876da, 0x2fc29c2902302202106788, 0x23c2702280480400286789, 0x2740fc0f40ac0e8068050040028978b, 0x2dc0fc0842c82a0170150148120110100068050040038f78d, 0x27c22c0fc2682380e80b00a8090088068038c796, 0x24c2680e80c00b8068040038879a, 0x28c0fc08c06005004067e1, 0x17c1681080e80a809008878f9, 0x1ec0ec0e426025806068fa, 0x2282080e80c80a809808878fb, 0x1ac0fc0d40ac05058fd, 0x27426c22c1740cc0c42780e8068050a8fe, 0x17807006005048ff, 0x2b429c0680504902, 0x1741201000d00a00900807903, 0x2741742e02d82580606904, 0x27c22c20c14c0fc1180e80a8090088a906, 0x2ec0ec0e41600605907, 0x14c1040ac1100e85909, 0x17c12c0ac080490a, 0x22c278268068050038690c, 0x27c27422c0ac0e80b0088790f, 0x27426c17c1140f00e80a8098068028a910, 0x1641442582300600400307911, 0x2742082000d00900880807913, 0x27c27417c1742080d00a0090088080a914, 0x23c13c0d40c42d82582500500409916, 0x28c0fc0c408c0405917, 0xcc0842d8288258248118110108100048b919, 0x17c0f41601080e0098691a, 0x27c1fc10c0fc2682181800e80a8088a91b, 0xc0040a8068050048040791d, 0xf4270258218200198180791f, 0x2782680e80a80680500380288921, 0x27c17c2682101601280e80e00a8098090088c923, 0xd40c42d81501400500407925, 0x27c22c17c0f42681600e80b80a8098068050038d926, 0x17c1601380e00b80980907927, 0x40c0ec0f00804928, 0x17c1101000a0090088080792a, 0x2fc0fc0b40a42302201b01a0892d, 0x27c22c1fc2081901806930, 0x2dc0f40bc2702380700387931, 0x2d42c40e40c42602382187932, 0x2dc0f40cc2702480486934, 0x27c26c24c1fc10c0fc1800a80889936, 0x2c40e40c409c2d81601187937, 0x2dc0fc0e40bc094084268238120110100068060048038f93a, 0x27c22c1700f00a8070028793b, 0x17c1481280c80b00a8088793c, 0x2782700f00b8098048040793d, 0xd40ac2702281d0098050048040028a93f, 0x13c1041700480285940, 0xac1700f00e8068050048040038028a942, 0x24c24403c00c1301280480300289943, 0x24c2442600e00b80986944, 0x2dc0cc0ac1481280480287945, 0xd40ac2582502281d00500288946, 0x27c22c0ac0804947, 0xd40bc2d82582381500500388949, 0x17c1380f00e80e00b8098090070068038b94a]
private def patchWords1_1 : List Nat := [0x27c0cc0ac00c0042702280f0048040028b94c, 0x27426c2541740e80d0068050894d, 0x2740ac2780f00e8068050048040028a94e, 0x23c22c0f40d42701d00700508950, 0x27c22c0ac2384951, 0xe40d42d82602581500600508958, 0x27c14c0fc2682480e80c80b00a8090088b963, 0x17c11c0b00a00905964, 0x27c2242280a80980880407967, 0x2f82d80600500405969, 0x2fc0fc0a40842202001a0180896a, 0x1641380f00e80b8070068038896b, 0x24c14c0c40bc2d8258238040038996c, 0xfc09c0842d8258218200060050040a96e, 0x27c2682080e80a8090088796f, 0x27c2482280c80b00a8088797b, 0x27c22c20c17c0fc1180b00a8090088a97c, 0x2f42ec160060497e, 0x27c24c17c14c0f00e80c00b00a8090070068040d97f, 0x17c1601100e00b00900887982, 0xc40bc2e82682402380680400389983, 0x17c1601080e00b00980900888984, 0x6f417c1640e40c41680f00e80b0090088068050d988, 0x2ec2f81601181000600487989, 0x2741740c42682381680e8068050038a98a, 0xc40bc2d8258238140040038898b, 0x2dc0ec0bc268238068038798c, 0x27c1fc2682081901800e80a8088998d, 0x26c2380f00e00b8070060038898e, 0x25c2282180f00a80980887992, 0xf80f00480384993, 0x1dc0ec0bc2682380680387997, 0x2fc1fc0fc09c2d82801d81808998, 0x27c23c17c13c0f00e80c00b00a8090070068040d99b, 0xfc0842d8258240218200150060050040b99c, 0x2cc0cc084258220218210200060050040b99e]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x40a80500480380206075, 0x40f00a80500480380207076, 0x4228050048038020607b, 0x2401c00c0040500486081, 0xc2680e80a8068060050040038018a083, 0xf42782702581f8070608b, 0x26c00c0040500400186091, 0x22c0fc0f42700a805004803802091d6, 0x40c27426c17c1740f40a0090068050a1e4, 0x4400c0040e80a809805001881f9, 0xc00405004801851fe, 0xc0040500480400206247, 0x6400c0040e80a8050040018836b, 0xf40cc0ac258148128048028836d, 0x27c26c2240f42100e06376, 0x1740fc0c40a41080e80a80900889378, 0x22c2782700700500386529, 0x1400c0040e80a8050652a, 0x1400c004050040552d, 0x27422c0fc0f40a8068050038852e, 0x1c01400c0044532, 0x27426c2280c80b00a80600188536, 0x2782680680500400386538, 0x2dc0bc0a42382200380207540, 0x1dc407400c005dd00686548, 0x23c13c2681200e80d00a0068050020a559, 0x27426c0e00c80b80b0098040030955e, 0x2d81501401301180680500188580, 0x27c23c17c1142680e80b00a0090088a596, 0x22c0ac2700f007005003875a0, 0x3fc39c33032031055b4, 0x24c23c17c13c0d00c80b00a80a0088a66d, 0x2b417c11c0bc2d8298278238220218050038020018e672, 0x2740cc0f00a80600500480380209673, 0x26c22c11c0bc0e80a8098070068060050038020018e675, 0xac06400c0040500400187677, 0x1681280e80d00b8068050040038028a679, 0x27425c2680e8090088667e, 0x20c17c13c10c2700700387682, 0x27c23c17c1642680e80b00a0090088080b683, 0x23c22c17c0d40bc0a409c0e80a8068050038028020018f687, 0x2782702682581f8070068768d, 0xf40e42d8270258160070060869f, 0x17c1640f40e80d006805076a6, 0x2dc0f40a427022007002076a8, 0x23c13c2681680e80d006805086a9, 0x40c27426c17c1742780e80a8090088050b6c6, 0x17c13411809808808066ca, 0x1680e80c00b80b00a8090088068038a6d2, 0x26c2702280f00c80a809807001896d8, 0x26c21c27004802056e0, 0xbc3483283084713, 0x2fc29c2302202105788, 0x17c09c00c0042680e80a8050020018a78d, 0x23c13c09c2681680e80680500409796, 0x27c2342280a8098088679a, 0x1dc405404c03ddd0070688f, 0x6405404c0f80f00b868d5, 0xec0f004802048fe, 0x27426c22c0e00b00900507906, 0x22c0ac270080070050038790d, 0xc0040f0068050048040790f, 0x27c26c17c1140f42200e00b00a0080a912, 0x1740cc2702280f00a8060048038020a91b, 0x17c16411c0ec0e40ac040030891e, 0x27426c060030491f, 0x1281080e80c80a80980887923, 0x11c0b408c03c1501301281201100c8060050010d925, 0xac09c2680e8068060050040038018a926, 0x24c23c230040030592c, 0x26c0bc09c04c04401400c0e80a8068050038028018e92d, 0x1740f40d41101080906934, 0x17416c14c0600185936, 0xc0040d00680500480407942, 0x22c0cc0a42700f00a8050048038020a94a, 0x13c1680e80d00a8068050028894e, 0xfc0d40ac2280500286952, 0x2dc0ec0ac1681280680287953, 0xfc00c0040680500480407954, 0x23c13c2d8230210150130118068050018b957, 0x1dc0ec0ac2682280680287959, 0x2dc0ec0ac268228068028795a, 0x23c22c0d00a0050020695b, 0xa42602402302282100b00a8090995e, 0xbc0a4258238220038020795f, 0x2a40fc0a42782585960, 0x27426c20c1741100e80900888961, 0x2d81501401180500400187962, 0x17c1301080b00a80a00980900889965, 0x2dc2a42c82482282086966, 0x2dc0bc0a40941381201107968, 0x17c1180e80d0098070068060050018a96e, 0x17c1741080e80e00a80980900889970, 0x17416c1080e00c80980887971, 0x17c1441281080e80a8098088050048020b972, 0x17c1300b00a80a00900300288973, 0x27422c1740c40bc2681680e8068050038b974, 0x1dc0bc0a42382200380207975, 0x2dc0cc0a42702502482302208976, 0x17c12c1300b00a00906977, 0xfc09c2d82782580186979, 0x26c24c17c17416c0c80b00a80a0997a, 0xfc0cc09c2402302280a8797d, 0x1ec0ec0e409c060018697f, 0x26c24c17416c1300e00c80b08980, 0x1341200d00b80a00500380208981, 0x1780600500404983, 0x26c24c23c10c0fc0f40a42782280c80a8050048038020f985, 0x26c24c1780f80e80c80680488986, 0x23c0fc0f40c42681080a8050048038020b987, 0x2dc0cc2702502482302282202089988, 0x17c1740f41380e00b8098068038998a, 0xfc0f40c40a4278258240230200138120068038020e98d, 0x26c17c0d40bc2702282200c00a8090070068050038020019098f, 0xfc2681180e80b00a8090088068050038028c990, 0xd40bc2a01501381200500380209991, 0x23c2302280c80b00a80400308994, 0x2dc0bc0a4248230220168138118068050038018d995, 0x23c2302280c80a80880400308996, 0xe42681200e80d00b80a8068050038020b999]
private def patchWords2_1 : List Nat := [0x26c26421c16c060018699a, 0xec0e409c268068060018799b, 0x14413c278270070040038799c, 0x17c160060030018599d, 0x27426c218060018599e, 0xfc09c2d8118060050040018899f, 0x22c17c16412c06005004003889a0, 0x17c1641240e80a809008879a1, 0x23c2302280c80c00b00a879a2, 0x4041640f40e40e806805079a3, 0x1dc427426c07400c00406879a4, 0x2742000d00a009008808004089a5, 0x2dc2940ec16812806802879a6, 0x2dc0ec16813812806803802889a7, 0xfc0c409c2d811804001879a8, 0x2a40fc0a406005004069a9, 0x26c2280b00a809803002801889aa, 0x27c22c17c1340b00a009079ab, 0x23c13c2701680f00e80c0070068040a9ac, 0x3fc27c22c3901301100b00a009099ad, 0x2742641180f009807006001889ae, 0x26c22406001849af, 0x1641380f00e80b80a006803889b0, 0x17c13c1300c80b00a80a004003099b1, 0xfc08c13012003002069b2, 0x2dc29c0fc0c409c070068050040038a9b3, 0xbc2f807006806005004003889b4, 0x26c21c0c80b00a059b5, 0x26c22c0bc09c0e80a8070068060050038020018d9b6, 0x23c17c13c2702201300f00c80b00a80a0b9b7, 0x27422c21425805059b8, 0x1a40fc0a406005004069b9, 0x9c00c0042680e80d00a8050020018a9ba, 0x2d823022021011806005004001899bb, 0x23c2682280e80c00a808879bc, 0x23c20c23004003059bd, 0x2d813011806805003001879be, 0x2ec2dc2b827023822069bf, 0x1640bc1780e806805069c0, 0xd40b42d815013005003079c1, 0x2dc2d016815012006805002089c2, 0x26c2380b80a009803802001889c3, 0x22c2d82982180b809803801889c4, 0x26c22c2240bc130120068050038030020018c9c5, 0x23c22c27805049c6, 0xbc23022021017813811803801899c7, 0x27c22c12c0bc04c0441180e80a8068050038018d9c8, 0xbc1780e806806005069c9, 0x2dc2a40bc16813806803879ca, 0x2d825823011806805003001889cb, 0x26c22c22417c0bc278230120118068050038030020018f9cc, 0x17c0d40bc09c00c2680e80a8068050038028020018e9cd, 0x2dc0bc26823822006803802089ce, 0xfc0bc09c27825823821803801899cf, 0x17c11c0bc2d82982782381d81680e8068050038018e9d0, 0x26c17c11c0bc2d82782382200e8068050038030020018f9d1, 0x26c22c17c11c0bc2780e80a8068050038030028020018f9d2, 0x2d825821813006805003001889d3, 0x3c40f43e83900e80b869d4, 0x3f43dc3ac3900e80b809079d5, 0xe4084298288260218208118108100a9d6, 0x3dc3943f834849d7, 0x5404c0440f80f00b869d8, 0x27c22c0bc23017813811803801899d9, 0x31c05404c02401c0d00c80a089da, 0xd409c2d825825011805001889db, 0x39c05404c02401c0d00c80a089dc, 0x17c0b408c0541500c869dd, 0x26c17c0bc0a42382282200e80b00a806805003803002001909de, 0x26c0bc0a423822007003802089df, 0x29c0a409c23022006805003002099e0, 0x14c11c10404c11006801079e1, 0x2e429028806801000800079e2, 0xb408c290160130120110068060050040010008000e9e3, 0x4c03c03402c0243c83983181481301281200c80b80a009909e4, 0x2940d409415005059e5]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0xcc0f80f00384022, 0x11c06c04c0e0412b, 0xcc06c04c1100e0090612c, 0xb408c1500c84133, 0x1781680e83147, 0x3bc38c1401304158, 0x3dc3ac0cc0a0415f, 0x6c04c1100e0090516c, 0xd409c08c1501181080500180089174, 0x6c0240e009808801862a1, 0x1541781681400f80f00c80b80a0098080000c2aa, 0xb408c1780c842b6, 0xcc06c0543a81401301200a082ba, 0x3f43b407400c16815010872bb, 0xb408c0c832bf, 0x11c06c04c1680e052c9, 0x3243703480f80f00c80a872ce, 0x15406404402c1601200f80f00c80b80a0098080038e2d0, 0x1541440b404c1780f80f00b882de, 0x21ec04c04401406803002802082e0, 0x3b42d817813003052e2, 0x3b40ec074064004178130128120068050038030d2e3, 0x6c04c0f80f00b852e4, 0x31404c03c03402c2881601481301281181080f00e80e00c80b80a009806806000962e8, 0x3b40ec178168160130128110068030028b2ee, 0x11e406c23b2, 0x32c06402c0143e0390160110840e, 0x17c16c1240e00980886414, 0x6c06402c3c83481681601280e80e00c80a8c447, 0x1740643b03901781401301108478, 0x3f03980f80f00a8098080748a, 0x3b438c3a00f00b80a0648e, 0x3f03c00f80f00c00a80807494, 0x17c0f41700c00680406499, 0x1540cc06c3a81201100a0749a, 0x35c32c08c090449b, 0x3f83f00f80f0449e, 0x7404c03402c03854da, 0x4c01436033016014813011084f4, 0x17c1541340b809803801874f8, 0x36406c0641681280f80e80c00a8090a4f9, 0x3743341681500e80d064fa, 0x17c15412c0b80a0090650c, 0x4c0441381180b8098650e, 0x32406c024168140128651e, 0x14c0cc06c3a81401200a00508522, 0x3ac37c3340cc3c8148130128120110088b5a8, 0x3b436c3343f03a037832075aa, 0xbc3c83a838845ac, 0x17c1540ac04c1601380f00b80a0098068b5ae, 0x31c04c03402401c1481301200f00b8098080070d5af, 0x1dcc16013006803055b0, 0x11e007004035b4, 0x4c03c0f009808006806002885ba, 0x17c0cc0c406c3e81681501401300d00a8b5bd, 0x17c1541341380f00b809875be, 0x7416814013012804065bf, 0x4c03c17014010055c1, 0x3f83f03c834845cb, 0x17c11c1380b80a009065cc, 0x17c0b404c1701401000f00a0098068a5e1, 0x1781380b803845f1, 0x6404c03c0f0098080068050865f, 0x14406c04c3483281681501481201100e80c8088d6f3, 0x17c0bc0141501480f00c8098088070018000c6f4, 0x34c0cc06c04c14013008876f5, 0x32c32406c024470d, 0x6c0640441501200d00a0770e, 0x34c06c04c1681100e80907726, 0x3b43940cc06c0541481401301200d00a0b732, 0x7404c01ddd04741, 0x21c406c0183748, 0x17c1541340f00b8098674a, 0x3f83e83c03683405752, 0xd41701301281200c80a8070038020000b758, 0xd40b40e0060038018675b, 0x3940bc09c3c83481301281201100c80b0090c75e, 0x6402c3c81601481280e00c80a8975f, 0x740440243769, 0x4c01c1481201181100c80a0098090a76b, 0x17416c11c1780e00c86776, 0x4c03ddc83778, 0xcc3603100e00b0088677a, 0x3cc04c044004390140110100877b, 0x17c1440bc0940143683403101501481301201100c8088070018001277c, 0x34430c3101381201106780, 0x2fc2d42ac0600380106784, 0xbc3e83a83880e857d4, 0x17c1541140f00a809867d5, 0x32c3241701281200f00a80a007097d6, 0x6c04827e9, 0xb40ac08406003857ff, 0x7406c2801, 0x3c40f43e83900b85803, 0xb40880800500180080007811, 0x9406c04c0b84812, 0x3740740640143e0390160110883e, 0x7404c0440340500386841, 0x4c0043a01481201000c80a00809845, 0x3f01481301281201100f80f00b8098080b849, 0x3703480f80f00c80a80a0784a, 0x17c1240ec0ac08c168130128068050030018c84b, 0x2dc2b0130128120030028020884c, 0x34c32c17c11c06c04c1680c88873, 0x1041701200f00c80b80a0787d, 0x3ac08c03c02c024138120787e, 0x2401c3b81381201180b80a0098987f, 0x2fc28404c01c3c83981181000f80c8098080c880, 0x8406c04c0241480c80b00a80889881, 0x3f83b83380f80b85882, 0x7404c0341681401301287883, 0x22c204060038488c, 0x3b438c3c03404891, 0x27c21c20417c0180006892, 0x3f43cc3943801501006893, 0x2ec2a82881481281181087894, 0x1781680e83895, 0xe40842d8160100060000789c, 0x14c0e40ac1201100e80a0090889d, 0x2dc0bc094168160138120110060038a8a5]
private def patchWords3_1 : List Nat := [0x34c06c04c01416814011078b6, 0x12c0bc09408406c04c02411088be, 0x14c17012007003802000078c3, 0x17c11c0fc09c14058c6, 0x33c04c03c03402c14813012888cf, 0x17c11c08c06c04c0b068d1, 0x3940cc3c83683483401481401281100f80c0c8d7, 0x6c11810038d9, 0x2d815013011805003001878db, 0x2dc0bc0a413812003802078dd, 0x3b43940b406c0340e80d00a8088050000b8e2, 0x4c14011810000058e5, 0xb40e00b806003801868eb, 0x20417c16414c1040e00c8088060038a8ec, 0x3fc3ac17c11c10058ee, 0x3f407406401400c1601101088925, 0xa43e83d03903883703283180a899d4, 0x8c2d015010805000869d5, 0xa40e00b806003801869d8, 0xfc0cc09c3c03b039069dd, 0x1641440f41100b808805000089e3, 0x4c1780e807006059e4, 0x8c3383100e80e009069e6, 0x26420411806001800069e7, 0x3f01301201100f80f00a809808099e8, 0xb409c0f806805059e9, 0x3fc39c13012011059ea, 0x36c06c04c03416014813012812099eb, 0xcc04c0143e83783503481681281100a8b9ec, 0x39c04c02401c1481200c80a089ed, 0x4c02401c1481201180c80a009899ee, 0x2c828816015014812810879ef, 0x1dcc03dde99d806806005002889f0, 0x12403c00c13006059f1, 0x39c08c3b81681381200e879f2, 0xcc3c83683483281481301281201100f80d0088d9f3, 0x34c04c0440141401100c009089f4, 0x2fc2ac29c29012011010079f5, 0x640043981601181000e009808099f6, 0x32c0cc3683401401100f80c089f7, 0x32c3143680f80e80d069f8, 0x17c17413429028816011010089f9, 0x2dc298288160128118108050020000a9fa, 0x2dc0ec08c16815012811010889fb, 0x23c0e40a426822859fc, 0x2dc10c0ec07404c034004168128050038b9fd, 0x2dc0740640042b0130128120068030a9fe, 0x1440f40cc1100e005000079ff, 0x36406c0643481681401280d00c80a0aa00, 0x32c3140940143480c80700188a01, 0x3f83c83480f80c85a02, 0x32c3143480f80d00c86a03, 0x1240fc0cc1681000986a04, 0x33c30c1401304a05, 0xcc3603380f80e00986a06, 0x8c0a00700380205a07, 0x32c17c14411c06c04c1680c88a08, 0xec1481301200700180007a09, 0x32c3481601381301201100f80d00c8088ba0a, 0x6c04c3683403101401300e80b8088aa0b, 0x3cc06c04c1681401106a0c, 0x32c3140943480c80700280188a0d, 0xec1301201100900700180008a0e, 0x1240fc1701000985a0f, 0x33406c0540340e80d00880608a10, 0x17c11c1480b00a80a06a11, 0x17c15412c0b41201100a00908a12, 0x3ac3943c83783503486a13, 0x3340b406c0340e80d00a80a0088060aa14, 0x17c0bc0143c83481681401301201100f00e80e00c80980880700180013a15, 0x1301201100e00b80900600380189a16, 0x3e43ac17c14c0bc3c83901681401301201100e80c8ea17, 0xfc0ec1301201100a8070028018000aa18, 0x3d43b43943e83c83480e80a80889a19, 0xe40d40b40700380186a1a, 0x3b438c3c83484a1b, 0x6404403c3a1c, 0x3b41781481300480306a1d, 0x3dc3cc0cc3a1e, 0xbc09406c04c1701481201101000c8aa1f, 0x8c03c02c0241381281200a88a20, 0x3c03402c1381301280b80b00a89a21, 0x9408c03c02c1381301281208a22, 0x16c14c3983803183006a23, 0xf43e83903884a24, 0x3240243701701400f00c00708a25, 0x3bc3843a80c80b00a86a26, 0x17c1040fc09c1481400a87a27, 0x17c16c11c1040e00b00a80888a28, 0x1541441600e00b80986a29, 0xc40bc3503483080886a2a, 0x741681380e80b85a2b, 0x3d43bc17c06c1401300b80a08a2c, 0x3cc0f406c3884a2d, 0x6c0d00a00880800506a2e, 0xb408c06c3a2f, 0x3fc3ac1201100a00906a30, 0x3cc0cc06c1401305a31, 0x3ac06c1501201100d00a00900509a32, 0x1741640e41681401280e80a8068050aa33, 0x13411c1680704a34, 0xa1ca202a35, 0x12403c1681281181081000188a36, 0x1ec0ec0e40600300186a37, 0x1dcc17403c1601000680300008a38, 0x2741741341140b00900300108a39, 0x17c1741240041680c80a8098068050038018ca3a, 0x2e8288168150128108068060050040038010ca3b]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x2b40a40403073, 0xa40500403074, 0x23c20c2280c80c00b00a87076, 0xa40740c0040407a, 0x24416414411c2380600380188086, 0x26c2641780e8068060609b, 0x22c17c13c12c070068060038809d, 0xd40cc0c4188180070060050048040008000c09e, 0x31c0cc3683380f80e80b87125, 0x1741340e83151, 0x3243383100e80e00b8090717a, 0x26427823807006803861f8, 0x1e41741641441040400007231, 0x1741340e80a84238, 0x2d42b402c0f80e80700500408249, 0x1440a42a0168150128120068050038020b24d, 0x2702280f00c80c00a80980700409264, 0xfc0ac09c2701f00700280188293, 0x1741640fc0ac09c0540140e8070028a2a4, 0x14413c0ac2682100e80c006803892a7, 0x17413403c0e842b0, 0x17c1040a41080e00986355, 0x17c10c1040cc0c42b01601200e00b8098040c35b, 0x2742602100e00b00900887364, 0x27c0fc0a42501280c80500200009373, 0x1f81c00700404375, 0xa40740640404393, 0x27824007004043ab, 0x6c04023b2, 0x2142780f00c80a8060050040038943c, 0x32402400c328168128118108845d, 0x3bc16412c05403c004150120108100a45e, 0x1641442302100e00c00b009084dc, 0x23417c17414413c13407004003894dd, 0x22c0ac2382100e054de, 0x27c0ac2700b008007002801884fa, 0x40427417c1740f40ac2601680e80b0a51d, 0x26c01400c0042380e80b8098050038a53a, 0x2fc0fc0a4094238230220210200953c, 0x2dc0a4094238230220210200853d, 0x23c0a42682080d05543, 0x27c17c0b00a80980880300288557, 0x27423c17c13c0ac2681180d00800700680500380280200190559, 0x29c2942d80504564, 0x2b40f40bc0b40700380187565, 0x2582301780600400306570, 0x2240a42280980405572, 0xa40b00900600400300107574, 0x2d42b40fc0a4278270238220859d, 0x26c2f82f02c827827006005004095a1, 0x2b42840c40bc04003865a2, 0x6c1601301180d00a008005085ad, 0x2d824023021015011806805001895c3, 0x26c25c20c278070038662f, 0x2d42b4070038018565a, 0x4041701280a8070028667a, 0x26c16c1540bc2482201200e80d00a0068050c683, 0xcc0c42f82f00700480407686, 0x2cc294118018468c, 0xb409c06805046a9, 0x25c0a42782680c006803876b2, 0x22c17c12c07006005004003886b5, 0x26c26425420007004000076ba, 0x2782700f00a809807004804002896bd, 0x4c03c10004001856c6, 0x2e42ac0ac0342d80e806805086cb, 0x23c0a42680d004003066d6, 0x2b42842d006805056d9, 0x5403c00c0041501381081000b8970a, 0x6c0f00a00800700600287721, 0x4041641540a80700286775, 0xac05404400c0f00706786, 0x23c20c040030478a, 0x298288160128118108100778e, 0x12c0a40c00404794, 0x27425c0a40904795, 0x7405400c0e80c00a806803887e5, 0x1dd5dd82834, 0x4c03c0680300285858, 0x1f81e8070050040038685f, 0x15413c2d82c02b05885, 0x3400c2782702385899, 0x1441240ac2302100c00b0789f, 0x1401280f00e80c00b00a878a2, 0x1780e00b809805004068bb, 0x13c0bc2b0258238230160110060038030010c8c9, 0x2242782682402380e80c00a806898d8, 0x4403c02416011858e3, 0x2542682382200f00e80b80a009098e4, 0xfc09412811810808868ea, 0x27c22c2a029028058ef, 0x21bc06402c01c0d00c80a0070068050a8f7, 0x2b40fc0f40bc0b40700387910, 0x22c0ac0e00800680500380208916, 0x2dc0a40942b0130120110791d, 0x26c0bc2201500e80d00a0090068050040b932, 0xc0040e80a8098068050038018993a, 0x17416c14c0bc09c0840042480e80d0068050038d94d, 0x25422c210060038010695e, 0x1541440e00b80985976, 0x1740bc09c1500e80d00b0068050997a, 0x17c16c1040bc0b0597c, 0x6402c0d00a00800506984, 0x2dc17c1340a401c2381501101000e0060040038d994, 0x17c1441040e80d006806005003099a9, 0x2a40a407004003002869aa, 0x17402c1601181000d00c80a0068050040038000d9ac, 0x17c13409808808059b9, 0x26c25c2f02a028020069bb, 0x2d42b429827023821869bf, 0x27417416c1540e80d006805089dd, 0x28c17c17416c1540bc2981601181000e80d00b00a009008807006806005004003801179e9, 0x27426c10c0fc0bc2000e00d0080060aa04, 0x17c1340a40f00980700187a28, 0x3c02c1000e00b80980407a29, 0x27c26c2042080c80a80887a36, 0x8c01ddd00f80385a3a, 0x17c1741140fc0d40942900f0070050038028010da3c, 0x21417c1741140f00a8070050038028aa3d, 0x17c1242a82982881186a3e]
private def patchWords4_1 : List Nat := [0x1c40c409c08c2982880180088a3f, 0xec09c2e8298290288190188018008aa40, 0x18c17c10c08c1c00406a41, 0x19c0ec0c409c2e82c00680408a42, 0x14411c0d00c80b00a06a43, 0x9c0940e80c00405a44, 0xfc2981180f00c00700400280189a45, 0x1742981180f00e80c0070060050040018ba46, 0x1641400f00e80c00700407a47, 0x20c17c14410c0700600500408a48, 0x2641741441180700600400180009a49, 0x2f42e42dc1681500680507a4a, 0x2ec29c2f02702482206a4b, 0x2c429c2502482205a4c, 0x1681381280e80680380287a4d, 0xec2702482204a4e, 0x7405400ddd80680106a4f, 0x4c03c1501004a50, 0xbc1681281080e85a51, 0xcc05403c0140f00e80a80680289a52, 0x2602302280c80c00b00a8060038018aa53, 0x22c17c13c12c2700700387a54, 0x7401400c1501000e80a87a55, 0x2ec2dc0bc290120110100060038010aa56, 0x2ec2e42901201101006a57, 0x3c1681501081000f00e80a80689a58, 0x2380e80b80a00680600380200189a59, 0xd409c2d81501180500187a5a, 0x13c12c2700f00b80a80700380289a5b, 0x2dc0fc09c2f02c0070040038028018aa5c, 0x2dc0fc0c409c2f0070040038028018aa5d, 0x27426c13c0fc08c1681501181081000e80c80a8070028fa5e, 0x5402c0040f00e80b80680380189a5f, 0x1f41741640fc0f409c0600188a60, 0x2742300e80c80b80b00a80a0068060040038030da61, 0x3bc05403c00c0041501081008a62, 0x33c05403c00c0041501081008a63, 0x27c1540fc2081301200e80d00c80a8090088080da64, 0x3fc39c0ac3b84a65, 0x25423c0bc2480b05a66, 0xfc03c00c1501000680507a67, 0x1dc0bc0a40942382202107a68, 0x2a02902382302202102007a69, 0x2a42b02902602402302107a6a, 0x21c0a42902602402382302202102082000c8ca6b, 0x1fc0fc0a40942382302202102009a6c, 0x27c22c2382302202100a00908a6d, 0x22c17c12c0700680600380108a6e, 0xa403c2e82d02880680087a6f, 0x15412c1100600380106a70, 0x26c2240e00980880406a71, 0x26c2602080e00c80980887a72, 0x21c2140f80d00c85a73, 0xa42680f80900680280107a74, 0x17c2b02a02901701300f00a80989a75, 0x26c2642f02a02802206a76, 0xcc2602380f80e00986a77, 0x2642542700700400286a78, 0x2ec2a40a42f80605a79, 0x22c17c10c104208060050040010008000ba7a, 0xcc0e80680380105a7b, 0x11ec0f80e00c80485a7c, 0xc40bc2f82e80400386a7d, 0x2940fc0940700500400387a7e, 0x1780e80700680605a7f, 0x2dc2bc2f00700480286a80, 0x2b42840680384a81, 0x20c14c1442780700600500480409a82, 0x27c0fc0a42281280c86a83, 0x2101100e80e00900680600108a84, 0x2b40c40bc2f80700400387a85, 0x4040141180e80b8098070060050040038ba86, 0x2d42b42f80700385a87, 0x2dc17c0a401c2381501101000e0070060040038da88, 0x2a40fc0c40a40405a89, 0x2b42a40fc0a42800700500380009a8a, 0x2b412c0fc2a01681000e8070068038010ba8b, 0x2982800b80980700380180008a8c, 0x19417c1741140c40bc0700400389a8d, 0x40417c1340a40980700187a8e, 0x17c1240a40984a8f, 0x20c2780700600500400387a90, 0x26c25421c2100c00b00907a91, 0xa409c0403a92, 0x22c2780700600500400387a93, 0x2dc17c1040a42b01481200b08a94, 0x27c17c10c0a42c82a02280408a95, 0x2742542440e00b80986a96, 0x1441601080e00c80980887a97, 0x27424417c1042200e00b8098068050020000ca98, 0x2780f80f00e80e00700680608a99, 0x2dc0a42a02282080406a9a, 0x2942f82d80700500400387a9b, 0x20c17c10c2400700600500408a9c, 0x26422c2080500080006a9d, 0x17c13403c02c0f00b80987a9e, 0x2442602180e00b80980880180089a9f, 0x4041640a41280700680287aa0, 0xd40b40842782700706aa1, 0x34c04c01c0041181000980808aa2, 0x640043181601181000e00980809aa3, 0x1c41f81e80680500386aa4, 0x26c16c16414c1340e00c80b08aa6, 0x22c17c17416c12c0700500400389aa7, 0x26c2340980880800700387aa8]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x6c0042005, 0xa40b82006, 0x17c0fc0e40942a01401381301200c00a80980700680600500180012051, 0xa40402073, 0x540440e00b80985074, 0x16c0a4060020407a, 0x16c0a4218020407f, 0xa40242580684084, 0xb40a42580684086, 0x16c0a4258020408a, 0x16c1640a40204092, 0xcc05402c0e8068509b, 0xa404802031d6, 0x16c0a403c02406851dd, 0x541601281180a809801871e8, 0x1a40e40a406001851ea, 0xd40a409c25807006861eb, 0x17c0a400c00407006806005002091ef, 0x26c16c0a42200680300200008215, 0xa4064014004068523d, 0xa4054258068424d, 0xc40a40243284, 0x3203001701501201101007286, 0x17c12c0a4130120068050030020000a287, 0xa41681400c00905298, 0x13c13405000042c6, 0x14413c0d008805000862c7, 0x34c0a406c0140c009062c8, 0xf40a42581200c007002072eb, 0x14412406001800852ed, 0x2d42bc3602d82b01601501381301180d0018c2ef, 0x21cc0740440180085348, 0x1dc0f40a40700205355, 0x1540a41681301200c0068050030020000b35e, 0xf41680e80d00680506361, 0x25c2240a40600185373, 0xcc09c2d8160150148130128118070050038018d378, 0x2dc0bc094270248220070068060038018010c390, 0x26c17416c1042f02a0298280020000a393, 0x26c24822807004803002873a2, 0xa40042580c009807006873a9, 0x13c1042b82a028022003802000093d4, 0x15414410c0a4130120068050030020a3e1, 0x2fc14c1441141042c02902700f00c8048000c3e2, 0x1601380e00b8098090640d, 0x2b4284074340f, 0x2702200480380200006458, 0x2f02a0148130128070038020000945b, 0x144100050018000545c, 0x22410c0a42580c00700680608463, 0x1a41e01d80600185489, 0x13c12c05000044eb, 0x22c2240a406425807006874ec, 0x1240fc0a434f9, 0x2782580c00b00a8070068060050038a52c, 0x1840bc084190068060038010852f, 0x20c17c13c10c2580700680600389530, 0x27c26421c0a4024168068050038953f, 0x25c20c0a40700600206546, 0x1601380e00b80980906570, 0x7403402c0384574, 0x16c1501200500480200007575, 0x27426c16c11c060018657a, 0x2c82a01501481301200700380189590, 0x542b01781480e8068048759c, 0x2b42840d40b4068050659d, 0x22417c16c1240f80e806875be, 0x2a416c0a412810801865f5, 0x20c10c0e807006004003875f9, 0xa4064004098068050018766b, 0x27c22c16414410c0fc094260208070060040038010e66c, 0x13c0a41701281080f00c0766e, 0x25c0a42281781481401300c0050020a672, 0xa41781503673, 0x26c17c0a409c220070068050028020a675, 0x2f42b42a0068050038020000867f, 0x25c0a42700700600206681, 0x10c1400400304684, 0x2d42940d40c42b0140130128868a, 0x25c0a4228208469f, 0x2bc04c0442d82b02a0160148130120050020000d6a8, 0x3c02c3181381281180b80a809896b3, 0x20c17c17410c0f80f007076b4, 0x13c03c02c15012005004802086d6, 0x2bc2b42d806805000066d9, 0x20c0a42482280c80b007003886dc, 0x2a40a406c04c2d82602182080e096e0, 0x2b42a00700680500380200008776, 0x2dc2cc2a0138120110677f, 0x25422c0600380105794, 0x20c17414c10c1040f0080060050048000b7c2, 0x16c0c40a417816005001877e3, 0x22c27826006003857fd, 0x10c16006003047fe, 0x9406c0b83812, 0x2740f40a42d8070038020786c, 0x2442602080e00c80980887899, 0x2240a42682280c058bd, 0x22c22427007005003868e2, 0x10c05402c1601380e807006888f2, 0x24c278070060040038690e, 0x4c0442d82b02a0290178130120050a910, 0x13c1042700f00b8080070038000991b, 0x16c1340a406c018591d, 0x2b42d82382180680500380180009927, 0x21c0a42b02a0268130068030020992d, 0x2f42dc17c1542b02a01301200a8098a930, 0x1541140fc0a8098595e, 0x2d82c01401301180500187961, 0xa4074004098018596b, 0x20c17c17413c10c0700387994, 0x20c17c13c10c0f80b80387a4f, 0xbc0840a80480300286a80, 0x2a40c40a4140130068050038018000aa88, 0x2942c82a00500480206a8c, 0x2bc2841481301285a8d, 0x2c42840f42c82a0148130128118070050038020018ea8e, 0xa40040d00980500186a92, 0x5404c03c0684a95, 0x2bc2841481301285a9a]
private def patchWords5_1 : List Nat := [0xa403c0e00c80485aa0, 0x27c20c14410c2100400300108aa5, 0x22c2482080e00d00c80887aa9, 0x24c21c0e80c00905aaa, 0x7405400ddd80685aab, 0x2a40e40a40600185aac, 0x29c17c2d82a01401301200f00a8098068050caae, 0x2b40d40b42a00680500200008aaf, 0xa40541783ab0, 0x16c14c0180004ab1, 0x2b42a02800700500200007ab2, 0x2dc0f40cc2a0148130128120108070038020cab3, 0x16c14c06c3ab4, 0x2f82f02a02982700700200188ab5, 0x26c21c17416c1040700200008abc, 0x20c17413c10c0700380200188abf, 0x2b40b40842f0070050038018008000aac1, 0x2b40d40b42d80680500007ac3, 0xa403c0043ac4, 0x17c1641042e82c02a81407ac5, 0x2a42d82b01601401306ac6, 0x17c1340b80980500380180008ac7, 0x16c1641200700200006aca]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0xe40b40e80880700680500088006, 0x1781402022, 0x942702482204029, 0xb406c2102080500086032, 0x2b02902602402302202107033, 0xac0840600384039, 0x6c02c024168140128120703a, 0x2c0240141501381301281201100d00b00a8c03b, 0xec0d40940741781486049, 0x16c10408c03c034108068010804a, 0x6c1401103056, 0x26c21c2100b0405f, 0x3703483200f00c85073, 0x27c2600e80e00b80b0090088068060050040008d078, 0x3c83b03a00c80b0507a, 0x3c83a01481200c8507d, 0x1701381200f00b8507f, 0x1701481200f00c85084, 0x11c1140503086, 0x3703201701200f0508a, 0x3703383200f00b85092, 0x3503483200d00c85097, 0x19417c1741140ec070050040038909a, 0x1381201100b809050a2, 0x26c26420807005004000800080aa, 0x1340cc3481401100e80d00888112, 0xc40bc3481781601481381301100f00c80b0088d11f, 0x35412c0c40bc0940640541381300b0038030c124, 0x3901401201101080c00900888128, 0x3943a01701501200f00d0712c, 0x14c12c0ec0640543603501601501200d0b12e, 0x140040e80d00a8088068050813a, 0x3a0390120110090513c, 0x3640640540243480d00c87142, 0x6c1401301100c85147, 0x34c02400c3f03b83981701501201181101081000d00900890153, 0x3240243481101080e80d00c80a8090088068028d158, 0x3fc3d01501201080d0088715f, 0xd40b406c0604163, 0x3a438c3b01401305168, 0xcc3b83901201100e0616e, 0x4c0043983881501481081000e00c80a8098088d175, 0x17c06c1301100e80b0090088060917f, 0x4403c0e80d00880686180, 0xac130128118068050030028018918f, 0x3203101201100905198, 0x16c06c118060419e, 0x17c1500d008805002000871c1, 0x3fc39012011010809008871cc, 0x8c06c3481681401280d00c881cd, 0x16c1640cc06c11006061d1, 0x12011010009008051d6, 0xec0241481201180c80a8098070028a1d7, 0x3d03c83a00d00c851dd, 0x3d03a03800d008051e1, 0x3d03a03503200d051e2, 0x40c27426c17c1740f409006805091e4, 0x3503201501200d051e9, 0x3503203000d008051ea, 0x1501201000d008051eb, 0x1701200f007002051ef, 0x3d03a01501200d0520e, 0xf00b80700380205215, 0xb80900380200105216, 0x1381200b80380205217, 0x1501200d00500205218, 0x1301200b00300205230, 0x1201100900200105238, 0xf0080070020000523d, 0x1140ac1601080880400100088249, 0xd0080050020000524d, 0xf00c80700480205284, 0xd00c80500480205287, 0x120100080020000528b, 0x11c0b404c02c0141701401280f00e8098060050040018f295, 0xc80b00480300205298, 0xac06c064110429a, 0x3fc07400c3c80f00e00d00c80b00a8088b2aa, 0xbc0b40640f007006805001882b6, 0xcc3b83381201181101080f80e80a8098088c2ba, 0xb009003002001052bc, 0x3540ac3383200f052c8, 0x3383201381200b852c9, 0x32c3483301601300e00c80b082ca, 0x36432c3480d00c852cf, 0x17c08406c1681301100b00a8090088a2d0, 0x3f03a03703200f052d6, 0xbc0b405002000052e3, 0x27c20c17c1142200b009072e8, 0x3f03a01701200f052eb, 0x16c0ec02c1781600d00c805001892ee, 0x15dc0ac06403801052f5, 0x3a032012032f7, 0x3c83a03483200c852f8, 0x3b03a03900b00905302, 0x3f03c83a00f00c85303, 0x3b83a03900b8090530c, 0x3b03a01301200b0530d, 0x1501481200d00c8530e, 0x3483201481200c8530f, 0xac1481300d00c8080050048030028a31b, 0x1540ac09c08c03c168128118110108068060050008e31d, 0x740140600500405320, 0x26c17c084270260258230220170100070068060018e324, 0x1641701000700500400007328, 0x17c1240bc1680e8534b, 0x1fc17c11410c104010008000834e, 0x3483303200c80b05353, 0x3a03903800900805355, 0x8c0241681080b8068060038010008a357, 0x3a0380120100080535e, 0x3b83a01381200b85368, 0x1701201000f00805370, 0x3303201301200b05373, 0xec1f80680600500400387374, 0x2782080f80f00d0070060050040010008b388, 0xb42080e8088070068060050008938e, 0x1301201100b00905390, 0x3481601300f80f00e00d00c80b00a8088b391, 0x3303203100b00905398]
private def patchWords6_1 : List Nat := [0xec0d41781601481080b0090088939b, 0x27c24c21c26804001063a5, 0x32030012010008053a9, 0x17c1541140fc0940f063bc, 0x26c26420c0b401c2000f00b8070068a3d3, 0x32031030009008053e1, 0x3fc3ac3c80f00d00c80b00a808893ea, 0xec0e40d41681401100f80b004093eb, 0x1481301200c80b053ed, 0x1481200c804802053ee, 0x2702200f007002053f9, 0x2502200d005002053fa, 0x2702482200f00c85403, 0x2502482200d00c85404, 0x2482200c80480205405, 0x2702382200f00b85406, 0x17c1701480f00c80a8640b, 0x2382200b8038020540e, 0xb40641281180d00a8068050038018a410, 0x1781701480c84413, 0x2202102000900805418, 0x2502202000d0080541b, 0x2702202000f0080541c, 0x2302202100b00905427, 0x2382202100b80905428, 0x2482302200c80b05431, 0x2302200b00300205432, 0x2202100900200105433, 0x2202000800200005434, 0x17c1481300c80b00a86435, 0x27c22c2300b0090543d, 0x1741201000d00900806442, 0x1741640ec0d404c1780907444, 0x17c1101000900880806446, 0x27c27417c1742080d00900880809447, 0x17c1741140fc094210070050040038010b448, 0x17c10c1480c80b05449, 0x16c1640f0080444a, 0x1540640541301201100f00b8098090a450, 0x17c11c0b00904455, 0x27c21c0b00904456, 0x23c20c2480c80b0040645f, 0x26c2380b80980380200187460, 0x17c1301080b00a80980900888461, 0x1641380f00e80b80680387462, 0x2742000d00900880800407463, 0x2742202000d00900806465, 0x3fc3a43941181080980887469, 0x17c1040e80c80b80b00a8068038946b, 0x17414410c1480c80b06471, 0x27c26c17c1140f42200e00b00809474, 0x27c23c17c1142680e80b00900889475, 0x3fc27c22c3901301100b00908477, 0x3e43ac3c80d00c85478, 0x3f83e03c8360348547f, 0x23c22c0d00500205483, 0x23c17c13c2702201300f00c80b00a8a484, 0xec0640540241301201100d00c8090a488, 0x24c23c17c13c0d00c80b00a8088948d, 0x3b438c3a00f00b8548e, 0x27c22c17c1340b0090648f, 0x26c21c0c80b04490, 0x14c1681100400380106498, 0x1241700f00a8098070649a, 0x1440ec160118108100098088849f, 0x34c04c00434014011010074d0, 0x16c14c1441240ec1300a8098038030028b4d4, 0x35405402401c00c1381300d00c80b0080b4d8, 0x1341200d00b805003802074df, 0x17c0ec03c1681401301201100f80e00b0088040d4e0, 0x17c12c1300b009054ec, 0x35413c05402401c00c1300d00c80b0a4ed, 0x16c1240ec0640541300a809884ef, 0x541381100f00b809809007003894f1, 0x11c0b404c014170168140128098060050040018d4f2, 0x17416417807044f7, 0x17c13c1300c80b00a804003084f9, 0x2dc0bc0b40741781601180f00a8050018b4fb, 0x32406402437831817816011810894fc, 0x17c15412c0b8090550c, 0x3243483301601401301100a8088950d, 0x13c12c0cc06c3201201100d0850f, 0x10c0fc0842882782082000080009512, 0x17411410408c01ddd01381181080a80700680500400380280111513, 0x17c1300b00a80900300287517, 0x9407406404c1781601381301181101080f00a8098088080068050038031451c, 0x17c1741140fc0940f0070060050040038010c51e, 0x21417c17414c1140ec068060050040038b51f, 0x23c2780d00c8088070060050040038a522, 0x17c15412c0b4120110090752b, 0x2742300e80c80b80b00a8068060040038030c533, 0xec04c1681401100f00b0098060050040b536, 0x17c03c00c1400f00500480408539, 0x32c3241701281200f00a8070853c, 0x17c11c1380b8090553d, 0x3a402c02401c1281180a8098853f, 0x1041701200f00c80b86540, 0x17c11c1480b00a85542, 0x17c1540ac04c1601380f00b8098068a543, 0x4c02401c1481201180c80988546, 0x6c0640441501200d06554, 0x31c05404c02401c0d00c87556, 0x32402c02401c1281180a8098855f, 0x4c01c1481201181100c80980909560, 0x6c0d00880800505569, 0x8c070038020456a, 0x39c05404c02401c0d00c8756c, 0x39c04c02401c1481200c8756e, 0x17c04c02c02401c1381281180d00c80b80a8098080e572, 0x2fc0fc0ac09c08c1281181088584, 0x31c01c3483200e00c80b00900609588, 0x24c14c0ec09c2d8268210150130118050018c58a, 0x1c0e00c80900880600087592, 0x2380e80b80680600380200188596, 0x17c0b404c1701401000f0098068959a, 0x2401c0f00e00b809006003885a8, 0x2401c3b81381201180b809885a9, 0x31c0ac05402401c0d00c808085aa, 0x6c1601301180d008005075ad, 0x14411c0d00c80b055ae]
private def patchWords6_2 : List Nat := [0x5403c00c0041380d00b808808095bb, 0x1741540b009003001065bc, 0x25422c17415406c1180f005085bd, 0xe408400c2b81781601381301181100e8068050038018f5c2, 0x35405433831816013813011803095c5, 0x4c03c0f80f00c055c6, 0xf80b809007006803801075c9, 0x3540540241501301281200d00b00a8030b5ca, 0x4c0043a01481201000c808085cc, 0x12c09c1381300b80b007003885cd, 0x22420c26006045ce, 0x3703480f80f00c80a865d0, 0x16414c1140e40ac054150108088080060048038010008f5d5, 0xc40bc2d8130118100070040038030a5d9, 0x6c0f008007006002865e1, 0x2542682382200f00e80b809085e3, 0x21bc06402c01c0d00c807006805095e4, 0x17402c1601181000d00c8068050040038000c5e5, 0x28c17c17416c1540bc2981601181000e80d00b009008807006806005004003801165e6, 0x26c0bc2201500e80d0090068050040a5e7, 0x26c16c1540bc2482201200e80d0068050b5f5, 0x20c26821004003801065fb, 0x161c05402c02563055fc, 0x6402c0d008005055fe, 0x2ec1541140fc08c03c02c1681080e80b8070068060040f601, 0x2dc2a40bc2902682382107608, 0x2dc0ec0bc0941681381107612, 0x17415414c10409403c2682282080a8070068c613, 0x15404c03c1300680306614, 0x3c1601300b0090070068048030020a615, 0x1541040cc03c0341601300f00b00a8070068060048e616, 0x1541040cc03c1601300b00a8070068048020c630, 0x24c14c0ec0c40bc268258238040038a646, 0x26c2640f00700205660, 0x16c1481281080f00c00a8060050048008b665, 0x2dc0bc0941381100380107669, 0x26c2242080a8098088060766b, 0xec0c40bc09c168140138070060040038018c66d, 0x20c14c0ec0c40bc2682280f00b00a8070040038028e66e, 0x20c2782680400385672, 0x27c2682401700f00a80700400289673, 0x1381100f00800680600380108674, 0x27c17c0e40bc09c02c2681700f00e80a8080060040010f675, 0xcc09c0e8040010567d, 0x17c0941701480f05680, 0x20c1140f80f00b0090070060050040a681, 0x440f00980800700006683, 0x3c0041280f00e80a80680608687, 0x28c0fc08c070068060040038868c, 0x2ec0fc0c40ac09c08c170140128118108070060050040f690, 0x29c0c409c1401301281100680509691, 0x15409c08c168110090070048020969a, 0x298170168118110108070018869f, 0x17c1701681401301281181100b0090070068050018e6a3, 0x17c0fc0ec16814004804002886a8, 0x15414c0ec0e40c40941681401100f009806005004003801906b2, 0xec1681401100f00b0060050048040a6b6, 0x17c1741681301100e00b0090088068050008c6b8, 0x1740ec03c1681401100f00b00a8060050040008d6ba, 0x34c0ec04c03c02c0143101381100b00a8088c6c4, 0x3140ec0140f80b00a804003886c5, 0x3743603480e00c80b008876da, 0xec3481681401381100f80d00b00a8088040038d6dc, 0x1dcc17c14410402c3300b00a8068030a6e0, 0x4417816815046e7, 0x34c04c04401416814011010086f1, 0xec0d41781480c007066f2, 0x16c0641301280c80b00a803001896f3, 0xf41601301100f806805076f4, 0x3fc04c0443b01481301100c80c00b00a8090c6f5, 0x3fc3b40640441601381180f00d00c0088080c6fb, 0x3fc3b40bc06c0641601381180e80d0088b6fc, 0x7404c035dd011810809808886fd, 0x6404c0f80f00c00a809808007096fe, 0x3440bc0640441601301100f80f00d00b0088c6ff, 0x3fc3b43183083005702]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1781003, 0x34c3043101681381106022, 0xec06404c0d00700686029, 0xec04c0d00700680500387046, 0x2241441240700405047, 0x1040bc1100c80b00400380108049, 0x17416c0c80b00a8060018704f, 0x2dc0ec0bc1701380700680380109052, 0xc40bc09405404c01c1301181101000c80b0070040038f055, 0x34c05404c03400c0041301181101081000d00c80b0088f058, 0x3cc34c3c03803403001181000e00c80b0b05b, 0x1240bc098305c, 0x3e40640240041701501201101000f00d0b05e, 0x39c04c02401c0d00c80b07064, 0x2840fc0ec084068050040038807d, 0x21c0c80b00900680500400388080, 0x31c0ec04c02401c0d00b07088, 0x19c0fc0ec09c2e82c02a81c0068050038b093, 0x1740fc0ec09c2d8150070068060050038018008d096, 0xec0bc04c0d00700680507098, 0xec09c04c0d007006805070a0, 0xec04c1180d00a807006805080fc, 0x3cc0ec0bc06404c0043903101601301101000f80d00b0f113, 0x3640640240041701501201101009114, 0xec0bc3c80f80e00d00b07116, 0x3fc1040ec0bc04c0041481100f80d0098080c117, 0x4c0f80e80d00b8068611f, 0xdf4064df83120, 0xec01c0900880600100080008123, 0x540343201501301200d00b08124, 0x1641242d81501300680500188127, 0x1840fc0ec0842f82e80687129, 0x14c12c0ec0c40bc09c04c0141681301181000e00d00b0068040038028019412e, 0x2dc2e8298170118070068060050038018008c131, 0x2c0240143901281201100a8090913c, 0x2b40fc0ec0b4068050040038813d, 0x1740ec0bc04c02c01c0041181000f80d00b0c13e, 0x2dc0ec1700b8070068060050038018a140, 0xec2f82e82d81f80686152, 0x1741540ec1000b00900887155, 0xec0c409c2d8118068050040018010a157, 0x17416c2280f00e80a80700680289160, 0x1ec16c1640ec09c0600187161, 0xec2482081501000d00a80888168, 0x298280170118108100616f, 0x3cc14c13c04c0440041101008170, 0x740640d00800005172, 0x1dc407406404c0a8098088717c, 0x2fc29c290130120110068050817d, 0x30c03c02400c1381200b871a1, 0x1441501000d008808061a8, 0xec0bc04c01c0041181000f80e00d00b0b1d0, 0x2d82c014013010006803871e1, 0x3cc34c04c04401400434071e2, 0xec04c02401c1180d00b009881fd, 0x16c0cc0640540240043b01601501481301200d0080e206, 0x6404c02401c0041601181000e00c8098080c234, 0x1741342200f00b0070030020823f, 0x15404c03c02c1381301280b80b00a8068b242, 0x1040ec0ac04c01c1501180d00b0070068050c249, 0x264174164144104070040000824b, 0xec0bc04c0440041181000f80e00d00b0b250, 0xec0bc09c168150138128118068050038028018d255, 0x34c04c0440043c0380140100825f, 0x16c10404e1c00e00c80b00700009269, 0x2840ec0bc084168138068038826a, 0x1c416414410c0ec09c068060050018008b283, 0xec04c1000d0070068050728c, 0xec0bc3480f80e00d00b0728f, 0x2502182000d00980880800408292, 0x11c0ec04c1680d00b0098060050040a296, 0x16c0ec0b41500d05297, 0x2c02401c1281201180a8098829f, 0x22c2700f80f008007062a2, 0x33405403400c1501080d008882a5, 0x1501480d00c808852aa, 0x17412c1680d00c806804003801092ae, 0x1dc0ec0bc19006803801072af, 0x29c0ec0c40bc09c068040038028010a2b6, 0xfc0ec0ac09c08c160150128118108068050040038e2b7, 0x3f83e03600f80e052b8, 0x30c2d402400c2d81501301200d00b0a2c2, 0x26c2502200d00c808062c3, 0x26c16c2501100d00c8090088080040a2c4, 0xfc0ec0b40942a0130120110068060050040038d2c5, 0x1501000d008808052cc, 0x25422c15414409008007004082cd, 0x14c1040bc2102080c8090080060038a2ce, 0x1741540ec0bc3c80f80d00b082d1, 0xec3483200d00b052d6, 0x17414c1441040fc0ec09c03c2b816811807006806005004001800122d8, 0x25417415411c0f009807001882d9, 0x1741040fc0ec0bc09c04c2d80b0070068060050040038f2da, 0xec0bc04c04400c3c80e00d00b092de, 0xac05403c00c0041601380d0098088a2e2, 0x15413c0ec0e409c0d0070068060038018b2ee, 0x30c03402400c1301200b072ef, 0x26c2500d00c808006001872f1, 0x10408c03c03415010806805001092f2, 0x17415414416806803801072f8, 0x22c17416c0f80f00e8090080070068010b30c, 0xac0f00c0070040000631d, 0x2dc0ec0bc0940680380107348, 0x1240bc128098434a, 0xec0bc0940143481601381100e00d00b0070018d34c, 0x3cc04c044014340310300168138110a34d, 0x2d81501401300700600500380189362, 0x14413c0c80b00a80500007363, 0x14c13c0ec0bc04c0441101000e00d00b0098060010e365, 0x21c2080f80d00c80b00680100089366, 0x17415404c1301180b00900600089380, 0x1141042080f80f00d0070060050040010008000d388, 0x2fc2e82c0068040028010739b, 0x2ec0ec09c11801853c8, 0x1540ec0bc09404c0441681601301101000d00b009806806003801123e1, 0x540341681501301281080d00b0088068028c3e9, 0x3fc3c80f00d00c80b00a808883ea, 0x3340343603480e00c8098088060018a3f6, 0xc40bc094290160138130120118110100068040038010f411, 0x2e42c42801501201006412]
private def patchWords7_1 : List Nat := [0xbc3081601501281080e00d08413, 0x3fc3a40a80980885444, 0xec09c2d82682581180680188445, 0x12c1681500d00c80400380108448, 0x17412c0ec0bc04c0141681501181000d00b0070068040038028019244c, 0x3243603301601301280b00a8844e, 0x640543601601501301281200d00b00a8b450, 0x17414c11410c1042d8150068060050018b45d, 0x22c2680f80e80900680107470, 0x2fc29c2d82b01301201100508472, 0x29c0fc0ec09c0680500400388476, 0x35406405403c01c1601381188477, 0x3f43f83c81601481300f80d00c89488, 0x6405403c01c1601501381180d00b8098b48a, 0x3a406402400c1601080e0088848b, 0x38c02400c1301200f00b80b0848e, 0xac064128118108100050040028018a494, 0x14c11c05004003801064af, 0x2ec0ec0e416013011806805084cc, 0x2dc14c11c1040ec0bc06803884cf, 0x32406402400c31016011010884d4, 0x35405402401c00c1300d00c80b0080a4d8, 0xe40ac29828816012811810884e4, 0x17413404c03c44e5, 0x25417415411c0f00a8098060038010a4ef, 0x540340041501301000d00b008094f5, 0x1740fc0ec05404c1680d00b80b00a8070068040028e4f6, 0x2ec0ec1601381301180b8098068050a4f7, 0x2401c00c12011810809808884fb, 0x2b42d828015011810007003884fc, 0x640540240043983503181601501180d0080c500, 0xec04c02401c1500d00b0098060050a501, 0xfc0ec09c0680600500400380189508, 0x17410c2f02982881980700180089509, 0x2dc174298288198168150070068060050018008d50d, 0x2dc1740fc0ec09c084150070068060050038018008e511, 0x2e42d42e81681401286513, 0x2dc2e02980600380180087515, 0x2dc29413c2b0130128110088080951c]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x21417414c1140ec068060050040038a003, 0x4c0d00703022, 0x1240ec0bc08404c01c1181000d0088a025, 0x2fc0fc0bc09c084170118100068038010b029, 0x12404c01c1501180d06032, 0x27c1141040b0090018008000803b, 0x1241180e00b80b0088060038030010a046, 0x12c1042048, 0x134104204b, 0x12410c2050, 0xfc0e40942a01401381301200c00a80980700680600500180011051, 0x1dcc1241300680400306052, 0x13410c2053, 0x21c16c11c0680500400387055, 0x11c1142057, 0x11c04c1500e80d00680500388058, 0x12c1142059, 0x12411c205d, 0x5404c02401c1180d00c80b0098905e, 0x13411c2060, 0x12c1242065, 0x3840bc04c02c0040f00b07085, 0x1040541180d00b00a80600400309086, 0x15413c2780f80d00b8050038808b, 0x1180e80d00b8070068050038018908c, 0x1040ec4081701180700380188095, 0x1641281180e80a80700680280189097, 0x1240541301180600400307098, 0x1941741140ec070050040038809a, 0x22c13c12c070068060038709d, 0xec0e4288168160150128118108100060040030010e0a0, 0x23c11c0fc0f40e40cc0b42001601501481401281080e807006806003801940e5, 0x12404c1501180d008860fc, 0x6f416c1341240ec50fe, 0x2cc2c42f00700380186109, 0x7405404c0184111, 0x30404c02c0041681281080f00c80b00a8b115, 0x31c04c03402401c0c80b07118, 0x2700f00a8070050038028020811e, 0x3603181601381181086121, 0x1ac0fc0ac2782585124, 0x1541040bc1180e80b0090070038018a126, 0x14411c0d00c84129, 0x398380170118108100612a, 0x3040bc04c02c0040f00b0712c, 0x2bc2f82e82d8168150108060040912e, 0x2fc29c1301201105135, 0x22c2700f00700500380207137, 0x16c1240e0098088513b, 0x12c0fc09c0541501180e80d00b8070068038028018e142, 0x27c2041043145, 0x28c0c408c0400305146, 0x1641541700700400286147, 0x1301281180b00680500300280189148, 0x3f407406400c1601080e0088814a, 0x12404c1501181000d0614b, 0x3b43840ec07404c04400c3c81681501080f00b8098e14c, 0x741301281181080b0050028018914e, 0x22c2080d00880800600380108150, 0x1541340bc04c02c0043981701181000b0b156, 0xbc09c1180f00e80b0070068060038028018c158, 0xfc09404c0341000b8070020010915e, 0x16c16414c0ec09c2e80b0068060018a161, 0xec0741681501401281180e00b8060050018c164, 0x3640740640041701000f00808167, 0x39c07406400c3801501081000f80f00e00b80b0090020f169, 0x7406401400c3f83801501081000f80f00e00b80b0090f176, 0x14c1441040bc0540f00e80d0080070068040038030010f17e, 0x6c1301100e80b0090088060817f, 0x541281180e80b80a8098070068038018b187, 0x40412c0f40e80b0518c, 0x2dc0bc1681381200680380208195, 0x540143201501201100d00908198, 0x36c324300118100519d, 0x12c10c05404c1681401100f00e80c80a809808807006803801911a4, 0x23c10c0d00c00b00a808805000891a6, 0x27c1042080b009001800800081a9, 0x27c20c10c31b1, 0x38406404c04400c0040e00c80b0088a1b3, 0x1fc1040fc09c08c01800800081c1, 0x16c13412407406400c0f00e008891c6, 0x2dc0f40bc138120118070038020018a1c7, 0x14c0ec04c0443801681501281181081000b00a808806805003802801931cb, 0x27417411410c0e80b0090088060018a1cd, 0x2fc0fc09c08417011810810081ce, 0x2dc28c39838011810810071d1, 0x1040341180e80d00b80a8070068050040018000d1e3, 0x17416c1042700f00b0098090070068040020018000e1e4, 0x1540fc0541180e80d00b8070068038018b1e8, 0x2dc0bc094168120110100068060038010b1f2, 0x22c1340b009007006806005003891f8, 0x3d838015014011810061fd, 0x2f02d82c02802402000e80900889206, 0x2d42d8280140118100018720a, 0xac0541501301281181000d00b0080070068038028018f20d, 0x2dc1040ec0741501281080d0088050a220, 0xfc09c0742e82e02b8060018822e, 0x1fc1841043233, 0x1fc18c10c3237, 0x17414c1440ec0bc084150118100070068060040038018011023a, 0x1fc194114323b, 0x1fc19c11c323e, 0x1fc1a41243240, 0x2dc0bc094168138120118110038020018b242, 0x1fc1ac12c3243, 0x1fc1b41343248, 0xec0e409c0541501181000d00b00700680600400380300110249, 0x1142680f80e8090068010724a, 0x2dc0cc0ac148130128118068050028018b251, 0x27c214114325a, 0x27c21c11c325e, 0x27c2341343263, 0x27c22c12c3268, 0x27c224124326d, 0x6402c01c0d00c8070068050826f, 0x17416414c14411410c1047271, 0xfc4002276, 0x2dc0fc0bc09c2e8070068038018010a288, 0x2600f80e00b00980900600188289, 0x12c2700f80f00a8070028728a]
private def patchWords8_1 : List Nat := [0x154054130118060040030728c, 0x2dc0bc094168138120110068038928d, 0x26c21c15413c01400c0040e80d00b8098050038d293, 0x1de4055de83296, 0x16c1240cc0840741301180e80d00b8088050030018e29a, 0x154134118070038018629d, 0x15412c05402c11003862a2, 0xe40842b8298170160138118108100a2a5, 0x7404c00c0043f83e03c83601701601081000f0080e2ab, 0x1dc0ec0bc09406803801072af, 0x8c3d038015010810062b9, 0x2fc29c2d813012011005072c3, 0x2fc29c2d813012011005072c4, 0xec08c07406404c1701601501281181081000f80e0018f2c7, 0x5402c1501301281200d00b00a8030a2ca, 0x1040ec0bc09c150118070068060040038018010d2cf, 0x8406c1681301100b00a809008892d0, 0x38406404c0040f80e00c80b082d3, 0x6f413401c00c1201180e8098088070a2d4, 0xfc6f022e3, 0x27c20c1140b009052e8, 0xbc04c02c01c0041701501181081000e80d00b009006803102e9, 0x1040ec09c0541501180d0070068060040038018d2ee, 0xec05401c00c3983181501301201181080d00b80b0080f2f4, 0x4c03c130100068030631f, 0x15413c2680e80d00b80680500389324, 0x1641240bc0e8432d, 0x26c14c1042700f00c80b0070060018000b34a, 0x1240bc1680e8434b, 0x64004398170160138118108100934c, 0x2dc28c2f8070038534d, 0x1fc11410c104010008000734e, 0x2dc2e82b82980700680380180109351, 0x5404c01c1401305359, 0x10c1040cc0c42b01601200e00b8098040b35b, 0x2680f80e80a80900680280108365, 0x1040bc1500e80d00680507366, 0xec0e409c0700680600380188367, 0x10c2680f80e80a80900880688372, 0x16c1640ec09c2e80b00a8068060018a37b, 0xec06404c00c0043801701601081000f80f00d00b0080f387, 0x16414c1441141041180f00a8098088080b388, 0x26c16c14c1342e02c82b00c80b09389, 0xfc0ac09c0541501281180e80d00b8070068038018e394, 0x11c05404c01c0e80d00680388398, 0xec08c08407406404c168150128118108100018d3a6, 0x3fc39c3843c80c80b063aa, 0x17416c12c0f80f00e80a8070068028a3bc, 0x1441040bc0541301180f80e80d009008007006804003803001113bd, 0x2dc0fc0ac09c148128118108070068038028018d3c6, 0x13c12c2700f00a807003802883e1, 0x27426c0c80b006001863e9, 0x2fc0fc09c08c11810801800883ea, 0x1701480f00c80a8540b, 0x14c13c2702280f00c80b80a8070038a411, 0x10c0e80d00c80a8098088080070060040038010d413, 0x1481300c80b00a85414, 0x27c1141040b00900180080008424, 0x1401300c00b00a80906426, 0x1481280c80b00a80886435, 0xac0e8068038010543f, 0x1101000900880805446, 0x27c2741742080d00900880808447, 0x10c1480c80b04449, 0x29c2e02b8060038010644c, 0x2680e80d00c00b80b00a8068050038a44d, 0x14c1040e80b80680386450, 0x12c2680f80e80a80680287451, 0x11c0b00903455, 0x1301080b00a80980900887461, 0x2f42dc0bc0680380106467, 0x1040e80c80b80b00a8068038846b, 0x1681080e80a80900886471, 0x1400f00e80c00b00a8090070068040a472, 0x27c26c1140f42200e00b00808474, 0x27c23c1142680e80b00900888475, 0x3040bc04c03402c0040b07478, 0x2dc0ac08c2f8148128118108068038a47b, 0x13c12c2680e80b80a80680380289482, 0x12c1080900880805483, 0x1040cc0ac0541501481401301281201180700680400380280191484, 0x2c429c1501481205489, 0x1601100e00b0090088648d, 0x27c22c1340b0090548f, 0x2dc0f40bc170120118070038020018a494, 0xf41700c00680405499, 0x40c1040540441180e80b8098018949f, 0x23c14413c11c0f40e40cc2001601501481280e808807006806003802001944aa, 0x27426c0b009006001864c2, 0x16c11c2380e80b809806803801894d4, 0x1241700f00a809854d5, 0x10409c0e80b80b00a8068040038028a4d7, 0x15411c0e80d00b8070068050038018a4d9, 0x23417414413c13407004003884dd, 0x1141700f00a809854e0, 0xec2e8168150138128100068038028a4e1, 0x2c429c2f82e0160148130108068038a4e2, 0x20416414c10406004864e6, 0x27c1fc11420820018818074e8, 0x16006003001844e9, 0x12c1300b009044ec, 0x2dc2ac0fc09c0842e8150120100070068060038018e4ed, 0x12c0ac08034ef, 0x1181080a809808808064f2, 0x13411809808808054f5, 0x1481080c80a809008808074f6, 0x1541340b809803801864f8, 0x13c1300c80b00a804003074f9, 0x1041400c00b00a85506, 0x15412c0b8090450c, 0x16411c0ec0e40ac0400307516, 0x1300b00a80900300286517, 0x1640f40e80d00680506519, 0xf41601080e0098551a, 0x4042741740f40ac2601680e80b0951d, 0x1741140fc0940f0070060050040038010b51e, 0x27c0b00a80980880300287522, 0x1641240e80a80900886523, 0xd40bc09c00c2680e80a8068050038028020018d524, 0x15412c0b41201100906525]
private def patchWords8_2 : List Nat := [0x11c1380b80904526, 0x11c1480b00a84528, 0x1040fc09c1481400a8652b, 0x11c0fc09c140452c, 0x1541340f00b8098552f, 0x1240ec0ac08c168130128068050030018b530, 0x1741140fc0d40942900f0070050038028010c531, 0x2141741140f00a80700500380289535, 0x3c00c1400f00500480407539, 0x1541140f00a8098553c, 0xb404c1701401000f0098068853d, 0x20416414c1040e00c8088060038953e, 0x174134290288160110100753f, 0x1242a82982881185542, 0x18c10c08c1c00405543, 0x22c10c104208060050040010008000a544, 0x22c12c070060050040038754a, 0x20c10c240070060050040754b, 0x20c17410c0f80f0070654c, 0x20c17413c10c070038654d, 0x16c1040bc0b0454f, 0x20c13c10c0f80b80386551, 0x29c2d82a01401301200f00a8098068050b552, 0x1641042e82c02a81406557, 0x20c14410c0700600500407559, 0x2b02a02901701300f00a8098855d, 0x13403c02c0f00b80986560, 0x1340b80980500380180007561, 0x22416c1240f80e80686563, 0x1441040e80d00680600500308567, 0x1340980880804568, 0x2742441042200e00b8098068050020000b56b, 0x22c12c070068060038010756f, 0x27c0e40bc09c02c2681700f00e80a8080060040010e571, 0x941701480f04572, 0x1701681401301281181100b0090070068050018d577, 0xfc0ec1681400480400287578, 0x1741681301100e00b0090088068050008b579, 0x27c270200070020018000757a]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1 ++ patchWords8_2
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1180a80500384003, 0x740340603009, 0xec0a80500480400386012, 0xd01022, 0x11c09c2023, 0xec0bc0640a80980400287025, 0xec04401c3029, 0x1641540bc1180a8090070038018902e, 0xec1601180a80980880600308032, 0x2dc0bc0700680380200180108035, 0x3a406402400c3980e00980888036, 0x4c03402401c1180c80b00988037, 0x2dc2981381281180380280188046, 0xec0940a80700600500400380109049, 0x2dc28c2b80700380206058, 0x21c11c0c80b0068050040038805b, 0x1341240fc0ec170505e, 0x26c16c1341240b00300207064, 0xec06404c01c1481200b80a8098088080038c072, 0xbc0640a80400305075, 0x11c1000500400005079, 0x2181180f00e0098070060018807a, 0x640f00b80a8040038030018807d, 0x3c0041301280b00a80500480409082, 0x2981381180b80380280200188086, 0x1dcc1541300680400306088, 0x2e82b82982380c80b0068038018908a, 0x21c09c2380c8068038608b, 0x2f8160138118100060050048040908c, 0x1180e80b80b00a8070040038030028010b090, 0x2b01301281200300280207092, 0x29c09c2c82a0160148130128068050020000c093, 0x26c2080f00e00c80980880700209094, 0x1641040bc1180e80a8090070038018a095, 0x21c2380e80b80680380207099, 0x13c12c2180b80a8098038028018909a, 0x74044034050038509b, 0x1741540e00b009050a0, 0x2e42d407004002850a5, 0x1c0f00b80b0090060040038030010a0a6, 0x940a804802840ab, 0x13404402416811806805003801890ae, 0x11e406404c01406805003802080af, 0xec0742f814013011805004001890d9, 0x21c1641240e80e00b80b0090068050038030020d0dc, 0x1040bc0640340e80a805004003890e5, 0x23c13c1340b00a809005003002890eb, 0x9c0b004003001050ee, 0xbc04c02c0041000f008070f2, 0x26c21c13c10c2780c80b80a8098088050038020018e104, 0xfc0ec0b4074064004130128120050030b106, 0x2dc1040f40cc160148118108070050048038020000e112, 0x2dc1042c8288160148118108068050020000c113, 0x21c13c10c1040c80b80a80980900880800680500380200180011115, 0x741401301200b00306116, 0x2e02d81601301180680507117, 0x2fc14c14410c1040bc120118070068060038018d118, 0x2f0298148130128070038018000911a, 0x27c1341240b0030020611d, 0x1042f82f0280270070000711e, 0x288168108100060048008000811f, 0x2dc16c11410c0f40cc2081481301280e80700380200180010121, 0x39c03402401c1301200b07124, 0x2dc17416c10c0f40cc270148130128070038020018000f126, 0x34c2fc2c429c16c14c07406404c0340143803001181000f80f00e00c00b80b00916127, 0x2d81501481401301201180500189129, 0x2dc0f40cc170148130128070038020000b12f, 0x9c2f8150118108070050038018008a132, 0xbc2782680a80680500387133, 0x26c0bc0f00980700600187134, 0x13c1300c80c00b00a80907135, 0x16415409c1180a80700380188136, 0x17416413c1500e80c00b00a8090068050008c137, 0x1340ec0480280085138, 0x3c00ddd00f0050048040713a, 0x13c10c0c00b00a8090613f, 0x1041281080480280086141, 0xbc04401c0304142, 0xec08c03c1381281200a80488144, 0x1641380e80b8068038614a, 0x2d42e82a8128118068040028018914b, 0x13c1042180b8098080038018000914c, 0x9c1681501181080e80a8090050018008b14d, 0x2401c00c1181080a8098088814f, 0x1641241680400285150, 0x2dc2a42c81481281086153, 0x16c1241040e00c80b06154, 0x21c2142680680505155, 0x2dc0ac08c1281080280087156, 0x2dc2bc2e81681281086157, 0x1301180f00c80b80b00a8070040038030028010d15b, 0x26c16c14c228048030028715f, 0x16c14c0ec09c1180b00680600189161, 0x27c2281180f00c80b80b00a8070040038030028010e162, 0x3040640340041601300e00b08166, 0x1741481301200b00900500480209167, 0x2fc2dc2ac2901201101007168, 0x19c0fc0ec09c068050616a, 0x2fc0fc0ec09c218068050018816f, 0x8c2701700a80480400287172, 0x2fc29c0fc0841201101007177, 0xbc298138118038018617a, 0x10c0c408c208140040008717b, 0x3c00c1601300680006180, 0x16c1342280e80b00a8068030028918d, 0x2dc0ac08c2e806802800871aa, 0x17410403401c1180f00e80b00a8050048040028008e1b3, 0x1241040fc09c03c02c0b80b00a8050048040008d1d0, 0x2e42d40cc09c2f817012811804891d3, 0x1041700f00b804802800871e3, 0x16c14c0ac08c0742e8150128120118100050040028018009020f, 0x8c0742e8150120118110100050040028018008d2b5, 0x2ec14c0ec1501180b8050040038018a2bd, 0x3840640340041601300e00b082be, 0x640243301601301200e00b082c0]
private def patchWords9 : List Nat := patchWords9_0
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x0]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 73 764 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (hv : ∀ c ∈ makeRecipeCore 104368432 0 ps90 [(11, false), (27, true), (43, false)] 2181 c90_n12_28_n44input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c90_n12_28_n44

private theorem c90_n12_28_n44 (h0 : CheckpointCase_c90_n12_28_n44.chunkGoal0) (h1 : CheckpointCase_c90_n12_28_n44.chunkGoal1) (h2 : CheckpointCase_c90_n12_28_n44.chunkGoal2) (h3 : CheckpointCase_c90_n12_28_n44.chunkGoal3) (h4 : CheckpointCase_c90_n12_28_n44.chunkGoal4) (h5 : CheckpointCase_c90_n12_28_n44.chunkGoal5) (h6 : CheckpointCase_c90_n12_28_n44.chunkGoal6) (h7 : CheckpointCase_c90_n12_28_n44.chunkGoal7) (h8 : CheckpointCase_c90_n12_28_n44.chunkGoal8) (h9 : CheckpointCase_c90_n12_28_n44.chunkGoal9) (h10 : CheckpointCase_c90_n12_28_n44.chunkGoal10) : ReplayGoal 104368432 0 [(11, false), (27, true), (43, false)] :=
  recipe_sound (pairPermsOK (ps := ps90) permsOK90) (by decide)
    (fun v => CheckpointCase_c90_n12_28_n44.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c90_n12_28_n44.chunkGoal0 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal1 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c90_n12_28_n44.chunkGoal3 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal4 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c90_n12_28_n44.chunkGoal6 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal7 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c90_n12_28_n44.chunkGoal9 ∧ CheckpointCase_c90_n12_28_n44.chunkGoal10 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c90_n12_28_n44 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
