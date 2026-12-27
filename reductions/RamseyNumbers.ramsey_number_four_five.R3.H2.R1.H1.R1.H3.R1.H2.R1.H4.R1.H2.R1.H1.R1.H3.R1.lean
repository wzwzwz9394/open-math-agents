import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps150 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 4, 3, 5, 6, 7], #[0, 2, 1, 3, 4, 6, 5, 7], #[0, 2, 1, 4, 3, 6, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK150 : ps150.all (permOK (FixedA 203493888)) = true := by decide +kernel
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

private def c150_fullinput : List Nat := [0x2810010222002040c004041800822080100a100200c200402240082018010023002120100422020080a0401010480201090040206008020c010900402022080400c1008404201001840220048040409008011201060020208804040140808204101001820204084040050808, 0x48020201104040060808402101040420200184042004808040901001120206002040880408014081080410204082040030408401081010210200142041c000043400008540001054000205400040540008058001007000211100040260008142001011400201280041808008, 0x5800200700041810008222001004c002028400402280080250010301002050200404440084018010103002010600408820080284010030802100900408120080224010801802040300400460082402010440402014080420090080412010042402100180401030080106010, 0x44040401408082009010041202004240410018080103010010602048020401104080060810402102040420400184082004810040902001120406002080880410014082080410404082080030410401082010210400142081c000083400010540002054000405400080540010, 0x10210800142101c00010340002054000405400080540010054002005800400700081810010222002004c004028400802280100250020301004050200804440104018020103004010600808820100284020030804100900808120100224020801804040300800460102402020, 0x30808100901008120200224040801808040301000460202402040440408014081020090200412040042408100181001030200106040480208011041000608204021040404208001841020048200409040011208060021008804200140840804108040821000304204010840, 0x1121006002200880440014088080411004082200030440401088010211000142201c00020340004054000805400100540020054004005800800700101810020222004004c008028401002280200250040301008050201004440204018040103008010601008820200284040, 0x301010050202004440404018080103010010602008820400284080030810100902008120400224080801810040302000460402402080440410014082020090400412080042410100182001030400106080480210011042000608404021080404210001842020048400409080, 0x48022001104400060880402110040422000184402004880040910001122006002400880480014090080412004082400030480401090010212000142401c00040340008054001005400200540040054008005801000700201810040222008004c010028402002280400250080, 0x5802000700401810080222010004c020028404002280800250100301020050204004440804018100103020010604008820800284100030820100904008120800224100801820040304000460802402100440420014084020090800412100042420100184001030800106100, 0x440440014088020091000412200042440100188001031000106200480240011048000609004021200404240001848020049000409200011240060028008805000140a00804140040828000305004010a0010214000142801c000803400100540020054004005400800540100, 0x10218000143001c00100340020054004005400800540100054020005804000700801810100222020004c040028408002281000250200301040050208004441004018200103040010608008821000284200030840100908008121000224200801840040308000461002402200, 0x30108005021000444200081840008308004411000142200102440004488010031000806200008c400480480010490001092004006400040c8000419001200a00044140040428000185002004a000409400011280060030008806000140c00804180040830000306004010c00, 0x11081000610201022040104408010881000910200062042002408080481008090200812040012408000c8108005020200a040081408004281000250204006040100c080081810008302000860438004006800800a801000a802000540400604080088810001302000a10400, 0x20442000488400031084001210400242010048400409080041210004242000248420005081000a10100142004028400205080020a105000810880102050020411004080a0081011010201202041020408044081001810204082040410408042081040210204042040408408, 0x3004201100840120108014021001804210080841010108102021004404200180842008108081021008204200840840028108400821020104202020840204108008821000304210010840802108020421002084200210840012108000c210800442080088402011080202210, 0x108240003048200109020021200804240080848000909000061208002240800448020089000811200082240002448200049010009201001240040248002049000209200021240c0008414001081800210480042050008411001080a00210220042014008404401080280210, 0x2800240880048050009011001200a0024022004801400900180120088024009004800a009000c012080402408080480810090022012000c024100404804080900410120042024001404820040901008120101024010204800440900018120800824040104801020900104120, 0x8008180401030010206001040c00108180009030000606040020c04004180100830010106001020c00024180001830200086020010c00802180020430002086000210c00012181000230080046008008c00201180010230001046000108c06000240a000480c000902400120, 0x6000180a000300c0006024000c02800180880030050006011000c00a00180220030014006001800c0088018009003000a006000c00c08040180808030081006002200c000c0181004030040806004100c00420180014030200406010080c01010180102030004406000180c0, 0x40090321012064100c0c80058195000c009001800a0030010206000440c00402180020430000886000048c000031801000b0028005004800a00440140201028020205002040a0100214002042802002500000ca010005401000a8000415000012a0100034004006800100d00, 0x212003204c006405800ca1080190610032812006409400c8c040194088032211006500a00c90820192084032210806441100c80a2019009403200a806490080c89010190602032404406408880c8805019002a032400c06440180c86008194101032120206500440c8208819, 0x100a05200540a480181488030290c0105282020a4240414a008829041105280120a4202414800a829040305200160a4001c14cc00019a400033180006708000cc9000198600033820006684000cc480019c080033410006642000c8c200191240032128006508800ca090019, 0x890005381000a6820014c840029184005224800a4250014a110029412005242400a409801480b002942100520c200a50240148128029180805281100a4422014a014029210405241080a44210148822029014405201280a4015014920102912020520c040a48088148111029, 0x10880928050124841024904204910840922088124051024804a0490054092480412448082483010492022092044412440282480150492006092200c124300424848084940110920822125002424840484904030920016126600014d2000298c0005324000a6180014d080029, 0x40111120822225002444840488900151120806224002c44800388998000934800126300024e10004992000930c00127040024d08004989000938100126820024c840049184009284401250480249090049026009202c01250840248308049409009204a0124602024a044049, 0x42201128240224848044813008901601128420224184044a04808902501123010225022044884408940281124208224821044884208910441120288224025044802a0892402112240422418084490110890222112201422400a8449003089100611218022250404448480889, 0x2402212240442418088490111090222212201442400a884900310910062121802424240484a008909041121280124242024848201909000b2133000226900044c600089c2001132400226180044e080089a1001131200227020044d0400899080112308022449004484a0089, 0x98002134800426300084e10010992002130c00427040084d08010989002138100426820084c84010918402122480424250084a1101094120212424042409808480b010942102120c204250240848c041094088212211042500a084908210920842122108424051084802a109, 0x212041204c0825084104830820940904123010825022104884420940284124208824821104884220910444120288824025104920120912024120c048248089048111209100a41200548248019048600a09410141212028250045048208a0940094121012824100d048003a09, 0x2a062400c0c44018188600831410106212020c50044188208831400906210120c4041418800a831040306200160c4001c18cc00209a4004131800827080104c90020986004138200826840104c480209c08041341008264201048c2020912404121280825088104a090209, 0x890006381000c64200188c20031124006212800c5088018a090031212006204c00c4058018a108031061006281200c40940188c04031408806221100c500a0189082031208406221080c441101880a2031009406200a80c49008188901031060206240440c40888188805031, 0x40280a24208144821028884205110440a20288144025028802a05124020a20c041448088288111051100a0a2005414480182888030510c010a28202144240428a00885104110a28012144202428800a85104030a330000c6900018c600031c20006324000c6180018d080031, 0x9011228022244104448a0048910809122020a2440054488201891000b122000e246600028c600051c2000a32400146180028c48005190800a2308014449002884a005142200a28240144848028813005101600a28420144184028a04805102500a230101450220288844051, 0x94012284402450480489090091026012202c02450840488308091409012204a0244602048a04409110881228050244841048904209110841222088244051048804a0910054122480424448084883010912022122044424440284880150912006122200c244300448a080891, 0x10842222088444051088804a1110054222480444448088883011112022222044444440288880151112006222200c444300488a08091109012228022444104488a0049110809222020a4440054888201911000b2233000246900048c600091a10012312002446100488920091, 0x9018228023044104608a004c1108098220807044002e08cc001118c002238400446480088c300111890022381004464200888c2011112402221280445088088a090111212022204c0444058088a108111061022281204440940888c041114088222211044500a0889042111, 0x150c20806184002c30800386198008234801046300208e10041192008238201046240208e040411a080823210104461020884a041102608228421044184208a04841118088228111044422208882241124028222405044180a0890114110222822201504400aa088600c11, 0x21200c204c0184058030a10806106100c281201840940308c0406140880c28050184841030904206110440c20288184025030802a06124020c22404184180830901106102220c2201418400a830900306110060c21802184240430a00886104110c280121842024308082861, 0x2104142410828442105088220a10144142012828401505092010a112021420c0428480885081110a1100a142005428480185088030a10c01142120228500445082088a14009142101228400545082018a1000b142000e2866000308c2006112400c21280185088030a090061, 0x2022442044488440291080152212006442200c8843005108480a21401144208228850025108404a210105442002a884100d108005a2118401422480284250050a1100a14120142424028409805080b00a142101420c2028502405081280a118081428110284422050a0140a1, 0x809842002b084100e108005c2100078433000886840110c84022118404422480884250110a110221212044204c0884058110a108221061044281208840941108c042214088442211088500a110904222110844422088884051110804a221005444248048844809108301221, 0xa40084318010864202108c20421124084212810850882109090421026084202c10840942108c044214088842211108500a210884242110448420289084025210802a42124028422405084180a108111421100a8420055084401a108600c2109018428023084104610a004c21, 0x4034830c005068400a08c20141124028212805050880a08130141016028284205041840a08128141180828281105044210a080a2141005428248045044808a083011412022282044450400a8a09003141100628218025050404a0a0089414009282020a504100ca08003941, 0xb302000e606600220d040441025088281111044222209042441009488200a9104180a208111441002a882400d104401a20800ac4104038833000906900120c60024189004832100905048120a108241208448200a890418092090112410222482400c905004520a004a41, 0x42103020c206040940c08c041814088302211060500a0c09082181208430221086044110c080a2181009430200a86049008c08901181060230240446040888c08805181002a302400c6044018c08600981410130212026050044c08208981400930210126040054c08201981, 0x10445020288a04025140802a28124025022404a04180940901128102225022014a0400a940900328110065021802a04240540a008a8104115028012a042025408082a8100155020806a069000c0c900181a10030230806042500c0a110181412030242406040980c080b0181, 0x24029020c05204088a408805481002a902400d204401a408600c8104119028013204202640800ac8104039020017206300140c30028118405022480a04250140a11028141205024240a0409814080b028142105028120a040941408c0428140885028050a048211408842281, 0x42106020c20c05024180812830118086020128c04015180901130102226022014c0400a98090033010c016021202c04104580a004b0118409022481204250240909048102609028421204184240812848118089028111204422240a01448121049020289204025240802a481, 0x9007200a00e500201c8804039080807201100e400a01c9002039100407200880e400501c9001039100207208040e408081c8011039000a07280020e420041c8200839000907200060e6600180c60030192006031200c0461018084a030142206024240c0409818080b0301, 0x4010b380000e680001cc800039880007230000e610001c92000390c0007304000e508001c8900039060007302000e504001c9080039090007301000e502001c9040039108007220800e421001c8120039014007280400e480801c8110039012007200c00e500401c8208039, 0x12000b20c0016604002ca08005921000b2120016602002ca04005920800b2210016441002c842005902400b2804016480802c803005940100b2082016402402c802805940080b2201016420202c804405900280b2400816401102c900105910020b2001416500042c8400859, 0x9013200a026500204c88040990808132011026400a04c90020990084132008826400504c90010991002132080426400884c80050994001132100226410044c80088990009132000626700002cd00005990000b3100016460002cc20005924000b2180016608002ca100059, 0x4012320012464000c8ce000099a000133200026620004c8c000998400132480026430004cc1000994200132240026418004cc0800994100132420026424004cc0400994080132410026442004c88200990840132048026500804c9010099022013200c026500404c8208099, 0x4200233020046504008c90801190900233010046502008c90401191040232108046409008c80a01194020232404046408808c80301194010232012046500208c88041190808232011046400a08c90021191004232008846400508c90011190402232001446500048c8400919, 0x40100d208201a4014034a00406910080d210101a4022034801406920040d220081a4041034804206900440d200281a4800834880106904020d200141a4001834a00086908010d208021a4000c34e000119a000233200046620008c8c001198400232480046430008cc100119, 0x1415240042a440085482010a9002215200142a4001854a0008a9080115208022a400445480048a9000515380001a6800034c40006918000d248001a4300034a10006906000d282001a4840034848006940800d241001a4420034882006908400d280401a48080348030069, 0x1145310002a460005492000a90c0015284002a504005490800a9090015281002a482005488200a9084015204802a4050054a0100a9202015204402a404805480300a9401015208202a402405480280a9400815220102a420205480440a9002815240082a440105480220a9, 0x208045221008a44101148420229024045202808a50081149010229006045280208a41041148108229009045200a08a50021148804229080845201108a400a1149002229100445202088a40211148022229001445240048a44009148005229400145210028a41005148080a29, 0x401029208205240240a4a004149100829210105240220a48022149200229220045241008a48005149400129210025241004a48008949a00045320008a62001148c00229840045248008a4300114c100229420045224008a4180114c080229210045212008a6020114a040229, 0x2080492210092441012484202494020492404092500412480482494008492101092400a124900224920024920014925000524e000149a00029320005262000a48c00149840029248005250800a4a080149808029281005248200a48840149104029210805250080a49010149, 0x402031240406240180c4a008189041031201206240140c4a004189100831210106240220c48014189200431220086240050c49001189100231208046240028c4a00098908013120022627000124d00024988004930800924900124860024942004928200924840124a040249, 0x40105120820a24084144804828940085121010a24022144801428920045122008a24021144900128910025120804a24008944a000a89c00031340006264000c4c400189180031248006243000c4a100189810031282006248400c48480189808031281006248200c48420189, 0x40206124040c25004184804830940086122010c24202184801430900846124004c244009848008b09c0005134000a262001448c0028984005124800a24300144a10028981005128200a24840144848028980805128100a24820144884028910405121080a250081449010289, 0x2100e201201c4014038a00407110080e210101c4022038801407110040e200881c4005038900107104020e204041c4008838800507140010e210021c4004438e000309a0006132000c262001848c0030984006124800c24300184a10030909006128100c248201848840309, 0x8816200502c480105888020b1008416200882c400505890010b1100216208042c408085880110b1000a162000c2c500045884008b1001116200122c4000c588c0007124000e218001c5080038890007110800e220801c4210038812007140200e200c01c50040388208071, 0x202086208210c40142188804431080886201110c4401218800a431200286210030c4000e188c000b1240016218002c508005889000b1108016220802c421005881200b1014016280402c404805880300b1401016208202c408405880480b1005016280102c440205884040b1, 0xc0008a21801145080228a00845100508a280111440052288400c510c002a284005444100a8812015140102a208205440140a8a00415110082a210105440110a8801115108012a208025440044a8c800431880086248010c4300218c100431208086220810c421021880a0431, 0x289220029244800a488801491002292200152441006488002c91180032218006450800c88820191084032204806440500c8a010191022032200c06450040c88208191021032200a06442020c88044191008432200886440050c89001191002232200146442004c88004991, 0xa5421002a84004550901046140108c2101118400a230800a461000a8c20013184210130820826100504c28010984202130880226100224c208029849002488600491820092284012448202488420491401092208212440242488028491400892220112442022488044491, 0x4010942082128402425080284a14008942201128420225080444a100289420029284800a5080114a1000a942000d284000e5086002a109005422080a8421015081202a1014054200c0a8410415080482a100505428010a8420215080222a100145422004a8410095080112a1, 0x10000f210001e410003c810007900800f200801e400803c800807900080f200081e400083c80008790c007024200e042401c09010381012070200c0e041041c0840438120027022004e040089c080113412400942180128482025084204a10240942028128480825080304a1, 0x20002b220005642000ac820015902002b201005640100ac801015900102b200105640010ac800115900012b300002e500005c90000b9100017210002e410005c81000b9010017201002e401005c80100b9001017200102e400105c80010b9000117300001e500003c9000079, 0x20004d220009a4200134820026902004d202009a4020134802026900204d200209a4002134800226900024d200029a60000cca000199200033220006642000cc8200199020033202006640200cc8020199002033200206640020cc8002199000233200026660000aca000159, 0x40006924000d244001a4840034904006920400d240401a4804034900406920040d240041a4800434900046920004d240005a4c0002a940005524000aa440015484002a904005520400aa404015480402a900405520040aa400415480042a900045520004aa4000554a000269, 0x296200032c5000238900047110008e210011c4100238810047100808e200811c4008238800847100088e200091c4000a388000c7180007128000e248001c4880038908007120800e240401c4804038900407120040e240041c4800438900047120004e240005c4c000349, 0x2080180010030101006010200c00040180800030080006000000cff6c0177bf802ffda805feba80bff4d017f6da02fedac05e983902d307105a60e08b4c1c09698380a400096240012c440025884004b1040096204012c402025880204b1002096200212c400225880024b1, 0x20405800080b0080016000002c0010038041807000300e020401c0208038080807008100e000201c0400038000007000400a0206014020c028001805010200a01040140008028080805008100a00020140400028040005000000a000800c040c0180418030003006020400c, 0x20806800100d008101a0002034020006800000d0011016022002c024005800800b010f016021c02c023405808600b010b016001602c042805804500b000a016011202c022005804380b0007016020c02c041405804280b0005016010802c020c05804100b0002016020202c, 0x20c08800181100820220004044040408804081100010220100044000008800300f008501e000a03c041007804200f000401e020603c020c07800180f008201e000403c020407804000f000001e000e034021806804280d000501a0108034001006808180d008301a0006034, 0x4180980428130005026020804c02100980020130103026010604c02080980010130101026010204c0004098040013000002600220440240088087811010e022011a0440430088085811010a022011204402200880438110106022020a044001408808201100840220008044, 0x2440a8008815011002a012005400400a8087815010e02a011a05404300a8085815010a02a011205402200a8043815010602a000c05404140a8042815000502a010805400100a8041815000302a010405404040a8040815000102a010005400000a80048130088026020e04c, 0x1c0b8083017000602e010a05c00140b8042017010302e010605c000c0b8081017008202e000405c04040b8040817000102e010005c00000b8009815011202a0024054]


namespace CheckpointCase_c150_full
private def coreWords_0 : List Nat := [0x3c02c0043, 0x6402c0043, 0x3c0340043, 0x6c0340043, 0x4c03c0043, 0x6c04c0043, 0x6c0640043, 0x4402400c3, 0x5c02400c3, 0x7c02400c3, 0x3c03400c3, 0x7403400c3, 0x4403c00c3, 0x5c03c00c3, 0x7405c00c3, 0x4c01c0143, 0x5401c0143, 0x5402c0143, 0x5c02c0143, 0x5c04c0143, 0x740540143, 0x7405c0143, 0x4402401c3, 0x6c02401c3, 0x5403401c3, 0x4c04401c3, 0x5404401c3, 0x6c04c01c3, 0x5c02c0243, 0x6402c0243, 0x640440243, 0x6c05c0243, 0x6c0640243, 0x5403c02c3, 0x5c03c02c3, 0x6405402c3, 0x5403c0343, 0x740540343, 0x4c04403c3, 0x5404403c3, 0x5c04c03c3, 0x640540443, 0x6c05c04c3, 0x740640543, 0x7406c05c3, 0x7406c0643, 0xbc0ac0843, 0xe40ac0843, 0xfc0ac0843, 0xbc0b40843, 0xec0b40843, 0xfc0b40843, 0xcc0bc0843, 0xec0cc0843, 0xec0e40843, 0xc40a408c3, 0xdc0a408c3, 0xfc0a408c3, 0xbc0b408c3, 0xf40b408c3, 0xfc0b408c3, 0xc40bc08c3, 0xdc0bc08c3, 0xf40dc08c3, 0xcc09c0943, 0xd409c0943, 0xfc09c0943, 0xd40ac0943, 0xdc0ac0943, 0xfc0ac0943, 0xdc0cc0943, 0xf40d40943, 0xf40dc0943, 0xc40a409c3, 0xec0a409c3, 0xfc0a409c3, 0xd40b409c3, 0xec0b409c3, 0xfc0b409c3, 0xcc0c409c3, 0xd40c409c3, 0xec0cc09c3, 0xdc0ac0a43, 0xe40ac0a43, 0xfc0ac0a43, 0xe40c40a43, 0xec0dc0a43, 0xec0e40a43, 0xd40bc0ac3, 0xdc0bc0ac3, 0xe40d40ac3, 0xd40bc0b43, 0xf40d40b43, 0xf40ec0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xdc0cc0bc3, 0xe40d40c43, 0xec0dc0cc3, 0xf40e40d43, 0xf40ec0dc3, 0xf40ec0e43, 0x13c12c1043, 0x16412c1043, 0x17c12c1043, 0x13c1341043, 0x16c1341043, 0x17c1341043, 0x14c13c1043, 0x16c14c1043, 0x16c1641043, 0x14412410c3, 0x15c12410c3, 0x17c12410c3, 0x13c13410c3, 0x17413410c3, 0x17c13410c3, 0x14413c10c3, 0x15c13c10c3, 0x17415c10c3]
private def coreWords_1 : List Nat := [0x14c11c1143, 0x15411c1143, 0x17c11c1143, 0x15412c1143, 0x15c12c1143, 0x17c12c1143, 0x15c14c1143, 0x1741541143, 0x17415c1143, 0x14412411c3, 0x16c12411c3, 0x17c12411c3, 0x15413411c3, 0x16c13411c3, 0x17c13411c3, 0x14c14411c3, 0x15414411c3, 0x16c14c11c3, 0x15c12c1243, 0x16412c1243, 0x17c12c1243, 0x1641441243, 0x16c15c1243, 0x16c1641243, 0x15413c12c3, 0x15c13c12c3, 0x16415412c3, 0x15413c1343, 0x1741541343, 0x17416c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x1641541443, 0x16c15c14c3, 0x1741641543, 0x17416c15c3, 0x17416c1643, 0x1bc1ac1843, 0x1e41ac1843, 0x1fc1ac1843, 0x1bc1b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1cc1bc1843, 0x1ec1cc1843, 0x1ec1e41843, 0x1c41a418c3, 0x1dc1a418c3, 0x1fc1a418c3, 0x1bc1b418c3, 0x1f41b418c3, 0x1fc1b418c3, 0x1c41bc18c3, 0x1dc1bc18c3, 0x1f41dc18c3, 0x1cc19c1943, 0x1d419c1943, 0x1fc19c1943, 0x1d41ac1943, 0x1dc1ac1943, 0x1fc1ac1943, 0x1dc1cc1943, 0x1f41d41943, 0x1f41dc1943, 0x1c41a419c3, 0x1ec1a419c3, 0x1fc1a419c3, 0x1d41b419c3, 0x1ec1b419c3, 0x1fc1b419c3, 0x1cc1c419c3, 0x1d41c419c3, 0x1ec1cc19c3, 0x1dc1ac1a43, 0x1e41ac1a43, 0x1fc1ac1a43, 0x1e41c41a43, 0x1ec1dc1a43, 0x1ec1e41a43, 0x1d41bc1ac3, 0x1dc1bc1ac3, 0x1e41d41ac3, 0x1d41bc1b43, 0x1f41d41b43, 0x1f41ec1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x1f41ec1dc3, 0x1f41ec1e43, 0x23c22c2043, 0x26422c2043, 0x27c22c2043, 0x23c2342043, 0x26c2342043, 0x27c2342043, 0x24c23c2043, 0x26c24c2043, 0x26c2642043, 0x24422420c3, 0x25c22420c3, 0x27c22420c3, 0x23c23420c3, 0x27423420c3, 0x27c23420c3, 0x24423c20c3, 0x25c23c20c3, 0x27425c20c3, 0x24c21c2143, 0x25421c2143, 0x27c21c2143, 0x25422c2143, 0x25c22c2143, 0x27c22c2143, 0x25c24c2143, 0x2742542143]
private def coreWords_2 : List Nat := [0x27425c2143, 0x24422421c3, 0x26c22421c3, 0x27c22421c3, 0x25423421c3, 0x26c23421c3, 0x27c23421c3, 0x24c24421c3, 0x25424421c3, 0x26c24c21c3, 0x25c22c2243, 0x26422c2243, 0x27c22c2243, 0x2642442243, 0x26c25c2243, 0x26c2642243, 0x25423c22c3, 0x25c23c22c3, 0x26425422c3, 0x25423c2343, 0x2742542343, 0x27426c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x2642542443, 0x26c25c24c3, 0x2742642543, 0x27426c25c3, 0x27426c2643, 0x2bc2ac2843, 0x2e42ac2843, 0x2fc2ac2843, 0x2bc2b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2cc2bc2843, 0x2ec2cc2843, 0x2ec2e42843, 0x2c42a428c3, 0x2dc2a428c3, 0x2fc2a428c3, 0x2bc2b428c3, 0x2f42b428c3, 0x2fc2b428c3, 0x2c42bc28c3, 0x2dc2bc28c3, 0x2f42dc28c3, 0x2cc29c2943, 0x2d429c2943, 0x2fc29c2943, 0x2d42ac2943, 0x2dc2ac2943, 0x2fc2ac2943, 0x2dc2cc2943, 0x2f42d42943, 0x2f42dc2943, 0x2c42a429c3, 0x2ec2a429c3, 0x2fc2a429c3, 0x2d42b429c3, 0x2ec2b429c3, 0x2fc2b429c3, 0x2cc2c429c3, 0x2d42c429c3, 0x2ec2cc29c3, 0x2dc2ac2a43, 0x2e42ac2a43, 0x2fc2ac2a43, 0x2e42c42a43, 0x2ec2dc2a43, 0x2ec2e42a43, 0x2d42bc2ac3, 0x2dc2bc2ac3, 0x2e42d42ac3, 0x2d42bc2b43, 0x2f42d42b43, 0x2f42ec2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x2f42ec2dc3, 0x2f42ec2e43, 0x33c32c3043, 0x36432c3043, 0x37c32c3043, 0x33c3343043, 0x36c3343043, 0x37c3343043, 0x34c33c3043, 0x36c34c3043, 0x36c3643043, 0x34432430c3, 0x35c32430c3, 0x37c32430c3, 0x33c33430c3, 0x37433430c3, 0x37c33430c3, 0x34433c30c3, 0x35c33c30c3, 0x37435c30c3, 0x34c31c3143, 0x35431c3143, 0x37c31c3143, 0x35432c3143, 0x35c32c3143, 0x37c32c3143, 0x35c34c3143, 0x3743543143, 0x37435c3143, 0x34432431c3, 0x36c32431c3, 0x37c32431c3, 0x35433431c3, 0x36c33431c3, 0x37c33431c3, 0x34c34431c3]
private def coreWords_3 : List Nat := [0x35434431c3, 0x36c34c31c3, 0x35c32c3243, 0x36432c3243, 0x37c32c3243, 0x3643443243, 0x36c35c3243, 0x36c3643243, 0x35433c32c3, 0x35c33c32c3, 0x36435432c3, 0x35433c3343, 0x3743543343, 0x37436c3343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x3643543443, 0x36c35c34c3, 0x3743643543, 0x37436c35c3, 0x37436c3643, 0x3bc3ac3843, 0x3e43ac3843, 0x3fc3ac3843, 0x3bc3b43843, 0x3ec3b43843, 0x3fc3b43843, 0x3cc3bc3843, 0x3ec3cc3843, 0x3ec3e43843, 0x3c43a438c3, 0x3dc3a438c3, 0x3fc3a438c3, 0x3bc3b438c3, 0x3f43b438c3, 0x3dc3bc38c3, 0x3f43dc38c3, 0x3cc39c3943, 0x3d439c3943, 0x3fc39c3943, 0x3d43ac3943, 0x3dc3ac3943, 0x3f43dc3943, 0x3c43a439c3, 0x3ec3a439c3, 0x3fc3a439c3, 0x3d43b439c3, 0x3ec3b439c3, 0x3d43c439c3, 0x3ec3cc39c3, 0x3dc3ac3a43, 0x3e43ac3a43, 0x3e43c43a43, 0x3ec3dc3a43, 0x3ec3e43a43, 0x3e43d43ac3, 0x3d43bc3b43, 0x3f43d43b43, 0x3f43ec3b43, 0x3dc3cc3bc3, 0x3ec3dc3cc3, 0x3f43e43d43, 0x3f43ec3dc3, 0x3f43ec3e43, 0x3ac38402c0044, 0x3b43840340044, 0x3bc38403c0044, 0x3cc38404c0044, 0x3e43840640044, 0x3a438c02400c4, 0x3b438c03400c4, 0x3c438c04400c4, 0x3dc38c05c00c4, 0x3f438c07400c4, 0x39c39401c0144, 0x3ac39402c0144, 0x3cc39404c0144, 0x3d43940540144, 0x3dc39405c0144, 0x3f43940740144, 0x3a439c02401c4, 0x3b439c03401c4, 0x3c439c04401c4, 0x3cc39c04c01c4, 0x3d439c05401c4, 0x3ac3a402c0244, 0x3c43a40440244, 0x3dc3a405c0244, 0x3e43a40640244, 0x3ec3a406c0244, 0x3d43ac05402c4, 0x3dc3ac05c02c4, 0x3e43ac06402c4, 0x3bc3b403c0344, 0x3d43b40540344, 0x3ec3b406c0344, 0x3d43bc05403c4, 0x3dc3bc05c03c4, 0x3dc3cc05c04c4, 0x3ec3cc06c04c4, 0x3e43d40640544, 0x3f43d40740544, 0x3f43e40740644, 0x3343040b40844, 0x33c3040bc0844, 0x34c3040cc0844, 0x3643040e40844, 0x36c3040ec0844, 0x37c3040fc0844, 0x32430c0a408c4, 0x33430c0b408c4, 0x33c30c0bc08c4, 0x34430c0c408c4, 0x35c30c0dc08c4, 0x37430c0f408c4, 0x37c30c0fc08c4, 0x31c31409c0944, 0x32c3140ac0944, 0x34c3140cc0944]
private def coreWords_4 : List Nat := [0x3543140d40944, 0x35c3140dc0944, 0x3743140f40944, 0x37c3140fc0944, 0x32431c0a409c4, 0x33431c0b409c4, 0x34431c0c409c4, 0x34c31c0cc09c4, 0x35431c0d409c4, 0x36c31c0ec09c4, 0x37c31c0fc09c4, 0x32c3240ac0a44, 0x3443240c40a44, 0x35c3240dc0a44, 0x3643240e40a44, 0x36c3240ec0a44, 0x37c3240fc0a44, 0x33c32c0bc0ac4, 0x35432c0d40ac4, 0x35c32c0dc0ac4, 0x36432c0e40ac4, 0x37c32c0fc0ac4, 0x33c3340bc0b44, 0x3543340d40b44, 0x36c3340ec0b44, 0x3743340f40b44, 0x37c3340fc0b44, 0x34433c0c40bc4, 0x34c33c0cc0bc4, 0x35433c0d40bc4, 0x35c33c0dc0bc4, 0x34c3440cc0c44, 0x3543440d40c44, 0x3643440e40c44, 0x35c34c0dc0cc4, 0x36c34c0ec0cc4, 0x3643540e40d44, 0x3743540f40d44, 0x36c35c0ec0dc4, 0x37435c0f40dc4, 0x36c3640ec0e44, 0x3743640f40e44, 0x37436c0f40ec4, 0x2ac28412c1044, 0x2b42841341044, 0x2bc28413c1044, 0x2cc28414c1044, 0x2e42841641044, 0x2ec28416c1044, 0x2fc28417c1044, 0x2a428c12410c4, 0x2bc28c13c10c4, 0x2c428c14410c4, 0x2dc28c15c10c4, 0x2f428c17410c4, 0x2fc28c17c10c4, 0x29c29411c1144, 0x2ac29412c1144, 0x2d42941541144, 0x2dc29415c1144, 0x2f42941741144, 0x2fc29417c1144, 0x2a429c12411c4, 0x2c429c14411c4, 0x2cc29c14c11c4, 0x2d429c15411c4, 0x2ec29c16c11c4, 0x2fc29c17c11c4, 0x2ac2a412c1244, 0x2c42a41441244, 0x2dc2a415c1244, 0x2e42a41641244, 0x2ec2a416c1244, 0x2fc2a417c1244, 0x2bc2ac13c12c4, 0x2d42ac15412c4, 0x2dc2ac15c12c4, 0x2e42ac16412c4, 0x2fc2ac17c12c4, 0x2bc2b413c1344, 0x2d42b41541344, 0x2ec2b416c1344, 0x2f42b41741344, 0x2fc2b417c1344, 0x2c42bc14413c4, 0x2cc2bc14c13c4, 0x2d42bc15413c4, 0x2dc2bc15c13c4, 0x2cc2c414c1444, 0x2d42c41541444, 0x2e42c41641444, 0x2dc2cc15c14c4, 0x2ec2cc16c14c4, 0x2e42d41641544, 0x2f42d41741544, 0x2ec2dc16c15c4, 0x2f42dc17415c4, 0x2ec2e416c1644, 0x2f42e41741644, 0x2f42ec17416c4, 0x22c2041ac1844, 0x2342041b41844, 0x23c2041bc1844, 0x24c2041cc1844, 0x2642041e41844, 0x26c2041ec1844, 0x27c2041fc1844, 0x22420c1a418c4, 0x23420c1b418c4, 0x23c20c1bc18c4, 0x24420c1c418c4, 0x25c20c1dc18c4, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x21c21419c1944, 0x22c2141ac1944, 0x24c2141cc1944, 0x2542141d41944, 0x25c2141dc1944, 0x2742141f41944]
private def coreWords_5 : List Nat := [0x27c2141fc1944, 0x22421c1a419c4, 0x23421c1b419c4, 0x24421c1c419c4, 0x24c21c1cc19c4, 0x25421c1d419c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x22c2241ac1a44, 0x2442241c41a44, 0x25c2241dc1a44, 0x2642241e41a44, 0x26c2241ec1a44, 0x27c2241fc1a44, 0x23c22c1bc1ac4, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x26422c1e41ac4, 0x27c22c1fc1ac4, 0x23c2341bc1b44, 0x2542341d41b44, 0x26c2341ec1b44, 0x2742341f41b44, 0x27c2341fc1b44, 0x24423c1c41bc4, 0x24c23c1cc1bc4, 0x25423c1d41bc4, 0x25c23c1dc1bc4, 0x24c2441cc1c44, 0x2542441d41c44, 0x2642441e41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26c25c1ec1dc4, 0x27425c1f41dc4, 0x26c2641ec1e44, 0x2742641f41e44, 0x27426c1f41ec4, 0x3cc3842cc2844, 0x3e43842e42844, 0x3fc3842fc2844, 0x3a438c2a428c4, 0x3bc38c2bc28c4, 0x3f438c2f428c4, 0x3fc38c2fc28c4, 0x39c39429c2944, 0x3f43942f42944, 0x3dc3a42dc2a44, 0x3fc3a42fc2a44, 0x3ec3b42ec2b44, 0x3f43b42f42b44, 0x3fc3b42fc2b44, 0x3ec3cc2ec2cc4, 0x3f43dc2f42dc4, 0x3f43e42f42e44, 0x3f438c37430c4, 0x3a439c32431c4, 0x3b439c33431c4, 0x3c43a43443244, 0x3dc3a435c3244, 0x3ec3a436c3244, 0x3d43b43543344, 0x3ec3b436c3344, 0x3ec3dc36c35c4, 0x3f43dc37435c4, 0x3f43e43743644, 0x980880800180080006, 0xd00880800500080006, 0xd80980800580180006, 0xf00980800700180006, 0xd00a00800500200006, 0xf00a00800700200006, 0xd80c00800580400006, 0xf00c00800700400006, 0xd80d00800580500006, 0xe00900880600100086, 0xe80900880680100086, 0xa80980880280180086, 0xe00980880600180086, 0xc80a80880480280086, 0xe80a80880680280086, 0xd00c80880500480086, 0xe00c80880600480086, 0xe80d00880680500086, 0xb00a00900300200106, 0xb80a00900380200106, 0xc00b00900400300106, 0xe00b00900600300106, 0xe00b80900600380106, 0xe80b80900680380106, 0xe80c00900680400106, 0xf00a80980700280186, 0xe00b80980600380186, 0xf00b80980700380186, 0xe00d80980600580186, 0xc80b00a00480300206, 0xf00b80a00700380206, 0xd00c80a00500480206, 0xf00c80a00700480206, 0xc00b00a80400300286, 0xc80b00a80480300286, 0xe80c00a80680400286, 0xf00c00a80700400286, 0xf00c80a80700480286, 0xd80c00b00580400306, 0xe00c80b00600480306, 0xe00d80b00600580306, 0xf80e00b80780600386, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80d80c00780580406, 0xf80e80c00780680406, 0xf80f00c00780700406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80d80d00780580506, 0xf80e80d00780680506]
private def coreWords_6 : List Nat := [0xf80e00d80780600586, 0x1101081000100080006, 0x1181081000180080006, 0x1501081000500080006, 0x1201101000200100006, 0x1581181000580180006, 0x1701181000700180006, 0x1501201000500200006, 0x1701201000700200006, 0x1581401000580400006, 0x1701401000700400006, 0x1581501000580500006, 0x1601101080600100086, 0x1681101080680100086, 0x1281181080280180086, 0x1601181080600180086, 0x1481281080480280086, 0x1681281080680280086, 0x1501481080500480086, 0x1601481080600480086, 0x1681501080680500086, 0x1301201100300200106, 0x1381201100380200106, 0x1401301100400300106, 0x1601301100600300106, 0x1601381100600380106, 0x1681381100680380106, 0x1681401100680400106, 0x1701281180700280186, 0x1601381180600380186, 0x1701381180700380186, 0x1601581180600580186, 0x1481301200480300206, 0x1701381200700380206, 0x1501481200500480206, 0x1701481200700480206, 0x1401301280400300286, 0x1481301280480300286, 0x1681401280680400286, 0x1701401280700400286, 0x1701481280700480286, 0x1581401300580400306, 0x1601481300600480306, 0x1601581300600580306, 0x1781601380780600386, 0x1781681380780680386, 0x1781701380780700386, 0x1781581400780580406, 0x1781681400780680406, 0x1781501480780500486, 0x1781601480780600486, 0x1781581500780580506, 0x1781681500780680506, 0x1781601580780600586, 0x1981881800180080006, 0x1d01881800500080006, 0x1d81981800580180006, 0x1f01981800700180006, 0x1d01a01800500200006, 0x1f01a01800700200006, 0x1d81c01800580400006, 0x1d81d01800580500006, 0x1e01901880600100086, 0x1e81901880680100086, 0x1a81981880280180086, 0x1e01981880600180086, 0x1c81a81880480280086, 0x1e81a81880680280086, 0x1d01c81880500480086, 0x1e01c81880600480086, 0x1e81d01880680500086, 0x1b01a01900300200106, 0x1b81a01900380200106, 0x1c01b01900400300106, 0x1e01b01900600300106, 0x1e01b81900600380106, 0x1e81b81900680380106, 0x1e81c01900680400106, 0x1f01a81980700280186, 0x1e01b81980600380186, 0x1f01b81980700380186, 0x1e01d81980600580186, 0x1c81b01a00480300206, 0x1f01b81a00700380206, 0x1d01c81a00500480206, 0x1f01c81a00700480206, 0x1c01b01a80400300286, 0x1c81b01a80480300286, 0x1e81c01a80680400286, 0x1f01c01a80700400286, 0x1f01c81a80700480286, 0x1e01d81b00600580306, 0x1f81e01b80780600386, 0x1f81e81b80780680386, 0x1f81f01b80780700386, 0x1f81d81c00780580406, 0x1f81e81c00780680406, 0x1f81f01c00780700406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81f01c80780700486, 0x1f81d81d00780580506, 0x1f81e81d00780680506, 0x1f81e01d80780600586, 0x2102082000100080006, 0x2182082000180080006, 0x2502082000500080006, 0x2202102000200100006, 0x2582182000580180006, 0x2702182000700180006, 0x2502202000500200006, 0x2702202000700200006, 0x2582402000580400006, 0x2702402000700400006, 0x2582502000580500006, 0x2602102080600100086, 0x2682102080680100086, 0x2282182080280180086, 0x2602182080600180086, 0x2482282080480280086]
private def coreWords_7 : List Nat := [0x2682282080680280086, 0x2502482080500480086, 0x2602482080600480086, 0x2682502080680500086, 0x2302202100300200106, 0x2382202100380200106, 0x2402302100400300106, 0x2602302100600300106, 0x2602382100600380106, 0x2682382100680380106, 0x2682402100680400106, 0x2702282180700280186, 0x2602382180600380186, 0x2702382180700380186, 0x2602582180600580186, 0x2482302200480300206, 0x2702382200700380206, 0x2502482200500480206, 0x2702482200700480206, 0x2402302280400300286, 0x2482302280480300286, 0x2682402280680400286, 0x2702402280700400286, 0x2702482280700480286, 0x2582402300580400306, 0x2602482300600480306, 0x2602582300600580306, 0x2782602380780600386, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780580406, 0x2782682400780680406, 0x2782702400780700406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780580506, 0x2782682500780680506, 0x2782602580780600586, 0x2982882800180080006, 0x2d02882800500080006, 0x2d82982800580180006, 0x2f02982800700180006, 0x2d02a02800500200006, 0x2f02a02800700200006, 0x2d82c02800580400006, 0x2d82d02800580500006, 0x2e02902880600100086, 0x2e82902880680100086, 0x2a82982880280180086, 0x2e02982880600180086, 0x2c82a82880480280086, 0x2e82a82880680280086, 0x2d02c82880500480086, 0x2e02c82880600480086, 0x2e82d02880680500086, 0x2b02a02900300200106, 0x2c02b02900400300106, 0x2e02b82900600380106, 0x2e82b82900680380106, 0x2e82c02900680400106, 0x2f02a82980700280186, 0x2e02b82980600380186, 0x2f02b82980700380186, 0x2e02d82980600580186, 0x2f02b82a00700380206, 0x2d02c82a00500480206, 0x2f02c82a00700480206, 0x2c02b02a80400300286, 0x2c82b02a80480300286, 0x2e82c02a80680400286, 0x2f02c02a80700400286, 0x2f02c82a80700480286, 0x2d82c02b00580400306, 0x2e02c82b00600480306, 0x2e02d82b00600580306, 0x2f82e02b80780600386, 0x2f82e82b80780680386, 0x2f82f02b80780700386, 0x2f82d82c00780580406, 0x2f82e82c00780680406, 0x2f82f02c00780700406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82f02c80780700486, 0x2f82d82d00780580506, 0x2f82e82d00780680506, 0x2f82e02d80780600586, 0x3103083000100080006, 0x3503083000500080006, 0x3583183000580180006, 0x3703183000700180006, 0x3503203000500200006, 0x3703203000700200006, 0x3583403000580400006, 0x3703403000700400006, 0x3583503000580500006, 0x3683103080680100086, 0x3283183080280180086, 0x3603183080600180086, 0x3483283080480280086, 0x3683283080680280086, 0x3503483080500480086, 0x3603483080600480086, 0x3683503080680500086, 0x3383203100380200106, 0x3403303100400300106, 0x3603303100600300106, 0x3603383100600380106, 0x3683383100680380106, 0x3683403100680400106, 0x3703283180700280186, 0x3603383180600380186, 0x3703383180700380186, 0x3603583180600580186, 0x3703383200700380206, 0x3503483200500480206, 0x3703483200700480206, 0x3483303280480300286, 0x3683403280680400286]
private def coreWords_8 : List Nat := [0x3703403280700400286, 0x3703483280700480286, 0x3583403300580400306, 0x3603483300600480306, 0x3603583300600580306, 0x3783603380780600386, 0x3783683380780680386, 0x3783703380780700386, 0x3783583400780580406, 0x3783683400780680406, 0x3783703400780700406, 0x3783503480780500486, 0x3783603480780600486, 0x3783703480780700486, 0x3783583500780580506, 0x3783683500780680506, 0x3783603580780600586, 0x1101081000900880806, 0x1181081000980880806, 0x1501081000d00880806, 0x1201101000a00900806, 0x1401101000c00900806, 0x1581181000d80980806, 0x1701181000f00980806, 0x1501201000d00a00806, 0x1701201000f00a00806, 0x1581401000d80c00806, 0x1701401000f00c00806, 0x1581501000d80d00806, 0x1601101080e00900886, 0x1681101080e80900886, 0x1281181080a80980886, 0x1601181080e00980886, 0x1481281080c80a80886, 0x1681281080e80a80886, 0x1501481080d00c80886, 0x1601481080e00c80886, 0x1681501080e80d00886, 0x1301201100b00a00906, 0x1381201100b80a00906, 0x1401301100c00b00906, 0x1601301100e00b00906, 0x1601381100e00b80906, 0x1681381100e80b80906, 0x1681401100e80c00906, 0x1701281180f00a80986, 0x1601381180e00b80986, 0x1701381180f00b80986, 0x1601581180e00d80986, 0x1481301200c80b00a06, 0x1701381200f00b80a06, 0x1501481200d00c80a06, 0x1701481200f00c80a06, 0x1401301280c00b00a86, 0x1481301280c80b00a86, 0x1681401280e80c00a86, 0x1701401280f00c00a86, 0x1701481280f00c80a86, 0x1581401300d80c00b06, 0x1601481300e00c80b06, 0x1601581300e00d80b06, 0x1781601380f80e00b86, 0x1781701380f80f00b86, 0x1781581400f80d80c06, 0x1781681400f80e80c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781701480f80f00c86, 0x1781581500f80d80d06, 0x1781681500f80e80d06, 0x1781601580f80e00d86, 0x1d01881800d00880806, 0x1a01901800a00900806, 0x1d81981800d80980806, 0x1f01981800f00980806, 0x1d01a01800d00a00806, 0x1f01a01800f00a00806, 0x1d81c01800d80c00806, 0x1f01c01800f00c00806, 0x1d81d01800d80d00806, 0x1e01901880e00900886, 0x1e81901880e80900886, 0x1a81981880a80980886, 0x1e01981880e00980886, 0x1c81a81880c80a80886, 0x1e81a81880e80a80886, 0x1d01c81880d00c80886, 0x1e81d01880e80d00886, 0x1b01a01900b00a00906, 0x1b81a01900b80a00906, 0x1c01b01900c00b00906, 0x1e01b01900e00b00906, 0x1e01b81900e00b80906, 0x1e81b81900e80b80906, 0x1e81c01900e80c00906, 0x1f01a81980f00a80986, 0x1e01b81980e00b80986, 0x1f01b81980f00b80986, 0x1e01d81980e00d80986, 0x1c81b01a00c80b00a06, 0x1f01b81a00f00b80a06, 0x1d01c81a00d00c80a06, 0x1f01c81a00f00c80a06, 0x1c01b01a80c00b00a86, 0x1c81b01a80c80b00a86, 0x1e81c01a80e80c00a86, 0x1f01c01a80f00c00a86, 0x1f01c81a80f00c80a86, 0x1d81c01b00d80c00b06, 0x1e01c81b00e00c80b06, 0x1e01d81b00e00d80b06, 0x1f81e01b80f80e00b86, 0x1f81d81c00f80d80c06, 0x1f81d01c80f80d00c86, 0x1f81e01c80f80e00c86, 0x1f81f01c80f80f00c86, 0x1f81d81d00f80d80d06, 0x1f81e01d80f80e00d86, 0x2102082000900880806, 0x2182082000980880806]
private def coreWords_9 : List Nat := [0x2502082000d00880806, 0x2202102000a00900806, 0x2402102000c00900806, 0x2582182000d80980806, 0x2702182000f00980806, 0x2502202000d00a00806, 0x2702202000f00a00806, 0x2582402000d80c00806, 0x2702402000f00c00806, 0x2582502000d80d00806, 0x2602102080e00900886, 0x2682102080e80900886, 0x2282182080a80980886, 0x2602182080e00980886, 0x2482282080c80a80886, 0x2682282080e80a80886, 0x2502482080d00c80886, 0x2602482080e00c80886, 0x2682502080e80d00886, 0x2302202100b00a00906, 0x2382202100b80a00906, 0x2402302100c00b00906, 0x2602302100e00b00906, 0x2602382100e00b80906, 0x2682382100e80b80906, 0x2682402100e80c00906, 0x2702282180f00a80986, 0x2602382180e00b80986, 0x2702382180f00b80986, 0x2602582180e00d80986, 0x2482302200c80b00a06, 0x2702382200f00b80a06, 0x2502482200d00c80a06, 0x2702482200f00c80a06, 0x2402302280c00b00a86, 0x2482302280c80b00a86, 0x2682402280e80c00a86, 0x2702402280f00c00a86, 0x2702482280f00c80a86, 0x2582402300d80c00b06, 0x2602482300e00c80b06, 0x2602582300e00d80b06, 0x2782582400f80d80c06, 0x2782682400f80e80c06, 0x2782582500f80d80d06, 0x2782682500f80e80d06, 0x2782602580f80e00d86, 0x2982882800980880806, 0x2d02882800d00880806, 0x2a02902800a00900806, 0x2c02902800c00900806, 0x2d82982800d80980806, 0x2f02982800f00980806, 0x2d02a02800d00a00806, 0x2f02a02800f00a00806, 0x2d82c02800d80c00806, 0x2f02c02800f00c00806, 0x2d82d02800d80d00806, 0x2e02902880e00900886, 0x2e82902880e80900886, 0x2a82982880a80980886, 0x2e02982880e00980886, 0x2c82a82880c80a80886, 0x2e82a82880e80a80886, 0x2d02c82880d00c80886, 0x2e02c82880e00c80886, 0x2e82d02880e80d00886, 0x2b02a02900b00a00906, 0x2b82a02900b80a00906, 0x2c02b02900c00b00906, 0x2e02b02900e00b00906, 0x2e02b82900e00b80906, 0x2e82b82900e80b80906, 0x2f02a82980f00a80986, 0x2e02b82980e00b80986, 0x2f02b82980f00b80986, 0x2e02d82980e00d80986, 0x2c82b02a00c80b00a06, 0x2f02b82a00f00b80a06, 0x2d02c82a00d00c80a06, 0x2f02c82a00f00c80a06, 0x2c02b02a80c00b00a86, 0x2c82b02a80c80b00a86, 0x2e82c02a80e80c00a86, 0x2f02c02a80f00c00a86, 0x2f02c82a80f00c80a86, 0x2d82c02b00d80c00b06, 0x2e02c82b00e00c80b06, 0x2e02d82b00e00d80b06, 0x2f82e02b80f80e00b86, 0x2f82f02b80f80f00b86, 0x2f82d82c00f80d80c06, 0x2f82d02c80f80d00c86, 0x2f82e02c80f80e00c86, 0x2f82f02c80f80f00c86, 0x2f82d82d00f80d80d06, 0x2f82e02d80f80e00d86, 0x3983883800980880806, 0x3d03883800d00880806, 0x3d83983800d80980806, 0x3f03983800f00980806, 0x3d03a03800d00a00806, 0x3f03a03800f00a00806, 0x3d83c03800d80c00806, 0x3d83d03800d80d00806, 0x3a83983880a80980886, 0x3e03983880e00980886, 0x3c83a83880c80a80886, 0x3e83a83880e80a80886, 0x3d03c83880d00c80886, 0x3e03c83880e00c80886, 0x3e83d03880e80d00886, 0x3e03b03900e00b00906, 0x3e03b83980e00b80986, 0x3f03b83980f00b80986, 0x3e03d83980e00d80986, 0x3f03b83a00f00b80a06, 0x3d03c83a00d00c80a06, 0x3f03c83a00f00c80a06, 0x3c83b03a80c80b00a86]
private def coreWords_10 : List Nat := [0x3d83c03b00d80c00b06, 0x3e03d83b00e00d80b06, 0x3f83e03b80f80e00b86, 0x3f83e83b80f80e80b86, 0x3f83f03b80f80f00b86, 0x3f83d83c00f80d80c06, 0x3f83f03c00f80f00c06, 0x3f83e03c80f80e00c86, 0x3f83f03c80f80f00c86, 0x3f83d83d00f80d80d06, 0x3f83e83d00f80e80d06, 0x3f83e03d80f80e00d86, 0x1901881801101081006, 0x1981881801181081006, 0x1d01881801501081006, 0x1a01901801201101006, 0x1c01901801401101006, 0x1d81981801581181006, 0x1f01981801701181006, 0x1d01a01801501201006, 0x1f01a01801701201006, 0x1d81c01801581401006, 0x1d81d01801581501006, 0x1e01901881601101086, 0x1e81901881681101086, 0x1a81981881281181086, 0x1e01981881601181086, 0x1c81a81881481281086, 0x1e81a81881681281086, 0x1d01c81881501481086, 0x1e01c81881601481086, 0x1e81d01881681501086, 0x1b01a01901301201106, 0x1b81a01901381201106, 0x1c01b01901401301106, 0x1e01b01901601301106, 0x1e81b81901681381106, 0x1e81c01901681401106, 0x1f01a81981701281186, 0x1f01b81981701381186, 0x1e01d81981601581186, 0x1c81b01a01481301206, 0x1f01b81a01701381206, 0x1d01c81a01501481206, 0x1f01c81a01701481206, 0x1c01b01a81401301286, 0x1c81b01a81481301286, 0x1e81c01a81681401286, 0x1f01c01a81701401286, 0x1f01c81a81701481286, 0x1d81c01b01581401306, 0x1e01c81b01601481306, 0x1e01d81b01601581306, 0x1f81e01d81781601586, 0x2102082001101081006, 0x2182082001181081006, 0x2502082001501081006, 0x2202102001201101006, 0x2582182001581181006, 0x2702182001701181006, 0x2502202001501201006, 0x2702202001701201006, 0x2582402001581401006, 0x2582502001581501006, 0x2602102081601101086, 0x2682102081681101086, 0x2282182081281181086, 0x2602182081601181086, 0x2482282081481281086, 0x2682282081681281086, 0x2502482081501481086, 0x2602482081601481086, 0x2682502081681501086, 0x2302202101301201106, 0x2382202101381201106, 0x2402302101401301106, 0x2602302101601301106, 0x2602382101601381106, 0x2682382101681381106, 0x2682402101681401106, 0x2702282181701281186, 0x2602382181601381186, 0x2702382181701381186, 0x2602582181601581186, 0x2482302201481301206, 0x2702382201701381206, 0x2502482201501481206, 0x2702482201701481206, 0x2402302281401301286, 0x2482302281481301286, 0x2682402281681401286, 0x2702402281701401286, 0x2702482281701481286, 0x2582402301581401306, 0x2602482301601481306, 0x2602582301601581306, 0x3183083001181081006, 0x3503083001501081006, 0x3203103001201101006, 0x3403103001401101006, 0x3583183001581181006, 0x3703183001701181006, 0x3503203001501201006, 0x3703203001701201006, 0x3583403001581401006, 0x3583503001581501006, 0x3603103081601101086, 0x3683103081681101086, 0x3283183081281181086, 0x3603183081601181086, 0x3483283081481281086, 0x3683283081681281086, 0x3503483081501481086, 0x3603483081601481086, 0x3683503081681501086, 0x3303203101301201106, 0x3383203101381201106, 0x3403303101401301106, 0x3603303101601301106, 0x3603383101601381106]
private def coreWords_11 : List Nat := [0x3683383101681381106, 0x3703283181701281186, 0x3603383181601381186, 0x3703383181701381186, 0x3603583181601581186, 0x3483303201481301206, 0x3703383201701381206, 0x3503483201501481206, 0x3703483201701481206, 0x3403303281401301286, 0x3483303281481301286, 0x3683403281681401286, 0x3703483281701481286, 0x3583403301581401306, 0x3603483301601481306, 0x3603583301601581306, 0x3783603381781601386, 0x3783683401781681406, 0x3783603581781601586, 0x3903883801101081006, 0x3983883801181081006, 0x3d03883801501081006, 0x3a03903801201101006, 0x3d83983801581181006, 0x3f03983801701181006, 0x3d03a03801501201006, 0x3f03a03801701201006, 0x3d83c03801581401006, 0x3d83d03801581501006, 0x3e03903881601101086, 0x3a83983881281181086, 0x3e03983881601181086, 0x3c83a83881481281086, 0x3d03c83881501481086, 0x3e03c83881601481086, 0x3e83d03881681501086, 0x3b03a03901301201106, 0x3b83a03901381201106, 0x3c03b03901401301106, 0x3e03b03901601301106, 0x3e03b83901601381106, 0x3f03a83981701281186, 0x3e03b83981601381186, 0x3f03b83981701381186, 0x3e03d83981601581186, 0x3c83b03a01481301206, 0x3c03b03a81401301286, 0x3c83b03a81481301286, 0x3e83c03a81681401286, 0x3f03c83a81701481286, 0x3d83c03b01581401306, 0x3e03c83b01601481306, 0x3e03d83b01601581306, 0x3f83e03b81781601386, 0x3f83d83d01781581506, 0x3f83e83d01781681506, 0x2902882801901881806, 0x2d02882801d01881806, 0x2c02902801c01901806, 0x2f02982801f01981806, 0x2f02a02801f01a01806, 0x2f02c02801f01c01806, 0x2d82d02801d81d01806, 0x2e02902881e01901886, 0x2e82902881e81901886, 0x2a82982881a81981886, 0x2c82a82881c81a81886, 0x2e82a82881e81a81886, 0x2d02c82881d01c81886, 0x2e02c82881e01c81886, 0x2e82d02881e81d01886, 0x2b02a02901b01a01906, 0x2c02b02901c01b01906, 0x2e02b82901e01b81906, 0x2f02b82981f01b81986, 0x2e02d82981e01d81986, 0x2c82b02a01c81b01a06, 0x2d02c82a01d01c81a06, 0x2f02c82a01f01c81a06, 0x2c02b02a81c01b01a86, 0x2c82b02a81c81b01a86, 0x2f02c82a81f01c81a86, 0x2d82c02b01d81c01b06, 0x2e02c82b01e01c81b06, 0x2e02d82b01e01d81b06, 0x2f82e82c01f81e81c06, 0x2f82d02c81f81d01c86, 0x3503083001d01881806, 0x3703183001f01981806, 0x3703203001f01a01806, 0x3683103081e81901886, 0x3483283081c81a81886, 0x3683283081e81a81886, 0x3503483081d01c81886, 0x3303203101b01a01906, 0x3683383101e81b81906, 0x3703483201f01c81a06, 0x3703403281f01c01a86, 0x3783603381f81e01b86, 0x3783583401f81d81c06, 0x3783583501f81d81d06, 0x3783683501f81e81d06, 0x3783603581f81e01d86, 0x3d03883801d01881806, 0x3a03903801a01901806, 0x3e03903881e01901886, 0x3e83903881e81901886, 0x3a83983881a81981886, 0x3c83a83881c81a81886, 0x3d03c83881d01c81886, 0x3b03a03901b01a01906, 0x3b83a03901b81a01906, 0x3e83b83901e81b81906, 0x3e03b83981e01b81986, 0x3f03b83981f01b81986, 0x3c83b03a01c81b01a06, 0x3f83e83b81f81e81b86, 0x3f83e03d81f81e01d86, 0x2902882802102082006, 0x2982882802182082006]
private def coreWords_12 : List Nat := [0x2d02882802502082006, 0x2a02902802202102006, 0x2d82982802582182006, 0x2f02982802702182006, 0x2d02a02802502202006, 0x2f02a02802702202006, 0x2d82c02802582402006, 0x2f02c02802702402006, 0x2d82d02802582502006, 0x2e02902882602102086, 0x2e82902882682102086, 0x2a82982882282182086, 0x2e02982882602182086, 0x2c82a82882482282086, 0x2e82a82882682282086, 0x2d02c82882502482086, 0x2e02c82882602482086, 0x2e82d02882682502086, 0x2b02a02902302202106, 0x2b82a02902382202106, 0x2c02b02902402302106, 0x2e02b02902602302106, 0x2e02b82902602382106, 0x2e82b82902682382106, 0x2e82c02902682402106, 0x2f02a82982702282186, 0x2e02b82982602382186, 0x2f02b82982702382186, 0x2e02d82982602582186, 0x2c82b02a02482302206, 0x2d02c82a02502482206, 0x2f02c82a02702482206, 0x2c02b02a82402302286, 0x2c82b02a82482302286, 0x2e82c02a82682402286, 0x2f02c02a82702402286, 0x2f02c82a82702482286, 0x2d82c02b02582402306, 0x2e02d82b02602582306, 0x2f82e82c02782682406, 0x2f82e02c82782602486, 0x2f82e82d02782682506, 0x3503083002502082006, 0x3203103002202102006, 0x3403103002402102006, 0x3583183002582182006, 0x3703183002702182006, 0x3503203002502202006, 0x3703203002702202006, 0x3583403002582402006, 0x3583503002582502006, 0x3603103082602102086, 0x3683103082682102086, 0x3283183082282182086, 0x3603183082602182086, 0x3483283082482282086, 0x3683283082682282086, 0x3503483082502482086, 0x3603483082602482086, 0x3683503082682502086, 0x3303203102302202106, 0x3383203102382202106, 0x3403303102402302106, 0x3603303102602302106, 0x3603383102602382106, 0x3683383102682382106, 0x3703283182702282186, 0x3703383182702382186, 0x3603583182602582186, 0x3483303202482302206, 0x3703383202702382206, 0x3703483202702482206, 0x3403303282402302286, 0x3483303282482302286, 0x3683403282682402286, 0x3703403282702402286, 0x3703483282702482286, 0x3583403302582402306, 0x3603483302602482306, 0x3603583302602582306, 0x3783503482782502486, 0x3783583502782582506, 0x3983883802182082006, 0x3d03883802502082006, 0x3a03903802202102006, 0x3d83983802582182006, 0x3f03983802702182006, 0x3d03a03802502202006, 0x3d83d03802582502006, 0x3e03903882602102086, 0x3e83903882682102086, 0x3a83983882282182086, 0x3e03983882602182086, 0x3c83a83882482282086, 0x3d03c83882502482086, 0x3e83d03882682502086, 0x3b03a03902302202106, 0x3b83a03902382202106, 0x3c03b03902402302106, 0x3e83c03902682402106, 0x3f03a83982702282186, 0x3e03b83982602382186, 0x3f03b83982702382186, 0x3e03d83982602582186, 0x3c83b03a02482302206, 0x3d03c83a02502482206, 0x3f03c83a02702482206, 0x3c83b03a82482302286, 0x3e83c03a82682402286, 0x3d83c03b02582402306, 0x3e03c83b02602482306, 0x3e03d83b02602582306, 0x3703183002f02982806, 0x3503203002d02a02806, 0x3583403002d82c02806, 0x3583503002d82d02806, 0x3683103082e82902886, 0x3283183082a82982886, 0x3603183082e02982886, 0x3483283082c82a82886]
private def coreWords_13 : List Nat := [0x3683283082e82a82886, 0x3303203102b02a02906, 0x3383203102b82a02906, 0x3603583182e02d82986, 0x3483303202c82b02a06, 0x3703383202f02b82a06, 0x3503483202d02c82a06, 0x3703483202f02c82a06, 0x3403303282c02b02a86, 0x3483303282c82b02a86, 0x3683403282e82c02a86, 0x3703483282f02c82a86, 0x3583403302d82c02b06, 0x3603583302e02d82b06, 0x3783583402f82d82c06, 0x3783603482f82e02c86, 0x3783583502f82d82d06, 0x3783603582f82e02d86, 0x1081000880800080006, 0x1181000980800180006, 0x1501000d00800500006, 0x1581000d80800580006, 0x1701000f00800700006, 0x1181080980880180086, 0x1281080a80880280086, 0x1481080c80880480086, 0x1501080d00880500086, 0x1601080e00880600086, 0x1681080e80880680086, 0x1201100a00900200106, 0x1301100b00900300106, 0x1601100e00900600106, 0x1681100e80900680106, 0x1281180a80980280186, 0x1381180b80980380186, 0x1581180d80980580186, 0x1601180e00980600186, 0x1701180f00980700186, 0x1301200b00a00300206, 0x1381200b80a00380206, 0x1501200d00a00500206, 0x1701200f00a00700206, 0x1301280b00a80300286, 0x1401280c00a80400286, 0x1481280c80a80480286, 0x1681280e80a80680286, 0x1701280f00a80700286, 0x1401300c00b00400306, 0x1481300c80b00480306, 0x1581300d80b00580306, 0x1601300e00b00600306, 0x1601380e00b80600386, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1581400d80c00580406, 0x1681400e80c00680406, 0x1701400f00c00700406, 0x1781400f80c00780406, 0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1581500d80d00580506, 0x1681500e80d00680506, 0x1781500f80d00780506, 0x1601580e00d80600586, 0x1781580f80d80780586, 0x1781600f80e00780606, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x1d01800d00800500006, 0x1d81800d80800580006, 0x1f01800f00800700006, 0x1981880980880180086, 0x1e01880e00880600086, 0x1e81880e80880680086, 0x1b01900b00900300106, 0x1e81900e80900680106, 0x1a81980a80980280186, 0x1b81980b80980380186, 0x1d81980d80980580186, 0x1e01980e00980600186, 0x1f01980f00980700186, 0x1b01a00b00a00300206, 0x1b81a00b80a00380206, 0x1d01a00d00a00500206, 0x1f01a00f00a00700206, 0x1b01a80b00a80300286, 0x1e81a80e80a80680286, 0x1f01a80f00a80700286, 0x1c81b00c80b00480306, 0x1d81b00d80b00580306, 0x1e01b00e00b00600306, 0x1e01b80e00b80600386, 0x1e81b80e80b80680386, 0x1f01b80f00b80700386, 0x1f81b80f80b80780386, 0x1d81c00d80c00580406, 0x1e81c00e80c00680406, 0x1f01c00f00c00700406, 0x1f81c00f80c00780406, 0x1d01c80d00c80500486, 0x1e01c80e00c80600486, 0x1f01c80f00c80700486, 0x1f81c80f80c80780486, 0x1d81d00d80d00580506, 0x1e81d00e80d00680506, 0x1f81d00f80d00780506, 0x1e01d80e00d80600586, 0x1f81d80f80d80780586, 0x1f81e00f80e00780606, 0x1f81e80f80e80780686, 0x1f81f00f80f00780706, 0x2082000880800080006, 0x2182000980800180006, 0x2202000a00800200006, 0x2502000d00800500006, 0x2582000d80800580006, 0x2702000f00800700006]
private def coreWords_14 : List Nat := [0x2182080980880180086, 0x2282080a80880280086, 0x2502080d00880500086, 0x2602080e00880600086, 0x2682080e80880680086, 0x2202100a00900200106, 0x2302100b00900300106, 0x2382100b80900380106, 0x2682100e80900680106, 0x2282180a80980280186, 0x2382180b80980380186, 0x2582180d80980580186, 0x2602180e00980600186, 0x2702180f00980700186, 0x2302200b00a00300206, 0x2382200b80a00380206, 0x2502200d00a00500206, 0x2702200f00a00700206, 0x2302280b00a80300286, 0x2482280c80a80480286, 0x2682280e80a80680286, 0x2702280f00a80700286, 0x2482300c80b00480306, 0x2582300d80b00580306, 0x2602300e00b00600306, 0x2602380e00b80600386, 0x2682380e80b80680386, 0x2702380f00b80700386, 0x2782380f80b80780386, 0x2582400d80c00580406, 0x2682400e80c00680406, 0x2702400f00c00700406, 0x2782400f80c00780406, 0x2502480d00c80500486, 0x2602480e00c80600486, 0x2702480f00c80700486, 0x2782480f80c80780486, 0x2582500d80d00580506, 0x2682500e80d00680506, 0x2782500f80d00780506, 0x2602580e00d80600586, 0x2782580f80d80780586, 0x2782600f80e00780606, 0x2782680f80e80780686, 0x2782700f80f00780706, 0x2882800880800080006, 0x2982800980800180006, 0x2d02800d00800500006, 0x2d82800d80800580006, 0x2f02800f00800700006, 0x2982880980880180086, 0x2d02880d00880500086, 0x2e82880e80880680086, 0x2a02900a00900200106, 0x2b02900b00900300106, 0x2e02900e00900600106, 0x2e82900e80900680106, 0x2a82980a80980280186, 0x2b82980b80980380186, 0x2d82980d80980580186, 0x2e02980e00980600186, 0x2f02980f00980700186, 0x2b82a00b80a00380206, 0x2f02a00f00a00700206, 0x2b02a80b00a80300286, 0x2c82a80c80a80480286, 0x2e82a80e80a80680286, 0x2f02a80f00a80700286, 0x2c02b00c00b00400306, 0x2c82b00c80b00480306, 0x2d82b00d80b00580306, 0x2e02b00e00b00600306, 0x2e82b80e80b80680386, 0x2f02b80f00b80700386, 0x2f82b80f80b80780386, 0x2d82c00d80c00580406, 0x2e82c00e80c00680406, 0x2f02c00f00c00700406, 0x2f82c00f80c00780406, 0x2f02c80f00c80700486, 0x2f82c80f80c80780486, 0x2d82d00d80d00580506, 0x2e82d00e80d00680506, 0x2f82d00f80d00780506, 0x2e02d80e00d80600586, 0x2f82d80f80d80780586, 0x2f82e00f80e00780606, 0x2f82e80f80e80780686, 0x2f82f00f80f00780706, 0x1881801081000080006, 0x1d01801501000500006, 0x1d81801581000580006, 0x1f01801701000700006, 0x1901881101080100086, 0x1981881181080180086, 0x1d01881501080500086, 0x1e01881601080600086, 0x1e81881681080680086, 0x1a01901201100200106, 0x1b01901301100300106, 0x1b81901381100380106, 0x1c01901401100400106, 0x1e01901601100600106, 0x1e81901681100680106, 0x1a81981281180280186, 0x1b81981381180380186, 0x1d81981581180580186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1d01a01501200500206, 0x1f01a01701200700206, 0x1b01a81301280300286, 0x1e81a81681280680286, 0x1f01a81701280700286, 0x1d81b01581300580306, 0x1e01b01601300600306, 0x1e01b81601380600386, 0x1e81b81681380680386, 0x1f01b81701380700386]
private def coreWords_15 : List Nat := [0x1d81c01581400580406, 0x1e81c01681400680406, 0x1f01c01701400700406, 0x1d01c81501480500486, 0x1f01c81701480700486, 0x1d81d01581500580506, 0x1e81d01681500680506, 0x1e01d81601580600586, 0x1f81d81781580780586, 0x1f81e81781680780686, 0x1f81f01781700780706, 0x2102001101000100006, 0x2182001181000180006, 0x2202001201000200006, 0x2502001501000500006, 0x2582001581000580006, 0x2702001701000700006, 0x2102081101080100086, 0x2182081181080180086, 0x2282081281080280086, 0x2502081501080500086, 0x2602081601080600086, 0x2682081681080680086, 0x2202101201100200106, 0x2302101301100300106, 0x2602101601100600106, 0x2682101681100680106, 0x2282181281180280186, 0x2382181381180380186, 0x2582181581180580186, 0x2602181601180600186, 0x2702181701180700186, 0x2302201301200300206, 0x2382201381200380206, 0x2502201501200500206, 0x2702201701200700206, 0x2302281301280300286, 0x2402281401280400286, 0x2482281481280480286, 0x2682281681280680286, 0x2702281701280700286, 0x2402301401300400306, 0x2482301481300480306, 0x2582301581300580306, 0x2602301601300600306, 0x2682381681380680386, 0x2702381701380700386, 0x2582401581400580406, 0x2682401681400680406, 0x2702401701400700406, 0x2702481701480700486, 0x2582501581500580506, 0x2682501681500680506, 0x2602581601580600586, 0x2782581781580780586, 0x3203001201000200006, 0x3403001401000400006, 0x3503001501000500006, 0x3583001581000580006, 0x3703001701000700006, 0x3183081181080180086, 0x3603081601080600086, 0x3683081681080680086, 0x3203101201100200106, 0x3303101301100300106, 0x3383101381100380106, 0x3403101401100400106, 0x3603101601100600106, 0x3683101681100680106, 0x3283181281180280186, 0x3383181381180380186, 0x3583181581180580186, 0x3603181601180600186, 0x3703181701180700186, 0x3303201301200300206, 0x3383201381200380206, 0x3483201481200480206, 0x3503201501200500206, 0x3703201701200700206, 0x3303281301280300286, 0x3683281681280680286, 0x3703281701280700286, 0x3403301401300400306, 0x3483301481300480306, 0x3583301581300580306, 0x3603301601300600306, 0x3603381601380600386, 0x3683381681380680386, 0x3703381701380700386, 0x3783381781380780386, 0x3583401581400580406, 0x3683401681400680406, 0x3783401781400780406, 0x3503481501480500486, 0x3603481601480600486, 0x3703481701480700486, 0x3783481781480780486, 0x3583501581500580506, 0x3683501681500680506, 0x3783501781500780506, 0x3603581601580600586, 0x3783581781580780586, 0x3783601781600780606, 0x3783681781680780686, 0x2a02801a01800200006, 0x2d02801d01800500006, 0x2d82801d81800580006, 0x2f02801f01800700006, 0x2982881981880180086, 0x2d02881d01880500086, 0x2e02881e01880600086, 0x2e82881e81880680086, 0x2b02901b01900300106, 0x2b82981b81980380186, 0x2d82981d81980580186, 0x2e02981e01980600186, 0x2f02981f01980700186, 0x2b82a01b81a00380206, 0x2d02a01d01a00500206, 0x2f02a01f01a00700206]
private def coreWords_16 : List Nat := [0x2e82a81e81a80680286, 0x2f02a81f01a80700286, 0x2d82b01d81b00580306, 0x2e02b01e01b00600306, 0x2e02b81e01b80600386, 0x2e82b81e81b80680386, 0x2f02b81f01b80700386, 0x2f82b81f81b80780386, 0x2f02c01f01c00700406, 0x2f02c81f01c80700486, 0x2e82d01e81d00680506, 0x2f82d01f81d00780506, 0x2e02d81e01d80600586, 0x2f82d81f81d80780586, 0x2f82e01f81e00780606, 0x2f82e81f81e80780686, 0x2f82f01f81f00780706, 0x3703001f01800700006, 0x3183081981880180086, 0x3683081e81880680086, 0x3683101e81900680106, 0x3283181a81980280186, 0x3583181d81980580186, 0x3703181f01980700186, 0x3383201b81a00380206, 0x3703201f01a00700206, 0x3683281e81a80680286, 0x3703281f01a80700286, 0x3583301d81b00580306, 0x3603301e01b00600306, 0x3603381e01b80600386, 0x3683381e81b80680386, 0x3703381f01b80700386, 0x3683401e81c00680406, 0x3703401f01c00700406, 0x3703481f01c80700486, 0x3583501d81d00580506, 0x3683501e81d00680506, 0x3783501f81d00780506, 0x3783581f81d80780586, 0x3783681f81e80780686, 0x3783701f81f00780706, 0x2a02802202000200006, 0x2d82802582000580006, 0x2f02802702000700006, 0x2982882182080180086, 0x2d02882502080500086, 0x2e02882602080600086, 0x2e82882682080680086, 0x2a02902202100200106, 0x2e02902602100600106, 0x2e82902682100680106, 0x2a82982282180280186, 0x2b82982382180380186, 0x2d82982582180580186, 0x2e02982602180600186, 0x2f02982702180700186, 0x2b02a02302200300206, 0x2b82a02382200380206, 0x2d02a02502200500206, 0x2f02a02702200700206, 0x2b02a82302280300286, 0x2e82a82682280680286, 0x2f02a82702280700286, 0x2d82b02582300580306, 0x2e82b82682380680386, 0x2f02b82702380700386, 0x2f82b82782380780386, 0x2d82c02582400580406, 0x2e82c02682400680406, 0x2f02c02702400700406, 0x2f82c02782400780406, 0x2f02c82702480700486, 0x2d82d02582500580506, 0x2e82d02682500680506, 0x2e02d82602580600586, 0x2f82d82782580780586, 0x2f82e02782600780606, 0x2f82e82782680780686, 0x2f82f02782700780706, 0x3703002702000700006, 0x3283082282080280086, 0x3503082502080500086, 0x3603082602080600086, 0x3683082682080680086, 0x3383102382100380106, 0x3603102602100600106, 0x3683102682100680106, 0x3283182282180280186, 0x3383182382180380186, 0x3583182582180580186, 0x3703182702180700186, 0x3383202382200380206, 0x3483202482200480206, 0x3503202502200500206, 0x3703202702200700206, 0x3683282682280680286, 0x3703282702280700286, 0x3583302582300580306, 0x3603302602300600306, 0x3603382602380600386, 0x3683382682380680386, 0x3703382702380700386, 0x3783382782380780386, 0x3583402582400580406, 0x3683402682400680406, 0x3703402702400700406, 0x3783402782400780406, 0x3703482702480700486, 0x3583502582500580506, 0x3683502682500680506, 0x3783502782500780506, 0x3603582602580600586, 0x3783582782580780586, 0x3783682782680780686, 0x3783702782700780706, 0x3203002a02800200006, 0x3603082e02880600086, 0x3683082e82880680086, 0x3383102b82900380106]
private def coreWords_17 : List Nat := [0x3283182a82980280186, 0x3583182d82980580186, 0x3603182e02980600186, 0x3703182f02980700186, 0x3383202b82a00380206, 0x3703202f02a00700206, 0x3683282e82a80680286, 0x3703282f02a80700286, 0x3603382e02b80600386, 0x3683382e82b80680386, 0x3703382f02b80700386, 0x3583402d82c00580406, 0x3703482f02c80700486, 0x3583502d82d00580506, 0x3683502e82d00680506, 0x3783502f82d00780506, 0x3603582e02d80600586, 0x3783582f82d80780586, 0x3783602f82e00780606, 0x3783682f82e80780686, 0x3783702f82f00780706, 0x1a01801201000a00806, 0x1d81801581000d80806, 0x1f01801701000f00806, 0x1981881181080980886, 0x1a81881281080a80886, 0x1c81881481080c80886, 0x1d01881501080d00886, 0x1e81881681080e80886, 0x1a01901201100a00906, 0x1b01901301100b00906, 0x1e01901601100e00906, 0x1a81981281180a80986, 0x1b81981381180b80986, 0x1d81981581180d80986, 0x1e01981601180e00986, 0x1f01981701180f00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1c81a01481200c80a06, 0x1d01a01501200d00a06, 0x1f01a01701200f00a06, 0x1b01a81301280b00a86, 0x1f01a81701280f00a86, 0x1c81b01481300c80b06, 0x1d81b01581300d80b06, 0x1e01b01601300e00b06, 0x1e01b81601380e00b86, 0x1e01c81601480e00c86, 0x1f01c81701480f00c86, 0x1d81d01581500d80d06, 0x1e81d01681500e80d06, 0x1e01d81601580e00d86, 0x2082001081000880806, 0x2182001181000980806, 0x2202001201000a00806, 0x2582001581000d80806, 0x2702001701000f00806, 0x2102081101080900886, 0x2182081181080980886, 0x2282081281080a80886, 0x2482081481080c80886, 0x2502081501080d00886, 0x2602081601080e00886, 0x2682081681080e80886, 0x2202101201100a00906, 0x2302101301100b00906, 0x2382101381100b80906, 0x2602101601100e00906, 0x2682101681100e80906, 0x2282181281180a80986, 0x2382181381180b80986, 0x2582181581180d80986, 0x2602181601180e00986, 0x2702181701180f00986, 0x2302201301200b00a06, 0x2382201381200b80a06, 0x2482201481200c80a06, 0x2502201501200d00a06, 0x2702201701200f00a06, 0x2302281301280b00a86, 0x2402281401280c00a86, 0x2702281701280f00a86, 0x2402301401300c00b06, 0x2482301481300c80b06, 0x2582301581300d80b06, 0x2602301601300e00b06, 0x2602381601380e00b86, 0x2602481601480e00c86, 0x2702481701480f00c86, 0x2582501581500d80d06, 0x2682501681500e80d06, 0x2602581601580e00d86, 0x3883801081000880806, 0x3d83801581000d80806, 0x3e83881681080e80886, 0x3a03901201100a00906, 0x3e03901601100e00906, 0x3b83981381180b80986, 0x3d83981581180d80986, 0x3e03981601180e00986, 0x3b03a01301200b00a06, 0x3d03a01501200d00a06, 0x3e83a81681280e80a86, 0x3c03b01401300c00b06, 0x3d83b01581300d80b06, 0x3e03b01601300e00b06, 0x3e83b81681380e80b86, 0x3f83c81781480f80c86, 0x3d83d01581500d80d06, 0x3e83d01681500e80d06, 0x3f83d81781580f80d86, 0x3f83e01781600f80e06, 0x2a02801a01800a00806, 0x2d02801d01800d00806, 0x2d82801d81800d80806, 0x2a82881a81880a80886, 0x2b02901b01900b00906, 0x2d82981d81980d80986, 0x2e02981e01980e00986]
private def coreWords_18 : List Nat := [0x2f02981f01980f00986, 0x2b02a01b01a00b00a06, 0x2d02a01d01a00d00a06, 0x2f02a01f01a00f00a06, 0x2c82b01c81b00c80b06, 0x2e02b01e01b00e00b06, 0x2f02c81f01c80f00c86, 0x2d82d01d81d00d80d06, 0x3d83801d81800d80806, 0x3a03901a01900a00906, 0x3f03981f01980f00986, 0x3b03a01b01a00b00a06, 0x3f03a01f01a00f00a06, 0x3f03c81f01c80f00c86, 0x3d83d01d81d00d80d06, 0x3f83f01f81f00f80f06, 0x2982802182000980806, 0x2d82802582000d80806, 0x2982882182080980886, 0x2a82882282080a80886, 0x2e82882682080e80886, 0x2a02902202100a00906, 0x2b02902302100b00906, 0x2b82902382100b80906, 0x2b82982382180b80986, 0x2d82982582180d80986, 0x2b02a02302200b00a06, 0x2c82a02482200c80a06, 0x2d02a02502200d00a06, 0x2f02a02702200f00a06, 0x2b02a82302280b00a86, 0x2c82a82482280c80a86, 0x2f02a82702280f00a86, 0x2c02b02402300c00b06, 0x2c82b02482300c80b06, 0x2d82b02582300d80b06, 0x2e02b02602300e00b06, 0x2f02c82702480f00c86, 0x2d82d02582500d80d06, 0x2e02d82602580e00d86, 0x3903802102000900806, 0x3d03802502000d00806, 0x3983882182080980886, 0x3a83882282080a80886, 0x3e03882602080e00886, 0x3e83882682080e80886, 0x3a03902202100a00906, 0x3a83982282180a80986, 0x3b83982382180b80986, 0x3d83982582180d80986, 0x3e03982602180e00986, 0x3f03982702180f00986, 0x3b03a02302200b00a06, 0x3b83a02382200b80a06, 0x3d03a02502200d00a06, 0x3f03a02702200f00a06, 0x3d83b02582300d80b06, 0x3e83b82682380e80b86, 0x3f03c82702480f00c86, 0x3f83c82782480f80c86, 0x3d83d02582500d80d06, 0x3e83d02682500e80d06, 0x3503001d01801501006, 0x3283081a81881281086, 0x3603101e01901601106, 0x3583181d81981581186, 0x3703181f01981701186, 0x3303201b01a01301206, 0x3503201d01a01501206, 0x3583301d81b01581306, 0x3983801981801181006, 0x3983881981881181086, 0x3a03901a01901201106, 0x3a83981a81981281186, 0x3d83981d81981581186, 0x3f03a01f01a01701206, 0x3e83a81e81a81681286, 0x3203002202001201006, 0x3583002582001581006, 0x3183082182081181086, 0x3283082282081281086, 0x3503082502081501086, 0x3603082602081601086, 0x3203102202101201106, 0x3303102302101301106, 0x3583182582181581186, 0x3703182702181701186, 0x3303202302201301206, 0x3383202382201381206, 0x3503202502201501206, 0x3303282302281301286, 0x3403302402301401306, 0x3483302482301481306, 0x3583302582301581306, 0x3603302602301601306, 0x3583402582401581406, 0x3583502582501581506, 0x3883802082001081006, 0x3903882102081101086, 0x3983882182081181086, 0x3a83882282081281086, 0x3e83882682081681086, 0x3a03902202101201106, 0x3a83982282181281186, 0x3b83982382181381186, 0x3d83982582181581186, 0x3e03982602181601186, 0x3f03982702181701186, 0x3b03a02302201301206, 0x3b83a02382201381206, 0x3d03a02502201501206, 0x3f03a02702201701206, 0x3b03a82302281301286, 0x3e83a82682281681286, 0x3c03b02402301401306, 0x3c83b02482301481306, 0x3d83b02582301581306, 0x3e83b82682381681386, 0x3d83d02582501581506, 0x3e83d02682501681506]
private def coreWords_19 : List Nat := [0x3283082a82881a81886, 0x3283082a82882282086, 0x3603082e02882602086, 0x3683082e82882682086, 0x3583182d82982582186, 0x3503202d02a02502206, 0x3303282b02a82302286, 0x3403282c02a82402286, 0x3683282e82a82682286, 0x3583402d82c02582406, 0x3683402e82c02682406, 0x3583502d82d02582506, 0x1801000800004, 0x1881080880084, 0x1901100900104, 0x1981180980184, 0x1a01200a00204, 0x1a81280a80284, 0x1b01300b00304, 0x1b81380b80384, 0x1c81480c80484, 0x1d01500d00504, 0x1d81580d80584, 0x1e01600e00604, 0x1e81680e80684, 0x1f01700f00704, 0x1f81780f80784, 0x2001000800004, 0x2081080880084, 0x2101100900104, 0x2181180980184, 0x2201200a00204, 0x2281280a80284, 0x2301300b00304, 0x2381380b80384, 0x2401400c00404, 0x2481480c80484, 0x2501500d00504, 0x2581580d80584, 0x2601600e00604, 0x2681680e80684, 0x2701700f00704, 0x2781780f80784, 0x2801800800004, 0x2881880880084, 0x2901900900104, 0x2981980980184, 0x2a01a00a00204, 0x2a81a80a80284, 0x2b01b00b00304, 0x2b81b80b80384, 0x2c81c80c80484, 0x2d01d00d00504, 0x2d81d80d80584, 0x2e01e00e00604, 0x2e81e80e80684, 0x2f01f00f00704, 0x2f81f80f80784, 0x2802000800004, 0x2882080880084, 0x2902100900104, 0x2982180980184, 0x2a02200a00204, 0x2a82280a80284, 0x2b02300b00304, 0x2b82380b80384, 0x2c02400c00404, 0x2c82480c80484, 0x2d02500d00504, 0x2d82580d80584, 0x2e02600e00604, 0x2e82680e80684, 0x2f02700f00704, 0x2f82780f80784, 0x3001801000004, 0x3081881080084, 0x3101901100104, 0x3181981180184, 0x3201a01200204, 0x3281a81280284, 0x3301b01300304, 0x3381b81380384, 0x3401c01400404, 0x3481c81480484, 0x3501d01500504, 0x3581d81580584, 0x3601e01600604, 0x3681e81680684, 0x3701f01700704, 0x3002001000004, 0x3082081080084, 0x3102101100104, 0x3182181180184, 0x3202201200204, 0x3282281280284, 0x3302301300304, 0x3382381380384, 0x3402401400404, 0x3482481480484, 0x3502501500504, 0x3582581580584, 0x3602601600604, 0x3682681680684, 0x3702701700704, 0x3782781780784, 0x3002801800004, 0x3082881880084, 0x3102901900104, 0x3182981980184, 0x3202a01a00204, 0x3282a81a80284, 0x3302b01b00304, 0x3382b81b80384, 0x3402c01c00404, 0x3482c81c80484, 0x3502d01d00504, 0x3582d81d80584, 0x3602e01e00604, 0x3682e81e80684, 0x3702f01f00704]
private def coreWords_20 : List Nat := [0x3782f81f80784, 0x3002802000004, 0x3082882080084, 0x3102902100104, 0x3182982180184, 0x3202a02200204, 0x3282a82280284, 0x3302b02300304, 0x3382b82380384, 0x3402c02400404, 0x3502d02500504, 0x3582d82580584, 0x3602e02600604, 0x3682e82680684, 0x3702f02700704, 0x3782f82780784, 0x3801801000804, 0x3881881080884, 0x3901901100904, 0x3981981180984, 0x3a01a01200a04, 0x3a81a81280a84, 0x3b01b01300b04, 0x3b81b81380b84, 0x3c81c81480c84, 0x3d01d01500d04, 0x3d81d81580d84, 0x3e01e01600e04, 0x3e81e81680e84, 0x3f01f01700f04, 0x3802001000804, 0x3882081080884, 0x3902101100904, 0x3982181180984, 0x3a02201200a04, 0x3a82281280a84, 0x3b02301300b04, 0x3b82381380b84, 0x3c82481480c84, 0x3d02501500d04, 0x3d82581580d84, 0x3e02601600e04, 0x3e82681680e84, 0x3f02701700f04, 0x7c07406404c04401400c0048, 0xfc0f40e40cc0c409408c0848, 0x17c17416414c14411410c1048, 0x27c27426424c24421420c2048, 0x2fc2f42e42cc2c429428c2848, 0x78070068060058048040030028018008000c, 0x78070068060058048040030028018010000c, 0x78070068060058050048040030018010000c, 0x78070068060058050040030028020010000c, 0x78070068060058050048040030028018008c, 0x78068060058050040038030028020018010c, 0x78070068060058050048040030028018010c, 0x1fc2782, 0x4002781f83, 0x27c1fc4003, 0x4041f42703, 0x4044082701f04, 0x4042741f44084, 0x40c1ec2683, 0x40c4102681e84, 0x40c26c1ec4104, 0x4141e42603, 0x4144182601e04, 0x4142641e44184, 0x41c1dc2583, 0xfc1782, 0x4f81780f83, 0x17c0fc4f83, 0x4fc0f41703, 0x4fc5001700f04, 0x4fc1740f45004, 0x5040ec1683, 0x5045081680e84, 0x50416c0ec5084, 0x50c0e41603, 0x50c5101600e04, 0x50c1640e45104, 0x5140dc1583, 0xfc1782, 0x17c0fc6f03, 0x6f40f41703, 0x6f46f81700f04, 0x6f41740f46f84, 0x6fc7001680e84, 0x6fc16c0ec7004, 0x7040e41603, 0x7047081600e04, 0x70c0dc1583, 0x7c0602, 0x9e80780603, 0x9ec0740483, 0x9ec9f00700484, 0x9ec07404c9f04, 0x9f406c0583, 0x9f49f80680584, 0x9fca000600104, 0xa04a080580384, 0xa0c0540183, 0xa0ca100500184, 0xa0c05401ca104, 0xa1404c00ca184, 0xa1c0440783, 0xa1ca200780404, 0xa24a280380304, 0xa2ca300680304, 0xa3402c0503, 0xa34a380500284, 0xa3405402ca384, 0xa3c0240283, 0xa3c02c024a404, 0xa4402401ca484, 0xa4ca500400104, 0xa5400c004a584, 0xa5c074004a604, 0xa640fc0e03, 0xa64a680f80e04]
private def coreWords_21 : List Nat := [0xa640fc0e4a684, 0xa6c0f40c83, 0x7c0482, 0xde00780483, 0xde40740783, 0xde4de80780704, 0xdec06c0203, 0xdecdf00680204, 0xdf40640083, 0xdf4df80600084, 0xdf406400cdf84, 0xdfc05c0283, 0xdfce000580284, 0xe040540303, 0xe04e080500304, 0xe0ce100600484, 0xe140440703, 0x7c0702, 0x11d80780703, 0x11dd1e00700404, 0x11e406c0183, 0x11e51e80680184, 0x11ec0640483, 0x11ed1f00600484, 0x11ec06404d1f04, 0x11f405c0203, 0x11f51f80580204, 0x11f405c0251f84, 0x11fc0540383, 0x11fd2000500384, 0x120404c0783, 0x7c0102, 0x15d00780103, 0x15d40740083, 0x15d55d80700084, 0x15d407400d5d84, 0x15dc06c0383, 0x15dd5e00680384, 0x15e40640403, 0x15e55e80600404, 0x15ec05c0303, 0x15ed5f00580304, 0x15ec05c0355f04, 0x15f40540203, 0x15f40540255f84, 0x15fc04c0056004, 0x16056080600404, 0x160d6100680384, 0x16156180580304, 0x161c02c01d6204, 0x16240540256284, 0x162c02c01d6304, 0x16356380780104, 0x163c07400d6404, 0x164404c0056484, 0x164d6500f80904, 0x16540f40883, 0x7c0082, 0x19c80780083, 0x19cc0740603, 0x19cd9d00700604, 0x19cc0740659d04, 0x19d406c0283, 0x19d59d80680284, 0x19dd9e00600004, 0x19dc0640059e04, 0x19e405c0503, 0x19e59e80580504, 0x19e405c0559e84, 0x19ec0540683, 0x19ed9f00680504, 0x19f404c0159f84, 0x19fc04c045a004, 0x1a05a080380184, 0x1a0c0340203, 0x7c0402, 0x1dc00780403, 0x1dc40740003, 0x1dc5dc80700004, 0x1dc4074005dc84, 0x1dcddd00680304, 0x1dd40640783, 0x1dd5dd80780604, 0x1ddc05c0683, 0x1dddde00680584, 0x1de40540283, 0x1de5de80500284, 0x1de405402dde84, 0x1dec04c0703, 0x1dec07404ddf04, 0x1df5df80400104, 0x1dfde000580384, 0x1e05e080380304, 0x1e0c02c025e104, 0x1e1402401de184, 0x1e1c05401de204, 0x1e25e280600104, 0x1e2c04c00de304, 0x1e3400c005e384, 0x1e3c0fc0c03, 0x1e3de400f80c04, 0x1e3c0fc0c5e404, 0x1e440f40803, 0x1e45e480f00804, 0x1e4c0ec0b03, 0x1e4c0ec0b5e504, 0x1e540e40f83, 0x7c0002, 0x21b80780003, 0x21bc0740103, 0x21be1c00700104, 0x21bc0740161c04, 0x21c406c0503, 0x21c61c80680504, 0x21c406c0561c84, 0x21cc0640703, 0x21ce1d00700604, 0x21cc0740661d04, 0x21d61d80580184, 0x21dc0540583]
private def coreWords_22 : List Nat := [0x21de1e00580504, 0x21e404c0403, 0x21e404c0461e84, 0x21ec0440083]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21 ++ coreWords_22
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 203493888 0 ps150 [] 2644 c150_fullinput = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 203493888 0 ps150 [] 2644 c150_fullinput, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x6c2380783003, 0x6c0040783005, 0x6c0780483006, 0x7405c0783015, 0x6c0780403017, 0x6c05c078301f, 0x22406c288078402a, 0x33c0bc2702580f0070058702c, 0x3ec3a4398260258218619f, 0x33430c06c07806005061cc, 0x33c2f41740bc25805861d1, 0x22420c06c270078520c, 0x30c08c06c2402300780600508218, 0x140780600580500400300008245, 0x2241fc1a43265, 0x37427425c0f40bc0b43382380889283, 0x1bc18c2d82c02b05284, 0x2a428c278258078058630a, 0x23c22c058050000536f, 0x2ec2cc0580180005371, 0xdc08c0700380205373, 0x22421c1a406c0541f00787374, 0x25c06c2781d0078050646a, 0x2541d406c278078547d, 0x32c0ac2f82780785533, 0x6c03c0783539, 0x27425c23c1dc1a00700380208560, 0x1041500f80d00b00780500308562, 0x35c0dc2a01a00205565, 0x22c22406c0780605567, 0x32c0ac2e01e00605568, 0x23c2342080500080006569, 0x2bc28c2b0258240230656e, 0x2fc2c423c2d82b0258230218058050020018000d571, 0x1541780f80f00e00780700608578, 0xb406c0d80980780506579, 0x18c06c0241f81b8078657a, 0x35c32c2b82a0058050038020000957d, 0x33c30c1581401305589, 0x2fc29c330320310559b, 0x3c02c02401400c55a9, 0x33c0bc2d825805855b3, 0x13c10c0d80c00b055b6, 0x15417010007004001800075b8, 0x23421c07806805055c2, 0x35c33c32814812810865c7, 0x2541d41700f007055c9, 0x30c08c2d81d805855e0, 0xbc08c2d82c02b055e1, 0x13c1341200500200006612, 0x2f42e42882682502086615, 0x2bc2ac0580500005616, 0x2541d41600e00605617, 0x36c3640700200005618, 0x27426c360358330561b, 0x2dc28c370338320561d, 0x35c33c15c13c108561f, 0x15c10c0700380205620, 0x2bc13c2580d80585622, 0x2242702380780700380187626, 0x30c06c3783380780600507627, 0x1dc18c1f00700380206629, 0x2bc13c0c40bc2d02881301280b09632, 0x1781580d8078058565b, 0x1781700f0078070565e, 0x1340fc0b41700f0098665f, 0x1f41d40e00b0060030666e, 0x2b417c16c1340f80e8078068867e, 0xb40f80e8078068050038769c, 0x2dc28c17c10c06c07866b7, 0x6c05c01407807056c3, 0xb41701501300f00700500308712, 0x3340fc0d40b4170120100078068058050b73e, 0x6c2f02b8078020573f, 0x2dc2bc0c80a80885742, 0xfc4f8275a, 0x16c15c138070038020676d, 0x2341d41b41740f00d00700508770, 0x2341b41680e80685771, 0x2340b8098088080078068050038018a772, 0x26c2240600580185775, 0x22420c2600780600586776, 0x1741540e80b0068060058030877e, 0x2541d41300b00305784, 0x2741f41300b0030578c, 0x17c15c11413807003801877aa, 0x33c2bc15c13c25805867ba, 0x2f42dc0e809008857bb, 0x2ec2e42a007002000067d9, 0x33c2bc13c25820012805800087dc, 0x2741f428808800857e7, 0x20c18c3582d80585809, 0xac06c0f00d80780600207811, 0x1341581000d80780580180008836, 0xfc09c2302202100906838, 0xbc08c0b00580400306849, 0x2dc2741f415c088008686d, 0xec0e40d40f00700400007874, 0x3703380780700380200187884, 0x22c2242380780600386891, 0x2742140d80d005805068a9, 0x9c0940d807805805068af, 0xac0a409406c07858cb, 0x2bc13c32822802858e8, 0x1541700f00b80b009807003088e9, 0x27425c1f408c2d810805800888eb, 0x17c1741340e809806801878ef, 0x2340f00e809807807006805001898f0, 0x2742341f40e80b00680307950, 0x26c234118108100078070050048040a951, 0x7c044298c, 0x1741340f80e80980780680188990, 0x36436830826825022820879a3, 0x2340d40b41681501300f00e80b8098078068050030e9b2, 0x1d41bc27826807806805003889bc, 0xbc08414812810808869bf, 0x4042541f41d449da, 0x27421406c0d809807805079de, 0xdf4df800839e1, 0x40426c1f41ec49ec]
private def patchWords0_1 : List Nat := [0xdecdf002039f7, 0x2782700780700480406a11, 0x22420c2500780580506a43, 0x23c20c3583403305a54, 0x25421c3403303105a55, 0x2542443e03b83982186a56, 0x24c2441f81f00480406a57, 0x1bc1b43503083005a58, 0x22421c2780780680406a59, 0x40c2741f41ec4a5a, 0x36c0ec2b02300305a5b, 0x2f42dc2682102085a5c, 0x27426c2780780600586a5d, 0x36c0ec2b01b00305a5e, 0xec0b42702182005a5f, 0x2f41743582580585a60, 0x2dc2bc2e80680280086a61, 0x2f41742300b00305a62, 0x3340b42081080085a63, 0x12c1240780600585a64, 0x2a429c0780680405a65, 0x2f42dc2a40680280086a66, 0xdc0a40680280085a67, 0x26c25c2142700700480287a68, 0x26c26424c23c0f00806a69, 0x6c01c0780704a6a, 0x2ec2a40600580185a6b, 0x33c0bc2581580585a6c, 0x2bc2840c80b00a85a6d, 0xd40f80b80780700600387a6e, 0x26c1ec2f00f00705a6f, 0xbc0b41501081000886a70, 0xbc08c2d82c02b00b06a71, 0xb40f00b80780700380187a72, 0xbc0ac0580500005a73, 0xc40bc1501481080886a74, 0x13c1501000580500080007a75, 0x2d42bc2a82402302286a76, 0xbc0b40500080005a77, 0x3243603380780600380187a78, 0xd40bc2c02b02a80b06a79, 0x15c11406c1380785a7a, 0x2ac2a40780600585a7b, 0x27425c0e80900885a7c, 0x7406c9f00784a7d, 0x17415c2682102085a7e, 0xa40e00d80780600580187a7f, 0xa40f00b80780700380187a80, 0x27425c1681101085a81, 0x27425c0f40dc0885a82, 0xf40f80d80780600580507a83, 0x6c0f00b80780205a84, 0x6c1701380780205a85, 0x8c2582380b80700580380208a86, 0x3240a406c3580d80780607a87, 0x17c11c2302202105a88, 0x27c13c0bc2582301200d80b0058050020000ca89, 0xdc0bc1481281080886a8a, 0x1ac1a40780600585a8b, 0x33c0bc1a81280285a8c, 0x2bc13c2280a80285a8d, 0x2a428c06c0d80c00b00780508a8e, 0x2bc28c0d80c00b05a8f, 0x2f41742500d00505a90, 0x33c32c0580500005a91, 0x13c12c0580500005a92, 0x28c10c3581d80585a93, 0x33c2f41740bc2500506a94, 0x36c34c33c0580180006a95, 0x28c10c2380b80385a96, 0x2f42dc15c0bc06c1700d8088078050020ba97, 0x17416c1300600580306a98, 0x1741541300e80e00680600580309a99, 0x1741340f00e80b00700680308a9a, 0xd40bc2402302280a86a9b, 0x2fc2ac2d00500200006a9c, 0xf00e80b00700680600580308a9d, 0x2741f41680e80685a9e, 0x2142182000700580180007a9f, 0xbc0842482302280580500008aa0, 0xfc0d40b40141700f0098078068060058050038030eaa1, 0x2340ec09c168118100078068050018000baa2, 0x3340d40b408c0841501081008aa3, 0x2742340e80d00680506aa4, 0x3340b41701500f00700507aa6, 0x3501701500f00700506aa8, 0x2741f43301300305aa9, 0x1541441700f00b80986aaa, 0xb409c0e80780680506aab, 0x2741f43681680685aac, 0xb40f00c00780400006aad, 0x1741300e80b00680600580308aae, 0x1741340980880800780680508aaf, 0xec0f80f00e00780700600580489ab0, 0x3340ec0d40b41681500680508ab1, 0x2742341681500680506ab2, 0x3340fc0ec0d40b40780680508ab4]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x2401400c0e80e00706283, 0x1dc407400ddd006852d9, 0x16c02401400c0e85391, 0x2ec2e00e00980600480300188392, 0x1fc1e41ac0d00a0080078060058940b, 0x1f41680e80e00b8078070058050048040b41c, 0x17415c0fc0dc1681300f00e80d0070068040038028018f420, 0x2bc13c2e81680e80a8068028842f, 0x27417416c0f40e80e00680580509476, 0x2e02900e00b80b0090088747f, 0x16c1700f00e80d807006805884ce, 0x2401400c0604513, 0x37431427426c3603081681501089522, 0x2401400c0e80d85526, 0x2741f42e80e80685527, 0x1541f01700d00c8088070040038028018b528, 0x3702f01680e80700686541, 0x2782701f00f00b80780700400389561, 0x36c36416c1641705570, 0x2741f416c0e80d80680587577, 0xf40ec1700e00780600587581, 0x17c0dc0a42681700f00e8070068048038028c586, 0x17416c0e40dc06400c0e8078058040028018c588, 0x2c02401400c45a9, 0x35c33c14812810855c7, 0x16c0f41700e80e0078070058050048040030028d5ca, 0x37427425c0f43602681601581300e80d0088c5d3, 0x26c17416c0f40dc0e80e0078070058040038028018e5f0, 0x2ec16c1340fc1b01700f00308611, 0x17c12c0ec0e41700780600588613, 0x2741740e400c1680e80d8078070058040038028018e619, 0x26c0e42701f00f00c80b80a0078070040038028018e61a, 0x26c1f41ec0f80d8078058761e, 0x1ec1740ec0e41680d8078070068060058b64b, 0x2ec16c1701500f00700500308676, 0x1ec0f00c80a008007806005801896a9, 0x27417416c0f00e80d007006805096b1, 0x1740f00e80d8070068058770b, 0x1641541700700400286750, 0xdc0bc0f0070048028675e, 0x1740ec0141680f00d8078070060058050040038d766, 0x1fc17c1e81700f00e80a8070068028a782, 0x17c1101000a0090088080779e, 0x1740f41e80e80d00b0070068060058050040038d7a1, 0x26c2642f02a028016015813087a2, 0x36c35c31807006003802801887a3, 0x1ec2701601581300d8078070058048040038c7a4, 0xfc1300f00e80b0078068060058050030018c7a6, 0x7402401400c0e806067cb, 0x15413c17007004002867e4, 0x26425c1dc1743703481f00f0070050048038c7ec, 0x1ec17416c00c0f00e8078070058050048040028d7fe, 0x2ec16c3702f00e00700607800, 0x13c1701280700480400287805, 0x1341041600780600386808, 0x1fc400283c, 0xbc08c0580400305849, 0x27c26c16c0dc2f02701581300e80780700680580500480290850, 0x1741642681e81680d00a0080078060058040028d869, 0x8c0f80e80780400386870, 0x2741f43581580585872, 0x140e8078060058050040038030988d, 0x26c1f41ec0f80e00d86898, 0x2741740f41681300e80e00d8068058050b8a9, 0x2741f41541701581300f00e80b8078058050040030e8ae, 0xe40a40e806804002868b3, 0x1f41ec16015813058b4, 0x27426c0e00d80b058c4, 0x27417416c0f40e80d006805805098f0, 0x2741f41580d8058593a, 0xe40f80e80780500406959, 0x1741541441600e00b8090795a, 0x17415c1680e80900886990, 0x16c15c1700f00c80a0699a, 0x50c0e451039b0, 0xfc0f40b40e8078068060058050030a9b2, 0x1fc2701f00f00a807002879be, 0x27426c2301601581306a99, 0x1dc404c03c00ddd00700687a9a, 0x1e81700f80f00e80a8078070068028aaa3, 0xe80b00980780680500300188aa5, 0x17416c0e40dc00c2680e8078070058050048040028eaa6, 0x16c1041300600480306aa7, 0x1f416c0f80e80d80780680588ab0, 0x16c00c0f00e80e0078070058050048040028cab3, 0x1740b41680f00e80d0078068060050038030cab5, 0x17c1540e41701000f00980808ab6, 0x21c19c2e80e80685ab7, 0x2340b40f00e80d00780680500389ab8, 0x17c16c11c1300b00a00907ab9, 0x16c1241300600580306aba, 0x1501300d00b00500306abb, 0x31c09c1501300b00500307abc, 0x2702181701281201180f00a0060058018babd, 0xf80e80780500400386abe, 0x1700f00e80b0078060058050040038030018cabf, 0x2b42f82e80780680500387ac0, 0x23c2342181181081006ac1, 0x1f41ec0780600585ac2, 0x2ec16c2600e00605ac3, 0x2ec2741f416c0e00606ac4, 0x16c14411c1d01c81881087ac5, 0x1ec1700f00780700600587ac6, 0x27426c1601581305ac7, 0x1f41ec1601580600586ac8, 0x2541d42701f00f00b80700388ac9, 0x26c1ec2701f00f00c80700488aca, 0x27426c0600580305acb, 0x27426c2542301601301107acc, 0x1f41ec1d41601301106acd, 0x16c0140f00e8078070060058050040038bace, 0x26c1ec1600e00605acf, 0x1740e40dc0141681580e8078070058040038028dad0, 0x2f42741741680e80d00680508ad1, 0x27c1f41ec2700780600587ad2, 0x2f426c1ec1740e00606ad3, 0x17c1201100b00a00900807ad4, 0x1f81f00780700480400387ad5, 0x1740f40e40dc1680e80a0078068038028bad6, 0x15413c1c01b01a81306ad7]
private def patchWords1_1 : List Nat := [0x5041741680e80d00680600508ad8, 0xec0dc1701481200f06ad9, 0x2f417416c1540e80d00680508ada, 0x1740f40e41680e80780600500409adb, 0x1541441700700380186adc, 0x1340fc0b41700f05add, 0x2741f43601600605ade, 0x1ec1840e00b00600306adf, 0x26c1ec1580d80585ae0, 0x2441c42701f00f00b80700388ae1, 0xe00d80780600580300187ae2, 0x26c1ec2d80d80585ae3, 0x3740f40e40dc1601580600588ae4, 0x2dc2541d415c1680e80b80680389ae5, 0x26c1ec3b01300b05ae6, 0x36c17c174114318070058038028018aae7, 0x26c1ec2e00e00605ae8, 0xec0e41701201000f06ae9, 0x16c0ec1701600f00d0078060058050030018caea, 0x16c0ec0dc1701601300f0060058030aaeb, 0xec0b41701181000f06aec, 0xec0dc0b40f00780700380280189aed, 0x36c3383180700600380187aee, 0x16c1643703203001706aef, 0x2f42ec2602582305af0, 0x36c0ec1701481301201000f0070048aaf1, 0xec1701481200f00e00d8078060058018baf2, 0x2741f41600e00605af3, 0x2ec2741f416c0d80586af4, 0x16c15c0ec0dc1700f06af5, 0x16c0ec0141e81700f0078070068060058038caf6, 0x2741f416c0ec0dc1e81580e0068060058baf7, 0x26c1ec0f40dc1701580700588af8, 0x2ec16c16414c1340e00c80b08af9, 0x36c2741f40ec1300306afa, 0x17c15c1340c40bc1700700380189afb, 0x15c14c1e81701680d00c8088070068040038018dafc, 0xec0dc1701480f00c80a8078060058aafd, 0x2f4274244174164260258230078068058050030dafe, 0xf80d80780600580500400300189aff, 0x1ec1a40600580185b00, 0x36c0ec0dc09c1d81980580188b01, 0x1ec0ec0dc1701680f0078068060058030018cb02, 0x2f427426c17415c1600580500309b03, 0x23c1bc2681e81681400680408b04, 0x3603301601581481301107b05, 0x2f42741740dc00c1f01680e80b80780700580500480400290b06, 0x36c3603580600580300187b07, 0x1ec17416c0ec0f00d8078070068060058bb08, 0x1f81e80780500400386b09, 0x4041f41580d80585b0a, 0x2f423c1bc1743580586b0b, 0x2ec2cc16c0ec2f01300f00c80a0080ab0d, 0x17c16c11c0b00a00906b0e, 0x27417416c0f40dc0e80e0078070058040038028018eb0f, 0x2741f416c0e80b00680307b10, 0x1ec1e41f00f00a00806b11, 0x2f426c1ec1740d80586b12, 0x2f42741741642681680e0068060050ab13, 0x2f427417415c1680d80587b14, 0x17412c0fc09c1680e80a00888b15, 0x23c1bc2701f00f00a80700288b16, 0x2741f41742581680e00d8068060058050bb17, 0x1ec0ec0e41680f0078068060058030018bb18, 0x26c3703483200f00a0080060058030018bb19, 0x27426c0d80b00580306b1a, 0x26c2640f00a00805b1b, 0x25c1dc2681e81681380680388b1c, 0x17c12c2e80f80e80a80780680289b1d, 0x1fc3703182701f00700187b1e, 0x2541d43602e00605b1f, 0x35c33c17415c13c5b20, 0x16c1641f01a01801706b21, 0x2ec16c2580d80585b22, 0x2f41743581d80585b23, 0x26c1ec0ec1f00f00c80a0080078070048040038db24, 0x2743583500e80e00b0090088058050ab25, 0x16c1641700f00a00806b26, 0x27c26c25c16c2701700e00d8098070048028cb27, 0xe40d40f00700400286b28, 0x1fc2681e80e80a80680287b29, 0x2f41741642681e81680e0068060050ab2a, 0x1fc2701f00f00980700187b2b, 0xdc0bc1481281085b2c, 0x17415c13c0c80a80886b2d, 0x1fc3683282681e80680287b2e, 0x36c36426c1ec2702201f01a08b2f, 0x26c1ec3601600605b30, 0x17c16c11c0dc0cc1300f00a0078070038018cb31, 0x16c1642702202001706b32, 0x17c16c1600e00b00980880600309b33, 0xdc0cc2701f00f00700400380189b34, 0x26c1ec3602e00605b35, 0x26c1ec2702201f01a00f00a00809b36, 0x17c0dc2681700f80e80900880780700680600580380280190b37, 0x1701280700480400280187b38, 0x26c1ec17c0c42701700f80e00d80d00c80880780700580400380280193b39, 0x16c1241700780700600580280189b3a, 0x1ec2702681f00f80d8078070058048ab3b, 0x1701680f00e80700686b3c, 0x2ec16c3602600605b3d, 0x16c1641701200d00a0080070040028ab3e, 0x1e41f01a80d00c80a0070040028018ab3f, 0x26c1ec3581580585b40, 0x37426c1ec1740f40dc1680e80589b41, 0x4f81e80e80a80780680287b42, 0x17c15c1241700700280187b43, 0x1541700e00b80980900700400289b44, 0x27c26c21c2301481301207b45, 0x26c25c2701701481206b46, 0x2ec24c16c15c1f01700f80e80d8078070068058028018fb47, 0x2ec16c2300b00305b48, 0x37435c2682102085b49, 0x2f417416c0fc0f40e80e0090088078068050cb4a, 0x1ec1dc1f01c80d00c80b00a0070038018bb4b, 0x16c1581481300e00d80c80b00a09b4c, 0x17c16c1241700700280187b4e, 0x2dc26c25c2f02700700480380289b4f, 0x1ec3582701f01580780700580489b50, 0x1ec1dc2702681f00f80d00c8078070040038cb51]
private def patchWords1_2 : List Nat := [0x27c2242700700280186b52, 0x1ec17416c0f40dc0e80e0078070068058050048030eb53, 0x2740dc2f01f01580700587b54, 0x2ec26c16c11c2f0270248220130070018bb55, 0x25c2702180700380280187b56, 0x2ec16c2f01580d8098070058038028018bb57, 0x27c1fc2f02982701f00700188b58, 0x35c0dc0ac2681e81280e8068038028ab59, 0x23c1bc2681e80e80a80680288b5a, 0x26c25c1ec16c270158130070058038028018cb5b, 0x26c1ec17c17416c0f40dc2700e80e0070058038028018fb5c, 0xfc0dc0940f00700280187b5d, 0x17c0dc2302201601301281180e00b0098088028018eb5e, 0x17416c0fc0e40e80d8078070058040038028018db5f, 0x25c1dc0dc2681e80e80680380289b60, 0x2dc15c2f01680e80a8070068048028ab61, 0xdc0d40bc0e80680400287b62, 0x1681300e80b00680306b63, 0xf40b40ac1681101080e80d8078058050bb64, 0x26c17416c0e80d80a0078070058040038028018db65, 0x3743603301601581301107b68, 0x26c2342701181081000700380189b6a, 0x1ec1f01a01501301200d00b00a0070038018cb6b, 0x1dc1f01980700380280187b6c, 0x1ec1dc1bc0c80a80886b6d, 0x37435c2682102085b6e, 0x17c0c40bc1501481300b00a08b6f, 0x1dc2681e80e80a80780680380289b70, 0x17c16c0c40bc1581501300d80d00b00a0080cb71, 0x2e81180e80980680186b72, 0x2e82581d81581180e80680580189b74]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1 ++ patchWords1_2
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x2401400c3009, 0x1400c0d8300e, 0xb406c0d8078058050604c, 0x1400c0d831c5, 0x17406402c0141680f00e00d8070068038020c20d, 0x3c02c01400c0780606245, 0xd80b0078068058050038030020018a283, 0xf40ec1601581305391, 0xf42702582202182001e80e8070068060050048038028021039b, 0xd8078068058050038030028020018a3fe, 0x25c23c228148128108640e, 0x17416c0ec0e40140d8078070058040038028c420, 0x16c02401400c4468, 0x2fc2ac0a00900805469, 0x27417416c0f40e80680580508476, 0x35c2741f416c0dc09c3682c81581301201101000f00e00c80b00a00780700680380297479, 0x16c15c06c0140d80700580500209480, 0x2741f41ec0f80d80780587495, 0xf402c1601581300e80e00d8078068058050c50b, 0x6c02c0141680d80700207526, 0x36c3483301601481301207536, 0x1740f40e41680780680507545, 0xec0dc06400c270168158078058040028018c561, 0x1f01b80700380200186562, 0xec0140d8078068058050038030020018b576, 0x7403c00c0784579, 0x1741781680b0078068050030857d, 0xec1781680d8078068058050038030020018c592, 0x17416c0f402c0140d80700680209595, 0x2ec16c0f4270220070060048038028020018c5a6, 0x11ec05c01402045a9, 0x17416c0ec0dc06400c078058040028018b5d4, 0x27425c23c14812810865d9, 0x2741f42e00e006055fa, 0x1340fc0b40f009807806805085fd, 0xec05401400c0700680580380189612, 0x15c0f40ec1680d8078070058040038028018c614, 0x2ec17416c0ec0c80a0080070048961a, 0x1740ec06400c1680f00d8078058040028018c61c, 0x15c1781680f00780700400388621, 0x2741740ec1680f00d8078070058040038028018d632, 0x17415c06c2701680d8070058050020a660, 0x7c1670, 0xfc2702282182000f0098767f, 0x4c03c01400c070060058040028969f, 0x16c1701200d80c0080070048038020a6a3, 0x1ec0f00a007006005802001886ac, 0x2fc29c2a023022021066ad, 0x17415c06c1680f00d8070058050020a6c0, 0x4c03c00ddd007006866c3, 0x26c21c1ec17c230130098030020018a6da, 0x17c15c1140ec1700f00a876e1, 0x1dc51e42740ec0dc06400c168158078068058028018e710, 0xec0b41701680d8078068058050038030020018d729, 0x27c2700f00a00700280200188752, 0xfc0d40ac0f00700380207754, 0x1541601100e00b80b00907755, 0x15c0ec0dc168070068058038020018a75d, 0xf40ec2701680d8078070058050048040038028d765, 0x17415c2701680f00d80a0070058020a766, 0x2340ec0b42700f00780680500389784, 0x17c1641241680680400287788, 0xf40ec5000d8078060058778a, 0x27415c0ec0dc06400c168078058040028018c796, 0x1743582701681101080f0070058038020018c7a3, 0xdc0f009807003802801877a4, 0x17415c0e43601680f00d80a0070060058050020d7dd, 0x6405400c07006805802001887de, 0x2700f00a80a0070058050038028020018b7f4, 0x2740f40ec1680d8078070058040038028018c7f8, 0x1f42701681101080f80d807805897f9, 0x36c17c16c0ec0e40dc160158130090a7fb, 0x23c270228220170148128070020000a7ff, 0xf40ec2701701680d8078070058050040028c803, 0x26c17c15c1142702281707806, 0x2d01700f00d0070050680c, 0xec0dc168070068058050038028020018b80f, 0x26c1ec2701f01701000700008811, 0x1ec1cc1a41f00f0098080782b, 0x36c0ec0dc09c1581180580188832, 0x27417416c0f40e8068058050883d, 0x2f41742600e00605853, 0x17416c0f40ec4854, 0x2701681580f00d80a0070058038020a859, 0x3ec06c2301581300d80b00588860, 0x2d42741f41540e00606869, 0x2742540e00b0090586b, 0x2741f41500d0050587e, 0x21c17c1340ec2300f80b0078030020018b8a9, 0x17c17413415805805000078e9, 0x2741f43602e006058f0, 0x27417c1240ec0dc1681580a8088068058018c98c, 0x1740ec0dc02c270168070068058038020018c9b2, 0x16c0ec06400c1700f00d8078058040028018c9b9, 0x3c00ddd007006800069de, 0x4fc50017039e9, 0x11fd20003839f5, 0x2241a43581580585a23, 0x11ec06400c0700580400207a58, 0x16c15c0700480205a5a, 0x2e82682382280d80d0080068038028aa69, 0x22c2700700580500380200008a86, 0x16c1641700700200006a87, 0x2341b42f80f80785a89, 0x2fc17c2180980185a97, 0xec0dc1681581200680580208a9c, 0x17c16c1342300b0078068050038030aab4, 0x2340b40f00e80780680500380189ab8, 0x17c1340ec0b41705abc, 0x2782701580d80780700580388ac9, 0x2782681e80780400386acd, 0x4fc1740f40e41680e80680508ad0, 0x16c1341700f00980806ae7, 0x15c06c2702281680d8070058038028020018cafc, 0x2f42ec27426c4b0c, 0x1ec1b41701181005b13, 0x17c1701680e80d80b0078068058050030bb17, 0x3340fc0ec0b40780680500388b1c, 0x17c2301681300e80d8098068058030020018cb1e, 0x36c0ec0b41581301200580300209b1f]
private def patchWords2_1 : List Nat := [0x15c1701180700380280187b27, 0x3681681580d80680586b2a, 0x15c15413c1300c00b00a87b3b, 0xf40ec06400c1680d8078058040028018bb3f, 0x2541d42701f00f00c00700408b4d, 0x17c0f40ec1601580d80987b51, 0x36c0ec0b41581481300580480309b66, 0xfc0940f00700280186b67, 0x2ec17416c0ec0e40dc0b0078070040028018cb71, 0x1681580e80d80680586b73, 0x3682e81601581300f00c8070068048ab75, 0xec09c1481301200b06b76, 0xb41501081000f00780700380189b77, 0x2741f43682e80685b79, 0x27c2742140d80980580187b7a, 0x2741f43901100905b7b, 0x26c1ec1300b00305b7c, 0x1d81301201100f80d8098078058018ab7d, 0x2741f41301201100f80d8098078058018bb7e, 0x2dc2f02980700380280187b7f, 0x1f41dc1681101085b81, 0xfc0ec0a40f00700280187b82, 0x2741f42581d80d80d00580508b83, 0x2dc2bc2f00700480286b84, 0xd40bc0f00700400286b85, 0x2f41743681680d80680587b86, 0x21c19c2701f00f00c00700408b87, 0x25c1dc2701f00f00b80700388b88, 0x25c1dc2701f00f00c80700488b8a, 0x1dc1bc1f00700480286b8b, 0x27c2342700f00980800780680509b8d, 0x1f41dc2700780500400387b8f, 0x25c1dc2b80b80385b90, 0x17c15c1141700700480287b91, 0x27c26c1ec17c2582200d8098058018ab93, 0x2e02d80f80e00d80b00980780589b94, 0x27c26c21c2200c80b00a07b95, 0x26c25c2700700480206b96, 0x2742581681500e00d80b00680509b97, 0x27417415c0f45001680e00d80b0078068058050db98, 0x2740f43702681701680e00d8078070058050040028eb99, 0x35c17415c0dc0bc3681680c8068038ab9c, 0xc409c3702702402180700400189b9d, 0x27c24c23c2700f00a0080070040028ab9f, 0x26c1ec0ec2602482301f00f00c80b00a0bba0, 0x36c17c1740ec0dc1580b0090070058038028018dba1, 0x26c25c2700c80b00a0070038028018aba2, 0x17c11c0b00a00905ba3, 0x27406c1580d80700580280208ba4, 0x36c2740ec0dc158078070058038028018bba5, 0x2702380700380200186ba6, 0x26c24c2580d80980806ba7, 0x2702480700480280206ba8, 0x26c24c0ec0cc2580d86ba9, 0x1f01c80700480280206baa, 0x2701680e80700680600480280209bab, 0x24c23c2782700700480387bac, 0x15c13c1700700480286bad, 0x2ec16c2f02702200a00700208bae, 0x2681e80f80e80780680500380289baf, 0x23c0a42681e80e8078068050038028abb0, 0x17416c2702682200e8070068050048038028020dbb1, 0x2241fc16c0fc2f02702681e80e8070068028020dbb2, 0x26c1ec2700700600480280208bb3, 0x2f41742580d80585bb6, 0x27426c0f40d40d85bb8]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x6c2382003, 0x6c0042005, 0x6c0482006, 0x7405c2015, 0x6c0402017, 0x6c05c201f, 0x22406c202a, 0xb406c0d8058050504c, 0x24413406c1380700500087084, 0x5c0341701000e0060000709f, 0x35c32c0380200105167, 0x1400c07006841c5, 0xdc0bc05400c22820805803802091cc, 0xec0dc074068058050038030020018a1cf, 0x2242282080e80a809808871d1, 0xdc07006805805004803802081d5, 0x1740f40dc070068060048038028020018b1e7, 0x5401400c068420c, 0xdc2682482282080a80887218, 0x2fc19c17c0a401c1e80f80e8068020a245, 0x20c1fc18c3251, 0xd80b00680580500380300200189283, 0x7405400d5f006805803872b6, 0xf40dc06805805003803002001892bb, 0xf80e00b806003852c5, 0xf80e80b806803852c6, 0xf80f00b807003852c7, 0xf80d80c005804052c8, 0xf80e80c006804052c9, 0xf80f00c007004052ca, 0xf80d00c805004852cb, 0xf80e00c806004852cc, 0xf80f00c807004852cd, 0xf80d80d005805052ce, 0xf80e80d006805052cf, 0xf80e00d806005852d0, 0x17816013806003852fc, 0x17816813806803852fd, 0x12c06c0d832fe, 0x17815814005804052ff, 0x1781681400680405300, 0x1781501480500485301, 0x1781601480600485302, 0x1781581500580505303, 0x1781681500680505304, 0x1781601580600585305, 0xec0dc0b8070038020630a, 0x1f81e01b8060038532c, 0x1f81e81b8068038532d, 0x1f81f01b8070038532e, 0x1f81d81c0058040532f, 0x1f81e81c00680405330, 0x1f81f01c00700405331, 0x1f81d01c80500485332, 0x1f81e01c80600485333, 0x1f81f01c80700485334, 0x1f81d81d00580505335, 0x1f81e81d00680505336, 0x1f81e01d80600585337, 0x2782602380600385363, 0x2782682380680385364, 0x2782702380700385365, 0x2782582400580405366, 0x2782682400680405367, 0x2782702400700405368, 0x2782502480500485369, 0x278260248060048536a, 0x278270248070048536b, 0x278258250058050536c, 0x278268250068050536d, 0x278260258060058536e, 0x6c03c2374, 0x1e80f80e8068050038030738a, 0xdc1680e8068058050038030020018a392, 0x2f82e02b80600385394, 0x2f82e82b80680385395, 0x2f82f02b80700385396, 0x2f82d82c00580405397, 0x2f82e82c00680405398, 0x2f82f02c00700405399, 0x2f82d02c8050048539a, 0x1ec17c16c1341700f80e80b0068030a39b, 0x2f82f02c8070048539c, 0x2f82d82d0058050539d, 0x2f82e82d0068050539e, 0x2f82e02d8060058539f, 0x26c24c06c25805853a4, 0x15c2282080a808807003802001093b1, 0x25c24c06803801053b8, 0x37836033806003853c5, 0x37836833806803853c6, 0x37837033807003853c7, 0x37835834005804053c8, 0x37836834006804053c9, 0x37837034007004053ca, 0x37835034805004853cb, 0x37836034806004853cc, 0x37837034807004853cd, 0x37835835005805053ce, 0x37836835006805053cf, 0x37836035806005853d0, 0xf40d41601381100b863d5, 0xdc1681300f00e8068050038030020018b3ec, 0xd806805805003803002802001893fe, 0xcc1681080e8088068058038840b, 0xdc0a41681580e80880680580209414, 0x2ec16c2200a0020541c, 0x2fc1fc17c1e80e8088068008841e, 0x17416c0ec0e40140d8070058040038028b420, 0x26c1ec0dc158120058020742f, 0x23406c2580504465, 0x12406c0542280a8058646a, 0x1340dc0e8068058050038030020018a473, 0x35c2741f416c0dc09c3682c81581301201101000f00e00c80b00a00700680380296479, 0x2641e4100080000547d, 0xf40dc1701681580e8070068058947f, 0x2741f41ec0f80d80586495, 0x1741340dc2181680e8068058050038018b496, 0x2ec16c1a00a002054c5, 0x16c0f00e80d807006805874ce]
private def patchWords3_1 : List Nat := [0x28417c16c1040f80e806874df, 0x2541d42681e80e80b806803884e5, 0xf402c1601581300e80e00d8068058050b50b, 0x2f426c1ec1740d40a4084150120100060b516, 0x6c0540d83524, 0x32c0ac2f82784533, 0x70068060058050048040030018010000b539, 0x1740f40e41680680506545, 0xec0dc06400c270168158058040028018b561, 0x2dc15c2280a80285567, 0x3040842681680685571, 0x16c1341e80f00e80a0068050038030020b573, 0xec0140d8068058050038030020018a576, 0x1541780f80f00e00700607578, 0x7403c00c3579, 0x18c06c0241f81b8557a, 0x1741781680b0068050030757d, 0xf40ec1700e00600586581, 0x36c0ec2181180185586, 0x17416c0e40dc06400c0e8058040028018b588, 0xec1781680d8068058050038030020018b592, 0x36c0ec0dc0b415813005803085a6, 0x23421c06805045c2, 0x27c25c2240a809808865ca, 0x2241a01200f804002065d1, 0x17416c0ec0dc06400c058040028018a5d4, 0xa40f80c006805804065d6, 0x7403406035da, 0x22421c06804045ed, 0x26c17416c0f40dc0e80e0070058040038028018d5f0, 0x1340fc0b40f009806805075fd, 0x16c1340f00e80b00a0068058050038030020018d611, 0x15c0f40dc1681080e80880680389612, 0x17c12c0ec0e41700600587613, 0x15c0f40ec1680d8070058040038028018b614, 0x2741740e400c1680e80d8070058040038028018d619, 0x1740ec06400c1680f00d8058040028018b61c, 0x1bc06c1580d8461d, 0x26c1f41ec0f80d8058661e, 0x15c1781680f00700400387621, 0x23c2340500080005624, 0x2242702380700380186626, 0x19e405c2627, 0x2741740ec1680f00d8070058040038028018c632, 0x1ec1740ec0e41680d8070068060058a64b, 0x1781380f80b8038564e, 0x1781400f80c00405652, 0x1781480f80c80485656, 0x1781500f80d00505659, 0x1781580d8058465b, 0x1781600f80e0060565c, 0x1781680e8068465d, 0x1781700f0070465e, 0xdc1580e8068058050038030020018a66c, 0x2702482402282180f00a87670, 0x1f81b80f80b80385679, 0x1f81c00f80c0040567d, 0x2b417c16c1340f80e8068767e, 0x1f81c80f80c80485681, 0x5c0259d80700605682, 0x1f81d00f80d00505684, 0x1f81d80f80d80585686, 0x1f81e00f80e00605687, 0x1f81e80f80e80685688, 0x1f81f00f80f00705689, 0x2ac2a4060058468b, 0xb40f80e8068050038669c, 0x11d8070269f, 0x1ec0f00c80a008006005801886a9, 0x2241a40a40f804056b0, 0x2782480f80c804856b4, 0x5c03c17014812856b7, 0x2782580f80d805856b9, 0x2782600f80e006056ba, 0x2782680f80e806856bb, 0x2782700f80f007056bc, 0x4fc05c17016846ce, 0x1740ec0cc1600e007006005886d1, 0xdc0cc0e806803801066da, 0x2f82c00f80c004056de, 0x2f82c80f80c804856e0, 0x2f82d00f80d005056e3, 0xcc0c408c0f007003802076e4, 0x2f82d80f80d805856e5, 0x2f82e00f80e006056e6, 0x2f82e80f80e806856e7, 0x2f82f00f80f007056e8, 0x5c03c16812810856ec, 0x1dc51e42740ec0dc06400c168158068058028018d710, 0x1f81e81781680685711, 0x70068060058050048040030028018008b714, 0xec0b41701680d8068058050038030020018c729, 0x3340fc0d40b4170120100068058050a73e, 0x6c2f02b8020473f, 0x26c1ec1200a0020575d, 0x3783381781380385761, 0x3783401781400405764, 0xf40ec2701680d8070058050048040038028c765, 0x3783481781480485768, 0x378350178150050576b, 0x378360178160060576e, 0x378368178168068576f, 0x2340b80980880800680500380189772, 0x22420c2600600585776, 0x15e4064024377d, 0x2340ec0b42700f00680500388784, 0x2f82b81f81b80385787, 0xf40ec5000d8060058678a, 0x2f82d01f81d0050578b, 0x2f82d81f81d8058578d, 0x2f82e01f81e0060578e, 0x2f82e81f81e8068578f, 0x2f82f01f81f00705790, 0x27415c0ec0dc06400c168058040028018b796, 0x2641e41280a80285798, 0x21b8000279a, 0x2f82c0278240040579c, 0x17c16c11c170070048020779f, 0x1400c16807006805803801887a3, 0xfc1300f00e80b0068060058050030018b7a6]
private def patchWords3_2 : List Nat := [0x3783581f81d805857a7, 0x3783681f81e806857a8, 0x3783701f81f007057a9, 0x2d429c2d825824023067ab, 0x2f82e027826006057c3, 0x3782f81f837c7, 0x35c0dc20810800857cc, 0x37837027827007057cd, 0x2f82e827826806857ce, 0x2f82f027827007057cf, 0x2e42d407004002857d3, 0x26425407004002857d9, 0x2c0240f80e00d857eb, 0x37835027825005057ef, 0x37835827825805857f1, 0x37836827826806857f2, 0x22420c25005805057f3, 0xec0dc07004802057f4, 0x2740f40ec1680d8070058040038028018b7f8, 0x1f42701681101080f80d805887f9, 0x27c24420c27007003802077fc, 0x17416c0dc03c00c1580f00e8070068058050048d7fd, 0x6c17013802047fe, 0x2641e41200a00205800, 0x16c15c0dc0e80700680380200189801, 0x36c2641e40ec1200206802, 0xf40ec2701701680d8070058050040028b803, 0x3783502f82d00505807, 0x1341041600600385808, 0x3783602f82e0060580a, 0x3783682f82e8068580b, 0x16c15c0ec0dc0f0580f, 0x26c1ec2701f01701480f00c88829, 0x6c0f00b8020482b, 0x1341581000d80580180007836, 0xa40f00b80700380186850, 0x8c0f80e80400385870, 0xdc1681080e80900880680380109873, 0x1dd40642876, 0x26c0f405c2581f01681080e8088040a878, 0x3703380700380200186884, 0x140e8060058050040038030888d, 0x22c2242380600385891, 0x32436033806003801868a9, 0x2741f41541701581300f00e80b8058050040030d8ae, 0x9c0940d805805058af, 0xac0a409406c48cb, 0xcc0f80f007004003868ee, 0x2f01600f00e007006068f2, 0x1f81780f83902, 0x2781780f83912, 0x2f81f80f83921, 0x2f82780f83931, 0x14411c2502482081086939, 0x26c2341181081000700500480409951, 0xe40f80e80500405959, 0x7406c9f03960, 0x3782f8278396f, 0x16c15c0ec0dc498c, 0x70068060058048040030028018008000b991, 0x70068060058048040030028018010000b992, 0xa1c0442993, 0x70068060058050040030028020010000b994, 0x15d00102995, 0x68060058050040038030028020018010b996, 0x70068060058050048040030028018010b997, 0x27827007004003859a3, 0xc40bc25024820859a9, 0x120404c29b2, 0x16c0ec06400c1700f00d8058040028018b9b9, 0xde004829bc, 0x9e806029bd, 0xde4de807039c9, 0xa1ca2004039ca, 0x1dc004029db, 0xde407429dc, 0x1dd5dd806039dd, 0x2a429c06804049ea, 0x1ac1a406005849f6, 0xb40f00b807003801869f8, 0x16356380103a0c, 0x2782700700480405a11, 0x19c80082a12, 0xdc0bc2482282080886a1a, 0xdc2482282080f80700680380209a1c, 0x17c1242282182085a1d, 0xd40f80b80700600386a24, 0x2240a40740f80405a29, 0x27426c2780600585a2a, 0x12c1240600584a43, 0xf40f80d80600580506a44, 0x2d42bc2402302285a58, 0xa40e00d80600580186a59, 0x27c1f41ec2700600586a5d, 0x16c0140f00e8070060058050040038aa64, 0x1740f40e41680e80600500408a65, 0x16c00c0f00e80e0070058050048040028ba6a, 0x17c1241680e80a80886a6d, 0xf80e80500400385a6e, 0xe00d80600580300186a72, 0xdc0f00a00700480380207a76, 0xf80d80600580500400300188a78, 0x1f81f00700480400386a7a, 0x1ec3582701f01580700580488a7b, 0x1700f00e80b0060058050040038030018ba7d, 0x16c0ec0141e81700f0070068060058038ba7f, 0xec0dc0b40f00700380280188a80, 0x1ec0ec0dc1701680f0068060058030018ba83, 0x1f81e80500400385a84, 0xec1701481200f00e00d8060058018aa85, 0x2341b42f80f84a89, 0x26c1ec0ec1f00f00c80a0080070048040038ca8b, 0x1741340980880800680507a8e, 0x2442240fc08c1f8158130120070040038020ca91, 0x37c0fc1a01200205a95, 0x17416c0600580305a98, 0x22417c0f40dc0c40ac2780f80e8070040ba9a, 0xfc0d40b40141700f0098068060058050038030daa1, 0x1ec3582701580700580487aa2, 0x1e81700f80f00e80a80700680289aa3]
private def patchWords3_3 : List Nat := [0xe80b00980680500300187aa5, 0x1f416c0f80e80d80680587aa6, 0xb409c0e80680505aab, 0xb40f00c00400005aad, 0x17c16c11c0dc0cc1300f00a0070038018baaf, 0xec0dc1701480f00c80a80600589ab0, 0x2b42f82e80680500386ab3, 0x17c16c1342300b00680500380309ab4, 0x1740b41680f00e80d0068060050038030bab5, 0x2340b40f00e80680500380188ab8, 0x1f41ec0600584ab9, 0x17416c0dc0a40f00e8070068058050038020018dabd, 0x2f4274244174164260258230068058050030cabe, 0x2f417416c0fc0f40e80e0090088068050babf, 0x1ec17416c0ec0f00d8070068060058aac0, 0x1ec1700f00700600586ac2, 0x4f81e80e80a80680286ac6, 0x2782701580d80700580387ac9, 0x2782681e80400385acd, 0x17c12c2e80f80e80a80680288ace, 0x27417416c0f40dc0e80e0070058040038028018dad2, 0x26c17416c0e80d80a0070058040038028018cad5, 0x1740f40e40dc1680e80a0068038028aad6, 0x17416c0fc0e40e80d8070058040038028018cadb, 0x2ec17416c0ec0e40dc0b0070040028018bae2, 0x1d81301201100f80d80980580189ae4, 0x1240fc0a41180a80886aea, 0x2741f41301201100f80d8098058018aaed, 0xb41501081000f00700380188af2, 0xdc0a42e81581200e80680580209af5, 0x27c2342700f00980800680508af6, 0x1f41dc2700500400386afd, 0xf40ec06400c1680d8058040028018aafe, 0x2e02d80f80e00d80b00980588aff, 0x27417415c0f45001680e00d80b0068058050cb02, 0x2740f43702681701680e00d8070058050040028db06, 0x36c2740ec0dc158070058038028018ab08, 0x17c1701680e80d80b0068058050030ab09, 0x3340fc0ec0b40680500387b0d, 0xa409c0f80680405b0f, 0xc40a42602182080986b15, 0x2682402282081a01200f80d80c0070068040020db17, 0x17416c0600580305b18, 0x23c2682280e80c00a80887b19, 0x2642240a40f80405b1c, 0x4fc0f40ec3b1d, 0x2240a40f80c00405b1f, 0x2fc17c2280a80285b24, 0x6405c02c0f80e80406b31, 0x22417c0c40a40f80e80407b37, 0x16c0dc0a40f00e8070068058050038028020018db39, 0x2fc22417c1a00f80a00400208b3a, 0x26c22417c0f40c405c2782580f80d80d0040cb3e, 0x2fc26c1ec17c2300b00307b3f, 0x17c1342182080980886b42, 0x22417c0f40c42780f80e80a8070040028bb47, 0x26c1ec0c42780f80d80800700489b4a, 0x1f81f00d00c80880700400388b4c, 0x17416c2602582305b4f, 0x7400c2602582300406b50, 0xf40d40e80400380106b53, 0xcc0ac0640f80e80680387b57, 0x1541681100400380106b5c, 0x2f426c1ec1741581200580208b5f, 0x17c15c12c1680680380107b60, 0x26c1ec3c81480c85b64, 0x26c1ec3801000805b65, 0xd40ac0e80680380106b69, 0x26c1ec1180980185b70, 0x4fc16c15c12c1200b80a07b71, 0x16c0fc0f40cc0c409408c0841589b74, 0x37c30c3101301201106b77, 0x17c10c2e80f80e80880680088b78, 0xf402c0140f80d80606b7d, 0x20c18c2f80f84b7e, 0x15c10c1180700380280187b80, 0x20c18c2a00a00205b89, 0x1dc405404c03ddd00700687b8c, 0x27c25422c0380200106b8d, 0x2542382200700380200107b8e, 0x2fc26c1ec17c0a00206b8f, 0x2fc17c3181980185b92, 0x3242fc17c0a41980186b94, 0x3242fc26c1ec17c0a40187b98, 0x4c01c0f80e80c05b99, 0x1fc19c1301201105b9a, 0x19c0a409c01c4b9b]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2 ++ patchWords3_3
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x74100b, 0x11d81014, 0x2243682682181180e80380180109015, 0x6c01c201b, 0x9c0e80b80680380106025, 0x31c26c22409c2282182081680e8020a02b, 0x33c0bc2702580f0058602c, 0x27426c224170020502d, 0x31c09c3681f81e80e8068706a, 0x26c2240440240585072, 0x27426c2240f41701680407079, 0x2ec2bc14413c12c240230228218208a07b, 0x2f02b8038020018507c, 0x31c36833806803801060a8, 0xfc0dc0a41281181086164, 0x17c15c124068028008617e, 0x26c25c2200f00c80a061a4, 0x15c13c11802801800861b2, 0x17817021b5, 0x27426c2241240242181e817081b8, 0x17c12405c02426025821806881ce, 0x26c2240440042782302181e8170118060028018008e1cf, 0xfc0ac120110100520c, 0x1fc1a40280180085220, 0x3242fc19c17c0a401c1f80f80e8068040b245, 0x2541d41280a80285267, 0x25c22c2200b80a00906283, 0x9c04403c0042301300687292, 0xfc06c229c, 0x3240fc0a404c00c3681d01c8188068060040c2a2, 0xf00c008004000052a3, 0xf40ec06005803052b6, 0xa409c1f81e806852bb, 0xf00c00a804002852c0, 0xf00c80a804802852c1, 0xf80f00c004042ca, 0x16c05c03c01c1701200f00a000092d1, 0x16c0f00e80d007005004002082d4, 0x9c2782601e817012006806002092d9, 0x17014010004000052da, 0x17013811803801852ee, 0x17013812003802052f1, 0x17014812004802052f3, 0x17014012804002852f7, 0x17014812804802852f8, 0x2fc17c2080880085317, 0x1d41c41b8060038018631f, 0x1f01b81a00380205323, 0x2fc1fc17c0880085324, 0x1f01c81a00480205325, 0x1f01c01a80400285329, 0x1f81f01c00404331, 0x270218200018000533d, 0x270220200020000533f, 0x2702402000400005341, 0x2702282180280185353, 0x2702382180380185355, 0x2702382200380205358, 0x270248220048020535a, 0x270248228048028535f, 0x2782702380384365, 0x17c11c0fc0f40e80a0090068050008a371, 0x16c0f40dc0d41300e8070068058050040020018000e372, 0x2f02b82980380185387, 0x2f02b82a00380205389, 0x17c124118028018008638a, 0x2f02c02a8040028538f, 0xf42602582301f81e81700688392, 0x2f42ec0600580305393, 0x2f82f02b80384396, 0x37034030004000053a7, 0x1501480f80d00c80a008873b3, 0x37034032804002853c0, 0x24421c2200d00c80a063c2, 0xec0a426025821853c4, 0xf409c09405805053dd, 0x16c1640f00a008053ec, 0x22417c124024260258230218040030a3fe, 0xfc0b41701181000f06403, 0x2fc17c3101900105429, 0xfc0a42282182080986433, 0x17c1681080e80d00a8088040038010a468, 0x12c0fc0ac1204473, 0x23c1580d80700680580380200189480, 0x37436c0600580305492, 0xac0a42602582180986496, 0x26c2240f42301f81700a002084ae, 0x16c12426025821811864b7, 0xf40ec26025823054be, 0x27426c22417c0f40240f805004094e5, 0x2541d41100900105502, 0x22417c0f40dc0d40542602180f80e8088040c510, 0x26c22402c0240185513, 0x22417c0f40dc2780f80e80400289515, 0x4fc0ec0e41700f0551e, 0x3740f42301681300e80680308529, 0x25422c0b8090038010652e, 0x68060058050048040030018010000a539, 0x2f02a01f01a00205543, 0xe140442548, 0x2242702380380185549, 0x68060058050048040030028018008a54a, 0x2f02b82702380385551, 0x2f02c02702400405553, 0x2702201701200205559, 0x2f02c82702480485565, 0x1240fc0a4088456b, 0x2702480f00c80485572, 0x2702281701280285573, 0x3703282702280285576, 0x3702f02703579, 0x370270170357d, 0x2f41743081880085582, 0x35c2f41740fc1f81f0188070008958b, 0x2fc17c2200a0020558c, 0x17c10c2302200b00a0658d, 0x2f423c1bc1740d0050658e, 0x3703002702000005591, 0x1fc1080880084592, 0x3783702782704593]
private def patchWords4_1 : List Nat := [0x370320270220020559b, 0x370318270218018559d, 0x27021817011801855a7, 0x2f82f027827045b0, 0x2f029827021801855c4, 0x2701700f035da, 0x2702280f00a802855e2, 0x26c25c21427004802865e3, 0x1dc18c1f00380205603, 0x2f02a81f01a80285610, 0x39c05404c02401c0d00c80a08611, 0x2141941700f00705618, 0x2f42ec3603583305625, 0x3703281f01a80285626, 0x1f01c00f00c00405629, 0x1fc1200a0020462b, 0x1f01c0170140040563f, 0x1701380f00b8038564d, 0x1701400f00c00405651, 0x1701480f00c80485655, 0x270240170140040565e, 0x1f01c81701480485668, 0x370348170148048566c, 0x270248170148048566e, 0x270238170138038567c, 0x2dc1fc15c0a0020568c, 0x2702000f0080000568f, 0x17415c0e80900885692, 0x3703381701380385697, 0xac0940f8058050569a, 0x1f01b8170138038569f, 0x1f01a817012802856a5, 0x2702400f00c004056af, 0x2f02800f008000056b3, 0x2f028027020000056be, 0x2f02801f018000056c1, 0x2f02c00f00c004056c2, 0x17c11c0fc08c09056ca, 0x1ec19c1301200b00a066cb, 0x2f02a00f00a002056cf, 0x2f02a80f00a802856d3, 0x2f02b80f00b803856d9, 0x2f02700f036dd, 0x2f82f00f80f046e8, 0x1f01700f03702, 0x2f01f00f03707, 0xa40f00b8038018570a, 0x14411c1780d00c85729, 0x17c1240a8098088574e, 0x17c11c0ec1680b80a0090068040028008b772, 0x2fc17c1880880085778, 0xd40c40f80600385779, 0x17c06c0240f009857a7, 0x25421c04003001057cb, 0x2a427415c14c1240ec0dc108070058038020018d7ef, 0x2ec16c1540a41701280f00a8098070068038c7f7, 0x1dc1a416812810857fe, 0x174154168040038010684a, 0x15dc1ec1f81b8070068040038886a, 0x2242682500e80d0088068040887d, 0xfc0a41700f007006805003088ae, 0x2fc17c1800800005913, 0x32426c1ec0a43602400600408949, 0x2e41642400c00405953, 0x3140942a81a80285956, 0x34433c3081d01c81886969, 0x1fc3a01200a04993, 0x5c03c0700680280206994, 0x26c1ec39811809859c1, 0x4041f41ec39ec, 0x15d406c02405803859fc, 0x1ec1dc1701481205a19, 0xfc0941701281180f06a64, 0xec09c1481301200680507a78, 0xdc1681581200680580207a9c, 0x4fc1701200a00700206a9f, 0x2241a41580d80585aa0, 0xb409c0680504aab, 0x16c1340f00980805ae7, 0x1681581200a00680580207aea, 0x27c2242180280180086b07, 0xa409c0680404b0f, 0xec084070068058050040020018008000bb93, 0xd40e80880680280100087b9c, 0x3643243780680405b9e, 0x1c0141f81d01c85ba5, 0x2fc17c1900900105baa, 0x2c426c1ec1443600606bab, 0x6402c0700680105bae, 0x26c1fc1ec19c2700600300108baf, 0x2ec16c3581d80585bb0, 0x3242ec16c0a41d80586bb1, 0x2ec16c3602f00f00700607bb2, 0x2fc2a40a80980880680407bb4, 0x19c1e81c00680400106bb5, 0x5c0140e80a80880700687bb7, 0x2ec16c2700f00705bb9, 0x2ec16c0f00e00700606bba, 0x6401c0140700205bbb, 0x19c1e81b80680380106bbc, 0x1dc406404c03c0700680107bbd, 0x2fc17c1a81900280106bbe, 0x32c3140580504bbf, 0x2ac2942f80580505bc0, 0x15e405c05402401c5bc3, 0x2ac12c1f80f84bc4, 0x2f41741e00e00605bc5, 0x4401cdf00704bc6, 0x2f41742080880085bc7, 0x2241a41180980185bc8, 0x1fc17c1f00f00980700187bc9, 0x22421c1681401100680507bca, 0x17416c04c03c00c0700680588bcb, 0x2241a41080880085bcc, 0x1a418c1f80580405bcd, 0x2242682500680580500087bce, 0x17416c3603583305bcf, 0xb409c0680504bd0, 0xec1601301200f80f00d00b00a0070050020000dbd1, 0x1f81601301100f80f00d00700509bd2]
private def patchWords4_2 : List Nat := [0x2fc17c3182180185bd3, 0x11409c03c1701200f00e80a0018000abd5, 0x16c13406402c0700680207bd6, 0x17c16c10405c03c1706bd7, 0x16c14c03c1701200f00a0058040000abd8, 0xbc03c02c1701680f00707bd9, 0xc40bc0800500080006bda, 0xec04403c02c0f80f00800700089bdb, 0xec02c01c0f80f00d8070068058050040000cbdc, 0x1700f00e0080070060058050008000abdd, 0x3c02c1701680f00800707bde, 0xc41701300f80f00d8070058050018abdf, 0x3583000580500400180007be0, 0x17c1341600e00980886be1, 0x17c16c0f40dc1701300e00b80b00980700680580400200180011be2, 0x17416c0e00c80b00580180008be3, 0x27426c0e00c80b00580180008be4, 0x16c0fc0f40dc0d41300e8070068058050bbe5, 0x16c1340700180005be6, 0x16c1641540641700700400208beb]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0xfc0a41700f0068050030700b, 0x11e00402014, 0x8c270238038402b, 0x26c224170302d, 0x15c1240680280085070, 0x1342702182001705079, 0x24413406c1380500086084, 0x26c22404030a7, 0xf40dc06c0580200186149, 0x2bc26c1ec17413c0e80d80680589176, 0x6c3582580e80900880580200189178, 0x442602582180f80d80d0060058918a, 0x440242602182085195, 0x1ec2f82602582302181a00f80e8068020b19d, 0x15c13c24822820810861a8, 0x1c27827026025806804071b8, 0x1400c06831c5, 0x3a438c0f80d80c051c9, 0x2242282182081a012004002081cf, 0x26c22417c0ec2301f81f00f001891d2, 0xdc06805805004803802071d5, 0xf40dc0b806803802001871e7, 0x2bc26c1ec17415c13c1681400d8068040b1fc, 0xec02c0141680f0068020720d, 0x26c16c1641442701701487235, 0x2240a42602282182080407285, 0x27c26c17c0f40ec2701701601580d80b0068040d288, 0x26c1ec2782700485291, 0xf0098080018000529f, 0xf00a008002000052a1, 0x27426c2042280c80b00a872a2, 0xf00a809802801852b5, 0xf00b809803801852b7, 0xf00b80a003802052ba, 0xf00c80a004802052bc, 0xf80f00b803842c7, 0xf80f00c804842cd, 0x16c0f00e80d005004002072d4, 0x17011810001800052d6, 0x17012010002000052d8, 0x17012811802801852ec, 0x1f01981800180005309, 0xec0dc0b8038020530a, 0x26c2241e80e8060530b, 0x26c2342782180400186318, 0x1f01a8198028018531e, 0x1f01b81980380185320, 0x1f01c81a8048028532a, 0x1f81f01b8038432e, 0x1f81f01c80484334, 0x270240228040028535e, 0x2782702400404368, 0x278270248048436b, 0x16c0f40dc0d41300e8068058050040020018000d372, 0xdc08c0380204373, 0x1bc1ac2d82d0280537b, 0x2f02a82980280185385, 0x2f02c82a0048020538b, 0x17c124028018008538f, 0x2f02c82a80480285390, 0x2f82f02c00404399, 0x2f82f02c8048439c, 0xec0cc0d805801800063a2, 0x15c0f40dc06803802001873a3, 0xf40dc16810806805803801883a5, 0x15c2282080a808803802001083b1, 0x37032831802801853b7, 0x37033831803801853b9, 0x37033832003802053bb, 0x2bc26c13c1680e80d806805883bc, 0x37034832004802053bd, 0x37034832804802853c1, 0x26c16c13c0f40ec2702380f80d80b0040038c3c5, 0x37837033803843c7, 0x37837034004043ca, 0x37837034804843cd, 0x2f417402c0242682600f00d806893ce, 0x1741240fc1680e80d008873de, 0x36c0ec23013003053fe, 0x17416c0ec0e40140d8058040038028a420, 0x17c11c2782181e81200f80680189442, 0xf40f80b80680600386471, 0x35c2741f416c0dc09c3682c81581301201101000f00e00c80b00a00680380295479, 0xf40dc1701681580e8068058847f, 0x23c1580d80680580380200188480, 0x27817824ae, 0x12410c1580f80d80c064b3, 0x17c1742080f80f008800874b4, 0x22c20426806803854b5, 0x16c12426025821854b7, 0x17c13c268208118108100068038028018008c4cd, 0x16c0f00e80d806805864ce, 0x15413c1c01b015813011074d2, 0x26c2340fc2282180f009874da, 0x2f42ec0e00d80b054dd, 0x36c2f41740ec2601e006074e5, 0xf40b40e806805000864eb, 0x30c08c2701704510, 0x22417c0a40f80e80406515, 0x6c02c0141680d80206526, 0x1541f01700d00c8088040038028018a528, 0x3702f01680e80685541, 0x2081d81581080580086558, 0x23c1bc208158108058008755f, 0x27425c23c1dc1a00380207560, 0x1f01b80380200185562, 0x2bc14413c2e81680680400288566, 0x6402c270238038556c, 0x1541780f80f00e00606578, 0xf40dc068058038020018757f, 0x2680e80a80900680500280108583, 0x17c1680e80a80900680280108584, 0x17c17412c2580e80a8090068038028020010c585, 0x35c2f41740fc1f81f0188008858b, 0x17416c0f402c0140d80680208595, 0xbc0f00800500400080007599, 0x26c1ec0ec2602301f01a00f00c80b00a0b59a, 0x11f405d1f8359c, 0x17415426025823006801000885a2, 0x12426025822821820806804085a9]
private def patchWords5_1 : List Nat := [0x15417010004001800065b8, 0x26c174154014270250220218208200108058050038008f5bc, 0x26c1ec1742702402282200e0060020a5c3, 0x17415c16806801000865c8, 0x2541d41700f045c9, 0x2bc17c13c2e816806804002885cc, 0x2f417436026006055cd, 0x4fc27017035d5, 0x26422c21425815815010075d7, 0x26c1200e80a006002065d8, 0x26c23c23411810810065dd, 0x17c13405801800800065e0, 0x308248230220168118108068018008a5e4, 0x17c17416c13c2280a806803802895ea, 0xbc08c02c2302200b00a004003095ef, 0x26c17416c0f40dc0e80e0058040038028018c5f0, 0x30c08c2f027045f9, 0x2f41742582081080580087604, 0x5403c1401301100106612, 0x15c0f40ec1680d8058040038028018a614, 0x2141941700f04618, 0x17415c01c1681500680087619, 0x2ec17416c0ec0c80a0080048861a, 0x27426c2240ec3682300c8761c, 0x15c10c0380204620, 0x15c1781680f00400386621, 0x1701000f0080000562e, 0x2741740ec1680f00d8058040038028018b632, 0x1701180f0098018563d, 0x1701200f00a00205641, 0x1701280f00a80285646, 0x1ec1740ec0e41680d8068060058964b, 0x27c17415c248208168108100068038010b64f, 0x2f426c17c1740d41681400e80a8068040010c650, 0x17415c06c2701680d80580500209660, 0x1f01800f00800005661, 0x1f01980f0098018566b, 0x214194118098018566d, 0x1f01a00f00a0020566f, 0x1f01a80f00a80285672, 0x2ec16c1701500f00500307676, 0x1f01b80f00b80385678, 0x2f42a41740242b02582300d80b0068a67a, 0x39c26c1ec01c1300b0667d, 0x1f01c80f00c80485680, 0x5c0259d80604682, 0x1f81f00f80f04689, 0x2702180f0098018569d, 0x2702200f00a002056a1, 0x16c1701200d80c008004803802096a3, 0x2702380f00b803856ab, 0x1ec0f00a006005802001876ac, 0x27417416c0f00e80d006805086b1, 0x2782700f80f046bc, 0x17415c06c1680f00d805805002096c0, 0x4c03c00ddd006856c3, 0x2f02980f009801856cd, 0x1740ec0cc1600e006005876d1, 0x13c1681181080e80a809808808096db, 0x39c26c1ec01c2201200a076dc, 0x2f02c80f00c804856df, 0xcc0c408c0f003802066e4, 0x1f019817011801856fc, 0x1f01a017012002056ff, 0x1740f00e80d8068058670b, 0x270200170100000570c, 0x17c1741342182082006710, 0x11ed1f00483711, 0xb41701501300f00500307712, 0x2f02c81f01c80485714, 0x16c2781e81a00a00680207717, 0x21cc0642718, 0x3703181701180185727, 0x19cd9d0060372b, 0x21be1c0010372d, 0x21ce1d00603730, 0x3703201701200205736, 0x17c15c1141380380186739, 0x1dec04c273a, 0xde4de8273e, 0x23c258240158140130100773f, 0x3703001701000005743, 0x17c17401c1681500a0068058050020008b744, 0x1641541700400285750, 0x1dc5dc80003751, 0x27c2700f00a00280200187752, 0x2f02b81f01b80385753, 0xfc0d40ac0f00380206754, 0x2f82f01f81f04756, 0x3703281701280285759, 0xdc0bc0f0048028575e, 0x3702f01f03760, 0x3701f01703762, 0xf40ec2701680d8058050048040038028b765, 0x17415c2701680f00d80a00580209766, 0xb40f00b80380185767, 0xd40f80b80600385769, 0x16c15c138038020576d, 0x2341d41b41740f00d00507770, 0x2782700480404773, 0x2f02a02702200205774, 0xf40ec1601300c80906775, 0x370338038020018577a, 0x2f02981f0198018577c, 0x370338270238038577e, 0x3703381f01b8038577f, 0x26c1ec1480c80485781, 0x1fc17c1e81700f00e80a80680289782, 0x3703482f02c80485784, 0x26c2502201501481201007785, 0x2f02a82702280285786, 0x3703402702400405789, 0x17416c14c06c0185790, 0x3783701f81f04791, 0x2f426c1743680d80680587796, 0x3703201f01a00205797, 0x68060058048040030028018008000a799, 0x68060058048040030028018010000a79b, 0x26c2241ec0ec0b41f00f0779c, 0x68060058050048040030028018010a79d]
private def patchWords5_2 : List Nat := [0x17c16c11c170048020679f, 0x15d55d800837a0, 0x1740f41e80e80d00b0068060058050040038c7a1, 0x17c25022020820015010077a3, 0xdc0f009803802801867a4, 0x27c22427002801857a6, 0xdc0cc2701f00f004003801887a9, 0x1fc2701f00f009801867aa, 0xe40d404002847ac, 0x2f41743681e806857ae, 0x1f81f004804003857b8, 0x17416c1f81f01e80f806877ba, 0x1ec3582701f015805804877bc, 0x1fc2701f00f00a802867bf, 0x26c23411810810005004804087c2, 0x23c1bc2701f00f00a802877c6, 0x16c0ec0141e81700f0068060058038a7c8, 0xec0dc0b40f003802801877cd, 0x26425c1dc1743703481f00f0050048038b7cf, 0x2441c42701f00f00b803877d0, 0x2e42d404002847d3, 0x4401c15014812004867d5, 0x26425404002847d9, 0x26c1ec2f00f047db, 0xfc09c1f81e813012011006887dc, 0x27c2241fc1240a008802000887dd, 0x6405400c06805802001877de, 0x13c17012804804002867df, 0x17012804804002801867e1, 0x26c1ec0ec1f00f00c80a0080048040038b7e3, 0x15413c17004002857e4, 0x1ec1dc1f01c80d00c80b00a0038018a7e6, 0x17c16c12417002801867ea, 0x3501701500f005057ec, 0x2a427415c14c1240ec0dc108058038020018c7ef, 0xec0e40d40f004000067f1, 0x15414417003801857f2, 0xec0dc04802047f4, 0x4415014812010805004877f5, 0x2ec16c1540a41701280f00a8098068038b7f7, 0x2740f40ec1680d8058040038028018a7f8, 0x27c24420c27003802067fc, 0x17416c0dc03c00c1580f00e8068058050048c7fd, 0x21c19c16c14c2b02a01f80f80e8068a7ff, 0x16c15c0dc0e80680380200188801, 0xf40ec2701701680d8058050040028a803, 0x1541700e00b80980900400288804, 0xf00e80b00680600580307805, 0x17c16c11c0dc0cc1300f00a0038018a808, 0x2d01700f00d0050580c, 0x26c1ec2701f01701000007811, 0x17c1742181f81e8168068040038018010b813, 0x24420c18c0f80c00406815, 0x36c0ec1701481301201000f0048981c, 0x36c3383180600380186821, 0x1ec17416c0ec0f00d80680600589823, 0x1ec1700f00600585829, 0x26c1ec2701f00f00c80487831, 0xfc09c2302202105838, 0x17c15c1241700280186842, 0x17c15c1340c40bc1700380188847, 0x16c0dc0a40f00e8068058050038028020018c850, 0x17416c0dc0a40f00e8068058050038020018c851, 0xec0f80d8068058050040020018008000b859, 0x17c170138038020018685c, 0x2241a41680e80685863, 0xdc0f00a00480380206868, 0x15dc1ec1f81b8068040038786a, 0x2782701580d80580386874, 0x3dc05c0141a01900a00907879, 0x17416c0fc0e40e80d8058040038028018b87c, 0x3c00ddd00680005882, 0x25c1dc2701f00f00b80387884, 0x1dc1bc1f0048028588d, 0x17c11c1f81f01980f00680400189894, 0x1dc1f01980380280186895, 0x2e81200e80a0068020689c, 0x26c270170120020589f, 0xf402c0141780e8068050040020018000b8a7, 0x16c14c25821820058ae, 0x2ec17416c0ec0e40dc0b0040028018a8b2, 0x17416c14c05801800068c2, 0x1ec1f01a01501301200d00b00a0038018b8c6, 0x17411810005801800800078db, 0xec0f80f0068058050040020018008000b8e8, 0x1740f41681581300d8068058038020018008c8ea, 0xcc0f80f004003858ee, 0x2f01600f00e006058f2, 0x2702480480280205901, 0xdc06c358270158088058020018990b, 0x2740f43702681701680e00d8058050040028c911, 0x3c004248230228591a, 0x3682e81601581300f00c80680489920, 0x17c174134058018008000792a, 0x27406c1580d80580280207930, 0x26c1ec0f40dc1701580587940, 0x36c2740ec0dc158058038028018994f, 0x36c17c1740ec0dc1580b0090058038028018c951, 0xfc0dc0940f0028018695f, 0xfc0940f00280185960, 0x6c1581181000185968, 0x11ec0651f03969, 0xc409c370270240218040018896e, 0x26c25c2700c80b00a0038028018997d, 0x1701680f00e8068598b, 0x640551f00680185991, 0x27417416c0f40dc0e80e0058040038028018c992, 0x5c03c0680280205994, 0x26c2342701181081000380188996, 0xd40bc0f00400285997, 0x27827004003849a3, 0xb41501081000f003801879b9, 0x16c16417002000059bd, 0x17c15c11417004802869be, 0x26c25c27004802059c0, 0x25c1dc2701f00f00c804879c2, 0x26c25c1ec16c270158130058038028018b9c3, 0x25c27021803802801869c4, 0xfc0ec0a40f002801869c5, 0x26c17416c0e80d80a0058040038028018b9c6]
private def patchWords5_3 : List Nat := [0x26c1ec27006004802802079c7, 0x27023803802001859c8, 0x2740dc2f01f015805869c9, 0x2541d42701f00f00c004079ca, 0x27c1fc2f02982701f001879cb, 0x2dc2f029803802801869cc, 0x2dc2bc2f004802859cd, 0x2dc15c2f01680e80a806804802899ce, 0x1e81700f80f00e80a806802889cf, 0x27c24c23c2700f00a008004002899d0, 0x21c19c2701f00f00c004079d1, 0x1ec35827015805804869d2, 0x24c23c27827004803869d3, 0x16c15c04802049d4, 0x15c17011803802801869d5, 0x15c13c17004802859d6, 0x36c0ec22012002059d7, 0x11f51f802039d8, 0x5c01406802049d9, 0x26c1ec0c42780f80d808004889dc, 0x1f81f00d00c808804003879de, 0x2ec26822021804002001879df, 0x15c10c11803802801869e8, 0x5404c03c39eb, 0x14412426021820859ef, 0x2f42ec0f40ec0a459f0, 0x23c20422804803002869f2, 0x2240a42602182080f804079f3, 0x25423822003802001069f8, 0x6402c06801049f9, 0x2ec16c3602f00f006069fa, 0x5c0140e80a808806869fb, 0x2ec16c2700f04a01, 0x3a402401c00c2602282182088a02, 0x3401c00c1f81e80406a03, 0x2ec16c0f00e00605a04, 0x6401c0140204a05, 0x1dc406404c03c0680106a06, 0x4401cdf03a07, 0x1fc17c1f00f00980186a08, 0x4fc1701200a00205a09, 0x17416c04c03c00c0680587a0a, 0xe40d40400284a0b, 0x1f81601301100f80f00d00508a0c, 0x2740ec0dc02c1701681200f00a0068058010ca0d, 0xec04403c02c0f80f00800088a0e, 0xec02c01c0f80f00d8068058050040000ba0f, 0x1700f00e00800600580500080009a10, 0x3c02c1701680f00806a11, 0xc41701300f80f00d80580500189a13, 0xec084068058050040020018008000aa14, 0x17c16c0f40dc1701300e00b80b00980680580400200180010a15, 0x16c0fc0f40dc0d41300e8068058050aa1b, 0x16c1340180004a1c, 0x16c1641540641700400207a1e, 0x16c13406402c0680206a1f, 0x2741f417c16c0fc2602281f81e80f00e00a0068060028fa20, 0x17c2602482302081601487a21, 0x3a406402401c2602582282182089a22, 0x23c2682280400280086a24, 0x12c0fc0ac3a25, 0x3c0341d01881805a26, 0x3c03401e1c80680106a27, 0x24423c2480d00c80886a29, 0x1741542602302105a2f, 0x27426c2240ec0e00d86a30, 0x3642740e41701500f00507a31, 0x1040ec0dc1701200f00a00288a32, 0xc2582202100d80a00900688a33, 0xdc0941f01a80285a34, 0x17c15c1240e80880680087a35, 0x22c2142580580505a36, 0x27c214124390168128090068050028008ba37, 0xdc0cc0f80680385a38, 0xd40b40380184a39, 0x1dd5dd82a3a, 0x2742340680500085a3b, 0x2340680600500400180080008a3c, 0x35c0dc2e82680685a3d, 0x26c1ec1740dc04c03c260258230150118098ca3e, 0x35c2f41740dc2e81e80687a3f]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1 ++ patchWords5_2 ++ patchWords5_3
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x4c03c2004, 0x1781502009, 0x1701180f80f00185015, 0x23406404c0084026, 0x23c23421c0400385028, 0x6c0541781601585066, 0x15c0dc1780f00200186067, 0xdc0a406c1581200580380200189069, 0xe40dc1781680680600280180089073, 0x16c0ec0dc1780f00680600200189078, 0xdc1781200f00e80580380200189081, 0x27c2281301281080b00a80888084, 0x1fc15c0ec0dc0bc2201080f0058038020018000d08b, 0x25421c1700f040d1, 0xdc0bc1701481280f0612c, 0x3240e40bc0b40a4358178158060038018b148, 0x23c1bc278268040038614f, 0x2202102001f01a81700280180089150, 0x1fc16c0ec0e42680680200188178, 0x16c0e40d41780680200180108180, 0x36c0ec05403c3481780d8058030028018b186, 0x12c0ec0e41700f0518f, 0x1540bc0b403c01c1780e87190, 0x1701180f00184194, 0x1fc28808800841a6, 0x15c13c24822820851a8, 0x2ec1fc16c1240f402c0041501281181000f80e80b006801901a9, 0x2341600e006806005004000800091b8, 0xfc0ec0b41701181080f009881bb, 0xdc03c17816841bf, 0xf80b806806003851c3, 0x6405400c0680200186212, 0x17416c05401c1301200f80e8030020a245, 0x21c1fc19c325f, 0x2741f41080880085287, 0x1340d40b40341701180f00e8098050a293, 0x16c12c1701180e8018629a, 0x234208058040038028018008829b, 0x6404c21804002801800872a2, 0x23427024004000052a7, 0x2741f411009001052d9, 0x234204250068050530c, 0x27423403c02c0e0060058050030010000b30d, 0x31c09c2201200205318, 0x16c1241180600580186322, 0xec0e4250200060058050040030000a32b, 0x1ec16c1341701180e8068018832c, 0x274214278058050532f, 0x37436c2682102081601581308340, 0x1741341e81880680086362, 0x31c09c2101100105368, 0x22417c114218118058028018836c, 0x17c12c2202102001206372, 0x23421c2380680385375, 0x1740e42702080e80880680500089376, 0x27c1fc1280a80285380, 0x19c1301201100f80e80b00a00689386, 0xdc0ac08c0f8038538a, 0x22c06c21805801853a0, 0x4142741f41e443a6, 0x2541601180e009804003002801093a7, 0x2f417418808800853a8, 0x17416c0640e80d00b0058040028018a3b2, 0x36834004002801053b6, 0x36c34832804803002863be, 0x1fc1a01301201000b00a008083c3, 0x25421c22013012011063c8, 0x16c05403c1780600186401, 0xbc0ac1f81d81d00f86409, 0x2ec2e42502202000400287410, 0x1fc3202a0020443a, 0x9c06405c04c1701100f80f00e8068038018c44d, 0x9c03c0041700f80f0068745a, 0x6c054218058018546a, 0x16c09c1700f00d80a0068058846d, 0xdc1701681580e8068058747f, 0x4fc0ec09c02c1700f00d80b00a0068a48e, 0x39c05402401c3800d00a0080849d, 0x1fc31811801844a8, 0xfc0ac2202102000a064ae, 0x3c03415010810005064b6, 0x39c3b039024023022021013012094c3, 0x27c21c13012011054cd, 0x5041701680f006854e3, 0x17415c1680e00b0090068050008950b, 0x32c0ac2f81f84533, 0xf403c01c1780e85550, 0x3301781300304552, 0x24423c0d00c8088555d, 0x21c16c11c230220110655f, 0x30c2f417408c258058656a, 0xc00a8068058040028656d, 0x31c0ec0c409c0a8068058040028956f, 0x2741f40f40dc1701201100e80689570, 0x2ec1fc16c0a00205574, 0x12411c1680404575, 0x21c2781701180e8068018757b, 0x17416c0c80b00a0060058018857e, 0x21c16c11c0341100e80b80408588, 0x22c17c11c27023004003802801895a0, 0x3203103001700f00a802875a1, 0xb405c2201700f00e80d0068050030a5b4, 0x1743680f00e006806065b7, 0x2f41740f40ec1e818806800885b8, 0x17c12c32031030012065bc, 0x9c0f80e806805004065c0, 0x16c15c13c0dc0bc55c9, 0x2e81580e80d806805865cb, 0x2142700f80f009801865d6, 0x27c21c17c11c45e6, 0x2782681700f006805065f0, 0x1fc17c1e81201100e80a80680289602, 0x2f41742582080580086604, 0x1701100f00900105608, 0xbc0ac0a4158150100660b, 0x1f42780f80e8068560e, 0xf40bc0b4150108100663d, 0x22c270240040000565e, 0x6402c01c068020565f, 0x27c22c1581501000380200108679]
private def patchWords6_1 : List Nat := [0x1740ec2f02700680580500088685, 0x1ec1f0170120118020018768e, 0x27c0a41701301200f80e80d0088040030020c69a, 0x1ec17c16c1341f01000f80e8068030a6c3, 0xdc03401c00c0f80e806076c5, 0x6405c05406801856cc, 0x1fc17c1240dc0a401c1300f802096eb, 0x1fc1300b003046fd, 0x3740f42682582500680580508709, 0x3242ec2741f416c0a42600608716, 0xfc0b42182082005717, 0xe43781781681600680607721, 0x17c11c09c2782682402302101e8068a724, 0xf40dc0e80680100086738, 0xbc08c258240230573a, 0x2f417416c1140e80900680108740, 0x1780f00e80900680106741, 0x27c22c17c12c2001206749, 0x2342241fc1301200f80b0040874a, 0x2341fc12c0ec02401c220178130120a74f, 0x5c03c068020475c, 0x1743681680f00d80680587764, 0xec178168130068030028010008976b, 0x36c1fc0ec118018576e, 0xc40bc2682502080e86776, 0xf401c1780e80b85777, 0x36c1fc0ec120020577b, 0x36c3343603481601181080488787, 0x5c0240e80a8088068678b, 0x1fc2700f00a8028578d, 0x31017811001047a5, 0x1fc39811809847c5, 0x17415c13c16806802800877c8, 0x27417416c2681f00e8068058050983d, 0x16c0f40ec060058592a, 0xec0b40680500180006a3f, 0x36c0ec2f01f04a42, 0x27416c0ec2301700b0068060058030000ba45, 0x36c2f41740ec2580586a4b, 0x1742682581f01680680587a4c, 0x2741742682581f00680587a4d, 0x1f417416c2582501e0188068058050008ba52, 0x36c0ec2581580585a53, 0x2741f41742582501e0188068058050008ba54, 0x2741f415c0ec0c40a42580580089a68, 0x21417c2080f80980880180088a6a, 0xf409c2302202100680580500409a6f, 0x2ec16c2180980185a7a, 0x2642702082000500400080008a7b, 0x16c11c2482302201306a7f]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1541701680d80c80b0058040038030a001, 0x1781009, 0x3c0182014, 0x1ac1940f80d80585066, 0x17403c0f00e80d80206067, 0xec03c060306a, 0x1ec1b40f0098080506f, 0xec03c0003073, 0x31c3140500484078, 0x3141fc0941180185081, 0x2741341681100f80d80b0068058030010b082, 0x1fc1ec2702180480280187085, 0x1c1681201180e80a0098040808a, 0xec03c1f830a0, 0xf40ec06005840b0, 0x2741f429009001050bc, 0x21c1ec19c09c1680b00a006880bd, 0x1cc19c1f806804050bf, 0x36c1fc0ec13003050c0, 0xec03c0f030d7, 0xf40b406805000850f4, 0x2602381601381201180b80a0068040a10f, 0x11c1000f00c80480286113, 0x39c03402401c0142302202108114, 0x25421c19c03c1f8050613a, 0x27c2701f01100f80d8090058048028010b147, 0x1fc1180980184148, 0x1740ec03c1684153, 0x37c30c2302201301206158, 0x1c403c1f81f01701381180408179, 0x2601f00f00e0060517b, 0xec03c1681584180, 0x27403c0042482280280087184, 0x27c2701701300b00300087185, 0x16c15c0f00c80a05186, 0x3740f42701f01100f80d8058048040028010c190, 0x17415c0680100085196, 0x2fc2741f40b003051a2, 0x16810806802801000861b5, 0x3740f40b416813006803071bf, 0x2fc27c1341180b003061ca, 0x2a416c1240f80e80a808806881cc, 0x27c26824006804002801071ce, 0x27c2000f80a808002800071e3, 0x3740f40ec09416811006801081e5, 0x31409422812802851fb, 0xec1701681300f0068030720b, 0x2041fc184320e, 0x3701680e80d80680586219, 0x15c1540f40b41680d80c8058040038a21e, 0x2541f42780680505220, 0x26c1441242602081481087221, 0xf40ec1701681580d80680588224, 0x12c220210200422d, 0x1401300400300280106230, 0xec03c1681500085233, 0x27c22c0a0090080523a, 0x26c2340f00980805244, 0x274174164268230228220130120068050028c247, 0x2ec17416c11c0f00b8098080048030028b254, 0x2140ec0dc0ac2301681301280f0068058030028d25a, 0x1701300f00b0030526c, 0x6c0500103271, 0x16c1041300480300286274, 0x4fc16403c1700f00c80a0058040000a276, 0x36c0ec1701481201000f00488280, 0x3a406402401c3b80e00b80988281, 0x1a41b8190068060038010728a, 0x2f42b42f80680505290, 0x1fc1e81681180680186292, 0x15c1140480284295, 0x1fc1e818806802801000872a0, 0x25c22426806802800862a4, 0x1fc2a00a002042a5, 0x3701701300b003052a9, 0x2fc2300b003042ab, 0x16c24823022006005801800082d2, 0x2a41fc12431801852d7, 0x2341681501181081000f00b8098068050b2e7, 0x2f41740ec2600d806806005882fa, 0x1f41941f806806005805072fc, 0x22c21405805042fd, 0x1fc2681e816812806802872ff, 0x5c03c0600004300, 0x1a81880680480280180087301, 0x31c09c2681680685302, 0xec09c2482302200b06304, 0x31c09c2f81f84305, 0x2682181681180680186306, 0x27426c2180600580186307, 0x1640fc0ac05c1700f06308, 0xf40ec1f81e00605311, 0x27c22c12c1204312, 0x23420403c0500400086314, 0xec0840f00480285315, 0x16c124060058018531b, 0x11c0ec09c0d80b00580507321, 0x1181000580180080006322, 0x21c19c3681680685326, 0x21c16c11c2302205327, 0x21c19c1680e80685339, 0xec0a4060058018533c, 0xec0cc0580180005361, 0x27c22c0d00a005003802001084b0]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x3c1000, 0x2740ec0341300f00686002, 0x27410c2301581300d80b00a0068028008b004, 0x2740ec0342580f00d8068700a, 0x2741740fc0ec0dc05c0141681300f00b0068008d00c, 0x2741f41581300d80b0068010008900d, 0x27425c1680680280106014, 0x24420c034268168150118068020010a015, 0x27425c0680100085021, 0x27425c23c2680680280087022, 0x10c0fc0ec0dc1681301100f00b0068028010c024, 0x27425c1681080685027, 0x23421c0680404028, 0x2741742301300d80b00680100089067, 0x2742240ec3682301680c8068806a, 0x2ec23416c14c0342f02582000f00c80a0068058d070, 0x11c0fc0ac0b04073, 0x2f426c1ec1743580586078, 0x1340ec0cc1700f05081, 0x16c1341700f80e80b00680308082, 0x3a426c1ec024118098608a, 0x15e405c024268240228160138118068a09f, 0x12416806802800850a0, 0x16c0dc05c0141700f00c806880ac, 0xb42502082000f008001870ca, 0x2742141581500d80d060d7, 0x27424415c0ec0bc0342682301681301101080f80d80c00b00a006806002001150eb, 0x2742340e80d0088510f, 0x27416c0ec0b405c0141700f00689113, 0x2741080f80f00880086114, 0x2740ec0dc2581701680f00680589118, 0x2741f40ec0bc05c2682301681581301200f80d80b00680110120, 0x2742341681501085121, 0x2740f408c2f01300300087122, 0x21c17416411410c1040b405c0342582482302201681581300d80692126, 0x1340ec0b40f0412f, 0x27416c0ec05c0141700f80f00d80b0068b130, 0x15e41740e405c034024250160108010008b13a, 0x2f417415c1342582300d80b0813e, 0x27426c2240ec04c2301180c88141, 0x2ec17416c10c0342682582502301300f00c80b00a0068059014b, 0x2742341f410c0341681300d80b0068010008c14f, 0x3a43e03d83981181081000f80e00d80b0b153, 0x17415c1680c80a80880680108154, 0x2642240a4258098068058040815e, 0xb408c0f03165, 0x2743881080f80f00886179, 0x4c0342001601581301201000f00c80b00a80a0080020f17f, 0x12c1300b00a00905180, 0x36c0f40ec0a41701481201000489183, 0x2342042680684184, 0x25c16c0fc05c0142682302102081581080d8080068e186, 0xdc05c0440240f00986189, 0x5c024168108068010618e, 0x2742341f40ec0442581601481300e00d80b0098068e18f, 0x3b42340342682502081681080689190, 0x27425c1740ec0dc2682001681580f0068058c192, 0x17413c10c2080880086197, 0x1f41e81881681501101087199, 0x36c26c17415c1340ec05c260208168068008c19b, 0x27c22426816812810861a0, 0x22416c0ec0e42582502001581301200d80b0c1a1, 0x2742442602581581500d80d0060010a1ab, 0x36c27417415c0ec0dc1680f0088068058b1ac, 0x35c15c36830816811010806881ad, 0x27416c0fc05c2502001b01701581300f00e00d80b006802001111b3, 0x2741f438810808851b8, 0x16c0ec0dc0b41700f061bb, 0x16c1040dc0bc10851bd, 0x3b416c164034388208200170108020a1c6, 0x2dc25c2e828826821020806881d0, 0x2240bc08c2582300e00d80b081d3, 0x27422417416c2582301301200d80d0020010c1d7, 0x27417416c10c0b42301300f00d80a0080068020010e1de, 0x27417416c0ec0dc0b405c0142301300f0068c1df, 0x16c10417004802851f4, 0x1741140341200d00a009802081f7, 0x22417416c25823014013071ff, 0x28c16c10c0ec1700f00d8068020010008b200, 0x2ec04c04400c2f00f00a0098820d, 0x6402c01c0684211, 0x2442240c40a40985214, 0x2742341340680405215, 0x27426c16c1340ec2582300f00d8921a, 0x2741f42302101d81601581300e00d8098b221, 0x27420c13405c2582301700f00c80b0068050008d223, 0x35c2741f40dc1080086233, 0x2f42e82882682502102087238, 0x3b423415c10c0342e82682582502080d8098068058e239, 0x27425c2341f4160158130058050923b, 0x8c0f80f00404247, 0x27425416c1340ec2582300f00d8924c]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1541701680d80c80b00580400309000, 0x2740d80b00684001, 0x2740f00683002, 0x2741741300d80685004, 0x26c2240ec2301f81f00f00188009, 0x2741f40b4160158130068008800a, 0x2ec16c1340f405c0e80b0068018900b, 0x23c17416c10c0242682582301180b00a0028008d00c, 0x23422c0242602582081701200f80e00d8018008d00d, 0x2740b405c0242682101701300689014, 0x1f41dc1680680280106015, 0x1340f405c2682100e80b00680209021, 0x2741581300d80685022, 0x5401c2682302100e80d0088068020010b023, 0x9c0e80b80680105025, 0x24423c2680e80d00886027, 0x8c270238302b, 0x2ec16c2582302200d80b00a08043, 0x12c1042068, 0xdc0a406c1581200580200188069, 0x26c1ec0dc08c0340242302201180f00e80b0068010e06a, 0x134104206b, 0x1f41ec1e00e00d80b06070, 0x12410c2071, 0x13410c2074, 0x11c114207a, 0x2f41742e8268208168068008807b, 0x2f02b8020018407c, 0x12c114207d, 0xa409c01c0f00c80686081, 0x12411c2083, 0x13411c2086, 0x1fc15c0ec0dc0bc2201080f0058020018000c08b, 0x12c124208c, 0x2741f42681e80e8088068008809f, 0x3402401c0f80e850a4, 0x16c05c0340241701180f80e880a5, 0x31c36833806801050a8, 0x30c37032023022013012070ab, 0x1741541580e00d80b060ac, 0x5402401c2582301681080d80b0068a0b9, 0x3740f40ec0142f0268208170068020a0bc, 0xfc05c0141681080f00c806800890bd, 0x1ac1a40f80e00d850c2, 0x3740f420810800850c3, 0x27c21c17425013012005002080ca, 0x3740f43682682080f8068028010008a0cc, 0x16c15c04401c40d1, 0x11fd20020eb, 0x2702382200204110, 0x1e81b80e80b80685111, 0x3783683380684112, 0x1481300c80b00a80a06113, 0xf80e80b80684118, 0x31c1fc0a409c120020611a, 0x2e82b8268238068511c, 0x134218208200411e, 0x2e82b80e80b8068511f, 0x2e82b82900680105120, 0x2782682380684121, 0x1f81e81b80684122, 0x27c224268068028008612c, 0x1f01b81a00204130, 0x1241681500e80880680107138, 0x224270238018413b, 0x2b82380b83141, 0x26c05401c230130120020714b, 0x2f82e82b8068414c, 0x2f02b8270238414f, 0x2b82982382180185150, 0x2f82f02b83152, 0x2f82e02b80604158, 0x2fc2a4124315d, 0x2ec16c11c0a4230068040018815e, 0x35c32c0200104167, 0x2602382100600105173, 0x260238218060018517b, 0x15c124068028008517e, 0x2702382180184181, 0x2782702383183, 0xac0a40840f04186, 0x26c21c2300c80b00a06187, 0xdc0ac0e80680105189, 0x1e81b8190068010518a, 0x170138118018418f, 0x1701381200204190, 0x2702381701384191, 0x3703381701384192, 0x1f01b81701384198, 0xfc4f82199, 0xfc6f0219b, 0xa40f00b801841a2, 0x2702380f00b841ab, 0x1f01b80f00b841ac, 0x11c23022021041ad, 0x2fc28c10c31b3, 0x2fc2ac12c31b8, 0x2682380e80b806851bb, 0xe80b809006801051bc, 0xf80b806806041c3, 0x36033831006001051c6, 0x1381180b809801851c9, 0x15c10c02031cd, 0x26823816813806851d0, 0x15c1540f40b41680d80c805804091d2, 0xdc06805805004802061d5, 0x36833816813806851d6, 0x16813811006801051d7, 0x1681380e80b806851d8, 0x15c11413801841d9, 0x17416414c14411410c10471dc, 0x2fc29411431dd, 0x15dd5e006831de, 0x1b81380b831df, 0x36833831006801051e0, 0xf40dc0b806802001861e7, 0x11fc05421fa, 0x1f81f01b831fc, 0x1f01b819801841fd, 0x2382202100200105200]
private def patchWords9_1 : List Nat := [0x2381380b8320b, 0xf00b80a0020420c, 0xf80f00b8320d, 0xb40f00b80184212, 0xf00b80980184214, 0x3703380200184215, 0x3703383180184217, 0x378370338321a, 0x370338270238421b, 0x3703381f01b8421d, 0x2682382100680105221, 0x16c15c1380204223, 0x1601381180600185229, 0xf80e00b8060422b, 0xe00b8090060010522e, 0x160138110060010522f, 0xb80a00900200105233, 0x1381201100200105234, 0xf80e80500404238, 0xdc0cc2701f00f00400187239, 0x1f81f0048040423b, 0xec0dc0b40f0028018623d, 0x26425c1dc1743703481f00f0050048a24b, 0x2441c42701f00f00b8624c, 0xdc08c0203253, 0x1f81e80500404254, 0x26c1ec0ec1f00f00c80a0080048040a255, 0x16c124170028018525a, 0xb40f80e8068050525c, 0x1740f41e80e80d00b0068060058050040b26c, 0x16c11c0dc0cc1300f00a0018826e, 0x2b42f82e80680505274, 0x2b416c1340f80e80686275, 0xf40ec1601580d80986277, 0x2e82682382280d80d0080068028927c, 0x2782701580d80585280, 0x1f41dc2700500405281, 0x25c1dc2701f00f00b86282, 0x1dc1f01980280185283, 0x36c1740ec0dc1580b0090058028018a286, 0x3340fc0ec0b40680506287, 0x27c26c0f40ec2701701601580d80b0068040c288, 0x26c25c2700c80b00a0028018828a, 0x174134158058050000628b, 0x15c0f40ec1680d8058040028018928d, 0x1241680e80a80885290, 0x11c0b00a00904293, 0x16c11c1700480205297, 0x2fc2180980184298, 0x26c2342701181081000187299, 0x234208058040028018008729b, 0xb41501081000f001862a3, 0x16412416806804002862a7, 0x26c15c11427022817062a9, 0x26c25c1ec16c270158130058028018a2ab, 0x25c27021802801852ae, 0x17416c0ec0e40140d805804002892af, 0xdc0f009802801852b0, 0x27023802001842b2, 0x1f01b802001842b3, 0x2dc2f029802801852b6, 0x1340ec0b417042b7, 0xf40ec2701680d8058050048040028a2b9, 0x8c0f80e804042ba, 0x24c23c27827004852bd, 0x16c15c0dc0e806802001872be, 0x15c17011802801852c1, 0x36c16c0ec0e40dc16015813009092c2, 0x17415416804001052c3, 0x27827004032c5, 0x1240a809808842c6, 0x1681080e80d00a808804001082c7, 0x2fc2280a802842d1, 0x27c25422c02001052d3, 0x12422821820842d4, 0x15c2282080a808802001072d8, 0x10c2302200b00a052da, 0x15d406c02405842db, 0x6c0240f009842dd, 0xec0dc0b802042e2, 0x11c0fc08c09042e3, 0x11c0fc0f40e80a009006805000892e6, 0x1341600e009808852e7, 0x10c2e80f80e808806800872e9, 0x2fc1fc1e80e808806800872ea, 0x2fc20808800842ed, 0x2fc26c1ec0a002052ee, 0x15c10c11802801852f0, 0x1f81f00d00c808804062f1, 0x3242fc0a419801852f4, 0x2fc2200a002042f5, 0x2fc3182180184300, 0x3242fc26c1ec0a40186303, 0x2fc1880880084308, 0x2fc1fc088008430a, 0x25c24c068010430c, 0x15dc1ec1f81b8068040630d, 0x27c24420c270020530e, 0xcc0f80f0040430f, 0xdc0cc0e80680105310, 0xd40c40f80604314, 0xf40d40e80400105316, 0xd40ac0e80680105317, 0x23c1580d80680580200187319, 0xcc1681080e8088068058731a, 0xdc1681080e8090088068010831c, 0x15c12c168068010531d, 0x2fc190090010431f, 0x28416c1040f80e80686320, 0x19c1e81b80680105323, 0x2fc1a81900280105324, 0x1fc1e81201100e80a80680288328, 0x1742181f81e81680680400180109329, 0x15c0f40dc068020018632a, 0xf40dc068058020018632b, 0x1fc1240dc0a401c1300f8020832d, 0x124028018008432e, 0x1680e80a8090068028010732f, 0x2bc13c2e81680680400287332, 0x17416c13c2280a80680287333]
private def patchWords9_2 : List Nat := [0xd40b40183337, 0x11c2782181e81200f80680188338, 0xdc0ac08c0f8433a, 0x1741342182082005341, 0xf40dc1681080680580187343, 0x26c16c13c0f40ec2702380f80d80b0040b346, 0x1742080f80f00880086347, 0x23421c2380684349, 0x27c17415c248208168108100068010a34a, 0x17412c2580e80a8090068028020010a34e, 0x27c21c11c334f, 0x12c3203103001205350, 0x1340580180080005351, 0xdc0cc0f80684354, 0x1701380200184355, 0x6402c2702384356, 0x22c11c2702300400280187357, 0x22c2042680684358, 0x27c22c1581501000200107359]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1 ++ patchWords9_2
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x2741001, 0xec06c0241304002, 0x1300682004, 0x2240680400280085006, 0x5c02401c1680685009, 0x2ec2a42b00e00d80b0600a, 0x1340f40dc0b0068020600b, 0x27c16c0ec268068040028008800c, 0xfc2682281680f0068028700d, 0x2240f00a80280200186012, 0x1340f40b42682300686014, 0xdc1681080e80900880687022, 0x27c26c2040480285023, 0x27c26c16c0ec2202000680408024, 0xec05c02401c0685026, 0x2240f00880200180086028, 0x2401c1680f00e80d80687029, 0xec0dc01c0680580206032, 0x12405c0240184034, 0xfc0dc02401c1680f00e8068058903a, 0xb406c0d8304c, 0xec2681680d8068058020705b, 0x36c0ec1681200f00680600208066, 0x2642240fc0ec0242681680f00d8068058018c069, 0x2f4174358278268068058706e, 0x1f41ec0e00d80b05070, 0x26c2240240584072, 0x36c0ec0dc0a80580086073, 0x16c01c2681281181080e80a0068020a077, 0x26425c2340fc01c2681680f00e00d80b0068060058040f07b, 0x23c15c0ec2681681080f00680589085, 0x3681680f00e00d80b0098068018908a, 0x3742241a40f41600606091, 0xec0b406c3099, 0xe406c0242681680e80a8088809f, 0x36c0ec0a422002001860a2, 0x25c1240fc2681680f006802880a3, 0xec1681200f00a006806002080a5, 0x22402401c2681581200d80a0068058028b0a6, 0x26c0ec0241680f00d806805801890a8, 0x27804820a9, 0x36c0ec1680f80f00d8068058028018a0aa, 0x27c0fc2201681200e80a0068028018a0ab, 0x1741241680f80e806804001080ac, 0xec1680f00d806805802001880af, 0x22412401c26817006860ba, 0x23420406830bb, 0x27c2241740ec0241680f00c80a8068058010c0bd, 0x25c22402401c2f02681701200f8068028b0bf, 0x27c1fc17012802850c0, 0xa41601181080f80e806804080c1, 0x3201681200e806802060c4, 0x27c21402801840c6, 0x26c1ec31811801850c7, 0x27c22412430ca, 0x2f41740ec2e82681681200f80e00d8068020010d0cb, 0x27c1681200f00e80a806802880cc, 0x26c1ec01c1200f00c80a8068060020a0cf, 0x26c1ec1740dc2200f00e8068060058040010c0d3, 0x2240ec2681681281181080f00a0068020018c0d7, 0x2240ec0f009808806801870db, 0x1240fc0a430df, 0x15c16813806801801060e2, 0x25c0fc01c2681681200f0068040028a0e7, 0x1701680e806802001860eb, 0x27826806804840ee, 0x5c02401c0f80e806860f8, 0x2fc1241680e80680200187102, 0x2a417412405c2f81680f80e80d80d0068018010d103, 0x1240ec0a401c2e0268220168068020a104, 0x17405c02c01c1681200f00e80d80a8068020c105, 0x22c2240f80e00d8510c, 0x2240240f80e00d8068028018008910f, 0x1c2782116, 0xf40ec01c2681200d8068020813a, 0x1fc1701200204141, 0x13c2f02281700285142, 0x2ec16c0f40ec1200d8068020018010a146, 0x26c2241240f80e00d8615a, 0x26c2240ec1681200f80e00d8068020018b15e, 0x36c0ec2201180f80200187166]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 76 768 tree10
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
  checkChunk 12 4095 76 166 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 203493888 0 ps150 [] 2644 c150_fullinput, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c150_full

private theorem c150_full (h0 : CheckpointCase_c150_full.chunkGoal0) (h1 : CheckpointCase_c150_full.chunkGoal1) (h2 : CheckpointCase_c150_full.chunkGoal2) (h3 : CheckpointCase_c150_full.chunkGoal3) (h4 : CheckpointCase_c150_full.chunkGoal4) (h5 : CheckpointCase_c150_full.chunkGoal5) (h6 : CheckpointCase_c150_full.chunkGoal6) (h7 : CheckpointCase_c150_full.chunkGoal7) (h8 : CheckpointCase_c150_full.chunkGoal8) (h9 : CheckpointCase_c150_full.chunkGoal9) (h10 : CheckpointCase_c150_full.chunkGoal10) (h11 : CheckpointCase_c150_full.chunkGoal11) : ReplayGoal 203493888 0 [] :=
  recipe_sound (pairPermsOK (ps := ps150) permsOK150) (by decide)
    (fun v => CheckpointCase_c150_full.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop := CheckpointCase_c150_full.chunkGoal0 ∧ CheckpointCase_c150_full.chunkGoal1 ∧ CheckpointCase_c150_full.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c150_full.chunkGoal3 ∧ CheckpointCase_c150_full.chunkGoal4 ∧ CheckpointCase_c150_full.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c150_full.chunkGoal6 ∧ CheckpointCase_c150_full.chunkGoal7 ∧ CheckpointCase_c150_full.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c150_full.chunkGoal9 ∧ CheckpointCase_c150_full.chunkGoal10 ∧ CheckpointCase_c150_full.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c150_full h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
