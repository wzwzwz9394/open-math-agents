import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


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

private def c150_fullinput : List Nat := [0x8280100850020501004108200805040104088020411004400a008011401100180208030040206008500201021040200a08040821008024201100240210048040109008800a01001140218004042800808280101030020220104041020808104101100420210084040410808, 0x801202080240400848084005010008a020c0020414004081400810180102100820408104080820810802102080420402084082a000082a00010c2000208c00040c400081480010150002016000401c0008224001088400202840040188008083001050100202220040244008, 0x380020448004110800805080104110020062004200c00820180100830020501004022200802440108028020105004010a0080a0201021040200a080420110081022010104402100280400450084006010200c02008180414008080841010028202100840404108080121010, 0x200c04008180814008100841020028204100840804108100121020801204080240800848104005020008a040c0020814004101400820180104100820808104100820820802104080420802084102a000102a00020c2000411400081180010188002029000402a000802c0010, 0x2a00040c2000811400101180020188004029000802a001002c00200380040448008110801005080204110040062008200c01020180200830040501008022201002440208028040105008010a0100a0202021040400a080820110101022020104404100280800450104006020, 0x21040800a081020110201022040104408100281000450204006040200c08008181014008200841040028208100841004108200121040801208080241000848204005040008a080c0021014004201400840180108100821008104200820840802108080421002084202a00020, 0x180110100822008104400820880802110080422002084402a000402a00080c2001011400201180040188008029001002a002002c00400380080448010110802005080404110080062010200c02020180400830080501010022202002440408028080105010010a0200a02040, 0x830100501020022204002440808028100105020010a0400a0208021041000a082020110401022080104410100282000450404006080200c10008182014008400841080028210100842004108400121080801210080242000848404005080008a100c0022014004401400880, 0x801220080244000848804005100008a200c0024014004801400900180120100824008104800820900802120080424002084802a000802a00100c2002011400401180080188010029002002a004002c00800380100448020110804005080804110100062020200c0402018080, 0x380200448040110808005081004110200062040200c08020181000830200501040022208002441008028200105040010a0800a0210021042000a084020110801022100104420100284000450804006100200c20008184014008800841100028220100844004108800121100, 0x200c40008188014009000841200028240100848004109000121200801240080248000849004005200008a400c0028014005001400a00180140100828008105000820a00802140080428002085002a001002a00200c2004011400801180100188020029004002a008002c0100, 0x2a00400c2008011401001180200188040029008002a010002c02000380400448080110810005082004110400062080200c10020182000830400501080022210002442008028400105080010a1000a0220021044000a088020111001022200104440100288000451004006200, 0x488801005100020a2000a0240021048000a090020112001022400104480100290000452004006400200c8000819001400a00084140080428002085002004a002009400021280100150018006002800c00280180030030020106001020c00104180100430010086002a00200, 0x1048100089020005204000640880028108005020400a04004140800428100025020002a044000c08200181020030202006040020c080021810a801000a8020022804002300800310100052020002c04000380800448100028420020884000310801006100100c2000418400, 0x100142010028400105080010a10600081028010208802041080408050081021010202202040240408018081040810204102040120408402081010410201082044008408081081004210200442040018408800881040110202022040044408002881100090208012040202408, 0x420421002084100410804082100210420022084000c108400421020084201010840102108004421000284210008840801108080221004044200208840011108000a210000c42100048410009080801210020242001048400109080009210000a42100028410005081000a10, 0x12240001448200049020009202001240200248020049000209206000420a000840a001080c00210440042028008408801080500210410042042008401401080180210108042011008401201080140210018042100808408101080820210024042100408410081080410210, 0x28024003004820100901020120104024004804820080902010120082024008404820040902008120081024004204820020901004120080824008104800220904002120200424020084801010900082120004424000284800030904001120400224020044800808900021120, 0x14180001830200086020010c01002180040430002086000210c00012180001430200046020008c02001180200230020046000208c00021180c00048140009014001201800240880048050009011001200a0024082004808400900280120030024021004802200900240120, 0x500180060030042006004400c00480180050030006006040200c02040180208030009006040100c04020180104030010806040080c04010180102030008406000180c08008180401030020206002040c00088180005030200106010020c01004180080830004106000220c0, 0x1004c00020980000530040016004002c002005800004b0000056001400a00820140081028002105008010a00802140200228004045000408a010009401000a8008015004001a00200340180006028000c0280018030003011000600a000c02200180140030104006010800c0, 0x148032203006401600ca4020194204032810806408900c80520192402032180406424080c90110190122032100c06400980c83008190411032012206408240c80848190019032040a06402140c82018190103032000e06504030002406008010c0080218002043000108600, 0x40305202060a4001c14d800019c800033480006630000ce10001992000330c0006644000cc480019c080033410006521000c862001909400328180064c0800c89100191120032414006405800c98080192410032412006411400c80680194208032241006444200ca024019, 0x301005248200a4824014822802900d005284100a44820148884029404805202900a4406014802c029480405284080a5021014811202900a405248040a43008148481029202205202440a42018148013029060105208220a40244148104829010905200320a40814148042829, 0x260920c02124104424804884902090920212124006424810284900850920806124040c248003849b00005348000a6300014e10002992000530c000a6440014c480029c08005341000a52100148620029094005281800a4c080148910029112005241400a40580148070029, 0x48400921880124250024a060049302009224401244480249050049016009260201249040249048049045009201a0125082024890404911080928090124052024880c04900580929008125081024a042049022409201481249008248601049090209240441240488248403049, 0x48041128408225021044811208900a41124804224300844848108920221120244224201844801308906011120822224024444810488901091120032224081444820188900071136000127200024d2000498c000938400126480024c30004991000931200127020024d040049, 0xc8001134800226300044e10008992001130c00226440044c480089c0801134100225210044862008909401128180224c08044891008911201124140224058044807008930101124820224824044822808900d01128410224482044888408940481120290224406044802c089, 0x1220212224042482808480b010930102124820424824084822810900d02128410424482084888410940482120290424406084a4021094204212810842402908492011090c022121204424201884820890900912120212424006484810290900852120806424001c84d800089, 0xa441248048243009048481209202241202448242019048013209060141208228240245048104a090205412010a824100d048081a09b0002139000426900084c600109c2002132400426180084c88010989002138100426820084a4201090c4021212804250300849810109, 0xa4004131800827080104c90020986004132200826240104e040209a080412908082431010484a020940c04126040824488104889020920a041260208249041049048209045041201a0825082104890420911084128090824406104802c209480441284088250211048112209, 0x420806224100c4442018a024031014806220300c4016018a402031420406281080c40890188052031240206218040c424081890110310122062100c0c40098188300831041106201220c408241880848310019062040a0c402141882018310103062000e0c6c00104e400209, 0x190a2040a144021428820185101030a2000e146c00018e400031a40006318000c7080018c900031860006322000c6240018e040031a08006290800c431001884a003140c006260400c4488018889003120a006202c00c40380189808031241006241200c41140188068031, 0x20a00a202c0144038028980805124100a24120144114028806805142080a22410144442028a02405101480a22030144016028a40205142040a28108144089028805205124020a21804144240828901105101220a2100c144009828830085104110a201221440824288084851, 0x122122100c24400984883008910411122012224408244880848910019122040a24402144882018910103122000e246c00028e400051a4000a31800147080028c90005186000a32200146240028e040051a0800a2908014431002884a005140c00a260401444880288890051, 0x9100122908024431004884a009140c01226040244488048889009120a012202c0244038048980809124101224120244114048806809142081222410244442048a02409101481222030244016048a402091420412281082440890488052091240212218042442408489011091, 0x209022201a0445082088888411140482220290444406088802c1114804222810844408908880521112402222180444424088890111110122222100c444009888820891100912220412444042488800c91102052220806444040c888003911b0001234800246480048c300091, 0x94082201c1044c04208904841100d0822221104501220880a441124028221805044240a0890114110122822004d0440066088201c110103822000f046c00088d20011192002230c00446440088d04011148402228180444c080888910111112022201c0444c040889208111, 0xa40c24804184300830848106120220c20244184201830801306106010c20822184024430810486101090c20032184081430804286104030c20206184001c30d800411c8008234801046300208e10041192008230c01046440208c480411c08082341010452102088620411, 0xa4000c31800186480030c88006189000c34100185210030862006109400c28180184c08030891006111200c24140184058030807006130100c24820184824030822806100d00c28410184482030888406140480c20290184406030802c06148040c284081850210308112061, 0x3010142482028482405082280a100d01422410284442050a0240a1101814200b028502105081120a100a4142480428430085084810a12022142024428420185080130a10601142082228402445081048a10109142003228408145080428a104031420206284001c50d800061, 0x1484422030884016110a4022214204442810888408911080522212402442180488424091090112210122442100c8840099108208a2100914420412884042510800ca210205442010a884100d108081a210007443120028521005084a00a13020142224028405805080700a1, 0xa48424045084048a108208c2100918420413084042610800cc2100858420807084040e108003c21b0004434800886300110c9002219100442908088431011084a022140c0442604088444811080b022130104424820884824110822822100d04422410884442110a024221, 0xa428218045042408a090111410122282100c5040098a08208941009128204125040424a0800c9410205282010a504100ca0808194100072832201086240210d040421484084218810842502109208421209084208a1084034210888442140488420291084406210802c421, 0x4034820206904001d20d800141c80028348005070800a0c900141910028312005052100a0a060141302028224405044480a09050141016028201c0504c040a09208141209028208a05040340a0a104141110828280905040520a0880c141005828284085050210a08112141, 0xe048260209049041209048241045048201a0905082120890424111084828090904052120880c24100584829008905081120a042241022448201489049009208601241090248240449040489208403241002648208229040245208104a41010948200329040815208042a41, 0x2248824805104300a20848144108068820c031041046208048c41020988202131040066208042c4104038820207104001e20d800241c8004834800906300120e10024192004830c00906440120c480241a0804829080904250120a0602413020482244090444812080b0241, 0x853020806604040cc08003981b0008839001106900220c600441c2008830c01106240220e040441a080882908110431022084a04413020882244110403822098084412410882412110411422080684411208882221110501222080a4441101888200b1105201220a102441, 0x122502100ca040099408300a810109502010aa04100d408081a8191003031200604c080c08890181241030241206040340c0a104181110830280906040520c0802c181480430284086050210c080521810c0230240446040488c08403181002630208226040424c0800c981, 0x11089022031204016240a40248100a490202452040826408084c810205902000f206c00140c88028148405021280a05030140981028112205022240a04058140807028130105024120a04114140806828112085022210a05012140880c28100585024804a043009408481281, 0x8107200220e400241c800283900030736000c06900180a4203010c406028180c04c081809808301241060201a0c05012180802c30148046028408c05021180805230124026021804c04048980840330100266020032c040815808042b010007602604120444824080b0481, 0x84007208800e405001c8060039202007220400e408801c809003900a007200c00e480401c8808039041007201200e401401ca004039100807204100e404201c8024039400407210080e402101c8012039200207210040e410081c80810390022072000c0e410041c8080839, 0x8020b2080416404082c801105900060b2080216408042c808085900110b2001216400142c8001859c00007340000e640001c9800039880007290000e610001c92000390c0007304000e508001c8900039060007302000e444001c8480039808007281000e482001ca020039, 0x42000b2240016418002cc08005911000b3010016502002c904005940400b2088016405002c806005920200b2204016408802c809005900600b2202016410402c804805900500b2801016440202c810405900480b2003016500102c840205902040b2010816400902c9001059, 0x9013200a026500204c88040990108132009026500104c84020990204132010826400904c90010990802132080426404084c80110990006132080226408044c80808990005132000626700002cd00005990000b2600016620002ca40005984000b2480016430002cc100059, 0x5232000646700004cc8000993000133100026520004cc2000992400132180026608004ca10009912001320c0026604004c88800990900133010026502004c90400994040132088026405004c80600991020132044026404804c80500990060132402026440404c8208099, 0x8200232840046448008c83001198100232220046424008cc0401194080232410046501008c82201190140232018046480808c881011900a0232202046410408c80481194008232800846408108c80421190024232400446410088c80811190022232000c46400448c8004919, 0x2080d202101a4012034800c06940040d210081a4081034804206900240d240041a4200834820106901020d200441a4001834820086902010d202021a4020434800886900090d2000a1a4000c34e000119a0002332000464c0008cc4001194800233080046490008c8600119, 0x1115200122a400145480018a930000d290001a4900034860006942000d224001a4180034888006909000d281001a4820034a02006908400d208801a4050034806006920200d220401a4088034809006900600d240201a4404034820806900900d200a01a50020348804069, 0x404015210802a411005480a00a9202015220402a408805480900a900a015200c02a440405482080a9009015200a02a500205488040a9010815200902a4006054a0020a9080415201082a400905490010a9080215208042a404085480110a9000615208022a404045480408a9, 0x41045201208a4014114a004229100845202108a4006114a002229080445204088a40091149001229040245202048a40089148003229040145204028a40405148008a290009452000a8a4000d1498000a9480015248002a4300054a1000a912001520c002a4440054a0400a9, 0x10229200445240018a48200949010129201025240044a48004949000529320008a4c00114a400229240045218008a50801148300229110045212008a50201149040229404045210808a411011480a0229202045220408a4088114809022900a045200c08a48041148808229, 0x840029248005243000a4c100149420029224005241800a4c080149110029281005250100a48420149044029202805248080a48810149022029202405240280a48030149201029220205241040a48048149400829220105240420a4a002149008429240045242008a48201149, 0x10204920440924028124803024910104920820924024124a00424910084920210924006124a002249080449204089240091249001249080249208049240409248011249000649208029240805248080a490011492000a9270000a4d000149900029260005262000a4a400149, 0x10831200906250010c48042189002431240046240088c480031890009312000a627000124d00024990004926000926200124a40024984004924800924300124c10024942004922400924180124c080249110049301009250201249040249404049208809240501248060249, 0x10105120820a24024144a00428910085128008a24800944840128901025120044a270000c49800189880031290006261000c492001890c0031304006241800c4c080189110031212006260200c4a040189404031208806240500c48810189101031201206250020c48804189, 0x606122020c24014184a00430940046124004c24008984800330900116120012c240015848001b0990005126000a2520014492002890c005130400a25080144830028981005122200a26020144a04028920805128080a24110144806028910205120440a240281448030289, 0x480e200301c5001038840207100240e240041c4200838820107101020e200441c4001838820087102010e202021c4020438800887100090e2000a1c4000c38e00030990006126000c25200184860030942006130200c24440184a04030940406121080c248081848810309, 0x8116200222c400245880028b1000316340001c6400038980007188000e248001c4300038890007181000e222001c6020038a02007108400e208801c4050038806007120200e220401c4088038805007100600e240201c4404038820807100900e200a01c44020388084071, 0x40286202030c40206188004c31000586200070c4c0005892000b1120016222002c602005890400b1044016202802c440805880900b1006016240202c440405882080b1009016200a02c4012058800c0b1002416240042c410085880810b10022162000c2c410045880808b1, 0x20102a220205440140a8880415101082a200905440210a8801215120022a210045441008a8808115100222a2000c5440404a8804095100112a20012544000ca8e000431a00086320010c4c00218c100431810086301010c50102188420431006086201210c50022188084431, 0x84008a22401144180228c08045180808a21081144110228811045100608a22021144104228a00445110088a20211144006228900145101028a2000d1441006288080c5100118a200131468000a8c80015130002a248005444400a8a02015104402a240405444080a88030151, 0x34c28101245010248842049101409220141244018248804849100509220805244c000c88880191208032208806440280c88030191101032201206440120c8800c191080432201086448008c88011191000632208026440404c8800899100033238001146800228c800451, 0x1028c202031840206308008c6100098c2000b184000e30980026104404c20280984408130809026120104c22020984104130802826110084c20210984012130800c26140044c20408984009130900126104024c20204984008930800326104014c202029840205308002a61, 0x24005421800a8448015088802a104405420240a8401815090082a110105420820a8402415080122a104025420204a840019508200aa101015420006a84820230a02046101408c20441184018230900846110108c20821184014230810446101088c20031184800a308201461, 0x200f200201e400203c800207900020f200021e48201c0809038101087020030e050011c0840238100847020048e040089c0800338100057024800d060401a080a034100906820030d048009a0840134104026820204d040045a080304a1101094200a12840812508008ca1, 0x202b200205640020ac800215900022b2000256600005ca0000b9200017220002e420005c82000b9020017202002e402005c80200b9002017200202e400205c80020b9000217200022e600003ca00007920000f220001e420003c820007902000f202001e402003c8020079, 0x204d200209a4002134800226900024d200029a60000cca000199200033220006642000cc8200199020033202006640200cc8020199002033200206640020cc8002199000233200026660000aca00015920002b220005642000ac820015902002b202005640200ac8020159, 0x406920040d240041a4800434900046920004d240005a4a0002a920005522000aa420015482002a902005520200aa402015480202a900205520020aa400215480022a900025520002aa6000134a00026920004d220009a4200134820026902004d202009a40201348020269, 0x1008e200811c4008238800847100088e200091c4000a388000c7180007128000e248001c4880038908007120800e240401c4804038900407120040e240041c4800438900047120004e240005c4c00034940006924000d244001a4840034904006920400d240401a48040349, 0x80180808030081006000200c0400018040003000000673f5813f9fc016fcfc02fe7e405cffa80bf6ed017cfd602e00025890004b1100096208012c404025880404b1004096200412c400425880044b1000496200052c4000658c00047140008e240011c44002388200471, 0x20c038001807010200e010401c0008038080807008100e000201c0400038040007000000e000a0140410028042005000400a0206014020c028081005008200a00040140404028040805010000a010001400000280028030084006000800c040c0180018030102006010400c, 0x42405804480b0009016021002c022005800400b0107016010e02c041805804300b0006016020a02c021405808200b0084016000802c040c05804180b0102016010402c000805808080b0081016020002c020005800000b000700e020c01c0214038042007000400e020601c, 0x21806800300d010501a010a034041006804200d000401a0206034020c06800180d010201a0104034000806808080d008101a0002034040006804000d000001a002002c043c05808700b000e016021a02c023405808600b008c016001802c042c05804580b010a016011402c, 0x45c06808b00d009501a0128034044c06808900d001201a0122034024006800800d010f01a001e034043806804700d000e01a021a034023406800680d010c01a0118034003006808580d008b01a0214034022806808480d008901a0210034022006808380d008701a020c034, 0x23407804600f010b01e011603c002c07808500f008a01e021203c022407808400f000801e020e03c021c07808300f008601e000c03c041407804280f000501e010803c020c07800180f010201e010403c000807808080f008101e000203c040007804000f000001e0030034, 0x2180880828110085022000a044041008804201100040220206044020c08800181101020220104044040408804081101000220100044000008800a80f009401e012603c004c07804900f001201e022203c024407800880f009001e002003c043c07808700f008e01e021a03c, 0x40009804001300140220226044004c08808901100920220222044024408800881100900220020044043c088047811010e022011c0440234088086011008c0220018044042c088045811010a0220114044042408804481101080220110044041c0880438110007022020c044, 0x234098006813010c026011804c0030098085813008b026021404c02280980848130089026021004c02200980838130087026020c04c02180980828130085026000a04c04100980420130004026020604c020c0980018130102026010404c00080980808130081026000204c, 0x140a8082015008402a0008054040c0a8041815000302a020405402080a8001015010102a010205400040a8080015008002a0000054006009804b8130116026022a04c02500980498130092026012204c0240098008013008f026001e04c0438098047013000e026021a04c, 0x25c0a804b015011502a0228054044c0a8049015009102a0220054043c0a8007815008e02a001c05404340a8046815000d02a021805402300a8006015010b02a011605404280a8045015010902a011205404200a8044015010702a010e05404180a8043015010502a010a054, 0x2340b8086017010b02e011605c04280b8045017010902e011205c04200b8044017010702e010e05c001c0b8043017008502e000a05c04100b8042017000402e020605c020c0b8001817010202e010405c00080b8080817008102e000205c04000b8040017000002e0030054, 0x800b808f817009e02e013a05c04700b808d817009a02e013205c04600b808b817001702e012c05c02540b800a817009402e022605c004c0b8089017001202e012205c00440b8088017009002e002005c043c0b8047817010e02e011c05c]


namespace CheckpointCase_c150_full
private def coreWords_0 : List Nat := [0x170160043, 0x1d0160043, 0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1902e0043, 0x1b02e0043, 0x1d0320043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1d03200c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1701601c3, 0x1501e01c3, 0x1701e01c3, 0x1b02e01c3, 0x170160243, 0x130220243, 0x170260243, 0x1d02a02c3, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1702603c3, 0x1902a03c3, 0x1902e03c3, 0x1b0260443, 0x1d0360443, 0x1b02e04c3, 0x1d0320543, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3]
private def coreWords_1 : List Nat := [0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143]
private def coreWords_2 : List Nat := [0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143]
private def coreWords_3 : List Nat := [0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xfd1d63843, 0xff1d63843, 0xf91da3843, 0xfb1da3843, 0xff1da3843, 0xf91ee3843, 0xfb1ee3843, 0xfd1f23843, 0xfd1f63843, 0xff1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf91da38c3, 0xff1da38c3, 0xf91de38c3, 0xfd1f238c3, 0xf51ce3943, 0xfb1ce3943, 0xff1ce3943, 0xf11d23943, 0xff1d23943, 0xf91da3943, 0xfb1da3943, 0xff1da3943, 0xf51e23943, 0xfb1e23943, 0xf91ea3943, 0xf71d639c3, 0xff1d639c3, 0xf51de39c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xf71e63a43, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0xfb1e63c43, 0xfd1ea3c43, 0xfb1ee3cc3, 0xfd1f23d43, 0x758e10160044, 0x768e101a0044, 0x7b8e102e0044, 0x7c8e10320044, 0x7d8e10360044, 0x7f8e103e0044, 0x738e300e00c4, 0x748e301200c4, 0x768e301a00c4, 0x778e301e00c4, 0x7c8e303200c4, 0x7e8e303a00c4, 0x7f8e303e00c4, 0x738e500e0144, 0x748e50120144, 0x768e501a0144, 0x788e50220144, 0x7a8e502a0144, 0x7d8e50360144, 0x7f8e503e0144, 0x758e701601c4, 0x778e701e01c4, 0x7b8e702e01c4, 0x7d8e703601c4, 0x7f8e703e01c4, 0x758e90160244, 0x788e90220244, 0x798e90260244, 0x7b8e902e0244, 0x7f8e903e0244, 0x7a8eb02a02c4, 0x7b8eb02e02c4, 0x7e8eb03a02c4, 0x798ed0260344, 0x7c8ed0320344, 0x7d8ed0360344, 0x788ef02203c4, 0x7a8ef02a03c4, 0x7b8ef02e03c4, 0x7c8ef03203c4, 0x7a8f102a0444, 0x7d8f10360444, 0x7d8f303604c4, 0x7c8f50320544, 0x7e8fb03a06c4, 0x658c10560844, 0x668c105a0844, 0x6b8c106e0844, 0x6c8c10720844]
private def coreWords_4 : List Nat := [0x6d8c10760844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x668c505a0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x658c705609c4, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x658c90560a44, 0x688c90620a44, 0x698c90660a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6a8cf06a0bc4, 0x6b8cf06e0bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6d8d30760cc4, 0x6c8d50720d44, 0x6e8d507a0d44, 0x6c8d70720dc4, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x568a109a1044, 0x5b8a10ae1044, 0x5c8a10b21044, 0x5d8a10b61044, 0x5e8a10ba1044, 0x5f8a10be1044, 0x538a308e10c4, 0x548a309210c4, 0x568a309a10c4, 0x598a30a610c4, 0x5c8a30b210c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144, 0x548a50921144, 0x568a509a1144, 0x588a50a21144, 0x5a8a50aa1144, 0x5c8a50b21144, 0x5d8a50b61144, 0x5f8a50be1144, 0x578a709e11c4, 0x5a8a70aa11c4, 0x5b8a70ae11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x598a90a61244, 0x5b8a90ae1244, 0x5e8a90ba1244, 0x5f8a90be1244, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5e8ab0ba12c4, 0x5f8ab0be12c4, 0x598ad0a61344, 0x5c8ad0b21344, 0x5d8ad0b61344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x5c8af0b213c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5d8b10b61444, 0x5e8b10ba1444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5c8b70b215c4, 0x5d8b70b615c4, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x458810d61844, 0x468810da1844, 0x4b8810ee1844, 0x4c8810f21844, 0x4d8810f61844, 0x4e8810fa1844, 0x4f8810fe1844, 0x438830ce18c4, 0x448830d218c4]
private def coreWords_5 : List Nat := [0x468830da18c4, 0x478830de18c4, 0x498830e618c4, 0x4c8830f218c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x448850d21944, 0x468850da1944, 0x488850e21944, 0x4a8850ea1944, 0x4c8850f21944, 0x4d8850f61944, 0x4f8850fe1944, 0x458870d619c4, 0x478870de19c4, 0x4a8870ea19c4, 0x4b8870ee19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x458890d61a44, 0x498890e61a44, 0x4b8890ee1a44, 0x4e8890fa1a44, 0x4f8890fe1a44, 0x4a88b0ea1ac4, 0x4b88b0ee1ac4, 0x4e88b0fa1ac4, 0x4f88b0fe1ac4, 0x4988d0e61b44, 0x4c88d0f21b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x4c88f0f21bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4d8910f61c44, 0x4e8910fa1c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4c8970f21dc4, 0x4d8970f61dc4, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x7c8e11722844, 0x7e8e117a2844, 0x7c8e317228c4, 0x7e8e317a28c4, 0x7f8e517e2944, 0x7a8e716a29c4, 0x7b8e716e29c4, 0x7f8e717e29c4, 0x7e8e917a2a44, 0x7f8e917e2a44, 0x7a8eb16a2ac4, 0x7d8ed1762b44, 0x7e8f117a2c44, 0x7c8f51722d44, 0x738e318e30c4, 0x748e319230c4, 0x7c8e31b230c4, 0x7e8e31ba30c4, 0x7f8e31be30c4, 0x748e51923144, 0x788e51a23144, 0x7c8e51b23144, 0x798e91a63244, 0x7b8e91ae3244, 0x7e8e91ba3244, 0x7f8e91be3244, 0x7a8ef1aa33c4, 0x7e8f11ba3444, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0x6c090110160080086, 0x600a8110100140086, 0x740a81101a0140086, 0x6c0c0110160200086, 0x6c0d0110160280086, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0x780d81201c02c0106, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x600b0150100180286, 0x740b81501a01c0286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0x6c0c0160160200306]
private def coreWords_6 : List Nat := [0x6c0d0160160280306, 0x780d81601c02c0306, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0x7c0d81801e02c0406, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0x7c0d81a01e02c0506, 0x7c0e81a01e0340506, 0x7c0f01b01e0380586, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0x901182000800c0006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006, 0xa8148200140240006, 0x941102100a0080086, 0xac110210160080086, 0xa0128210100140086, 0xb41282101a0140086, 0xac140210160200086, 0xac150210160280086, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0xb81582201c02c0106, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xa0130250100180286, 0xb41382501a01c0286, 0xb0140250180200286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0xac140260160200306, 0xac150260160280306, 0xb81582601c02c0306, 0xbc1682701e0340386, 0xbc1702701e0380386, 0xbc1582801e02c0406, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0xbc1582a01e02c0506, 0xbc1682a01e0340506, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xd01983000800c0006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0xec190310160080086, 0xe01a8310100140086, 0xf41a83101a0140086, 0xec1c0310160200086, 0xec1d0310160280086, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0xf81d83201c02c0106, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xe01b0350100180286, 0xf41b83501a01c0286, 0xf01c0350180200286, 0xf01c8350180240286, 0xf41e03501a0300286, 0xf81b83601c01c0306, 0xec1c0360160200306, 0xec1d0360160280306, 0xf81d83601c02c0306, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0xfc1d83801e02c0406, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0xfc1d83a01e02c0506]
private def coreWords_7 : List Nat := [0xfc1e83a01e0340506, 0xfc1f03b01e0380586, 0xfc1e83c01e0340606, 0x108208400040040006, 0x128208400140040006, 0x124210400120080006, 0x1102184000800c0006, 0x1202184001000c0006, 0x1242184001200c0006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x1142104100a0080086, 0x12c210410160080086, 0x120228410100140086, 0x1342284101a0140086, 0x12c240410160200086, 0x12c250410160280086, 0x1342504101a0280086, 0x11c2284200e0140106, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x1382584201c02c0106, 0x1182204300c0100186, 0x130220430180100186, 0x120230430100180186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x11c2304400e0180206, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206, 0x11c2304500e0180286, 0x120230450100180286, 0x1342384501a01c0286, 0x130240450180200286, 0x130248450180240286, 0x1342604501a0300286, 0x1382384601c01c0306, 0x12c240460160200306, 0x12c250460160280306, 0x1382584601c02c0306, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x13c2584801e02c0406, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x13c2584a01e02c0506, 0x13c2684a01e0340506, 0x13c2704b01e0380586, 0x13c2684c01e0340606, 0x148288500040040006, 0x168288500140040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1502985000800c0006, 0x1602985001000c0006, 0x15c2a05000e0100006, 0x1682a0500140100006, 0x16c290510160080086, 0x16c2c0510160200086, 0x16c2d0510160280086, 0x1742d05101a0280086, 0x15c2a85200e0140106, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x1782d85201c02c0106, 0x1702a0530180100186, 0x1602b0530100180186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x15c2b05400e0180206, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x1602b0550100180286, 0x1742b85501a01c0286, 0x1702c0550180200286, 0x1702c8550180240286, 0x1742e05501a0300286, 0x1782b85601c01c0306, 0x16c2c0560160200306, 0x16c2d0560160280306, 0x1782d85601c02c0306, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x17c2d85801e02c0406, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x17c2d85a01e02c0506, 0x17c2e85a01e0340506, 0x17c2f05b01e0380586, 0x17c2e85c01e0340606, 0x1a0308600100040006, 0x1a8308600140040006, 0x19c3106000e0080006, 0x1a4310600120080006, 0x1a43186001200c0006, 0x19c3206000e0100006, 0x1a8320600140100006, 0x1a8348600140240006, 0x1943106100a0080086, 0x1ac310610160080086, 0x1a0328610100140086, 0x1b43286101a0140086, 0x1ac340610160200086, 0x1ac350610160280086, 0x1b43506101a0280086, 0x19c3286200e0140106]
private def coreWords_8 : List Nat := [0x1a4328620120140106, 0x1b83386201c01c0106, 0x1b83486201c0240106, 0x1b83586201c02c0106, 0x1983206300c0100186, 0x1b0320630180100186, 0x1b83306301c0180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x1b83486301c0240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x1b43386501a01c0286, 0x1b0340650180200286, 0x1b0348650180240286, 0x1b43606501a0300286, 0x1b83386601c01c0306, 0x1ac340660160200306, 0x1ac350660160280306, 0x1b83586601c02c0306, 0x1bc3686701e0340386, 0x1bc3706701e0380386, 0x1bc3586801e02c0406, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x1bc3586a01e02c0506, 0x1bc3686a01e0340506, 0x1bc3706b01e0380586, 0x1bc3686c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86, 0xbc1702703e0780b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1602903e0700c86, 0xbc1702903e0780c86, 0xbc1582a03e06c0d06, 0xbc1682a03e0740d06, 0xbc1702b03e0780d86, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xf81d83203c06c0906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986]
private def coreWords_9 : List Nat := [0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xec1d0360360680b06, 0xf81d83603c06c0b06, 0xfc1e83703e0740b86, 0xfc1f03703e0780b86, 0xfc1d83803e06c0c06, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1f03903e0780c86, 0xfc1d83a03e06c0d06, 0xfc1e83a03e0740d06, 0xfc1f03b03e0780d86, 0xfc1e83c03e0740e06, 0x108208400240440806, 0x120208400300440806, 0x128208400340440806, 0x11c2104002e0480806, 0x124210400320480806, 0x1102184002804c0806, 0x1202184003004c0806, 0x1242184003204c0806, 0x11c2204002e0500806, 0x128220400340500806, 0x128248400340640806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x1342504103a0680886, 0x11c2284202e0540906, 0x124228420320540906, 0x1382384203c05c0906, 0x1382484203c0640906, 0x1382584203c06c0906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x1382304303c0580986, 0x130240430380600986, 0x130248430380640986, 0x1382484303c0640986, 0x11c2304402e0580a06, 0x128230440340580a06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x11c2304502e0580a86, 0x120230450300580a86, 0x1342384503a05c0a86, 0x130240450380600a86, 0x130248450380640a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x12c250460360680b06, 0x1382584603c06c0b06, 0x13c2604803e0700c06, 0x13c2504903e0680c86, 0x13c2604903e0700c86, 0x13c2684a03e0740d06, 0x13c2684c03e0740e06, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1542905102a0480886, 0x16c290510360480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886, 0x16c2d0510360680886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782d85203c06c0906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1602b0530300580986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x1782d85603c06c0b06, 0x17c2e85703e0740b86, 0x17c2e05803e0700c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0x17c2e85a03e0740d06, 0x17c2e85c03e0740e06, 0x1c8388700240440806, 0x1e0388700300440806]
private def coreWords_10 : List Nat := [0x1e8388700340440806, 0x1d03987002804c0806, 0x1d43907102a0480886, 0x1e03a8710300540886, 0x1f43a87103a0540886, 0x1ec3c0710360600886, 0x1ec3d0710360680886, 0x1f43d07103a0680886, 0x1e03b0730300580986, 0x1f83b07303c0580986, 0x1f03c0730380600986, 0x1dc3b07402e0580a06, 0x1f43b87403a05c0a06, 0x1f43e07403a0700a06, 0x1dc3b07502e0580a86, 0x1ec3c0760360600b06, 0x1ec3d0760360680b06, 0x1f83d87603c06c0b06, 0x1fc3e87703e0740b86, 0x1fc3f07703e0780b86, 0x1fc3d87803e06c0c06, 0x1fc3e07803e0700c06, 0x1fc3d07903e0680c86, 0x1fc3e07903e0700c86, 0x1fc3f07903e0780c86, 0x1fc3d87a03e06c0d06, 0x1fc3e87a03e0740d06, 0x1fc3f07b03e0780d86, 0x1fc3e87c03e0740e06, 0xc8188300440841006, 0xe0188300500841006, 0xe8188300540841006, 0xdc1903004e0881006, 0xe4190300520881006, 0xd01983004808c1006, 0xe01983005008c1006, 0xe41983005208c1006, 0xdc1a03004e0901006, 0xe81a0300540901006, 0xe81c8300540a41006, 0xd41903104a0881086, 0xec190310560881086, 0xe01a8310500941086, 0xf41a83105a0941086, 0xec1c0310560a01086, 0xec1d0310560a81086, 0xf41d03105a0a81086, 0xdc1a83204e0941106, 0xe41a8320520941106, 0xf81b83205c09c1106, 0xf81c83205c0a41106, 0xf81d83205c0ac1106, 0xd81a03304c0901186, 0xf01a0330580901186, 0xe01b0330500981186, 0xf81b03305c0981186, 0xf01c0330580a01186, 0xf01c8330580a41186, 0xf81c83305c0a41186, 0xdc1b03404e0981206, 0xe81b0340540981206, 0xf41b83405a09c1206, 0xf41d03405a0a81206, 0xf41e03405a0b01206, 0xdc1b03504e0981286, 0xe01b0350500981286, 0xf41b83505a09c1286, 0xf01c0350580a01286, 0xf01c8350580a41286, 0xf41e03505a0b01286, 0xf81b83605c09c1306, 0xec1c0360560a01306, 0xec1d0360560a81306, 0xf81d83605c0ac1306, 0xfc1e83705e0b41386, 0xfc1d83805e0ac1406, 0xfc1e03805e0b01406, 0xfc1e03905e0b01486, 0xfc1d83a05e0ac1506, 0xfc1e83a05e0b41506, 0xfc1e83c05e0b41606, 0x108208400440841006, 0x120208400500841006, 0x128208400540841006, 0x11c2104004e0881006, 0x124210400520881006, 0x1102184004808c1006, 0x1202184005008c1006, 0x1242184005208c1006, 0x11c2204004e0901006, 0x128220400540901006, 0x128248400540a41006, 0x1142104104a0881086, 0x12c210410560881086, 0x120228410500941086, 0x1342284105a0941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1342504105a0a81086, 0x11c2284204e0941106, 0x124228420520941106, 0x1382384205c09c1106, 0x1182204304c0901186, 0x130220430580901186, 0x1382304305c0981186, 0x130240430580a01186, 0x130248430580a41186, 0x11c2304404e0981206, 0x128230440540981206, 0x1342384405a09c1206, 0x1342504405a0a81206, 0x1342604405a0b01206, 0x11c2304504e0981286, 0x120230450500981286, 0x130240450580a01286, 0x1342604505a0b01286, 0x12c240460560a01306, 0x1382584605c0ac1306, 0x13c2584805e0ac1406, 0x188308600440841006]
private def coreWords_11 : List Nat := [0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1a4310600520881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1b43286105a0941086, 0x1ac340610560a01086, 0x1ac350610560a81086, 0x1b43506105a0a81086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1b83486205c0a41106, 0x1b83586205c0ac1106, 0x1983206304c0901186, 0x1b0320630580901186, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0340630580a01186, 0x1b0348630580a41186, 0x19c3306404e0981206, 0x1a8330640540981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x1a0330650500981286, 0x1b0340650580a01286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1ac340660560a01306, 0x1ac350660560a81306, 0x1b83586605c0ac1306, 0x1bc3606805e0b01406, 0x1bc3606905e0b01486, 0x1bc3586a05e0ac1506, 0x1bc3686a05e0b41506, 0x1bc3686c05e0b41606, 0x1c8388700440841006, 0x1e0388700500841006, 0x1e8388700540841006, 0x1dc3907004e0881006, 0x1d03987004808c1006, 0x1e03987005008c1006, 0x1e43987005208c1006, 0x1dc3a07004e0901006, 0x1e83a0700540901006, 0x1e03a8710500941086, 0x1f43a87105a0941086, 0x1dc3a87204e0941106, 0x1d83a07304c0901186, 0x1f03a0730580901186, 0x1e03b0730500981186, 0x1f83b07305c0981186, 0x1f03c0730580a01186, 0x1dc3b07404e0981206, 0x1e83b0740540981206, 0x1f43b87405a09c1206, 0x1f43d07405a0a81206, 0x1ec3c0760560a01306, 0x1ec3d0760560a81306, 0x1f83d87605c0ac1306, 0x1fc3e87705e0b41386, 0x1fc3d87805e0ac1406, 0x1fc3e07805e0b01406, 0x148288500640c41806, 0x160288500700c41806, 0x168288500740c41806, 0x15c2905006e0c81806, 0x164290500720c81806, 0x150298500680cc1806, 0x160298500700cc1806, 0x164298500720cc1806, 0x15c2a05006e0d01806, 0x1682a0500740d01806, 0x1542905106a0c81886, 0x16c290510760c81886, 0x1602a8510700d41886, 0x1742a85107a0d41886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x15c2a85206e0d41906, 0x1642a8520720d41906, 0x1782b85207c0dc1906, 0x1782c85207c0e41906, 0x1582a05306c0d01986, 0x1702a0530780d01986, 0x1602b0530700d81986, 0x1782b05307c0d81986, 0x1702c0530780e01986, 0x1782c85307c0e41986, 0x15c2b05406e0d81a06, 0x1682b0540740d81a06, 0x1742b85407a0dc1a06, 0x1742d05407a0e81a06, 0x1742e05407a0f01a06, 0x15c2b05506e0d81a86, 0x1602b0550700d81a86, 0x1742b85507a0dc1a86, 0x1702c0550780e01a86, 0x1702c8550780e41a86, 0x1742e05507a0f01a86, 0x1782b85607c0dc1b06, 0x1782d85607c0ec1b06, 0x17c2d85807e0ec1c06, 0x17c2e05807e0f01c06, 0x17c2e05907e0f01c86, 0x17c2f05907e0f81c86, 0x17c2e85a07e0f41d06, 0x17c2f05b07e0f81d86, 0x17c2e85c07e0f41e06, 0x188308600640c41806, 0x1a0308600700c41806, 0x1a8308600740c41806]
private def coreWords_12 : List Nat := [0x19c3106006e0c81806, 0x1a4310600720c81806, 0x190318600680cc1806, 0x1a0318600700cc1806, 0x1a4318600720cc1806, 0x19c3206006e0d01806, 0x1a8320600740d01806, 0x1943106106a0c81886, 0x1ac310610760c81886, 0x1a0328610700d41886, 0x1b43286107a0d41886, 0x1ac340610760e01886, 0x1ac350610760e81886, 0x1b43506107a0e81886, 0x19c3286206e0d41906, 0x1a4328620720d41906, 0x1b83386207c0dc1906, 0x1b83486207c0e41906, 0x1b83586207c0ec1906, 0x1983206306c0d01986, 0x1b0320630780d01986, 0x1a0330630700d81986, 0x1b83306307c0d81986, 0x1b0340630780e01986, 0x1b0348630780e41986, 0x1b83486307c0e41986, 0x19c3306406e0d81a06, 0x1a8330640740d81a06, 0x1b43386407a0dc1a06, 0x1b43506407a0e81a06, 0x1b43606407a0f01a06, 0x19c3306506e0d81a86, 0x1a0330650700d81a86, 0x1b0340650780e01a86, 0x1b0348650780e41a86, 0x1b43606507a0f01a86, 0x1b83386607c0dc1b06, 0x1ac340660760e01b06, 0x1b83586607c0ec1b06, 0x1bc3686707e0f41b86, 0x1bc3586807e0ec1c06, 0x1bc3606807e0f01c06, 0x1bc3506907e0e81c86, 0x1bc3606907e0f01c86, 0x1bc3706907e0f81c86, 0x1bc3586a07e0ec1d06, 0x1bc3686a07e0f41d06, 0x1bc3706b07e0f81d86, 0x1bc3686c07e0f41e06, 0x1c8388700640c41806, 0x1e0388700700c41806, 0x1e8388700740c41806, 0x1dc3907006e0c81806, 0x1d0398700680cc1806, 0x1e0398700700cc1806, 0x1e4398700720cc1806, 0x1dc3a07006e0d01806, 0x1e83a0700740d01806, 0x1e83c8700740e41806, 0x1ec390710760c81886, 0x1ec3c0710760e01886, 0x1ec3d0710760e81886, 0x1f43d07107a0e81886, 0x1e43a8720720d41906, 0x1f83c87207c0e41906, 0x1f83d87207c0ec1906, 0x1d83a07306c0d01986, 0x1f03a0730780d01986, 0x1e03b0730700d81986, 0x1f83b07307c0d81986, 0x1f03c0730780e01986, 0x1f03c8730780e41986, 0x1dc3b07406e0d81a06, 0x1e83b0740740d81a06, 0x1f43b87407a0dc1a06, 0x1f43d07407a0e81a06, 0x1f43e07407a0f01a06, 0x1dc3b07506e0d81a86, 0x1f03c8750780e41a86, 0x1f43e07507a0f01a86, 0x1ec3c0760760e01b06, 0x1ec3d0760760e81b06, 0x1f83d87607c0ec1b06, 0x1fc3e87707e0f41b86, 0x1fc3f07707e0f81b86, 0x1fc3d87807e0ec1c06, 0x1fc3d07907e0e81c86, 0x1fc3f07907e0f81c86, 0x1fc3d87a07e0ec1d06, 0x1fc3e87a07e0f41d06, 0x1fc3f07b07e0f81d86, 0x1fc3e87c07e0f41e06, 0x148288500841042006, 0x160288500901042006, 0x168288500941042006, 0x15c2905008e1082006, 0x1502985008810c2006, 0x1602985009010c2006, 0x1682a0500941102006, 0x1542905108a1082086, 0x16c290510961082086, 0x1602a8510901142086, 0x1742a85109a1142086, 0x16c2d0510961282086, 0x15c2a85208e1142106, 0x1782b85209c11c2106, 0x1782c85209c1242106, 0x1782d85209c12c2106, 0x1582a05308c1102186, 0x1602b0530901182186, 0x1782b05309c1182186, 0x1702c0530981202186, 0x1782c85309c1242186, 0x15c2b05408e1182206, 0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1702c0550981202286, 0x1742e05509a1302286, 0x17c2d85809e12c2406, 0x17c2e05809e1302406]
private def coreWords_13 : List Nat := [0x1a0308600901042006, 0x1a8308600941042006, 0x19c3106008e1082006, 0x1a03186009010c2006, 0x1a8348600941242006, 0x1943106108a1082086, 0x1ac310610961082086, 0x1a0328610901142086, 0x1ac340610961202086, 0x1ac350610961282086, 0x1b43506109a1282086, 0x1983206308c1102186, 0x1b0320630981102186, 0x1b83306309c1182186, 0x1b0340630981202186, 0x1b0348630981242186, 0x19c3306408e1182206, 0x1a8330640941182206, 0x1b43386409a11c2206, 0x1b43606409a1302206, 0x19c3306508e1182286, 0x1a0330650901182286, 0x1b0340650981202286, 0x1b0348650981242286, 0x1b43606509a1302286, 0x1b83386609c11c2306, 0x1ac340660961202306, 0x1b83586609c12c2306, 0x1bc3606809e1302406, 0x1bc3686c09e1342606, 0x1c8388700841042006, 0x1e4390700921082006, 0x1e03987009010c2006, 0x1e43987009210c2006, 0x1e03a8710901142086, 0x1dc3a87208e1142106, 0x1f83d87209c12c2106, 0x1d83a07308c1102186, 0x1f03a0730981102186, 0x1f03c0730981202186, 0x1e03b0750901182286, 0x1f03c0750981202286, 0x1f43e07509a1302286, 0x188308600a41442806, 0x19c310600ae1482806, 0x1a4310600b21482806, 0x190318600a814c2806, 0x194310610aa1482886, 0x1ac310610b61482886, 0x1a0328610b01542886, 0x1ac350610b61682886, 0x1b4350610ba1682886, 0x19c328620ae1542906, 0x1b8338620bc15c2906, 0x1b8348620bc1642906, 0x1b8358620bc16c2906, 0x198320630ac1502986, 0x1b8330630bc1582986, 0x19c330640ae1582a06, 0x1b4350640ba1682a06, 0x1b4360640ba1702a06, 0x1b4360650ba1702a86, 0x1b8338660bc15c2b06, 0x1ac350660b61682b06, 0x1b8358660bc16c2b06, 0x1bc3686a0be1742d06, 0x1bc3686c0be1742e06, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa81001a0200280006, 0x88108120220080086, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0xac1081b02202c0086, 0xb41081d0220340086, 0x94110150240140106, 0x9c1101702401c0106, 0xac1101b02402c0106, 0xb81101e0240380106, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0x9c1281702a01c0286, 0xa01281802a0200286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0xac1301b02c02c0306, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0xac1401b03002c0406, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0xac1501b03402c0506, 0xb41501d0340340506, 0xbc1501f03403c0506, 0xb81581e0360380586, 0xbc1581f03603c0586]
private def coreWords_14 : List Nat := [0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xd0180140200100006, 0xe0180180200200006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0xec1881b02202c0086, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0xec1901b02402c0106, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xd81a81602a0180286, 0xe01a81802a0200286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xf41a81d02a0340286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0xec1d01b03402c0506, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0xf81d81e0360380586, 0xfc1d81f03603c0586, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x104200110200040006, 0x108200120200080006, 0x120200180200200006, 0x124200190200240006, 0x1282001a0200280006, 0x108208120220080086, 0x114208150220140086, 0x120208180220200086, 0x1282081a0220280086, 0x12c2081b02202c0086, 0x1342081d0220340086, 0x114210150240140106, 0x11c2101702401c0106, 0x124210190240240106, 0x12c2101b02402c0106, 0x1382101e0240380106, 0x118218160260180186, 0x120218180260200186, 0x1302181c0260300186, 0x1382181e0260380186, 0x118220160280180206, 0x11c2201702801c0206, 0x1282201a0280280206, 0x1302201c0280300206, 0x1342201d0280340206, 0x1182281602a0180286, 0x11c2281702a01c0286, 0x1202281802a0200286, 0x1242281902a0240286, 0x1302281c02a0300286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x12c2401b03002c0406, 0x1302401c0300300406, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x12c2501b03402c0506, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x1382581e0360380586, 0x13c2581f03603c0586, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2701f03c03c0706, 0x144280110200040006, 0x148280120200080006, 0x14c2801302000c0006, 0x150280140200100006, 0x148288120220080086, 0x154288150220140086, 0x160288180220200086, 0x1682881a0220280086, 0x1742881d0220340086, 0x154290150240140106]
private def coreWords_15 : List Nat := [0x15c2901702401c0106, 0x164290190240240106, 0x1782901e0240380106, 0x1782981e0260380186, 0x15c2a01702801c0206, 0x1682a01a0280280206, 0x1702a01c0280300206, 0x15c2a81702a01c0286, 0x1702a81c02a0300286, 0x1742a81d02a0340286, 0x15c2b01702c01c0306, 0x1602b01802c0200306, 0x1682b01a02c0280306, 0x1782b01e02c0380306, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x17c2b81f02e03c0386, 0x16c2c01b03002c0406, 0x1702c01c0300300406, 0x17c2c01f03003c0406, 0x1682c81a0320280486, 0x1702c81c0320300486, 0x1782c81e0320380486, 0x17c2c81f03203c0486, 0x16c2d01b03402c0506, 0x1742d01d0340340506, 0x17c2d01f03403c0506, 0x1782d81e0360380586, 0x17c2d81f03603c0586, 0x1742e01d0380340606, 0x17c2e01f03803c0606, 0x17c2e81f03a03c0686, 0x17c2f01f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xcc1802304000c0006, 0xd0180240400100006, 0xdc1802704001c0006, 0xe0180280400200006, 0xe4180290400240006, 0xe81802a0400280006, 0xc8188220420080086, 0xd4188250420140086, 0xe0188280420200086, 0xe81882a0420280086, 0xec1882b04202c0086, 0xf41882d0420340086, 0xd4190250440140106, 0xdc1902704401c0106, 0xe4190290440240106, 0xec1902b04402c0106, 0xf81902e0440380106, 0xd0198240460100186, 0xd8198260460180186, 0xe0198280460200186, 0xe4198290460240186, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe81a02a0480280206, 0xf01a02c0480300206, 0xf41a02d0480340206, 0xd81a82604a0180286, 0xe01a82804a0200286, 0xe41a82904a0240286, 0xf01a82c04a0300286, 0xf41a82d04a0340286, 0xdc1b02704c01c0306, 0xe01b02804c0200306, 0xe81b02a04c0280306, 0xec1b02b04c02c0306, 0xf81b02e04c0380306, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xec1c02b05002c0406, 0xf01c02c0500300406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0xec1d02b05402c0506, 0xf41d02d0540340506, 0xf81d82e0560380586, 0xf41e02d0580340606, 0x104200210400040006, 0x108200220400080006, 0x10c2002304000c0006, 0x110200240400100006, 0x11c2002704001c0006, 0x120200280400200006, 0x1282002a0400280006, 0x108208220420080086, 0x114208250420140086, 0x120208280420200086, 0x1282082a0420280086, 0x12c2082b04202c0086, 0x1342082d0420340086, 0x114210250440140106, 0x11c2102704401c0106, 0x12c2102b04402c0106, 0x1382102e0440380106, 0x110218240460100186, 0x118218260460180186, 0x120218280460200186, 0x1302182c0460300186, 0x1382182e0460380186, 0x118220260480180206, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1182282604a0180286, 0x11c2282704a01c0286, 0x1202282804a0200286, 0x1242282904a0240286, 0x1302282c04a0300286, 0x1342282d04a0340286, 0x1202302804c0200306, 0x1282302a04c0280306, 0x12c2302b04c02c0306, 0x1382302e04c0380306]
private def coreWords_16 : List Nat := [0x1382382e04e0380386, 0x1302402c0500300406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x12c2502b05402c0506, 0x1342502d0540340506, 0x1382582e0560380586, 0x1342602d0580340606, 0x184300210400040006, 0x188300220400080006, 0x18c3002304000c0006, 0x190300240400100006, 0x1a0300280400200006, 0x1a4300290400240006, 0x1a83002a0400280006, 0x188308220420080086, 0x194308250420140086, 0x1a0308280420200086, 0x1a83082a0420280086, 0x1b43082d0420340086, 0x194310250440140106, 0x1a4310290440240106, 0x1ac3102b04402c0106, 0x1b83102e0440380106, 0x190318240460100186, 0x1a0318280460200186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x198320260480180206, 0x19c3202704801c0206, 0x1a83202a0480280206, 0x1b03202c0480300206, 0x1b43202d0480340206, 0x1983282604a0180286, 0x19c3282704a01c0286, 0x1a03282804a0200286, 0x1a43282904a0240286, 0x1b03282c04a0300286, 0x1b43282d04a0340286, 0x1a03302804c0200306, 0x1a83302a04c0280306, 0x1ac3302b04c02c0306, 0x1b83302e04c0380306, 0x1b43382d04e0340386, 0x1b83382e04e0380386, 0x1ac3402b05002c0406, 0x1b03402c0500300406, 0x1a83482a0520280486, 0x1b83482e0520380486, 0x1ac3502b05402c0506, 0x1b43502d0540340506, 0x1b83582e0560380586, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x148280320600080006, 0x14c2803306000c0006, 0x150280340600100006, 0x15c2803706001c0006, 0x160280380600200006, 0x1682803a0600280006, 0x148288320620080086, 0x154288350620140086, 0x160288380620200086, 0x1682883a0620280086, 0x16c2883b06202c0086, 0x1742883d0620340086, 0x15c2903706401c0106, 0x1782903e0640380106, 0x160298380660200186, 0x1702983c0660300186, 0x1782983e0660380186, 0x15c2a03706801c0206, 0x1682a03a0680280206, 0x1702a03c0680300206, 0x1742a03d0680340206, 0x1582a83606a0180286, 0x15c2a83706a01c0286, 0x1602a83806a0200286, 0x1642a83906a0240286, 0x1702a83c06a0300286, 0x1742a83d06a0340286, 0x1602b03806c0200306, 0x1682b03a06c0280306, 0x16c2b03b06c02c0306, 0x1782b03e06c0380306, 0x1782b83e06e0380386, 0x1702c03c0700300406, 0x17c2c03f07003c0406, 0x1682c83a0720280486, 0x1702c83c0720300486, 0x1782c83e0720380486, 0x17c2c83f07203c0486, 0x16c2d03b07402c0506, 0x1742d03d0740340506, 0x17c2d03f07403c0506, 0x1782d83e0760380586, 0x17c2d83f07603c0586, 0x1742e03d0780340606, 0x17c2e03f07803c0606, 0x17c2e83f07a03c0686, 0x17c2f03f07c03c0706, 0x188300320600080006, 0x190300340600100006, 0x1a0300380600200006, 0x1a4300390600240006, 0x1a83003a0600280006, 0x188308320620080086, 0x194308350620140086, 0x1a0308380620200086, 0x1a83083a0620280086, 0x1ac3083b06202c0086, 0x1b43083d0620340086, 0x194310350640140106, 0x1a4310390640240106, 0x1ac3103b06402c0106, 0x1b83103e0640380106, 0x190318340660100186, 0x1a0318380660200186, 0x1b03183c0660300186]
private def coreWords_17 : List Nat := [0x1b83183e0660380186, 0x19c3203706801c0206, 0x1a83203a0680280206, 0x1b03203c0680300206, 0x1983283606a0180286, 0x19c3283706a01c0286, 0x1a43283906a0240286, 0x1b03283c06a0300286, 0x19c3303706c01c0306, 0x1a03303806c0200306, 0x1a83303a06c0280306, 0x1b83303e06c0380306, 0x1b43383d06e0340386, 0x1b83383e06e0380386, 0x1bc3383f06e03c0386, 0x1b03403c0700300406, 0x1bc3403f07003c0406, 0x1a83483a0720280486, 0x1b03483c0720300486, 0x1b83483e0720380486, 0x1bc3483f07203c0486, 0x1ac3503b07402c0506, 0x1b43503d0740340506, 0x1bc3503f07403c0506, 0x1b83583e0760380586, 0x1bc3583f07603c0586, 0x1b43603d0780340606, 0x1bc3603f07803c0606, 0x1bc3683f07a03c0686, 0x1bc3703f07c03c0706, 0x148280420800080006, 0x14c2804308000c0006, 0x148288420820080086, 0x154288450820140086, 0x1742884d0820340086, 0x154290450840140106, 0x15c2904708401c0106, 0x1782904e0840380106, 0x158298460860180186, 0x160298480860200186, 0x1702984c0860300186, 0x1782984e0860380186, 0x15c2a04708801c0206, 0x1702a04c0880300206, 0x1702a84c08a0300286, 0x1602b04808c0200306, 0x1682b04a08c0280306, 0x1782b04e08c0380306, 0x1782b84e08e0380386, 0x17c2b84f08e03c0386, 0x16c2c04b09002c0406, 0x1702c04c0900300406, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x17c2c84f09203c0486, 0x16c2d04b09402c0506, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x1782d84e0960380586, 0x17c2d84f09603c0586, 0x1742e04d0980340606, 0x17c2f04f09c03c0706, 0x194308450820140086, 0x1a0308480820200086, 0x1ac3084b08202c0086, 0x1b43084d0820340086, 0x1b83104e0840380106, 0x1b03184c0860300186, 0x1b83184e0860380186, 0x19c3204708801c0206, 0x1a83204a0880280206, 0x1b03204c0880300206, 0x1983284608a0180286, 0x19c3284708a01c0286, 0x1a43284908a0240286, 0x1b03284c08a0300286, 0x19c3304708c01c0306, 0x1a83304a08c0280306, 0x1b83304e08c0380306, 0x1b43384d08e0340386, 0x1b83384e08e0380386, 0x1bc3384f08e03c0386, 0x1b03404c0900300406, 0x1bc3404f09003c0406, 0x1a83484a0920280486, 0x1b83484e0920380486, 0x1bc3484f09203c0486, 0x1ac3504b09402c0506, 0x1b43504d0940340506, 0x1b83584e0960380586, 0x1b43604d0980340606, 0x1bc3604f09803c0606, 0x184300510a00040006, 0x188300520a00080006, 0x18c300530a000c0006, 0x190300540a00100006, 0x188308520a20080086, 0x194308550a20140086, 0x1b43085d0a20340086, 0x1b83105e0a40380106, 0x1b83185e0a60380186, 0x198320560a80180206, 0x1b03205c0a80300206, 0x198328560aa0180286, 0x1b03285c0aa0300286, 0x1b43285d0aa0340286, 0x1ac3305b0ac02c0306, 0x1b83305e0ac0380306, 0x1b83385e0ae0380386, 0x1b03405c0b00300406, 0x1bc3405f0b003c0406, 0x1b83485e0b20380486, 0x1ac3505b0b402c0506, 0x1b83585e0b60380586, 0x1b43605d0b80340606, 0x1bc3605f0b803c0606, 0x1bc3705f0bc03c0706, 0xc4180210400440806, 0xc8180220400480806, 0xcc1802304004c0806]
private def coreWords_18 : List Nat := [0xd0180240400500806, 0xdc1802704005c0806, 0xe0180280400600806, 0xe4180290400640806, 0xe81802a0400680806, 0xc8188220420480886, 0xd4188250420540886, 0xe0188280420600886, 0xe81882a0420680886, 0xec1882b04206c0886, 0xf41882d0420740886, 0xd4190250440540906, 0xec1902b04406c0906, 0xf81902e0440780906, 0xd0198240460500986, 0xd8198260460580986, 0xe0198280460600986, 0xf01982c0460700986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe81a02a0480680a06, 0xf01a02c0480700a06, 0xf41a02d0480740a06, 0xd81a82604a0580a86, 0xdc1a82704a05c0a86, 0xe41a82904a0640a86, 0xf01a82c04a0700a86, 0xf41a82d04a0740a86, 0xdc1b02704c05c0b06, 0xe01b02804c0600b06, 0xe81b02a04c0680b06, 0xec1b02b04c06c0b06, 0xf81b02e04c0780b06, 0xfc1b82f04e07c0b86, 0xf01c02c0500700c06, 0xfc1c02f05007c0c06, 0xf01c82c0520700c86, 0xec1d02b05406c0d06, 0xf41d02d0540740d06, 0xfc1d82f05607c0d86, 0xf41e02d0580740e06, 0xfc1e02f05807c0e06, 0xfc1e82f05a07c0e86, 0x104200210400440806, 0x108200220400480806, 0x10c2002304004c0806, 0x110200240400500806, 0x11c2002704005c0806, 0x120200280400600806, 0x1282002a0400680806, 0x108208220420480886, 0x114208250420540886, 0x120208280420600886, 0x1282082a0420680886, 0x1342082d0420740886, 0x114210250440540906, 0x110218240460500986, 0x118218260460580986, 0x118220260480580a06, 0x11c2202704805c0a06, 0x1282202a0480680a06, 0x1302202c0480700a06, 0x1342202d0480740a06, 0x1182282604a0580a86, 0x1202282804a0600a86, 0x1302282c04a0700a86, 0x1202302804c0600b06, 0x1282302a04c0680b06, 0x1342382d04e0740b86, 0x13c2382f04e07c0b86, 0x1302402c0500700c06, 0x1302482c0520700c86, 0x1342502d0540740d06, 0x1342602d0580740e06, 0x1c4380210400440806, 0x1c8380220400480806, 0x1cc3802304004c0806, 0x1dc3802704005c0806, 0x1e0380280400600806, 0x1e83882a0420680886, 0x1e0398280460600986, 0x1f83982e0460780986, 0x1dc3a02704805c0a06, 0x1d83a82604a0580a86, 0x1ec3b02b04c06c0b06, 0x1f83b02e04c0780b06, 0x1fc3b82f04e07c0b86, 0x1fc3c02f05007c0c06, 0x1fc3c82f05207c0c86, 0x1f43e02d0580740e06, 0x1fc3e02f05807c0e06, 0x1fc3e82f05a07c0e86, 0x1fc3f02f05c07c0f06, 0x144280310600440806, 0x14c2803306004c0806, 0x150280340600500806, 0x15c2803706005c0806, 0x160280380600600806, 0x148288320620480886, 0x154288350620540886, 0x160288380620600886, 0x1682883a0620680886, 0x16c2883b06206c0886, 0x1742883d0620740886, 0x154290350640540906, 0x15c2903706405c0906, 0x158298360660580986, 0x160298380660600986, 0x1702983c0660700986, 0x1582a0360680580a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86, 0x1702a83c06a0700a86, 0x1742a83d06a0740a86, 0x1682b03a06c0680b06, 0x1782b03e06c0780b06, 0x1702c03c0700700c06, 0x1742d03d0740740d06, 0x1742e03d0780740e06]
private def coreWords_19 : List Nat := [0x17c2e03f07807c0e06, 0x17c2e83f07a07c0e86, 0x1cc3803306004c0806, 0x1d0380340600500806, 0x1e0380380600600806, 0x1e83803a0600680806, 0x1c8388320620480886, 0x1e0388380620600886, 0x1f43883d0620740886, 0x1d0398340660500986, 0x1e0398380660600986, 0x1f03983c0660700986, 0x1f83983e0660780986, 0x1e83a03a0680680a06, 0x1f03a03c0680700a06, 0x1d83a83606a0580a86, 0x1e43a83906a0640a86, 0x1e83b03a06c0680b06, 0x1ec3b03b06c06c0b06, 0x1fc3b83f06e07c0b86, 0x1fc3c03f07007c0c06, 0x1e83c83a0720680c86, 0x1f03c83c0720700c86, 0x1fc3d03f07407c0d06, 0x1fc3e03f07807c0e06, 0x1fc3e83f07a07c0e86, 0x1fc3f03f07c07c0f06, 0x144280410800440806, 0x150280440800500806, 0x160280480800600806, 0x1682804a0800680806, 0x148288420820480886, 0x154288450820540886, 0x1742884d0820740886, 0x15c2904708405c0906, 0x16c2904b08406c0906, 0x150298440860500986, 0x158298460860580986, 0x15c2a04708805c0a06, 0x1702a04c0880700a06, 0x1582a84608a0580a86, 0x15c2a84708a05c0a86, 0x1682b04a08c0680b06, 0x1742b84d08e0740b86, 0x1702c04c0900700c06, 0x1742e04d0980740e06, 0x1e83884a0820680886, 0x1d83a0460880580a06, 0x1dc3a04708805c0a06, 0x1d83a84608a0580a86, 0x1dc3a84708a05c0a86, 0x1e03b04808c0600b06, 0x1ec3b04b08c06c0b06, 0x1f83b04e08c0780b06, 0x1f83b84e08e0780b86, 0x184300310600841006, 0x188300320600881006, 0x19c3003706009c1006, 0x1a0300380600a01006, 0x1a83003a0600a81006, 0x188308320620881086, 0x194308350620941086, 0x1a0308380620a01086, 0x1a83083a0620a81086, 0x1b43083d0620b41086, 0x194310350640941106, 0x1a4310390640a41106, 0x1b83103e0640b81106, 0x190318340660901186, 0x198318360660981186, 0x1a0318380660a01186, 0x1b03183c0660b01186, 0x198320360680981206, 0x1a83203a0680a81206, 0x1b03203c0680b01206, 0x1b43203d0680b41206, 0x1a03283806a0a01286, 0x1b03283c06a0b01286, 0x1a03303806c0a01306, 0x1a83303a06c0a81306, 0x1b43603d0780b41606, 0x1c4380310600841006, 0x1c8380320600881006, 0x1cc3803306008c1006, 0x1d0380340600901006, 0x1dc3803706009c1006, 0x1e0380380600a01006, 0x1e0388380620a01086, 0x1e83883a0620a81086, 0x1f43883d0620b41086, 0x1d0398340660901186, 0x1e0398380660a01186, 0x1e4398390660a41186, 0x1d83a0360680981206, 0x1e83a03a0680a81206, 0x1f03a03c0680b01206, 0x1f43a03d0680b41206, 0x1d83a83606a0981286, 0x1e43a83906a0a41286, 0x1e03b03806c0a01306, 0x1f83b03e06c0b81306, 0x1f43b83d06e0b41386, 0x184300410800841006, 0x1a0300480800a01006, 0x1a83004a0800a81006, 0x188308420820881086, 0x1a0308480820a01086, 0x1a83084a0820a81086, 0x194310450840941106, 0x19c3204708809c1206, 0x1a83204a0880a81206, 0x1b03204c0880b01206, 0x1b43204d0880b41206, 0x1983284608a0981286, 0x1a03284808a0a01286, 0x1a83304a08c0a81306, 0x1b03404c0900b01406, 0x1b03484c0920b01486, 0x1ac3504b0940ac1506, 0x1b43504d0940b41506]
private def coreWords_20 : List Nat := [0x1d0380440800901006, 0x1e4390490840a41106, 0x1d83a0460880981206, 0x1f03a04c0880b01206, 0x1d83a84608a0981286, 0x190300540a00d01806, 0x1a0308580a20e01886, 0x1a83085a0a20e81886, 0x1ac3085b0a20ec1886, 0x1b43085d0a20f41886, 0x190318540a60d01986, 0x19c320570a80dc1a06, 0x1a0330580ac0e01b06, 0x1bc3405f0b00fc1c06, 0x1b43505d0b40f41d06, 0x188300520a01082006, 0x188308520a21082086, 0x194308550a21142086, 0x194310550a41142106, 0x19c310570a411c2106, 0x1ac3105b0a412c2106, 0x1b83105e0a41382106, 0x190318540a61102186, 0x1a0318580a61202186, 0x1a0328580aa1202286, 0x1b43385d0ae1342386, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x3b05606c0584, 0x3c0580700604, 0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x400400400004, 0x410420440084, 0x420440480104, 0x4304604c0184, 0x440480500204, 0x4504a0540284, 0x4604c0580304, 0x4704e05c0384, 0x480500600404, 0x490520640484, 0x4a0540680504, 0x4b05606c0584, 0x4c0580700604, 0x4d05a0740684, 0x4e05c0780704, 0x4f05e07c0784, 0x500600400004, 0x510620440084, 0x520640480104, 0x5306604c0184, 0x540680500204, 0x5506a0540284, 0x5606c0580304, 0x5706e05c0384, 0x580700600404, 0x590720640484, 0x5a0740680504, 0x5b07606c0584, 0x5c0780700604, 0x5d07a0740684, 0x5e07c0780704, 0x5f07e07c0784, 0x500800400004, 0x510820440084, 0x520840480104, 0x5308604c0184, 0x540880500204, 0x5508a0540284, 0x5608c0580304, 0x5708e05c0384, 0x580900600404, 0x590920640484, 0x5a0940680504, 0x5b09606c0584, 0x5c0980700604, 0x5d09a0740684, 0x5e09c0780704, 0x5f09e07c0784, 0x600600800004, 0x610620840084, 0x620640880104, 0x6306608c0184, 0x640680900204, 0x6506a0940284, 0x6606c0980304, 0x6706e09c0384, 0x680700a00404, 0x690720a40484, 0x6a0740a80504, 0x6b0760ac0584, 0x6c0780b00604, 0x6d07a0b40684, 0x6e07c0b80704, 0x6f07e0bc0784, 0x600800800004, 0x610820840084, 0x620840880104, 0x6308608c0184, 0x640880900204, 0x6508a0940284, 0x6608c0980304, 0x6708e09c0384, 0x680900a00404, 0x690920a40484, 0x6a0940a80504, 0x6b0960ac0584, 0x6c0980b00604, 0x6d09a0b40684]
private def coreWords_21 : List Nat := [0x6e09c0b80704, 0x600a00c00004, 0x610a20c40084, 0x620a40c80104, 0x630a60cc0184, 0x640a80d00204, 0x650aa0d40284, 0x660ac0d80304, 0x670ae0dc0384, 0x680b00e00404, 0x690b20e40484, 0x6a0b40e80504, 0x6b0b60ec0584, 0x6c0b80f00604, 0x6d0ba0f40684, 0x6e0bc0f80704, 0x6f0be0fc0784, 0x600a01000004, 0x610a21040084, 0x620a41080104, 0x630a610c0184, 0x640a81100204, 0x650aa1140284, 0x660ac1180304, 0x670ae11c0384, 0x680b01200404, 0x6a0b41280504, 0x6b0b612c0584, 0x6c0b81300604, 0x6d0ba1340684, 0x6e0bc1380704, 0x6f0be13c0784, 0x700600800804, 0x710620840884, 0x720640880904, 0x7306608c0984, 0x740680900a04, 0x7506a0940a84, 0x7606c0980b04, 0x780700a00c04, 0x7a0740a80d04, 0x7c0780b00e04, 0x7d07a0b40e84, 0x7e07c0b80f04, 0x7f07e0bc0f84, 0x700800800804, 0x710820840884, 0x720840880904, 0x7308608c0984, 0x740880900a04, 0x7508a0940a84, 0x7608c0980b04, 0x7708e09c0b84, 0x780900a00c04, 0x7a0940a80d04, 0x7c0980b00e04, 0x7d09a0b40e84, 0x7f09e0bc0f84, 0xf01c0340500901001c03005006004000c, 0xf01c0340600a01201c03005006008000c, 0xf01802c0500901001c03005008008000c, 0xf01c0340600b01001c0300500800c000c, 0xe01a0300580a01201802804006008008c, 0xf01c0340600b01001c0300500800c010c, 0x1f03c0740d01903005c0b015026044080c, 0xfe2782, 0x10013c1f83, 0x9f0fe4003, 0x1010fa2703, 0x809021381f04, 0x8089d0fa4084, 0x1030f62683, 0x819041341e84, 0x8189b0f64104, 0x1050f22603, 0x828990f24184, 0x1070ee2583, 0x8390812c1d84, 0x1090ea2503, 0x7e1782, 0x13e0bc0f83, 0x5f07e4f83, 0x9f9400b80f04, 0x9f85d07a5004, 0x1410761683, 0xa09420b40e84, 0xa085b0765084, 0xa19440b00e04, 0xa18590725104, 0x14506e1583, 0xa29460ac0d84, 0xa285706e5184, 0x14706a1503, 0x7e1782, 0x1bc0bc0f83, 0x5f07e6f03, 0x1bd07a1703, 0xde9be0b80f04, 0xde85d07a6f84, 0x1bf0761683, 0xdf9c00b40e84, 0xdf85b0767004, 0x1c10721603, 0xe09c20b00e04, 0xe08590727084, 0x1c306e1583, 0xe19c40ac0d84, 0xe29c60a80d04, 0xe38530667204, 0x1c90621403, 0x3a0682, 0x27a0380683, 0x1d0369e83, 0x13da7c0380684, 0x13d81d0369f04, 0x27d0320583, 0x13ea7e0300584, 0x13e81902e9f84, 0x13fa800300584, 0x13f81902ea004]
private def coreWords_22 : List Nat := [0x28102a0483, 0x140a820280484, 0x140815026a084, 0x141a840280484, 0x141815026a104, 0x28501a0283, 0x142a860180284, 0x14280d016a184, 0x143a880180284, 0x14380d016a204, 0x2890120103, 0x144a8a0100104, 0x14480900aa284, 0x28b00e0083, 0x145a8c00c0084, 0x145807006a304, 0x146a8e0100104, 0x14680900aa384, 0x147a9000c0084, 0x147807006a404, 0x29107a0e83, 0x148a920780e84, 0x14883d076a484, 0x149a940780e84, 0x14983d076a504, 0x2950720d83, 0x14a83906ea584, 0x14b83906ea604, 0x29906a0c83, 0x3e0402, 0x33803c0403, 0x1f022ce03, 0x33903a0083, 0x19cb3a0380084, 0x19c81d006ce84, 0x33b0360183, 0x19db3c0340184, 0x19d81b00ecf04, 0x33d02a0303, 0x19eb3e0280304, 0x19e81501acf84, 0x33f0260283, 0x19fb400240284, 0x19f813016d004, 0x1a0b4203c0404, 0x1a081f022d084, 0x34301e0003, 0x1a1b4401c0004, 0x1a180f002d104, 0x1a2b460280304, 0x1a281501ad184, 0x1a3b480240284, 0x1a3813016d204, 0x1a4b4a0340184, 0x1a481b00ed284, 0x1a5b4c0380084, 0x1a581d006d304, 0x1a6b4e01c0004, 0x1a680f002d384, 0x34f07e0c03, 0x1a7b5007c0c04, 0x1a783f062d404, 0x35107a0883, 0x1a8b520780884, 0x1a883d046d484, 0x3530760983, 0x1a9b540740984, 0x1a983b04ed504, 0x35506a0b03, 0x1aa83505ad584, 0x3570660a83, 0x1abb580640a84, 0x1acb5a07c0c04, 0x35b05e0803, 0x1ad82f042d704, 0x1ae83505ad784, 0x1afb600640a84, 0x1b0b620740984, 0x1b183d046d904, 0x1b282f042d984, 0x3670be1403, 0x3e0402, 0x3f603c0403, 0x1f022fd83, 0x3f703a0183, 0x1fbbf80380184, 0x1fb81d00efe04, 0x3f90360083, 0x1fcbfa0340084, 0x1fc81b006fe84, 0x3fb0320583, 0x1fdbfc0300584, 0x1febfe0300584, 0x3ff02a0283, 0x1ffc000280284, 0x1ff8150170004, 0x4010260303, 0x200c020240304, 0x20081301b0084, 0x201c0403c0404, 0x20181f0230104, 0x40501e0003, 0x20280f0030184, 0x203c080240304, 0x20381301b0204, 0x204c0a0280284, 0x2048150170284, 0x40b0120103, 0x205c0c0100104, 0x20580900b0304, 0x206c0e0380184, 0x207c100100104, 0x20780900b0404, 0x208c120340084, 0x20881b0070484, 0x20980f0030504, 0x41507e0c03, 0x20ac1607c0c04, 0x41707a0983, 0x20bc180780984]
private def coreWords_23 : List Nat := [0x20b83d04f0604, 0x4190760883, 0x20cc1a0740884, 0x41b0720d83, 0x20dc1c0700d84, 0x20ec1e0700d84, 0x41f06a0a83, 0x3e0382, 0x4f403c0383, 0x1f01f3d03, 0x27acf60380684, 0x27a81d0373d84, 0x27bcf80380684, 0x27b81d0373e04, 0x4f90320103, 0x27ccfa0300104, 0x27c81900b3e84, 0x4fb02e0203, 0x27dcfc02c0204, 0x27d8170133f04, 0x4fd02a0303, 0x27ecfe0280304, 0x27e81501b3f84, 0x27fd000240284, 0x27f8130174004, 0x5010220003, 0x280d020200004, 0x2808110034084, 0x281d0403c0384, 0x28181f01f4104, 0x282d060280304, 0x28281501b4184, 0x283d080240284, 0x2838130174204, 0x284d0a02c0204, 0x2848170134284, 0x50b00e0083, 0x285d0c00c0084, 0x2858070074304, 0x286d0e0300104, 0x287d1000c0084, 0x2878070074404, 0x288d120200004, 0x2888110034484, 0x51307e0b83, 0x289d1407c0b84, 0x51507a0e83, 0x28ad160780e84, 0x28a83d0774584, 0x28bd180780e84, 0x28b83d0774604, 0x5190720903, 0x28c83904b4684, 0x51b06e0a03, 0x5f203c0383, 0x1f01f7c83, 0x5f30320203, 0x2f9df40300204, 0x2f98190137d04, 0x5f502e0103, 0x2fadf602c0104, 0x2fa81700b7d84, 0x5f702a0283, 0x2fbdf80280284, 0x2fb8150177e04, 0x5f90260303, 0x2fcdfa0240304, 0x2fc81301b7e84, 0x5fb0220003, 0x2fddfc0200004, 0x2fd8110037f04, 0x2fedfe03c0384, 0x2fe81f01f7f84, 0x2ffe000240304, 0x2ff81301b8004, 0x300e020280284, 0x3008150178084, 0x301e040300204, 0x3018190138104, 0x302e0602c0104, 0x30281700b8184, 0x303e080200004, 0x3038110038204, 0x60907e0b83, 0x304e0a07c0b84, 0x30483f05f8284, 0x60b0720a03, 0x305e0c0700a04, 0x3058390538304, 0x60d06e0903, 0x306e0e06c0904, 0x30683704b8384, 0x60f06a0a83, 0x307e100680a84, 0x6110660b03, 0x308e120640b04, 0x309e140600804, 0x30ae1607c0b84, 0x30be180640b04, 0x30ce1a0680a84, 0x30d8390538704, 0x30e83704b8784, 0x30fe200600804, 0x6210be1383, 0x3e0002, 0x6b003c0003, 0x1f003ac03, 0x6b103a0183, 0x358eb20380184, 0x35881d00fac84, 0x6b30360083, 0x359eb40340084, 0x35981b007ad04, 0x6b50320103, 0x35aeb60300104, 0x35a81900bad84, 0x6b702e0203, 0x35beb802c0204, 0x35b817013ae04, 0x6b90220383]
private def coreWords_24 : List Nat := [0x35ceba0200384, 0x35c81101fae84, 0x35debc0200384, 0x35d81101faf04, 0x35eebe02c0204, 0x35e817013af84, 0x35fec00380184, 0x35f81d00fb004, 0x360ec20300104, 0x36081900bb084, 0x361ec40340084, 0x36181b007b104, 0x362ec603c0004, 0x36281f003b184, 0x6c707e0803, 0x363ec807c0804, 0x36383f043b204, 0x6c907a0983, 0x364eca0780984, 0x36483d04fb284, 0x6cb0760883, 0x365ecc0740884, 0x6cd0720903, 0x36683904bb384, 0x367837053b404, 0x368ed20600b84, 0x369ed40600b84, 0x36a837053b584, 0x36b83d04fb604, 0x36c83904bb684, 0x36dedc0740884, 0x36eede07c0804, 0x6df0be1003, 0x3e0002, 0x76e03c0003, 0x1f003db83, 0x76f03a0083, 0x3b7f700380084, 0x3b781d007dc04, 0x7710360183, 0x3b8f720340184, 0x3b881b00fdc84, 0x7730320203, 0x3b9f740300204, 0x3b9819013dd04, 0x77502e0103, 0x3baf7602c0104, 0x3ba81700bdd84, 0x77702a0483, 0x3bbf780280484, 0x3bcf7a0280484, 0x77b0220383, 0x3bdf7c0200384, 0x3bd81101fdf04, 0x3bef7e0200384, 0x3be81101fdf84, 0x3bff800180284, 0x3bf80d017e004, 0x3c0f820180284, 0x3c080d017e084, 0x3c1f840300204, 0x3c1819013e104, 0x3c281b00fe184, 0x3c3f8802c0104, 0x3c4f8a0380084, 0x3c481d007e284, 0x3c5f8c03c0004, 0x3c581f003e304, 0x78d07e0803, 0x3c6f8e07c0804, 0x3c683f043e384, 0x78f07a0883, 0x3c7f900780884, 0x7910760983, 0x3c883b04fe484, 0x7930720a03, 0x3c9839053e504, 0x3caf9606c0904, 0x79706a0c83, 0x3cbf980680c84, 0x3ccf9a0680c84, 0x79b0620b83, 0x3cd83105fe704, 0x3ce83105fe784, 0x3cffa00580a84, 0x3d0fa20580a84, 0x3d1839053e904, 0x3d283b04fe984, 0x3d3fa806c0904, 0x3d4faa0780884, 0x3d583f043eb04, 0x7ad0be1003]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21 ++ coreWords_22 ++ coreWords_23 ++ coreWords_24
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 203493888 0 ps150 [] 2972 c150_fullinput = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 203493888 0 ps150 [] 2972 c150_fullinput, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x2e45a8951482105001, 0x2e45a8a411c2105008, 0x3a024200d, 0x3200c5e0ae1480106013, 0x3a044202e, 0x33c618180240185030, 0xd61842584a09010820871a8, 0x6b8d4128248440140240208207, 0xb213c2a016028008620a, 0xf41a898120228521f, 0x8b0fe1ac3274, 0x8d0fe1b43278, 0xd4178180200185294, 0x35c678180240185295, 0x2603c1b0300440406297, 0x314128940a8050529e, 0x1aa3142c046030018629f, 0x1901e01432a4, 0xd51922584a0901142104101e038048b310, 0x6c0b89210c2005350, 0x9d12e22442012014010735c, 0xcf1b03180c012020018736e, 0x1642484303c0705383, 0xae13c2c0180240186385, 0x5912c250410800a81087386, 0x17134260450880340607397, 0x3a0142399, 0x7e0bc078339c, 0x13625c4c018024018648e, 0x6a094180180200186497, 0x314128740a80505525, 0x3741e8ba1340685575, 0x2e4578760e8188557e, 0xbe12445084104128658e, 0x2603c6b0d0184040658f, 0xd91a83084b09410420075ff, 0x54088bc15c2905601, 0x1b230c5e0ae0380386604, 0x15e29c5a0961282086607, 0x5130240440860300187609, 0x3646a8bc15c290560a, 0x1ba3544c090030040660b, 0x6e83d1a815021034028008860d, 0x17c2388a1082085610, 0xaa13c2c0180200186612, 0x11e2784c018024040661c, 0xaa1782c01c0300406620, 0x5f0a610c4c08810c1607622, 0x1782704c0580380606624, 0x3641c8b41280505626, 0x33c178980b0060562a, 0xdc17818024018562c, 0x1782603e058038060662d, 0x3781782632, 0x13e2744182c0500986634, 0x3641c8940a8050563b, 0x790ba0e41e03a05c0780e01a0300580a012020038f642, 0xbf0be26042058030010764d, 0x8087d208268464f, 0x1032082683651, 0x3541a8ae11c0385652, 0xb71b4360650c81742e07655, 0x1b22f42e8391280506656, 0x2f05c03c0704693, 0x160240380500606066b4, 0x2f42e87807006056ec, 0x14280d016a2046ef, 0x2e42c8540680b81601401c0309712, 0x1783c0700780e01a0300580a012020038c719, 0xba1444d094110150679a, 0x1e01c1b03404405067c3, 0x1ba3446a01a02802067c8, 0x3141288608c01857cb, 0x2f42e8d40e805057cd, 0xb21344508410412867cf, 0x6b702e02c37fa, 0xba0ec1c83c05c0780e01a0300580a012020038e80e, 0x314128780b0060581b, 0x220144d098110060681c, 0x4e0941181e0340386822, 0xbe13c21838050098682c, 0x1e42e8590780e01b0300380680c016028040d830, 0xba1041d038034060683e, 0x37e5044d0980b4160683f, 0x5d0760bc1e0360440780e01a0300580a012020038f847, 0xf21d41e02e038038684c, 0xaa11c4708a1081286850, 0x5a85d0aa13c1e02e038038885c, 0x8189d0fa1ec4861, 0x174278740780d01701c0280389864, 0x5c8750ba1641e0340380508866, 0x9e0e41a8981201d02c018028040a867, 0x780e81c03405c0700d018028038a86c, 0x29507208438b9, 0x1f42c03c0700b80f01c0340600b014024038d90a, 0x2e8580740e01801a030040890b, 0x314128980b00605913, 0x5e85d0740e01801a030040891a, 0xfa1e43a0540841006950, 0x490bc1600f01c0300407952, 0x18a29c238250fc0786953, 0x1e03a0700c00e01a0300408954, 0x170120142c0500940607955, 0x2743e8580700605956, 0x2743e8790ee13c1c02e030038995b, 0x3c87c0780d81701c02c038895e, 0x4c8790ea1741e0340380508964, 0x27d032004396f, 0x1601e0380640b80f01c0340600b014024038d970, 0x17a2a4650c21142086971, 0x1ba30c4c0880300206972, 0x3c8750ba0e4178b809c0f00e018028038c973, 0x1e03805c0780e01a0300580a012020038c974, 0x2f0780e81c01e0380680c014024040b975, 0x27c0380683976, 0x1782a03403c0505977, 0x1d0320783978, 0x2c85406c0d0170160280388979, 0x3c85d0b21d01e0380640b80e018024038c989, 0x294228de0fc07859c9]
private def patchWords0_1 : List Nat := [0x2002782a1a, 0x1012042703a1d, 0xfa1d41c0300300406a20, 0x1030f64103a21, 0x1072102583a25, 0xfe1943304c0901186a36, 0x4e8980740e01801a0300408a47, 0xab1522f0570a61142104103c03c070ba49, 0x17c268240440805a57, 0xba1f01e03a0700b80e01a030038aa59, 0x148a940780e84a65, 0x1f43c8340440805a67, 0x1f43a83c05c0700c01001c0289a6a, 0xf21d42f87c0800b00f01c01c030aa6b, 0xf41d83e03c0600b0140240409a6c, 0xba1544c0901141606b3b, 0x314128be0fc0785b49, 0xf21d45e0ae1481b86b61, 0x2e83a0700780e01a0300500901001c028cb64, 0x33b0360143b9c, 0xad1682a03d0740d01807b9d, 0x13e214660c818c2206b9e, 0x2ec568720c81805b9f, 0x1662bc5a0961282086ba0, 0x1722b4510640c41806ba1, 0x808990fa1e44ba2, 0x440287a0e81a05ba3, 0x2fc5288c1102185ba4, 0x17e28c5308c1102186ba5, 0x2cc578760e01885ba6, 0x2fc568640c41805ba7, 0x17e2945706e0d81a06ba8, 0x2f4508da1b03285ba9, 0x16a29c5006e0c81806baa, 0x3e0542bab, 0x640189c11c2305bac, 0x1722d45006e0c81806bad, 0x6c0b8720cc1805bae, 0x17e294500680cc1806baf, 0xfa1e45a0a21401806bb0, 0x9d1322245a0a21402507bb1, 0x5d0780e01a01c0300507bb2, 0x1b63446e05c0a41106bb3, 0xba1541c0300300406bb4, 0x13e234520a21402106bb5, 0xfdd9c81900a0585bb6, 0x3641c8ae0dc0385bb7, 0x17e2ac4f88b14c2186bb8, 0x18e3146c01e0340606bb9, 0x3e85d0720e81a0220400780d018028040cbba, 0x3246181e0380485bbb, 0x2e8580780e01b03003c0700c016028040cbbc, 0x3741e8a81100205bbd, 0x3741e8980b00605bbe, 0x1562845e01e0380586bbf, 0x3741e8a00c00005bc0, 0x6fc2e8410720e85bc1, 0x18e3146a01e0340506bc2, 0x3741e8a21040085bc3, 0x1662a4510160200086bc4, 0x1ba2e42c83d1040086bc5, 0xfc128ac1502985bc6, 0x248170120142c04a0300488bc7, 0x17e09c4d0820780880f01a02c008abc8, 0x314128a610c0185bc9, 0x314128ac1180305bca, 0x3143f8251580305bcb, 0x2a8170120142c0500300188bcc, 0x5d05e0f01c03204c0800f01c0340600a012020038fbcd, 0x2e42c8740680505bce, 0x314128a60cc0185bcf, 0x2e82f0780e01b01e0380680c016028040cbd0, 0x1e03806c0b80e01802c0388bd1, 0x6c83906a08c108740c41808bd2, 0x4c8790780d81701c02c0388bd3, 0x13a1f43c8570780e01b01c030058abd4, 0x2f42e8740680505bd5, 0xfa1d42e8390f01600f018028040abd6, 0x2e42e8590780d81701c02c0389bd7, 0x6c83906a08c108540841008bd8, 0x2543a8b00600405bd9, 0x9d0fa1d41a0300280407bda, 0x2743e8500600405bdb, 0x9d0fa1e41c0340300507bdc, 0x2f43c86f0ba0e4188740b00b80c014020038dbdd, 0x7e0e80780d0160280487bde, 0x7d0ea1741c8780740780d018028040bbdf, 0x9d0fa1bc1c8350f41e03a0580a00680c014024040fbe0, 0x2f42e8700600405be1, 0x2743e87909e0e41e03a05c0780e01a0300580a0120200391be2, 0xba1443d0740340506be3, 0x6c8bd0ea1bc2e83906e1d817016028038cbe4, 0x2f42e8d80f00605be5, 0x6fca084f0760e42e03c0380589be6, 0x13c1c8940f01c02c0180280409be7, 0x4e87d0ea13c1c8780780e81701e0380680c0140200390be8, 0x7d0a00c00f01a0280407be9, 0x1221d43883d05e1f02a01c028038abea, 0x1d42e83c0700780e01a0300500901001c028dbeb, 0x6e87507a0d43c0540700b80c014020038cbec, 0x1e43a87c0480881001c01c0309bed, 0x2e83d06a1f03a03a0700700d018028040cbee, 0x4a8790ea1641c02e0300388bef, 0x2543a8ca0940285bf0, 0xba0fc2c0380600980d018020028abf1, 0x3b0700a80c0120200287bf2]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x30b81601e01c0300580a010018018b008, 0x4c87d0e21642a8030e81702203c0380600b0140200190131, 0x9d0fa1d40f8050060040d018028020b1bb, 0xba06c028030780600b014018018a1c1, 0x3e8750ba15441c2, 0x50060041e01a0300507207, 0xba0f40381e0380680c01401c020a241, 0x3d0f81702c01e0380680c01401c020b26c, 0x890fe1a43270, 0x61f01e01c0300580a010018018a310, 0x1c028030780605386, 0x3e8750ba0600b01402001883c4, 0xda1900680c01401c02073cc, 0x1782c0500700c05412, 0x60780e01a0300580a01001c020a456, 0xf40880700a1600f01801c0209458, 0x2201c0285c0b00f00f01801c020a45e, 0xd4128180200185497, 0x2e01c0280303004064e0, 0x13a1f4028740e00f00d0180280480600a010018e4fe, 0x3c87506a1f01e0180200188505, 0x9d0fa1c42f8580a00600b010018018b50d, 0x3541a8b01200405513, 0x17a2742e89812022841058030040a526, 0x780e01a0300500901001c0289538, 0xfa1741e8740b00700d018028020a57e, 0x720c44d0941101e83a0620b81382203c0740d0e57f, 0x17c2488a108208558e, 0x17a1742c83d0600a80d018028020a592, 0x1f43a85d0aa16055a5, 0x1b22744c88f1a830865ff, 0x344188740a80505604, 0xa7132254438751602a8520a21382403e064038058090100180193608, 0x1aa2743e8350b0060660f, 0x5d0060f00f01c0340600b01401c020b61a, 0x3a85d0b20f43e01e0380680c01401c020c61d, 0x2c85500e1701e01e0380680c01401c020c61f, 0x1f43a85907a0e42e01e0380680c01401c020d621, 0x9d0fa1d02c0540300507626, 0xf41c854084100562a, 0x1742a83d0721f03a05803c0700d018028020d62e, 0x1aa2f42e8350f00606636, 0xfe1b81c03405c0a00c01401c020a642, 0x5e89d0fa1743a058030050864c, 0x174038030780700d0180280209652, 0x1f42e8010b00f00f01c0340600a012010018d67b, 0x1642e03c05c0780e01601c0309681, 0x1fc3482a04808856b8, 0x4c8791b83384e07c03803886e4, 0x4e8950ba1542c01a028020870f, 0x43e0580780700d0180280480600a010018d711, 0x17a2e45a0340440806716, 0x2e42c88e05c0385719, 0x1c02803030040571a, 0xba1543c0700d4160671c, 0x4f8790ea0f42c0500940e00d018028020c71d, 0x17a1745c0540740d00d018028028a721, 0x3741e8940a80505743, 0x13a1f42e8980e016028018020018a74c, 0xea00c1e01c0300580a010018018a759, 0x2a84b3801702c03c0380600900c010018c774, 0xfe17c3a0580700d014018028020a777, 0x3541a86a094028577b, 0x3d0b81601c01e0380680c01401c020b782, 0x13220c3c89c0f80780e016018018a79f, 0x27c4e8890fa17c3c05803002097a3, 0xd4128b80f8150210400780700d018018018d7b0, 0xee1cc3c01a03002067c9, 0x5e8750ba1543e0580680700d0180280480600a01001907d1, 0x2c83d0f81701c01e0380680c01401c020c7d6, 0x1d42a8070b81601e01e0380680c01401c020d7dd, 0x750ba0f00f01c0340600a00e014020b7f9, 0x1bf07670037fd, 0x5f0ba1042c01a0300287804, 0xbe1643c03e0700a00f01c030020a805, 0xbd12a1745c09812012821018020018b80e, 0x38050060044823, 0x5f0b21d01f0380680a00f018028020b824, 0xb20f4038030f80700d018028020a828, 0x5389311209c580aa1382404703c0380600b012020019082a, 0x3e8750be1641e83e0700c00f01c030020c82d, 0x2f43e8750ba2e0280420800780d018028020d82f, 0x12a1e43a85f1382603e0700b01281e01c030058090100180192830, 0x591281e03806e0d41901a018028040b83c, 0x2f42e8590f01a8340180140209841, 0x3742f85907a1d01f03803c0680c01401c020d847, 0x13a1f42f85907a0d44803e0700a00f01c030020e848, 0x1362442889c1301682c0480780700c016024018e850, 0x1b22f42e8390e80506864, 0x550760e41885c09c1101e01e038048b865, 0xba1442a01a0280206867, 0x1f43881100a1d05868, 0x7a0c41c01a030020686a, 0x2403805006060586c, 0x2f42e8580740d00d018028028989f, 0xa61443d0780d016068a2, 0x13a1fc3e85d0aa1600d018028020a8a3, 0x2f43e85d0b20780d01802802098b5, 0x13a2645a0a214025068d8, 0x2d44e87d0f2154178740b00d81a022030038d90a, 0xe21943a05a0a81206911, 0xfa1e4380300440806925, 0x1bf076700394f, 0x1aa2f42e8350e00406951, 0x1f43a818020028595b, 0x4e87d1b03284c078030028895e, 0x1d43384e0941105970, 0x21c338ce09c0385973, 0xbd1742e00d0180140207974, 0x1f42c83d0220142e03803c0680c01401c020d975, 0x2744c85909e1702a01c02c0309979, 0x2643c8ce09c0385989, 0xf21d43e03c05c09069a1, 0x6a0943e0580780780e018010018a9d5, 0x780780e01a0300500901001c028aa2e, 0x9d0fa0043a03a0680780d018028048ba30, 0x5e8750ba1f03c0580740d00f01c0340600a0120200190a31, 0xbe12c6c0c818c1606a32, 0x5f0b21142e01c0180187a3d, 0x2f42e87a0740685a49]
private def patchWords1_1 : List Nat := [0x5d0aa13c2c0380600987a59, 0x9d0fa1d01c0340300507a6a, 0x1742a8180200285b64, 0x9d0fa1d42c0540300507ba0, 0x7b07e0c41787c0c80f00e018024018bbb1, 0x4a8751381f01e0260380188bb3, 0x2743e8751201502804a0841009bb7, 0xea1943c0180200186bbc, 0xd81940680c0120200287bcd, 0x2744881a0280205bd0, 0x2743e8d80b00605bd1, 0xf21b4380500841006bd3, 0x13a1f43c83905e2e03a04e030038abd7, 0xbd0ea1745c0780e012821018020018bbdd, 0xfa1d42e8390740780d018028040abdf, 0x2744c8540841005be0, 0x7a0c41701a01c0206be2, 0xea19c3e03c05c0906be4, 0x32c158880900205be6, 0x7a0c41a01a0280206be8, 0x1e83e0700780d0180200208bea, 0xa613c2a0360680886beb, 0x750be0f41d8390f81701701c0340600b00e018020fbec, 0xde19c3a0360680886bed, 0xdd0fe0f41d8390e80780d018028020bbee, 0x5f0b01401c0300540987bef, 0x2543a8ce09c0385bf1, 0xfa1e42e8590e81506bf3, 0x2543a8500600405bf4, 0x1d4378d81903180f0180200289bf5, 0x9d1342200d0180280207bf6, 0x3f84a0540284bf7, 0x2743e8740740d00d0180280289bf8, 0xaa0ec1c83105e1701e01e038048abf9, 0xfa1843c01a0300286bfa, 0x250740d00f01a0280207bfb, 0x2443884e05c0385bfc, 0xfa1e4368240440806bfd, 0x1742887a0e81a05bff, 0xfa1c43c01a0300206c00, 0x4e87d1301e01d0380340608c01, 0xb21542e03c05c0906c02, 0x1322044e01c02c0306c03, 0x17a2743e8790700606c04, 0xbd13a1f41d0380340607c05, 0xd917a2743e8750720507c06, 0x5e8b90fa1e44c07, 0x5f0ba12c2c0180100187c08, 0x2c42889a0740685c09, 0x27c2f8981101600d0180100189c0a, 0x5f0aa12c2c0180100187c0b, 0xbe1142c0180100186c0c, 0x1f43d0780e80680c0140140209c0d, 0x2704a0d00f01a0280207c0e, 0x790f81901e03605c0907c0f, 0xce1943a01e0340506c10, 0x4e87f0fa17c4c0740b00680c014010018cc11, 0x5e89d0fa1d42c85504e1701e01a030050cc12, 0x9d0fa1d42f85803c0680c014010018bc13, 0x6a09c2e04e0880f06c14, 0x1f43a8350d01701e01e0380680c014010018dc15, 0x3c85f0721f0380500841001e01c020030cc16, 0x96160280180200186c17, 0x2f43a8b01541e0380180200189c18, 0x9d0fa17c380580a00600b010018018bc19, 0x12c2385002c0405c1a, 0x1a85c09c1101e0180200188c1b]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x50060043008, 0x3a0042009, 0x13ea800300584131, 0xba054028580780680c012014018a135, 0x17c2c84507a0e40b81101e0240085c03c0680c0140240191184, 0xbe0e4018010b806061bb, 0xb01400c01001401861c1, 0x390780d80e01601801071d4, 0x2744c8b41442805207, 0x2f8150060042e044078060822d, 0x5f0b80f00f01c03406009010014018b267, 0x3f0700c00c01001401872cb, 0x5f0b21042e01c02c0307334, 0x9d1302280d018020028736f, 0x9d0f80f00f01c03005809010018018b373, 0xb91480d81a0300440800e00e014010b38d, 0xb81600780c010014018739e, 0x760cc3b0740d80d0639f, 0xdd1b43200d01802802073cd, 0x5f02a03c018010b80607462, 0xbe1641e83902a1700f01c0340600900e014010e491, 0x2f8590b80700b00e01801084b6, 0x3f06e0bc0a80d01200c0085c0a81402604808c0f01c01a03002934bd, 0x5d07a00c3e0580380600b010018018b503, 0xb81601e038038060650d, 0x3e83d00a00c0c0160200188511, 0xf41887a0e81a05515, 0xb8160260380380600b00e018010a520, 0x5f036054018010b80607526, 0x6c85b09e0e46205c0880f01601c024010c532, 0x27c4685f0b21100e0160180189536, 0x1e83b0a0138240460800b81000e014010c548, 0x7e128220420780c80f01c024018a551, 0x2d83f02a00c0085c0a8130240460780e01b01a0300390560, 0x9f69f40a803030058656a, 0xbe134620c2180110656b, 0x13a1f42f85003c0680c010014018a57a, 0xfa1e42e83d0b00700d018028020a57e, 0x6c85f0722704603c038030857f, 0x5f0b81682203c03c0700d01201c010b581, 0x1b43386407e0f80f81801c024040a5bc, 0x3f87d0ba1643c01802001885fd, 0xba0f42f05803004065fe, 0x13a1f43d88a0e00780d018020028a602, 0x9b1382180e0120180187603, 0x1e83e0340600b0140240408606, 0x2bc538961282085607, 0x27c468440841005608, 0x1f43885d0a21d0560a, 0x3305a0941c01e034060761b, 0xba0f41c8420800c06621, 0x3e87907a0e4466d, 0x7c0d80700b00e01801876b9, 0x4887b0e22703e01e03804886c1, 0xf21d42e8591301f83e06e0d01801c01e038060e6f3, 0x17c2e83d07200c0f01c0340600b014010018d70c, 0x2f45c8340440805716, 0x17c2e83d0700d00f01c0340600a00a010018d71d, 0x1f41e8390b014024018020020974b, 0x17a2643e8790ba2702c01e0380600b010018018e74c, 0x3d00a00c0c0160200187753, 0x4e87d0f61e42d0580340608758, 0x1cc3885a09c1205759, 0x981200780c0100140187778, 0xfa1d43404a0880e014026014010a780, 0x7a0f81c01a0300406785, 0x1742889a128220579a, 0x3f84c058030479f, 0x3742e83d0620e00d01802002897a4, 0xbe1742181801001867a7, 0x723382e0580a01382604808c0f01b0220380680c00e01401127ac, 0x2f8390360540085c0780780e018024010c7c8, 0x3f0f81b8360640780b877ce, 0x2f839036024018010b806087d1, 0x7a0e4168640c418067d7, 0x9d0fa0940a8740d015028034050080b7dd, 0x2f83f0f81c0330500941081e01c020018c80e, 0xfa0f43f0580380600b010018018a81f, 0x3c0640780e01200c0107823, 0xbe1742c83d0700d00e01a0300500600a010018e824, 0x1e87e0f41d01f038030040882a, 0x2821f42e85107a1e83a0620b00e0a82b, 0xfa1f83c01a0300406830, 0xb2134380620c0140683c, 0x1ba17c1e8440840e01a01a0300500600a010018e848, 0x4e87d0b614c1e03a0700c80e01a030048c84f, 0x2744c8340440805850, 0x82a1f83803003c0406865, 0x7d0ba0f41c81e0380680c014010018b871, 0x5d0bc0e01a01e030050787c, 0x660c41501a01c0286888, 0x4e87d1301e02c04a0300288895, 0xfe18c3e01c01801868a2, 0x7d0fc1e01f0340600780d018028048b8c4, 0x2b0780c80f01c02401878d8, 0xd117a1741887a0b406878d9, 0x3e85f0b613c068011d01602804c0900d81a0300440800d0180240294916, 0x3741e8780b0060591a, 0x13a1f43587003c0680c010014018a940, 0x3e87b0ba1442c0400780700d018020028c967, 0xcc1889a11c2205979, 0x5e8b913a26449ec, 0x1e9c00bc1601a01c0300408a0c, 0x2743e8f40a80d05a0e, 0x3f86907e09c4a23, 0x2fc2f88c0580305a24, 0x5407bf803c0705a25, 0x3d076094160100180187a26, 0x28030020404a31, 0x1fc3284c0901185a36, 0x1bf3801683a3c, 0x538271602a85107e0f81c01e01e038040ca4c, 0xfe1ac3a0540901006a4e, 0x1b02a03c048030020607abb, 0x7f0f21943e01c0180187b9d, 0x13a2444f03e0740d06ba8, 0x1f40a8050060f00d0180140189bb1, 0x9c1180700b00e0180187bb8, 0xbe1142e01c0180186bbc, 0xfc168440841005bd3]
private def patchWords2_1 : List Nat := [0x3e8790ba1644bdd, 0xbe10c2e01c0180186be7, 0x1f41e8390a8138240460800c01501a030028dbeb, 0x130061702601c02c0187bec, 0x3e0680780d0160280487bee, 0x9f11217c2c0180100187bf3, 0x5f0b20f41c85c06c0c01601c0340600900e014010fbf9, 0x1742c8941042005bfe, 0x4f85f1301600d0180100188c0a, 0x6e83d0760e42d0580340608c0b, 0x2f8580700a80c00a0100188c0d, 0xfa0f4088053780e00f01802c048ac11, 0x6e83f07a150210380680680c014020018cc16, 0x2744885a0a81205c18, 0xfe19c3104a0881086c19, 0x790fc1f00f01c02c0387c1c, 0xba1443d0780d01606c1d, 0x2f42e8980700605c1e, 0x3907c0f00f01c02c0387c1f, 0x37e1682c0380340606c20, 0x2f0580780780e01802c0388c21, 0xfc1388a1082085c22, 0x37e174208580340606c23, 0xf21843e01c02c0306c24, 0x2e42c88c0580305c25, 0xfe1ac3404808c1006c26, 0xbb17c2f00f01c02c0487c27, 0x831302400f0180200187c28, 0x13a244460340580a06c29, 0x7f0e81a02a04c0901007c2a, 0x27c4385f08e2085c2b, 0x1e8050061700c0160200188c2c, 0xdc1987a0dc1a05c2d, 0xfe1e4328340580a06c2e, 0x790c8180270440841007c2f, 0x7a0b41285a0a81201c018020018ac30, 0xbe134420821001086c31, 0x7a0842d0580940e06c32, 0x7d0ba1640d0180200187c33, 0x2e83d0b41601c01a0300408c34, 0xf21d43e05c09c1106c35, 0x5f8b40e81b01a02c0440808c36, 0x1ba3786c01a0300406c37, 0x6f8dd1961fc2f83d0800288c38, 0xdd1b03280d0180200287c39, 0xf40185c0380680c0100140189c3a, 0x7a0e4018400380680c010014018ac3b, 0x1742081a0300285c3c, 0x6fc2e85107a1501c01a0300289c3d, 0x1cc2e83d0f81681c01c03406009010014018dc3e, 0x1c8050060044c3f, 0x5f0ba1641e8350060e00f01c0340600b014010018fc40, 0x1742881a0280205c41, 0xf41c85c0800700d0180280480600a010018dc42, 0x7a0841c01a0300286c43, 0x1f4348500941085c44, 0xfa1e42c8440841001c0340380600b014018018ec45, 0x760cc1a0160280306c46, 0x6e85907a110210400700680c0160280480600a0100190c47, 0x3f07a0ac1c0180100187c48, 0x7d0e81a01d0340500807c49, 0x591a8310610c00841007c4a, 0x3282503e0680a00f0140140209c4b, 0x5b0b21342e01c0240107c4c, 0x5f0ba0f4018400700d00f01c0340600b014010018fc4d, 0xbe1741f83d0b00e00d018010018ac4e, 0x1f4348300540885c4f, 0xb61442e01c0240106c50, 0x2743e85a0740685c51, 0x3e8600a8140200340600808c52, 0x2743e84a0540285c53, 0x6fc4e87d0b40685c54, 0x7d0e81a02d0540901007c55, 0x9e170220360600880e01201c010ac56, 0xb214c278360680886c57, 0x510b81100e01201c0107c58, 0x2743e8f00a00c05c5b, 0x1ea2743e8150a00c06c5d, 0x590b81100e01601c0107c5e, 0x5c0880700b01201c0107c5f, 0x4c8791381f02e0440380108c63, 0x9d0fa0542a0500680c07c64, 0x1ba17c1e8d80a81382403e05c0780d01801c028ec65, 0x4e87d1301e02d0580340608c66, 0x1e4378360680885c67, 0x1ba3686c0580901180f01a030028ac69, 0x2743e8540680505c6b, 0x6e8d90b20e4128210841008c6c, 0x5f072044078090021702201e0340600a01200c010fc6d, 0x1f43c8540841005c6e, 0x720842e0560980f06c6f, 0x720d41e01c01c0106c71, 0xfa1e4210400440806c72, 0xfa0cc280480841001001a030028ac73, 0x13e83901601d4403c06c0700c014024010cc74, 0x7d0be13c1c8211d01e03005c0b01302403c06c0c0110180240293c75]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x190062f05701e0180107013, 0x10c1c8250f00605026, 0xfa1742c83904a1e03a068050060a126, 0xfe1f43885d08a1d06129, 0x7d022014018740d00507184, 0x2f80d0060042c03803c0608197, 0x2f8170060042c03803c0608199, 0x1f83903203c04851a6, 0xba12c3a0680c010061ad, 0x18010b806041bb, 0x7907e1f83901e02404071ce, 0x37a1f43c85f066054150240440800f00e00c010e1d5, 0x2f83d0060042c03803c06081d7, 0x3e8790be0cc0a8720780b0150240440780900e00c0110207, 0x1322704704c0901180f01c01c010a22d, 0x1fc81900207042bd, 0x3e8790b21541e02403801082c6, 0x2744483005408852fd, 0xbe00c0085c034060638d, 0xfc1287e0e41883005c0ac1402602603c0700900e014011139d, 0x7e01c3f07203c04863a5, 0xda18c3c01e03004863bf, 0x9f13a22c4805008c10073ec, 0x9d0fa3603c034030050745e, 0x2643c8ec0980b05462, 0x6e0cc4d08e1100b86472, 0x7d0720dc198740d00d07476, 0x17c2380a0080085477, 0x8e1143f07a0e81506482, 0x7e0942a04c0900d06491, 0x720944a08c0a81306492, 0x5f87d0f217c14026044080849f, 0x2743e84004000054a2, 0x3a1382404608007864aa, 0x5f09a1d0340600780a81201c014010b4b2, 0x17c2184805c0b01401802401894b3, 0xa613c2c04c06c0c016018024018a4bd, 0x790ee19c3602e0580a874be, 0x2f85d07a05c068010b00e00f018024010c4c0, 0xba0f40380303c0700d018028020a503, 0x720b4220420800906507, 0x17c2482a0480885511, 0x2f8030b80e00f01c0300580a012018010c520, 0x6a09c1e01c01c0106526, 0x3b406880080080552a, 0x2643c8e00800805536, 0x13e2744183f0460b0653a, 0x3e034253c, 0x3702e05a0880700d00c00c0109548, 0x640a80703c0105560, 0x14281e0300580a01202003805008008000c565, 0x5c8591782704205c0380108566, 0xfa1c43d05a0a81206568, 0x7e0ac340600901006569, 0x5f0a613c3806a0c41807572, 0x13a1f43c83f0b01281a028030028a578, 0x64068440841005581, 0x320142704c094078658c, 0x7c0c8760e818855ad, 0x2dc5983a05c0a055dd, 0x27a8150073f00e01a03001085e1, 0x2f84507e09445ee, 0x1e42f83d02a1d0390640c41802c0380580901101e02401115f8, 0x4907e0842204204808875ff, 0xdd07a3606403e0680780d018028020b60b, 0x1b8330b413824018024018861b, 0x4c048560a0108562b, 0x6c0285c098118562e, 0x991382300e01601c030763c, 0x1be3146404c0901186648, 0x6c098560a0130564a, 0x7428040060080564b, 0x36466844084100564c, 0x2743e8b0060040564d, 0x2743e8a2044008564e, 0xf81e02e0580380606657, 0x2744c8d41843005677, 0x5d0661d0360680b0130240380580a8b678, 0x1902603c3f0760e0078767b, 0x1d50007836a8, 0x3f0660a41e01c02c01076c0, 0x37c6684408410056ce, 0x334168de1b00f81c01e03004896db, 0xfc1987c0ec1b8360640780b096ed, 0x9d1202081802a044080771b, 0x2d07c0e00f01a0300487720, 0x1fc3584808c100574b, 0x18a2643c8250980306752, 0x3546881c01c0105773, 0x1342c04a0880680c0120140109774, 0x250fc1e83c07007c0e0777e, 0xba12c200340500806780, 0x640b8079f00785797, 0x2743e8a0040000579c, 0x32c6081e03805857ac, 0x1d03c00837ad, 0xe41281f0f006057b2, 0xdc1ac0780e01601801077b3, 0x1740a80d0120142c03c03002897d0, 0x3541a88608c01857da, 0x3e8790be1001402604408087dc, 0x320540480703c01067dd, 0xf20fc118210fc1c83402e0500780900e010000e7e7, 0x2e02c140260400186804, 0x3e02c280d, 0xc81503c020481f, 0xf21bc6b0d41841d06822, 0xb614c3806c0d4128685c, 0x1d03c0183874, 0x1f44e0440841001e02c0380309896, 0x1f03704c0901180f01c01c01098b4, 0x630f01c80f01802401878b8, 0x3a40486208408858c3, 0x3d06608c2704c0900b078c5, 0x3641c86208400858c9, 0x13e2541e88208810814026008008a8fd, 0x17c2288c11021858fe, 0x5e85d0a212c218300540888903, 0x3641c8bc138070590a, 0x14c2887a0dc1a05916]
private def patchWords3_1 : List Nat := [0xb913a1f42c855068050791c, 0x1e81302201c0285803c060892b, 0x4043e8b80700605931, 0x3741e83b0b41500d0180280289946, 0x360640681e0380186947, 0x5f0d4190310600881087968, 0x64078961082085981, 0x720940f8780b806069d5, 0x1902a0f01b02403c0707a14, 0x4a1701e03a0700780e01a030018aa30, 0x1fc8190380584a31, 0x13a1f41f83305e0641e01c02c010aa3f, 0x36024028500981186a42, 0x4307e0943a43, 0x790dc1a82704c0941107a44, 0x13e20c4602c0500986a45, 0xfc1284c0901185a70, 0x17c2483f04e0845aa4, 0xfa0fc138480500206aaa, 0x3641c8820840085abb, 0x360340f01c00c0086afc, 0x430b80f01601e0380307afd, 0x3f0f01c8350660700c87b33, 0x5c8590ae1340e0160280308b61, 0x790ea1f83906003c0487ba8, 0x3e89c0b81182201c00c0108bb3, 0xc80b00a0784bba, 0x5f0ba10c2c0380500987bd6, 0x2743e8da0b40685bd7, 0xbe1742087a0f01a86bf8, 0x5f07e094320620c01007bf9, 0xbe0fc0a8050b01401e03203c048ac06, 0x720f81a01e02c0500900e010000ac10, 0xea17c1f8251281e038054028010ac13, 0x2643c84c0580305c15, 0x7d0f2174380600841007c3f, 0x1b22743e8390840086c42, 0xf21f02604808c0780e01601c010ac45, 0xdc2d04e0900e00c0120140189c47, 0x1b43283e0740e05c56, 0x2643c8440480105c59, 0x1f43c85d0961085c5a, 0x2d04a0e00f01a0300487c5c, 0x4c88d0be1344c60, 0x991380700b00e0180107c61, 0x2643c8c40880105c62, 0x2643c8cc0980305c63, 0x5401cfc03c0700d01802c0109c65, 0xde87d0f21741e85a0940a88c66, 0x1b20e42e0420380086c68, 0x3d05609c1f01e02c0507c6a, 0x3e8790d21f81702c0540901101e02c040cc6c, 0x13e234220420080086c6d, 0x5d0a81201d0340500807c70, 0x5f0b611c2a0160280087c73, 0x17c2282c0500985c74, 0x2543a8440480105c75, 0xd91ac3100e0160080087c76, 0x3746c85d1841082001a0280089c77, 0x17cc0b80b0300105c78, 0x7a0d43c0700d40a86c79, 0x4f88907e09c4c7a, 0x1e42f8580700981201800c0109c7b, 0x9a10c2c01e0300486c7c, 0xbe10c280300580986c7e, 0x2a8430b01400e0180200188c80, 0x1742a87e07c0f01a01e0380509c81, 0x37066084130180100187c84]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x480100083002, 0x324148230780580900a0080089005, 0x13a1f46c03403005060ff, 0x1d208c0f81b0021a02403c014008a155, 0x2c81f1d01a02d04802c0088190, 0xf20fc3f07203c0486197, 0xff03e0240384808c10071aa, 0x1fe07c038720e01983003a05c0a0a1ab, 0x1f42e83d08410051d5, 0x3481f0080084200, 0x7d0f41e01d0380540a07207, 0x28c2186604c018521e, 0x560a80e81b8360680981208240, 0x810fe1843255, 0x830fe18c325d, 0x78071d03802704808c100827e, 0x2dc2b8780700605298, 0xfe16c160240180106299, 0x1f43d86d0720dc0f828008008929a, 0x34c1986c098030529d, 0x1bc3381602800852a0, 0x1b83405a09c1202001c02c03092a1, 0x3f83f0720b40181e03003082ad, 0x2401e010008430b, 0x13a1f46c034030050636e, 0x15c278180240185385, 0x8c2401e010008538c, 0x9d1b00f01a01c0300507391, 0xba1443a0680c0100639d, 0x1b43181e03004853bf, 0x7d02603c0687e0f006073d8, 0x3d87c0780b01201c0180108413, 0x13e8015000584415, 0x16c2984b03e0585418, 0x830fa18c1480f0fc0f81e01e038060b44d, 0x6107c0780c816012018008845e, 0x3e85d0b2270210380380608468, 0x3840088a0940a85491, 0x3e8790ba0fc12844080088849f, 0x28ad180780e844bc, 0x1642781602800854c6, 0xf819c0c01044d7, 0x5e85d06a2403a0540280408513, 0x3f8c2144008451a, 0xf4148700d4188553b, 0x5f06e1a03306009011816028018028b552, 0x1be3246b0160080086553, 0x3446481c0240105554, 0x3c81f0f81d8310160080088555, 0x9607c0c8fe0fc1e03306007c0e81c02e008008e558, 0x2f84d0500981000a008008855c, 0x16c2881c024010556c, 0x16c2081c02c030556d, 0x1e43081c02c030556e, 0x17e2b4520240440806589, 0xc120dc1987e0f41e06596, 0x6c0beb203c07055a9, 0x990fa1e43681f0780b075ac, 0x390fc1f03b07407c0d875d2, 0xf43f07a0bc16855e6, 0xfa1e43403405008065f8, 0xc91a43100e012014010761f, 0xb21042e01c02c0306649, 0x1742883a0680a05669, 0x3a0082672, 0x4e87d0e2184280400600808678, 0x3f8c8090020467b, 0x13a1f43d8540841001d0380540a0a6b0, 0x760841e01c02c03066d3, 0x7609c1e01c02c01066e4, 0xfc1184c0901185742, 0x1ec3081c02c0305744, 0x3241b82903c0580800c0080089746, 0x28c2189c0780705764, 0x2fc2f8820440085772, 0xf87e0f41e03803e070010877e, 0x5208c3e0720380486783, 0x19d81b02a04c4791, 0x540980703c0205793, 0x7c0b85a0b01285796, 0x2743e8b40680505799, 0xc91b83580f01c02c010779e, 0x28c2187c07807057ad, 0x1fc3380a00800857b1, 0x3e2a83f0780d81a83103e070008a7be, 0x1741e87e0f41e03805a0b00e097c1, 0x3ac058680900a057cf, 0x1fc1f82404408057d1, 0x28c2187807006057d4, 0x1010fa1ec37dc, 0x748090fc17847e7, 0xe40f8780e01a81b01600800897ec, 0x4e87d1101a00d01802802087ef, 0x1ec0f87c0e01b03303004c08097fe, 0x34f6a00c0380a, 0x790ba1442387a0d016824016028008b819, 0x2706c0880b014008008782c, 0x69e3f87807e0e00c06836, 0xbe164370680c01200b014018008a841, 0x390420f00e0160180107842, 0x1a783d052088484c, 0x2c83d1b82703c030038060884d, 0x1f4378680b0120230160280089859, 0x384008780b00e05861, 0xf61a4338160080086884, 0xba14420034050080689c, 0x7f1101a024040050080789e, 0xd41a0250480540a068a1, 0x6e83d062084380600a010088a7, 0x5e85d0f01a8340380540a088a9, 0xbd1682a01d03405008078b0, 0x2742e83d0621402504208008098bb, 0xac0f83605805858c1, 0x5d0901181c02804c08078c2, 0xfb03e06c0385008c10078c6, 0x2744485009410858cd, 0x30c1189c0b807058d1, 0x609c140b838e8, 0x3e85d0b20f448ee, 0x5e85d0b21243c0680700a088f5]
private def patchWords4_1 : List Nat := [0xbd1682881d03404408078fa, 0xfc1184c0901185902, 0xfe1a43100a008008692e, 0x3d0fc1e83c07007c0e0792f, 0x1e82b0e01a8310540901008934, 0x720b41b016008008693f, 0x5e85d0a212c3c0700d41888942, 0xf81881e0220380086944, 0x3741e8aa0d40285948, 0x7d03e1f83d0760e01a831032008008b94d, 0x1d02e078395a, 0xfc1380a0080085960, 0xbe10c640c61801006967, 0x1b87a0f01982d05808c0e0896d, 0x1ba3246b0160200086981, 0x2f42e89006004059b2, 0xf80900e1f82f04808c10089d5, 0x1f83c0660b00e01300a00800899e2, 0x2e42c8d60ec05859e4, 0x17c2480a00800859f7, 0xd90720dc0f81600800879ff, 0xf41981f0f01c03503602c0089a0d, 0x4f8870be11c4a14, 0x861700f01c0180186a16, 0x3e86d03e3802003c0580808a2c, 0x4b08207c3f07a0f00587a44, 0x33d02acf83a78, 0xc41481c0240105a8c, 0x1483c0480880b0120080088aa1, 0xf41a8780e01a85aaa, 0x27c4385f0922285aec, 0xf8760e81881c03204c0088af8, 0x5985305a08c360620180088afa, 0x3e83d0fc1e83c03a0700608b26, 0x12c2387e0ec0f81b00a0080089b63, 0x1be3246504a0881086b6f, 0x27c4484a0881085b70, 0x6a0c42e0440380106bb7, 0x7d0fc1d80f0160280407bd4, 0x1f43885a0a81205bfc, 0x1fc3384a0881085c19, 0xe41a81c01c0105c71, 0x3604c0f01c00c0086c77, 0x6a0c43e06e0c80f06c7b, 0x3546887c0dc1905c7d, 0xf81c8250440840780e012018018ac7f, 0x5e85d1b00f01a01c0300508c82, 0x1d4328580a01185c83, 0x850fe1943c85, 0x1222144403a0680a06c86, 0xe4168440841005c87, 0x7f20e81a0220280086c88, 0x13e21c400240440806c89, 0x1fc368240440805c8a, 0x9f1000a0130240440807c8b, 0x2d42a87c0780705c8c, 0x660a4110160200086c8d, 0xbe11c2502a0480886c8e, 0x1fc360680981202302a0480889c8f, 0xbf148288150240440807c90, 0x220141f03a0680786c91, 0x5c0981e0300105c92, 0x650d81982804c0901187c93, 0xbe16c238160080086c94, 0x7d0f41a00d0180280207c97, 0x8c0787e0f81d81e03203c0709c99, 0x5208c3f07c03c0706c9a, 0x19230c6e07e0f81c86c9c, 0xb41602401c0340206c9d, 0x3e87a0340600a00a0100088c9e, 0x3e04c2c9f, 0xfa18c3d01a0300206ca0, 0x17d40a81300e0605ca1, 0x660a42b0500840886ca2, 0x1f83e06e0380385ca3, 0x10c0087c0780700d0180280480600a010018dca5, 0x6e83d0720a42c0480300208ca6, 0x20228c3e8430700606ca7]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x7c1002, 0x13a1f42a0500680c06005, 0x3f840040000400b, 0x3c40889a0b40e8500e, 0x448500941102103e0780708016, 0x2c84f01e01c4018, 0x13a1f42a04a0680a86089, 0xf41881a028020508f, 0x4b0920703090, 0x7a09c1187a0d00e81c016028008a0d9, 0x20c4e03a03405850e5, 0x2704303a0340585102, 0x1742c83d0720c05111, 0x17a1fc348700500206137, 0x274458540901005149, 0x1a0142d0580940286155, 0x2f8680cc1802000a008008817a, 0x1f4358340500805186, 0x13e21c1f8820cc0186188, 0x2f43f85d054028518a, 0xbf1502981602804c080718d, 0x1122700e016024010618e, 0x1da38c7d03e0740e0618f, 0x1da2643c80d0800806190, 0xcc178560a01085191, 0x3f07a00c4103a0340587192, 0xbe1742182c0500986193, 0x2f42e8800400005194, 0x10618c4f03e0700606196, 0xde87c0b80704198, 0x5e09c0b014008008619e, 0x2e42c86c05803051a0, 0x2f8680cc0a01300a00800881a2, 0x2fc2f88805002051a3, 0x9f10608c470880580a071a4, 0xf619c3e01c02c01061a7, 0x7e08c4608810c0b061a9, 0x28951401031aa, 0xe88e11020041ab, 0x7f0f81081e02203800871ae, 0xdc1083e03406051b4, 0x4e03a03405841c3, 0x5f02601c0183c03405871c4, 0x1300e2504608801802071c7, 0x6e0841f01c03405861cc, 0x3c0580700b00e01801871cd, 0x6fc2e84103406051d0, 0xa41183e03804851f3, 0x320144e08e1180706200, 0x19138258470840380107265, 0x12e22c3581c02c0506272, 0x1642a83c05c090527e, 0x1f83d02600c1d01a02c018828b, 0xfc1f00e016024038628c, 0x28501aa20328d, 0xf01d01c0340300506292, 0x4c8790ee194318160080088293, 0xd61f83b01c02c050629a, 0x418880700b81401801c02082c2, 0xbc0e01a01c03005062cc, 0xbe11c1d03805c0a80b014008008a31f, 0x2e42c894068050532b, 0x1a8310880f81c01c0300108334, 0xba16c2985e02c0406351, 0x1741f83d0060e80d0160280209361, 0x7a0f81d01a02c0486367, 0x2e8470860f81d02e0300408394, 0x1902600c339a, 0x1642a81c01c01053b9, 0x27c4e88307e08c53c3, 0xa21240e01201c0106413, 0x2ec2f80f0062f0430260380589418, 0x13e2342e85b08e108642c, 0x1382081e022038008644d, 0x17409803138230440860340589459, 0x3f83f05a088445c, 0x9f10a20c3f89c0380580900e008008b45e, 0x1242181c0300405466, 0x7d0ba1644e0380380607468, 0x130740d014022034050746e, 0x2f42e89a0740685475, 0xba2784e03a0340586480, 0xfc1188c1102185482, 0x2784e01c02c0485486, 0x3d0120140181802c0187491, 0x17a174440280100086492, 0x1e8231182204303a0340608493, 0x17c2188c11021854b1, 0x2b42686204400854b2, 0x12623c4101602000864b9, 0x3f8a404801044ba, 0xf61f83e01c02c04864be, 0x1ec3b83204c08054c2, 0x28902202434c3, 0x2e42c86404801054c4, 0x174258740d018054c5, 0xde89c0b807044c7, 0xf81a01a02c04854c8, 0x3a8780700d01201802801084cb, 0x150262604408603002074d7, 0x289012a2834fa, 0xba1244808202000864fb, 0x1ec4f09c03805854fc, 0x2e8901041080d01402000884fd, 0x7c0f01d01a02c03864fe, 0x2f42e8d813006054ff, 0x4f8871381981e0260380188500, 0x2e8431182204301a0300408508, 0xf61cc3e01c02c030650b, 0x2e85b07e1f02003a0340580900e018010c514, 0x7f0f60fc3e04404c0700b012018010b548, 0x5d0bc0f81d0200340007552, 0x730f81b00e01601c0307556, 0xde87d0b20f44562, 0x16e2cc5c06e0d01801f03a0700a8a574, 0xfc1480a00800855ac, 0xa2124390640240106655, 0x2b45c0720c81883003e0740e097ee]
private def patchWords5 : List Nat := patchWords5_0
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x3200c5e0ae0180106002, 0x1061742181908c0486005, 0x1a22f42e8310f40686013, 0xb80307c0d00d0140180188016, 0x3c84f0b80f01c01c0340608089, 0x4688103406040dc, 0x2042784d01a03005060dd, 0x3d0fc0e81102002800870e5, 0x2444283a0680a050f1, 0x2fc1e82b0fc1081102002800890f9, 0x1f42485c0780700d01802c04890fa, 0x27c4e85d0860640b88007c0489106, 0x12223c400140240006108, 0x1e43185c09c130513a, 0x20c3185c0780705179, 0x1e41f87e0e40485197, 0x5f02e00c008580700607199, 0x3f07206404841a6, 0x5f8ad0be0f41081904400881c5, 0xf20fc3f07202404061ce, 0x5f07a00c0085807006071d7, 0x33c1786608c01851f4, 0xc8170240084200, 0x2644e08e0981202301c01c010922d, 0xa70be1542383e068050722e, 0x1741e8070380680c01401c0209241, 0xd80500c0084243, 0xbf13e17c150220140087247, 0x1742a8350bc0f80e01001c0289265, 0xbe1701e01c03406009010014018a267, 0x13e2042e8430280480800e018028a269, 0x7a1f02e0580380680c01401c020a26c, 0xf40b8030800f81a01a0280189271, 0x3e84900a00c2e01c02c0408272, 0xba0fc0183a034058628b, 0x20c3c8631582a05305809812023044048010d28f, 0xee1ac3f0780b01202301c02c050a291, 0x5f702b7e032ad, 0x5f8a313e20c42b1, 0xdd07a0ec2d04003400072bf, 0xf81d02e03403852d2, 0xf81e02e03803852d3, 0xf81b03002c04052d4, 0xf81c03003004052d5, 0xf81a03202804852d6, 0xf81c03203004852d7, 0xf81e03203804852d8, 0xf81b03402c05052d9, 0xf81d03403405052da, 0xf81e03603805852db, 0xf81d03803406052dc, 0x3e87a0b41080d01801000882de, 0x670ca18c3503a05c0a872eb, 0x17e27c660a00b81300e00c00c000a2f7, 0x4c0184e09812052fb, 0x1742183d0620043e04003401892ff, 0xa6124260360600b06300, 0x1782d04e034038530a, 0x48010008330b, 0x1782b05002c040530c, 0x1782c050030040530d, 0x1782a052028048530e, 0x1782c052030048530f, 0x1782b05402c0505311, 0x1782d0540340505312, 0x1782d0580340605313, 0x3e85c0b40f00e01a02c048832d, 0x1861ec6e0c80fc1f06334, 0x1ec39816020030533d, 0x1f83d06e0340385340, 0x1f83e06e0380385341, 0x1f83b07002c0405342, 0x1f83c0700300405343, 0x1f83a0720280485344, 0x1f83c0720300485345, 0x1f83e0720380485346, 0x1f83b07402c0505347, 0x1f83d0740340505348, 0x1f83e0760380585349, 0x1f83d078034060534a, 0x7e00c5e03a0340586361, 0x1010fe2701e02c0380307368, 0x4f88907e2082e03c038018836a, 0x13a1f01e01c03005809010018018a373, 0x27c478810ba1300a0100180289376, 0x6f8c31901f8360640180108377, 0x2784b09002c0405378, 0x2784c0900300405379, 0xba15426010018028637a, 0x2784c092030048537b, 0x2784e092038048537c, 0x2784b09402c050537d, 0x5085f0b61040e01a02c050837e, 0x2784e096038058537f, 0x2784d0980340605380, 0x13a1f43d84a0881080d018028020a382, 0x2c8490860704383, 0x1ba30c3d81d1901f8638c, 0x2743e8ba074068538d, 0xfc178239c, 0x1702c00c010014018639e, 0xfc0387e0e404853a5, 0x2f85e0ae03803853a6, 0x2f85b0b002c04053a7, 0x2f85c0b003004053a8, 0x2f85a0b202804853a9, 0x2f85c0b203004853aa, 0x2f85e0b203804853ab, 0x4f85f0862084002404408083ac, 0x2f85d0b403405053ad, 0x2f85e0b603805853ae, 0x2f85d0b803406053af, 0x3686303004843bf, 0x7c0e80d01802803863c4, 0xf43f0760e00f81c01a03004893c9, 0x6e8d10f81d03801c02804083cb, 0x1ec0e80d0fc1c853d3, 0xd619c3f01c02c05063d6, 0x3786d0ce03403853d7, 0x3786b0d002c04053d9]
private def patchWords6_1 : List Nat := [0x3786c0d003004053da, 0x3786a0d202804853db, 0x3786c0d203004853dc, 0x3786e0d203804853dd, 0x3786b0d402c05053de, 0x3786d0d403405053df, 0x3786e0d603805853e0, 0x3786d0d803406053e1, 0x720d81201600800863f1, 0x1d02604808c0f81a022028008940d, 0xe41a83e0380385418, 0xc0e01a0300580a01001c0209456, 0x1e81100e0142c01801c0208458, 0x2644081c02c030545e, 0x31c228430fc1f0390660780c812022008008d473, 0x174218130fc1f01e01a0300189480, 0x1cc3184e0981205485, 0x2e87c0e81c02d0580a80700d018028040c488, 0x29107a0c43490, 0x7fea043285d0a20540980f01a1f83e070038018e494, 0x3c8650c61742880f01a1502601c02c018c495, 0xca1743f07c0e01400e01a020018a49a, 0x2f85c07e0f006054a3, 0xbe0fc3e0700cc1401e01c020018a4a4, 0x742704808c10054aa, 0x5e07c0d00d01802804874bd, 0x5f0ba0f40b80d0021601c018024010b4c0, 0x3786c0be17006054c9, 0x67004024ca, 0x37c6187b0f21dc6407e0f806094d7, 0x6e8711b01f83e0780c8180270440840880e01802800904df, 0x7ec04024eb, 0x1741e8070060700d0180280209503, 0x1f22043f8190800806509, 0x7d0b61040185c0ac0f00e01a02c050b50f, 0xfa1541c85c0840f00e018028008a512, 0x7a0440285c0700680c01401c020a513, 0xb615c2e01c0240186514, 0xac1083e038058551c, 0xac240460800f81e01c02c048951e, 0xbb13a1fc3e85b0400007520, 0x1da1fc06801080080652a, 0xa51542881d030054088752e, 0xe01a0300500901001c0288538, 0x3786c09e1300605539, 0xba1602803e0700c015018010018a53c, 0x17c228cc190318553d, 0x2f8431903182c04c090100853e, 0x31c628d8034060553f, 0xbe10c6e0cc18c1706540, 0x3743c8cc18c1f03a0700cc0880e014020008d542, 0x27c4585f0862305544, 0x17a1744a0780300506548, 0xd61981702b0540a0130754c, 0x2743e8c0140000554d, 0x13a2642c884084100654e, 0xfc250440840f01901c0240189551, 0x5c0980307c0685555, 0x8089d0fa2301c02c0300308557, 0x21c3f83f1040185558, 0xf41a8290220141f0300340600a00e010018d559, 0xfa1f83d01a02c048655e, 0x6f43e83d084100555f, 0xc81500e0104560, 0x780e01a01c0300506564, 0x2850300580a01202003805008008000b565, 0x780e01a01c0300506576, 0x7f01a004260400580807577, 0x2743e85f0a00680c010014018957a, 0x194318ac14c1b03304c0901189585, 0x1e83907c0d00d0180280380600800c000c588, 0x640284e098128558c, 0x5f0a01081802a0440807596, 0xbe12c0e00800c00065a0, 0x2fc2f86204400855a5, 0x550b81300e00e01801875a6, 0xd817d6407045a9, 0x5e07c0d01801c02804075ad, 0x1742a8360600b00d01802402895d4, 0x3f03e0780d00d01802804885d5, 0x27c4e85f09a1102003e0780d01601c028030d5d6, 0x1d43283806009855d8, 0x3786707e0dc03855de, 0x2343684204400855e6, 0xfc1b02103a0680881001400c008a5ea, 0x6682d17c1f845ec, 0x3786e07e0f807055f3, 0x1b41288c0fc1101f03a01801095f5, 0x750da1f82103a0680880a00c008008b5f6, 0x2fc2f85d0861044408610011895fc, 0x1d222c3f8090940a86600, 0x3c84f0b80f01c0360380608601, 0x2743e87b1141c00d0180200289602, 0x1061b4318250fc1301f03a018010a607, 0xea0944607e0880d016014018010a609, 0x1ba0f46c0c807c0d00d018028020a60b, 0xc517e17c16825118030760d, 0x31c628d4034050560e, 0x15e2f85e01c02c0486611, 0x2fc2f8cc0d80305614, 0x1c0340600b01001c0300500800c010b615, 0x2f85d0960ac240460500808617, 0xba00c1e01c0340600b01401c020a61a, 0x750ba1641e87c0380680c01401c020b61d, 0x1c0340600b01001c0300500800c000b61e, 0x7c0e81c01c0340586624, 0x37c6284c0901185625, 0xdf1ba30c1187e0f80707628, 0x37c6284c090118562f, 0x18c3f07207c0e01801c0280489630, 0x1782c03e0700605637, 0x5f0aa1141c0300540987638, 0x511b4350670c80b41207639, 0x648c3038048463a, 0xedc000263b, 0xd60000263c, 0x2b0a812023040050080763d, 0x6282517c1f8463e, 0x2784803e060040563f, 0x2f85703e05c0385640]
private def patchWords6_2 : List Nat := [0x1782703e05c0385641, 0x1f83703e05c0385644, 0xd4158230981202303e0380489646, 0x2ac508bc0380585648, 0x3786d07e0f40685660, 0x2f85a07e0e80505663, 0x2f85e09e1380705666, 0x2fc4f85f08622043080090118966c, 0xf41085a0b0128566e, 0x3ac058880900a05673, 0x2f85b03e06c0585679, 0xfa1241c85c0780700c016028008a681, 0x6a0c41682804a0881087682, 0x4e87d0f60e81c01a0300408683, 0x1782803e0600405686, 0xbe13c0f83687, 0x1782903e064048568a, 0x2f85e03e078070568c, 0x1782a03e068050568d, 0x1782b03e06c058568f, 0xbe0fc0f83690, 0x2f85903e0640485691, 0x1782d03e0740685692, 0x5e0b80703693, 0x2f85e07e0f807056a7, 0x3aa0026a8, 0x490b81100e01602401076ba, 0x1f83803e06004056bc, 0xde17c1f836bd, 0x2f85d07e0f406856be, 0x2f85807e0e004056bf, 0x910f61c44e07c03804876c1, 0x1f83e03e07807056c2, 0x1f83a03e06805056c3, 0x1f83b03e06c05856c5, 0x1f83c03e07006056c7, 0x1f83d03e07406856c8, 0x2784e03e07807056c9, 0x2743e8b807006056cd, 0x2fc1389a1040f01101a02c00896d5, 0x4e87d07a0d44c0780b014086d7, 0x3786807e0e004056da, 0x6682d1bc3601f03803004886db, 0x760842e0560980f066e5, 0xb21040c8010b807066e6, 0x3145384704a1f856ee, 0x3786a07e0e805056ef, 0x34168404036f1, 0x5fdbfc03836f3, 0x7d0f41881d03405408876f5, 0x503a0803836f6, 0x5c008da1b032856f7, 0x2784a03e06805056f8, 0x1f42f87a0f01880d01801000896fa, 0x17c2286c0d019856fb, 0x2784c03e07006056fc, 0x3a06426fd, 0x528451bc1f84703, 0xbe40382706, 0x2f85d07a0e40181c0340600b014010018c70c, 0x9e8038270d, 0x2f85a03e068050570f, 0x3786809e1200405711, 0x2f0540680504712, 0x3786909e1240485717, 0x3786c05e0b00605718, 0x2f85d07a0e01a01c0340600a00a010018c71d, 0x3786c07e0f0060571e, 0x3786b07e0ec058571f, 0x5a0f81c01a0300486720, 0x3786907e0e40485721, 0x2f85c03e0700605722, 0x9e0bc0f83724, 0x6c5d8c0003726, 0x78bf180003727, 0xfa1401801a0280406728, 0x5907a1f02e0380380680c01401c020b72d, 0xfc1d00d0160280486739, 0x2f13c2401f014024040773f, 0x648370520580800c0080088746, 0x2f44c87d0f21744e0580380600b010018018d74c, 0xf00e01a0300500901001c0289755, 0xea1741e01c0340600a00e014020a756, 0x4e8590723602e0440780700c016028008c760, 0x3a86f1b0320630180200288767, 0x7d02a0146c0780cc1700e01a02c008b776, 0x1302400c0100140186778, 0xb913a1fc3e8591840087779, 0x5c8591b83585e05c038058877c, 0x2743e85f0220143c01a030008977d, 0x4e0941a01a028020677e, 0x17c2c87807c0e01401c0300209782, 0x1e83b07c0600b0140240408783, 0x7d0ea17c2c83d07c0e01801c030020b787, 0xa81300e0204793, 0x4a0e81a01a0280206796, 0xc81700f3e04797, 0x1923706b01c02c010679e, 0x658c103805847ac, 0x5e87d0ba1640d01802802087b0, 0xfa1741e8390380680c014010018a7b2, 0x1b83580e01601801067b3, 0xfa1f83c03e0680c00d018028048a7b6, 0x1762f85e01c02c04867be, 0x5a0941c01a03004867c3, 0x5f07206c0a8010b80f00e018024010b7c8, 0x4c0487e0ec1c057c9, 0xba1781c03403005067cc, 0x1062604801802001867d6, 0xa80f7f007047d8, 0xa8039f80700d01802c01087d9, 0xbe1742c83d06a00c1c01c0340600b014010018e7da, 0x780c80e01200c01067db, 0x18c098de1b03403f07c0e007097dd, 0xfe18c3402c05009867df, 0x7c0d00d01602804867e1, 0x6504a07c0d01401401402087e3, 0x3e06e0981202301c01c01087e4, 0x5e0b00f00e01802c03877e5, 0xf21f83e01c02c03867e7]
private def patchWords6_3 : List Nat := [0xa704e2c0550a20fc1f03803c038040b7ec, 0x7b0ce18c0987e0f807077ef, 0x3746d0d80b01202301a03002897f0, 0x720f81e01c02c03867f2, 0x2743e86b0e00680c01001401897f9, 0x1e43e04c0901180e01601c01097fe, 0x1f41e81100a6f01c01802c0489805, 0x7a0ac1383e02c0506806, 0x134218580300485808, 0xfa1f83b0160280406809, 0x1180f0fc1f03b03c064070880c, 0xc61e039018024018680d, 0x440283e0740d0580e, 0x17c1f81500a1602803c064048980f, 0x3d026044038050b00607811, 0x2e8550fc0f81e0340380508813, 0x861701e02c0380306814, 0x7d0f21a43f02e0580a81202202c040b815, 0x3246187e0f81c85817, 0xe41f03402c0500900e0100009819, 0x1902a020381f, 0x3a05c2823, 0xb8130300104824, 0x190160143825, 0x6c0681c00c0085829, 0x6c0c80d038018582d, 0x3a018282e, 0xa41187e0f8070582f, 0x6c0981c00c0085831, 0xf21d43f0720c00486832, 0x10c2e01c0180185833, 0x27d0b0140230400200187835, 0xba10c0087e0f81001e01a024018a836, 0xbd0f61cc3285d14418826046060088b847, 0x20c3184604c0185848, 0x1061dc338630fc1602301a030018a849, 0xf21cc2e87e0f81382401c02c048a84b, 0x27c4184c090118584c, 0x144260440620b01201f01c024008a84d, 0x2743e83305e0641e01c02c010984e, 0xdd1a20f46407e0f81c037064038040b84f, 0x5e8770de1743f0180280408851, 0x3d0720c43f0220280087853, 0x17c218cc190318585f, 0xbd0be174640220100087862, 0xa30be174298430380487865, 0x2f42e8620440085869, 0xbe12432062008008686b, 0x6f8c50be1144871, 0x6f8c50fc1f03203c0380108883]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2 ++ patchWords6_3
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x7b0fc1f03016, 0x1ec0687c0780705030, 0x3d80d00a1f03301c03406080dc, 0x7e0943e06c0cc0f060dd, 0x9d1202204003405c0a010018020018b0fc, 0xfe1943302c0500986137, 0xc41283e0340505153, 0x698c903a378415b, 0x363d1369e1ec3287e0300580a01001c030c169, 0x760943e06c0cc0f0616a, 0xbe124650c4184070616c, 0x3f85f0cc0b014026048010816d, 0xf60940980d0f81982e01c034060a16f, 0x17c6f07c0b80700d01802c0409172, 0xbe10c360660580986173, 0x3d06a09c250440140107177, 0x1f8360640180105178, 0x1287c0d81981e01a0300508181, 0x1ec1f83d0f81980e01a030010918c, 0xf41081a03002851a8, 0x3f83d04a08c3e0660b80f80e01a030010c1aa, 0xbd0ba0f41c84208008071ac, 0xfe1f01e02203800861ae, 0x3b06e0b41e01c02401871b1, 0x7f07e1982002400c00871bf, 0x1ec1f83d04a1f03301c03406091c0, 0x3d87707c0d01001a02c05081c5, 0xec1c03103c0480880e01201c010a1d3, 0x7b00e0143e0660c81781e01c034060b1e4, 0x7f07e0b431f5, 0x1741e81702601c0e01a03005091f6, 0x7b0be0fc3e0640780700d018028008b1fb, 0x1902e0083200, 0xb41281a030048522d, 0x7f07e09c33040048008722e, 0x13e2104103a0700a80b004004000a253, 0x1fc3385f0920705257, 0x20c3686304a1f82603e0180109259, 0x2fc368630be0fc128c2018008925f, 0x5e89f0f61c42e8250461881f03c0380680c014020009026a, 0x2fc2f864048010526d, 0x3285d02a04c068050fc1f03801c02c040c277, 0xf61943e01c0180186279, 0x17d40a811bf00585290, 0x1862f42e83904a08c1e01c030050a296, 0x3d87303a1f8429b, 0x18a2fc2f825118030629c, 0x2f83f04e1282100c01001882a2, 0x2f84302e0340587c0ec1b082a3, 0x13d40a81101a00e7f01c03406092a5, 0x2fc2f8c40c801052b8, 0xba0143b0700d41880e01a030008a2b9, 0x1fc2e83d0260143e03e0700700d01800c008d2c2, 0x7f07e0f41186604801072c7, 0x1743f07c0e01981e01c02001892ca, 0xc505a09c128700d81a03301c024010b2d2, 0x17c2180c01001852f4, 0x17e17c3306400c01062fb, 0xba16c228700d81986303, 0x17a1743a0700280406310, 0xf61c43e06207c0f01d02e0380680c014020008e330, 0x2f42e8d00e00405334, 0x5d0660b4138251081c0360680cc0f80e018024010f34d, 0x2f42e868050020535b, 0x2f83f04e1282100c0100188369, 0x3c8070f81c83206207c0f01201c028008c377, 0x3f8e80900a0437c, 0x3141286c098030538c, 0x3f04a218350640c40187394, 0x6208c3e06e0c80f01201c030050a396, 0x2e87c0e81c02a01c0280408398, 0x3d8710ce0143e0640780700d01800c008c3a0, 0x3f1781f83e06c03803073b0, 0x2fc2f8c20c400853b2, 0xc51b81f83e06c03803073b5, 0x6e83d1bc3601f03803406083b7, 0x67206c09b3e03800863b8, 0x3d86504a01c3e06607c0f00e01a030010c3ba, 0xfe19c2e83f04601863bb, 0x3f87c0f01881e01c03000883c5, 0x1742881500a1f01e01c03406009010014018d3c7, 0x140815026a1043c8, 0x1ba2f42e83d0e004063ca, 0x5d1841f83e06203800873cb, 0x3c8230f81c03203e0780700d018028040c3cc, 0x450fc1f03203c03801073cf, 0x32c6487e0f807053d7, 0x18a2fc2f82511803063db, 0x9c1283e03405053f3, 0xf43b0700d80f81c01a03004893f4, 0xb8de1b01f83e0220380088413, 0x2f43f85d040000542e, 0x318c20fc1902200c0080088445, 0x17a25c3b85d0700606453, 0xb41283e0340605455, 0x451781f83e0640380107456, 0xec1c03104a0881080900e014010a458, 0xba114218680cc1802f040034060a45a, 0x7f0f619433030058098745b, 0xfe19c2e83f0c8018645c, 0x1a024038030d81a033062084088a461, 0xfe1741e83902e0343e0760e01b0330300580700d0180200192466, 0x8a2303f0640180106484, 0x2f8700cc1882801000c0088488, 0x17a17c2e8700cc1880c01000c008a48d, 0x6c85f0f81700e01a0300408494, 0x1ba364610540841006495, 0xbe10c3e06c0cc170649a, 0xfe1f0380660c81882f03c0380680c01000c008e4a0, 0x5e8730be174248c80a01282101c024020c4a4, 0x1fc3683d07209054b8, 0x5f0ba1c0350620a00700c00800c000b4be, 0x3d0260142e03e06c0c00d01802c050b4d7, 0xf4098050b80f81c01a03005094dc, 0x2643c8c208400854df, 0xba1782c01a03004064e0, 0x2fc2f86c05803054e1, 0xfc1187e0f80e00e01801001894e2, 0xfe17c2e84c0440700c01200c008a4fb, 0x1902e03434fc]
private def patchWords7_1 : List Nat := [0xdd07a01c0285c07c0e00e01a030048b4fe, 0x1741e81302201c0281c0340609508, 0x3b43f80d0800805513, 0x128700d81981f02c0340508521, 0x1b026014380660c00707535, 0x17c2382a0480885537, 0x3783f0640480105542, 0x1741e81100e0140181c0340609543, 0x2f83f05a1082000c0100188545, 0x3f8420440084546, 0x17c2e8550f01d8380660c41080900e014010d58f, 0x37c6484a088108559b, 0x6f8c90be174650c20840700c00800c000c5a8, 0x7a1f83b0740e00f80d018028048a5ab, 0x17c2280c01001855ae, 0x2c4288dc0f807055b8, 0x3184302e1f83e01c03004885bf, 0x17c2187c0ec1b00c00800c00095c2, 0x36383f07a0944639, 0x5f89f0be11c1286400c0108866, 0x6e8d50fc1f03a03e0380508874, 0xf20943f07c0c80f00e00c008008a87c]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x7f07a0743001, 0x7b078070300e, 0xf61f02016, 0x1bd0f601c0281c0300587030, 0x7b06e0440283e0380587069, 0xf60fc320400080006075, 0x14a1fc2286805002060a8, 0xb8130900f840bf, 0xa40e83e07004850d4, 0x7a0a4350640c409060dc, 0x3d03a03430dd, 0x7f0ca0f43e0660881080e00c008008b0ec, 0x7f0ca0743e06607804870f1, 0x1f8640c41302404600800880f8, 0x26c4b87b07e2700e012018010910f, 0x3b43f80d084088515e, 0x3f8650be10c416f, 0x9f1120fc2e03c038018717a, 0x3d85b0e4198200160080088188, 0x2e4568640c4180518c, 0x3d81b00a198419d, 0x1ec1d8330ec0f8519e, 0xfe0f40287c0bc0700d018018008a1a1, 0x7e08c1e01c01801861a2, 0xe85e07004841a7, 0xfe19c0b81c00800861a9, 0x7a04c3e05c07c0e00e01a030050a1aa, 0xd81703800841b0, 0x1b00a00831bc, 0x17c2486a0c818851bd, 0x3ec0d86008008051bf, 0x7f0be10c1e8390cc03071c0, 0x27c4380a00800851c4, 0x5f87b1401980800400400081c5, 0x19a1fc2f82d03a1f0390640780e0a1ca, 0x3143d8250c81202303e03004091ce, 0xfc8009c0c40f00e00c00800891e4, 0x1ec1982f0ec0f851f9, 0x7a0b40287c0b80f81c01c034060a1fb, 0x2d00a0f81c030030048720a, 0x1742085e0740e05225, 0x5c058680cc1805226, 0x7f0ce17c1e83902e01401876038030b22d, 0x5d0860f40285e0300087243, 0x7f0ce0143e0760d81201e038038030b265, 0x7a06c02803030058626a, 0x1741e82504604c1f01c034060926c, 0x7d81b02601c008720cc180826e, 0x17a2742e85e0700606279, 0x7f0ce0f40b8050061f02f038038060b27a, 0x3f85f0720940b014018000827c, 0x7f0ca1743e03c0380600b00c008008b280, 0x17026010329d, 0xfc1286c0d019852a5, 0xf41c81400400052b3, 0x6fc2f05a0b00e052d2, 0xf60fc360680cc01062ef, 0x590620940e8880bc0e072f5, 0x1c82f03a0f8430c, 0x1085a0b01281f03c038058831b, 0x3f8480500204323, 0x9f1382580e0160180107327, 0xdc1982b0d01983003e034060932c, 0xdf85e0b40684330, 0x2b43f84d0440085331, 0x28102aa103333, 0x7e0941c018010018633e, 0x3f85f0c412011020004000834d, 0x2b84102e1282401c0340608350, 0x7e0ac3306000c0006352, 0x27a8150060700d0180180108355, 0xccf80380684360, 0xc8050380584367, 0x5f87b040000437e, 0x3d03604c2f01c0300087394, 0xfe1b01602401801063c4, 0x1ec348620a01085424, 0x1ec1f86a0140005431, 0x1bd0fa1702d03c0380687433, 0x780d81781c02c030030745a, 0xfc158680cc180545c, 0x1b02e02c0181c0300107464, 0x2e02c340660c0018646b, 0x17c268640c41805471, 0x3f85d07a1f02001c0140008491, 0x3f8440480104493, 0xfc3f0720300485496, 0x2b43f84d048010549a, 0x1ec330620a010054a0, 0x7b0c60841f01802403074b9, 0xfe1941f8230cc0a064f6, 0x14a1141e8230261781f01a030008a505, 0xfe0b40d87c0c80f00e018008008a508, 0x3c81b00e00c3e064038010850c, 0x3f86f0ca0f4128231181981601401c030c518, 0x1fc2f84507a1b033024044080952c, 0x3f8650ba1643a0440080008534, 0x1342285e0340605536, 0xfe1741e8390f81082001c030028a53f, 0x7f0f2194128660580a07547, 0xe303201c018780d01987559, 0x3f8e2084088455d, 0xbe134320620080086575]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0xd0020703003, 0xfe1f41c02c0300306004, 0x1ec100e, 0xbe04c0283e0700700d01802c008a016, 0x10b8070302a, 0x3f8cc0980304030, 0xfa0041e02c0380086057, 0x1f43c81a0280085069, 0x17c2c8130221700e0160080089075, 0x3f8010780704081, 0x7d09a0fc0c8010f01081e02c040070b08a, 0x9d0fe1f41c022030008708f, 0x7f0fa17c2183d07206070a5, 0xbe11c350640c410860aa, 0x4687d0da17c2e83f06e1e02c0420700b00e01600800900b7, 0x2f85907e0143f05c0780e00e01a030008c0bc, 0x7c0f01c01c0340600b014008008a0c6, 0x780901182001a03002870ce, 0x1f42e85907e0e00e01a03002890d6, 0x1fc3182c05009850d7, 0x268010f00f01c02c03800880e6, 0x628bd0ba0943f07407c05080e8, 0x1902a0f01601c02c03070e9, 0x7f0ba0fc1e01c00800870ef, 0x37c1f83d0464002c03800800890f9, 0x5d07a05c0380503806070fa, 0x7d00a0041e01c03000870fe, 0xfa1742c85407c0e00e01a030028a102, 0x285e0780e00e01a030058810f, 0x6687f0be10c1e82d0460f81c01c030008c111, 0xb81301a120411b, 0x3f87d0d617c2e8590721e020028030010c126, 0x3f85d07205c0683e0780700d018014010c127, 0x5d0b2134320620080087129, 0x8d0da1942e83f04a1f83e0780881081c01c008008f12c, 0x20f01601c0300086135, 0x1721fc2c84d018010613a, 0x3f8c2084008413d, 0x4686d07e0940d8010fc1f03c0440840e00e016008009013e, 0x2fc3f85f1880105144, 0x17a2743e85d0680506153, 0x2e83f0721f82103c0380680c012014010c15c, 0xfe1741f80d0780700d01802c010a169, 0x3f83900a1702103c05c0700d01802c008c16d, 0x7f07a1f02e0340440700d01802c008b172, 0x27c2f8471181102102c0500989173, 0x34f07ed403177, 0xfe134160240180106179, 0x7f0be1f01e0240380107181, 0xd81301e005a701c0280088184, 0x1f4028010fc0e01601c0300089188, 0x3e83d05a2905107e0f01602403e070088c18b, 0x17c2e00d018024040618d, 0x7d144130240460440087190, 0x1862fc2f8230d80306192, 0x10617c4f07e0980f81c018018008a196, 0x3e84d0020f01c02c038060819d, 0x17c2e83d07605c088050700700d018014008d19e, 0xad17c2e01f03a0700c8719f, 0x2743f87d0be11c1c02603001891a3, 0xf40d80503005851a4, 0x60906e0d4138230700a071a5, 0x6c83906e3100e01600800881a8, 0x17a1fc018011381f01c01c030058a1bb, 0x7f0fa1741e83903406071c1, 0x19a2e43f85905a01061c3, 0x30c3f82309803051c4, 0x2fc2f86604c01851c5, 0x5183d0760b41381b17c1901f03202c010c1c6, 0xb61342e01c02401061c9, 0x17e2343685f04801061cb, 0xfe17c3e0640c41081e026038018a1cc, 0x17c2483a0600a81101c02401091ce, 0x3f85f0860f41d82d04401081d0, 0x6c0c817d6807051d3, 0x19a1fc1686408801061d9, 0x1f42e8590a01282101a03002091da, 0x32c158740a805051e3, 0xfe1f42e85900a0e00e01a030028a1e6, 0x1fc2183f04408051e7, 0x5e86d0be1741c02c03003081e8, 0x17c208580740e01501c02c03091f6, 0x3c86d0be13441f7, 0x17c2f00e01602403861f9, 0x808830fa18c41fb, 0x7f0be15c2183d0360041f0380440700b014008008f1ff, 0x7f0ba0fc1c8050780700d01802c008b20e, 0x5f0921700e0160240107210, 0x5b0a63586605c0a81307215, 0x640a811bf0058521e, 0x3906e08c2e03c0380600b014008008b22e, 0xf218c3e03c05c0b06230, 0xfc1282317c1f8220420080089237, 0x19a1fc168a40c80106241, 0x14a1141e8be1701602403e0740e0a243, 0x2743e8e00800805245, 0x5f0b20f81e03804c0700d018020018b247, 0x7d18413024046084008724c, 0x5f84307a1f02e01c0180088256, 0x1f41e87e0f01602403e0700a09259, 0x2f8471380f81e0260380188264, 0xdd07a0ec1a84a0881080d018028020b268, 0x990fe1e42a044028010726c, 0x5d07e0e40687e0780700d01802c010b26e, 0x1742f05407c0d81801a028048926f, 0x3f87d0ba0fc3c01a0300288277, 0x7d08a0b41287e08c1081f038028008b27e, 0xba164268640c4180627f, 0x5684d17c2e02f0580300488280, 0x3e8730be1741c83302e1f82403c0440700d0180140110283, 0x1d87e0f81901e01c0340108287, 0x3e85f0ba0e40b8150e81881e03a0440700d0180140110289, 0x7f09a10c1b82d0bc1601c00c008008b28a, 0x374668c50ca1f83e03e038050928b, 0x4186d0c617c3f03e0700308290, 0x1ba2fc2f83d0c40086294, 0xad09a00c5f0b80bc1601e01c030010b296, 0x4e87d0021e02c04007c0e81c028038058c297, 0x5c0785c0780700d018020028929b, 0xbf1781701e026038018729f]
private def patchWords9_1 : List Nat := [0xfe18c3e03c05809862a2, 0x1721fc2c82d01801062b1, 0xfe1f4168250021782c048070070a2b4, 0x900a0042f05803800872b5, 0x3f8c408801042b7, 0xbd0ba3602602c03003072b9, 0x4d0bc1601f03a0700c872be]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x20702000, 0x7d0f00703002, 0x20702003, 0x7d0f00703005, 0xfe1f4068400780706006, 0x3e83c0700704007, 0x7d0400703008, 0xfa03402840078070600c, 0x3e8390420643f05c0780708016, 0x1041e8390bc0705021, 0x3043c83f042188300400180109024, 0x7f0fa1642083d0321702604a038030b02a, 0xfa1741e87e0840e0602b, 0x3f05a0641e020038058703b, 0x1fc2f84d10018830040008000903d, 0x1822fc2f8210d80306041, 0x17c2683f05a0805042, 0x3e81901a0704051, 0x5f85f1781701e0240380108055, 0x1fc3283f0460a05069, 0xb90fe17c2c83f0461082002c008000b06d, 0x3043f8210980305073, 0x9c1287e0e80f85075, 0x1b21fc3e8390360342e04c0840f81e02c038010e078, 0x3a43f8090940a8507e, 0x3f89c1181f03601c0180188081, 0x3f85f07e08c3c05c0840f01c02c030010c087, 0x27c3e8790be1741f8251381302003c0580a8d089, 0x3746c854084100508a, 0x3f84107e030408c, 0x7d0b201c21040038010708e, 0x1742081700e060508f, 0x13a1fc2f8390321081e02c038030a092, 0x1762845f01c02c048609c, 0x390420642f03c03803070a5, 0x1081301a0f81e01c03001080a8, 0x4f85f118170220420780b014026038018c0ab, 0xfe1741e8640c41802f038058030a0b6, 0x2743e8390420640287e07807090b7, 0x1742c83d07210850c5, 0x4f8850be10c40c7, 0x7200c3f07c0780b00e016018010a0d6, 0xfe1e4328250580a060d9, 0x790b21f8220420800e016018018010b0dc, 0xfa17c2e8390320144e03c058070a0e0, 0x13e0840c8841040f81d038038008a0e6, 0xbe1742481901a10060e7, 0x2343685d0860f41187e07001090e8, 0x720843f0780800f00e01802c010a0ee, 0xb41183803004850f4, 0x37e17c2e83d07610013016008008a0f9, 0x5a0640183c03805860fe, 0x17c268040040005100, 0x3f87d0ba0142f0580340608102, 0x7a0e40c80d0380106104, 0x3643f839080000510f, 0x1742c8140040005111, 0x2f42e88a054028511d, 0x7e0b410004004000611e, 0x2f83f0320343104c0841008123, 0x1f42e83d06a1d0300580700889124, 0x17e17c160240180106129, 0x3f8ec0980b04131, 0x2e43f8590480105134, 0x234368c40880105135, 0x1e43687e0f80f00e00c008008913e, 0x2fc3e8790be174160180180109157, 0x6fc268450bc0e05158, 0x790da17c1f8250c01007167, 0x3f8ac05803041c1]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree10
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
  checkChunk 12 4095 86 510 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 203493888 0 ps150 [] 2972 c150_fullinput, CheckpointKernel.validCl v c) : False := by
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
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c150_full.chunkGoal0 ∧ CheckpointCase_c150_full.chunkGoal1 ∧ CheckpointCase_c150_full.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c150_full.chunkGoal3 ∧ CheckpointCase_c150_full.chunkGoal4 ∧ CheckpointCase_c150_full.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c150_full.chunkGoal6 ∧ CheckpointCase_c150_full.chunkGoal7 ∧ CheckpointCase_c150_full.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c150_full.chunkGoal9 ∧ CheckpointCase_c150_full.chunkGoal10 ∧ CheckpointCase_c150_full.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c150_full h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
