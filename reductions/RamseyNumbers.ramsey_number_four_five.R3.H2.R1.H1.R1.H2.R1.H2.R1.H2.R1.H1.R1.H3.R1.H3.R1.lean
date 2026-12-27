import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps8 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 5, 4, 7, 6], #[1, 0, 2, 3, 4, 5, 6, 7], #[1, 0, 3, 2, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK8 : ps8.all (permOK (FixedA 15061504)) = true := by decide +kernel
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

private def c8_n12input : List Nat := [0x224001088400200c4004401800804880100850020501004108200805040104088020411004400a008011401100180208030040206008500201021040200a08044021008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0x801402002280420030081006010040c020a00404042080801410108042020208404009080840090104012020042404200280800450106001020a002040a004080c008108041020408204041040840108104021020104204150000430800082300010290002016000401c0008, 0x40210401042081500008150001061000208a000408c00080c400101480020150004016000801c00102240020884004028400820880100310021006004100c0080418010280802011100401220084014010082802008500405010081082010050402100880408110080822010, 0x82804008500805010101082020050404100880808110100822020801404002280820030101006020040c040a00408042081001410208042040208408009081040090204012040042408200281000450206001040a002080a004100c00820804104040820804104104010820, 0x6001080a002100a004200c0084080410804082100410420401084040210801042101500010150002061000408a000808c00100c400201480040150008016001001c00202240040884008028401020880200310041006008100c0100418020280804011100801220104014020, 0x310081006010100c0200418040280808011101001220204014040082808008501005010201082040050408100881008110200822040801408002281020030201006040040c080a0041004208200141040804208020841000908204009040401208004241020028200045040, 0x8042100208420009084040090804012100042420200284000450806001100a002200a004400c0088080411004082200410440401088040211001042201500020150004061000808a001008c00200c400401480080150010016002001c0040224008088401002840202088040, 0x1480100150020016004001c00802240100884020028404020880800310101006020100c0400418080280810011102001220404014080082810008502005010401082080050410100882008110400822080801410002282020030401006080040c100a0042004208400141080, 0x801420002284020030801006100040c200a00440042088001411008042200208440009088040091004012200042440200288000451006001200a002400a004800c0090080412004082400410480401090040212001042401500040150008061001008a002008c00400c40080, 0x40214001042801500080150010061002008a004008c00800c401001480200150040016008001c01002240200884040028408020881000310201006040100c0800418100280820011104001220804014100082820008504005010801082100050420100884008110800822100, 0x1148004019001400a00084140002828010085000090a000109400800a80001150018006001400c00804180040830020086002010c000821800150080016010001c0200108240005048020109004009200800a40001148018005001400a00180140100828004105004010a00, 0x10012401002480010490024041020408200111040020a0800214102001820004304012020410204080420810400902010120400414080012810400302000860402102082004410080882000850415004002300800290100016020011204008030800091100200a200400a400, 0x420241002048100409004081200210240022048000c090400412020082401010480102090004412000282410008480801090080212004042400208480011090000a120000c24100044810008900801120020224001044800108900009120000a24100024810004901000920, 0x82180001430200046020008c02001180200230020046000208c06000240a000480a000900c00120440024028004808800900500120410024042004801400900180120108024011004801200900140120018024100804808100900820120024024100404810080900410120, 0x280180030030201006010200c01040180048030200806020100c00820180084030200406020080c00810180042030004406040040c02008180101030010206000440c08004180400830040106002020c00104180008830000506000060c08002180800430040086001010c0, 0x11030000606020020c01004180080830100086008010c00802180040430000286020008c00801180001230100026010004c004009800300480c00030140006014000c01800180880030050006011000c00a00180820030084006002800c00300180210030022006002400c0, 0x806032004c06418040c82088190091032041206404240c810281900850320806064040c0c80038196000300a0006006000c02200180140030044006002800c02080180210030006006000a00c000c0180804030040806004100c00120180801030080206002040c00108180, 0xc080033410006521000c862001909400328180064c0800c8910019112003202c006403800c98080192410032412006411400c80680194208032241006444200ca0240190148032203006401600ca4020194204032810806408900c80520192402032180406424080c9011019, 0x14805220300a4016014a402029420405281080a40890148052029240205218040a4240814840302900260520c020a41044148048829020905202120a40814148042829040305202060a4001c14d800019c800033480006630000ce10001992000330c0006644000cc480019, 0x4030920206124001c24d800029c80005348000a6300014e10002992000530c000a6440014c480029c08005341000a52100148620029094005281800a4c080148910029112005202c00a40380149808029241005241200a41140148068029420805224100a4442014a024029, 0x16009201c0124c040249208049209009208a0124034024a1040491208092221012501202480a4049101809200b0125201024a1020494084092044812402902492010490c020921204124808824840304900260920c021241044248048849020909202121240814248042849, 0x11081128090224052044880c08900581129008225081044a04208900a411248042243008448481089080611204122240424448201889b0000939000126900024c60004992000930c00126440024c480049c080092908012431002484a004940c009260401244880248890049, 0x24022121804424240884809110908062120c0242408248480849090205212010a426c00044e400089a4001131800227080044c90008986001132200226240044e04008948401121880224250044a060089302011201c0224c040449208089209011201a02250820448904089, 0xa4002131800427080084c90010986002132200426240084e040109a080212908042431008484a010940c0212604042448808480b010930102124820424824084822810900d02128410424482084888410940482120290424406084a402109420421281084240890848052109, 0x420806224100c4442018a024031014806220300c4016018a402031420406281080c40890188052031240206218040c424081890110310122062100c0c40098188300831041106201220c408241880848310019062040a0c402141882018310103062000e0c6c00084e400109, 0x4110a20122144082428808485100190a2040a144021428820185101030a2000e146c00018d20003192000630c000c6440018c480031a08006290800c431001884a003140c006260400c4488018889003120a006202c00c40380189808031241006241200c41140188068031, 0x40c00a26040144488028889005120a00a202c0144038028980805124100a24120144114028806805142080a22410144442028a02405101480a22030144016028a40205142040a28108144089028805205124020a21804144240828901105101220a2100c1440098288300851, 0x45012201a0245082048890409111081220290244406048802c0914204122810824402904892010910c02122120424480884880910910806122004c244180448820889100911220412244042448800c8910205122010a244100c4880818910007122908014431002884a0051, 0x122222100c44400988883009110411222012244408248880849110019222040a44402148882019110103222000e446c00048d20009192001230c00246440048d0400914840122128024503004898100911220122224024482804880b009100e012260202449040489048091, 0x86002232200446240088d0401110c40222128044503008898101111220222224044482808880b011100e022260204449040889048111045022201a0444482088888411140482220290444406088802c111420422281084440890888052111240222218044442408889011111, 0x12080c2221018501203080a406110180c200b0185201030a10206140840c2044818402903092010610c020c21204184808830809106108060c2004c184180430820886100910c20412184042430800c86102050c2010a184100c30808186100070c36000446900088c900111, 0x209142021228400645081028a104031420206284001c50d800061c8000c34800187080030c90006186000c32200186240030e040061a0800c21880184250030a06006130200c22440184448030905006101600c201c0184c04030920806120900c208a0184034030a104061, 0xa080142128028503005098100a11220142224028482805080b00a100e0142602028490405090480a1045014201a028508205089040a140481420290284406050802c0a14204142810828408905080520a12402142180428424085090110a10122142004c28410445080488a1, 0x120828222105040520a0880c141005828284085050210a0811214100a428248045043008a08481141202228202445042018a08013141060128208225040244a08104941010928200325040814a0804294104032820206504001ca0d8000a1a4001432400286180050c8800a1, 0x9025024044a040099408201a8130108824821104824220822844100d08822411105012220802c44192002830c005064400a0c480141a08028218805042500a0a060141302028224405044480a09050141016028201c0504c040a09208141209028208a05040340a0a104141, 0xa4006024140c04058180807030102246020148c04900980901130100266020c02c040215809810481122090222412048282409208481209090208a1204034240a4024812022902100d2041046408048c810109902040b2040216408003c8130205029008a040891409201281, 0x607208020e408041c8080839008107200220e400241c800283900030732201804442300880c6010019c03480140618028090505010160a0201c140408928080525012402a024045404048a8080135010601a0204134040426808102d010085a020807404040e808003d01, 0x208007280800e421001c8220039014007201800e440801c8110039012007201400e401801c9008039101007208200e402401c8028039400807220100e408201c8084039004807200300e500101c8402039020407201080e400901c9001039080207208040e404081c8011039, 0x840b2004816480082c840105904020b2020416400882c800305904010b2040216402042c800485900050b2000616700001cd000039900007260000e620001ca400039840007248000e430001cc100039420007224000e418001cc080039110007212000e602001ca040039, 0x48000b2480016430002ca10005912000b20c0016444002c848005940800b2410016501002c842005904400b2028016403002c881005902200b200c016480402c880805904100b2012016401402ca00405910080b2041016404202c802405900180b2800816420102c8102059, 0x8080132810026482004ca0200990840132088026405004c80600990220132402026440404c8208099009013200a026500204c88040990208132021026401204c800c0994004132100826408104c80420992002132100426410084c80810990006132001226400144c9800059, 0x18232800846420108c81021190084232400446420088c82011190102232004446400188c81009190081232001246400148c8001919c000133400026640004c98000998800132900026610004c92000990c00133040026508004c89000990600133020026444004c8480099, 0x9000232600046620008ca4001198400232480046430008cc1001194200232240046418008cc0801191100232120046602008ca0401192080232808046421008c822011900c0232404046408808c90081191010232082046402408ca0041191008232041046404208c8024119, 0x2200d200c01a4804034880806904100d201201a4014034a00406910080d204101a4042034802406900180d280081a4201034810206900840d240041a4200834820106901020d200441a4001834820086902010d202021a4020434800486900050d200061a700008cd000119, 0x40215202042a400185481008a90009152000a2a4000c54e000069a0000d320001a4c00034c40006948000d308001a4900034860006982000d284001a4480034830006981000d222001a4240034c04006940800d241001a5010034842006904400d202801a40300348810069, 0x820015284002a448005483000a9810015222002a4240054c0400a9408015241002a501005484200a9044015202802a403005480500a9101015208202a4024054a0040a9100815204102a404205480240a9001815280082a420105481020a9008415200482a480085484010a9, 0x201029220205241040a48048149400829220105240820a48084149004829280085242010a48102149008429240045242008a482011490102292000c5240804a4808094900812920012524000ca4e0000a9a00015320002a4c00054c4000a9480015308002a490005486000a9, 0x2010e202021c4020438800887100090e2000a1c4000c38e000149900029260005262000a4a400149240029218005260800a4a10014912002920c005260400a48880149090029301005250200a49040149404029210805241100a480a014900c029204405240480a48050149, 0x11000e280801c411003880a007100c00e240401c4408038811007101200e201401c4018038900807110100e208201c4024038802807140080e220101c4082038808407100480e200301c5001038810207100840e200481c4800838820107101020e200441c40018388200871, 0x12016201402c401805890080b1101016208202c402405880280b1100816204102c404205880240b1001816201082c400905890010b1040216202042c400885880030b1040116204022c404045880408b1001116200122c400145880018b130000e248001c44800388300071, 0x10102a208205440240a8802815110082a204105440420a8802415100182a204085440210a8801215120022a208045440088a8800315104012a204025440404a8804095100112a200125440014a8800195130001620c002c444005890400b100c016240402c440805881100b1, 0x2400d024041a0420134080126810401d020203a04001740c0405412080a8208815040302a090105410220a820141504008aa08200d410101a820103504c000a8890015106002a222005448200a8822015101402a240405444080a8811015101202a201405440180a89008151, 0x4017200402e400405c80040b9000417200042e400045cc00007940000f240001e440003c840007904000f204001e404003c804007900400f200401e400403c800407900040f200041e400043cc2007012400e030401c0602038090407010440e024041c040883808040f01, 0x2080180010030101006010200c00040180800030080006000000c40002b240005644000ac840015904002b204005640400ac804015900402b200405640040ac800415900042b200045640004acc0000b9400017240002e440005c84000b9040017204002e404005c80400b9, 0x40405804080b0100016010002c0000058001807010200e010401c0008038080807008100e000201c0400038040007000000e00060140408028041005000200a02020140204028000805010000a010001400000280028030084006000800c040c0180418030003006020400c, 0x4005808780b010e016001c02c043405804680b010c016011802c003005808580b008b016021402c022805808480b0089016001202c042005804400b0008016020e02c021c05808300b0086016000c02c041405804280b0104016010802c001005804180b0082016000402c, 0x41006804200d000401a0206034020c06800180d010201a0104034000806808080d008101a0002034040006804000d000001a003402c026405804c00b0097016012c02c025405800a80b0094016022602c024c05808900b0092016002402c044405804880b0110016012002c, 0x24806808880d009101a0220034024006800800d010f01a011e034043806804700d000e01a021a034023406800680d010c01a0118034003006808580d008b01a0214034022806808480d008901a0210034022006808380d008701a020c034021806800300d010501a010a034, 0x41407804280f000501e010803c020c07800180f010201e010403c000807808080f008101e000203c040007804000f000001e0034034026406800c80d011801a0130034006006808b80d009701a022c034025806808a80d009501a0228034025006808980d009301a0224034, 0x21008804181101020220104044040408804081100800220000044004407808800f009001e002003c043c07808700f008e01e021a03c023407804600f010b01e011603c002c07808500f008a01e021203c022407808400f000801e020e03c021c07808300f008601e000c03c, 0x4200980440130107026010e04c04180980430130105026000a04c04100980420130103026010604c000c0980410130101026010204c000409808001300800260020044023c088087011008d0220218044022c08808501100890220110044021c0880830110085022000a044, 0x2000a8000015001c026013604c046809800d0130099026013004c025c09804b0130115026012804c044c0980890130091026022004c0040098047813000f026021c04c0238098007013010d026011a04c0034098086013008c026001804c042c0980450130109026011204c, 0x2480a8048815009002a021e054003c0a8087015000e02a011a05400340a8086015008c02a0018054042c0a8045815010a02a011205404200a8044015008702a020c05402180a8082815008502a0108054020c0a8001815010202a000405404040a8040815000102a0200054, 0x2340b8086017010b02e011605c04280b8045017010902e011205c04200b8044017010702e010e05c001c0b8043017008502e010805c040c0b8041817000302e020405c00080b8080817008102e000205c04000b8040017001802a022e05404580a808a815009402a0126054, 0x4c0b8089017001202e012205c00440b8088017009002e002005c043c0b8047817010e02e011c05c]


namespace CheckpointCase_c8_n12
private def coreWords_0 : List Nat := [0x7c02c0043, 0x640340043, 0x6c0340043, 0x7c0340043, 0x7406c0043, 0x3c01c00c3, 0x7c01c00c3, 0x4c02400c3, 0x7402400c3, 0x7c02400c3, 0x4c03400c3, 0x6403400c3, 0x7c03400c3, 0x4c03c00c3, 0x6403c00c3, 0x7406400c3, 0x5401c0143, 0x6c01c0143, 0x7c01c0143, 0x440240143, 0x7c0240143, 0x640340143, 0x6c0340143, 0x540440143, 0x6c0440143, 0x640540143, 0x5402c01c3, 0x5403c01c3, 0x7c02c0243, 0x4c0440243, 0x7405402c3, 0x6c04c0343, 0x4c04403c3, 0x5404403c3, 0x6405403c3, 0x6c04c0443, 0x7406c0443, 0x740640543, 0xdc0ac0843, 0xf40ac0843, 0xfc0ac0843, 0xe40b40843, 0xec0b40843, 0xfc0b40843, 0xe40dc0843, 0xec0dc0843, 0xf40e40843, 0xf40ec0843, 0xbc09c08c3, 0xfc09c08c3, 0xcc0a408c3, 0xf40a408c3, 0xfc0a408c3, 0xcc0b408c3, 0xe40b408c3, 0xfc0b408c3, 0xcc0bc08c3, 0xe40bc08c3, 0xf40e408c3, 0xd409c0943, 0xec09c0943, 0xfc09c0943, 0xc40a40943, 0xfc0a40943, 0xe40b40943, 0xec0b40943, 0xfc0b40943, 0xd40c40943, 0xec0c40943, 0xe40d40943, 0xd40ac09c3, 0xdc0ac09c3, 0xfc0ac09c3, 0xd40bc09c3, 0xdc0bc09c3, 0xec0dc09c3, 0xdc0ac0a43, 0xf40ac0a43, 0xfc0ac0a43, 0xcc0c40a43, 0xf40c40a43, 0xdc0cc0a43, 0xf40d40ac3, 0xec0cc0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xdc0cc0bc3, 0xe40d40bc3, 0xe40dc0bc3, 0xec0cc0c43, 0xf40d40c43, 0xf40ec0c43, 0xec0dc0cc3, 0xf40e40d43, 0x15c12c1043, 0x17412c1043, 0x17c12c1043, 0x1641341043, 0x16c1341043, 0x17c1341043, 0x16415c1043, 0x16c15c1043, 0x1741641043, 0x17416c1043, 0x13c11c10c3, 0x17c11c10c3, 0x14c12410c3, 0x17412410c3, 0x17c12410c3, 0x14c13410c3, 0x16413410c3, 0x17c13410c3, 0x14c13c10c3, 0x16413c10c3, 0x17416410c3, 0x15411c1143, 0x16c11c1143, 0x17c11c1143, 0x1441241143, 0x17c1241143]
private def coreWords_1 : List Nat := [0x1641341143, 0x16c1341143, 0x17c1341143, 0x1541441143, 0x16c1441143, 0x1641541143, 0x15412c11c3, 0x15c12c11c3, 0x17c12c11c3, 0x15413c11c3, 0x15c13c11c3, 0x16c15c11c3, 0x15c12c1243, 0x17412c1243, 0x17c12c1243, 0x14c1441243, 0x1741441243, 0x15c14c1243, 0x17415412c3, 0x16c14c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x16415413c3, 0x16415c13c3, 0x16c14c1443, 0x1741541443, 0x17416c1443, 0x16c15c14c3, 0x1741641543, 0x1dc1ac1843, 0x1f41ac1843, 0x1fc1ac1843, 0x1e41b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1e41dc1843, 0x1ec1dc1843, 0x1f41e41843, 0x1f41ec1843, 0x1bc19c18c3, 0x1fc19c18c3, 0x1cc1a418c3, 0x1f41a418c3, 0x1fc1a418c3, 0x1cc1b418c3, 0x1e41b418c3, 0x1fc1b418c3, 0x1cc1bc18c3, 0x1e41bc18c3, 0x1f41e418c3, 0x1d419c1943, 0x1ec19c1943, 0x1fc19c1943, 0x1c41a41943, 0x1fc1a41943, 0x1e41b41943, 0x1ec1b41943, 0x1fc1b41943, 0x1d41c41943, 0x1ec1c41943, 0x1e41d41943, 0x1d41ac19c3, 0x1dc1ac19c3, 0x1fc1ac19c3, 0x1d41bc19c3, 0x1dc1bc19c3, 0x1ec1dc19c3, 0x1dc1ac1a43, 0x1f41ac1a43, 0x1fc1ac1a43, 0x1cc1c41a43, 0x1f41c41a43, 0x1dc1cc1a43, 0x1f41d41ac3, 0x1ec1cc1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41bc3, 0x1e41dc1bc3, 0x1ec1cc1c43, 0x1f41d41c43, 0x1f41ec1c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x25c22c2043, 0x27422c2043, 0x27c22c2043, 0x2642342043, 0x26c2342043, 0x27c2342043, 0x26425c2043, 0x26c25c2043, 0x2742642043, 0x27426c2043, 0x23c21c20c3, 0x27c21c20c3, 0x24c22420c3, 0x27422420c3, 0x27c22420c3, 0x24c23420c3, 0x26423420c3, 0x27c23420c3, 0x24c23c20c3, 0x26423c20c3, 0x27426420c3, 0x25421c2143, 0x26c21c2143, 0x27c21c2143, 0x2442242143, 0x27c2242143, 0x2642342143, 0x26c2342143, 0x27c2342143, 0x2542442143, 0x26c2442143, 0x2642542143, 0x25422c21c3, 0x25c22c21c3]
private def coreWords_2 : List Nat := [0x27c22c21c3, 0x25423c21c3, 0x25c23c21c3, 0x26c25c21c3, 0x25c22c2243, 0x27422c2243, 0x27c22c2243, 0x24c2442243, 0x2742442243, 0x25c24c2243, 0x27425422c3, 0x26c24c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x26425423c3, 0x26425c23c3, 0x26c24c2443, 0x2742542443, 0x27426c2443, 0x26c25c24c3, 0x2742642543, 0x2dc2ac2843, 0x2f42ac2843, 0x2fc2ac2843, 0x2e42b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2e42dc2843, 0x2ec2dc2843, 0x2f42e42843, 0x2f42ec2843, 0x2bc29c28c3, 0x2fc29c28c3, 0x2cc2a428c3, 0x2f42a428c3, 0x2fc2a428c3, 0x2cc2b428c3, 0x2e42b428c3, 0x2fc2b428c3, 0x2cc2bc28c3, 0x2e42bc28c3, 0x2f42e428c3, 0x2d429c2943, 0x2ec29c2943, 0x2fc29c2943, 0x2c42a42943, 0x2fc2a42943, 0x2e42b42943, 0x2ec2b42943, 0x2fc2b42943, 0x2d42c42943, 0x2ec2c42943, 0x2e42d42943, 0x2d42ac29c3, 0x2dc2ac29c3, 0x2fc2ac29c3, 0x2d42bc29c3, 0x2dc2bc29c3, 0x2ec2dc29c3, 0x2dc2ac2a43, 0x2f42ac2a43, 0x2fc2ac2a43, 0x2cc2c42a43, 0x2f42c42a43, 0x2dc2cc2a43, 0x2f42d42ac3, 0x2ec2cc2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42bc3, 0x2e42dc2bc3, 0x2ec2cc2c43, 0x2f42d42c43, 0x2f42ec2c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x35c32c3043, 0x37432c3043, 0x37c32c3043, 0x3643343043, 0x37c3343043, 0x36435c3043, 0x36c35c3043, 0x37436c3043, 0x33c31c30c3, 0x37c31c30c3, 0x37c32430c3, 0x37c33430c3, 0x34c33c30c3, 0x36433c30c3, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x3dc3ac3843, 0x3f43ac3843, 0x3fc3ac3843, 0x3ec3b43843, 0x3fc3b43843, 0x3ec3dc3843, 0x3f43ec3843, 0x3bc39c38c3, 0x3fc39c38c3, 0x3cc3a438c3, 0x3cc3b438c3, 0x3fc3b438c3, 0x3cc3bc38c3, 0x3e43bc38c3, 0x3f43e438c3, 0x3ec39c3943, 0x3c43a43943, 0x3fc3a43943, 0x3fc3ac39c3, 0x3d43bc39c3, 0x3fc3ac3a43, 0x3ec3cc3b43, 0x3d43c43bc3, 0x3e43d43bc3, 0x3ec3cc3c43]
private def coreWords_3 : List Nat := [0x3ec3dc3cc3, 0x32c30402c0044, 0x3543140540144, 0x36c31406c0144, 0x35432c05402c4, 0x3ac38402c0044, 0x3ec38406c0044, 0x3a438c02400c4, 0x3bc38c03c00c4, 0x3d43940540144, 0x3ec39406c0144, 0x3d43ac05402c4, 0x3ec3b406c0344, 0x3d43bc05403c4, 0x3ac3840ac0844, 0x3ec3840ec0844, 0x3b438c0b408c4, 0x3bc38c0bc08c4, 0x3bc39c0bc09c4, 0x3ec3b40ec0b44, 0x3d43bc0d40bc4, 0x2b42841341044, 0x2dc28415c1044, 0x2e42841641044, 0x2ec28416c1044, 0x2f42841741044, 0x2fc28417c1044, 0x29c28c11c10c4, 0x2a428c12410c4, 0x2b428c13410c4, 0x2bc28c13c10c4, 0x2cc28c14c10c4, 0x2e428c16410c4, 0x2f428c17410c4, 0x2fc28c17c10c4, 0x29c29411c1144, 0x2a42941241144, 0x2b42941341144, 0x2c42941441144, 0x2d42941541144, 0x2e42941641144, 0x2ec29416c1144, 0x2fc29417c1144, 0x2ac29c12c11c4, 0x2bc29c13c11c4, 0x2d429c15411c4, 0x2dc29c15c11c4, 0x2ec29c16c11c4, 0x2fc29c17c11c4, 0x2ac2a412c1244, 0x2c42a41441244, 0x2cc2a414c1244, 0x2dc2a415c1244, 0x2f42a41741244, 0x2fc2a417c1244, 0x2d42ac15412c4, 0x2dc2ac15c12c4, 0x2f42ac17412c4, 0x2fc2ac17c12c4, 0x2cc2b414c1344, 0x2e42b41641344, 0x2ec2b416c1344, 0x2fc2b417c1344, 0x2c42bc14413c4, 0x2cc2bc14c13c4, 0x2d42bc15413c4, 0x2dc2bc15c13c4, 0x2e42bc16413c4, 0x2cc2c414c1444, 0x2d42c41541444, 0x2ec2c416c1444, 0x2f42c41741444, 0x2dc2cc15c14c4, 0x2ec2cc16c14c4, 0x2e42d41641544, 0x2f42d41741544, 0x2e42dc16415c4, 0x2ec2dc16c15c4, 0x2f42e41741644, 0x2f42ec17416c4, 0x2342041b41844, 0x25c2041dc1844, 0x2642041e41844, 0x26c2041ec1844, 0x2742041f41844, 0x27c2041fc1844, 0x21c20c19c18c4, 0x23c20c1bc18c4, 0x24c20c1cc18c4, 0x26420c1e418c4, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x21c21419c1944, 0x2242141a41944, 0x2342141b41944, 0x2442141c41944, 0x2542141d41944, 0x2642141e41944, 0x26c2141ec1944, 0x27c2141fc1944, 0x23c21c1bc19c4, 0x25421c1d419c4, 0x25c21c1dc19c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x2442241c41a44, 0x24c2241cc1a44, 0x25c2241dc1a44, 0x2742241f41a44, 0x27c2241fc1a44, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x27422c1f41ac4, 0x27c22c1fc1ac4, 0x24c2341cc1b44, 0x2642341e41b44, 0x26c2341ec1b44, 0x27c2341fc1b44, 0x24423c1c41bc4, 0x24c23c1cc1bc4]
private def coreWords_4 : List Nat := [0x25423c1d41bc4, 0x25c23c1dc1bc4, 0x26423c1e41bc4, 0x24c2441cc1c44, 0x2542441d41c44, 0x26c2441ec1c44, 0x2742441f41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26425c1e41dc4, 0x26c25c1ec1dc4, 0x2742641f41e44, 0x27426c1f41ec4, 0x34c3441cc1c44, 0x2dc28425c2044, 0x2f42842742044, 0x2fc28427c2044, 0x2a428c22420c4, 0x2e428c26420c4, 0x2fc28c27c20c4, 0x2a42942242144, 0x2d42942542144, 0x2e42942642144, 0x2ec29426c2144, 0x2fc29427c2144, 0x2dc29c25c21c4, 0x2ec29c26c21c4, 0x2fc29c27c21c4, 0x2ac2a422c2244, 0x2c42a42442244, 0x2cc2a424c2244, 0x2dc2a425c2244, 0x2f42a42742244, 0x2fc2a427c2244, 0x2cc2b424c2344, 0x2e42b42642344, 0x2ec2b426c2344, 0x2fc2b427c2344, 0x2c42bc24423c4, 0x2cc2bc24c23c4, 0x2cc2c424c2444, 0x2ec2c426c2444, 0x2f42c42742444, 0x2dc2cc25c24c4, 0x2ec2cc26c24c4, 0x2e42d42642544, 0x2f42d42742544, 0x2e42dc26425c4, 0x2f42e42742644, 0x2f42ec27426c4, 0x900880800100080006, 0xc00880800400080006, 0xd00880800500080006, 0xb80900800380100006, 0xc80900800480100006, 0xc00980800400180006, 0xc80980800480180006, 0xb80a00800380200006, 0xd00a00800500200006, 0xd00c80800500480006, 0xa80900880280100086, 0xd80900880100085, 0xe80a80880680280086, 0xd80c00880400085, 0xd80d00880500085, 0xe80d00880680500086, 0xb80a80900380280106, 0xc80a80900480280106, 0xf00b80900700380106, 0xf00c80900700480106, 0xf00d80900700105, 0xb00a00980300200186, 0xe00a00980600200186, 0xc00b00980400300186, 0xf00b00980700300186, 0xe00c00980600400186, 0xe00c80980600480186, 0xf00c80980700480186, 0xb80b00a00380300206, 0xd00b00a00500300206, 0xe80b80a00680380206, 0xe80d00a00680500206, 0xe80e00a00680600206, 0xb80b00a80380300286, 0xc00b00a80400300286, 0xe00c00a80600400286, 0xe00c80a80600480286, 0xe80e00a80680600286, 0xf00b80b00700380306, 0xd80c00b00400305, 0xd80d00b00500305, 0xf00d80b00700305, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80d80c00780405, 0xf80e00c00780600406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80d80d00780505, 0xf80e80d00780680506, 0xf80f00d80780705, 0xf80e80e00780680606, 0x1101081000100080006, 0x1401081000400080006, 0x1501081000500080006, 0x1381101000380100006, 0x1481101000480100006, 0x1401181000400180006, 0x1481181000480180006, 0x1381201000380200006, 0x1501201000500200006, 0x1501481000500480006, 0x1281101080280100086, 0x1581101080100085, 0x1581401080400085, 0x1581501080500085, 0x1681501080680500086]
private def coreWords_5 : List Nat := [0x1381281100380280106, 0x1481281100480280106, 0x1701381100700380106, 0x1701481100700480106, 0x1701581100700105, 0x1301201180300200186, 0x1601201180600200186, 0x1401301180400300186, 0x1701301180700300186, 0x1601401180600400186, 0x1601481180600480186, 0x1701481180700480186, 0x1381301200380300206, 0x1501301200500300206, 0x1681381200680380206, 0x1681501200680500206, 0x1681601200680600206, 0x1381301280380300286, 0x1401301280400300286, 0x1601401280600400286, 0x1601481280600480286, 0x1681601280680600286, 0x1701381300700380306, 0x1581401300400305, 0x1581501300500305, 0x1701581300700305, 0x1781681380780680386, 0x1781701380780700386, 0x1781581400780405, 0x1781601400780600406, 0x1781501480780500486, 0x1781601480780600486, 0x1781701480780700486, 0x1781581500780505, 0x1781681500780680506, 0x1781701580780705, 0x1781681600780680606, 0x1901881800100080006, 0x1c01881800400080006, 0x1d01881800500080006, 0x1b81901800380100006, 0x1c81901800480100006, 0x1c01981800400180006, 0x1c81981800480180006, 0x1b81a01800380200006, 0x1d01a01800500200006, 0x1d01c81800500480006, 0x1a81901880280100086, 0x1d81901880100085, 0x1e81a81880680280086, 0x1d81c01880400085, 0x1d81d01880500085, 0x1e81d01880680500086, 0x1b81a81900380280106, 0x1c81a81900480280106, 0x1f01b81900700380106, 0x1f01c81900700480106, 0x1f01d81900700105, 0x1b01a01980300200186, 0x1e01a01980600200186, 0x1c01b01980400300186, 0x1f01b01980700300186, 0x1e01c01980600400186, 0x1e01c81980600480186, 0x1f01c81980700480186, 0x1b81b01a00380300206, 0x1d01b01a00500300206, 0x1e81b81a00680380206, 0x1e81d01a00680500206, 0x1e81e01a00680600206, 0x1b81b01a80380300286, 0x1c01b01a80400300286, 0x1e01c01a80600400286, 0x1e01c81a80600480286, 0x1e81e01a80680600286, 0x1f01b81b00700380306, 0x1d81c01b00400305, 0x1d81d01b00500305, 0x1f01d81b00700305, 0x1f81f01b80780700386, 0x1f81d81c00780405, 0x1f81e01c00780600406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81d81d00780505, 0x1f81e81d00780680506, 0x1f81f01d80780705, 0x1f81e81e00780680606, 0x2502082000500080006, 0x2402182000400180006, 0x2482182000480180006, 0x2582102080100085, 0x2582402080400085, 0x2582502080500085, 0x2682502080680500086, 0x2382282100380280106, 0x2702382100700380106, 0x2702482100700480106, 0x2702582100700105, 0x2302202180300200186, 0x2602202180600200186, 0x2402302180400300186, 0x2702302180700300186, 0x2602402180600400186, 0x2602482180600480186, 0x2702482180700480186, 0x2382302200380300206, 0x2682382200680380206, 0x2682502200680500206, 0x2682602200680600206, 0x2382302280380300286, 0x2682602280680600286, 0x2702382300700380306, 0x2582402300400305, 0x2582502300500305, 0x2702582300700305, 0x2782702380780700386, 0x2782582400780405, 0x2782602400780600406, 0x2782502480780500486]
private def coreWords_6 : List Nat := [0x2782602480780600486, 0x2782702480780700486, 0x2782582500780505, 0x2782682500780680506, 0x2782702580780705, 0x2782682600780680606, 0x2b82902800380100006, 0x2c82902800480100006, 0x2c02982800400180006, 0x2c82982800480180006, 0x2d02c82800500480006, 0x2d82902880100085, 0x2c02a82880400280086, 0x2d82c02880400085, 0x2d82d02880500085, 0x2e82d02880680500086, 0x2b82a82900380280106, 0x2c82a82900480280106, 0x2f02b82900700380106, 0x2f02c82900700480106, 0x2f02d82900700105, 0x2e02a02980600200186, 0x2c02b02980400300186, 0x2f02b02980700300186, 0x2e02c02980600400186, 0x2e02c82980600480186, 0x2f02c82980700480186, 0x2b82b02a00380300206, 0x2d02b02a00500300206, 0x2e82b82a00680380206, 0x2e82d02a00680500206, 0x2e82e02a00680600206, 0x2c02b02a80400300286, 0x2e02c82a80600480286, 0x2e82e02a80680600286, 0x2f02b82b00700380306, 0x2d82c02b00400305, 0x2d82d02b00500305, 0x2f02d82b00700305, 0x2f82e82b80780680386, 0x2f82f02b80780700386, 0x2f82d82c00780405, 0x2f82e02c00780600406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82f02c80780700486, 0x2f82d82d00780505, 0x2f82e82d00780680506, 0x2f82f02d80780705, 0x2f82e82e00780680606, 0x1101081000900880806, 0x1401081000c00880806, 0x1501081000d00880806, 0x1381101000b80900806, 0x1481101000c80900806, 0x1201181000a00980806, 0x1401181000c00980806, 0x1481181000c80980806, 0x1381201000b80a00806, 0x1501201000d00a00806, 0x1501481000d00c80806, 0x1281101080a80900886, 0x1581101080d80900886, 0x1401281080c00a80886, 0x1681281080e80a80886, 0x1581401080d80c00886, 0x1581501080d80d00886, 0x1681501080e80d00886, 0x1381281100b80a80906, 0x1481281100c80a80906, 0x1701381100f00b80906, 0x1701481100f00c80906, 0x1701581100f00d80906, 0x1301201180b00a00986, 0x1601201180e00a00986, 0x1401301180c00b00986, 0x1701301180f00b00986, 0x1601401180e00c00986, 0x1601481180e00c80986, 0x1701481180f00c80986, 0x1381301200b80b00a06, 0x1501301200d00b00a06, 0x1681381200e80b80a06, 0x1681501200e80d00a06, 0x1681601200e80e00a06, 0x1381301280b80b00a86, 0x1401301280c00b00a86, 0x1681381280e80b80a86, 0x1601401280e00c00a86, 0x1601481280e00c80a86, 0x1681601280e80e00a86, 0x1701381300f00b80b06, 0x1581401300d80c00b06, 0x1581501300d80d00b06, 0x1701581300f00d80b06, 0x1781681380f80e80b86, 0x1781581400f80d80c06, 0x1781601400f80e00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781681500f80e80d06, 0x1781681600f80e80e06, 0x1901881800900880806, 0x1c01881800c00880806, 0x1d01881800d00880806, 0x1b81901800b80900806, 0x1c81901800c80900806, 0x1a01981800a00980806, 0x1c01981800c00980806, 0x1c81981800c80980806, 0x1b81a01800b80a00806, 0x1d01a01800d00a00806, 0x1d01c81800d00c80806, 0x1a81901880a80900886, 0x1d81901880d80900886, 0x1c01a81880c00a80886, 0x1e81a81880e80a80886, 0x1d81c01880d80c00886, 0x1d81d01880d80d00886, 0x1e81d01880e80d00886]
private def coreWords_7 : List Nat := [0x1b81a81900b80a80906, 0x1c81a81900c80a80906, 0x1f01b81900f00b80906, 0x1f01c81900f00c80906, 0x1f01d81900f00d80906, 0x1b01a01980b00a00986, 0x1e01a01980e00a00986, 0x1c01b01980c00b00986, 0x1f01b01980f00b00986, 0x1e01c01980e00c00986, 0x1e01c81980e00c80986, 0x1f01c81980f00c80986, 0x1b81b01a00b80b00a06, 0x1d01b01a00d00b00a06, 0x1e81b81a00e80b80a06, 0x1e81d01a00e80d00a06, 0x1e81e01a00e80e00a06, 0x1b81b01a80b80b00a86, 0x1c01b01a80c00b00a86, 0x1e81b81a80e80b80a86, 0x1e01c01a80e00c00a86, 0x1e01c81a80e00c80a86, 0x1e81e01a80e80e00a86, 0x1f01b81b00f00b80b06, 0x1d81c01b00d80c00b06, 0x1d81d01b00d80d00b06, 0x1f01d81b00f00d80b06, 0x2102082000900880806, 0x2402082000c00880806, 0x2502082000d00880806, 0x2382102000b80900806, 0x2482102000c80900806, 0x2202182000a00980806, 0x2402182000c00980806, 0x2482182000c80980806, 0x2382202000b80a00806, 0x2502202000d00a00806, 0x2502482000d00c80806, 0x2282102080a80900886, 0x2582102080d80900886, 0x2402282080c00a80886, 0x2682282080e80a80886, 0x2582402080d80c00886, 0x2582502080d80d00886, 0x2682502080e80d00886, 0x2382282100b80a80906, 0x2702382100f00b80906, 0x2702482100f00c80906, 0x2302202180b00a00986, 0x2602202180e00a00986, 0x2402302180c00b00986, 0x2602402180e00c00986, 0x2602482180e00c80986, 0x2702482180f00c80986, 0x2382302200b80b00a06, 0x2502302200d00b00a06, 0x2682382200e80b80a06, 0x2682502200e80d00a06, 0x2682602200e80e00a06, 0x2382302280b80b00a86, 0x2402302280c00b00a86, 0x2682382280e80b80a86, 0x2602402280e00c00a86, 0x2602482280e00c80a86, 0x2682602280e80e00a86, 0x2702382300f00b80b06, 0x2582402300d80c00b06, 0x2702582300f00d80b06, 0x2782682380f80e80b86, 0x2782602400f80e00c06, 0x2782502480f80d00c86, 0x2782602480f80e00c86, 0x2782682500f80e80d06, 0x2782682600f80e80e06, 0x2902882800900880806, 0x2c02882800c00880806, 0x2d02882800d00880806, 0x2b82902800b80900806, 0x2c82902800c80900806, 0x2a02982800a00980806, 0x2c02982800c00980806, 0x2c82982800c80980806, 0x2b82a02800b80a00806, 0x2d02a02800d00a00806, 0x2d02c82800d00c80806, 0x2a82902880a80900886, 0x2d82902880d80900886, 0x2c02a82880c00a80886, 0x2e82a82880e80a80886, 0x2d82c02880d80c00886, 0x2d82d02880d80d00886, 0x2e82d02880e80d00886, 0x2b82a82900b80a80906, 0x2c82a82900c80a80906, 0x2f02b82900f00b80906, 0x2f02c82900f00c80906, 0x2b02a02980b00a00986, 0x2e02a02980e00a00986, 0x2c02b02980c00b00986, 0x2f02b02980f00b00986, 0x2e02c02980e00c00986, 0x2e02c82980e00c80986, 0x2b82b02a00b80b00a06, 0x2d02b02a00d00b00a06, 0x2e82b82a00e80b80a06, 0x2e82d02a00e80d00a06, 0x2e82e02a00e80e00a06, 0x2b82b02a80b80b00a86, 0x2c02b02a80c00b00a86, 0x2e82b82a80e80b80a86, 0x2e02c02a80e00c00a86, 0x2e02c82a80e00c80a86, 0x2e82e02a80e80e00a86, 0x2f02b82b00f00b80b06, 0x2d82c02b00d80c00b06, 0x2d82d02b00d80d00b06, 0x2f82e82b80f80e80b86, 0x2f82d82c00f80d80c06, 0x2f82e02c00f80e00c06, 0x2f82d02c80f80d00c86]
private def coreWords_8 : List Nat := [0x2f82e02c80f80e00c86, 0x2f82e82d00f80e80d06, 0x2f82e82e00f80e80e06, 0x1901881801101081006, 0x1c01881801401081006, 0x1d01881801501081006, 0x1b81901801381101006, 0x1c81901801481101006, 0x1a01981801201181006, 0x1c01981801401181006, 0x1c81981801481181006, 0x1b81a01801381201006, 0x1d01a01801501201006, 0x1d01c81801501481006, 0x1a81901881281101086, 0x1d81901881581101086, 0x1c01a81881401281086, 0x1e81a81881681281086, 0x1d81c01881581401086, 0x1d81d01881581501086, 0x1e81d01881681501086, 0x1b81a81901381281106, 0x1c81a81901481281106, 0x1f01b81901701381106, 0x1f01c81901701481106, 0x1f01d81901701581106, 0x1b01a01981301201186, 0x1e01a01981601201186, 0x1c01b01981401301186, 0x1f01b01981701301186, 0x1e01c01981601401186, 0x1e01c81981601481186, 0x1f01c81981701481186, 0x1b81b01a01381301206, 0x1d01b01a01501301206, 0x1e81b81a01681381206, 0x1e81d01a01681501206, 0x1e81e01a01681601206, 0x1b81b01a81381301286, 0x1c01b01a81401301286, 0x1e81b81a81681381286, 0x1e01c01a81601401286, 0x1e01c81a81601481286, 0x1e81e01a81681601286, 0x1f01b81b01701381306, 0x1d81c01b01581401306, 0x1d81d01b01581501306, 0x1f81e81b81781681386, 0x1f81f01b81781701386, 0x1f81d81c01781581406, 0x1f81e01c01781601406, 0x1f81d01c81781501486, 0x1f81e01c81781601486, 0x1f81f01c81781701486, 0x1f81e81d01781681506, 0x1f81f01d81781701586, 0x1f81e81e01781681606, 0x2102082001101081006, 0x2402082001401081006, 0x2502082001501081006, 0x2482102001481101006, 0x2202182001201181006, 0x2402182001401181006, 0x2482182001481181006, 0x2382202001381201006, 0x2502202001501201006, 0x2282102081281101086, 0x2402282081401281086, 0x2682282081681281086, 0x2582402081581401086, 0x2582502081581501086, 0x2682502081681501086, 0x2382282101381281106, 0x2482282101481281106, 0x2702382101701381106, 0x2702482101701481106, 0x2302202181301201186, 0x2602202181601201186, 0x2402302181401301186, 0x2702302181701301186, 0x2602482181601481186, 0x2702482181701481186, 0x2382302201381301206, 0x2502302201501301206, 0x2682382201681381206, 0x2682502201681501206, 0x2682602201681601206, 0x2382302281381301286, 0x2402302281401301286, 0x2682382281681381286, 0x2602402281601401286, 0x2602482281601481286, 0x2682602281681601286, 0x2702382301701381306, 0x2582402301581401306, 0x2782682381781681386, 0x2782602401781601406, 0x2782502481781501486, 0x2782602481781601486, 0x2782682501781681506, 0x2782682601781681606, 0x2902882801901881806, 0x2c02882801c01881806, 0x2d02882801d01881806, 0x2b82902801b81901806, 0x2c82902801c81901806, 0x2a02982801a01981806, 0x2c02982801c01981806, 0x2c82982801c81981806, 0x2b82a02801b81a01806, 0x2d02a02801d01a01806, 0x2d02c82801d01c81806, 0x2a82902881a81901886, 0x2d82902881d81901886, 0x2c02a82881c01a81886, 0x2e82a82881e81a81886, 0x2d82c02881d81c01886, 0x2d82d02881d81d01886, 0x2e82d02881e81d01886, 0x2b82a82901b81a81906]
private def coreWords_9 : List Nat := [0x2c82a82901c81a81906, 0x2f02b82901f01b81906, 0x2f02c82901f01c81906, 0x2b02a02981b01a01986, 0x2e02a02981e01a01986, 0x2c02b02981c01b01986, 0x2e02c02981e01c01986, 0x2e02c82981e01c81986, 0x2f02c82981f01c81986, 0x2b82b02a01b81b01a06, 0x2d02b02a01d01b01a06, 0x2e82b82a01e81b81a06, 0x2e82d02a01e81d01a06, 0x2e82e02a01e81e01a06, 0x2b82b02a81b81b01a86, 0x2c02b02a81c01b01a86, 0x2e82b82a81e81b81a86, 0x2e02c02a81e01c01a86, 0x2e02c82a81e01c81a86, 0x2e82e02a81e81e01a86, 0x2f02b82b01f01b81b06, 0x2d82c02b01d81c01b06, 0x2d82d02b01d81d01b06, 0x2f82e82b81f81e81b86, 0x2f82d82c01f81d81c06, 0x2f82e02c01f81e01c06, 0x2f82d02c81f81d01c86, 0x2f82e02c81f81e01c86, 0x3b03a03981b01a01986, 0x3f03b03981f01b01986, 0x3e03c83981e01c81986, 0x3b83b03a01b81b01a06, 0x3d03b03a01d01b01a06, 0x3e83b83a01e81b81a06, 0x3e83d03a01e81d01a06, 0x3e83e03a01e81e01a06, 0x3503083002502082006, 0x3283103082282102086, 0x3683283082682282086, 0x3583403082582402086, 0x3683503082682502086, 0x3483283102482282106, 0x3703583102702582106, 0x3683603282682602286, 0x3903883802102082006, 0x3b83903802382102006, 0x3c83903802482102006, 0x3c03983802402182006, 0x3b83a03802382202006, 0x3d03a03802502202006, 0x3d83903882582102086, 0x3e83a83882682282086, 0x3f03d83902702582106, 0x3b83b03a02382302206, 0x3d03b03a02502302206, 0x3e83b83a02682382206, 0x3e83d03a02682502206, 0x3e83b83a82682382286, 0x3e03c03a82602402286, 0x3e03c83a82602482286, 0x3e83e03a82682602286, 0x3383103002b82902806, 0x3503483002d02c82806, 0x3283103082a82902886, 0x3683283082e82a82886, 0x3683503082e82d02886, 0x3383283102b82a82906, 0x3483283102c82a82906, 0x3383303282b82b02a86, 0x3403303282c02b02a86, 0x3683383282e82b82a86, 0x3783683502f82e82d06, 0x3903883802902882806, 0x3c03883802c02882806, 0x3d03883802d02882806, 0x3b83903802b82902806, 0x3c83903802c82902806, 0x3c03983802c02982806, 0x3c83983802c82982806, 0x3d03c83802d02c82806, 0x3a83903882a82902886, 0x3c03a83882c02a82886, 0x3e83a83882e82a82886, 0x3e83d03882e82d02886, 0x3b83a83902b82a82906, 0x3c83a83902c82a82906, 0x3b83b03a82b82b02a86, 0x3c03b03a82c02b02a86, 0x3e83b83a82e82b82a86, 0x3f83d03c82f82d02c86, 0x3f83e83d02f82e82d06, 0x3a03983803203183006, 0x3e03a03983603203186, 0x3e03c03983603403186, 0x3f83e03c03783603406, 0x1081000880800080006, 0x1101000900800100006, 0x1181000980800180006, 0x1201000a00800200006, 0x1381000b80800380006, 0x1401000c00800400006, 0x1481000c80800480006, 0x1501000d00800500006, 0x1101080900880100086, 0x1281080a80880280086, 0x1401080c00880400086, 0x1501080d00880500086, 0x1581080d80880085, 0x1681080e80880680086, 0x1281100a80900280106, 0x1381100b80900380106, 0x1481100c80900480106, 0x1581100d80900105, 0x1701100f00900700106, 0x1201180a00980200186, 0x1301180b00980300186, 0x1401180c00980400186, 0x1481180c80980480186, 0x1601180e00980600186, 0x1701180f00980700186]
private def coreWords_10 : List Nat := [0x1301200b00a00300206, 0x1381200b80a00380206, 0x1501200d00a00500206, 0x1601200e00a00600206, 0x1681200e80a00680206, 0x1301280b00a80300286, 0x1381280b80a80380286, 0x1401280c00a80400286, 0x1481280c80a80480286, 0x1601280e00a80600286, 0x1381300b80b00380306, 0x1401300c00b00400306, 0x1501300d00b00500306, 0x1581300d80b00305, 0x1701300f00b00700306, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1581400d80c00405, 0x1601400e00c00600406, 0x1781400f80c00780406, 0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1581500d80d00505, 0x1681500e80d00680506, 0x1781500f80d00780506, 0x1701580f00d80705, 0x1781580f80d80785, 0x1681600e80e00680606, 0x1781600f80e00780606, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x1881800880800080006, 0x1901800900800100006, 0x1981800980800180006, 0x1b81800b80800380006, 0x1c81800c80800480006, 0x1d01800d00800500006, 0x1901880900880100086, 0x1a81880a80880280086, 0x1c01880c00880400086, 0x1d01880d00880500086, 0x1d81880d80880085, 0x1e81880e80880680086, 0x1a81900a80900280106, 0x1b81900b80900380106, 0x1c81900c80900480106, 0x1d81900d80900105, 0x1f01900f00900700106, 0x1a01980a00980200186, 0x1b01980b00980300186, 0x1c01980c00980400186, 0x1c81980c80980480186, 0x1e01980e00980600186, 0x1f01980f00980700186, 0x1b01a00b00a00300206, 0x1b81a00b80a00380206, 0x1d01a00d00a00500206, 0x1e01a00e00a00600206, 0x1e81a00e80a00680206, 0x1b01a80b00a80300286, 0x1c81a80c80a80480286, 0x1e01a80e00a80600286, 0x1b81b00b80b00380306, 0x1c01b00c00b00400306, 0x1d01b00d00b00500306, 0x1d81b00d80b00305, 0x1f01b00f00b00700306, 0x1e81b80e80b80680386, 0x1f01b80f00b80700386, 0x1d81c00d80c00405, 0x1e01c00e00c00600406, 0x1d01c80d00c80500486, 0x1e01c80e00c80600486, 0x1f01c80f00c80700486, 0x1d81d00d80d00505, 0x1e81d00e80d00680506, 0x1f01d80f00d80705, 0x1e81e00e80e00680606, 0x2102000900800100006, 0x2182000980800180006, 0x2102080900880100086, 0x2402080c00880400086, 0x2502080d00880500086, 0x2582080d80880085, 0x2682080e80880680086, 0x2382100b80900380106, 0x2482100c80900480106, 0x2582100d80900105, 0x2702100f00900700106, 0x2202180a00980200186, 0x2302180b00980300186, 0x2402180c00980400186, 0x2482180c80980480186, 0x2602180e00980600186, 0x2702180f00980700186, 0x2302200b00a00300206, 0x2382200b80a00380206, 0x2502200d00a00500206, 0x2602200e00a00600206, 0x2682200e80a00680206, 0x2482280c80a80480286, 0x2382300b80b00380306, 0x2402300c00b00400306, 0x2502300d00b00500306, 0x2582300d80b00305, 0x2702300f00b00700306, 0x2682380e80b80680386, 0x2702380f00b80700386, 0x2782380f80b80780386, 0x2582400d80c00405, 0x2602400e00c00600406, 0x2782400f80c00780406, 0x2502480d00c80500486, 0x2602480e00c80600486, 0x2702480f00c80700486, 0x2782480f80c80780486, 0x2582500d80d00505]
private def coreWords_11 : List Nat := [0x2682500e80d00680506, 0x2782500f80d00780506, 0x2702580f00d80705, 0x2782580f80d80785, 0x2682600e80e00680606, 0x2782600f80e00780606, 0x2782680f80e80780686, 0x2782700f80f00780706, 0x2882800880800080006, 0x2902800900800100006, 0x2982800980800180006, 0x2b82800b80800380006, 0x2c82800c80800480006, 0x2902880900880100086, 0x2a82880a80880280086, 0x2c02880c00880400086, 0x2d02880d00880500086, 0x2d82880d80880085, 0x2e82880e80880680086, 0x2b82900b80900380106, 0x2c82900c80900480106, 0x2d82900d80900105, 0x2f02900f00900700106, 0x2a02980a00980200186, 0x2b02980b00980300186, 0x2c02980c00980400186, 0x2c82980c80980480186, 0x2e02980e00980600186, 0x2f02980f00980700186, 0x2b82a00b80a00380206, 0x2d02a00d00a00500206, 0x2e02a00e00a00600206, 0x2e82a00e80a00680206, 0x2c82a80c80a80480286, 0x2e82a80e80a80680286, 0x2b82b00b80b00380306, 0x2d02b00d00b00500306, 0x2d82b00d80b00305, 0x2f02b00f00b00700306, 0x2e82b80e80b80680386, 0x2f02b80f00b80700386, 0x2f82b80f80b80780386, 0x2d82c00d80c00405, 0x2e02c00e00c00600406, 0x2f82c00f80c00780406, 0x2d02c80d00c80500486, 0x2e02c80e00c80600486, 0x2f02c80f00c80700486, 0x2f82c80f80c80780486, 0x2d82d00d80d00505, 0x2e82d00e80d00680506, 0x2f82d00f80d00780506, 0x2f02d80f00d80705, 0x2f82d80f80d80785, 0x2e82e00e80e00680606, 0x2f82e00f80e00780606, 0x2f82e80f80e80780686, 0x2f82f00f80f00780706, 0x1881801081000080006, 0x1901801101000100006, 0x1981801181000180006, 0x1b81801381000380006, 0x1c01801401000400006, 0x1c81801481000480006, 0x1d01801501000500006, 0x1901881101080100086, 0x1a81881281080280086, 0x1c01881401080400086, 0x1d01881501080500086, 0x1d81881581080085, 0x1e81881681080680086, 0x1b81901381100380106, 0x1c81901481100480106, 0x1d81901581100105, 0x1f01901701100700106, 0x1a01981201180200186, 0x1b01981301180300186, 0x1c01981401180400186, 0x1c81981481180480186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1b81a01381200380206, 0x1d01a01501200500206, 0x1e01a01601200600206, 0x1e81a01681200680206, 0x1b01a81301280300286, 0x1c81a81481280480286, 0x1e01a81601280600286, 0x1b81b01381300380306, 0x1c01b01401300400306, 0x1d01b01501300500306, 0x1d81b01581300305, 0x1f01b01701300700306, 0x1e81b81681380680386, 0x1f01b81701380700386, 0x1f81b81781380780386, 0x1d81c01581400405, 0x1e01c01601400600406, 0x1f81c01781400780406, 0x1d01c81501480500486, 0x1e01c81601480600486, 0x1f01c81701480700486, 0x1f81c81781480780486, 0x1d81d01581500505, 0x1e81d01681500680506, 0x1f81d01781500780506, 0x1f01d81701580705, 0x1f81d81781580785, 0x1e81e01681600680606, 0x1f81e01781600780606, 0x1f81e81781680780686, 0x1f81f01781700780706, 0x2082001081000080006, 0x2102001101000100006, 0x2182001181000180006, 0x2482001481000480006, 0x2102081101080100086, 0x2402081401080400086, 0x2502081501080500086]
private def coreWords_12 : List Nat := [0x2582081581080085, 0x2682081681080680086, 0x2282101281100280106, 0x2382101381100380106, 0x2482101481100480106, 0x2582101581100105, 0x2702101701100700106, 0x2202181201180200186, 0x2302181301180300186, 0x2402181401180400186, 0x2482181481180480186, 0x2602181601180600186, 0x2702181701180700186, 0x2382201381200380206, 0x2502201501200500206, 0x2602201601200600206, 0x2382281381280380286, 0x2382301381300380306, 0x2402301401300400306, 0x2502301501300500306, 0x2582301581300305, 0x2702301701300700306, 0x2682381681380680386, 0x2702381701380700386, 0x2782381781380780386, 0x2582401581400405, 0x2602401601400600406, 0x2782401781400780406, 0x2502481501480500486, 0x2602481601480600486, 0x2702481701480700486, 0x2782481781480780486, 0x2582501581500505, 0x2682501681500680506, 0x2782501781500780506, 0x2702581701580705, 0x2782581781580785, 0x2682601681600680606, 0x2782601781600780606, 0x2782681781680780686, 0x2782701781700780706, 0x2882801881800080006, 0x2982801981800180006, 0x2b82801b81800380006, 0x2c02801c01800400006, 0x2c82801c81800480006, 0x2902881901880100086, 0x2c02881c01880400086, 0x2d02881d01880500086, 0x2d82881d81880085, 0x2e82881e81880680086, 0x2b82901b81900380106, 0x2c82901c81900480106, 0x2d82901d81900105, 0x2f02901f01900700106, 0x2b02981b01980300186, 0x2c02981c01980400186, 0x2c82981c81980480186, 0x2e02981e01980600186, 0x2f02981f01980700186, 0x2b82a01b81a00380206, 0x2d02a01d01a00500206, 0x2e02a01e01a00600206, 0x2e82a01e81a00680206, 0x2b82a81b81a80380286, 0x2c02a81c01a80400286, 0x2c82a81c81a80480286, 0x2b82b01b81b00380306, 0x2c02b01c01b00400306, 0x2d02b01d01b00500306, 0x2d82b01d81b00305, 0x2f02b01f01b00700306, 0x2e82b81e81b80680386, 0x2f02b81f01b80700386, 0x2f82b81f81b80780386, 0x2d82c01d81c00405, 0x2e02c01e01c00600406, 0x2f82c01f81c00780406, 0x2d02c81d01c80500486, 0x2e02c81e01c80600486, 0x2f02c81f01c80700486, 0x2f82c81f81c80780486, 0x2d82d01d81d00505, 0x2e82d01e81d00680506, 0x2f02d81f01d80705, 0x2f82d81f81d80785, 0x2e82e01e81e00680606, 0x2f82e01f81e00780606, 0x2f82f01f81f00780706, 0x1881801081000880806, 0x1901801101000900806, 0x1981801181000980806, 0x1a01801201000a00806, 0x1b81801381000b80806, 0x1c01801401000c00806, 0x1c81801481000c80806, 0x1d01801501000d00806, 0x1901881101080900886, 0x1a81881281080a80886, 0x1c01881401080c00886, 0x1d01881501080d00886, 0x1e81881681080e80886, 0x1a81901281100a80906, 0x1b81901381100b80906, 0x1c81901481100c80906, 0x1f01901701100f00906, 0x1a01981201180a00986, 0x1b01981301180b00986, 0x1c01981401180c00986, 0x1c81981481180c80986, 0x1e01981601180e00986, 0x1f01981701180f00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1d01a01501200d00a06, 0x1e01a01601200e00a06, 0x1e81a01681200e80a06, 0x1b01a81301280b00a86, 0x1b81a81381280b80a86, 0x1c01a81401280c00a86]
private def coreWords_13 : List Nat := [0x1c81a81481280c80a86, 0x1e01a81601280e00a86, 0x1e81a81681280e80a86, 0x1b81b01381300b80b06, 0x1c01b01401300c00b06, 0x1d01b01501300d00b06, 0x1f01b01701300f00b06, 0x1e01c01601400e00c06, 0x1d01c81501480d00c86, 0x1e01c81601480e00c86, 0x1e81d01681500e80d06, 0x1e81e01681600e80e06, 0x2082001081000880806, 0x2102001101000900806, 0x2182001181000980806, 0x2202001201000a00806, 0x2382001381000b80806, 0x2402001401000c00806, 0x2482001481000c80806, 0x2502001501000d00806, 0x2102081101080900886, 0x2282081281080a80886, 0x2402081401080c00886, 0x2502081501080d00886, 0x2682081681080e80886, 0x2282101281100a80906, 0x2382101381100b80906, 0x2202181201180a00986, 0x2302181301180b00986, 0x2402181401180c00986, 0x2482181481180c80986, 0x2602181601180e00986, 0x2302201301200b00a06, 0x2382201381200b80a06, 0x2502201501200d00a06, 0x2602201601200e00a06, 0x2682201681200e80a06, 0x2302281301280b00a86, 0x2382281381280b80a86, 0x2402281401280c00a86, 0x2482281481280c80a86, 0x2602281601280e00a86, 0x2682281681280e80a86, 0x2382301381300b80b06, 0x2682381681380e80b86, 0x2602401601400e00c06, 0x2502481501480d00c86, 0x2682601681600e80e06, 0x2882801881800880806, 0x2902801901800900806, 0x2982801981800980806, 0x2a02801a01800a00806, 0x2b82801b81800b80806, 0x2c02801c01800c00806, 0x2c82801c81800c80806, 0x2d02801d01800d00806, 0x2902881901880900886, 0x2a82881a81880a80886, 0x2d02881d01880d00886, 0x2e82881e81880e80886, 0x2a82901a81900a80906, 0x2b82901b81900b80906, 0x2c82901c81900c80906, 0x2a02981a01980a00986, 0x2b02981b01980b00986, 0x2c02981c01980c00986, 0x2c82981c81980c80986, 0x2e02981e01980e00986, 0x2b02a01b01a00b00a06, 0x2b82a01b81a00b80a06, 0x2d02a01d01a00d00a06, 0x2e02a01e01a00e00a06, 0x2e82a01e81a00e80a06, 0x2b02a81b01a80b00a86, 0x2b82a81b81a80b80a86, 0x2c02a81c01a80c00a86, 0x2c82a81c81a80c80a86, 0x2e02a81e01a80e00a86, 0x2e82a81e81a80e80a86, 0x2c02b01c01b00c00b06, 0x2d02b01d01b00d00b06, 0x2e82b81e81b80e80b86, 0x2e02c01e01c00e00c06, 0x2d02c81d01c80d00c86, 0x2e02c81e01c80e00c86, 0x2e82e01e81e00e80e06, 0x3b83802b82801b81806, 0x3c03802c02801c01806, 0x3d03802d02801d01806, 0x3a83882a82881a81886, 0x3b83a82b82a81b81a86, 0x3c83a82c82a81c81a86, 0x3e83a82e82a81e81a86, 0x3b83b02b82b01b81b06, 0x3d03b02d02b01d01b06, 0x3e83b82e82b81e81b86, 0x3f83b82f82b81f81b86, 0x3903803103002102006, 0x3c03803403002402006, 0x3d03803503002502006, 0x3a83903283102282106, 0x3d83903583102582106, 0x3e83a83683282682286, 0x3e83d03683502682506, 0x3b83803383002b82806, 0x3c83a83483282c82a86, 0x3e83a83683282e82a86, 0x3d03b03503302d02b06, 0x3e83b83683382e82b86, 0x3f83b83783382f82b86, 0x3f83c83783482f82c86, 0x3e83d03683502e82d06, 0x3f83d03783502f82d06, 0x1801000800004, 0x1881080880084, 0x1901100900104, 0x1981180980184, 0x1a01200a00204, 0x1a81280a80284, 0x1b01300b00304]
private def coreWords_14 : List Nat := [0x1b81380b80384, 0x1c01400c00404, 0x1c81480c80484, 0x1d01500d00504, 0x1d81580d83, 0x1e01600e00604, 0x1e81680e80684, 0x1f01700f00704, 0x1f81780f80784, 0x2001000800004, 0x2081080880084, 0x2101100900104, 0x2181180980184, 0x2201200a00204, 0x2281280a80284, 0x2301300b00304, 0x2381380b80384, 0x2401400c00404, 0x2481480c80484, 0x2501500d00504, 0x2581580d83, 0x2601600e00604, 0x2681680e80684, 0x2701700f00704, 0x2781780f80784, 0x2801800800004, 0x2881880880084, 0x2901900900104, 0x2981980980184, 0x2a01a00a00204, 0x2a81a80a80284, 0x2b01b00b00304, 0x2b81b80b80384, 0x2c01c00c00404, 0x2c81c80c80484, 0x2d01d00d00504, 0x2d81d80d83, 0x2e01e00e00604, 0x2e81e80e80684, 0x2f01f00f00704, 0x17c1f82, 0x4001f81783, 0x1fc17c4003, 0x4041741f03, 0x4044081f01704, 0x4041f41744084, 0x40c16c1e83, 0x40c4101e81684, 0x40c1ec16c4104, 0x4141641e03, 0x4144181e01604, 0x4141e41644184, 0x41c15c1d83, 0x41c4201d81584, 0x4241541d03, 0x7c0f82, 0x6f80f80783, 0xfc07c6f83, 0x6fc0740f03, 0x6fc7000f00704, 0x6fc0f40747004, 0x70406c0e83, 0x7047080e80684, 0x7040ec06c7084, 0x70c0640e03, 0x7c0f82, 0x7f00f80783, 0xfc07c7f03, 0x7f40740f03, 0x7f47f80f00704, 0x7f40f40747f84, 0x7fc06c0e83, 0x7fc8000e80684, 0x7fc0ec06c8004, 0x8040640e03, 0x740682, 0xbe80700683, 0x7406cbe83, 0xbecbf00700684, 0xbec07406cbf04, 0xbf40642, 0xbf4bf80603, 0xbfcc000603, 0xc040540483, 0xc04c080500484, 0xc0405404cc084, 0xc0cc100500484, 0xc0c05404cc104, 0xc140340283, 0xc14c180300284, 0xc1403402cc184, 0xc1cc200300284, 0xc1c03402cc204, 0xc240240103, 0xc24c280200104, 0xc24024014c284, 0xc2c01c0083, 0xc2cc300180084, 0xc2c01c00cc304, 0xc34c380200104, 0xc34024014c384, 0xc3cc400180084, 0xc3c01c00cc404, 0xc440f40e83, 0xc44c480f00e84, 0xc440f40ecc484, 0xc4cc500f00e84, 0xc4c0f40ecc504, 0xc540e40d83, 0xc540e40dcc584, 0xc5c0e40dcc604, 0xc640d40c83, 0xc64c680d00c84, 0xc640d40ccc684, 0xc6cc700d00c84, 0xc6c0d40ccc704, 0xc740b40a83, 0xc74c780b00a84, 0xc740b40acc784, 0xc7cc800b00a84]
private def coreWords_15 : List Nat := [0xc7c0b40acc804, 0xc84c880a00904, 0xc8c09c0883, 0xc8cc900980884, 0xc94c980a00904, 0xc9cca00980884, 0xca4ca81701684, 0xcaccb01701684, 0xcb41641583, 0x7c0402, 0xee00780403, 0x7c044ee03, 0xee40740083, 0xee4ee80700084, 0xee407400cee84, 0xeec06c0183, 0xeecef00680184, 0xeec06c01cef04, 0xef40540303, 0xef4ef80500304, 0xef4054034ef84, 0xefc04c0283, 0xefcf000480284, 0xefc04c02cf004, 0xf04f080780404, 0xf0407c044f084, 0xf0c03c0003, 0xf0cf100380004, 0xf0c03c004f104, 0xf14f180500304, 0xf14054034f184, 0xf1cf200480284, 0xf1c04c02cf204, 0xf24f280680184, 0xf2406c01cf284, 0xf2cf300700084, 0xf2c07400cf304, 0xf34f380380004, 0xf3403c004f384, 0xf3c0fc0c03, 0xf3cf400f80c04, 0xf3c0fc0c4f404, 0xf440f40883, 0xf44f480f00884, 0xf440f408cf484, 0xf4c0ec0983, 0xf4cf500e80984, 0xf4c0ec09cf504, 0xf54f580d00b04, 0xf540d40b4f584, 0xf5c0cc0a83, 0xf5cf600c80a84, 0xf5c0cc0acf604, 0xf64f680f80c04, 0xf640fc0c4f684, 0xf6cf700b80804, 0xf6c0bc084f704, 0xf74f780d00b04, 0xf740d40b4f784, 0xf7cf800c80a84, 0xf7c0cc0acf804, 0xf84f880e80984, 0xf840ec09cf884, 0xf8cf900f00884, 0xf8c0f408cf904, 0xf94f980b80804, 0xf940bc084f984, 0xf9c17c1403, 0xf9cfa01781404, 0xf9c17c144fa04, 0xfa41741083, 0xfa4fa81701084, 0xfac16c1183, 0x7c0402, 0x11d80780403, 0x7c0451d83, 0x11dc0740183, 0x11dd1e00700184, 0x11dc07401d1e04, 0x11e406c0083, 0x11e51e80680084, 0x11e406c00d1e84, 0x11ec0642, 0x11ed1f00603, 0x11f51f80603, 0x11fc0540283, 0x11fd2000500284, 0x11fc05402d2004, 0x120404c0303, 0x12052080480304, 0x120404c0352084, 0x120d2100780404, 0x120c07c0452104, 0x121403c0003, 0x121403c0052184, 0x121d2200480304, 0x121c04c0352204, 0x12252280500284, 0x122405402d2284, 0x122c0240103, 0x122d2300200104, 0x122c0240152304, 0x12352380700184, 0x123d2400200104, 0x123c0240152404, 0x12452480680084, 0x124406c00d2484, 0x124c03c0052504, 0x12540fc0c03, 0x12552580f80c04, 0x12540fc0c52584, 0x125c0f40983, 0x7c0382, 0x15d00780383, 0x15d55d80700684, 0x15d407406d5d84, 0x15dd5e00700684, 0x15dc07406d5e04, 0x15e55e80600104, 0x15ed5f00203]
private def coreWords_16 : List Nat := [0x15f40540303, 0x15f55f80500304, 0x15fc04c02d6004, 0x16056080400004, 0x160d6100780384, 0x16156180500304, 0x161c04c02d6204, 0x16256280203, 0x162c01c00d6304, 0x16356380600104, 0x163c01c00d6404, 0x16456480400004, 0x164c0fc0b83, 0x19c80780383, 0x7c03d9c83, 0x19cc0640203, 0x19cd9d00600204, 0x19cc0640259d04, 0x19d59d80103, 0x19dc0540283, 0x19dd9e00500284, 0x19dc05402d9e04, 0x19e59e80480304, 0x19e404c0359e84, 0x19ec0440003, 0x19ec0440059f04, 0x19f59f80780384, 0x19f407c03d9f84, 0x19fda000480304, 0x19fc04c035a004, 0x1a05a080500284, 0x1a0405402da084, 0x1a0da100600204, 0x1a0c064025a104, 0x1a15a180103, 0x1a1c044005a204, 0x1a240fc0b83, 0x1a25a280f80b84, 0x1a240fc0bda284, 0x1a2c0e40a03, 0x1a2da300e00a04, 0x1a2c0e40a5a304, 0x1a340dc0903, 0x1a35a380d80904, 0x1a340dc095a384, 0x1a3c0d40a83, 0x1a3da400d00a84, 0x1a440cc0b03, 0x1a440cc0b5a484, 0x1a4da500c00804, 0x1a540fc0bda584, 0x1a5c0cc0b5a604, 0x1a65a680d00a84, 0x1a6c0e40a5a704, 0x1a75a780d80904, 0x1a7da800c00804, 0x1a85a881781384, 0x1a8da901601204, 0x1a9415c1103, 0x1a9415c115a984, 0x1a9daa01501284, 0x1aa414c1303, 0x7c0002, 0x1cc00780003, 0x7c005cc03, 0x1cc40740183, 0x1cc5cc80700184, 0x1cc407401dcc84, 0x1ccc06c0083, 0x1ccc06c00dcd04, 0x1cd40640103, 0x1cd5cd80600104, 0x1cddce00203, 0x1ce5ce80400384, 0x1ce404403dce84, 0x1cedcf00400384, 0x1cec04403dcf04, 0x1cf5cf80203, 0x1cfdd000700184, 0x1cfc07401dd004, 0x1d05d080600104, 0x1d0c06c00dd104, 0x1d15d180780004, 0x1d1407c005d184, 0x1d1c0fc0803, 0x1d1dd200f80804, 0x1d1c0fc085d204, 0x1d240f40983, 0x1d25d280f00984, 0x1d2c0ec0883, 0x1d2c0ec08dd304, 0x1d340e40903, 0x1d340e4095d384, 0x1d3dd400d80a04, 0x1d45d480c00b84, 0x1d4dd500c00b84, 0x1d55d580d80a04, 0x1d5dd600f00984, 0x1d640e4095d684, 0x1d6c0ec08dd704, 0x1d740fc085d784, 0x1d7c17c1003, 0x1fb80780003, 0x7c005fb83, 0x1fbc0740083, 0x1fbdfc00700084, 0x1fbc07400dfc04, 0x1fc406c0183, 0x1fc406c01dfc84, 0x1fcc0640203, 0x1fcdfd00600204, 0x1fcc064025fd04, 0x1fd5fd80103, 0x1fddfe00500484, 0x1fe5fe80500484, 0x1fec0440383, 0x1fedff00400384, 0x1fec04403dff04, 0x1ff5ff80400384, 0x1ff404403dff84]
private def coreWords_17 : List Nat := [0x1ffe0000300284, 0x1ffc03402e0004, 0x20060080300284, 0x200403402e0084, 0x200e0100600204, 0x200c0640260104, 0x201406c01e0184, 0x201e0200103, 0x20260280700084, 0x202407400e0284, 0x202e0300780004, 0x202c07c0060304, 0x20340fc0803, 0x20360380f80804, 0x20340fc0860384, 0x203c0f40883, 0x203e0400f00884, 0x20440ec0983, 0x20440ec09e0484, 0x204c0e40a03]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 15061504 0 ps8 [(11, false)] 2060 c8_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 15061504 0 ps8 [(11, false)] 2060 c8_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x2f82e82e02a82a0068601c, 0x3343043f83e03c03406141, 0x1f41640c40bc0f0080078068050048040038c1fa, 0x1f413c07806805004803802082c3, 0x27826826022806852c7, 0x2dc29c36833832852f2, 0x1700780680500480380207384, 0x14c13c1c81400d80c80c00b8078070060050048038020f3ba, 0x6c034248218200018647e, 0x19dc0740543496, 0x17c0dc0ac1c01401301080808515, 0x78068050048040038030751d, 0x40c1f41741a818810806805002095ae, 0x1f417c1741a813010806805002095b6, 0x2401c01400c45bc, 0xc1403402cc2045c1, 0x17c0fc0f40bc08c08065e8, 0x1f41c406805002055ee, 0x1f80f82698, 0x17c40026ba, 0x40c16c41036c0, 0x7406cbf036dd, 0xee004026df, 0x2741f417c0fc0e40dc0d41c01581401080b8068040038f6ea, 0xdc0cc0b806803802066ec, 0xc44c500f00e846f8, 0x17c13409008808056fa, 0xc740fc09c0a00900886705, 0x1fc1b41101000900806707, 0x17c0fc08c108080570a, 0x7406c0183712, 0x7d9c8278e, 0x2fc2942f007003001867c1, 0x6c0342f02c8290070680c, 0x9c09408c078068038680d, 0x11c11410c078068038680e, 0xdc078068050048038020780f, 0x1741f00780680500480400388810, 0x16c1041780780705811, 0x13c1041780780680506812, 0x1741040e80e00685813, 0x1f41600f00e00d80d00700600509814, 0x13c1781700780700486815, 0x13c1781400780600406816, 0x13c1780e80d00a0078070060048040a817, 0x2741f41680e80685818, 0x2741f41600e00605819, 0x13c1700f00e00d0070060050881a, 0x1fc18c0b00a0098581b, 0x40c1f417416c188108681c, 0xc540e4084381d, 0x2741f41400c0040581e, 0x1f41c4168150120581f, 0x1f41ec1481181000d80c00408820, 0x13c1780780600500480407821, 0x1f41e41501081005822, 0x1f41600f00e00d80b80700600389823, 0x1bc1c00e00d80c00600407824, 0x1cc1bc14c13c1405825, 0x40417416c0c00405826, 0x40417414413c0f00c00b8070040038a827, 0x23c1bc1600e00605828, 0x23c1bc1500d00505829, 0x1f41c40e80d00a0582a, 0x1f41c41581500e80e00b8068050038a82b, 0x2681681601500f00b8068050038982c, 0x1f41c41501480e80b80a0050048982d, 0x17c17410c0e00a0098682e, 0x1f40c8078068050048038020882f, 0x1f417c17416c0e00b00a00988830, 0x2742440680500205831, 0x1f40b80780680500480380208832, 0xc440f40843833, 0x13c0c40bc1700e00680500208834, 0x1700f00e80e00b80680500388835, 0x1f417c1740f00e80e00b80b00a0098068038c836, 0x1cc1bc0d80c00405837, 0x1700f00e00d80b80700600388838, 0x25c1dc1480c80485839, 0x40c1f41641e8168150068050883a, 0x2741f41681601500f00b8068050038a83b, 0x17c17413c10c0b00a0098783c, 0x24c1cc1580d8483d, 0x1f41e8168160150068050783e, 0x2741f41500d0050583f, 0x17c1141180b00a00986840, 0x40c2741fc1f417413c1601500f00b8078068050040038f841, 0x1641701300700380306842, 0x2e416415c1540d80d00507843, 0x1f416415c1541681380e00d80d00c8068050048038e844, 0x1f41681600f00b8080078068050048040038c845, 0x1f40e41681601400f00c80b8078068050048040038e846, 0x17c12c0a00980805847, 0x1f41740ec1681601380f00d80b80b00a80900780680500480400392848, 0x1fc1d01801501201081007849, 0x1f41740c40bc1380d8068050048038020b84a, 0x2bc15c14413c0d80c0040784b, 0x40c1f417416c164584c, 0x1f41740bc0840f0088078068050048040038c84d, 0x1f40bc1600f0080078068050048040038b84e, 0x1fc1f41e41b81381101000d00b00a0a84f, 0x1fc1b81801381201101007850, 0x2441c41500d00505851, 0x17c1241100a80900886852, 0xec0bc0841700f0088078068050048040038c853, 0x1f41e41bc0d80d00886854, 0xc540e40bc3855, 0x17c1340f40e40bc0500307856, 0x2ec16c15c1440d80c00407857, 0x1f41c41bc0d00c80500487858, 0x2d41641541440e00c00600408859, 0x1640fc0e40bc0841700f0078068050048040038d85a, 0x2741f4160140068050040020885b, 0x1501380d00b8050038685c, 0x17c0fc0bc08c1700f0080785d, 0x2c415414c1440d00c8050048885e, 0x1ec1bc19c0d80d0088685f, 0x17c11c1100a80900886860, 0x1f41c41640bc0f0080078068050048040038c861, 0x1f41bc2d00e00d80c0068050048040a862]
private def patchWords0_1 : List Nat := [0x1fc1c01a80c00b00a80887863, 0xcc0c40b80680380206864, 0xd40bc1601400600406865, 0x17c1401280c00b00a80887866, 0x1f417416c1640780500487867, 0x1f40bc1681601581500d80680509868, 0xd40bc1e01c00600406869, 0x16415c14c268238220168786a, 0x178170078070060050048040038986b, 0x1f41c4168150068050686c, 0x1f41e417c150100090088080886d, 0x1f41701681600f00b8068050040038a86e, 0x1f41e417c0dc1581500b8090088080050b86f, 0xf40c40b80680380206870, 0x1dc1cc0e80b80680386871, 0x1f40dc1e01701601581501480f00b8068050048038e872, 0x1f414c0780680500480380208873, 0x17c1340f40c40b80800780680389874, 0x16c15c0c80980805875, 0x1441500d00c80b80500480388876, 0x1f41640780680500480380208877, 0x1f41e40d00880805878, 0x24c1cc1400c00405879, 0x1440d00c80c00b8050048040038987a, 0x1f41e0168160140068040787b, 0x1fc1ac1800a0098080687c, 0x1fc1841281101080b00a0098887d, 0x27425c1f41c417c1581501401080b80a0098080050e87e, 0x2741f40bc160150060050787f, 0x1641500d80d00b80500387880, 0x1f417c1640fc1701681500f00b8080068050048040038f881, 0x1fc1f418416c16414413c1041e01c00f00e80b80a00900800680400393882, 0x17c1c01401301080a00980808883, 0x1fc1f40c41c01a8160140130128088080b885, 0x17c11c0a80900885886, 0x2742242401401281086887, 0x17c1240a80900885888, 0x17c0fc1401080c00a80807889, 0x2441c41380b8038588a, 0xbc0f80e0078060048040788b, 0x1401380c00b8040038688c, 0x1c41bc0d00c8050048688d, 0x1640f41501400c00b8080078060050048040038d88e, 0x1f41641501400f00c0078068050048040b88f, 0xbc1701581480f00700487890, 0x14c1441500680500206891, 0x2c41f416c15c1442e01e01000d80c0068040c892, 0x17c0fc08c1701300f00980808893, 0x1dc1cc1681380680386894, 0x1fc1f41ec1401181000900880809895, 0x1f41601400e80d00a0088080060040a896, 0x17c0fc08c0a00980806897, 0x1f40bc1701401380e00c0068048040038b898, 0x2742642400c00880806899, 0x24c270170158138070038789a, 0x17c0fc0f408c098080689b, 0x2c41e416414413c1f01700b8070038a89c, 0x1f41c41bc1701401380c0070040038a89d, 0xf41601501400c0060050040889e, 0xf40c40bc068050020689f, 0x1601380e00b806003868a0, 0x2401701380e00d80c0088080070060040038c8a1, 0x17c1340fc11010810008078a2, 0x14c14406803802058a3, 0xec0cc0bc0c004003068a4, 0x1f00f007806805004804003888a5, 0x2441c41680e806858a6, 0x2641e41500d005058a7, 0x17c17413c0dc0ac1c01481401300c8080068020d8a8, 0x23c1bc2401c015814004078a9, 0x23c1bc1480c804858aa, 0xe40bc08405003058ab, 0x1f41e41c014010810068ac, 0xf40c416815006805068ad, 0x17c1340f40e40bc0d005003088ae, 0xf40e415010810008068af, 0x17c1340fc0a008058b0, 0x17c1340fc08048b1, 0x16414413c0d80d005068b2, 0x1f41e00e80e00c006804078b3, 0x1f41440f41681601501300b8068050048038030d8b4, 0x16414413c1f01700e80b8068048038a8b5, 0x1f41701601501300e0070060050030a8b6, 0x1f41440f40ec170160130070060050048038030d8b7, 0x2701701481380d80c0070048040038a8b8, 0x17c1340f41500c008007806004098b9, 0x1fc1441b8180138120100068038020a8ba, 0x17c11c0fc0a448bb, 0x17414406805002058bc, 0x1f417c17413c10c0fc1481400c8088080068020d8bd, 0x1cc1bc1c015814010868be, 0x1dc1cc06803802058bf, 0x1fc1d81c015814013010878c0, 0x1f41c01980e00c009808078c1, 0xdc0841700f00b806805003888c2, 0x17c0fc0dc1c01401080c008088c3, 0x13c0bc1701500f00d807006005098c4, 0x1f417414c13c1c0178140100078050a8c5, 0x1fc1b41c00c008808068c7, 0x17c0fc11010810009008078c8, 0x1f41c816015014806005004888c9, 0xf40f80c807806005004878ca, 0x17c1381100b80a809008078cb, 0x17c0fc0f40bc08c0e006802088cd, 0x17c13c0f41601400e00c0098060050a8ce, 0x1f417c1640f41c01401380d80c00b8080078050038020f8cf, 0x17c1640fc1401080d80c008088d0, 0x23c1bc1580d848d1, 0x17c0fc0f41c01401080c008088d2, 0x15c14c13806803802068d3, 0x17c1441381000d80d00b8080078050038020c8d5, 0x1cc1c406803802058d6, 0x1fc1dc1bc1580f80e00d80b80a0078060038020d8d7, 0x17c0f40e40bc1c01400d80c0078050a8d8, 0x1fc1b81b00b80b00a80a078d9, 0x17c0fc0f40bc1c01400c008088da, 0x1f417c1440f40cc1380c00b8078068050038020d8db, 0x17c13c0f40bc08c1601400c0060050a8dc, 0x17c0fc0f40bc1c01400e00c0068020a8dd, 0x17c0f40bc1c01400d80c0078068050048020c8de]
private def patchWords0_2 : List Nat := [0x1f417c0f40bc1c01380e00d80c0088080078060050e8df, 0x1f41c01a80e00c00a808878e0, 0x1f417c0f40bc1701380e00d80c0088078068050038020f8e1, 0x1f417413c1c0178140078068050048a8e2, 0xc40940b806803802068e3, 0x1fc1f40c4160140130128118100090088080068050020f8e4, 0x1f417c1740fc0cc1c81601481180c0068050048020e8e5, 0x17417814807806005004878e6, 0x1fc17414c13c1d81c0178140078068050b8e7, 0x1fc1cc17414c13c178078068050038020b8e8, 0x1c41bc0e41f00c8068050048038020a8e9]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x24068038301d, 0x6804803831fa, 0x1f413c0e40780680500380300209232, 0x19d405401c32c3, 0xdc07806805003803002072ec, 0x170068050038008537c, 0x13c0680500380085384, 0x164170070038030010638b, 0xdc0cc06803802053ba, 0x16413c14004000854bf, 0x13c08c1700f00e00b8068038018008a4f6, 0x1f41700780680500380300208518, 0x13c140078060040018008751d, 0xe4068050038008551e, 0x680400380084528, 0x10c1f01e00f008807006002000895ad, 0x8c1781381200b803802075af, 0x1640e40b807003803001075c1, 0x1fc1c01881281101081000c00b00a0098b5dc, 0x8806805003800855dd, 0x1f41c018814012810810075f3, 0xe41501481101000c80807608, 0xc04c1005004846e4, 0x16413c05000846e6, 0x2e417416413c07005003803086ea, 0x14411415006805002066ec, 0xe40840b8070038030680f, 0xf00b80700380300106810, 0xe40bc158150108581a, 0x1e417c17408c0f00e00b80680389823, 0xd40bc0e00600400186824, 0x1e41bc0500084827, 0x17c11c0e00c0088078060040018982b, 0x1640f40e4080070038030010882c, 0x1d41bc060040018582d, 0xfc1581401301080d80c0782f, 0x17c0f40e41c01401080d80c0080078050b832, 0x8c0e80e00780680206834, 0x16c14413c1700700480107835, 0xec0842702580705836, 0x1f417c17416c1600600400188837, 0x8c0e00c00780600400187838, 0x1f416413c0fc0e41700f0078070008a83a, 0xe40f80d80b8078070050038883b, 0x17c170158070030010683e, 0x17415413c1600600400187841, 0x1f417416c1600780600400188844, 0x1f41981801401201181007845, 0x2741f41080880085846, 0xec0842f02d80705848, 0x2741f41200a0020584a, 0x1fc19c180110108100684d, 0x1dc1bc1f0070048018684e, 0x1e0068050038008584f, 0xe40bc1d81d00505853, 0xf40e40bc1701380700500380309856, 0x1bc2701d01600e00680500380309858, 0xd40bc1e01c01980e06859, 0x1f417415c0fc0f41c01a81601501400d0090088080e85a, 0xe408c138118070038018785b, 0x1f417c0bc1e01700e0078068050040008b85d, 0xe408c1701380700386860, 0x2e42f02b00700380306861, 0x13c1701601180680480400188862, 0xcc0c40680380205864, 0x1fc1741e01c0168088068040018008a865, 0xd40bc1601401180e06868, 0x40c1f41c4150068050686b, 0x1f41c4188068050008686d, 0x1dc1bc0e00c8098068038786e, 0x4141bc164154486f, 0x1f41e417c13c11c1500500308871, 0x16c14c13c1700700306872, 0x1fc0fc0bc1e01601200e8090088068050020c873, 0xf40ec0dc1401181000807874, 0xa40f00d80780700106876, 0x1fc1f41841c01601401180a8090088a877, 0x170138070038030010687a, 0x1fc19c0a8090088587e, 0x1fc1f41e00e80d00a0088068040020018008c881, 0x1ec1cc1d00500305882, 0x1f413c0b80780680500380300209884, 0x1ec1d41c41f0070038010788e, 0x1e41d41f0070038010688f, 0x2641e41100900105892, 0x17c08c1e01701380f00680380189894, 0x2ec17416c14c1140700480108896, 0x13c1041781700780686898, 0xbc08c148118100080689a, 0x23c1bc118098018589c, 0x13c1700f00e0088068008789d, 0x17c13c10c060020018689e, 0x17c13c0e408c17010807003801898a1, 0x1fc19c1701180f00b807003801898a5, 0x17416413c17807805068a8, 0x17416413c13005003068b2, 0x16413c1500d80d008868b3, 0x1fc18c1e006002001868b4, 0xc440f40c438b5, 0x1e41781701601180f00b8088068038018b8b6, 0x1fc1f41a41880a809008878b7, 0x1f406805003800858b8, 0x1f40ac1701581200f007002088ba, 0xc14034c2038bd, 0x1fc1f41c0140128118108100090088080068020d8c2, 0x1f40fc1c01781601401181000c0080a8c3, 0x17c13c10c1e01a019816078c4, 0x16410806805003800868c5, 0x2641e41300b003058c6, 0x2e41641d00d005058c8, 0x1dc1e00e80e009806801878c9, 0xf40c408c0e006802068cc, 0x40c1f417416406805000878cd, 0x1fc19c12811010858ce, 0x18c17c13c10c1e016068cf, 0x17c0fc08c1700f008068d0, 0xf40e40dc15010810068d4, 0x17c13c1040f41701400e00d80c0078070060050038030f8d5, 0x2e416418808800858db, 0x17c1340f00d807807003078dd]
private def patchWords1_1 : List Nat := [0x27c21c12811010858df, 0x1fc1dc19c1a80b80a809078e1, 0x2641e410808800858e3, 0x1f417416c0e41c01781401381300b8080068038030020f8e4, 0xfc1481181101000c808078e9, 0x1dc1bc1c80e00c809868ea, 0xf40e40dc1401081000c078eb, 0xf40e40dc1501481000c878ec, 0x1f01b016014811806803803002098ed, 0x16c13c11c17807805068ee, 0x2f417416c1640e80e006878ef, 0x1f41f817816015007806005088f0, 0x1f41c01781401381000e00b8078070060050038030e8f1, 0xe41501101081000b807003803098f2, 0x1fc1c01800c009808808078f4, 0x2741f41ec1e40e80e006878f5, 0x17c1741e008806804002001800898f6, 0x17c0fc1e01c0160140118090088080a8f7, 0x25c1ec1e41dc0e80e006878f8, 0x26423c25805000858f9, 0x40c1e81e016006858fa, 0x1741e01c0168088078068040018008a8fb, 0x1e417c1740f00e00d0088068040018a8fc, 0x1f418814010806805004000888fd, 0xc40bc1d01c818008068fe, 0x1f417c1741e01a0198068050040008a900, 0x1f41e41741644902, 0xc040440340240505904, 0x13c1080d00c00880500400088906, 0x1dc1c41bc1e00600480187907, 0xe408c1701180700380187908, 0xf40c40bc1e01c81980e0068050008a909, 0x1e41c408c1781501481401080e00d00c8098078060050040009190b, 0xe40bc050008490c, 0xbc150140108088050040008890d, 0x1fc18c0fc08c098590e, 0x23c1bc108088008590f, 0x1e417c08c1701380f00680380189910, 0xfc08c1e01c0168158108078068040018008c914, 0x17411c1781380680400387916, 0x1e417c1740f00e00980680380189917]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x7c0342003, 0x2a42942882180f0070018700c, 0x68038201d, 0x4c0442020, 0x4c0442023, 0x740442024, 0x2a42882180f0070030018712d, 0x2ac2a4078070412e, 0x2a42f8070060048040613e, 0x64054070040413f, 0x2fc2f42dc2a42240780707140, 0x1fc19c2a82902885141, 0x25423c0600400185142, 0x2c82b82a82902881a81907143, 0x1fc2b82a82902801b81907144, 0x1fc2c02a82882801c01887145, 0x2fc29c17c1f01980700187146, 0x1f41c41741781601200600400189147, 0x25c23c2600600480186148, 0x1f41e42d02882801d06149, 0xf40e4150108100514a, 0xfc09c2a8290288514b, 0x11c1f8048040038018614c, 0x2fc2a40fc09c288514d, 0x2a42882181f8018514e, 0x2cc2a42f8040414f, 0x1f41e42d02882805150, 0x1f81f00780704151, 0x11e40640703152, 0x15413c1780600405153, 0x1f41741f81e00600406154, 0xbf00700683155, 0x1541780700600400386156, 0x11fc0552003157, 0x29c15c15411c2881d81d01888158, 0x6c04c1f80400185159, 0x1f41d41f8060040515a, 0xc41501381301200b00a0715b, 0x1f41e4164134150515c, 0x16c14411c178078070615d, 0x1ec1f81d0078050048615e, 0xfc0f00c8070048018010715f, 0x1cc18c1801381201006160, 0xfc07c06c0440600186161, 0x16c15c1780780700600500480189162, 0x16c0441f81c01580780700608163, 0x2a40cc0bc2c02880a80887164, 0x1f41741641f81e81d06165, 0x1f41dc1741641f81680780600489166, 0x1f81d01681380780600500488167, 0x15c13c1780780600486168, 0x2c42a40700480105169, 0x1f41cc18c168138120100716a, 0x15c0441f81d0170078070060816b, 0x2a40fc07c044288060018010816c, 0x34070038018008516d, 0x2a40ac0442882180c80a0098050020018b16e, 0x2a40442180a80a0098068060050030028020018d16f, 0x22c2240442182080d80c00880189170, 0xfc0e40840f00700306171, 0x2142202180600300200187172, 0x11e4ee42e82d02880700300180089173, 0x2a42942142180600300200188174, 0x2a40fc09c2882182080d80a8080060030020018d175, 0x2a42f02d80780700106176, 0x2f42ec2e42880d00880807177, 0x20c0442180600300200187178, 0x2a41f40f42880a80a0088080078070048018010d179, 0xf40840a8068060028617a, 0xfc09c0840a8070068060030028917b, 0x2a42f0078070048010617c, 0x2342202180e00a009808071ef, 0x2d42bc06004001851f6, 0x3417008803841fa, 0x2a422421807807004801801081fb, 0x2e42a41f41c404c2882180f0070018a200, 0x64035fc00780705206, 0x1f417416c240208078060040018008a207, 0x17c0340880384232, 0x340f0088080070038623e, 0x13c1701100700480106266, 0x1f41a81681601401281087272, 0x1fc1f4034100080070038729b, 0x17c1140fc0e409452a7, 0x2cc2a428804000852bb, 0xb42c82a82902880a809072bd, 0xfc0a40f007807004801072e0, 0xfc0f40a42c02a82880a872e1, 0x17c0fc1f017009008808007003092eb, 0x40c1fc1e81e016012812072ec, 0xe41901881800d808807005003092ed, 0x2f42e42dc26421007001072f0, 0x2340fc2c02a82882202180e00c00b00a80a0c2f2, 0x8c0f00d807807003062f7, 0x15c124104178078060048734c, 0x341f0190070038537c, 0xf00d80700300105384, 0x1f403408808007003863ab, 0xe41501481101000c807003083ba, 0x1f41ac050020000540f, 0x2a40b42902882180f00a0098090088080078070060018011044f, 0xb40940f00780700606452, 0x7040b40940f80605454, 0xac0840f00780705455, 0x2742641980f00e00980700600189456, 0x1f41e41bc1b00500306457, 0x1fc1b40900880805458, 0x2181980f80f00700400380188459, 0x1fc2a82902881b0090088070060030020018c45a, 0x16c1141b0198030018645b, 0x341700f0070048038645c, 0x3c00c1e01c8198018645d, 0x2f42d42941e0198060018745e, 0x2a42f82d0078050048645f, 0x2742482180600480180007460, 0x1fc2b82b02a82801b81b00b80809461, 0x2cc24c2340cc0942c02a82200b00a80a0b462, 0x2ec2e41f00f00780700680608463, 0x1f417416c1e01a0198158078068050040008c464, 0x640340700184465]
private def patchWords2_1 : List Nat := [0x1fc18c0bc0940f00a00780700609466, 0x2e41f00f00780700680600408467, 0x2e42dc1f417416c1e8078060040018a468, 0x2e42dc2741f41c418c218060040018008b469, 0x1f41742502402082001e81e0078068060040018008e46a, 0x2a82902880f00c8078070048018946b, 0xdc0cc1e81b81a0546c, 0x2e41f41c42a82902882181980f0078070060048040018f46d, 0x1f41c40dc0cc044034198070048018a46e, 0xf80f00700480385496, 0x1fc1e01c016014012811874b8, 0xdc03409008003854c0, 0x1f417413c08807806802001800894f6, 0x1f41c41e01681601206518, 0x1f41e40f40e4088551e, 0x1fc1b41081000880806528, 0x2f417416c1240e00a00680500209547, 0x17c1141f01b0198170654b, 0x1fc1bc1f0150120108100070060040030018c54f, 0x341701100700385586, 0x1fc1941800a0098080659c, 0x17c0341f017007003865ae, 0x1f417c174164108060040030020018a5af, 0x17c1140341600f007003875b6, 0xdc0a40941401301280b075b7, 0x1fc1f41c00e00c00a809808808095bd, 0x1f41e414010810006805002085dd, 0x1f41e01a8168160140128761e, 0x17c1301201100a809008801086ea, 0x8c1701180e009807006002001896fc, 0x1f417c1740880600200180088704, 0x340f0090070038577a, 0xb4094178168160577c, 0x1fc1f41b01301201180a80900889780, 0x1fc1e41bc1f01101081000700309797, 0x1fc1e41dc138120110100779d, 0x6c04c2d82c02b057e8, 0x2035d1cc440f40885805, 0x1f41ac0d00a00805807, 0x1fc1e81c01a81901880b00a80889809, 0x17c1140840340f0070038780d, 0xf40c40e0068020580e, 0x1fc1c41b4034038580f, 0xfc0941701301180f06814, 0x1fc1f41c40341501301200388820, 0x340240f80e00d00c80387823, 0xac084070048038582b, 0x17c0341700f0070038683b, 0x1f417c1140f40840340e0090088078048010000d841, 0x1fc1f418c060020018684f, 0x17412c1200500200006852, 0x1fc1ec1b41900480100007856, 0x1fc1c01b01401301281187858, 0x178170070048038585f, 0x1fc1f41b40e80d00a8088048010000a864, 0x1f41ac1b0150130120686e, 0x1dc1bc1f80780600486870, 0x1f41f81780600500480400388873, 0x1f81f01781700780600500480409880, 0x1241141780780600500480408884, 0x1fc1f41ac0a00980806885, 0x1741240f41681280a80887889, 0xb40941681601280a86894, 0x1dc1a01601381200380207898, 0x1f41841a8168160128689d, 0x941681401281080a8088789f, 0x1741041280e80e00a868a1, 0x1f418416816012858a2, 0x1f41e40941c018008808078a3, 0xe408c0f807003858b6, 0x1740341f01780f007003878b8, 0x1781601201100e007806002001098dc]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x7c02c2000, 0x2a4218070018400c, 0xdc2180f00c8060018601c, 0x1f407402c1f81b8078040701e, 0x1dc19c18416c0f41281187025, 0x22c22407807040f5, 0xdc0bc0c806004801860f6, 0x2b4284078068060510a, 0x2a42180183119, 0x11e405404c00c060511c, 0x7c0240040600500480187126, 0xf40e80a0068060050020712d, 0x74018212f, 0xfc0f408c0600200186140, 0x1781500780680600500480188143, 0xfc08c0f00300185144, 0x11e406c05404c0605145, 0xf42f82d00f80600500407146, 0x2a41241d80d84149, 0xdc2180f00c8060018008714c, 0x11d8040214e, 0x11fc05404cf38068040018714f, 0x4c00c1b01a01980186150, 0x1f41741e01c00a8090088060040018a154, 0x2d42f82c80780700600487164, 0x1dc1741641f81680780700600489166, 0x1f41e40f40e4416c, 0x1fc1dc1c419c18416c13c1140f400c118078060038e16d, 0x1fc17411c0dc2181881680f00a8088060040038030020019016e, 0x2e42dc178140060040616f, 0x11c10c0f80b80385170, 0x12540fd2583172, 0xf3c0f40a4094f405173, 0x2181080c8098088078048030018008a174, 0xfc09c1a81901885175, 0x1fc18c04c00c0185177, 0x2741fc11c0f00b8098088080060040030018008d178, 0xf40cc0c41681200e06179, 0xec0940c004003001861a7, 0x2202180e00a009808007003001891ef, 0x8404c1d01b01a01980e80e00d00a0078070018d1f1, 0xc2407c02431f3, 0x19c16c11c07004051f7, 0x1681200e80e00d00b80a071f9, 0x15413c06004001851fb, 0x2102080d80a809008808071fe, 0x1cc0cc1c018808806804000881ff, 0x1ec17416c04403c1f0198078070060018b200, 0x6c0340c80900800486201, 0xf40e42d02882800d06203, 0x12552580c03204, 0x1f409c1880c00880680400088205, 0x1781681500780700680600488207, 0x2742641f81680700680600408208, 0x2f41741880880085209, 0x121406c05403c02c02400c005250048018b20a, 0x1fc18c0fc08c420b, 0xdc2180f00c8068060018720c, 0x1f41ec19c188040008620d, 0xf40e41f8160078070060720f, 0xf40e41781501080e80d00780709211, 0x740b80a0080421b, 0x9c07c0e80a80680086220, 0xf80f00d83247, 0x5401c1b81a8190038628d, 0xf40f80e807807006806004882b1, 0x1fc1b429028828052b2, 0x2cc2a404000842bb, 0x1fc19c15411c10852bc, 0xf41c01880c006004001800882d6, 0xc24024c3801800852d8, 0xc0405404cc1042dc, 0x2e428c17c10c14006004001882e6, 0x1fc19c0fc0a40a852e7, 0x1740dc09c1780f00c8060040018008a2e8, 0x26c27021807004803001872f0, 0x2ec28407003042f1, 0x1ec1cc19c18804000862f2, 0x2741fc1f42181b80b80b00a0098090080b2f4, 0x1fc1f419c1c00e80b80a804000892f5, 0x1f01680f007806806004801882f6, 0x40417416c060040018637a, 0x1f01b0070038030018638a, 0xac09c0d00780505393, 0x2f42a02980e00a00980807397, 0x16c14c040030439b, 0xf80f00c8070048539c, 0x1fc1f41740fc1e0178158068060040018008c39e, 0xf40f80e0068060040639f, 0x2f42e82a006806005002073a2, 0x24c27827007807003863a4, 0xfc1381301201000b80a073a5, 0x1f41740fc09c1781681501201000a8060040030018e3a6, 0x15411c1381300c80b80a8078060048a3a7, 0x17400c1681281180e80b80a8088060018b3aa, 0x440140e80e00a007807001883b3, 0x11c0dc09c1681280a808873b7, 0x15412c14804801853b9, 0x24821815010810006004801883bd, 0x26c24c04003043bf, 0x1ec1842f02d80705427, 0x10c148118060048018642c, 0x1d4194198060040018642f, 0x1781480f80c80485432, 0x10c1781480780700600487437, 0xf40b40840c80780600487438, 0x1fc1701301201180a8090088080018a43a, 0x19c18416c0fc07c4081a81281181080f0b446, 0x12c12411c0780705447, 0x1241101080a8090088078070844a, 0x22c204270078070544d, 0x1441101000b8090048038010000944e, 0x2a42f82f0078070048644f, 0x1dc1c81980e00c80980807456, 0x25c2202180e00a00980807459, 0x4c1f81d01b81b01a80d80c0088078a45a, 0xf408c2202180a0098080070048018a45e, 0x7c1c81a80c80a85460, 0x15c13c0e00c80985461, 0x1f81e81b81681385462]
private def patchWords3_1 : List Nat := [0x1dc1980e00c80a00980807463, 0x7c2482280c80a85468, 0x4041744083469, 0x1f417c0fc0a41200a8088080846a, 0x17c1242482280c80c00a8088846b, 0x8c2202180e00a0098080070048018a46d, 0x29c11c1d80d8446f, 0x1dc1c41bc0600480186470, 0x1dc1c41bc0600480186471, 0x1781701481380d80c00880780709472, 0x13c0441781700785473, 0x15c13c1781700d80c00b00880789474, 0x7c1701481281181106475, 0x16c11c1780780700406476, 0x441781701480785477, 0x741101000900805478, 0xcc0a40f00780700106479, 0x2741f42181980c0098040018847a, 0x29c17c16c11c2e0078068060847b, 0x1741240c00a8088547c, 0x2c41f41e41e80f80f00e80c0078070068060040018e47d, 0xf40f80e8078068060050747e, 0x64014078070018547f, 0x25c1dc1280a80285480, 0x1f41e41cc1c00f80f00e80c0078070068060040018008f481, 0x2202180e00b00a00980807482, 0x2dc29c2a80e80b80a86483, 0x25c1dc1180980185484, 0x1bc18c1980600480186485, 0x1b01980e80d00a00700400300189486, 0x1dc19c1781380a80900880388487, 0x2682200e80e00d00b80a07488, 0x19cc0659d03489, 0x25c1dc1600e0060548a, 0x19d4064054028448b, 0x1dc1981601181000e0098080848c, 0x1fc1dc19c038028010648d, 0x15c11c1e81b81a8138648e, 0xcc08c1381301200a0648f, 0xc40bc08c0e00600480187490, 0x740082491, 0x17c10c1300b00a00986492, 0x1dc19c1681381285493, 0xb408c0e00780600486494, 0x1f81781701400e80d00a00700409495, 0x1fc19c18416c1b81a813812884ef, 0x1f41f81e01b81a81701481281181080f0098088078028f4f6, 0x19c18416c10c1e81e01b81a81280e0078070068d502, 0x1dc19c18416c1340fc128118110108028b50c, 0x7403c250d, 0x12410c070048038550e, 0xf407c1e01a81601286517, 0x12410c00c1701180700487530, 0x16412410c00c1180706531, 0x1781701380700385532, 0xfc0f40841e81e01a80e07533, 0x16c10c1781180a0098080078070048a536, 0x16c1641041781701300707537, 0x16407c03c1701481301281180d00b0a53b, 0xf3c0fcf40353f, 0x17416c10c1180a00980807540, 0x6404c00c0784541, 0x4081f80700480385542, 0x16c1f81e01c01700780700608545, 0x16c0f403c1f81e81e00780608546, 0x1f81b8138038454a, 0x16c06c03cf381f8170078050008954d, 0xf40c41e81e01b81a00500088552, 0x1fc1dc19c0740545557, 0x1fc1dc19c1b00380286559, 0x1f41dc19c18402c1701281181101081000f0098080078070041159b, 0x6c05401414013011801875ca, 0x1fc1dc19c17815811809807801895cb, 0x1c413c07400c4081b81b0140078060038030c5cc, 0x13c0f41e018810806005000885d8, 0x1f41dc19c1840fc0ac02c1701481281181101081000f007905d9, 0xf40b408c1e01a8160128078050048a5e0, 0x1f41c40f41a8188140128108100088a5e2]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x740242008, 0x1dc19c16c118401e, 0xfc09c1e81b81a80880100088025, 0x1dc16c1180684026, 0xac0842027, 0x1dc1981801481201181007028, 0x7406c1b819018001060f4, 0xb408406c1e81e01a8078710a, 0x1dc16c1341201185133, 0x2f428c2f8078068040613b, 0x54f38068040414f, 0x1a418c4081c81981481187163, 0x3c00c1e01c8198516d, 0x240d80c009008800861f3, 0x1a400c4081f81e01c819814811891f5, 0x5401c1b81a819051ff, 0x1e41dc16c1181000b80a00900809220, 0x1741240a41100a8088625d, 0x19c17c16c1341805289, 0x6c01c1b819018818017015813092ad, 0x28c10c1c80c804852e6, 0x8c1c819814812011810009808092fb, 0xac09c0780504393, 0x1f41e41e80680500086396, 0x1640ac08c1c819814812011810093a2, 0x16c06c03c17011810007004001893ba, 0x27426c25c16c24011810073ff, 0x16c044178170078070641e, 0x1e01c81c01980600186429, 0x9c08c1e81b81a80f06446, 0xe40841701580705448, 0x16c0ac1781101080f0090088078070a455, 0x1fc19c0fc0f40a45459, 0x16c1440f00c8090545a, 0x1dc1341240f40dc0d406cfa81981701481281181101000f80e80c0041346b, 0xb40840780684474, 0x16c12406c01c4081481181100f80d8010b47d, 0x9c08c0f00e00685481, 0xdc09c1e81b81a854f6, 0x2182001481401201181007502, 0x1f41ec1dc17c1e01981701581301280e0080068050e50c, 0x16c07c1e01a81781701180b00a0098010b517, 0xfc0f40841e81e01a86533, 0x1f40f40c41e81a80e00a80880809536, 0x9c06c0f80f04537, 0x1fc19c07c01c1a8553b, 0xf40d41e01c01a80e06546, 0xf40ec09c03c1b80f80a0088078060a547, 0x1dc07c1e01980680506548, 0xf40ec09c110108100088754f, 0x16c13406c0541701381180700109557, 0x17c0fc08c0980805559, 0xc0407c01c0500085598, 0xfc08c1701301180f0659b, 0xec0cc1c01b014013065a7, 0x16c12c12411807055a9, 0x8c1781700f806804065ad, 0x6c0141b01a019817014811807095b9, 0x8c1e81b81a81701180f001885cc, 0xfc1b01a81881301281080a885d9, 0x17409c1781481401280f80d80c0050048b5dd, 0x1dc16c1341180f80d865df, 0x16c17817015811807065e1, 0xec0c417014811055e3, 0x13c07417814007855e4, 0x1dc08c1f81e019811806875e6, 0xe41d019018808805001000885ea, 0x1c0141f81e81e007065eb, 0x6c1381101000f00d809001085ef, 0xe415815011010810007003803095f1, 0xf40d409c1b81a819065f7, 0xec0dc1e01c81980e065f8, 0x1fc18c16c1e0198128118100098088078068050040e60f, 0x1fc19c17c10c0fc1701181000f0098a62c, 0x13c10c1e01c81981180500088634, 0x16406c1101081000f00d80b0090088a635, 0x1fc198178170118108088078070018008b649, 0xcc0c41e81b81a05650, 0x10c03c00c1481185652, 0xac0a40700300105653, 0xf40841e81e01a80a86654, 0x16c12c04403c1780780707656, 0x16c1441700700480106662, 0x16c1e01c81c01981601187666, 0xf40ac088050008000666e, 0x941401301201180b0098766f, 0x441701481100105670, 0x17c06c01c1e81b81a81901881401201181000880700100090671, 0x7c03c01c1a81901886672, 0x9c1e81b81a81901880780508673, 0x16c1781500780500486674, 0x16c15c0f40ec0980880400088675, 0x1dc1240dc06c1981481181101000f8018b676, 0xe41b81901881800900807677, 0x7c0441e81e01a80700187678, 0xc41e81e01b81a0170148070050048008b679, 0xe408c1701381300b8667a, 0x16c044178170118018667b, 0x21c1fc1dc19c078070050040867c, 0x9c1d01b81a01800a0080767d, 0xf40841e81a8188088667e, 0xcc1e81b81a0088040008767f, 0x1fc19c09c1e81b81a80780508680, 0xf404c0340f80e00606681, 0x19c0f409c04c1e81b81a8088078040018b682, 0x1fc1dc1981801481281100a0098080a683, 0x1dc1e01980600480200187684, 0x15c13c0ec0841781701481100b0088078b685, 0x8c1b81901801481181000900809686, 0x19c0f40841e81a80e00880780709687, 0x15c13c1781400780606688, 0x8c1b818014813811810008086bd, 0x6fc7000f036cb, 0x7040f80e80e007856ce, 0xfc1701481181100f00c876dc, 0x17410c1180e00a009866de, 0x1dc0fc0cc1e81b8190180148110100080040030d6e5, 0xdc0841e81b81a80b866e7, 0x1dc0f40ec0dc1980e00a009886e9, 0x1fc1dc0dc1e81481281100e80e00a8090010c6eb]
private def patchWords4_1 : List Nat := [0x7400426f4, 0xf40841e81b81a80b866fc, 0x1e41b42181601301180e00b00989704, 0x21c1dc19c4001580786712, 0xc440f409c0880400086714, 0x16c1040700304726, 0x1fc1f41c416c16409c08c1701581301280f00680400180090729, 0x1f41741641881801401007731, 0x17416c4080f80c0040673d, 0x2ec1f41c417c16c0e409c08c2c02401381100f00600400180091751, 0x1fc1f40f408c0341e81e0198068050a752, 0x1dc1981481181000e80e00b80a80a0a754, 0x13c158108050040008675a, 0x1fc1f418c178170108088078070008a75f, 0x1f01980900880800780700300189764, 0x1dc1cc1e80e80b80a06767, 0x4041dc16c1f01701481187769, 0x1f417c12409c170158088078068050008b76c, 0x1fc18c198130120118676f, 0x16c0f40e41181000880680500089772, 0x27c2741f41c409c2081401381301281181000880680400090775, 0x20c1fc1f418c1781700780708776, 0xfc09c178170148138128110088078070b791, 0x18c16c09c1e0198138128118100088078068050040008f7a0, 0x18c17c10c19811857c0, 0x18c17c16c11419811867c4, 0x1fc16c178108088078068050040008a7ca, 0x27c1fc1941701481281181101080e80e00c80a009807004003001000937cc, 0x16c14c0e408c1700b8060040018008a7ce, 0xfc09c12811010808867d3, 0x1fc1a0198130120118100782b, 0xfc09c1a81901880886835, 0x1dc1a41e00600480286837, 0x28c16c15c2f82e0078068040883a, 0x2742442780780680506848, 0x27416c278178088078068050040008a857, 0x16c1440ec0c44862, 0x1dc1981801481181000e80b80a09867, 0x16c12c124178118070686b, 0x2741fc18c16c178118100098088078068050040008e871, 0x1f81e0078068040587f, 0x16c1442702482105881, 0x1e01880e00880600086891, 0x1fc17416c10c1e01c01281188895, 0x1dc1f81e00780680486897, 0x1dc00c1e01980680206899, 0x1ec1dc19814811810068a5, 0x2741f41c417c16c0e409c08c1400e80a808006004001800908af, 0x16c1c81c019818011810078b0, 0x17416c16414807806005004888c2, 0x1fc18c08c178150140108050040008a8c5, 0x2b01b01a81a00b00a80a007807098c9, 0xf408c0f806804058cc, 0x1e41dc0fc09c1f00f00b80a0090088078070c8cf, 0x16c144034024c2817006805004898d3, 0x1fc1b81800b80a009008078d5, 0x1fc1dc1a40fc09c08868d6, 0x3c01c0d80d008858d7, 0x17c0b00a009808800868d8, 0x1f41c409c1b80e80a068da, 0x1dc1e81b80e80b80a80a078de]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x1dc17416c0704009, 0x1dc16c07c0704014, 0x1dc16c1183026, 0x1dc16c13007040ce, 0x17416c1340dc0cc1e01a01981781581201100e007807004803801120e6, 0x10c01c1d81a01100906112, 0x10c0fc02401c1d81a0170090070040a121, 0x1b41940780680605133, 0x1e41941d8050030513c, 0x1f41dc1701601580e00700608163, 0x12410c01c1d81a0090616f, 0x1f81d80780700600500407180, 0x10c0fc08c01c1d81a0170090040918c, 0x10c0fc05401c1a0170120090088040a199, 0x1f40941e01781601401200e00c091a8, 0x4041f417416c16451b1, 0x1a41942701781701281101080e00b00a009808007807001101c5, 0x16c06c01413011803061f5, 0x4041e417416c1085204, 0x15411c0dc1e81d01980d0068050018a20c, 0x1dc1ac1a0138110100060048030020018b220, 0x1781701581300705233, 0xfc1b01a0198148128110108100924d, 0x947001701301180f0078726a, 0x12c11c078068060050048018826b, 0x1e407406c1a01901800500108285, 0xfc0b414811010810062a2, 0x6c17015813011007062ad, 0x16c1041f01d819011062af, 0x1f41d81b005004003062b6, 0xc409415012010008007004801092b7, 0xfc09c12811010852c7, 0x21419417415c1d81a0178160120078070050030d2e1, 0x1dc16c0fc14811811010072fb, 0x1cc18c1a013813012062fd, 0x16c10407c3318, 0x6403c1581401101080707330, 0xfc0940300200185371, 0x1bc19c1d80500085374, 0x1fc1b41101081005388, 0x16410c1041780705391, 0x1941d805004003053a0, 0x1fc1dc0fc09c19813012011810093a2, 0x15c13c05401c00c17863b5, 0x1c01417816816006063b8, 0x1c17816816006806063d9, 0x10c01c16816006802063fe, 0x440141e01a01601200707403, 0x2142781781601380780600500389405, 0x17416c1341e01a01981781581201100e00900780700480380111409, 0x16410c0441d81a01101000e0078068050008c40b, 0xfc08c1d8178170150140130128078068050040008e40e, 0x2e416415c10c0500100087411, 0x1fc16c0f40dc1701481401381301281181000900880780680500400093418, 0xf3cc440f408c068040641a, 0x1bc16412410c1d8110100090078068050040008d427, 0x16c11c1780700405441, 0x16410c1701101000380300108445, 0x1741240cc0bc140100644b, 0x21419415c1d81a0178160138120050030008c453, 0x44178158148130078070068845a, 0x1fc1b81a81381301281107464, 0x16c130118070040030018746b, 0x2141941400c00405475, 0x15c11c10c1100380280107476, 0x1301100b00900300106478, 0x4044081f0347a, 0x1dc1cc08c1981201180e80a0847d, 0x16c06c014130118548c, 0xfc0f40ac1201181000807495, 0x1d81781701481400700500380109498, 0x1dc1840f41e81000f80d8078000949d, 0x19417c10c1a013054a5, 0x1d1cc440f408c06004064b7, 0x1f41ac1c81c0180140100080070048038030010d4bd, 0x1d41f817814007004064bf, 0x1f41cc1401281101080c0078070048040018c4c2, 0x940741701301180f007874d9, 0x841401301280c007806874eb, 0x2e417416413407003803074ef, 0x1e81b81a01701581281101080f0070048018c50c, 0x1fc1dc1a41281101086515, 0xec0941401301185517, 0x1d1c0f409407406c0786530, 0x1f41f81e01981601401201188531, 0x10405401c1781381100700108532, 0x1fc1f41ac1d01b81a01800a00809545, 0x2741f41d41a41840d00a0080854d, 0x1d0178150130090088080078050030a557, 0x1741241401000c00886565, 0x1e41dc19416c1600e006001085a2, 0x7c01c1d81d01b055a5, 0xf3c1fc18c0fc0f455a7, 0x1ec1b819017013811010075a9, 0x24017814013009008808004003095b2, 0x2e416415c15410c05000875ba, 0x1941e01a017816012011807806095df, 0xc40a407004801055e0, 0x17413c0341f01e01b8178150108100070060038d5e1, 0x1fc1e41dc150120108100070038010a5e9, 0xcc0f00d80b003055eb, 0x9c0f007003803001065ef, 0x10c10417813007806806075f1, 0x1941d81b00500400306606, 0x16410c1d81b81a0110100090078068050008c607, 0xe41701381101000900500088609, 0x16c0dc1d8178170148140130128100090088078068050009060f, 0x1281101080f00c8070048018861c, 0x2341b41981481281180c80a8098078050b636, 0x2401c00c178170566c, 0x17c0cc0340900800380100008676, 0xdc07c06404403c01c1e01a0198050010b679, 0x1e41b81a01381301201007685, 0x1481401201181000980807686, 0x18c12411410c07c01c1f81e01d8070048b6bc, 0x1fc1b411010001000066cc, 0xc0419416c14c10c1d81b01a0160130078060050008e6e5, 0x1fc0fc09403c1981181080a008896ea, 0xf40c415012010008066eb, 0x1041f81e01d8178078060770a]
private def patchWords5_1 : List Nat := [0xec0841701580705714, 0x4041f417416c188108671c, 0x17c11c0841b01a0170158110108078070068060d729, 0xf40ec0dc1481181006739, 0x6c1481181000f80f0673d, 0xbc09c1781581281101080788742, 0xcc158138110090038010774b, 0x1fc1c00c00b0088080040030874d, 0x1f41701101080f80d00c0088070050040010008d74f, 0x1dc1840f40841e85750, 0x1b41941781600780606752, 0x2041fc1dc1841781580787754, 0x1f40141d81a0188160120068050008a758, 0x18c17c10c3762, 0x6405401c3766, 0x1f413410c1040441e01a8168078050a768, 0x16c0f40e41181000680500088769, 0x1b41941041d8078070676a, 0x1d41c4170110070010676b, 0xf40c4068060050020676c, 0x19417c10c1a0476d, 0x1e41941d81b01a0130120078050008a76e, 0x1e41d8170138130110100078068050008b770, 0x12410c0441100105771, 0x1f41d81880680500400087773, 0x1f81d80700500405775, 0xe415813811010009008001087c4, 0x1fc1c41b403401c18001000087cc, 0x17c0dc02401c00c1d81a01901701301201180a0090088070050041280c, 0xe408c170138130050008780e, 0xa41601401280e0070048030010982f, 0x2782681781681601380500088831, 0x1481281101000c80906832, 0x26c24c2080400085841, 0x1fc15c0dc0841a01301201180a0090088b857, 0x1fc17c03401c1f0198188170130118070010000d867, 0x1741240f40a4140100686b, 0x15411c0dc1300c80a8078060048018a877, 0xcc0c41b81a01800806883, 0x17c10c2302202185887, 0x19406c04c1d81d00506890, 0xfc0f408c2302202186893, 0x1fc1b41d80100085897, 0x1d81880500400100086899, 0xdc0bc1e01a01980a0689b, 0xdc07c04403c01c1e01a0198170148050010c8a9, 0x15c1041280e80e00a868ba, 0x6c03414811010058bf, 0x10c01c0141d81a0198178170090070050040c8d2, 0x1c01417816816007068d3, 0x17416c1640944081480f80c888d4, 0x10c01c1d81a0198178170118090070050040008d8dc, 0xfc1401181081000c008078dd, 0x1fc19419813012011810078e2, 0xf41f816011009007807006001098e4, 0xe408407003001058e5, 0x27825807807005004068e8, 0x2a417414c12411407004801088ed, 0x1d81b007005004003068ee, 0x10c0fc01c0141d81a0170090070040a8f1, 0x17c10c0fc01c1d81a0170090070040a8f2, 0x11401c01417816807806005088f3]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x7401c1a01200f80900407004, 0x1a419c10c1d805001000870a2, 0x10c01c1d830da, 0x1e41dc07419001050f4, 0x17c16410c0a40941d8078070068050008b10d, 0x1f413c10c01c1e0190168118078050048b112, 0x12410c078070048511e, 0x1a41d81900700100086121, 0x1541141e01c01985130, 0x10c01c1900780500400387134, 0xf40c41681501200a00700480109136, 0x12410c1380780700386138, 0xec0cc0d0050030513e, 0x1f81d8178160078070060050816f, 0xfc0e40840700305171, 0x7f409407401c00c518c, 0xa40f80d00780500486191, 0x1fc06c01c1d80700400300088199, 0xbf4c00219a, 0x19c1d8188050010008619c, 0x10c01c19007805003861a8, 0x17413410c03400c05061cc, 0x1741540a41600e007004803001091f8, 0x1601301201181000a00987252, 0x1fc1dc19c09c1b8078050726f, 0x17c10c07403401c07862c2, 0x5401c07802042c3, 0xec1e01c01980f00e00c8070048030010b2df, 0x1e41d41d807001052e1, 0x2f029007004803801062e3, 0xa41e01c01a8190188078070050048a2ed, 0x1f41e40f416014012006004002092fb, 0x1a41f81f01d81781701480780409309, 0x12c178100078060050040038020010000b32e, 0x1f41ec1dc1a408c178170160080078070060c36c, 0x16c15411c1d8190010637d, 0x10c1e01c81981801781481180709391, 0x1e41dc1900380100006399, 0x10c1c81b81a81280c80b80a8839a, 0x1dc1f019007004803801073a2, 0x9c07c01c33a8, 0x1f81d816815012007807004083af, 0x1241041d8190178078060050048040010b3b8, 0x1fc18c0e40941701381300a0068050008b3bc, 0x7f408407433f5, 0x1f41dc09c1e81e01a81901881781701681381301201181000a0078070050009540b, 0x27c1fc06c220218160120118100080070b40d, 0x4041fc1741541e0168160120118940e, 0x1dc1cc1901881601401301201180a0088080c410, 0x2382301381301281200780708417, 0x17c0e41701380700380107418, 0x6c04c01c1d80500086430, 0x2bc15c15413c10c1d81c01901880e80d0088c431, 0x1e41f81d80780700506436, 0xa40941781601400780500488440, 0x1dc0f41e01c01681501381200e80e00a0b445, 0x1fc11410c0fc0e40a404401c1a01701200c80b8090080078051144d, 0x1fc1b81a01381301201007476, 0x15c11c1e81b81a8548e, 0xec0c40700480105498, 0x1dc1bc1e0160148118649a, 0x1dc1cc1e0168160120649c, 0xec0e40cc07005003001074a5, 0xe407c01c0e844a7, 0x1fc1dc19c09c07805064b7, 0xe40bc19018818007005003084d9, 0x1dc1b81781701600780700608505, 0xdc1601481201180e00987508, 0xec0c40700480105509, 0xac0a4178170078070650e, 0x1f41a41c00c00a80886512, 0x1a41f01d80780700106513, 0x1fc1f41a40fc0a45514, 0x1f417c1901881681601301201180a0090088080078050f51e, 0x1f41dc1741541e01a81601400709520, 0x1d81901781580780500400108531, 0x1e407406c1d81a00b00a0050040030020010c53b, 0xe40941d01b01a00a06540, 0xe40841f01d80705551, 0x1e01a81981601281180e00780509566, 0x1fc1f41dc1e81a81681381301201181000c00b00a8088f56f, 0x10c1e01a01981801781201180709570, 0x1dc1cc1681381205581, 0xac1a0198180178170078070050958c, 0x13411410c03417815005075a5, 0xe41b8190180090070050030010008a5b6, 0x1f41dc1e81a0178170160080078070060b5b9, 0x2fc28c2a00b00a009865bc, 0x11dc1e019816011807001875ce, 0x1f41dc0841681601280e007006095d3, 0xfc0e41e81b81a01801481281100a8080050040008e5d4, 0x13c10c0dc1200e009865d5, 0xdc0bc1601481180e065e4, 0x15414413807003801065f1, 0x941e81d01b01a00d00a07606, 0x1f41dc1740a41c0188160120118088070048030010e60e, 0x4c01c00c1b81b01a00307621, 0x1a01981601301201181007655, 0xfc0a41a81901885656, 0x1bc1d81a00e00a00980500088659, 0x16c1440700480105662, 0x1dc16c15c3671, 0x1f41e41c01901800880807679, 0xa40941781400780406680, 0x17416c13406c0341486685, 0x1c41a41d807001056bc, 0x15c0941f81d81a0178170138130120100050008d6d1, 0x941e01c81981681601200e00b00a0040030c6d6, 0x1fc0e41d81c00c0080070040038030020b6d8, 0x1dc1cc1b816813812066e1, 0x17c10c1e00f80e00a0078070060048038010c6e2, 0xa409407806005004804076e5, 0xa40f80f0070048570a, 0x341501480880780500387716, 0xfc08c1a01981800806723, 0x2c4144190090010572c, 0xe40dc0cc1b81a0180080772d, 0xcc0c41681381205756, 0x1fc1d01a01501301201007758, 0x15c13c0f40e41c8198170160875e]
private def patchWords6_1 : List Nat := [0x27c2340900880805760, 0x1e41d8070050030010008776a, 0x17c10c0b00a0098576e, 0x1dc1bc2381781381301281200e0090080078070038e770, 0x16410c0700380300106771, 0x1f41ec1e40fc1981800c00808779, 0x941781681601200e80e0777b, 0x1c01900c0090040010677d, 0x15c1a01981801681600e80e00a8977e, 0xc40941681601200e0677f, 0x1e01c81c01a0198180178170168160080078070060e781, 0xfc0941a01981800806782, 0x2682601681601281200780708783, 0xe40cc03c1b81a01800f80d00b0080078030c784, 0x6c03c1f01c81980f80d80d0088078070b785, 0x1ec1a406c1c81a8198180178170160080078070060038f786, 0x1fc1dc19c2201e81b81a81781701200a00980800780700510787, 0x1f41ec1dc1a40fc178170160088080078070060030e788, 0x15c1241f01c8190178170160078060a789, 0x6c0441f01c8190070678a, 0x1dc0f40941981781681601200e00a0098040030d78b, 0x15c1241c81a8190178170160078060a78c, 0x11404401c0141781700780508790, 0x1a406c03c0341c8198180178160088080078070060e7d5, 0x17403400c17814805067ed, 0x1f41d419408c1e01c01981701381301200e00d00b00a0098070050048030011580c, 0xa408c0e80e0078580d, 0x8c1781701600f8078070060884b, 0x1f41d419410c08c0441e01c01981701201100e00d00b00a0098050030011486f, 0xb40941781600780606871, 0x2242782700780700486887, 0xa40940d007805004868a1, 0x15c1e81b81a01681601200e00a0098a8a4, 0x29c15c11c10c1d818800878a9, 0x15c1040e80e00a858ba, 0x10c0940441b0178170160078070048030b8d2, 0x441781701200e80b80a007888dc, 0xfc0941601201180e068e6, 0x1141781200e80e00a8060050040020000b8f1, 0xa41f81d80e00a807807005001098f2, 0x16415c10c0fc0441e01d81981881780e80e00a007807005001000928f6, 0x3400417816816058f7, 0xa40f80d804048fb, 0x6c0340c809008058fc, 0x1fc1f41dc1a40fc120118100088080a8ff, 0x2241fc1f41a40780700480388901, 0x5403401c1781601486903, 0x3401c1781681601480607905, 0x1fc00c1e01a01601201180e0090078070038030010e906, 0x1941740e403401c1a0178168160148120118090070010f907, 0x6c05404c1b81a81900700608908, 0x19417415411410c0e403401c1a0178120090070010e909, 0x1741040e80e00a8590a, 0x16c0dc0a41601401280e00a8070030010b90b, 0x1f41d41941681501381200d0070050048010c90d, 0x1e81b81a01781701680780700489910, 0x17415411c1380380280107911, 0xe41b81a01901881800a0080070050030b912, 0x2641f41e416c10c00c2202181c01901601401201180f80e00780700380114913, 0x1f419c17c10c05401c1901600e09914, 0x2642540700380105915, 0x26c21c2700700105916, 0x2641e410c00c2201d81c01900f80e80e00d00a00780700480380112917, 0x12410c0441780785918, 0x1a41941d81c00e00c00780700509919, 0x10c0e40f00b8078070060048038010a91a, 0x1f41a410c0fc2601d81c01601200e00c0078070050048039091b, 0x1381200e80b80a0080070030891c, 0x2641e42701d81d0070050038030991d, 0x26400c2201d81c01a81901600f80e00c00a8078070050048038011291e, 0x1381301201000b80a0078068891f, 0x10c1201000b80a00980807920, 0x2642700700500380300107921, 0x16410c1041f01d80706922, 0x1f41f81e81b8178170168160078060a923, 0x1cc17c10c0dc1a81880e80b00a0088030b924, 0x1f41a417c0dc1e01601201180a0090088080070030e925, 0xfc06c04c1f01b81a01981801781701681600880800780710926, 0x1dc18415c1e81a01606927]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1dc0fc1780780705025, 0x1dc17817007807050cf, 0x27c0a4228208168150120090088070048030010d0d2, 0x1dc1a818816812810810008880d8, 0x1f41dc1ac06c1a01981801601200f80a0080c107, 0x1b4194164168070048038710f, 0x2fc28c0b00a00985114, 0x1e41d419c1800900880800780709115, 0x15c12c08c1381000a00807118, 0x1fc19c1800900880806131, 0x1dc17416415c1a81881681280b80a0080b133, 0xdc0841681601285134, 0xf40c41681501200700480108136, 0x1641341901881801006142, 0x1d01b81a01981800a00807147, 0x1ec1dc1ac1a0198178160120090088080078070048018f151, 0x1dc1ac0f40d409c1601200a00809154, 0x1f41dc1c01a81a01981801781601501281200900880800780700480300194159, 0x2302201501381301200e00a0098915c, 0x1f41dc1a41641781681381201000f80e80e00a8088e167, 0x1fc1dc12c1881781081000a0098088080078070d178, 0x2e02c81c81a81980f80e00c80a8098a183, 0x1741240fc09c1f0198178168160108090088080078070f1a1, 0x1741240fc0a4168088078070048010a1aa, 0xfc0841681601280b007003081b8, 0x1dc0bc08c1980a008061c6, 0x4c024ee807041d6, 0x17406c04c01c17815807807081fe, 0x1a418c0780704208, 0x1f41dc1d4168160120060048028921e, 0x1e41dc19c1a0178150128120078070048018c2aa, 0x1dc19c15c1e81a013862b0, 0x6c04c03c02c01c004f20078070030a2bb, 0x10c01c17815014807807004882bd, 0x17410c104290090088080070048038010b2cf, 0x1dc19018004803801000072f4, 0x1dc0dc1a01981801681601281200a80a0088080d2f6, 0xfc0841681601200a00700308312, 0x1dc0dc0bc1980a00806368, 0xfc0a406c0440f0078070736c, 0x15c12c1a0198180536d, 0x19c01c1e81b81a81a0178168150120078048c36f, 0x1dc16415c0fc08c0841e81c81b81a8168120100d379, 0x3400c178160148078637b, 0x2741f41ec1d41a40e80d00a08381, 0x1dc1a419c15c0fc1e81380a0088080a386, 0x1b41941a01681601206387, 0x6c04c1f80184391, 0x1f41a41740941c81a8198180168160128098088080e39e, 0x1f41e40f418016815012008808093b5, 0x1dc1840f408443bb, 0xa41c81c019818009808073bd, 0x1dc16415c1241a81681280c80a893c7, 0x6c0341c819018000063f3, 0x1e41d405401c1f007063fc, 0x18c06c04c0140705406, 0x1fc1dc0f403c1e81c81a01981681381201000a0088080f40b, 0x2281681481280e80c80a8040030940c, 0x1741641a81881801381280b80a0080a412, 0x1f40bc1e01c81c01a80e00a80889413, 0xdc0a40941c81981801781681380f8080b41b, 0x1f41e41dc17413411410c1e81d01b01a01601481280900880800700500400300100097421, 0xe40d408c1f01b81906425, 0x1781681600780700686428, 0x1741641f81e81781680780708433, 0xeec06c014344d, 0x1dc1d40d408405401c1f0198168158108090088078070f45a, 0x2301301281200b00a80a0078070945c, 0xbc03c1e01c81c01980e00d80889472, 0x341e01c81c01980700187488, 0x440141e81a016812064bf, 0x1d41b419407806004064f7, 0x1f41e415c13c1700c80987505, 0x1ec1741640541a8188180178158140128078070d506, 0x1f41741641981681200600400189511, 0x3c00c1f01c81980706545, 0xd40bc1e01c0198554e, 0x1b41941781681605562, 0xd40bc1e01c01985567, 0xfc08c0841681601200700308576, 0xfc08c1e01c81c01980f0070018957d, 0x5401c1e01c81a8048657f, 0x1a41841701201000f00a0080070958c, 0x1640fc0841701681381201000b80a0090b599, 0x1f41741241a816816012875a5, 0x1dc1bc0dc0bc0841c81a019885ad, 0x1dc1841a816816012865b3, 0xcc0a408804000855b9, 0x1f413c1e01c81a816816012885bc, 0x1f01c819819017816816007004895c7, 0x2c01c01417816815007875c9, 0x15c0dc0a41c81a01981801681201000a8088080d5cc, 0xf408c0841681601200a075ed, 0x1fc1a40fc0a41a855fa, 0x841681581501080d0088760b, 0x1d40fc0f40d40841e01a8070038010a622, 0xf40d80880500400086625, 0x640541f01c8198070663e, 0x1f41640f40a406c0441e01c81a81701681381201000a80900880700500094647, 0xeec05403cf380405657, 0x1fc1f41781701080880780700089669, 0x27c1fc108088008575f, 0x1dc1c81481281000c80a80808781, 0x1f41dc0f41e81a01781681601200f8088080c786, 0x2741f40dc1c81981801681481280c80a8080040030e788, 0x1f41e40f41c01800880807789, 0x16415c10c0a403c1e81e01a01981681200f80d80c008807800917d5, 0x1f41dc1cc1ac15c1701481280f00c80b80a80980700400090836, 0x15c12c0a00980805860, 0x26423c05000848f9, 0x1f41ac0f40c40805928, 0x1240fc08406c178170168160078070a92b, 0x15c12c1a0198180120692c, 0x2741f41ec1e4168160128120078070a92d, 0xf4084168160128592e, 0xf40ec0cc0b00400306932, 0x14c0641781701681600e80a0078070a935]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x1dc1780703025, 0xfc0f4178078070018606a, 0xf41781681601500f80e870a2, 0xf417808807807004801870b6, 0x1fc1f41440641781601501200e00d00a0078070048010f0bf, 0xf4064044178080078070048018010a0cf, 0xf4064044178160078070048018010a0d0, 0x4c0240e80d008807005001880d2, 0x1fc06404403c1d81c00e00c00a8070030010c0d8, 0xe40840f830e0, 0xf4064044178150120078070048018010b0e6, 0x1f41e01c01a81980e00c007805090ee, 0x7c16816012007001860f1, 0xdc0bc06004801850f6, 0x1781680f80f007807004870f7, 0x1d8188170138110068060050040018008b0ff, 0x841781681600f85107, 0x7c01cf30070410b, 0x1d81881501401281081000e80d00a0078070048010e10f, 0x841681601280f85110, 0x1781681601200d0090088080078070040030018d115, 0x1fc1640f40640441781681501200e00a0080078070048030011111b, 0x17406c04c1781581500780708129, 0x840f80f0078412a, 0x17407c1681200700186133, 0xef4c0405404cc205138, 0x16c16415c08c0980480380188139, 0x1541440640441781600f8088078070048030010d13e, 0x1781681601501201000e00c00a8088078070030010e13f, 0x440141781500780600480188143, 0x1640f41781681200e00b00a8088078070060048038010f14d, 0xa408c0f80700485151, 0x1741240a41680f80880700488159, 0x1fc1d81b0158150140130108070010a15e, 0x16c1640f4178150078070048040018010b160, 0xe40b41701381101000500088162, 0x1f41741241681600d00a00808166, 0x2281681401280e80c00a8070048010a167, 0x1740f407c168120070616d, 0x11dc0dc2180f00c8070018716e, 0x1fc1640f4178168150120088080078070048038030010f172, 0x1640f40441781501200f8088080078070060048010e174, 0xc406c1a01981801681501200f8080070048010d175, 0x1ec1c40700480105176, 0x1ac1841d80780705178, 0xf4084068060028517a, 0x12c11c178078050517d, 0xec0341d81c01b00c0090080048038a185, 0xa408c06c1c81981800f80808186, 0xf40ec0f80d0078060050048818b, 0x1dc08c06c1a01981801601200f80a0080b18d, 0x1dc0f40ec0dc1980e00a0718f, 0x1e41dc01c1f01a01980f80a0080078070b193, 0x1f41d81a01681501201000e00c00a8088078070d19f, 0x27c1fc1d81501401000d00c0080070038010c1a1, 0x27c1fc0f40d41e01681401280e80e00c0070048010e1a9, 0xfc08c178158150140108078070010a1be, 0x14412417807807004861c4, 0x27c1fc1040ec09c2101d8080010000a1ca, 0x3c17816015014807804871cc, 0x64054045a2007807001801081d2, 0x1f40f41681601401281080e00a091da, 0xf40441781681601401281080e00b00a0098078070e1e2, 0x1ec1841d807003051e7, 0x12407c1681600f007001871e9, 0x7c0e00c806001851ef, 0x16410417807041f2, 0x18c1901800c80b809008071fe, 0x8c07c0700184203, 0x1dc1ac1b81381201006209, 0x27c1fc100080000520a, 0x1d41ac170118070018620e, 0x1d81c01401281000c00a8080078070a219, 0x2982801c01a01981800c0080070048010b220, 0x1f41f81c01781601401081008229, 0x1641341901881805233, 0xfc0941b01a01985236, 0x1a340dda38326b, 0x164154124044070010626f, 0x7c064025a10010528d, 0x1601500e00d0060050628e, 0x1dc184168160128529f, 0x1fcc07c06402601001062aa, 0x1741641240c008852b3, 0x1641240fc1680f00d0090070068060050048030028018f2b5, 0x1f40f40e40c41c016014012882bd, 0x4041e417416442c6, 0x1f41ac1d81a015012010007807092cf, 0x1641341380b809008062ea, 0xfc0441e01781681601401200c0088080078070050030f2ed, 0xfc1381201101000b808072ef, 0x1e41d81d00d008808007003082f1, 0x1681381200f80e007806004804092f6, 0x1d8188180150140108100070010930c, 0x1941781681601501381200d0070050048030010d311, 0x1d41c41d80700105333, 0x1f41e01c01681601381281100d00c00a0098088080e348, 0x1f01781681600700300107350, 0x1d81801501401000d00c0080070010a353, 0x1f41741640f40841d81a01501201000e00c0078070048011035f, 0x1741541600e00c00a86363, 0x1f41e40f41681501200880808364, 0x1fc1f01d80700300106365, 0x1e41841d80700305366, 0x1d81b01681501200700400308367, 0x1fc1a41e01d80e00c00a8070010936f, 0x27c1fc1f41640f41e01d81501201081000e00a00800780700111370, 0x1d8168150120090088080078070040030b372, 0x1c41d80e80d00a00700480108373, 0x1f41741640f40841d81501201000e00c00880780700480110375, 0x1fc16c1d81c01b01401301280309385, 0x1d81d00d00880800780500308387, 0x16c0fc1e01c01781601401281080e00a0088c38a, 0x1fc1a40fc09c1900880780708397, 0x16415c14c1d80e00d8098078070060050048018d398, 0x1e01781681601200e00c00a8088080078070050030010f39a, 0x27c1fc1841640f40d42101d81c01b01a01501201000e0078070010001339d, 0x1e40fc0f40441781681601200e00c00a808808007807005003113a1, 0x12417815007805004863a2, 0x11e405404cf3806004063a3]
private def patchWords8_1 : List Nat := [0x1781601580e00c00a807807005093a6, 0x1c41d81a016815012007004801093a7, 0x1fc1d81d0188168150120108100070030b3a9, 0x1fc0fc08c1d81681501201081000e00c00a8070030010f3ac, 0x1e01d81c01601401281200e00a0078070010c3b2, 0x14412404417807853b4, 0x1741640f40841781501401200f808807807006004803803001113b5, 0x12c12417807807053bf, 0x1d419c1a813812811063d5, 0x27c1fc1ec16c1541d81c0180140130128100030018010f3d6, 0x1640f40e40641201000a0080070030010b3ef, 0x1fc0fc0dc0540440341d8088080078070b3fa, 0x1e41d81a01681501201000c00b00a8078070048010e3fd, 0x1a41d80c00a80880780700108401, 0x1f81d81681501200e00c00a8078070050b409, 0x1041780e80e00a80780707415, 0x2641e414c0f40540441781601200e80e00b00a80880780710416, 0xdc0cc09c168138120641b, 0xf40c4044014060050641f, 0x1641340900880805420, 0x1fc1a01301201181000a80900889421, 0x1741640fc09c1801781501200e80a80880780700480400300191422, 0x1fc16415c14c1d80d8098078060048018b423, 0x1fc1d80d80b00900300107424, 0x27c1fc2101d81501401080d00c0088070038010d425, 0x17416c13406c0345427, 0x1741640f40e4100542a, 0x1840fc0f40841d8078070030842b, 0x1ec1e01a80e00c80c00a8060048942d, 0xf4150108100098088080060040018a42e, 0x1d81d01a0168150120100070030943c, 0x1b40f41e01c01a80e00c80a8843d, 0xfc0f40841d81a0198170120118100078070018d43f]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1780702025, 0x178070204f, 0x1f41dc0f40780700186054, 0x1f40f40641200780700187068, 0x1f417c1741240f41681600e00a0906a, 0x1f417c0fc0a4120080606b, 0x1f41dc1740f41681600f8080078070050048010d06d, 0x1f41740f41200780700187073, 0xfc064170080070018010707e, 0x6400c0f0078070048018707f, 0x8407c0f00700185099, 0x1f41c41741e0168120609a, 0x1f40f40e40a41e01c0120088080078070018c0a0, 0xcc0f007003803001060a2, 0x1f41dc17c1740bc08c1881680e00a0080b0a3, 0x17c1641040e41d81381100a880a5, 0x6404c1d807807050a6, 0x1fc1f40f41e01c01801501201081000e00a0080d0ab, 0x1f41dc1740f40841681600f8070048030010c0ac, 0x1f417c0f41c01981801681501081000e80a8088d0b0, 0x1f40f41e01c01801681501201081000e00a8070048010f0b1, 0x17c0fc08c08040b3, 0x1f40f40e41601280a006002880b6, 0x1741641e01c01b01a81a01401280e00a80a007807003803100bd, 0xec0dc0f007004801860bf, 0xf405404cf400f807001801080cf, 0x1f41dc17c1741041e01a8168120060018b0d0, 0xe40a41e81e01d81d01c80f80d00a808808007807006004801910d1, 0x4403402400407005060d4, 0xd40bc06004001850d5, 0xc40941681501200a007004801090dc, 0x1fc1d80b00a009805001000880e6, 0x17c1741141e01a019812070ed, 0xf41e01c01a81681381200f80a0078050048008d0f1, 0xdc0cc1681381200a060f2, 0x15c12417007004801060f7, 0x1f41e41dc0f416813812008808090f9, 0xfc0e40940f007003001870fc, 0x1f41dc0f41e01681601200f80e00a0078050048d0ff, 0x1f40f40a41e0168120088078070018a100, 0xf40941e81d01b01a00f80a0078060040b101, 0x14c10c0cc08c0a00780700488106, 0x27c1fc1180980185107, 0x14c10c0e41681500e80a0078070048a109, 0x1dc15c08c1681381201000a0080910c, 0x1fc1c01980c00b0098088080810e, 0x1641680f00e8088070068008810f, 0x1f417c0fc0a41801201000a88111, 0x1fc16415c14c0fc1d80d8078060048018b114, 0x1f41740f40640441d81200f80e00a0080078070030010f115, 0x841d81c0188168160128108088070048010c116, 0x17c17410c1e01a01981207118, 0x1fc1d81600e0070060050038030010a11b, 0x1641040a40841d01981701680e8088070018010d11d, 0x1fc0fc08c1d80a0050010008811f, 0x1fc0fc08c1d80700400100088120, 0x17c1381200b80b00a00807121, 0x1741240f40a41105122, 0x1fc06c04c01c1d81600e0078070060010b124, 0xf408c0141681601200e00a0078060018b129, 0x1d01b81a0198180120100712b, 0x1fc1f418c0141e01c0060018812c, 0x1dc16415c08c1681200a0080812d, 0x1240440241700705133, 0xbc08c0e00600480186139, 0x1241e01c01a0170070060018813e, 0xf408c0141681501200f80688141, 0x1dc19c0f40841e80880780708143, 0x1f41e41dc0f41c00880807145, 0x9c1681281101080a80887148, 0x1240f41e81e01a01700e00a0078070060018c14b, 0x1f41e41dc1a01980a0080714d, 0x1fc15c08c1381101081000b00a0098080b151, 0x1f417c1c01a81200c00a80880809154, 0x1240441700e80e00a00780700189156, 0x6c0640340d00880800507157, 0x1dc17c13411c0f40941e81d01b01a01481281000f80800780600412159, 0x1741541e01c01a8515e, 0x1741540e00c00a8515f, 0x1f41741d81201000e00c00a8088078070010c160, 0x1740f40c40841681200700480109162, 0x1f41740f408c0841d8168120078070048010c168, 0x2e417416413c0b80b00a0078070048038010c170, 0x4c03c01c1501080d00887185, 0x16c1441f01b819013861a9, 0x1fc0ec0d409c08c1d81601381200e00a0050010008e27c, 0xec0f80d007805004862fd, 0x2601601281200e00a80a00780709348, 0x1fc1281101080b00a00980808370, 0x1fc1881801281101080a0098080939e, 0x1d81c018814012810810007807093ae]
private def patchWords9 : List Nat := patchWords9_0
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x1f00702000, 0x1f4070018300c, 0x1dc15c1140f4198078070040030010008b00d, 0x1dc0f408c1e01981681381301200f8078040c00e, 0x1dc1141700780700300107014, 0x1dc19c15c1140f40780700400089015, 0x1dc15c0f4110078070040030010008a016, 0x1701301180f00780700480308017, 0x1dc15c0f41e0198138120078070050a018, 0x1dc15c0f4198120110078070050030008b019, 0x1f4088078070401c, 0x1fc1e41dc16415c120110050008901e, 0xeec05401c0304021, 0x1e41dc17c15c0dc08c1981601201100f00e0c022, 0xdc0cc168138120503b, 0x1f410c0f40780700480387042, 0x1f410c00c0780705043, 0x1f418c0f405400c0780707046, 0x19c17c1801101085047, 0x1f418c0f400c0800780707048, 0x17c10c0fc0944054, 0xa408c0f0070048505f, 0x1241700700480105062, 0x1f41740f408c0640442a01e01d81401281101080780700300111068, 0x64014078070406b, 0x2a41240780700480106073, 0x1fc1dc1ac130120118100707e, 0x1341e00e0070060038030010807f, 0x9c08c0f00e04096, 0x1040e80e00a80700306099, 0x19417c10c30a0, 0x17c12c1a019818050a5, 0x16410407003040b0, 0x1dc1a417c18818011010870b7, 0xf40ac1e01a01980e007805080bf, 0x1c01400c30c5, 0x1dc17c15c0f40841a01980e00b890c9, 0x1a417c11c18840cf, 0x18c17c11430d0, 0xf80e00c80c007806060d1, 0x17c0f408c1b81881801681601200e0a0d5, 0x1f41ac17c12c40d6, 0x1f41741641244101d818807807090d8, 0x1dc16415c0f408c1200b870dd, 0x17c0f408c1681381200e00b8078060a0e8, 0x17c1641140f408c01416812006890f7, 0x17c1140fc08c0a050f8, 0x1e41dc0f408c1881601200e0070030a0f9, 0x1dc1cc1741e01200706100, 0xf408c0141e01a01980700600089101, 0x17c11c1a81901885109, 0x4041f41e41741240f41281080e00a0a137, 0x1fc1941d00d00b00a0614b, 0xc0404403c0340245164, 0x1fc1f41881681281101080a0098080a165, 0x16413c1d81d0188516d, 0x17c1341d8190188158617b]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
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
private def patch11 : Patch := patchWords11.map (unpackEntry 12 12)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 86 332 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 15061504 0 ps8 [(11, false)] 2060 c8_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c8_n12

private theorem c8_n12 (h0 : CheckpointCase_c8_n12.chunkGoal0) (h1 : CheckpointCase_c8_n12.chunkGoal1) (h2 : CheckpointCase_c8_n12.chunkGoal2) (h3 : CheckpointCase_c8_n12.chunkGoal3) (h4 : CheckpointCase_c8_n12.chunkGoal4) (h5 : CheckpointCase_c8_n12.chunkGoal5) (h6 : CheckpointCase_c8_n12.chunkGoal6) (h7 : CheckpointCase_c8_n12.chunkGoal7) (h8 : CheckpointCase_c8_n12.chunkGoal8) (h9 : CheckpointCase_c8_n12.chunkGoal9) (h10 : CheckpointCase_c8_n12.chunkGoal10) (h11 : CheckpointCase_c8_n12.chunkGoal11) : ReplayGoal 15061504 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps8) permsOK8) (by decide)
    (fun v => CheckpointCase_c8_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop := CheckpointCase_c8_n12.chunkGoal0 ∧ CheckpointCase_c8_n12.chunkGoal1 ∧ CheckpointCase_c8_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c8_n12.chunkGoal3 ∧ CheckpointCase_c8_n12.chunkGoal4 ∧ CheckpointCase_c8_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c8_n12.chunkGoal6 ∧ CheckpointCase_c8_n12.chunkGoal7 ∧ CheckpointCase_c8_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c8_n12.chunkGoal9 ∧ CheckpointCase_c8_n12.chunkGoal10 ∧ CheckpointCase_c8_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c8_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
