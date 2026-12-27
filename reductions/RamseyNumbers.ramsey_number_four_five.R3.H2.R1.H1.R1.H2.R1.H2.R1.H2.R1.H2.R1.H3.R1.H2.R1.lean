import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps20 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 6, 7], #[0, 1, 2, 3, 5, 4, 6, 7], #[0, 1, 3, 2, 5, 4, 6, 7], #[1, 0, 4, 5, 2, 3, 7, 6], #[1, 0, 4, 5, 3, 2, 7, 6], #[1, 0, 5, 4, 2, 3, 7, 6], #[1, 0, 5, 4, 3, 2, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK20 : ps20.all (permOK (FixedA 28914433)) = true := by decide +kernel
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

private def c20_n12_28input : List Nat := [0x38001044800211080040188008048801008500205010041082008050401100880208110040822008801401002280220030041006008040c010a0040204208040141008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0x8300205010040222008041401014040204208040141008402201020440202088042005008008a010800c0204018040103008280101080420202084040090808400901040120210014040a004080c00810804102020820402084082a000086100010460002052000402c0008, 0x500204021040800a081040210201042040048408200481020090200212041001408002281030008205001040500208060041040208202041040208208200841020108200821040a800040a800083080010450002031000405200080540010058002088400402840082088010, 0x450004046000806200100a400200a800400b000800e001011200204420040142008104401001880208030040806008020c01014040200888040091008200a010041402004280402808080841010028202080440404088080411010400a020011404100180808030100206020, 0x80440804088100411020400a040011408100181008030200206040500208021041000a082040210401042080048410200482020090400212081001410002282030008405001080500210060042040208402041080208210200842020108400821080a800080a800103080020, 0x2041100208220200844020108800821100a800100a800203080040450008046001006200200a400400a800800b001000e002011200404420080142010104402001880408030080806010020c02014040400888080091010200a0200414040042808028081008410200282040, 0x40301001060200a0204004440800488100105020010a0400a0208021041000a082008110400822080801410002282020030401006080040c100a0042004208400141080804210020842000908404009080401210100142000228403000880500110050022006004404020880, 0x24220100244010048800109100800a200011440180048028009002801200300240201048010209001041201004240100848004109005400100540020184004022800802300100310020052004005400800580100070020089004022100800a1010082202000c40404018080, 0xa802000b004000e008011201004420200142040104408001881008030200806040020c08014041000888200091040200a080041410004282002808400841080028210080442004088400411080400a100800c20040184001030802801100108220005044020108800821100, 0x11440100188008031000206200500240021048000a09004021200104240004848020049002009200021240100148000229003000a00500140050028006005004020a00204140020828020085002010a000821400a800400a800803080100450020046004006200800a40100, 0x821800a800800a801003080200450040046008006201000a402000a804000b008000e010011202004420400142080104410001882008030400806080020c10014042000888400091080200a100041420004284002808800841100028220080444004088800411100400a200, 0x4288002809000841200028240080448004089000411200400a400011480100190008032000206400500280021050000a0a00402140010428000485002004a00200940002128010015000022a003000c00500180050030006006004020c00204180020830020086002010c00, 0x8002030800406040080c01010180082030008406000480c0005018800103000820615002001500400610080046010006202000a404000a808000b010000e020011204004420800142100104420001884008030800806100020c20014044000888800091100200a2000414400, 0x428100025020002a041000c081001810008302000860430000184400030280006084000c02800180300030090006006000c10200181040030048006010800c40080184010030022006200200c02040188004030400806040100c02020180104030008806000500c0006018, 0x80142000828418002042800408440081044010208402040180408108081009010200a020400c04082040810208102009020420104080420810042102004420400184082008810011102000a204020240801048100089020005204000640840028102005020080a040041408, 0x204042020808400901084010210402042010408401081084008210401042010208400441084004210080842008108420011081002210100442008088400411080022210001442000188420009082001210100242004048400209080021210001242000148420005082000a10, 0x8010140802028020405001080a08008140101028010205040020a02004140080828000305040010a01002140040428200045020008a00801140c0008414001081400210180042088008405001080500210410042042008401401080180210088042009008400601084020210, 0x2040840208108200821002104206000240a00048060009011001200480241008048200809040081204010240042048200209040021208002241000248180005028000a04400140280028088005005000a041001400a0028012005001400a08040141004028100805002100a0, 0x1800180880030050006011000c00a00180820030014006001800c00480180050030201006008200c00240181004030100806004100c00420181002030100406004080c08008180401030020206002040c08004180200830200086020010c0800118080023000a02104020420, 0x40305202060a4001c14c00130060005003000a01100140050028001805008020a010009401100440108088100811008102200820440024088001111020006201000c40100188028005020100a04010140801028100105020010a040011408001280c00030140006014000c0, 0x301005248200a4824014822802900d005284100a44820148884029404805202900a4406014802c029480405284080a5021014811202900a405248040a43008148481029202205202440a42018148013029060105208220a40244148104829010905200320a40814148042829, 0x260920c02124104424804884902090920212124006424810284900850920806124040c248003849b00005390000a6900014c600029c20005324000a6180014c880029890005381000a6820014a4200290c4005212800a50300149810029122005222400a40580148070029, 0xc40092128012503002498100491220092224012482802480b004900e009260201249040249048049045009201a0125082024890404911080928090124052024880c04900580929008125081024a042049022409201481249008248601049090209240441240488248403049, 0xd0112841022501204480a4089101811200b0225201044a10208902241120148224300844848108908061120822224024444810488901091120032224081444804288904031120206224001c44d800049a4000931800126480024c30004991000931200126820024a420049, 0x9022120244424201884801310906012120822424024484810490901092120032424081484804290904032120206424001c84d800089c8001134800226300044e10008992001130c00226440044c480089c08011341002252100448620089094011202c0224c040448228089, 0x806412004c8241805048048a09020941202128240815048042a090103412000e826c00084d2001098c002132200426240084a4201090c402121280424448084980810924102124120424114084888410940482120290424406084a402109420421281084249008848601109, 0x86004132200826240104e040209a080412908082431010484a020940c04126040824488104980820924104124120824114104806820942084122410824442104a02420901484122030824016104a402209420441281088240891048052209240241218048242409049011209, 0x420806224100c4442018a024031014806220300c4016018a102031408406204480c40290189201031202206202440c40098188300831041106201220c408241880848310019062040a0c402141882018310103062000e0c6c00104e400209a4004131800827080104c900209, 0x260a20c02144104428804885102090a20212144006428810285100850a20806144040c288003851b00006348000c7080018c900031860006322000c7020018d04003140c006260400c4488018889003120a006202c00c40380189808031241006241200c41140188068031, 0xb0000a34800146480028c30005191000a34100145030028981005112200a2224014482802880b005100e00a26020144904028904805104500a201a0145082028890405111080a28090144052028880c05100580a28408145021028811205100a40a248041448088288091051, 0x11201224140244058048807009130101224820244824048822809100d01228410244482048888409140481220290244406048802c09142041228108244089048805209120221220244244009848830089104111220122244082448800c8910205122010a244100c488003891, 0xe02226020444824088822811100d02222410444442088a02411101482222030444016088a10211140842220448444029088920111120222220244444009888808491100072236000246900048e10009192001230c00246440048e040091a0801228180244c080488910091, 0x40c08226041044488208905041100e082260210449042089048411045082201a1045082208890441111088228091044406208a1024114084822044904402920892014112022822004d044021608d800111a4002238100446820088a060111302022224404444480889050111, 0x580c29008185081030a04206102240c20148184900830860106109020c24044184048830840306100260c20c02184104430804886102090c20212184006430810286100850c20806184040c308003861b0008234801047080208c90041186008232201047020208d040411, 0xb0000c39000186900030c600061c2000c32400186180030c88006189000c38100186820030a4200610c400c21280185030030981006112200c2224018482803080b006100e00c26020184904030904806104500c201a0185082030890406111080c28090184052030880c061, 0x45044201a0885082110890422111084428090884052110880c22100584429008885081110a04222102244420148884900910860122109024424044884048910840322100264420c028841045108048a21020944202128840065108102a2100854420806884040d108003a21, 0x60148208229040245208104a41010948200329040815208042a4104034820206904001d20d800221c8004434800887080110c90022186004432200886240110d0402210c40442128088503011098102211220442224088482811080b022100e044260208849041109048221, 0x86004821880904250120a060241302048224409044481209050241016048201c0904c041209208241209048208a0904034120a1042411208482221090501212080a4241101848200b0905021120811224100a448248049043009208481241202248202449042019208013241, 0x209030208a06040340c0a104181120830222106050120c080a4181101830200b06052010c0a102181408430204486040290c092011810c0230212046040488c0840318100263020c026041044c08048981020930202126040064c0810298100853020806604040cc08003981, 0x589029009205081240a04248100a49021805204240a4080914810806902004d2041806408208c8100919020413204042640800cc8102059020807204040e408003c81a40030324006061800c0c880181484030212806050300c08910181016030201c0604c040c09208181, 0x19a02040b4040216808201d010103a02000f406c00240e400481a4009031801207080240c90048186009032201206240240e040481a080902908120431024084a048140c090202c12049042409048481045090201a1205082240890448111089028091204052240880c481, 0x50d200061a52013008104e01c800a034801406300280c8805018900a02908140431028084a05010160a02482140482428082285014208a022211404406280802c5012402a021805404240a8090115010122a02100d404009a808300d010411a0201234040826808084d01, 0x2200d202401a4028034803006920100d220201a4104034804806900500d280101a4402034810406901080d200901a4006034a00206908040d204081a4021034801206920020d210041a4100834808106900220d2000c1a4100434810086901010d201021a40044348004869, 0x20145201028a40045148004a29000545200068a7000034d00006990000d260001a6200034a40006984000d248001a4300034c10006942000d224001a4180034c08006911000d212001a6020034a04006920800d280801a4210034822006901400d201801a48080348810069, 0x90045301008a50201149040229404045210808a41101148060229102045204408a40281148030229201045220208a41041148048229005045280108a44021148104229010845200308a50011148402229020445201088a40091149001229080245202048a40089148003229, 0x20449201089240091249001249080249208049240409248011249000649208029240805248080a49008149200229240025248002a49000349380008a6800114c800229300045310008a5200114c200229240045218008a6080114a10022912004520c008a60401148880229, 0x48004924800924300124a10024912004920c009244401248480249408049241009250101248420249044049201809244081248110249012049201409240181249008249101049208209240241248028249400849220109240821248084249004849200309250011248402249, 0xc0031304006250800c4c080189090031301006250200c48420189014031220206241040c48048189400831202106240120c4800c189080431204086240210c49001189080231208046240408c48011189000631208026240404c480409890009312000a624000cc49800249, 0x4100e201201c4014038a00407110080e204101c4042038802407100180e280081c4081038804207100240e240041c4100838808107100220e2000c1c4100438810087101010e201021c4004438800487100050e200061c70000c4c800189880031290006261000c49200189, 0x40132202026440204c880089910009322000a644000cc8d00007130000e308001c4900038c10007142000e224001c4180038c08007111000e301001c5020038904007140400e208801c4050038806007120200e220401c4088038809007100a00e200c01c48040388808071, 0x4029220045244001a48c800191300032304006450800c88900191808032241006450100c88060191202032220406440880c8809019100a032200c06448040c88808191009032200a06440820c88024191001832280086440810c88042191002432240046441008c88011191, 0x84a220049444800a8880815110022a22000d446400248980049182009228401244480248c08049180809228101244820248a020491202092220412440882488050491006092240212444042488048491005092280112444022488024491400492201092440092489001491, 0x184c20408984021130801226120024c20204984008930800326104014c204029840405308040a6100114c200129840015308001a613000a22840144444028890405114040a22204144401828890085111010a220121444014288a0045111008a2200314450012888102511, 0x401b0204036040406c08004d810005b020007606800130980026124004c20c00986040130888026180804c2410098411013080a026100c04c24040984408130811026101204c20140984018130900826110104c20820984024130802826110084c204109840421308024261, 0x10004d210009a4100134810026901004d201009a4010134801026900104d200109a4001134800126900014d290016061002c086005814200b0302016050202c082205810220b0208216040142c0a0045811008b0202116040122c0800c5810802b020805604040ac08003581, 0x100180818030083006000600c04080180410030002006020200c02040180008030100006010000c0000019f3ee02e0002c8a0005912000b2220016441002c881005910100b2201016440102c880105910010b2200116440012c880015910001b2300009a50001349000269, 0x20405808000b008001600040240404048000809010001201000240000048002007010300e010601c000c038081007008200e000401c0404038040807000100e020001c0200038000007000300a02040140208028001005010100a01020140004028080005008000a0000014, 0x2240980048130108026011004c00200980838130087026020c04c02180980030130105026010a04c04100980420130004026010604c02080980010130101026010204c04000980400130000026000603c040807804100f000201e010203c000407808000f008001e000402c, 0x4240a8044815010802a0110054041c0a8043815010602a010c05400180a8082815008502a020805402100a8002015010302a0106054000c0a8081015008202a000405404040a8040815000102a020005402000a8000015000c026021604c022c098085013008a026021204c, 0x2080b8001017010102e010205c00040b8080017008002e000005c00640a804c015009702a012c05402540a808a015009302a012405404440a8088015001002a011e05402380a8007015010d02a011a05400340a8086015008c02a0018054042c0a8045815010a02a0114054, 0x2100c80418190102032010406404040c80408190080032000006400440b8048017001002e021e05c04380b8086817008c02e021605c002c0b8085017008902e021005c02200b8004017008702e020c05c02180b8003017010502e000a05c02100b8041817000302e020405c, 0x4040d804081b0001036020006c02000d800001b0014032012606402480c804881900900320020064043c0c8047819010e032011c06402340c8086019008c032011606404280c808481900890320110064041c0c80438190007032020c06400180c80828190085032000a064, 0x2480d804881b0090036011e06c003c0d808701b000e036021a06c02340d800681b010c036011806c00300d808581b008a036021206c02240d808401b0088036020e06c021c0d808301b0086036020a06c00140d808201b0084036000806c040c0d804181b0003036010406c, 0x22c0e808501d008a03a011207404200e804401d008703a020c07402180e808281d008503a000a07402100e804181d000303a020407402080e800101d010103a010207400040e808001d008003a000007400640d804c01b0018036012e06c04580d808a81b0094036012606c, 0xe07c02180f804281f000503e010807c040c0f804181f010203e000407c02040f800081f008003e000007c00400e804781d008e03a021a07400340e808601d000c03a0216074]


namespace CheckpointCase_c20_n12_28
private def coreWords_0 : List Nat := [0x7c02c0043, 0x640340043, 0x6c0340043, 0x7c0340043, 0x7406c0043, 0x3c01c00c3, 0x7c01c00c3, 0x4c02400c3, 0x7402400c3, 0x7c02400c3, 0x4c03400c3, 0x6403400c3, 0x4c03c00c3, 0x6403c00c3, 0x7406400c3, 0x5401c0143, 0x6c01c0143, 0x7c01c0143, 0x440240143, 0x7c0240143, 0x640340143, 0x6c0340143, 0x7c0340143, 0x540440143, 0x6c0440143, 0x640540143, 0x5402c01c3, 0x5403c01c3, 0x4c0440243, 0x7405402c3, 0x6c04c0343, 0x4c04403c3, 0x5404403c3, 0x6405403c3, 0x6c04c0443, 0x7406c0443, 0x740640543, 0xac0842, 0xe40b40843, 0xfc0b40843, 0xe40842, 0xec0842, 0xfc09c08c3, 0xf40a408c3, 0xfc0a408c3, 0xcc0b408c3, 0xe40b408c3, 0xfc0b408c3, 0xf40e408c3, 0xd409c0943, 0xec09c0943, 0xfc09c0943, 0xc40a40943, 0xfc0a40943, 0xe40b40943, 0xec0b40943, 0xfc0b40943, 0xd40c40943, 0xec0c40943, 0xe40d40943, 0xac09c2, 0xbc09c2, 0xec09c2, 0xac0a42, 0xf40c40a43, 0xcc0a42, 0xf40d40ac3, 0xd40c40bc3, 0xcc0bc2, 0xe40d40bc3, 0xe40bc2, 0xf40d40c43, 0xf40ec0c43, 0xec0cc2, 0xf40e40d43, 0x15c12c1043, 0x17412c1043, 0x17c12c1043, 0x1641341043, 0x16c1341043, 0x17c1341043, 0x16415c1043, 0x16c15c1043, 0x1741641043, 0x17416c1043, 0x13c11c10c3, 0x17c11c10c3, 0x14c12410c3, 0x17412410c3, 0x17c12410c3, 0x14c13410c3, 0x16413410c3, 0x17c13410c3, 0x14c13c10c3, 0x16413c10c3, 0x17416410c3, 0x15411c1143, 0x16c11c1143, 0x17c11c1143, 0x1441241143, 0x17c1241143, 0x1641341143, 0x16c1341143, 0x17c1341143, 0x1541441143, 0x16c1441143, 0x1641541143, 0x15412c11c3, 0x15c12c11c3, 0x17c12c11c3, 0x15413c11c3, 0x15c13c11c3, 0x16c15c11c3, 0x15c12c1243, 0x17412c1243, 0x17c12c1243, 0x14c1441243, 0x1741441243, 0x15c14c1243, 0x17415412c3]
private def coreWords_1 : List Nat := [0x16c14c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x16415413c3, 0x16415c13c3, 0x16c14c1443, 0x1741541443, 0x17416c1443, 0x16c15c14c3, 0x1741641543, 0x1dc1ac1843, 0x1f41ac1843, 0x1fc1ac1843, 0x1e41b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1e41dc1843, 0x1ec1dc1843, 0x1f41e41843, 0x1f41ec1843, 0x1bc19c18c3, 0x1fc19c18c3, 0x1cc1a418c3, 0x1f41a418c3, 0x1fc1a418c3, 0x1cc1b418c3, 0x1e41b418c3, 0x1fc1b418c3, 0x1cc1bc18c3, 0x1e41bc18c3, 0x1f41e418c3, 0x1d419c1943, 0x1ec19c1943, 0x1fc19c1943, 0x1c41a41943, 0x1fc1a41943, 0x1e41b41943, 0x1ec1b41943, 0x1fc1b41943, 0x1d41c41943, 0x1ec1c41943, 0x1e41d41943, 0x1d41ac19c3, 0x1dc1ac19c3, 0x1fc1ac19c3, 0x1d41bc19c3, 0x1dc1bc19c3, 0x1ec1dc19c3, 0x1dc1ac1a43, 0x1f41ac1a43, 0x1fc1ac1a43, 0x1cc1c41a43, 0x1f41c41a43, 0x1dc1cc1a43, 0x1f41d41ac3, 0x1ec1cc1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41bc3, 0x1e41dc1bc3, 0x1ec1cc1c43, 0x1f41d41c43, 0x1f41ec1c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x25c22c2043, 0x27422c2043, 0x27c22c2043, 0x2642342043, 0x26c2342043, 0x27c2342043, 0x26425c2043, 0x26c25c2043, 0x2742642043, 0x27426c2043, 0x23c21c20c3, 0x27c21c20c3, 0x27422420c3, 0x27c22420c3, 0x24c23420c3, 0x26423420c3, 0x27c23420c3, 0x24c23c20c3, 0x26423c20c3, 0x27426420c3, 0x25421c2143, 0x26c21c2143, 0x27c21c2143, 0x2442242143, 0x27c2242143, 0x2642342143, 0x26c2342143, 0x2542442143, 0x26c2442143, 0x2642542143, 0x25422c21c3, 0x25c22c21c3, 0x25423c21c3, 0x25c23c21c3, 0x26c25c21c3, 0x25c22c2243, 0x27422c2243, 0x27c22c2243, 0x24c2442243, 0x2742442243, 0x25c24c2243, 0x27425422c3, 0x26c24c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x26425423c3, 0x26425c23c3, 0x26c24c2443, 0x2742542443, 0x27426c2443, 0x26c25c24c3, 0x2742642543]
private def coreWords_2 : List Nat := [0x2dc2ac2843, 0x2f42ac2843, 0x2fc2ac2843, 0x2e42b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2e42dc2843, 0x2ec2dc2843, 0x2f42e42843, 0x2f42ec2843, 0x2bc29c28c3, 0x2fc29c28c3, 0x2cc2a428c3, 0x2f42a428c3, 0x2fc2a428c3, 0x2cc2b428c3, 0x2e42b428c3, 0x2fc2b428c3, 0x2cc2bc28c3, 0x2e42bc28c3, 0x2f42e428c3, 0x2d429c2943, 0x2ec29c2943, 0x2fc29c2943, 0x2fc2a42943, 0x2e42b42943, 0x2ec2b42943, 0x2fc2b42943, 0x2d42c42943, 0x2ec2c42943, 0x2e42d42943, 0x2d42ac29c3, 0x2dc2ac29c3, 0x2fc2ac29c3, 0x2d42bc29c3, 0x2dc2bc29c3, 0x2ec2dc29c3, 0x2dc2ac2a43, 0x2f42ac2a43, 0x2fc2ac2a43, 0x2cc2c42a43, 0x2f42c42a43, 0x2dc2cc2a43, 0x2f42d42ac3, 0x2ec2cc2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42bc3, 0x2e42dc2bc3, 0x2ec2cc2c43, 0x2f42d42c43, 0x2f42ec2c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x35c32c3043, 0x37432c3043, 0x37c32c3043, 0x3643343043, 0x36c3343043, 0x37c3343043, 0x36435c3043, 0x36c35c3043, 0x3743643043, 0x37436c3043, 0x33c31c30c3, 0x37c31c30c3, 0x34c32430c3, 0x37432430c3, 0x37c32430c3, 0x34c33430c3, 0x36433430c3, 0x37c33430c3, 0x34c33c30c3, 0x36433c30c3, 0x37436430c3, 0x35431c3143, 0x36c31c3143, 0x37c31c3143, 0x3443243143, 0x37c3243143, 0x3643343143, 0x36c3343143, 0x37c3343143, 0x3543443143, 0x36c3443143, 0x3643543143, 0x35432c31c3, 0x35c32c31c3, 0x37c32c31c3, 0x35433c31c3, 0x35c33c31c3, 0x36c35c31c3, 0x35c32c3243, 0x37432c3243, 0x37c32c3243, 0x34c3443243, 0x3743443243, 0x35c34c3243, 0x37435432c3, 0x36c34c3343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x36435433c3, 0x36435c33c3, 0x36c34c3443, 0x3743543443, 0x37436c3443, 0x36c35c34c3, 0x3743643543, 0x3dc3ac3843, 0x3f43ac3843, 0x3fc3ac3843, 0x3e43b43843, 0x3ec3b43843, 0x3fc3b43843, 0x3e43dc3843, 0x3ec3dc3843, 0x3f43e43843]
private def coreWords_3 : List Nat := [0x3f43ec3843, 0x3bc39c38c3, 0x3fc39c38c3, 0x3cc3a438c3, 0x3f43a438c3, 0x3fc3a438c3, 0x3cc3b438c3, 0x3e43b438c3, 0x3fc3b438c3, 0x3cc3bc38c3, 0x3e43bc38c3, 0x3f43e438c3, 0x3d439c3943, 0x3ec39c3943, 0x3fc39c3943, 0x3c43a43943, 0x3fc3a43943, 0x3e43b43943, 0x3ec3b43943, 0x3fc3b43943, 0x3d43c43943, 0x3ec3c43943, 0x3e43d43943, 0x3d43ac39c3, 0x3dc3ac39c3, 0x3fc3ac39c3, 0x3d43bc39c3, 0x3dc3bc39c3, 0x3ec3dc39c3, 0x3dc3ac3a43, 0x3f43ac3a43, 0x3fc3ac3a43, 0x3cc3c43a43, 0x3f43c43a43, 0x3dc3cc3a43, 0x3f43d43ac3, 0x3ec3cc3b43, 0x3cc3c43bc3, 0x3d43c43bc3, 0x3dc3cc3bc3, 0x3e43d43bc3, 0x3e43dc3bc3, 0x3ec3cc3c43, 0x3f43ec3c43, 0x3ec3dc3cc3, 0x3f43e43d43, 0xb40840340044, 0xfc08407c0044, 0x9c08c01c00c4, 0xa408c02400c4, 0xb408c03400c4, 0xbc08c03c00c4, 0xcc08c04c00c4, 0xe408c06400c4, 0xf408c07400c4, 0xfc08c07c00c4, 0x9c09401c0144, 0xa40940240144, 0xb40940340144, 0xc40940440144, 0xd40940540144, 0xe40940640144, 0xec09406c0144, 0xfc09407c0144, 0xd409c05401c4, 0xfc09c07c01c4, 0xc40a40440244, 0xf40a40740244, 0xfc0a407c0244, 0xd40ac05402c4, 0xcc0b404c0344, 0xe40b40640344, 0xec0b406c0344, 0xc40bc04403c4, 0xd40bc05403c4, 0xcc0c404c0444, 0xd40c40540444, 0xec0c406c0444, 0xe40d40640544, 0xf40d40740544, 0xf40ec07406c4, 0x3ac38402c0044, 0x3b43840340044, 0x3e43840640044, 0x3ec38406c0044, 0x39c38c01c00c4, 0x3a438c02400c4, 0x3b438c03400c4, 0x3bc38c03c00c4, 0x3cc38c04c00c4, 0x3e438c06400c4, 0x3f438c07400c4, 0x39c39401c0144, 0x3a43940240144, 0x3b43940340144, 0x3c43940440144, 0x3d43940540144, 0x3ac39c02c01c4, 0x3bc39c03c01c4, 0x3ec39c06c01c4, 0x3ac3a402c0244, 0x3c43a40440244, 0x3cc3a404c0244, 0x3d43ac05402c4, 0x3f43ac07402c4, 0x3cc3b404c0344, 0x3e43b40640344, 0x3ec3b406c0344, 0x3c43bc04403c4, 0x3cc3bc04c03c4, 0x3d43bc05403c4, 0x3e43bc06403c4, 0x3cc3c404c0444, 0x3ec3c406c0444, 0x3ec3cc06c04c4, 0x3f43d40740544, 0x3f43e40740644, 0x3f43ec07406c4, 0x3343040b40844, 0x35c3040843]
private def coreWords_4 : List Nat := [0x3743040f40844, 0x37c3040fc0844, 0x31c30c09c08c4, 0x32430c0a408c4, 0x33430c0b408c4, 0x33c30c0bc08c4, 0x34c30c0cc08c4, 0x36430c0e408c4, 0x37430c0f408c4, 0x37c30c0fc08c4, 0x31c31409c0944, 0x3243140a40944, 0x3343140b40944, 0x3443140c40944, 0x3543140d40944, 0x3643140e40944, 0x36c3140ec0944, 0x37c3140fc0944, 0x35431c0d409c4, 0x35c31c09c3, 0x37c31c0fc09c4, 0x3443240c40a44, 0x35c3240a43, 0x3743240f40a44, 0x37c3240fc0a44, 0x35432c0d40ac4, 0x35c32c0ac3, 0x37432c0f40ac4, 0x37c32c0fc0ac4, 0x34c3340cc0b44, 0x3643340e40b44, 0x36c3340ec0b44, 0x37c3340fc0b44, 0x34433c0c40bc4, 0x35433c0d40bc4, 0x35c33c0bc3, 0x34c3440cc0c44, 0x3543440d40c44, 0x36c3440ec0c44, 0x3743440f40c44, 0x35c34c0cc3, 0x3643540e40d44, 0x3743540f40d44, 0x36435c0e43, 0x36c35c0ec3, 0x3743640f40e44, 0x37436c0f40ec4, 0x25c20415c1044, 0x2742041741044, 0x27c20417c1044, 0x24c20c14c10c4, 0x26420c16410c4, 0x27c20c17c10c4, 0x21c21411c1144, 0x2542141541144, 0x26c21416c1144, 0x27c21417c1144, 0x25421c15411c4, 0x25c21c15c11c4, 0x27c21c17c11c4, 0x24c22414c1244, 0x25c22415c1244, 0x2742241741244, 0x27c22417c1244, 0x25422c15412c4, 0x27422c17412c4, 0x27c22c17c12c4, 0x27c23417c1344, 0x24c23c14c13c4, 0x25423c15413c4, 0x2542441541444, 0x2742441741444, 0x25c24c15c14c4, 0x26c24c16c14c4, 0x2642541641544, 0x2742541741544, 0x2742641741644, 0x27426c17416c4, 0x2fc28417c1044, 0x2fc28c17c10c4, 0x2fc29417c1144, 0x2fc29c17c11c4, 0x2cc2a414c1244, 0x2f42a41741244, 0x2fc2a417c1244, 0x2fc2ac17c12c4, 0x2fc2b417c1344, 0x2d42bc15413c4, 0x2ec2cc16c14c4, 0x2e42dc16415c4, 0x2f42e41741644, 0x2f42ec17416c4, 0x3d43ac15412c4, 0x3fc3ac17c12c4, 0x3e43b41641344, 0x3ec3b416c1344, 0x3fc3b417c1344, 0x3cc3bc14c13c4, 0x2742041f41844, 0x27c2041fc1844, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x2642141e41944, 0x27c2141fc1944, 0x25421c1d419c4, 0x25c21c1dc19c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x25c2241dc1a44, 0x2742241f41a44, 0x27c2241fc1a44, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x27422c1f41ac4, 0x27c22c1fc1ac4, 0x24c2341cc1b44, 0x2642341e41b44, 0x27c2341fc1b44, 0x24c23c1cc1bc4, 0x25423c1d41bc4]
private def coreWords_5 : List Nat := [0x24c2441cc1c44, 0x2542441d41c44, 0x2742441f41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26425c1e41dc4, 0x26c25c1ec1dc4, 0x2742641f41e44, 0x27426c1f41ec4, 0x2fc2841fc1844, 0x2fc28c1fc18c4, 0x2fc2941fc1944, 0x2fc29c1fc19c4, 0x2fc2a41fc1a44, 0x2fc2ac1fc1ac4, 0x2fc2b41fc1b44, 0x2e42d41e41d44, 0x3e43841e41844, 0x3ec3841ec1844, 0x3fc3841fc1844, 0x3bc39c1bc19c4, 0x3cc3b41cc1b44, 0x3e43b41e41b44, 0x3ec3b41ec1b44, 0x3fc3b41fc1b44, 0x3e43bc1e41bc4, 0x3ec3cc1ec1cc4, 0x37430c27420c4, 0x3743242742244, 0x34433c24423c4, 0x35c34c25c24c4, 0x3743542742544, 0x36435c26425c4, 0x37436c27426c4, 0x37c30c2fc28c4, 0x1101081000100080006, 0x1401081000400080006, 0x1501081000500080006, 0x1381101000380100006, 0x1481101000480100006, 0x1201181000200180006, 0x1401181000400180006, 0x1481181000480180006, 0x1381201000380200006, 0x1501201000500200006, 0x1501481000500480006, 0x1281101080280100086, 0x1581101080100085, 0x1401281080400280086, 0x1681281080680280086, 0x1581401080400085, 0x1581501080500085, 0x1681501080680500086, 0x1381281100380280106, 0x1481281100480280106, 0x1701381100700380106, 0x1701481100700480106, 0x1701581100700105, 0x1301201180300200186, 0x1601201180600200186, 0x1401301180400300186, 0x1701301180700300186, 0x1601401180600400186, 0x1601481180600480186, 0x1701481180700480186, 0x1381301200380300206, 0x1501301200500300206, 0x1681381200680380206, 0x1681501200680500206, 0x1681601200680600206, 0x1381301280380300286, 0x1401301280400300286, 0x1601401280600400286, 0x1601481280600480286, 0x1681601280680600286, 0x1701381300700380306, 0x1581401300400305, 0x1581501300500305, 0x1701581300700305, 0x1781681380780680386, 0x1781701380780700386, 0x1781581400780405, 0x1781601400780600406, 0x1781501480780500486, 0x1781601480780600486, 0x1781701480780700486, 0x1781581500780505, 0x1781681500780680506, 0x1781701580780705, 0x1781681600780680606, 0x1901881800100080006, 0x1c01881800400080006, 0x1d01881800500080006, 0x1b81901800380100006, 0x1c81901800480100006, 0x1a01981800200180006, 0x1c01981800400180006, 0x1c81981800480180006, 0x1b81a01800380200006, 0x1d01a01800500200006, 0x1d01c81800500480006, 0x1a81901880280100086, 0x1d81901880100085, 0x1c01a81880400280086, 0x1e81a81880680280086, 0x1d81c01880400085, 0x1d81d01880500085, 0x1e81d01880680500086, 0x1b81a81900380280106, 0x1c81a81900480280106, 0x1f01b81900700380106, 0x1f01c81900700480106, 0x1f01d81900700105, 0x1b01a01980300200186, 0x1e01a01980600200186, 0x1c01b01980400300186, 0x1f01b01980700300186, 0x1e01c01980600400186]
private def coreWords_6 : List Nat := [0x1e01c81980600480186, 0x1f01c81980700480186, 0x1b81b01a00380300206, 0x1d01b01a00500300206, 0x1e81b81a00680380206, 0x1e81d01a00680500206, 0x1e81e01a00680600206, 0x1b81b01a80380300286, 0x1c01b01a80400300286, 0x1e81b81a80680380286, 0x1e01c01a80600400286, 0x1e01c81a80600480286, 0x1e81e01a80680600286, 0x1f01b81b00700380306, 0x1d81c01b00400305, 0x1d81d01b00500305, 0x1f01d81b00700305, 0x1f81e81b80780680386, 0x1f81d81c00780405, 0x1f81e01c00780600406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81d81d00780505, 0x1f81e81d00780680506, 0x1f81e81e00780680606, 0x2102082000100080006, 0x2402082000400080006, 0x2502082000500080006, 0x2382102000380100006, 0x2482102000480100006, 0x2202182000200180006, 0x2402182000400180006, 0x2482182000480180006, 0x2382202000380200006, 0x2502202000500200006, 0x2582102080100085, 0x2582402080400085, 0x2582502080500085, 0x2382282100380280106, 0x2482282100480280106, 0x2702482100700480106, 0x2702582100700105, 0x2302202180300200186, 0x2602202180600200186, 0x2402302180400300186, 0x2702302180700300186, 0x2702482180700480186, 0x2382302200380300206, 0x2502302200500300206, 0x2682602200680600206, 0x2402302280400300286, 0x2582402300400305, 0x2582502300500305, 0x2702582300700305, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780405, 0x2782602400780600406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780505, 0x2782682500780680506, 0x2782702580780705, 0x2782682600780680606, 0x2902882800100080006, 0x2c02882800400080006, 0x2d02882800500080006, 0x2b82902800380100006, 0x2c82902800480100006, 0x2a02982800200180006, 0x2c02982800400180006, 0x2c82982800480180006, 0x2b82a02800380200006, 0x2d02a02800500200006, 0x2d02c82800500480006, 0x2a82902880280100086, 0x2d82902880100085, 0x2c02a82880400280086, 0x2d82c02880400085, 0x2d82d02880500085, 0x2e82d02880680500086, 0x2f02b82900700380106, 0x2f02c82900700480106, 0x2f02d82900700105, 0x2e02a02980600200186, 0x2c02b02980400300186, 0x2f02b02980700300186, 0x2e02c02980600400186, 0x2d02b02a00500300206, 0x2e82b82a00680380206, 0x2e82d02a00680500206, 0x2e82e02a00680600206, 0x2e02c02a80600400286, 0x2d82c02b00400305, 0x2d82d02b00500305, 0x2f02d82b00700305, 0x2f82d82c00780405, 0x2f82e02c00780600406, 0x2f82d82d00780505, 0x2f82e82d00780680506, 0x2f82e82e00780680606, 0x3103083000100080006, 0x3403083000400080006, 0x3383103000380100006, 0x3483103000480100006, 0x3403183000400180006, 0x3483183000480180006, 0x3383203000380200006, 0x3503483000500480006, 0x3283103080280100086, 0x3583103080100085, 0x3683283080680280086, 0x3583403080400085, 0x3583503080500085, 0x3683503080680500086, 0x3383283100380280106, 0x3483283100480280106, 0x3703383100700380106, 0x3703483100700480106]
private def coreWords_7 : List Nat := [0x3703583100700105, 0x3303203180300200186, 0x3603203180600200186, 0x3403303180400300186, 0x3703303180700300186, 0x3603403180600400186, 0x3603483180600480186, 0x3703483180700480186, 0x3383303200380300206, 0x3503303200500300206, 0x3683383200680380206, 0x3683503200680500206, 0x3683603200680600206, 0x3603483280600480286, 0x3683603280680600286, 0x3703383300700380306, 0x3583403300400305, 0x3583503300500305, 0x3703583300700305, 0x3783683380780680386, 0x3783703380780700386, 0x3783583400780405, 0x3783603400780600406, 0x3783503480780500486, 0x3783603480780600486, 0x3783703480780700486, 0x3783583500780505, 0x3783683500780680506, 0x3783703580780705, 0x3783683600780680606, 0x1101081000900880806, 0x1401081000c00880806, 0x1501081000d00880806, 0x1381101000b80900806, 0x1481101000c80900806, 0x1201181000a00980806, 0x1401181000c00980806, 0x1481181000c80980806, 0x1381201000b80a00806, 0x1501201000d00a00806, 0x1501481000d00c80806, 0x1281101080a80900886, 0x1401281080c00a80886, 0x1681281080e80a80886, 0x1681501080e80d00886, 0x1381281100b80a80906, 0x1481281100c80a80906, 0x1701381100f00b80906, 0x1701481100f00c80906, 0x1301201180b00a00986, 0x1601201180e00a00986, 0x1401301180c00b00986, 0x1701301180f00b00986, 0x1601401180e00c00986, 0x1601481180e00c80986, 0x1701481180f00c80986, 0x1381301200b80b00a06, 0x1501301200d00b00a06, 0x1681381200e80b80a06, 0x1681501200e80d00a06, 0x1681601200e80e00a06, 0x1381301280b80b00a86, 0x1401301280c00b00a86, 0x1681381280e80b80a86, 0x1601401280e00c00a86, 0x1601481280e00c80a86, 0x1681601280e80e00a86, 0x1701381300f00b80b06, 0x1781681380f80e80b86, 0x1781701380f80f00b86, 0x1781601400f80e00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781701480f80f00c86, 0x1781681500f80e80d06, 0x1781681600f80e80e06, 0x1901881800900880806, 0x1c01881800c00880806, 0x1d01881800d00880806, 0x1b81901800b80900806, 0x1c81901800c80900806, 0x1a01981800a00980806, 0x1c01981800c00980806, 0x1c81981800c80980806, 0x1b81a01800b80a00806, 0x1d01a01800d00a00806, 0x1d01c81800d00c80806, 0x1a81901880a80900886, 0x1c01a81880c00a80886, 0x1e81a81880e80a80886, 0x1e81d01880e80d00886, 0x1b81a81900b80a80906, 0x1c81a81900c80a80906, 0x1f01b81900f00b80906, 0x1f01c81900f00c80906, 0x1b01a01980b00a00986, 0x1e01a01980e00a00986, 0x1c01b01980c00b00986, 0x1f01b01980f00b00986, 0x1e01c01980e00c00986, 0x1e01c81980e00c80986, 0x1f01c81980f00c80986, 0x1b81b01a00b80b00a06, 0x1d01b01a00d00b00a06, 0x1e81b81a00e80b80a06, 0x1e81d01a00e80d00a06, 0x1e81e01a00e80e00a06, 0x1b81b01a80b80b00a86, 0x1c01b01a80c00b00a86, 0x1e81b81a80e80b80a86, 0x1e01c01a80e00c00a86, 0x1e01c81a80e00c80a86, 0x1e81e01a80e80e00a86, 0x1f01b81b00f00b80b06, 0x1f81e81b80f80e80b86, 0x1f81e01c00f80e00c06, 0x1f81d01c80f80d00c86, 0x1f81e01c80f80e00c86, 0x1f81e81d00f80e80d06, 0x1f81e81e00f80e80e06]
private def coreWords_8 : List Nat := [0x2102082000900880806, 0x2502082000d00880806, 0x2382102000b80900806, 0x2482102000c80900806, 0x2202182000a00980806, 0x2482182000c80980806, 0x2382202000b80a00806, 0x2502202000d00a00806, 0x2502482000d00c80806, 0x2282102080a80900886, 0x2402282080c00a80886, 0x2682282080e80a80886, 0x2382282100b80a80906, 0x2482282100c80a80906, 0x2702382100f00b80906, 0x2702482100f00c80906, 0x2302202180b00a00986, 0x2602202180e00a00986, 0x2402302180c00b00986, 0x2702302180f00b00986, 0x2602402180e00c00986, 0x2602482180e00c80986, 0x2702482180f00c80986, 0x2382302200b80b00a06, 0x2502302200d00b00a06, 0x2682382200e80b80a06, 0x2682502200e80d00a06, 0x2682602200e80e00a06, 0x2382302280b80b00a86, 0x2402302280c00b00a86, 0x2682382280e80b80a86, 0x2602402280e00c00a86, 0x2602482280e00c80a86, 0x2682602280e80e00a86, 0x2702382300f00b80b06, 0x2782682380f80e80b86, 0x2782702380f80f00b86, 0x2782602400f80e00c06, 0x2782502480f80d00c86, 0x2782602480f80e00c86, 0x2782702480f80f00c86, 0x2782682500f80e80d06, 0x2782682600f80e80e06, 0x2902882800900880806, 0x2c02982800c00980806, 0x2a82902880a80900886, 0x2c02a82880c00a80886, 0x2e82a82880e80a80886, 0x2e82d02880e80d00886, 0x2b82a82900b80a80906, 0x2c82a82900c80a80906, 0x2f02b82900f00b80906, 0x2f02c82900f00c80906, 0x2b02a02980b00a00986, 0x2e02a02980e00a00986, 0x2c02b02980c00b00986, 0x2f02b02980f00b00986, 0x2e02c02980e00c00986, 0x2e02c82980e00c80986, 0x2b82b02a00b80b00a06, 0x2d02b02a00d00b00a06, 0x2e82b82a00e80b80a06, 0x2e82e02a00e80e00a06, 0x2b82b02a80b80b00a86, 0x2e82b82a80e80b80a86, 0x2e02c02a80e00c00a86, 0x2e02c82a80e00c80a86, 0x2e82e02a80e80e00a86, 0x2f02b82b00f00b80b06, 0x2f82e82b80f80e80b86, 0x2f82f02b80f80f00b86, 0x2f82e82d00f80e80d06, 0x2f82e82e00f80e80e06, 0x3b83903800b80900806, 0x3a83903880a80900886, 0x3e83a83880e80a80886, 0x3e83d03880e80d00886, 0x3b83a83900b80a80906, 0x3c83a83900c80a80906, 0x3f03b83900f00b80906, 0x3f03c83900f00c80906, 0x3e03a03980e00a00986, 0x3f03b03980f00b00986, 0x3e03c03980e00c00986, 0x3e03c83980e00c80986, 0x3f03c83980f00c80986, 0x3b83b03a00b80b00a06, 0x3d03b03a00d00b00a06, 0x3e83b83a00e80b80a06, 0x3e83d03a00e80d00a06, 0x3e83e03a00e80e00a06, 0x3b83b03a80b80b00a86, 0x3e83b83a80e80b80a86, 0x3e03c83a80e00c80a86, 0x3e83e03a80e80e00a86, 0x3f03b83b00f00b80b06, 0x3f83e83b80f80e80b86, 0x3f83f03b80f80f00b86, 0x3f83e03c00f80e00c06, 0x3f83d03c80f80d00c86, 0x3f83e03c80f80e00c86, 0x3f83f03c80f80f00c86, 0x3f83e83d00f80e80d06, 0x3f83e83e00f80e80e06, 0x1901881801101081006, 0x1c01881801401081006, 0x1d01881801501081006, 0x1b81901801381101006, 0x1c81901801481101006, 0x1a01981801201181006, 0x1c01981801401181006, 0x1c81981801481181006, 0x1b81a01801381201006, 0x1d01a01801501201006, 0x1d01c81801501481006, 0x1a81901881281101086, 0x1d81901881581101086, 0x1c01a81881401281086, 0x1e81a81881681281086, 0x1d81c01881581401086]
private def coreWords_9 : List Nat := [0x1d81d01881581501086, 0x1e81d01881681501086, 0x1b81a81901381281106, 0x1c81a81901481281106, 0x1f01b81901701381106, 0x1f01c81901701481106, 0x1f01d81901701581106, 0x1b01a01981301201186, 0x1e01a01981601201186, 0x1c01b01981401301186, 0x1f01b01981701301186, 0x1e01c01981601401186, 0x1e01c81981601481186, 0x1f01c81981701481186, 0x1b81b01a01381301206, 0x1d01b01a01501301206, 0x1e81b81a01681381206, 0x1e81d01a01681501206, 0x1e81e01a01681601206, 0x1b81b01a81381301286, 0x1c01b01a81401301286, 0x1e81b81a81681381286, 0x1e01c01a81601401286, 0x1e01c81a81601481286, 0x1e81e01a81681601286, 0x1f01b81b01701381306, 0x1d81c01b01581401306, 0x1d81d01b01581501306, 0x1f01d81b01701581306, 0x1f81e81b81781681386, 0x1f81f01b81781701386, 0x1f81d81c01781581406, 0x1f81e01c01781601406, 0x1f81d01c81781501486, 0x1f81e01c81781601486, 0x1f81f01c81781701486, 0x1f81d81d01781581506, 0x1f81e81d01781681506, 0x1f81f01d81781701586, 0x1f81e81e01781681606, 0x3103083001101081006, 0x3403083001401081006, 0x3503083001501081006, 0x3383103001381101006, 0x3483103001481101006, 0x3203183001201181006, 0x3403183001401181006, 0x3483183001481181006, 0x3383203001381201006, 0x3503203001501201006, 0x3503483001501481006, 0x3283103081281101086, 0x3583103081581101086, 0x3403283081401281086, 0x3683283081681281086, 0x3583403081581401086, 0x3583503081581501086, 0x3683503081681501086, 0x3383283101381281106, 0x3483283101481281106, 0x3703383101701381106, 0x3703483101701481106, 0x3703583101701581106, 0x3303203181301201186, 0x3603203181601201186, 0x3403303181401301186, 0x3703303181701301186, 0x3603403181601401186, 0x3603483181601481186, 0x3703483181701481186, 0x3383303201381301206, 0x3503303201501301206, 0x3683383201681381206, 0x3683503201681501206, 0x3683603201681601206, 0x3383303281381301286, 0x3403303281401301286, 0x3683383281681381286, 0x3603403281601401286, 0x3603483281601481286, 0x3683603281681601286, 0x3703383301701381306, 0x3583403301581401306, 0x3583503301581501306, 0x3783683381781681386, 0x3783583401781581406, 0x3783603401781601406, 0x3783503481781501486, 0x3783603481781601486, 0x3783703481781701486, 0x3783683501781681506, 0x3783703581781701586, 0x3783683601781681606, 0x3103083001901881806, 0x3403083001c01881806, 0x3503083001d01881806, 0x3383103001b81901806, 0x3483103001c81901806, 0x3203183001a01981806, 0x3403183001c01981806, 0x3483183001c81981806, 0x3383203001b81a01806, 0x3503203001d01a01806, 0x3503483001d01c81806, 0x3283103081a81901886, 0x3583103081d81901886, 0x3403283081c01a81886, 0x3683283081e81a81886, 0x3583403081d81c01886, 0x3583503081d81d01886, 0x3683503081e81d01886, 0x3383283101b81a81906, 0x3483283101c81a81906, 0x3703383101f01b81906, 0x3303203181b01a01986, 0x3603203181e01a01986, 0x3403303181c01b01986, 0x3703303181f01b01986, 0x3603403181e01c01986, 0x3603483181e01c81986]
private def coreWords_10 : List Nat := [0x3703483181f01c81986, 0x3383303201b81b01a06, 0x3503303201d01b01a06, 0x3683383201e81b81a06, 0x3683503201e81d01a06, 0x3683603201e81e01a06, 0x3383303281b81b01a86, 0x3403303281c01b01a86, 0x3683383281e81b81a86, 0x3603403281e01c01a86, 0x3603483281e01c81a86, 0x3683603281e81e01a86, 0x3703383301f01b81b06, 0x3583403301d81c01b06, 0x3583503301d81d01b06, 0x3783503481f81d01c86, 0x2902882802102082006, 0x2c02882802402082006, 0x2d02882802502082006, 0x2b82902802382102006, 0x2c82902802482102006, 0x2a02982802202182006, 0x2c02982802402182006, 0x2c82982802482182006, 0x2b82a02802382202006, 0x2d02a02802502202006, 0x2d02c82802502482006, 0x2a82902882282102086, 0x2d82902882582102086, 0x2c02a82882402282086, 0x2d82c02882582402086, 0x2d82d02882582502086, 0x2e82d02882682502086, 0x2b82a82902382282106, 0x2c82a82902482282106, 0x2f02b82902702382106, 0x2f02c82902702482106, 0x2f02d82902702582106, 0x2b02a02982302202186, 0x2e02a02982602202186, 0x2c02b02982402302186, 0x2f02b02982702302186, 0x2e02c02982602402186, 0x2e02c82982602482186, 0x2f02c82982702482186, 0x2b82b02a02382302206, 0x2d02b02a02502302206, 0x2e82b82a02682382206, 0x2e82d02a02682502206, 0x2e82e02a02682602206, 0x2b82b02a82382302286, 0x2c02b02a82402302286, 0x2e02c82a82602482286, 0x2f02b82b02702382306, 0x2d82c02b02582402306, 0x2f02d82b02702582306, 0x2f82e02c02782602406, 0x2f82d02c82782502486, 0x2f82e02c82782602486, 0x2f82e82d02782682506, 0x3903883802102082006, 0x3c03883802402082006, 0x3d03883802502082006, 0x3c83903802482102006, 0x3a03983802202182006, 0x3c03983802402182006, 0x3c83983802482182006, 0x3b83a03802382202006, 0x3d03a03802502202006, 0x3d03c83802502482006, 0x3a83903882282102086, 0x3d83903882582102086, 0x3c03a83882402282086, 0x3d83c03882582402086, 0x3d83d03882582502086, 0x3b83a83902382282106, 0x3f03b83902702382106, 0x3f03c83902702482106, 0x3f03d83902702582106, 0x3b03a03982302202186, 0x3e03a03982602202186, 0x3c03b03982402302186, 0x3f03b03982702302186, 0x3e03c03982602402186, 0x3e03c83982602482186, 0x3f03c83982702482186, 0x3b83b03a02382302206, 0x3d03b03a02502302206, 0x3e83b83a02682382206, 0x3e83d03a02682502206, 0x3c03b03a82402302286, 0x3f03b83b02702382306, 0x3d83c03b02582402306, 0x3d83d03b02582502306, 0x3f03d83b02702582306, 0x3f83e83b82782682386, 0x3f83f03b82782702386, 0x3f83d83c02782582406, 0x3f83e03c02782602406, 0x3f83d03c82782502486, 0x3f83e03c82782602486, 0x3f83f03c82782702486, 0x3f83d83d02782582506, 0x3f83e83d02782682506, 0x3f83f03d82782702586, 0x3f83e83e02782682606, 0x3903883802902882806, 0x3c03883802c02882806, 0x3d03883802d02882806, 0x3b83903802b82902806, 0x3c83903802c82902806, 0x3a03983802a02982806, 0x3c03983802c02982806, 0x3c83983802c82982806, 0x3b83a03802b82a02806, 0x3d03a03802d02a02806, 0x3d03c83802d02c82806, 0x3a83903882a82902886, 0x3d83903882d82902886, 0x3c03a83882c02a82886]
private def coreWords_11 : List Nat := [0x3e83a83882e82a82886, 0x3d83c03882d82c02886, 0x3d83d03882d82d02886, 0x3e83d03882e82d02886, 0x3b03a03982b02a02986, 0x3e03a03982e02a02986, 0x3e03c03982e02c02986, 0x3f03c83982f02c82986, 0x3d03b03a02d02b02a06, 0x3e83b83a02e82b82a06, 0x3e83d03a02e82d02a06, 0x3c03b03a82c02b02a86, 0x3d83c03b02d82c02b06, 0x3d83d03b02d82d02b06, 0x3f03d83b02f02d82b06, 0x3f83d83c02f82d82c06, 0x3f83e03c02f82e02c06, 0x3f83d83d02f82d82d06, 0x3f83e83d02f82e82d06, 0x3f83f03d82f82f02d86, 0x3c83983803483183006, 0x3f03d83903703583106, 0x1881801081000080006, 0x1901801101000100006, 0x1981801181000180006, 0x1a01801201000200006, 0x1b81801381000380006, 0x1c01801401000400006, 0x1c81801481000480006, 0x1d01801501000500006, 0x1901881101080100086, 0x1a81881281080280086, 0x1c01881401080400086, 0x1d01881501080500086, 0x1d81881581080085, 0x1e81881681080680086, 0x1a81901281100280106, 0x1b81901381100380106, 0x1c81901481100480106, 0x1d81901581100105, 0x1f01901701100700106, 0x1a01981201180200186, 0x1b01981301180300186, 0x1c01981401180400186, 0x1c81981481180480186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1b81a01381200380206, 0x1d01a01501200500206, 0x1e01a01601200600206, 0x1e81a01681200680206, 0x1b01a81301280300286, 0x1b81a81381280380286, 0x1c01a81401280400286, 0x1c81a81481280480286, 0x1e01a81601280600286, 0x1e81a81681280680286, 0x1b81b01381300380306, 0x1c01b01401300400306, 0x1d01b01501300500306, 0x1d81b01581300305, 0x1f01b01701300700306, 0x1e81b81681380680386, 0x1f01b81701380700386, 0x1f81b81781380780386, 0x1d81c01581400405, 0x1e01c01601400600406, 0x1f81c01781400780406, 0x1d01c81501480500486, 0x1e01c81601480600486, 0x1f01c81701480700486, 0x1f81c81781480780486, 0x1d81d01581500505, 0x1e81d01681500680506, 0x1f81d01781500780506, 0x1f01d81701580705, 0x1f81d81781580785, 0x1e81e01681600680606, 0x1f81e01781600780606, 0x1f81e81781680780686, 0x1f81f01781700780706, 0x3083001081000080006, 0x3103001101000100006, 0x3183001181000180006, 0x3203001201000200006, 0x3383001381000380006, 0x3483001481000480006, 0x3103081101080100086, 0x3283081281080280086, 0x3403081401080400086, 0x3583081581080085, 0x3683081681080680086, 0x3283101281100280106, 0x3383101381100380106, 0x3483101481100480106, 0x3583101581100105, 0x3703101701100700106, 0x3203181201180200186, 0x3403181401180400186, 0x3483181481180480186, 0x3603181601180600186, 0x3703181701180700186, 0x3303201301200300206, 0x3383201381200380206, 0x3503201501200500206, 0x3603201601200600206, 0x3683201681200680206, 0x3303281301280300286, 0x3383281381280380286, 0x3483281481280480286, 0x3603281601280600286, 0x3383301381300380306, 0x3503301501300500306, 0x3583301581300305, 0x3703301701300700306, 0x3683381681380680386, 0x3703381701380700386, 0x3783381781380780386, 0x3583401581400405]
private def coreWords_12 : List Nat := [0x3603401601400600406, 0x3783401781400780406, 0x3503481501480500486, 0x3603481601480600486, 0x3703481701480700486, 0x3783481781480780486, 0x3583501581500505, 0x3683501681500680506, 0x3783501781500780506, 0x3703581701580705, 0x3783581781580785, 0x3683601681600680606, 0x3783601781600780606, 0x3783681781680780686, 0x3783701781700780706, 0x3083001881800080006, 0x3103001901800100006, 0x3183001981800180006, 0x3203001a01800200006, 0x3383001b81800380006, 0x3403001c01800400006, 0x3483001c81800480006, 0x3503001d01800500006, 0x3103081901880100086, 0x3283081a81880280086, 0x3403081c01880400086, 0x3503081d01880500086, 0x3583081d81880085, 0x3683081e81880680086, 0x3283101a81900280106, 0x3383101b81900380106, 0x3483101c81900480106, 0x3583101d81900105, 0x3703101f01900700106, 0x3203181a01980200186, 0x3303181b01980300186, 0x3403181c01980400186, 0x3483181c81980480186, 0x3603181e01980600186, 0x3703181f01980700186, 0x3303201b01a00300206, 0x3383201b81a00380206, 0x3503201d01a00500206, 0x3603201e01a00600206, 0x3683201e81a00680206, 0x3303281b01a80300286, 0x3383281b81a80380286, 0x3403281c01a80400286, 0x3483281c81a80480286, 0x3603281e01a80600286, 0x3383301b81b00380306, 0x3503301d01b00500306, 0x3583301d81b00305, 0x3703301f01b00700306, 0x3683381e81b80680386, 0x3703381f01b80700386, 0x3583401d81c00405, 0x3603401e01c00600406, 0x3503481d01c80500486, 0x3603481e01c80600486, 0x3703481f01c80700486, 0x3583501d81d00505, 0x3683501e81d00680506, 0x3703581f01d80705, 0x3683601e81e00680606, 0x2882802082000080006, 0x2902802102000100006, 0x2982802182000180006, 0x2b82802382000380006, 0x2c02802402000400006, 0x2d02802502000500006, 0x2902882102080100086, 0x2a82882282080280086, 0x2c02882402080400086, 0x2d02882502080500086, 0x2d82882582080085, 0x2e82882682080680086, 0x2b82902382100380106, 0x2c82902482100480106, 0x2d82902582100105, 0x2a02982202180200186, 0x2b02982302180300186, 0x2c02982402180400186, 0x2f02982702180700186, 0x2b82a02382200380206, 0x2d02a02502200500206, 0x2e02a02602200600206, 0x2c02b02402300400306, 0x2d82b02582300305, 0x2f02b82702380700386, 0x2f82b82782380780386, 0x2d82c02582400405, 0x2f82c02782400780406, 0x2f02c82702480700486, 0x2f82c82782480780486, 0x2d82d02582500505, 0x2e82d02682500680506, 0x2f82d02782500780506, 0x2f02d82702580705, 0x2f82d82782580785, 0x2f82e02782600780606, 0x2f82f02782700780706, 0x1881801081000880806, 0x1901801101000900806, 0x1981801181000980806, 0x1a01801201000a00806, 0x1b81801381000b80806, 0x1c01801401000c00806, 0x1c81801481000c80806, 0x1d01801501000d00806, 0x1901881101080900886, 0x1a81881281080a80886, 0x1c01881401080c00886, 0x1d01881501080d00886, 0x1e81881681080e80886, 0x1a81901281100a80906, 0x1b81901381100b80906, 0x1c81901481100c80906, 0x1f01901701100f00906, 0x1a01981201180a00986]
private def coreWords_13 : List Nat := [0x1b01981301180b00986, 0x1c01981401180c00986, 0x1c81981481180c80986, 0x1e01981601180e00986, 0x1f01981701180f00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1d01a01501200d00a06, 0x1e01a01601200e00a06, 0x1e81a01681200e80a06, 0x1b01a81301280b00a86, 0x1b81a81381280b80a86, 0x1c01a81401280c00a86, 0x1c81a81481280c80a86, 0x1e01a81601280e00a86, 0x1e81a81681280e80a86, 0x1b81b01381300b80b06, 0x1c01b01401300c00b06, 0x1d01b01501300d00b06, 0x1f01b01701300f00b06, 0x1e81b81681380e80b86, 0x1f01b81701380f00b86, 0x1f81b81781380f80b86, 0x1e01c01601400e00c06, 0x1f81c01781400f80c06, 0x1d01c81501480d00c86, 0x1e01c81601480e00c86, 0x1f01c81701480f00c86, 0x1f81c81781480f80c86, 0x1e81d01681500e80d06, 0x1f81d01781500f80d06, 0x1e81e01681600e80e06, 0x1f81e81781680f80e86, 0x2882802082000880806, 0x2902802102000900806, 0x2982802182000980806, 0x2a02802202000a00806, 0x2b82802382000b80806, 0x2c02802402000c00806, 0x2d02802502000d00806, 0x2a82882282080a80886, 0x2d02882502080d00886, 0x2e82882682080e80886, 0x2a82902282100a80906, 0x2b82902382100b80906, 0x2c82902482100c80906, 0x2f02902702100f00906, 0x2a02982202180a00986, 0x2b02982302180b00986, 0x2c82982482180c80986, 0x2b02a02302200b00a06, 0x2b82a02382200b80a06, 0x2e02a02602200e00a06, 0x2e82a02682200e80a06, 0x2b02a82302280b00a86, 0x2b82a82382280b80a86, 0x2c02a82402280c00a86, 0x2c82a82482280c80a86, 0x2e02a82602280e00a86, 0x2e82a82682280e80a86, 0x2b82b02382300b80b06, 0x2f02b02702300f00b06, 0x2e82b82682380e80b86, 0x2f82b82782380f80b86, 0x2e02c82602480e00c86, 0x2f02c82702480f00c86, 0x2f82c82782480f80c86, 0x2e82e02682600e80e06, 0x2f82e02782600f80e06, 0x3903882102080900886, 0x3a83882282080a80886, 0x3d03882502080d00886, 0x3e83882682080e80886, 0x3a83902282100a80906, 0x3b83902382100b80906, 0x3f03902702100f00906, 0x3b03982302180b00986, 0x3e03982602180e00986, 0x3f03982702180f00986, 0x3b03a02302200b00a06, 0x3b83a02382200b80a06, 0x3e03a02602200e00a06, 0x3e83a02682200e80a06, 0x3b03a82302280b00a86, 0x3b83a82382280b80a86, 0x3c83a82482280c80a86, 0x3e03a82602280e00a86, 0x3e83a82682280e80a86, 0x3f03b02702300f00b06, 0x3e83b82682380e80b86, 0x3f03b82702380f00b86, 0x3f83b82782380f80b86, 0x3f83c02782400f80c06, 0x3e03c82602480e00c86, 0x3f03c82702480f00c86, 0x3f83c82782480f80c86, 0x3e83e02682600e80e06, 0x3f83e02782600f80e06, 0x3903882902880900886, 0x3a83882a82880a80886, 0x3c03882c02880c00886, 0x3e83882e82880e80886, 0x3a83902a82900a80906, 0x3b83902b82900b80906, 0x3c83902c82900c80906, 0x3f03902f02900f00906, 0x3a03982a02980a00986, 0x3e03982e02980e00986, 0x3f03982f02980f00986, 0x3b03a02b02a00b00a06, 0x3b83a02b82a00b80a06, 0x3e03a02e02a00e00a06, 0x3e83a02e82a00e80a06, 0x3b03a82b02a80b00a86, 0x3e03a82e02a80e00a86, 0x3f03b02f02b00f00b06, 0x3e83b82e82b80e80b86, 0x3e03c02e02c00e00c06, 0x3f03c82f02c80f00c86, 0x3e83e02e82e00e80e06]
private def coreWords_14 : List Nat := [0x3083001881801081006, 0x3103001901801101006, 0x3183001981801181006, 0x3203001a01801201006, 0x3383001b81801381006, 0x3403001c01801401006, 0x3483001c81801481006, 0x3503001d01801501006, 0x3103081901881101086, 0x3283081a81881281086, 0x3403081c01881401086, 0x3683081e81881681086, 0x3283101a81901281106, 0x3383101b81901381106, 0x3483101c81901481106, 0x3203181a01981201186, 0x3303181b01981301186, 0x3403181c01981401186, 0x3483181c81981481186, 0x3603181e01981601186, 0x3303201b01a01301206, 0x3383201b81a01381206, 0x3503201d01a01501206, 0x3603201e01a01601206, 0x3683201e81a01681206, 0x3303281b01a81301286, 0x3383281b81a81381286, 0x3403281c01a81401286, 0x3483281c81a81481286, 0x3603281e01a81601286, 0x3683281e81a81681286, 0x3383301b81b01381306, 0x3403301c01b01401306, 0x3503301d01b01501306, 0x3683381e81b81681386, 0x3783381f81b81781386, 0x3603401e01c01601406, 0x3783401f81c01781406, 0x3503481d01c81501486, 0x3683501e81d01681506, 0x3683601e81e01681606, 0x3783681f81e81781686, 0x3883802882802082006, 0x3903802902802102006, 0x3983802982802182006, 0x3c03802c02802402006, 0x3c83802c82802482006, 0x3d03802d02802502006, 0x3903882902882102086, 0x3c03882c02882402086, 0x3d03882d02882502086, 0x3d83882d82882582086, 0x3a03982a02982202186, 0x3b03982b02982302186, 0x3c03982c02982402186, 0x3e03982e02982602186, 0x3f03982f02982702186, 0x3b03a02b02a02302206, 0x3d03a02d02a02502206, 0x3c83a82c82a82482286, 0x3d03b02d02b02502306, 0x3f03b82f02b82702386, 0x3f83c02f82c02782406, 0x3f03c82f02c82702486, 0x3d83d02d82d02582506, 0x3f83d02f82d02782506, 0x3f03d82f02d82702586, 0x3001801000004, 0x3081881080084, 0x3101901100104, 0x3181981180184, 0x3201a01200204, 0x3281a81280284, 0x3301b01300304, 0x3381b81380384, 0x3401c01400404, 0x3481c81480484, 0x3501d01500504, 0x3581d81583, 0x3601e01600604, 0x3681e81680684, 0x3701f01700704, 0x3781f81780784, 0x3802802000804, 0x3882882080884, 0x3902902100904, 0x3982982180984, 0x3a02a02200a04, 0x3a82a82280a84, 0x3b02b02300b04, 0x3b82b82380b84, 0x3c02c02400c04, 0x3c82c82480c84, 0x3d02d02500d04, 0x3e02e02600e04, 0x3e82e82680e84, 0x3f02f02700f04, 0x3f82f82780f84, 0x78070068060040038030028020010008000c, 0x17c1f82, 0x4001f81783, 0x1fc17c4003, 0x4041741f03, 0x4044081f01704, 0x4041f41744084, 0x40c16c1e83, 0x40c4101e81684, 0x40c1ec16c4104, 0x4141641e03, 0x4144181e01604, 0x4141e41644184, 0x41c15c1d83, 0x27c2f82, 0x4f82f82783, 0x2fc27c4f83, 0x4fc2742f03, 0x4fc5002f02704, 0x4fc2f42745004, 0x50426c2e83, 0x5045082e82684]
private def coreWords_15 : List Nat := [0x5042ec26c5084, 0x50c2642e03, 0x17c1f82, 0x5f01f81783, 0x1fc17c5f03, 0x5f41741f03, 0x5f45f81f01704, 0x5f41f41745f84, 0x5fc16c1e83, 0x5fc6001e81684, 0x5fc1ec16c6004, 0x6041641e03, 0x6046081e01604, 0x6041e41646084, 0x60c15c1d83, 0x7c0f82, 0x7e80f80783, 0xfc07c7e83, 0x7ec0740f03, 0x7ec0f40747f04, 0x7f406c0e83, 0xbe00f80783, 0xfc07cbe03, 0xbe4be80f00704, 0xbec06c0e83, 0x13d00f80783, 0xfc07d3d03, 0x13d40740f03, 0x13d53d80f00704, 0x13dc06c0e83, 0x13dd3e00e80684, 0x13dc0ec06d3e04, 0x13e40640e03, 0x740682, 0x17c80700683, 0x7406d7c83, 0x17cd7d00700684, 0x17cc07406d7d04, 0x17d40642, 0x17d57d80603, 0x17dd7e00603, 0x17e40540483, 0x17e57e80500484, 0x17e405404d7e84, 0x17ed7f00500484, 0x17ec05404d7f04, 0x17f40340283, 0x17f57f80300284, 0x17f403402d7f84, 0x17fd8000300284, 0x17fc03402d8004, 0x18040240103, 0x18058080200104, 0x18040240158084, 0x180c01c0083, 0x180d8100180084, 0x180c01c00d8104, 0x18158180200104, 0x18140240158184, 0x181d8200180084, 0x181c01c00d8204, 0x18240f40e83, 0x7c0402, 0x1ac00780403, 0x7c045ac03, 0x1ac40740083, 0x1ac5ac80700084, 0x1ac407400dac84, 0x1acc06c0183, 0x1acdad00680184, 0x1acc06c01dad04, 0x1ad40540303, 0x1ad5ad80500304, 0x1ad4054035ad84, 0x1adc04c0283, 0x1addae00480284, 0x1adc04c02dae04, 0x1ae5ae80780404, 0x1ae407c045ae84, 0x1aec03c0003, 0x1aedaf00380004, 0x1aec03c005af04, 0x1af5af80500304, 0x1af4054035af84, 0x1afdb000480284, 0x1afc04c02db004, 0x1b05b080680184, 0x1b0406c01db084, 0x1b0db100700084, 0x1b0c07400db104, 0x1b15b180380004, 0x1b1403c005b184, 0x1b1c0fc0c03, 0x1b1db200f80c04, 0x1b1c0fc0c5b204, 0x1b240f40883, 0x1b25b280f00884, 0x1b240f408db284, 0x1b2c0ec0983, 0x1b2db300e80984, 0x1b35b380d00b04, 0x1b3c0cc0a83, 0x1b3c0cc0adb404, 0x1b440fc0c5b484, 0x1b4db500b80804, 0x1b55b580d00b04, 0x1b5c0cc0adb604, 0x1b65b680e80984, 0x1b6db700f00884, 0x1b75b780b80804, 0x1b7db801781404, 0x1b841741083, 0x7c0402, 0x1db80780403, 0x7c045db83, 0x1dbc0740183, 0x1dbddc00700184, 0x1dbc07401ddc04, 0x1dc406c0083, 0x1dc5dc80680084]
private def coreWords_16 : List Nat := [0x1dc406c00ddc84, 0x1dcc0642, 0x1dcddd00603, 0x1dd5dd80603, 0x1ddc0540283, 0x1ddc05402dde04, 0x1de404c0303, 0x1de5de80480304, 0x1de404c035de84, 0x1deddf00780404, 0x1df403c0003, 0x1df5df80380004, 0x1df403c005df84, 0x1dfde000480304, 0x1e0405402de084, 0x1e0c0240103, 0x1e0c024015e104, 0x1e15e180700184, 0x1e1c024015e204, 0x1e2406c00de284, 0x1e2c03c005e304, 0x1e340fc0c03, 0x1e35e380f80c04, 0x1e3c0f40983, 0x7c0382, 0x21b00780383, 0x21b61b80700684, 0x21b407406e1b84, 0x21be1c00700684, 0x21bc07406e1c04, 0x21c61c80600104, 0x21ce1d00203, 0x21d40540303, 0x21d61d80500304, 0x21d40540361d84, 0x21dc04c0283, 0x21dc04c02e1e04, 0x21e40440003, 0x21e61e80400004, 0x21e40440061e84, 0x21ee1f00780384, 0x21f61f80500304, 0x21f40540361f84, 0x21fc04c02e2004, 0x22062080203, 0x220e2100180084, 0x220c01c00e2104, 0x22162180600104, 0x221e2200180084, 0x221c01c00e2204, 0x22262280400004, 0x22240440062284, 0x222c0fc0b83, 0x222e2300f80b84, 0x22362380f00e84, 0x223e2400f00e84, 0x22462480e00904, 0x224c0a02, 0x7c0382, 0x25a80780383, 0x7c03e5a83, 0x25ac0640203, 0x25ae5b00600204, 0x25ac0640265b04, 0x25b65b80103, 0x25bc0540283, 0x25be5c00500284, 0x25bc05402e5c04, 0x25c404c0303, 0x25c65c80480304, 0x25c404c0365c84, 0x25cc0440003, 0x25cc0440065d04, 0x25d65d80780384, 0x25d407c03e5d84, 0x25de5e00480304, 0x25dc04c0365e04, 0x25e65e80500284, 0x25e405402e5e84, 0x25ee5f00600204, 0x25ec0640265f04, 0x25f65f80103, 0x25fc0440066004, 0x26040fc0b83, 0x26066080f80b84, 0x26040fc0be6084, 0x260c0e40a03, 0x260e6100e00a04, 0x260c0e40a66104, 0x26140902, 0x26140966183, 0x261c0d40a83, 0x261e6200d00a84, 0x26266280c80b04, 0x262e6300c00804, 0x26366380f80b84, 0x263e6400c80b04, 0x26466480d00a84, 0x264c0e40a66504, 0x26540966583, 0x265e6600c00804, 0x266417c1383, 0x26666681781384, 0x266c1641203, 0x7c0002, 0x28a00780003, 0x7c0068a03, 0x28a40740183, 0x28a68a80700184, 0x28a407401e8a84, 0x28ac06c0083, 0x28ae8b00680084, 0x28ac06c00e8b04, 0x28b40640103, 0x28b68b80600104, 0x28be8c00203, 0x28c40440383, 0x28c68c80400384, 0x28c404403e8c84, 0x28ce8d00400384]
private def coreWords_17 : List Nat := [0x28cc04403e8d04, 0x28d68d80203, 0x28de8e00700184, 0x28dc07401e8e04, 0x28e68e80600104, 0x28ee8f00680084, 0x28ec06c00e8f04, 0x28f68f80780004, 0x28f407c0068f84, 0x28fc0fc0803, 0x28fc0fc0869004, 0x29040f40983, 0x29040f409e9084, 0x290e9100e80884, 0x29169180e00904, 0x291c0a02, 0x7c0002, 0x2b980780003, 0x2b9c0740083, 0x2b9eba00700084, 0x2ba406c0183, 0x2ba406c01eba84, 0x2baebb00600204, 0x2bac064026bb04, 0x2bb6bb80103, 0x2bbc0540483, 0x2bbebc00500484, 0x2bc6bc80500484, 0x2bcc0440383]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 28914433 0 ps20 [(11, false), (27, true)] 2069 c20_n12_28input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 28914433 0 ps20 [(11, false), (27, true)] 2069 c20_n12_28input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x740042004, 0xd40c40842784023, 0x50426c5083024, 0x2fc2dc29c0840b85032, 0x27c2242080a80900886045, 0x25c20408430bb, 0x27420408430bc, 0xd40c408427824050c2, 0x24c2440842280b850c5, 0x3b43940840f840c7, 0x3b43840843f80f850ca, 0x2fc29429823022021860cb, 0x3843b02702302280f00b00a880cf, 0x3ac3843b027025823060d0, 0x3b439438c03429028828000080d2, 0x27025824023003050d4, 0xd40c425825024020800870d5, 0x11c11410c07806803860da, 0x38c0843e03a80c80b80b070dc, 0x17c10c1041180b00a009870dd, 0x10417807807006805003870de, 0x4fc2ec2c429824821860df, 0x10c1040b00a0098078070068048038a0e0, 0x842e027826022009008806002090e2, 0x757d020ea, 0x17c1041180f00e80e00b00a809890f0, 0x13c17816807806806005070f1, 0x1fc1841301280b00a860f3, 0x6404c00c07840f4, 0x1fc1a81681301281101080e80b00a8a0fa, 0x8403402c02401c01400c00480fc, 0x17c1281081000f00e80e00b00a80a0098b100, 0x37430c0bc08c3001b81a01808105, 0x1fc1ac0a00980805109, 0x1fc1b4110108100510a, 0x1fc1bc1b41581281101080e00a0098a10f, 0xd40c40640540785110, 0x1fc1ac1b00b00a00986113, 0x17c1140b00a00985115, 0x17c0841081000f00b00a00980909119, 0x2d42c40f00b80905123, 0x2e42d40f00b80905126, 0x5f41841640841e81a81701680709161, 0x17c11c1000f00e80e00b00a80a0098a162, 0x1fc19c0a80900885166, 0x17c0c40a402400c1301281081000b00a8b178, 0x2741f41e41ac0842780f80c80c0917c, 0x17c1141180b00a0098617d, 0x12c11c178078050517e, 0x9402401c0141301201180b08187, 0x11c10c1780780700680400388188, 0x1781680780680600500387190, 0x12410c1780780700486192, 0x8407c2197, 0x7ec07421b8, 0xc40a402400c1281101080a881bb, 0x27c17c12411c10420061bc, 0x27826826007807006861be, 0x14408412810809008861c0, 0x13c10c0841280c851c2, 0x2ac28407807041c8, 0x6c06405407807004061cd, 0x1fc1a81301281101080b00a881ce, 0x17c11c1080a809008861cf, 0x1fc1ac19812011810061d2, 0x7404421d4, 0x16c17815807807004061d5, 0x17807807006805004804003881d6, 0x1fc1a81301280b00a809008881d7, 0x37435414013012810807806004091d8, 0x17410408412841d9, 0x27c1fc1b41ac0b00a861db, 0x1f41840841a841dc, 0x5fc19c1641b01a81901881201101080e80b80b00a80a0f2ea, 0x1fc1f408412011810009008882ef, 0x2fc28c23022021852f0, 0x27c17c13412c0b00a862f2, 0x1fc1a01980b00a009808072f7, 0x1fc1b41a80a809008862f8, 0x17c1241080a809008862fc, 0x33c0d40bc1d81d00506300, 0x842382280b80b00906301, 0x2782500780680500486302, 0x1fc1a41a81281101086303, 0x1dbdac406ddc80700186312, 0x17c02401c01400c0b0080731b, 0xf42c02b02a02980b0098731e, 0x17c1281080b00a0098080731f, 0x17c02400c1301281080b0098090080a324, 0x2dc2bc2980e00c80986326, 0x5f41f01901100f00906327, 0x1dbdac42442782702580f00b8090078a329, 0x2ac284278258078532d, 0x17c1081000b00a0098080732e, 0x35c0ec0e41e81e0068060732f, 0x182417c0b4108098090088080078070068050048040e330, 0x1741041e81e01a81286331, 0x1fc1ac1981301201180900880809332, 0xd40c43b83a83900a86334, 0x3d439c0b80a809053c3, 0x1f41a41841141b01a8188130128108a3cf, 0x15c12411c1701100f009073d7, 0x1a414410c0ac1e81e01b01a81981901701581301281181100f009809006806153e4, 0x15c1041e81e01a812863e8, 0x3740f40ec0e40ac1e81e01a883eb, 0x18245f41fc10c1041981301281201180a009809008808007006805004133ec, 0x37415c10436832812810873f1, 0x15c11c1041200e80a063f4, 0x5fc1e81a818812810863f7, 0x3743581d81d01c005004073f8, 0x5f41f01b019813011863fd, 0x2fc2a40a80900885408, 0x2ec2cc28825824020864d2, 0x4fc2f02902100f009064e1, 0x2c42bc3d03c83802806512, 0xd40c42782582502400787520, 0x2dc2cc0cc3527, 0x1acdad001835e4, 0x2642540f00b809055e9, 0x26c2382280b80b00a809075ee]
private def patchWords0_1 : List Nat := [0x25adac40765b045f7, 0x2dc29c0842e045ff, 0x2f82f00780704605, 0x2fc2a42282100a80906650, 0x2c40842b82a80b809066c7, 0x274204278078068060671b, 0x6c370358330310070671c, 0x13dd3e00e83726, 0x17d0070068372a, 0x1ac40740643815, 0x25c2042780f80e80e06817, 0x2fc29c2282080a80886819, 0x23c278240060040581b, 0x2040842780f8078581c, 0x2dc2cc2a00e80b80a06820, 0x26c2782580f80405822]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x3401400c00440c2, 0x17c11c1040840b00a0078070068060048040c0de, 0x17c11c08401400c078070048030018a0e0, 0x1c01400c00440fc, 0x1040841781280780706119, 0x27c17c12411c10451bc, 0x2401c01400c07003061d2, 0x11c11417807806805061d8, 0x1fc02401400c1b01281101080b00a8098b212, 0x17c11c1080b00a0080060050020018a213, 0x16415c1241780780700500488220, 0x9c1381301280b05232, 0x25416415414411c0e00c00988233, 0x27c1fc1ac1801081000a80880809237, 0x17c11c0a402401400c0a87238, 0x1fc1281101080b00a0098080823e, 0x17c1281181081000b00a80a0070068060048020018e23f, 0x1fc1ac09c1801180a0080060050020018b240, 0x17c11c0a403c00c1081000b00980800780700680600480200191241, 0x5f44041fc1e41cc1b41ac2780980800780700680600480210249, 0x17c0340041281181080b00a0080048020018c24a, 0x35c0a409c1a0198020018724f, 0x27c1fc2b02301801181000b0098080a257, 0x17c1040a40340041181080b0080048020018c259, 0x6401400c078070018626e, 0x17c0a41301281181081000b00a8068060050048020018f26f, 0x32c3041781700780706270, 0x27c1fc1ac0bc0a40841801701681381201101000b00700680600480400200195271, 0x5f41fc1b01301281181101080a0098080068060020e272, 0x17c11c0fc09c0a85273, 0x1b41ac17c16c0b00a8078070068050048038020d276, 0x17c0a40841301201181081000b0070068060048020018f2ea, 0x27c1fc1ac18c0a8088632b, 0x1dc1bc060048018532e, 0x1040841301280700306330, 0x1fc1301201180a80900880808332, 0x1bc09c1b0158150130118060048018a3c0, 0x14413c12411807004801873cf, 0x16415411c0bc03c2780a0078070068060048c3d4, 0x17c0b403401400c0a808073d7, 0x1381201181000a008063e4, 0x17c0a809008808053ec, 0x17c11c1040a403c00c1080b009808007807006806004802001913f1, 0x1fc1281101080e00a0098080070030a3ff, 0x27c1fc1ac0a80900880807400, 0x19c16411410c1b01a81a0130128120a401, 0x3281b01a8190130128110078068060a404, 0x33c0c40bc1d81c00406405, 0x18243740f40e41681600680608406, 0x1fc14c1701381301201181000b00980800700680500200190407, 0xc40a42781281100b80b00a8078070068060048d409, 0x164104130070030540a, 0x17c1141600e00a0098640e, 0x6041e81e01a81681286410, 0x17c0b402401400c160130128098080070060030d416, 0x1fc1840e40b4160130070060030941b, 0x1fc0b41601301281101080a0098080070060030d41c, 0x17c0a402400c090080641f, 0x1fc1a418009008808064c1, 0x10402401c01400c07003074c2, 0x17c1301000b00a80a009874c3, 0x17c10c1300b00a009864c4, 0x1fc1ac14c13c0c41801401181000e80b80b00a809007807006806004802001954c5, 0xbc08403c00c1781180b0078070068060048020018e4c6, 0x1fc0b4094084130110108100078060048030c4c7, 0x17c01c01400c07003002074c8, 0x33c0bc1c01401301280b00a804094c9, 0x17c11c1080e00a009808007003094ca, 0x33431407806806054cf, 0x1fc0b4084130110108100078068060048030c4d0, 0x17c0b41000a009808007003084d7, 0x17c1141000a009808064db, 0x17c1301081000a809008874dc, 0x1fc1b01281101080b00a009884e2, 0x1840841b01a807003064e4, 0x1fc1a418011010810064e8, 0x17c0841101081000b00a0098070030a4e9, 0x17c0a408402401400c110108100070030b4ea, 0x338178170138130128120110100078070068060030e4eb, 0x1ec1dc194124198188180118108100a4ec, 0x17c1240841181101081000a0098078070050038030e4ed, 0x1e418c1b007003803064ee, 0x15413c1180e00c009864ef, 0x1fc1ac12011810054f0, 0x15c10408412844f1, 0x27425427807806004064f2, 0x27827007807004803864f3, 0x1fc1b01301281180b00a809884f4, 0x27807807006805004804003884f5, 0x17c08402c01c1301081000b00980780700680500480380210501, 0x1fc1ac120118020018650f, 0x27426c1f41ac1a00680500208511, 0x17c0a403c01400c1181081000b00980800780700680600480200192513, 0x17c02c01c1081000b0098080078070068050048038020f514, 0x17c10402c01c1080b0098080078070068050048038020f515, 0x1fc1b40900880805516, 0x27c17c11c1040980806517, 0x5f41f01981180700186519, 0x1fc19c1a81281101086525, 0x3240a41a81901281100780708526, 0x1fc1b41381000d00c00b80880809528, 0x1241781700780700486529, 0x17410c104120068060020752a, 0x17c10c10403401c0040b0098080078068050048038020f52d, 0x1fc1801201180a0098090088080952e, 0x1441141200680500206530, 0x1fc1801201181101081007531, 0x17c13411c0a40841081000b0098070068050048038020f532, 0x1fc19c1281101085533, 0x1ac16c11c0a40841b01a01981801781081000b00980780700680500213534, 0x1f41c40680500205535, 0x8401400c178098078070068050038030020c536, 0x17c1040e80b80b00a8090088078070068050048038e537, 0x17c1340a40841281181081000b0098070068050048020f538, 0x17414410c1200680600207539, 0x1e41bc1b0158150130653a, 0x17c14c10c0841381201181000b0098070068060050020019053b, 0x104178078070068060653c, 0x27c1fc1a81681301280e80c00b00a8098088070068050048020019253d, 0x3643301d81b81b003803075d2]
private def patchWords1_1 : List Nat := [0x10c0a41d81c01b01a81301201180e00b00a809806806002105e5, 0x1b417c1000e80b00a8098068060050038020c5e6, 0x1fc1281101081000b00a009885e9, 0x12411c17807807006806004804095ea, 0x17c1641301201181081000e80e00b00a80a0068050020f5ee, 0x14c14412006803802065f4, 0x5f41b019814013011806805002095f6, 0x1cc1c406803802055fa, 0x27c1fc18438008055fc, 0x1fc1ac11810009808065fe, 0x1f41841a00680600206600, 0x15c11c08403c00c1281087601, 0x17c1081000b80b00a8090088078070068050048038020f603, 0x1741542780780700680500480389604, 0x1781580780700500406639, 0x27c17c1241040a0080663c, 0x1e81a0068060050038020763d, 0x12c124178078070563e, 0x840141781281180b80b0078070068060048020018e63f, 0x16c1781500780500486645, 0x1781700780700480386646, 0x1741f8178160140108100078068060050020c64c, 0x1f8178160158138078060038864f, 0x27c1fc19c2b02300b00987651, 0x1fc1ac1801401181000e80b80a0070068050048020018f654, 0x17414c1f8178160100078068060050038020c657, 0x2541e41d41ac0842780c0078068060048b658, 0x1fc16c1541b01401301281081000b00a8098080068060050038021265a, 0x15c11c0841280b8565b, 0x17c10c1381200b00a0665c, 0x1fc1ac160158138120098080060038020b65d, 0x1fc1b81a81801381281201101009662, 0x1fc1e81d00e80d00880680500209665, 0x27c1fc1a41840a00806668, 0x27c1fc1c41840ac1b01a8158130128080078068060050038021166a, 0x1fc1c41941d0068050020766c, 0x17c1040840700305670, 0x16c16414c1780780700500488671, 0xb41e01b01a81981781601581301281180a8078060e672, 0x1fc1c416c0b41b01a81781601581301281081000b80a80900880800780680600380217673, 0x1b417c1341004674, 0x17c0980800700680500380300209675, 0x17c0841681600680600207677, 0x1641701300700380306678, 0x1fc1f41ac1b00500300207679, 0x17c1741c01b0130050030020867b, 0x16c15c1c8198180100667e, 0x1fc1f41b41ac0980800680500209681, 0x1b417c0f40a409c0841701381201181000700680500200190683, 0x17c0841701300900880700308684, 0x15c14c08403c00c1281087685, 0xcc04c1781601401180e0098078060a686, 0x1f81781701601500780700600509689, 0x84044178160148140128078060968a, 0x17c1081000a0098080070030868b, 0x1400c178098080078070068050038030020c68e, 0x35c33c084198180118100768f, 0x14c14406803802056ba, 0x1fc084170120118100090088070018a6bb, 0x358188180178158130108100078030a6bc, 0x1fc1ac0841c81981881801781300b809007807006805003803002126bd, 0x17412c17813007807005003002096be, 0x16c15411c1280b80a809076bf, 0x1ec1d01b018015014810005003096c1, 0x4141741641f817807805076c2, 0x8401c01400c07003002076c5, 0x8404c04416014814012876c6, 0x17c0a402401400c08066ca, 0x94014178160140118100098080078060b6cb, 0x1fc1781701180e80a809008808007807006805003803002106cc, 0x36430407003046ce, 0x1fc1780e80b80a8090088080078070068050038030020f6d0, 0x16c11c1780b80a809007805086d1, 0x1d40cc0c40943601a819018017817016014812811811010007807006804003002166eb, 0x16c11c1f817807807006005003896f1, 0x1fc1b417416c11c014178100080078070068038030020f701, 0x1781481180780700600500480189703, 0x33c1fc0bc1d81c01a80a8088040030a705, 0x17408c1901881801401381301281000a80900800680380300211707, 0x27c1fc1b41281101080b00a88708, 0x1ec1841b0070030571a, 0x941e01c01b01981601180c0098971b, 0x3643340ac1d81a8190188128110078068060c72b, 0x44014190180148140110100080068038020c72c, 0x17416c00c188180178148118100098080078060050e72d, 0x17c1041b01180b00a80987749, 0x1fc1ac1801181000a0080060050020018b816, 0x1fc1c01800c00980880807818, 0x27c1fc1ac0b00a80a0098781a, 0x1d41bc198060040018681d, 0x11c08403c1781580b0078070068060050b81e, 0x13c10c118060048018681f, 0x1641542780780680600500480409821, 0x1f41ec1ac1f8120118078050020018a823, 0x35c0a40841a01801201007824, 0xbc04403c00c1401081000808825, 0x3383281381301281100780680609826, 0x1bc0bc1d01981800880807827, 0x27c1fc0bc1381301281201101000b00a80880800600400190828, 0x1bc0bc1981800880800600400189829, 0x27c17c12411c020018682a, 0x15c11c120068038020682b, 0x27c1fc0bc1381301281201100b00a0098088080060040019082c, 0x35c0bc0ac138130128110078068060a82d, 0x1fc1a81601581401301281080b80b00a8090080070068060048020019382e, 0x1fc1b81381301281100a0098080982f, 0x27c17c1041180a00900880808830, 0x17c11c1040b0098080078070068060048038020d831, 0x1fc0ec0a41701681281201101081000c00b00980700680500211832, 0xbc03c00c1f8178170168120080078070068060048020f833, 0x1740bc04403c1781601581401381281101000800780680600500480200194834, 0x27c1fc1a419c0200186835, 0x1fc1ac0bc180138120100088080060040018c836, 0x1fc1c41ac0bc1801381201000809837, 0x1fc16415411c0bc1381301281201101000c00b00a80880800780680500494838, 0x1fc1ac0bc1381201000c00880809839, 0x27c1fc19c184098080683a, 0x27c1fc1801201000c80c00a0098088080020018d83b, 0x16415412c0842780c0078068060050048b83c, 0x27c1fc1ec1c4170130070048030018a83d]
private def patchWords1_2 : List Nat := [0x1fc11c08400c178078070060050048040030020018e83e, 0x1fc0ac1801601581401281181081000b8090080070068060048020019383f, 0x17415413c1142780b8090080078070068050048d840, 0x3583381d81d01c0170138110050040a841, 0x1fc1b81a81381301281201101009842, 0x1fc1b41ac15c15414c11c0841301280c00b0078050048f843, 0x1fc1ac1501381201000600400189844, 0x33c0bc1d81d00600500400188845, 0x3743541a8190128110078060040018a846, 0x33c0d40bc1d8190188178150078050030b847, 0x1fc0bc0240141b81a81781701681501381301281201000e80a80880780700500480300198848, 0x11c08402401400c078070050048030018b849, 0x33c0d40bc08c168150108100050030a84a, 0x1fc18c0e00a0098070038030884b, 0x37c3343381a8188138128120108100a84c, 0x1f41ac1f8138120100078060050048018b84d, 0x1f40841f8168138128120100078060050048040018e84e]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1 ++ patchWords1_2
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x1400c00430c2, 0x1400c00407840e0, 0x3400c00406040e3, 0x11c02401c00c07006806003001090fc, 0x1040841780780705119, 0x11c03401c00c080078070068060010a162, 0x1fc1601301281101080a0098080070060030c178, 0x17c17411c06c02401c00c070060030a1fd, 0x27c17c13412411c5213, 0x1fc1f41841a81681601280700309223, 0x1fc1f41801281101080a00980809236, 0x17c11c01400c080078070048030018a238, 0x11c10402401c00c108070060030010a23f, 0x10401400c1180780700300188240, 0x11c08403400c0040606241, 0xa404402400c1401281087244, 0x17c11c08400c170078070048010924a, 0x27c1fc1b41a419c524e, 0x17c01400c1180780700300188254, 0x33c1bc3101b0160158130110060030010b257, 0x17c17410c1180600200187259, 0x1fc1f411c10406c1781381301200a00780700600500480380300112267, 0x1381301281201000b80b0080826b, 0x17415411c0ec0a4024178160138130128078060d26c, 0x1fc1c01a8140130128108726f, 0xf40a41c01a81885271, 0x1fc1f01c80700480180107272, 0x10403401c00c0040606276, 0x11c10404403c090088080070068060050048030028020019027a, 0x9c01c00c16812810862ea, 0x1981800c80c00a009808072fd, 0xa40240141481281100a873cf, 0x3140941d01c81801500c808005093d4, 0x15c11c1041281200e863f4, 0x1e01c01b81a81381280c00a88407, 0x1fc1b41f01a8168128108070048010a409, 0x164104070030440a, 0x1fc1841e81b81a81701681381201100e80a8c416, 0x1fc1f41ec0ec06c1801781501381301200a0098080078050038031241c, 0x1f81c8160150148060048745c, 0x1fc1f41b41741681281201080a8098088080c4c5, 0x35c32c0ec16816013812074c6, 0x17c11c06c1681600e80a8080078070a4ca, 0x33431417816007806064d0, 0x1fc1ec19404003001864ea, 0x11c01400c128080078070048030018a4eb, 0x1741f817814007807006004084ed, 0x1741540a402400c178128108078060a501, 0x4041841741641e85513, 0x1fc1f41ac0ec06c1681501201080c8098080030d514, 0x164154070048038010652d, 0x1fc1801601301201180a0098080952e, 0x1641041100700105532, 0x33c0ec1d81d01c81901801381301200a0080050d534, 0x1fc01400c1180780700300188536, 0x1fc1cc1b41f01a0168160120070038010b537, 0x1fc1bc1c01a8160158140130128110010b538, 0x1fc1ac1f01681601200c8098080070038030010d53b, 0x1fc1ec1b40ec1801781501381301200a0098080078050038031153d, 0x1f81f01780780705579, 0x37c0bc3403001b81b01a81a019018015814010803002802105c8, 0x27c17c12c10c0a808865e5, 0x35c0ec1e81a816816013812812095e6, 0xc1781581501381201000a809008007807006004804003001915ea, 0x27c1fc1b419c03001865f1, 0x17c11408c03400c17013011809895f6, 0x164178170078070038663f, 0x11c1700780700480380107665, 0x1b81981801381181000807675, 0x27c17c11410c1045681, 0x10404403c118090088080070068060050048030028020019069a, 0x1fc04c00c1801481401281181081000a8068c6bd, 0x16c1641f817807807005003886c2, 0x1fc18009008808003002001886d0, 0x1400c11807807004003001886eb, 0x16c1701180700480300187701, 0x1fc1b81381301281201101008705, 0x941e81d01a81681501481281100e8050040030d707, 0x1fc090088080070068060030028020018b72c, 0x1ddc055de03785, 0x1641541780780700386790, 0x1fc1b81381301281201101008791, 0x1f41d41f80780600406792, 0x1fc1d01801501201081007793, 0x1fc1840841a80700306794, 0x35c0bc0841b81801381007795, 0x1741541780780600406796, 0x31c3143381781681386797, 0x3c00c1e81881781681381080f80e8a816, 0x1d41bc060040018581d, 0x1ac1f81c81701501486823, 0x1fc194168150138120060040030018a829, 0x15411c148100090080682e, 0x1cc1a41b00400305835, 0x1fc1e81d01681501201087836, 0x178168150078070068060048883d, 0x11c08401400c078070050048030018a83e, 0x178150078070068060048783f, 0x11c04c01400c0780700400300189842, 0x3c00c1681381281080e80a88845, 0x941781681501201000e80d00809848, 0x940540141781681501200e88849, 0x3743043381e81b81a8684c, 0x1c81b81a81900a8090684f, 0x1f41ec0841a81881501081000c09850, 0x1241581300700400306853, 0x1fc1ac1640841781681581501201081000780700480300190854, 0x3743381e81b81a8190188180150120108100060040018f855, 0x1fc1941c00400300186856, 0x1d41c81a80e00c80a80907857, 0x1fc1bc1f0158150108070060048040030018c858, 0x3143403180600400300187859, 0x1fc1b4164358180178158108100078030b85a, 0x104084178078070585b, 0x1ec1cc040030485c, 0x1fc1f41ec140118108100785d, 0x17c11c104168148138080070060030a85f, 0x9c1681381284860, 0x1681601381280e80a86861, 0x1fc1c01801401181081007862]
private def patchWords2_1 : List Nat := [0x1fc1f41a41281101086863, 0xbc1601481180985864, 0x1fc1a41e80e80a80886865, 0x1fc1840840700305866, 0x1fc1ac1b00300200186867, 0x1f81781681601581500c8098080078070060c868, 0x1fc1b41a81681281080c80900809869, 0x1fc1b4108100088080686a, 0x13410c118060048018686b, 0x1fc05400c178158150120108100090080078070060048040030019286c, 0x1fc1ec1b40c8090080686d, 0x1ec1b0198070040030018786e, 0x1fc1ec1b40b41a80a8090786f, 0x1440d40bc08c1b8178168150108100078050048038030f870, 0x94054014178168150148120100080a872, 0x1e81a01681501381200600400189873, 0x1fc1281101081000700300200189874, 0xa41481281100905876, 0x35c0ec0ac1e81a81681287877, 0x1fc16c1641c0180178118100078070038b878, 0x11c10401400c080078070048030018a879, 0x9406c054014178168150120887a, 0x9c1e81b81a8487b, 0xac05402c150120100080787c, 0x10409c138130128070038030887d, 0x16c11c178078070040687e, 0x940440141e01c01b01a80a8887f, 0x1fc1d01501301081000500308880, 0x1c81b81801481381000807881, 0x1ec1b01581301180300187882, 0x1fc1ec0ec06c014080070040030018a883, 0x1681601381281201180e87884, 0x12c1041780780705885, 0x15c1041e81a81681381281088886, 0x1dc3403001c81a81681601401000900880800680600500480300280200194887, 0x1ec1800c80980900800400308888, 0x3c00c1381101081000900808889, 0x1741441f81e81d0178688a, 0xa402401400c110108100080888b, 0x1fc1f4160140128118108100068050020b88c, 0x94044014178160140130128118108100080078060e88d, 0x37c0fc0ac0941a8190128110888e, 0x941781681601500f80e8788f, 0x1e81a81681481281100a80908890, 0x1701681601581501481400900880800700680600500480300280200193891, 0x1fc1940300200185892, 0x1fc1c81901481281101007893, 0x1501481201000d00806894, 0x1ac1841701580705895, 0x941501481181000c80807896, 0x1cc1e81a80e80b80a80887897, 0xf40c41681501080886898, 0x3643481701501480700500488899, 0x1ec1cc1f8158140589a, 0x348170160150148070060050048989b, 0x16c104070030489c, 0x1701180f00b0098078070048038010a89d, 0x5fc1fc1f417416c118108100889e, 0x1f81c8170168160158150140108090088080070068060050048030028019489f, 0x1fc0841e016012812006002088a0, 0x16411c100090088080070068060050048030028020018f8a1, 0x16413410009008808068a2, 0x1ec1cc13012807005003002888a3, 0x11c04403c00c090088080070068050030028020018e8a4, 0x11c160150128068060050048030028a8a5, 0x3743301d01b01a805003002888a6, 0x1f41f816014010810006805002098a7, 0x17011007004803801068a9, 0x1f41881501281080d00a808888ac, 0x17c14411406805002068ae]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x7c0342003, 0x340143783703585016, 0x74054078301d, 0x2040842024, 0x1fc1ac1e01281101081000a00989026, 0x25ae5b00203032, 0x25ac04c0440357e00706045, 0x340057e007040bb, 0x27425406c05427807807004080bc, 0x5403c27826024007860bd, 0x2682602382280e80a860be, 0x27827025825007850bf, 0xc40842782682500f860c0, 0x7c02c20c5, 0x11417816807806806005070c6, 0xa408c17817014850c7, 0xbc2e02a02980a050c8, 0x1d41bc18014011810060c9, 0x1d41bc16c114180178100078068050a0ca, 0x16c13c11c05000850cb, 0x1bc18c18014811810060cd, 0x1dc1bc18014811810060cf, 0x15413c0d409411850d0, 0xac19818011810050d1, 0x3181e019818016011810007003090d2, 0x37435416014012850d3, 0x17c40020d4, 0x1e019818016011810009870d5, 0x4401436835032050d6, 0x36435c13c10c16816060d7, 0x17c1141601481180e009870d9, 0x1ec1dc1bc14811810060db, 0x3143181c0180160140130120118100a0dc, 0x35c31830014812011810070df, 0x34436031816014812011870e1, 0x17c11416014811810009870e2, 0x1dc1bc34831814811860e7, 0x1f41ec1dc14811810060f2, 0x1dc1bc16014811850f5, 0x9c08c03400c1c819814811880f6, 0x180582001000840f7, 0x1e418409c1e81d81c81a8198148118a0f8, 0x15c10409c1e81a850f9, 0x18409c1e81c81a819816014811890fb, 0x11c02401c00c07006003001080fc, 0x18416415c1240c40940441e81e01c81c01b01a81981481281181100a807807150fd, 0x17416c1640cc0c409c0941c81c019814811811010810008004001000930fe, 0x12410c0cc1f81c81c01a8178128100080040c0ff, 0x3640f40e40940700106101, 0xe409c0943401e01c01a8198040010008b102, 0xc409c1e81e01c81c01a81981701481381281101000e80110103, 0xe409c1e01c81c01b01a81981701481381281101000b0f104, 0x9c1c81b01a81981701481381281181101000b0d106, 0x1781581400404107, 0x16c1f81781581401180787108, 0x6c0341d01c8180050610b, 0x8c1601401301280c00a8710c, 0x17f4035800310d, 0x7cbe0210e, 0x741981801201005111, 0x1641341d81901880b80900808112, 0x1f41ec1d81a81881401087114, 0x1ec1dc1181000980806116, 0x1781681600780700686117, 0x6c014178160140078070711a, 0x1ec1dc0c8098080511b, 0x1fc1ac168160128108611c, 0x6c178160148140078060711d, 0x6c064034190188180010711e, 0x364370358070030010611f, 0x1f01900700480380106120, 0x1f41d41881401281086121, 0x10404c00c1781400780707122, 0x1041780780700685123, 0x1dc1bc15c14413c1606124, 0x1dc1bc15c144104180178168160078070038c125, 0x1dc1841681601285126, 0xa41c01a8188170148118098815f, 0x3440ec0c40a41e81a01681208160, 0xc40a40441e81b81a81a00b88163, 0x1e41941a00500300206164, 0x14c13c1780404165, 0x1ec1840700304167, 0x14c1241780404168, 0x16c14c1780700405169, 0x16c14c040030416a, 0x841e81a8168128516b, 0x35c0ec0e40a41e81e01a0716c, 0x1a418c408316d, 0x1f81c0178140040516e, 0x341d01c8188180050000716f, 0x3683603281e01c81c01a8168138120a170, 0xcc0941e81e01a81381301280a89171, 0x6c0341c81901800006172, 0x1a417c1341801005173, 0x9c01c0141c81b81a81907174, 0xac1201181000985175, 0x941401201181000980807176, 0x1641541b81901801006177, 0xfc0f40c40840745178, 0xb40941f01c8190158140130108070040b179, 0x441f01c81b8190010617a, 0x12410c348328160148128048817b, 0x1804025808317f, 0x12c1240780704180, 0x1601401301281080c00a87181, 0x40418416c1f01901581107182, 0x3340440343281f01d81a8190128110a183, 0x1fc1c41940440145184, 0xe40b41101081005185, 0x1781701581300705186, 0x440340141e81e01a06189, 0x341e81e01a0070068060048010918a, 0x1fc0ac1e01a01281101081000a0918b, 0x1fc1c4194158140110108008818c, 0x5f44041745f8418d, 0x1fc0a41b81a0178168160140128108a18e, 0x5f44041c417c0a400c1b01a81a01981681581281101080a8090078021318f, 0x1a0198170158070068060020018000a191, 0x17c0b41681281080a80887193]
private def patchWords3_1 : List Nat := [0x11c0ec0b403402401c00c2780809194, 0x17c1f01b01300780700480380109195, 0xec0b4034178168160070719e, 0x8416812810808851ab, 0x17c10408c03401c00c09807081b7, 0x25bc05401c31ba, 0x1fc1841b01a816816012807003091bd, 0x15c14c13003803002061bf, 0xc42702302202180b009871c1, 0x3581f01d81d016014012807005091c3, 0x1fc1ec1ac16816012810871c4, 0x1fc1ac1d01681281101080a8088020a1c5, 0x10406c02401412804861c6, 0x1d01b81b01a019803002071c7, 0x35c15c11c3281b81a81681601280e80a0b1c8, 0x1dc1bc09c00c16816012810804891c9, 0x16c10411007001051ca, 0x1c81a019818009808061cb, 0x1fc1ac1b80a008051d0, 0x14c1441e81b81a016861d1, 0x35c34433c328168160128050048000a1d3, 0x36c35c34404801000061da, 0x1e01d81c01b018816014004081dd, 0xac1a019818008051fd, 0xac1601201180e05215, 0x1681601481280e00a86223, 0xec0c40441781681600787236, 0xec0c40341d81c0188178168160140a238, 0x36413c0fc07404c338300178160923f, 0x8c1d81c01a0198188180168160128108098c240, 0x4c00c3383303200306249, 0x7c04c224a, 0x1e41d41701100700106251, 0x35c3483281a81701681481401281180e80b80a0040030f253, 0x1e41d41f00700380106257, 0x841681601284267, 0x1fc1ac1e00e00a0098626c, 0x1fc1a4158110048038028010826d, 0x37c3643140fc3483383281781701681601481281180a0098078070050040030009628a, 0x25c406c04c32a0, 0x17c1240a41d81c018812810809092ab, 0x3240c40a408c1d81c018872f0, 0x13dc0c406c04442f1, 0xc40a41e01c01a019806001882f4, 0x4041ac13c11c1d818810807082f5, 0x15c14c1e81b81a016862f9, 0x13c17817015804052fa, 0x12411c11407805004862fb, 0x1e41e81a00e80d00b80a072fe, 0x36c3141b019803001862ff, 0x1ac1a41701580705304, 0x1cc1f81781681601581400e80e00d00b80a0c305, 0x1fc3303283080a0098080030028008a311, 0x36433c3080500085313, 0x18058080103314, 0x13dd7e00e80e00705315, 0x31c3583080500100086316, 0x17d57e02317, 0x1cc1c415406400c2781d01b81b0178078050040d318, 0x6405402401c0780106319, 0x3343683601a0198180178168160128a31a, 0x36435c12c1681601481201180e8070048b31c, 0xec1601481180e0531d, 0x3743683601b01a0198180178168160128b31e, 0x743383203004321, 0x740082322, 0x12c1040780704323, 0x1b25b280883324, 0x1240a406c03c005b201281080c00a8088078010008e325, 0x1adc04c03c02c005b00078050040030a326, 0x36435c1601481201181007328, 0x3240c40a41d81c00406329, 0x370358078070030010632a, 0x36435c12c160148118078070832c, 0x1ec1cc0ec06c198180098080030932d, 0x1dbc07400c1b81a01806333, 0x6c015dc00780705334, 0x36435c31c16c13c04c178170160148118070c3c3, 0x1cc3683383283081e81a873c5, 0x3641fc16c0c53d83683483383283083001701481281181000e80e00b80a0098078070050040030010009c3c8, 0x1fc3483283001c814812810083cb, 0x1601481281180e00c863cd, 0x36431c30c34817817014873ce, 0x1fc19c1281100a809063d0, 0x1cc1c40cc0e843d3, 0x1fc3483283181c814812811883d6, 0x3741fc09c3503483283183083001601481301281180e00b006800923d8, 0x1fc1a431030830018063dc, 0x12417815007805004863ff, 0x17416c11c0a402400c178128108078a409, 0x1fc1801201101081000a0080841c, 0x1f41e415010810054c7, 0x1fc1f41e41801501201000a8090088a501, 0x1fc1f41e41501201081007514, 0x1fc1f41ac180150120100753b, 0x40c4101e8353d, 0xa402400c178158140128108078955d, 0x1fc1e41dc1f0150120108100070038010b5ee, 0x1681601381200e80a065fc, 0x1fc1bc19c1f00700106603, 0x1fc1f01d80700300106628, 0x1dc1e81a8168160138128764c, 0x1fc1dc1a41f00700480107654, 0x1fc1f41e40a4180150120100088080a657, 0x1f41e41dc11c1f8178150100078038a65d, 0x40c1f41dc11c1f8178150100078060048038c683]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x36435c0a40441781600707000, 0x16c12c0641500e007003801080c0, 0x12c11c07030c4, 0x27c1fc19418401000060cc, 0x1dc406ddc830d9, 0x36435c17c11c16015807070de, 0x17c0a407c30e0, 0x2742602280e80e00c00a870ed, 0x5f40ac1a01981580e00a0070810f, 0x36435c10c1601185113, 0x36435c10c160417b, 0x25c4064046ba00780700007188, 0x36435c0a4160070518f, 0x3641fc16c3001301101080700309191, 0x36435c1fc1741a01981801781601581281100a8070e1c0, 0x6405407807004051cd, 0x36435c10c160423f, 0x14c1241600e00c00a80780708241, 0x36435c17410c1681606253, 0x1e41d40700380105257, 0x6405400c178158150120118100070038b25a, 0x1c41b0150130120070048038010926d, 0x36435c1681601381281200a88276, 0x17c11c0b403401400c1080a8827a, 0x1fc1f411c03c00c178168158150120100090070060000f28a, 0x11c05404c00c07006000072e9, 0x12c06405415007003862ed, 0x36435c1fc11c1801601581280a8070a2f5, 0x35c32c3001e01a0198150120100070038010c2f6, 0x30c114064044178168158150120108100078070030018f2ff, 0x1fc1a41281101085303, 0x36435c1381201181000807305, 0x1c41681501200700480380108311, 0x12c104178130070531c, 0x1c4168150120070048038010831d, 0x17412406c0441681600e00a88321, 0x3643343001901881806340, 0x35c30417411c1e01b01a01981581501201000700600480380280100013344, 0x11c114004178158150120100078070040b34b, 0x30c1fc178158150130120108100078070060048038030018011134c, 0x370348078070048018010734f, 0x3740f40d40a40841501201008351, 0x6400c1e01c01a81880c00a88356, 0x1fc1a4178158150120110108100078070060040018008f3c1, 0xec07c02433c3, 0x12410c04417813807863c8, 0x37c30c1b01a019853ca, 0x36435c0a4044178168160138078070a3cb, 0x7c06c01db1043d8, 0x7c06c04402043dd, 0x36435c17416c11c044178138120078a3e0, 0x180404402433e2, 0x941c01b81b01a81501201000b00a8080b3ed, 0x11c004178158150120110108100078070038020010e3ee, 0x1fc1941a013012011863ef, 0x28a407e8f007006801000873f0, 0x16c1041f01d81b013063f1, 0x36433430011010810063f2, 0x6c03c1f0178158150120100070060020000c3f3, 0x36435433807003801063f5, 0x16c14c1f817811807863f6, 0x1fc1c014013012811810810083fb, 0x36435c0a416014811807807083fc, 0x1fc1a40a415814010809073fe, 0x12c3001801780700006400, 0x1bc19c0500084402, 0x1fc1c41940680500206403, 0x5403c1781681600700087408, 0x10c054178160138120078038030020010b40b, 0x1c41a4070048010540c, 0x11c004178158150120110100078070020010c40d, 0x35c34c10c168160068060740f, 0x36435c15c14c1601280a87410, 0x3c00c1601401180406411, 0x5403c005e080780700487412, 0x5403c1d01b81a01501381200a09413, 0x1fc00c1781581501201101081000780700600480400380300191414, 0x114004178168158150120108100078070040018d415, 0x18416403c178158150120110108100078070040030010f417, 0x1fc1801101081000300200188418, 0x941e81e01c01b81b01a81501201000a8080c41a, 0x1fc0440241e01c01a8198180120110108100080d41c, 0x6c05404402400c1c01b01a81881681601501201180a8f41d, 0x1e01c01b01a81101081000c00a8941e, 0x30c1f01b01a01981781581501481000780700680600400190420, 0x1c01b01a81881781601400c00a89421, 0x1e41d41501081000700380108422, 0x3700700480380300180107424, 0x1fc1c41bc1e01d0158150108060048018b425, 0x1fc18c08c1b01a00a0098070038030a426, 0x1e01b01a01981101081000a00989427, 0x1fc0440241e01c01a8198180158120110108100060048030019145c, 0x1fc1ac1b0150120100070030018945e, 0x1d41c4070048038010648d, 0x1fc00417816815815013012010810007807006004804003001801124b8, 0x1fc1f01b007003803001801084c2, 0x5fc1f81e81e017854c5, 0x5404402c0241e01c01b01a8168150120110108100e4cb, 0x1f41dc1ac18015012010074cc, 0x17416c1f81e01c017864cd, 0x540041f817816015813813012010007807004804003001801114ce, 0x1acc06dad034d1, 0x1dc11c10c004178158150120110100078070010d4d2, 0x1b81a016813812010007003084d3, 0x35c3601e01a016013812010084d4, 0x33431436817816816064d5, 0x1e41dc1a013812010064d6, 0x1dc10c190178160158138120110078048038030018010f4d8, 0x35c1ec1e419405403c0141b81a0198150138120d4d9, 0x35c0a40141b81a81a019013812094da, 0x14004178158150138120110100078070b4dc, 0x11c05404c070068060040038030000a4dd, 0x1ec1f81e017807807006004084de, 0x1fc1a0180150138120108100060040018b4df, 0x1e01b01a01981681381201101081000a0b4e0, 0x1ec0141e01b01a81a019816813812011010810006004001904e1, 0xa40240141c81a819064e3, 0x1fc1ec0540141e01a019817816815815014812011010810007114e5, 0x1ad4055ad834e6, 0x36c35c1f0198150148100070060040018b4e7]
private def patchWords4_1 : List Nat := [0x1f416c06405400c150148120118100070038c4e9, 0x18041fc0540340140041e01a019817816815815014812011010810007134f6, 0x140041e0178158150120110100078070b4f7, 0x1fc1ec19c15810800864f8, 0x1fc1e4188158150120110108100008a4f9, 0x1fc1ec1e41dc150148120110108100a4fa, 0xec14811010009054fb, 0x1b81b01a81481101081000a8090080a4fc, 0x1fc1ec1e405403402c0140041a017816815815014812011010810124fd, 0x3581b01a0178158130120108078008a4fe, 0x1781681501201080e80d074ff, 0x178168158150148130120100078070060040018008e500, 0x1f41ec1981501081000600400189502, 0x3041ec1e01a81580600480288503, 0x37c30c1f01e0198150130120070060018b504, 0x21b405404c0461d00700607505, 0x11c00c1a81781681581501201000700600400380300100010506, 0x1fc1e8168150138120108068060040018008c507, 0x1fc18c1501381301200600400189508, 0x3781c81981801781681580780689509, 0x114014004178168158150120100078070040c50a, 0x1fc114004178168158150120108100078070068060040019050b, 0x5404c00c004078070068060010950c, 0x1fc1a41f0070048030010750d, 0x37c30c030020018550e, 0x35c33c0600480185510, 0x5fc1f41c41501200700480380109512, 0x35c31c1e81b81681386515, 0x35c3381e01c81c01b81a8180168138120100070030e518, 0x17f5800028351a, 0x1fc1d4194040030018651b, 0x36c314040030018551c, 0x557f0178168150078070068060951d, 0x334314178168150078060040030018a51e, 0x1f41c41e8168150120070048010951f, 0x6c03c1f01d8178158150120100070060000c520, 0x35433c0600400185521, 0x1ac411c05401c004178168150078070060010c522, 0x37c0043081d01c01a81901881801781601581501381301201000780700600480300180118523, 0x3083001d01c01901881801501009524, 0x10c3781781601580780607527, 0x11c114004178158150120100078070060018c52b, 0x364308150108100070038030010952c, 0x30408406c178158078070030852f, 0x5f44041fc1c416c150120100070048038010c537, 0x1fc1f41d403c00c1a81800a8090060040018000d53c, 0x1f81f00780704579, 0x21b404c0461d00700600107581, 0x1fc1e4150120108100070038030010a58c, 0x37c1fc3081681501301201081000780700600480380300180111590, 0x36430c0700380305591, 0x1cc3683603403281e01a87594, 0x3041fc1f41741c01801781681581501201000780600400280111596, 0x30c1e41dc10c1d019018016816015815013812010007807004803803001801155a0, 0x30c1a419c1e017816815013012010007807004803803001801115a2, 0x11c114004178158150120100078070018b5a4, 0x30c3603481e81e01a0198178158078070048018d5a7, 0x6c03c1f01b0198178158150120100070060000d5c1, 0x30c1441e01c01a819817816815013012007807004803803001915c8, 0x14437836034833817816007803895cd, 0x1f01a81201181000e0070048038030010b5ce, 0x1fc1f418406c0341c01a80c00a8060048018c5d1, 0x3743601e01c01a8168160150120100a5d5, 0x35c3041fc09403400c1e01c01b81a81901800a806004804001801000135d9, 0x1fc1a41f007004801065e2, 0x32430c34807807004865e7, 0x1ac19c17815807855eb, 0x16c15c06405400c150120118100070038b5ec, 0x37c37432406c1681601381200e8078070b5ed, 0x35c17410c1e006055ef, 0x35c3043601e01c81c01a8168138120a5f0, 0x35c3603281e01c81c01a8168138120a5f2, 0x35c34c36016816012065f3, 0x1c4168150130120100070048038010a5f5, 0x35c37007807004803803001801095f8, 0x1f017807807004803803001801095f9, 0x1f41ac15012010055fb, 0x1cc18c1a803803002865fd, 0x1fc1ec19c03400c1c01a81800c00a8048010000d5ff, 0x18411c0341f0178158150120100070060048038018000f602, 0x17416c11c1d81b0158150100070048038010000d610, 0x1e01c01b01a81a01981101081000c0a614, 0x64054160150120118100070038008a62f, 0x35c0ac0541e01c01a81981501201000c0060c632, 0x3043381f01e81b81a8070038863e, 0xac05402c1501201006641, 0x1341781481000600480100008642, 0xc406c0540440241681501208644, 0x1681601201180e00a06647, 0x30417416c11c06c0441e81e01c01b01a01801781581501201081000480100015648, 0x17c1701580700300106649, 0x1fc1a41f0070048010664a, 0x37c37430408406c078070764b, 0x1dc1840841a8464d, 0x35c1740541e01a81781681501200e80e00a8060048028f64e, 0x1fc1d41940600400186650, 0x37c16c11c3581b01a0158120100048010000c652, 0x18411c0343581b01a81a01981781581501201000c00980700600480380280015653, 0x6c0341e81b01a01681301200a09654, 0x35c0a41f01e81a0198168150148120100070060040018f655, 0x2ba5acc05404c03c178168150070060040000c656, 0x35c3041e81e01a85659, 0x2742602281c01801401000c00a8965a, 0x1e8188180168108100088765d, 0x1e81a01801681201000a0765e, 0x13dc06d3e0365f, 0x6046081e03660, 0x3740f40c40841c01801401008661, 0x1f00700480380300180107663, 0x8c0641c01a81881681601201180e0078070c664, 0x16410c1180700300186666, 0x64054168150120118100070038008a667, 0x3640e40940700380300100088669, 0xac120118100466b, 0x1fc1f402400c1c01a01681501201181000e0070050038030011166c, 0x1e41841d0050030566d, 0x1e4150148120100070050038030010008b66e, 0x1ac150120118100078070766f, 0x1d41c41f00700380106670, 0x1c41e01a81481181000e00a8070038030010c676]
private def patchWords4_2 : List Nat := [0x16c14c150050030567a, 0x1fc1a4164134180100667c, 0x1f41841e01a81481181000e00a8070030b680, 0xec1481181004682, 0x1481201181000980806683, 0x6404c1d81c00380306686, 0x1601481201180e00986687, 0x1ec0c40a40241e01a80e00a80309688]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x1d416415c1241105026, 0x74168160304b, 0x1d4180140138100040038000804c, 0xbc03c1f81e01c01980a00788087, 0x3400c00430e3, 0x16415c1241b811050e7, 0x7413811010007850fd, 0x16415c12430011050fe, 0x1241d81d01c01b0188180138110100078030c0ff, 0x1741241c01a81881286102, 0x1e01c01981800c00986103, 0x1cc1bc1c00400085104, 0x17c0840141801000a00987105, 0x1fc15c1241e01c81981381000c80a8a106, 0xe406403c1a8178150120118100090070b10e, 0x12c0641a8178150120100090078070a11f, 0x36c1fc1941b0178168160150120070048038010d125, 0x32c3040780704127, 0x3643540700380105158, 0x12410c044138078516d, 0x1fc1bc16c16404c1c0180178148118100078070040e171, 0x6c0341c81901805172, 0x12c11c078050417e, 0x9407c01431a7, 0x17c10408c03401c00c07071b7, 0x30c1fc1941b0178168160150120070048038010d1bd, 0x1fc1f41ec1e4310180178168120108070048038010e1c4, 0xc00417014813811007071c5, 0x1fc1f41941b0178168160150120070048038010d1c9, 0x941e81e01d01a00e80a07207, 0x334304174368178160150120118070048038c25a, 0x27c17c02401400c168150138120118100040018d26e, 0x941d01a01981800a00807270, 0x17007807004803801062d7, 0x1f41841a016816012062eb, 0x3101b81801481381281101081009315, 0x12c104130070431c, 0x374368360168160128120731e, 0x3040f40843780780706325, 0x6c04c03db180780700507326, 0x36c3141c01b01981781681608338, 0x1fc19417c10c1205339, 0x5fc1f41841f84345, 0x3703100700480380106346, 0x3143303201d01b01a0198735a, 0x1b41940941f81a00e80e073bf, 0x941501201181000a008073c5, 0x16415c1241d81c818811073c8, 0x3543143281e01c01a863f5, 0x1f81f01b81384456, 0x18c17416415c1241c81107464, 0x1f01b81b01980f00b06475, 0x1dc1841a01681601206481, 0x1fc1c01401301281000400008493, 0x3203001d01a019818013811010094ad, 0x1fc18c18416415c1241c811084bc, 0x33431417816816054d5, 0x17c1000a009808007003074d7, 0x37435830805004000864e4, 0x1f41e4124198180118110108100068050008c4ec, 0x5404c00c004078070650c, 0x1f41e41741641505512, 0x17e41f40540141d81c0198180118100078070060d51a, 0x1fc0e40a40941c01a81381000a8088a528, 0x12c0641500700385537, 0x37c3581e01a0198078070050040030010008c54e, 0x3741f41e43083001c0070038010957d, 0x374368168160150128120108078070048b585, 0x1fc1ec1b43483100480107598, 0x3583301501300700500400308599, 0x37836817816816015007003801095af, 0x37410436836016012007807003095b3, 0x37837007807004803865b4, 0x37413c11c36830816812875cd, 0x12c0641500e007003865ce, 0x33c0c40bc03c1d81c065de, 0x32430c07807004855e7, 0x37836031816014812011807804095f2, 0x12c12407416045f7, 0x34c1e41343683103083001c01b01a0198178168160150120100070048038011562f, 0x37c0fc0a409c160120118100070030a664, 0x1741041e81e01a80780707665, 0x15c0c41681501201181000e00a0966c, 0x16c0e406400c1501201000a8078050a66e, 0x1ec19c1880100085676, 0x1fc1ec1a40241e01c01a81801681501201181000e0050031067d, 0x364358078070050030010008867f, 0x1fc3103083001801301201188684, 0x37c3603181601481201180400089685, 0x1bc19c16410c130118070030868b, 0x1fc1f41a416402400c1e81801681501201181000e0070050038031268c, 0x1fc1f41a418406c1e81c01a80e00a8030b68d, 0x1fc1ec19c0100085698, 0x1f41e417416446af, 0x1141e81e01c01a816012876b0, 0x16412410c1f01b81b013876b7, 0x1fc1ec1a407004801000800086bb, 0x1fc1ec06c034150120118100070050010008c6c0, 0x1fc1b81a81381000b80b00a808096c2, 0x1fc14c0e40941e81a8178168150138120118100050008f6c3, 0x1fc1a41a80c80a809001000886c4, 0x1fc1a019813012011810076c7, 0x1fc1e81e01a81681381201181000b8090080050010008f6c8, 0x14c0e41e8178168150120118100070050038010008e6c9, 0x37c31c09c05001000866cd, 0x14c13c15005000856cf, 0x35437835807807004003001086d2, 0x13d41fc0e406c1e81a81681501381000e80d00c00b00a807106e4, 0x37c31c35805001000866e5, 0x37c3581a019812011805001000896e6, 0x35c31c32014813812011810086e9, 0x35c31c37817816813866ea, 0xf408c358078070050040030010008a6ec, 0x1fc14c06c0341a0168150138120118100070050010008f6ed, 0x1681381201181000b80a076ee, 0x1e41bc1c004000856ef, 0x35c33832016813812010076f0, 0x35c0841b81801381201181000b8040030b6f1, 0x30c3203001b818013812011810096f2, 0x1a418007004804001000800086f5]
private def patchWords5_1 : List Nat := [0x13c11810004804001800076fa, 0x30419c17c08403402400c1a81581301000a8c702, 0x17c08c03402401c00c1301000a89703, 0x1fc1801301201181081000880809704, 0x31c3581781581100780107705, 0x1c41941a00e80d00a06706, 0x3781f80783708, 0xbc04403c00c1c01881800808709, 0x15413c0e00c0098570a, 0x3741643083001400700480380109719, 0x1cc1bc19c014188008671a, 0x1fc19c1640b4084034180138120100a71b, 0x19c17c0841801000a0098771c, 0xb40841b8190188180150138130120118100068050040031071d, 0x1640b408401c0141b8190188180150130120118100030f71e, 0xb408c0843581b8190188180150138130120118100050040030010009371f, 0x3743581b01a0198078060050040008a720, 0xb40840340141a8190188180108100a723, 0x3583401b01a01980780400088726, 0x3103001b81801481381101081009727, 0x17c1981801000b00a80a0098872f, 0x940440340141e01c01a01981809730, 0x17e57f00483732, 0x17e405404d7f04733, 0x11c1140780680505734, 0x36c3581b01a0198078070060050040010008c735, 0x35c0841c81b81801481381008737, 0x15c0ec09403c1f81e81c8198148078070b738, 0x1fc1640b4084034014198180170138130120118100e739, 0x5fc3681e8068473a, 0x1a417c124180100573c, 0x37431c30c300138120100773d, 0x31c314078068050574b, 0x37c31c1fc1a4300180674d, 0x1adc04dae03754, 0x6c0140040784758, 0x3743240a4094300110108100875f, 0x32430c00c3783380780707761, 0x1a41241c01881801000780700489762, 0x3743541e01c01a85768, 0x6c015dc00704778, 0x164134190188180577d, 0x30c164034360330318130120118070068060050d780, 0x11c3283101a81900780700680509788, 0x1fc18c130120118578b, 0x1dc19c1a0168138120678c, 0x1fc1c414c1a0138130120118110100070010000d78d, 0x1fc1c4138130120118110100070048010000c78e, 0xa41e01c01b01a8148130128110979b, 0x1fc1a40a8090088579d, 0x1fc1cc16415c12418011003087a1, 0xa41c81a814812857a6, 0x14813811010009008067a9, 0x14813812811010009067ae, 0x9407c14812811057b1, 0x1cc1bc1241d0180138110100078008a7b2, 0x1dbc07401437b4, 0x3400416816012007004801087be, 0x13c10c0341b8190188180118048010000b7c7, 0x1fc18416816012807003077dc, 0x1fc06c01412808007807077dd, 0x35c0ec168160138128120060048018a7de, 0x1fc19c1e816816012810877df, 0x1681601381281200e867e0, 0x1fc18c18013813012009808087e1, 0x1e41d41740e40a41b8180150148080a7e2, 0x4c00c13813012003067e3, 0x10417816013006803067e4, 0x16c1440ec17810007807077e5, 0x37c3603581e01b01a0198050010008a7e6, 0x15c0ec1101000b809067e7, 0x15c13c0ec10047ef, 0x1d41c4154168138128110100070010a7f6, 0x1c41bc1840ec138128120108100010008b7f8, 0xec0a41f01e81c81a0198170168120070b7fa, 0xa40943683581e81a81a0168128120070010c7fd, 0x16c15c0ec1004804, 0x1ec1c41841f00700106805, 0x1ac07c06c0441e81d81881000089806, 0x3741f41741243683081e01a81a0160128070038010e808, 0xec06c0341f01c01b0198180880a, 0x17411c10c1681281200e8780e, 0x1ec08406c190180178158100070000a811, 0x3243083001401101081007817, 0x1ec1c41c81701481106819, 0x304370358078070030681c, 0x44014368360320070681e, 0x1fc1a419c0441f00700107820, 0x1a41c01881801181000a0098080078070048c823, 0x340043603201601200700480109828, 0x1cc1b81a81681381301287829, 0x37c1bc1a41043683581d81c0188180168150138130120071082a, 0x35c0bc0a4168138120100782c, 0x1d419c1b8138128110682f, 0x1c41941681501205831, 0x37c3143681681601501207832, 0x37c30c3681681601381207833, 0x7400c1501201005834, 0x3743443681681501206837, 0x19c17c1241a81281106838, 0x4c01400c0780700400300188839, 0x5404c01400c483b, 0x1400c050040030018683c, 0x15c14c278078070068060050048040a841, 0x17c02401400c1381201181000809842, 0x5f41fc0a408402401400c120118100070018c843, 0x17c10402401c01400c118080050040a847, 0x354344358070010584a, 0x17c04c01c01400c584b, 0x941e01c01b01a81a01981101081000e00a8098d84c, 0x324314358078040584d, 0x1d41c4070038010584e, 0x1741243403283080780707851, 0x1741543603403280700480380109852, 0x3581b01a0198170148138110078070050010c854, 0x3343700700480380106855, 0x3743683081681501281087858, 0x37c3341fc1f415c320310308130120118070c859, 0x12c1a0198180078070685a, 0x34005800070048585e]
private def patchWords5_2 : List Nat := [0x6c1f01d81b0190070685f, 0x37436c3343100480100007867, 0x340043783683600786868, 0x12c11c0743869, 0x1dbc1d41bc070040018686c, 0x3241741243083001101007870, 0x1fc1941301201185871, 0x1fc1f41843683603281e87874, 0x19417410c06c1f01e01b01a01981801681601281200800710875, 0x4c01c01400c0980800780708879, 0x3583301e01c01a8078070050030010a87a, 0x4041d41b8190138128110787d, 0x1fc1ec1b406c0341806880, 0x3440cc0c40941701481281101009882, 0x1f01c81701481181100780708883, 0x1fc0941e01a01980a00980808885, 0x1441143683503201206888, 0x1fc1f41ac3683503201e87891, 0x17c10408c03401c00c0707899, 0xa40941f81c8148589a, 0x3c1f81d81d01c0078689b, 0x3c148110108100010000789d, 0x37c3381b81a8180138128100889f, 0x36c0f40ec09417011007001088a8, 0x36c35c0a41e81b81a0198180168138a8aa, 0x6c03414811010001068ab, 0xac1a019818048ad, 0x34433c30015014810068af, 0x37432c3301d01b01a068b0, 0x37c3143301b01a019868b1, 0x941d01b01a01980b00a078b2, 0x33c32831014812811010878b3, 0x1fc1840841d01c81a81a0198148138128110108100e8b4, 0x9415014010810008808078b5, 0xcc09408c1d01b01a019878b6, 0x18416415c1241f01a81a019811098b7, 0x941d01c01b01a81a01980b088b8, 0x1cc1bc1641241a8188178148128078070b8b9, 0x1bc16415c1540940041f81e81d81d01a0148078070e8bb, 0x1bc1241f81d81d0188180150148138100078c8bc, 0x16400c1f81c817014807807088bd]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1 ++ patchWords5_2
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x1fc1840843024, 0x1fc18417404c0341f00780708026, 0x1fc17416c1641a8178100080078070040008c045, 0x1fc16c16415c1f01b01a8150100080070068038020008f06b, 0x1e40840340041d81b01a80b8050906c, 0x940340141d01b01a01980a0806d, 0x1e41340840341d01c01b01a81a01981601280b80500480010083, 0x16415c1f83087, 0x1f41cc15c1f81b8138120100078908f, 0x1ec1c41a81681501200c80a809090c8, 0x1f41bc18416415c0fc03c1c00b8078a0d9, 0x16415c12430da, 0x1f81f01c817814850db, 0x18416415c0fc03c1c00b807880e7, 0x4044081f030ed, 0x1fc1f017815815013012011810807807006803801801000900f8, 0x1fc16c16415c024014178170100080a0fb, 0x1bc18416415c0fc0441c01981780b8080078050d0fe, 0x4c0441681381205106, 0x1ac0a409403c1f81c81a0180170168138120110080070f10e, 0x1e41bc0141d81c00086118, 0x1bc19c03c01c411f, 0x1f01d81580780700500407128, 0x1bc19c03c1c01880086129, 0x35c0841601481181000700480009161, 0x1f41840843170, 0x16c1f01c01b01981301187182, 0x1fc18404c0341f01181000780709183, 0x1fc18404c0341f0078070040818c, 0x16c16417807807005004871d7, 0x18416415c0fc03c1c00a008007891d8, 0x1d404403c1e01d81c01b81a818818017813812010008007901dc, 0x3741e41bc0fc0bc0b40ac03c0341d81c01b01a81781681381301281100780700416200, 0x1f81c81481381201181101000809220, 0xcc1681381201005222, 0x1c41f01a8170148118110100080078070b235, 0x17416415c03c1f00780680500009239, 0xcc04c0440341b01a81601481180b80a8050c23a, 0x1fc18417416413c05402c014178168100078070060008f23b, 0x1fc16c1646001f0170078070038923c, 0x414164418323d, 0xa40940340141c01b01a80a88245, 0x841b01a01981781681501080d09247, 0x17413c178168158150130100078070060040018008e264, 0xa408c0240141d81c01887265, 0x1641f01b81b0190170138726a, 0x1fc0041f01781581501301201080780700680380180100090274, 0x1fc1c41841640340141f0170168138128120110100078070068040021327c, 0x1bc09403c1f81e81c81a81a01801701681381201100f80c808007122a1, 0x16410c1f01b01981186320, 0x1fc19415c08404403c0341f01d81b01a8170c327, 0x1fc1c4044014148128110100068038020b335, 0x15c1781701600780700680488337, 0x37436c0a41381201181000400089347, 0x1fc04c0340141f01b01a8178170160080078070d351, 0x1fc1840340141901301281100a8935b, 0x7c00c1e81e01a853bb, 0x541f01d81b019007804873bd, 0xbc04403c1e01c019863bf, 0x1fc18404c0341f017807807083c1, 0x1ec1cc0541b813813003073c8, 0x1bc18416415c1140fc03c1c0078040a3d6, 0x1fc1f01d81b0198168160130120118078070c3f9, 0x3741fc1841641f0178168138120118078070068040008f3fa, 0x1fc094034024014128110108098080a3fb, 0x1fc1841640340141f01701681381201101000780700680400200092405, 0x134034170168160120110100070048010008c416, 0x37c35c10c160138130128120110100080078068060020f419, 0x1fc18417c1640340141f0170078070068040008d420, 0x1e41a81901381281101087423, 0xac05402c1d01801501007464, 0x1fc1bc0ac1a81a0168138128110108100040008d466, 0x1b81801481381181000c80808491, 0x1c81a81481281181000c80808493, 0x1fc18416404c0341f007807084ac, 0x35c178160148120118100080078060040008c4b2, 0x1f41841c80e00c80a864bc, 0x1e41c41a816813812811010884c0, 0x37c0fc0a409c1a019812011884c9, 0x1fc1841640340240141f0178170078070068040008e4d9, 0x1dc1840bc1a816813812874dc, 0x1640341f01d81c01b81b01a019819016810810007807004003914e2, 0x4403401416816012064e6, 0x1fc0341f01d81b01a81901601481201181000e00a807006005000924ed, 0x15c10408407044f1, 0x1cc1c41a81481181000e808084f7, 0x1fc1840340141e01c81381301281101000c80a8d4f9, 0x27c1fc19c18420001800074fd, 0x16c15c0bc1604500, 0x3741fc18417c0340141f0170130128118110078068060f504, 0x1fc1c41b01a8168138128120110108100078070068020f50a, 0x3741fc1c01b01a8128120110108078068060020d50b, 0x1fc1cc1a41c00400086549, 0x604164608354e, 0x17e41fc18405404c0341d01c8150148130128c55e, 0x3040b40841501300700500400309562, 0x1b01981381301281180b07563, 0x1e41bc1d80500085578, 0xb404c034014148110100080857e, 0x15c278170118078070068060050048040018c582, 0x37434404401445a3, 0x15c14c1f01b81b0190170160078070068b5e3, 0x5fc40c18416c1641f017007085e9, 0x1c415c14c0a40240141f01b01a8190170160078070068f605, 0x40c1dc184164462e, 0xbc06c0441e01c01981801781681500f8b634, 0x340141b81b01a81900b80a88637, 0xc40bc0a43381f01d81c0168138120100070040d63a, 0x3741fc18417c15c1040340141f0170168160128110078068060040009364d, 0x15c0340141f01b81b01a8190170160120118100080078070069164e, 0x1dbc07403c3656, 0x1f41d419c1f8180168138120100010008b66d, 0x1fc19c0fc0a40a85671, 0x3740440340141c01b01a81a0168120110108100078008f677, 0xbc1c81981800805696, 0x1f81b817813803856b3, 0xb408403c1b8180150148140138130118100070040030f6b5, 0x33c3403001c019818818076b7, 0x16c15c10004801800066b9, 0x1dbdacc1e01c019807004001800896c1]
private def patchWords6_1 : List Nat := [0xbc1e01c819846d0, 0x1dc18416816006806066e9, 0x16c15c134034178160100078048000a714, 0x841e01c81a81681381200b88727, 0x1681381201000b80a06738, 0x17e405403402c025820008773f, 0x1fc08c1f01b01981281101080b0098a77a, 0x1fc1bc0bc04403c1f01c01b0150130120070048010e77b, 0x15c14c27825007805004877a1, 0x37435c3381c01a8188168138120100078070048d7b1, 0x1fc1bc19c18415c14c03c098080078070050040d807, 0x1dc1bc1840bc4815, 0x3743441681501205837, 0x16413c1f01d80780700507843, 0x841681600a00705866, 0x11403c1b8180150148138100080078068b885, 0x35c0841601481181000c80708895, 0x1fc13408404c0440341f01d81b01a8070050038d89d, 0x16c11c1f01d807807004078b7, 0x17416c11804001800068b9, 0x13410c16807807006868bb, 0x17403400417816807805004088bc, 0x1ac41fc15c06c03c035ae01a017816815011810007807005001000800138bd, 0x17415408416848be, 0x440340141f01d8168120078070068050038c8c0, 0x1fc16413c03c1f01d81b019816810810007806806004000908c1, 0x37430c1e01c01a8138120118100068050020c8c3, 0x30c0bc0a41f01d81c81a8190168138120118100070068f8c4, 0x37436c30c31812011810078c5, 0x1740940840141f0168120108068008a8c6, 0x37436c30c13812011810078c7, 0x1b1c1fc19c0f40a40a868c8, 0x37430c04401413812011810007098cb, 0x1340841601280c858cc, 0x13408404c0341d81b01a8160128050a8ce, 0x16413c1d81d018810868d0, 0x14c13c1d81c004058d2]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1fc1842024, 0x1840780703026, 0x1e41841b0070030506b, 0x1fc17c16c03401c0141f01d81b01a816012010008007807100c3, 0x1fc17c16c0341f01d81b01a8160120100080078070048f0cc, 0x6c03c1f01b0198178158150120100078070040000e0ce, 0x1fc1641e81e01b01a8178158140128110078070048000f0d7, 0x540141e81e01a811807807003090d9, 0x16c16401417807807004803080e7, 0x5404c0461d007807060e8, 0x17c16414c13c034014168120118100080050c0f6, 0x1fc1641e81e01b01a8178158140128110078070030e0fb, 0x33430c1e81e01a0198178158078070048038030018e0fe, 0x1041e81e01a81680780700308125, 0x3581a0198120118078070050040030010008c126, 0xc406c0540441e81d01681508162, 0x54170148118078070048716c, 0x1fc17416c04c0141a8178100080078070040c183, 0x1bc1e01c01880600400180088184, 0x6c04c014078070040030718c, 0x1f41d81880500400086194, 0x16413c17807805051bd, 0x3140a40941b01a0198078068060050a1dd, 0x17c01400c138120118100080018000a200, 0x1fc16c16411c0541e81e01b01a8178120078070048030011020d, 0x1fc0341e81e01d01b01a81a0178160140128118108080078070049220e, 0x1f41c404c0440505216, 0x3c00c160120118020621a, 0x35c0a41e81a0198168120118821b, 0x1fc19417c1641141206224, 0x1e40c404403c03401c0141d81b01a81900a8050d231, 0x1641041780780705235, 0x1fc1a40a41c01a80a8088723b, 0x940340240141d01b01a01988242, 0x37c1b01a0198128110108100078070a243, 0x3783500780680500486246, 0xbc04403c1401181000807253, 0x34178160140108100078040825a, 0x16c16411c04c178078070050825c, 0x16c1041780780705263, 0x540341a8190188170160140118078070048c26d, 0x37c3141b01a0198527c, 0x164108100050010008000727f, 0x17c0341e81e01a01601401180a8080070068048040e2cd, 0x11c05404c00c07807062d8, 0x6c01411807807003062ec, 0x13c0541e01c01a8118100060048040000b2ee, 0x1fc0541e81e01a819018817816815815013012010810007807004803001000952ff, 0x6405402c1e01a8160150148128120100080c313, 0x1cc1c41a81481181000807320, 0x35c17416c11c0441e01a0178160138120100078d328, 0x44178168160140138128120118100080078c335, 0xc406c0540441781681501201089336, 0x6c064054034078070010733c, 0x12c178158078070050634c, 0x1fc03400c1e01b01a81a01301281101081000a0090080f366, 0x1fc1e8178168150138120108078070068040008d3a6, 0x35c1c41a814812811810008004893aa, 0x3581b01a019817815811007801093ab, 0x1741240b406c0441681601281080e80a8b3c0, 0x1501481181101000c808073c1, 0x30c0e409c08c1e019806001883c2, 0x3581b01a019817815810807800893cb, 0x1bc03c0341f01b0170130120118100050020c3d6, 0x180c17c03402401c0140a808083d9, 0x1c416c1e01b01a8198178160128118100080078030e3da, 0x1fc1f418c1e016012011873ea, 0x12c17814807807005004873f4, 0x16c13403417816010007804801093f9, 0x3741fc1b01a816813812812011010810007807006806002103fa, 0x11c014158148110108100090080050a3fb, 0x25ac06c036bc8178160148118100078070048010d3fe, 0x1fc0941c01b01a01980b00980809405, 0x17c03401c1e81e01a00a8080070068048b409, 0x17c0940240141e81e01d01a0100080070030c416, 0x3640e4378078070050641b, 0x340041e81e01a00700480108420, 0x1fc1f417c16c1241e81e01b01a8118080078070050e439, 0x16c16411c0341b01a8178120078070048010c454, 0x341e81e01a00700680480108461, 0x17c10402401400c170148118080070050040c463, 0x1fc1dc19c1641e81a81a0168128120a481, 0x16410c1f01b00700306493, 0x1e01a81981601281180e074a8, 0x3601e01a8198178160158128118078a4c3, 0x16c16411c17807807001000884d9, 0x1fc06c0440341c01b01a81a019817816816014012812011810914f7, 0x1fc1bc0341e81e0070068048010008a4fd, 0x16413c11c1780780506504, 0x16c134100048010000650a, 0x1781681500780700680487520, 0xec06c0440341c01b01987632, 0x35c1fc05403401c00c1f01b01a81981681281101080e8f653, 0x1e01b01a81981781601581301281180a8078060d672, 0x3c01c1501081000006715, 0x34014178168150078070048874e, 0x15c14c2782700780700487794]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0xbc06c0441e01c01981781681500f8a024, 0x1fc1ec0341a80780706026, 0x1fc1ec1e4164034014110108100078070b045, 0x1d4140138100040038000704c, 0x14c13c014158150108008706b, 0x1f41ec16c1240340141d0188178170100078070d06c, 0x1ec1e416c1f0190178100078070010a083, 0x1fc1ec0340141201101000780709084, 0xac1201000d00b80a00980808085, 0xac1200e80e00d00b80a0098080070030b086, 0x1641241781700700106088, 0x41c1ec16c15c1005089, 0x16c11c1a8190188078070040808a, 0x16c144170070048010608b, 0x2400c1b01a01401301281201101080b00a8c08c, 0x16c1341c819010050bc, 0x16c16404417817007807005080bd, 0x1f41ec1dc16c11810060c3, 0x15c1f01c81b819017011070c8, 0x1d41bc14011810050c9, 0x1fc1c41641240341f01e0198178078070068c0ca, 0x4401c0141c81b81a81901781601401181000a8078060f0cc, 0x1bc18c14811810050cd, 0x1dc1bc14811810050cf, 0xac19811810040d1, 0x3181e019816011810007003080d2, 0x1e019816011810009860d5, 0x3143181c016014013012011810090dc, 0x1fc1e411c0340141f01d81c81a819017816812010007807100f1, 0x1fc1ec1ac1640141e0178120110108100078070068060f0f3, 0x1fc1ec1241a81301281101080a8090a0f6, 0x3641fc1e01a8198160128110108100078070050d0f8, 0x1241d81d01c01b0188138110100078030b0ff, 0x1e01c01980c00985103, 0x17c0840141000a00986105, 0x6c0341d01c8050510b, 0x1ac0a409403c1f81c81a0170168138120110080070e10e, 0x124014178168078070068710f, 0x741981201004111, 0x1e01c01b01a01981781681381281201101081000780680610112, 0x1ec1c41e01a8198190168138120118100b113, 0x6c064034190188010611e, 0x19c17c1c01a8188170148120118100098b128, 0x1ec17c1240141e01c01b01a01981681581381281101081010161, 0x1e41bc16c0340141f01d81c8190170160118100070040f167, 0x341d01c8188050000616f, 0x16c1441c81a81901286170, 0x1fc1bc16c16404c1c0178148118100078070040d171, 0x6c0341c81904172, 0x1a417c1341004173, 0x1641541b81901005177, 0x1b1c1fc19c1701301201180b00a8098a179, 0x1e01d01c81a81900c80a87182, 0x940440340141e01c0198138130128a183, 0x1fc1ac11c378178160158078070060a185, 0x141d81c0188140100040718a, 0x1fc18c120118100518b, 0x1fc1e40340141f01d81c81a81901781681201181000780700411190, 0x1fc1941201181005191, 0x36435c1fc1741a01981781601581281100a8070d1c0, 0x1fc1940940340141e01c01b01a81a0198b1c4, 0x1681381301201181000b00a081c8, 0x1fc1e01a8198178160158130128118108100078060e1c9, 0x1c81a019809808051cb, 0x37416415c0340141c81a819018817016814012011810004101d3, 0x3741fc1e417c15c0340141d81c81a817016812011810007004111d6, 0x17e43741e416415c1440340141d81c81a819018816812011810004121d8, 0x13c09c0141c81b81a81901681601201180a0060040e1da, 0x1d404403c1e01d81c01b81a8188178138120100080078f1dc, 0x340141d01b81b01a0198148138128110108100078050f1dd, 0x4041ec1e41c4164014378158110108100078070068060f1e0, 0xac1a019808041fd, 0x17c11404c0341e01c81a8198190138128b200, 0x1c01a81881701681381301201181000b0b206, 0x3503001d0050000520f, 0x1fc19c0340141e01c81a81381000c80a8b21d, 0x341681501200700680480108228, 0x17c0240141d81c01a81901881681601381201181000700410231, 0x27c1fc1ac1081000a80880808237, 0x6c0640341d01880780700108238, 0x1fc1f41e416413c1201007239, 0x1e01c81a8198168138128120823a, 0x17e413c0340141d81d01c0188100040a23c, 0x16c0440340141c81b81a8190178160128118100078e23e, 0x1fc1c41640340141e01c81a8190178128120110078070f240, 0x940340141e01c01b01a81a0198110108100c245, 0x340141a81901381301281100b80a8a254, 0x1ec1c406c0344255, 0x13c178168158150130100078070060040018008d264, 0x16c1640141781580780707265, 0x1ec1e416c0341d8190178100078070010b269, 0x15c1241681280e00a8626a, 0x941d01a01980a00806270, 0x16c14c1141d81c01b06274, 0x440141e01c01b81a81901381000b80a8b276, 0x1fc1d41940540140606278, 0x340141c01b81b01a81a0198190128110b27e, 0x141c0158140108100040728a, 0x1bc09403c1f81e81c81a81a01701681381201100f80c808007112a1, 0x19018801000800052b4, 0x1c018804000800052b5, 0x1d018805000800052b6, 0x1b819003801000052b7, 0x1c819004801000052b8, 0x1a019802001800052b9, 0x1c019804001800052ba, 0x1c819804801800052bb, 0x1b81a003802000052bc, 0x1d01a005002000052bd, 0x1d01c805004800052be, 0x1ec06c0341f019007001072e9, 0x1c81a01981681381280b872eb, 0x1ec1c417c16c0340141e0198160110100078070d2ee, 0x341d819018811010001072f2, 0x36435c1fc11c1601581280a807092f5, 0x1fc19417c16c1c0188120110100070010b2f6, 0x1e01c81a819816813812009882f7, 0x1980c80c00a009808062fd, 0x3c1d81d01c0188008630a, 0x3101b81481381281101081008315]
private def patchWords8_1 : List Nat := [0x3343683601a0198178168160128931a, 0x1e01c81a0198168138128731b, 0x1fc1641240341e01c01a8198178078070b327, 0x1ec1cc0ec06c198098080030832d, 0x440241c01a0198098080732f, 0x1641241781100700100087332, 0x1dbc07400c1b81a05333, 0x16c14411c1780780706338, 0x3643343001901885340, 0x1fc1c81c01b81981201181101009345, 0x35c0ac1681601381281207348, 0x16c16414c0141c8198178100078070a351, 0x141d81c01881681501080680089353, 0xc4094168160138120635b, 0x1d01c80d00c8080536a, 0x17c10403401c014168150128120118108070c374, 0x940340141e01d01c01b01a01989382, 0x1901880900880805394, 0x1c01880c00880805395, 0x1d01880d00880805396, 0x1b81900b80900805397, 0x1c81900c80900805398, 0x1a01980a00980805399, 0x1c01980c0098080539a, 0x1c81980c8098080539b, 0x1b81a00b80a0080539c, 0x1d01a00d00a0080539d, 0x3383203001b81a0539e, 0x3503203001d01a053bb, 0x1ec1e41c41241f0178118100070010a3bd, 0x1fc1e41dc1f0170120110100070010a3c7, 0x1fc1f41ec14c13c11810073c9, 0x3140941d01c81500c808005083d4, 0x340041c01b81a8198188170168138130120118100e3d6, 0x1fc1a431030830053dc, 0x3543581c0188130120118078070050040010008d3e0, 0x37c3741fc1a40a41f01b819817013812011810005001000903e8, 0x1fc1ec19c1f007001063eb, 0x3203001a002000053ec, 0x1ec1e41241f0198178140118100070010b3ee, 0x4041fc1ec1ac16c1641240340141e0128110108100e3f5, 0x1ec1e41c41240341f0178168140078070010c3fa, 0x12c3001780700005400, 0x1ec1e41240341f0190178168140078070010c401, 0x14c13c040008440e, 0x14413c06c034178160078070010940f, 0x3203183001a01985410, 0x1ec1e41dc06c0341d01a01980b8080a417, 0x1fc1101081000300200187418, 0x35c328168160138128120741a, 0x1fc0440241e01c01a8198120110108100080c41c, 0x1fc19417c11c0340141681501281201101000a8d421, 0x1cc1bc04c0341c01681381208425, 0x1901881101081005428, 0x1c01881401081005429, 0x1d0188150108100542a, 0x1b8190138110100542b, 0x1c8190148110100542c, 0x1a0198120118100542d, 0x1c0198140118100542e, 0x1c8198148118100542f, 0x1b81a01381201005430, 0x1d01a01501201005431, 0x1d01c81501481005432, 0x1cc1bc03c1e01c0198060040843e, 0x16413c1100100085454, 0xc40a408c00c1d81c01a0120040945b, 0x1fc0440241e01c01a8198158120110108100060048030019045c, 0xac05402c1d01501006464, 0x1441143581d81c0190120078040010a465, 0x1ec1f01900700480106466, 0x3403183001c01985467, 0x3581d81d01c01b0190178168160070010b468, 0x1c81b81a8190188128110746a, 0x374364358050040008646c, 0x4043701f00704471, 0x4041ec1c41100700106474, 0x1b81481381181000c80807491, 0x3483183001c81985495, 0x3403083001c01885496, 0x3503083001d01885497, 0x3383103001b81905498, 0x5f41ec1c416c1b01981181008499, 0x318300198018000549a, 0x310300190010000549b, 0x300100000349c, 0x3503001d0150100549d, 0x1d01501000d0080549e, 0x1c00c198188118108100080849f, 0x1e01c81a819816813812812010094aa, 0x19c1e01c81a81901681381281201000a8b4ac, 0x3203001d01a019813811010084ad, 0x341e01a0198178168150078070068010b4b1, 0x1e41240340143781c81c01b01a019815813812811010810007804124b2, 0x1e41bc0141c000854b6, 0x1fc1ec1e01c01a8198168138128120110108100d4b7, 0x1640141e01c81a8198190178168128120110100078e4b8, 0x1d015010005000054b9, 0x16c16411c01417807807074bc, 0x1c81481000c808054c0, 0x1fc1a409008808054c1, 0x1c814810004800054cb, 0x1f41dc1ac15012010064cc, 0x12410c15807807054d4, 0x3403001c014010054db, 0x1c01401000c008054dc, 0x1fc1a0150138120108100060040018a4df, 0xb41e01c81a81900c80a874e1, 0x1c014010004000054e2, 0x4041e41d413812811064e5, 0x1e41c815014811010064e6, 0x1fc1a411010810054e8, 0x3383001b813810054e9, 0x1f41e4124198118110108100068050008b4ec, 0x1b81381000b808054ed, 0x1b813810003800054f4, 0x3203001a012010054f7, 0x1a012010002000054f8, 0x1a01201000a008054f9, 0x16412401417807807006874fa]
private def patchWords8_2 : List Nat := [0x31830019811810054fc, 0x1981181000180005501, 0x940340141d01c01b01a01980989503, 0x1981181000980805505, 0x3103001901101005506, 0x1901101000100005507, 0x1901101000900805508, 0x3781c81981781681580780688509, 0x308300188108100550b, 0x1881081000080005513, 0x1881081000880805517, 0x35c3381e01c81c01b81a8168138120100070030d518, 0x14c13c1240141d01c0158150108100a51a, 0x37c0043081d01c01a81901881781601581501381301201000780700600480300180117523, 0x3083001d01c01901881501008524, 0x35c33c084198118100652b, 0x1fc1601301201180a0098080852e, 0x1fc1201181101081006531, 0x33c0ec1d81d01c81901381301200a0080050c534, 0x16c15c1c81981005535, 0x17416c00c188178148118100098080078060050d539, 0x1fc1f41ac150120100653b, 0x358188178158130108100078030953c, 0x1fc1c00c0098088080653e, 0x1bc0bc1d0198088080653f, 0x1fc04c00c1481401281181081000a8068b540, 0x35c0a40841a01201006541, 0x35c0bc0841b81381006542, 0x1fc1d01501201081006543, 0x1c81b81481381000806544, 0x1b81981381181000806545, 0x1fc1b81a81381281201101008546, 0x1fc16c1641c0178118100078070038a54e, 0x1fc1f41e40a4150120100088080955e, 0x1fc1c01401181081006566, 0x12c1a0198078070557a, 0x1fc130120118108100088080857b, 0x30417416c11c06c0441e81e01c01b01a0178158150120108100048010001457c, 0x19417410c06c1f01e01b01a0198168160128120080070f57e, 0xac1a0198357f, 0x35c0841c81b81481381007580, 0x1a40700480400100080007582, 0x35c0841b81381201181000b8040030a593, 0x3041fc1f41741c01781681581501201000780600400280110596, 0x1fc310308300130120118759c, 0x30c3203001b8138120118100859d, 0x30c1e41dc10c1d019016816015815013812010007807004803803001801145a0, 0x1e81a01681201000a065a7, 0x1e818816810810008865a8, 0x4041ec1c41640143781e01a019816815811010810007807006806125ad, 0xec06c0341f01c01b019875b0, 0x13c10c0341b8190188118048010000a5b1, 0x1fc1640b4084034014198170138130120118100d5b2, 0x1fc1ec1b406c03455b5, 0x940440340141e01c01a019885b6, 0xb40841b8190188150138130120118100068050040030f5bd, 0xb408c0843581b819018815013813012011810005004003001000925c7, 0x19c17c0841000a009865c8, 0x1fc18c13813012009808075cd, 0x3740f40c40841c014010075cf, 0x37c3381b81a813812810075d1, 0x2742602281c01401000c00a885d7, 0x1ec08406c19017815810007000095d9, 0x1a41241c018810007807004885e3, 0x1a41c01881181000a0098080078070048b5e5, 0xbc04403c00c1c018808075e6, 0x1fc1f41a416402400c1e81681501201181000e007005003803115e9, 0x16413419018845ea, 0x1fc1ec1a40241e01c01a81681501201181000e0050030f5ee, 0x1e41d41740e40a41b815014808095f5, 0x1fc1a416413410055fa, 0x1640b408401c0141b8190188150130120118100030e5fc, 0x1fc19c1640b408403413812010095fd, 0x1cc1bc1241d013811010007800895ff, 0xb408403c1b8150148140138130118100070040030e600, 0x11403c1b8150148138100080078068a602, 0x1f41d419c1f8168138120100010008a605, 0xbc1c81980804606, 0x33c3403001c01981886607, 0x440141681501200686609]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1 ++ patchWords8_2
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1ec0780703016, 0x4c00c1e01a01601200787026, 0x1e41641780780700506045, 0x1ec078070304a, 0x1c81a81481281000c8606c, 0x16c16415c1a01981006083, 0x1e41bc0500084084, 0x5404c0440341601201180780709089, 0x941401301201180b0098708a, 0x1e416c164178078070608f, 0x1cc1c41381201005092, 0x1fc1cc19c16404c1e8178168120100078050c09e, 0x441c0198178168160138128120078a0a1, 0x16417815807807005060b6, 0x1fc1cc16c16404c178148138120118078070040d0b8, 0x4c0441e81b81a003860b9, 0x30408406c1b01a0198178158078070048038010d0c0, 0xd405419811810008000070c3, 0x1c819816816013812812070c6, 0x1fc19c1640141f01d81c81781701681281200c807807004003110c8, 0x4401400c15012010005070ca, 0x1c0141c81b81a81901781601401181000a8078060e0cc, 0x1fc1e4164034178150120078070068a0d6, 0x12410c10403407807060d8, 0x358168150130120078070050040030010008c0dc, 0x19c16c10c04400c1d81c01b01a819016012812011810007807003001130e1, 0x16427817816807807006804804090e5, 0x15c14413c17807805004870e7, 0xa409408c00c1d81a019012001090e9, 0x8c00c178168160148128120118078048b0eb, 0x35c16816013812812060f0, 0x941e81b81a819018815014013813012011810005004003001000920f2, 0x1e41bc0141c805004860f3, 0x1fc01417816816012807807080f6, 0x1acc1bc19c03c03000860f8, 0x37435c16c3781e01c81c01b01a8178150140128100e0fa, 0x25ac11c05401c00c07003001080fc, 0x1fc19c0841781681600a80708101, 0xac1b81a01601481180807108, 0x17c01c01400c0700306112, 0x36c3041d81d0170138130060050040018b113, 0x16404c1b8198178168078070050030010b114, 0xec1981181004116, 0x1f41e41d81c0190178168160148128120118078048010f126, 0xe41d01c81900c80806133, 0xbc1c81981481185135, 0x1941640441c01a01981781681501381281201000780700510142, 0x17c11c01c0141c81a0198168120100078070050040030f143, 0x1c81a0198148120118098715a, 0x1fc1641541e81b81681381201009161, 0x3143501d81d0168138120100078060050048018d171, 0x35c0841b81381201181000400309174, 0x1fc16c12411c044178078070050030a185, 0x35c0841b81381201181000400309187, 0x13412c10c044168160078070818f, 0x1641241780780700506193, 0x4041ec1e41641a0198168128110108100070010d195, 0x6c0341d819018811010071b9, 0x16c14c12c01413007003071bf, 0x1fc17416c11c0441e019817816013812812010810007801101c1, 0x11c01400c07807005004803001891c9, 0x37435415c14c27807807005004891cc, 0x1fc19c16c12c0141c8160130120118078070030d1d9, 0xec1c819808041da, 0x35c34c3043601e01c81a019881dd, 0x16c11c1d819001051e0, 0xe40b419018808051ea, 0x35c19417416c11c0441b01a0178160120100078050030f1ec, 0x3141c01a818817817016815013012007807006004003002001911ed, 0x3143681e81a016812010007804091f5, 0x3141641d81c019018817816813812812007807006004804003002001931fe, 0x1fc1040441d81c01b0198160148120118078070030010f204, 0x17c10403400c1c81a0198168128108070b217, 0x5404c00c1b81900780700108219, 0x1fc1f41d419c16411c178168150120078070050048030f21c, 0x1fc0ac1601301201180807225, 0x340141381301281100b80a8822b, 0x1fc0141d81c0188168160120118078070030c23d, 0x540441e01c81c01b01a0198178168150108098d247, 0x37c3581b01a0198010008724f, 0x1acc05402c0304250, 0xc1b81a8190160150130120118030020010c255, 0x364334190188070030625f, 0x35c0841c81a81381201181000c80a8050040030008e260, 0x540141e01c0198060626c, 0x1681601381201181000a00708275, 0x1fc0341e01a0198160158110108100078070010d27d, 0x1cc12404c0341d01b01a01981601481381281101000b80790281, 0x3641fc1ac378178160158110078070a2ab, 0x36031816014812011807804000892b3, 0x31437017817013007807003082c1, 0x4c04413813012003062e0, 0x12c06405415007052e9, 0x12c06400c07807001062ed, 0xc41681381281201101000b80a892ee, 0x3640e407807005003001000882ef, 0x4401416816012007062f6, 0x31c30c0540141d01c8190170158150148130110078070f301, 0x141401301201180300187306, 0x1fc0543601c01b01a01601501401281201000780700380300111307, 0x3581d81d0160140128078070050030010b309, 0x540141d01c81901501481100c8930e, 0x4041e41b01a0138128120110100050030b31d, 0x35431c1b81a81905325, 0x1c81a81981481281180c87337, 0x17e405402c0780700300087343, 0x27c1fc1b41ac17c1140340148344, 0x1b1c0fdb203351, 0x4c0441681601200786353, 0x35c0cc0ac1c81a81481287354, 0x344358078070050040030010008935c, 0x1ec16415c1e01b01a0198168128110108100c363, 0x13c10c09404c0341d01b01a0198150148128118100e3f5, 0xcc04c0341b81b01a06401, 0x35c10c0cc09c1601481187460, 0x4041e40340141d81c01b01a01981601481381281181101010491, 0xbc1601481280a85499, 0x1aec05403c034005b18070068018008a511, 0x4041f01d8158070551a]
private def patchWords9 : List Nat := patchWords9_0
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x1780780703000, 0x1a0160078070401b, 0x1fc1f41d419c1641a0140120118100a01e, 0x16c1641a01200780700500408021, 0x1e41d41601281180780700108022, 0x1641780780704024, 0x1441601201180780706026, 0x1e0168160138120118078070010008a03b, 0x16415c1b81a01205040, 0x1a41240780704042, 0xc1601481201180600187043, 0x16c15c1e81b81a81601000a88045, 0x1e412c1601481180780700108048, 0x1a40a41f01b8168138120118100078070010008d04a, 0x1fc15c03c1e81e0138120110108100070b04c, 0x1601481280780705050, 0x1641040341d01b81a01881701581401281201181080780700500412055, 0x1641d81d01901881581087058, 0x17c03400c1e81b81a81901881701301281181080a8e05a, 0x1fc1e41d41a400c0700107067, 0x1e81e01681600700686068, 0x1dc1cc278078070068060050048040a06c, 0x3701b81a0170158138120078070060048018010d06f, 0x1a417c11c0704077, 0x16c11c0141e81e01d01a01981481281100b8078050008f083, 0x3143581d81d01c0188168160138120078070040010e085, 0x540441701601201180780700109089, 0x35c10c168160128120118708e, 0x1fc1bc12c03c1e01a01201000c80a8078070008d08f, 0x1fc1a4010008000509e, 0xac05402c1e81d01a060a1, 0x1640344081a0188158140128120118078070050040e0aa, 0x1fc1bc1a403c1e81e01701381301201181000c8008e0b8, 0x1e41bc014160120118100078070008a0b9, 0x3c1e01a01981681381281201101000a8008c0bd, 0x6c01411807807050be, 0x3443381b81a81a0170158138128120070b0c7, 0x1f41d417c14012810804000080cc, 0x341e81d018805000860ce, 0x1641d01b81a012010060d0, 0x27c1ac17c01c01400c1a0128120118070b0d1, 0x1cc1642781d0158078070068060050048040c0d2, 0x1fc1a41e816812810860d6, 0x1cc1bc04000840d7, 0x8c00c1e81a016812010000080dc, 0x1fc1d419411c0141e81e01c01a81a015814812811010810005004120df, 0x1fc1a41e81d01c00e808870e1, 0x940340141e81d01b01a019805090e4, 0x440141e81d018815012010006890e5, 0x1640141d01a0148128120110108100078070050d0e6, 0x3c00c17014811807060e7, 0x141e81d01a007805002070eb, 0x5416014012811806004070ec, 0x1441e81b81a81201181000b808090f1, 0x10402401c01400c1a8188118078070050040c0f4, 0x1fc1a41e81401201181000888102, 0x141e81c81a81a0190168120100068a10b, 0x1fc06c034168150138120100078070060040018d10f, 0x1e81d01a00d00a05110, 0x441d81d01901880086118, 0x8c03c02400c1681381201008123, 0x1e81c81a81681481280a87125, 0x1e81e01b81a00e80a0613f, 0x3580780700500400300100088155, 0x440141e81d01a05161, 0x1e81b81a81601481181000a88179, 0x1e81b81a00b80a0518c, 0xac1a012010041c8, 0xc40941e81d01a051ec]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 80 768 tree10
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
  checkChunk 12 4095 80 430 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 28914433 0 ps20 [(11, false), (27, true)] 2069 c20_n12_28input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c20_n12_28

private theorem c20_n12_28 (h0 : CheckpointCase_c20_n12_28.chunkGoal0) (h1 : CheckpointCase_c20_n12_28.chunkGoal1) (h2 : CheckpointCase_c20_n12_28.chunkGoal2) (h3 : CheckpointCase_c20_n12_28.chunkGoal3) (h4 : CheckpointCase_c20_n12_28.chunkGoal4) (h5 : CheckpointCase_c20_n12_28.chunkGoal5) (h6 : CheckpointCase_c20_n12_28.chunkGoal6) (h7 : CheckpointCase_c20_n12_28.chunkGoal7) (h8 : CheckpointCase_c20_n12_28.chunkGoal8) (h9 : CheckpointCase_c20_n12_28.chunkGoal9) (h10 : CheckpointCase_c20_n12_28.chunkGoal10) (h11 : CheckpointCase_c20_n12_28.chunkGoal11) : ReplayGoal 28914433 0 [(11, false), (27, true)] :=
  recipe_sound (pairPermsOK (ps := ps20) permsOK20) (by decide)
    (fun v => CheckpointCase_c20_n12_28.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := CheckpointCase_c20_n12_28.chunkGoal0 ∧ CheckpointCase_c20_n12_28.chunkGoal1 ∧ CheckpointCase_c20_n12_28.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c20_n12_28.chunkGoal3 ∧ CheckpointCase_c20_n12_28.chunkGoal4 ∧ CheckpointCase_c20_n12_28.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c20_n12_28.chunkGoal6 ∧ CheckpointCase_c20_n12_28.chunkGoal7 ∧ CheckpointCase_c20_n12_28.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c20_n12_28.chunkGoal9 ∧ CheckpointCase_c20_n12_28.chunkGoal10 ∧ CheckpointCase_c20_n12_28.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨c20_n12_28 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
