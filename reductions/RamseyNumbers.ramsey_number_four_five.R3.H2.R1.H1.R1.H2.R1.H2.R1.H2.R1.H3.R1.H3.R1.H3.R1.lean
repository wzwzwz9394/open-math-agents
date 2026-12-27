import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps39 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 2, 1, 3, 4, 6, 5, 7], #[1, 0, 3, 2, 5, 4, 7, 6], #[2, 0, 3, 1, 6, 4, 7, 5], #[1, 3, 0, 2, 5, 7, 4, 6], #[2, 3, 0, 1, 6, 7, 4, 5], #[3, 1, 2, 0, 7, 5, 6, 4], #[3, 2, 1, 0, 7, 6, 5, 4]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK39 : ps39.all (permOK (FixedA 36770304)) = true := by decide +kernel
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

private def c39_fullinput : List Nat := [0x8280100850020501004108200805040104088020411004400a008011401100180208030040206008500201021040200a08040821008024201100240210048040109008800a01001140218004042800808280101030020220104041020808104101100420210084040410808, 0x8a020c0020414004081400810180102100820408104080820810802102080420402084082a000082a00010c2000211400041180008188001029000202a000402c00080380010448002110800405080084110010062002200c0042018008083001050100202220040244008, 0x4110020062004200c00820180100830020501004022200802440108028020105004010a0080a0201021040200a080420110081022010104402100280400450084006010200c02008180414008080841010028202100840404108080121010801202080240400848084005010, 0x108204005040820108100821020024204100240810048100109020800a04001140818004102800820280104030020820104101020820104104100420810084102a000102a00020c2000411400081180010188002029000402a000802c0010038002044800411080080508010, 0x450004046000806200100a400200a800400b000800e0010112002044200401420081044010018802080300408060080a0201004440200488041005008020a010021402014040404208080141010402202020440402088082005010008a020800c04040180801030102801020, 0x80440804088100411020400a040011408100181008030200206040500208021041000a082040210401042080048410200482020090400212081001410002282030008405001080500210060042040208402041080208210200842020108400821080a800080a800103080020, 0x2041100208220200844020108800821100a800100a800203080040450008046001006200200a400400a800800b001000e002011200404420080142010104402001880408030080806010020c02014040400888080091010200a0200414040042808028081008410200282040, 0x83010050102001220404014080082810008502005010401082080050410100882008110400822080801410100182008030400206080500210021042000a08404021080104210004842020048402009080021210100142000228403000880500110050022006004404020880, 0x1042200048440200488020091000212201001440002288030009005001200500240060048040209002041200208240200848020109000821200a800200a8004030800804500100460020052004005400800580100448020110804005080804110100062020200c0402018080, 0x1480200150040016008001c01002240200884040028408020881000310201006040100c0800418100280820011104001220804014100082820008504005010801082100050420100884008110800822100801420100184008030800206100500220021044000a08804021100, 0x104440100288020031001006200040c400a00480042090001412008042400208480009090040092004012400042480200290000452006001400a002800a005000c00a00804140040828004105004010a0040214001042801500080150010061002008a004008c00800c40100, 0x802180080430002086002a002002a00400c2008011401001180200188040029008002a010002c02000380400448080110810005082004110400062080200c10020182000830400501080022210002442008028400105080010a1000a0220021044000a088020111001022200, 0x8028800105100010a2000a0240021048000a090020112001022400104480100290000452004006400200c8000819001400a00084140002828010085000410a00012140080128008025000084a004005400008a800c0030014006001400c00180180100830008106000820c00, 0x148100019020400a04010140800828100085020004a040005408200181020030202006040020c080021810540100184020022804002300800310100052020002c04000380800448100110820005084004110800062100200c2002018400083080050110002222000244400, 0x28008103001020500204110040821008100a010200c02040840408088081009010200a020400c04082040810208102009020420104080820810084102020420401084080110810006102080220404044080408810011102000a2041002408100481008090200412040022408, 0x11042000608420021081004210080842008108400221080014210800442040088404011080202210010442000888400051080006210800242080048404009080101210008242000848400049080005210800142080028408005080800a10080142000828400085083000408, 0x10012401002480010490300021050004205000840600108220021014004204400840280108208021021004200a008400c01080840210088042009008400a010800c0210804042040808404101080120210802042080408402081080210210801042080208402041080108210, 0x402024010404801080904008120401024010204800840900088120800824040104802020900204120008824000504820010901002120100424008084800410900022120001424000184820008902001120100224004044800208900021120000a24100024810004901000920, 0x42180002430000286040008c04001180400230040046004008c0004118000423018000902800120280024030004811000900a00120220024014004810400901080120050024006004804200900440120048024005004800600904020120204024020804800900904010120, 0x8040180408030041006001200c08020180804030020806002100c08010180802030020406001080c00110180006030200206010040c00808180081030002206000140c08004180400830040106002020c00104180008830000506000060c08002180800430040086000410c0, 0x1109000061200802240020448010049000029202000a40200148002029000025200002a404000c804001900400320000864030000c05000180500030060006022000c01400180440030028006020800c021001800a003000c006008400c0088018009003000a006000c00c0, 0x22006000600c00120180402030010406010040c01008180021030040106000420c02002180040430000286010008c001011800082300000c6010004c01000980000530080016008002c002005800a0048041009000a0120042024000c0480402090008412020042402008480, 0x4048032029006440600c802c0194804032840806502100c811201900a4032480406430080c84810192022032024406420180c80130190601032082206402440c81048190109032003206408140c804281904030320206064001c0cb00030050006005000c006001802200300, 0x40305202060a4001c14d800019c800033480006630000ce10001992000330c0006644000cc480019c080033410006521000c862001909400328180064c0800c89100191120032414006405800c80700193010032482006482400c822801900d0032841006448200c8884019, 0x301005248200a4824014822802900d005284100a44820148884029404805202900a4406014802c029480405284080a5021014811202900a405248040a43008148481029202205202440a42018148013029060105208220a40244148104829010905200320a40814148042829, 0x2022092024412420182480130490601092082212402442481048490109092003212408142480428490403092000e126c00014d2000298c0005324000a6180014c880029890005341000a52100148620029094005281800a4c080148910029112005241400a40580148070029, 0xc0800934100125210024862004909400928180124c08024891004911200924140124058024807004930100924820124824024822804900d00928410124482024888404940480920290124406024802c04948040928408125021024811204900a409248041243008248481049, 0xc8001134800226300044e10008992001130c00226440044c480089c0801134100225210044981008911201126020224904044a1040891208112900822502104484810890209112040a224001c44d800049c8000934800126300024e10004992000930c00126440024c480049, 0x11202124140424038084980810924102124120425082084890410911082128090424052084880c10900582129008425081084a04210902242120148424900884848110920222120244424201884801310904112120412424042484800c9090205212010a424001c84d800089, 0x40484120290824406104802c2094804412840882502110492012090c024121204824808904840320902094120212824006504d800109c8002134800426300084e10010992002130c00426440084c480109c0802134100425210084862010909402128180424c080848910109, 0x205062010a0c4100c18808183100070636000827200104d2002098c004138400826480104c30020991004131200827020104d04020948404121880824250104a060209302041224408244481049050209016041260208249041049048209045041284108244821048884209, 0x16006201c00c4c040189208031209006208a00c4034018a104031120806222100c501201880a4031101806200b00c5201018a102031408406204480c402901892010310c0206212040c480881880910310806062004c0c41804188208831009106204120c4042418800c831, 0x9020a24044144048828840305100260a20c02144104428804885102090a20212144006428810285100850a20806144040c288003851b00006348000c6300018c900031860006322000c6240018d040031484006218800c4250018a060031302006224400c44480189050031, 0x89000a38100146820028a4200510c400a21280145030028981005112200a2224014482802880b005100e00a26020144904028904805104500a201a0145082028890405111080a28090144052028880c05100580a29008145081028a04205102240a201481449008288601051, 0x8c001232400246440048c48009148401228180244c08048920809120901228410244482048888409140481220290244016048a4020910902122004c24402444881048910109122003224402144882018910103122000e246c00028e400051a4000a31800146480028c880051, 0x45022201a0445082088888411140482220290444016088a4021114204222810844408908880521112402222180444424088890111110122222100c44400988883009110411222012244408248880849110019222040a44402148882019110103222000e446c00048d200091, 0x4084822044904402920892014110c028221205044808a088091411002682208230440246088104c1100198220807046c00088d2001118c002230c00446440088c480111a080222908044431008884a011140c02226040444488088905011100e022260204449040889048111, 0xb0008239001046900208c600411c2008232401046440208c480411c0808234101045210208862041109408228181044c08208891041111208224141044058208807041130108224821044824208822841100d08228411044482208a02441101488222031044016208a402411, 0x4500c201a0185082030890406111080c28090184052030880c06100580c29008185081030a04206102240c20148184900830860106109020c24044184048830840306100260c20c02184104430804886102090c20212184006430810286100850c20806184040c308003861, 0x3010142482028482405088840a140481422030284016050a0420a12402142404428404885084030a100261420122284082450800c8a102051420806284001c50a4200610c400c21280185030030981006112200c2224018482803080b006100e00c260201849040309048061, 0x1208442221088501211080a4221101844200b0885201110a04222102244420148884900910860122109024424044884048910840322100264420c028841045108048a21020944202128840065108102a2100854420806884040d108003a2148401421280284c0805088900a1, 0x24028421805084240a1090114210122842100d084009a108300c21041184201230840826108084c210019842040b0840216108201c210103842000f086c00110c60022148404421880884250110981022112204422240884828110980822124104424120884034110a104221, 0x72836001086900210c60042192008430c01086440210c480421a0808421881084250210a060421302084224410844482109050421016084260210849042109048421045084201a1084442210a02442101488422031084016210a402421420484281090840892108052421, 0x40c028260405044480a080b014100e028260205049040a09048141045028201a05050120a080a4141005828290085050810a0a04214100a428218045042408a090111410122282100c5040098a08208941009128204125040424a0800c9410205282010a504100ca08081941, 0x45048201a0905082120890424140484820290904016120a4022414204482044890402912092012410c024824044904048920840324100264820c029041045208104a410019482010a904100d208081a41000748360005069000a0c600141890028290805043100a084a0141, 0x30108824821104824220806844112088828091104052220880c44142048820449104240a2090114410122882100d104009a20800cc4101038836000906240120a4202410c40482128090503012098102411220482224090482812080b024100e048260209049041209048241, 0x122a02100d4041806808208d010109a020033404100e808081d01016050200b0a04042540800ca81000750208226040064c0d800441c8008834801106300220e10044192008830c01106440220c480441a080882908110431022084a044140c088260411040582208070441, 0x1107200120e400141c80018394840c02188180425030098106010160c026021804904300822860100d0c02241180501230080a46011018c0200b1804900b008201e010103c02000f807200280e1005014840a02188140425028080b050100d0a0280914052012808481501, 0x202007220400e408801c809003900a007200c00e480401c8808039041007201200e401401ca004039100807204100e404201c8024039001807280080e420101c8102039008407200480e480081c8401039040207202040e400881c8003039040107204020e404041c8040839, 0x4010b2040216404042c804085900110b2001216400142c8001859c00007340000e640001c9800039880007290000e610001c92000390c0007304000e508001c8900039060007302000e444001c8480039808007281000e482001ca020039084007208800e405001c8060039, 0x40400b2108016411002c80a005900c00b2404016440802c811005901200b2014016401802c900805910100b2082016402402c802805940080b2201016408202c808405900480b2003016500102c840205902040b2004816480082c840105904020b2020416400882c8003059, 0x140132404026440804c81100991010132801026440204c80840994004132004826480084c80030990009132000a26700002cd00005990000b2600016620002ca40005984000b2480016430002cc10005942000b2240016418002cc08005911000b3010016502002c9040059, 0x18232800846420108c81021190024232400446420088c82011190102232004446400188c82009190101232010246400448c80049190005232000646700004cd0000999000132600026620004ca4000998400132480026430004ca1000991200133020026602004ca020099, 0x30d3800046680008cc8001193000233100046520008cc2001192400232180046608008ca1001198100233010046482008ca0201190440232028046403008c90101191020232044046404808c80501190060232402046440408c8208119009023200a046500208c8804119, 0x10200d204401a4048034805006900600d220201a4104034804806900500d280101a4402034810406901080d200901a4006034a00206908040d204081a4021034801206920020d210041a4100834808106900220d2000c1a4100434808086900810d200221a40024348002869, 0x44015202802a480805488100a9022015201402a440205481020a9002415240042a420085482010a90022152000c2a410045480048a9000515200062a4c00034a40006924000d218001a5080034830006911000d281001a5010034842006904400d202801a40300349010069, 0x6045240208a44041148208229009045280108a44021148104229010845200308a50011148402229020445200488a48009148011229000645202028a40205148008a290009452000a8a4000d14c8000a9300015290002a490005486000a912001520c002a4440054a0200a9, 0x400829202105240120a4a002149080429200485248008a48201149040129202025240204a480089490009292000a5264001149800229480045308008a4300114c100229420045224008a4440114a040229404045208808a40501149010229102045204408a40481148050229, 0x2449210049240409248011249040149204029240405248004a49c00029340005264000a49800149880029290005261000a492001490c0029284005241800a4c080149090029301005250200a4a020149044029240405244080a48110149012029201405240180a49008149, 0x30004931000925200124c200249240049284009260401248880249808049241009250101248220249014049240409244081248110249012049201409240181249008249101049208209240241248028249400849220109240821248084249004849280089242011248102249, 0x10080e204101c4042038802407100180e210081c4021038801207120020e210041c4100838808107100220e2000c1c4100438810087101010e201021c4004438800487100050e200061c7000144a10028901205120030a240420c4808118900053138000926800124c800249, 0x20816200902c400605880120b1040216200442c410045880808b1008116200222c400245880028b1000316260001c4440038848007140400e210801c411003880a007100c00e240401c4408038811007101200e201401c4018038900807110100e208201c40240388028071, 0x1886280090c42012188042431002486240050c4200a188011431000686208030c40406188040c31001186200130c40016188001c31300016248002c418005888800b1084016208802c405005890100b1102016201402c401805890080b1101016208202c401405888040b1, 0xc00086340010c64002189800431880086290010c610021892004310c0086302010c44402188480431208086280810c42102188220431014086240410c44082188110431012086201410c40182189008431101086208210c40242188028431100886204110c40422188024431, 0x1018a200231440016288001c5108402a202805440300a8901015110202a204405440180a8900815110102a208205440240a8802815110082a200905440060a8840215100242a210045441008a8808115100222a2000c5441004a8804095100112a200125440014a88001951, 0x204a2200234444020c88011191c0008a31001146100228860045181008a30101145010228842045104408a20281144030228901045110208a20241144018228900845110108a20821144014228880445101088a20031145001228801245120028a21005144040a288200c51, 0x10204c20440984048130805026120104c22020984402130810426101084c20090984021130900126100224c2000c9841005308080a6100814c200229840025308002a6100034c2410144501028884205110140a22018144480428880485110050a220411444012288800c511, 0x1010c4204118840027108001e2120105420030a84240230a02046101408c24041184408230809046100608c24021184014230802446140048c21009184081230801246108028c20205184008a30800346104018c202031840206308008c6100098c2000b184000e309200261, 0x1000f201001e401003c801007900100f200101e400103c800107900010f2808190421032082206410140c8200c190440432080286410048c82003190400272082205410060a8280115050012a080125410802a82480188418031080a06212020c4204418840183109008621, 0x1002b201005640100ac801015900102b200105640010ac800115900012b300002e500005c90000b9100017210002e410005c81000b9010017201002e401005c80100b9001017200102e400105c80010b9000117300001e500003c900007910000f210001e410003c8100079, 0x2004d202009a4020134802026900204d200209a4002134800226900024d200029a60000cca000199200033220006642000cc8200199020033202006640100cc8010199001033200106640010cc8001199000133300005650000ac900015910002b210005641000ac8100159, 0x10008e210011c4100238810047101008e201011c4010238801047100108e200111c4001238800147100018e28000aa480015488002a908005520800aa404015480402a900405520040aa400415480042a900045520004aa4000554a00026920004d220009a42001348200269, 0xe7eb017f3ce02fe67c05a0006612000cc2200198420033082006610200cc2020198402033080206610020cc2002198400233080026610002cc200039848002a888005510800aa208015440402a880405510040aa200415440042a880045510004aa200055440006a89000471, 0x208028001005010100a01020140004028080005008000a000001400180180428030005006020800c02100180020030103006010600c000c0180810030082006000400c04040180408030001006020000c020001800000337fb005eff480bfdd5017bbea02e7fd405eeee80b, 0x7800200d010301a0106034000c06808100d008201a0004034020406800080d010001a0100034000006800200900830120006024040804808080900810120100024000c038081007000200e020201c0004038040007000000e0008014040c028041805000300a0204014, 0x2200980040130107026010e04c04180980430130006026020a04c02140980820130084026000804c040c0980418130102026010404c00080980808130081026020004c0200098000013000401e020603c020c07800180f010201e000403c040407804080f000101e010003c, 0x180a8082815008502a020805402100a8002015010302a0106054000c0a8081015008202a000405404040a8040815000102a020005402000a8000015000e026021a04c0234098086013008c026001804c042c098045813010a026011404c04240980448130009026021004c, 0x20c0b8001817010202e010405c00080b8080817008102e000205c04000b8040017000002e001e05402380a8007015010d02a011a05400340a8086015008c02a0018054042c0a8045815010a02a011405404240a8044815010802a0110054041c0a8043815010602a010c054, 0x2040c80400190000032002405c04440b8008817009002e002005c043c0b8047817010e02e021a05c02340b8046017010b02e011605c02280b8044817010802e011005c00200b8083817008702e000e05c02180b8003017010502e010a05c00140b8082017008402e020605c, 0x4400c8008019010f032011e06404380c8046819010c0320018064042c0c8045819010a032011406404240c80448190088032020e064021c0c80038190106032010c06400180c80828190085032000a06404100c804201900040320106064000c0c808101900820320202064, 0x300d808581b008b036021406c02280d808481b0089036021006c02200d808381b0087036020c06c02180d808281b0085036000a06c04100d804201b0004036020606c020c0d800181b0102036010406c00080d808081b0081036000206c04000d804001b00000360022064, 0x4080e804101d000203a020207402040e800081d010003a010007400000e800c81b0118036003006c045c0d804b01b0115036012a06c02500d804981b0112036022206c00440d804801b008f036001e06c04380d804701b000e036021a06c02340d800681b010c036011806c, 0x40f804001f000f03a011c07400380e808681d008d03a001a07404300e804601d000c03a0216074022c0e808501d008a03a021207402240e808401d008803a020e074021c0e808301d008603a020a07402140e800281d010403a010807400100e808181d008303a0006074, 0x1207c04200f808381f000703e010c07c02140f800281f010403e010807c00100f808181f008303e000607c04080f804101f000203e010207c]


namespace CheckpointCase_c39_full
private def coreWords_0 : List Nat := [0x5c02c0043, 0x7402c0043, 0x7c02c0043, 0x640340043, 0x6c0340043, 0x7c0340043, 0x6405c0043, 0x6c05c0043, 0x740640043, 0x7406c0043, 0x3c01c00c3, 0x7c01c00c3, 0x4c02400c3, 0x7402400c3, 0x7c02400c3, 0x4c03400c3, 0x6403400c3, 0x4c03c00c3, 0x6403c00c3, 0x7406400c3, 0x5401c0143, 0x6c01c0143, 0x7c01c0143, 0x440240143, 0x7c0240143, 0x640340143, 0x6c0340143, 0x540440143, 0x6c0440143, 0x640540143, 0x5402c01c3, 0x5c02c01c3, 0x5403c01c3, 0x5c03c01c3, 0x6c05c01c3, 0x5c02c0243, 0x7402c0243, 0x7c02c0243, 0x4c0440243, 0x740440243, 0x5c04c0243, 0x7405402c3, 0x6c04c0343, 0x4c04403c3, 0x5404403c3, 0x5c04c03c3, 0x6405403c3, 0x6405c03c3, 0x6c04c0443, 0x740540443, 0x7406c0443, 0x6c05c04c3, 0x740640543, 0xdc0ac0843, 0xf40ac0843, 0xfc0ac0843, 0xe40b40843, 0xec0b40843, 0xfc0b40843, 0xe40dc0843, 0xec0dc0843, 0xf40e40843, 0xf40ec0843, 0xbc09c08c3, 0xfc09c08c3, 0xcc0a408c3, 0xf40a408c3, 0xfc0a408c3, 0xcc0b408c3, 0xe40b408c3, 0xfc0b408c3, 0xcc0bc08c3, 0xe40bc08c3, 0xf40e408c3, 0xd409c0943, 0xec09c0943, 0xfc09c0943, 0xc40a40943, 0xfc0a40943, 0xe40b40943, 0xec0b40943, 0xfc0b40943, 0xd40c40943, 0xec0c40943, 0xe40d40943, 0xd40ac09c3, 0xdc0ac09c3, 0xfc0ac09c3, 0xd40bc09c3, 0xdc0bc09c3, 0xec0dc09c3, 0xdc0ac0a43, 0xf40ac0a43, 0xfc0ac0a43, 0xcc0c40a43, 0xf40c40a43, 0xdc0cc0a43, 0xf40d40ac3, 0xec0cc0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xdc0cc0bc3, 0xe40d40bc3, 0xe40dc0bc3, 0xec0cc0c43, 0xf40d40c43, 0xf40ec0c43, 0xec0dc0cc3, 0xf40e40d43, 0x17412c1043, 0x17c12c1043, 0x1641341043, 0x16c1341043, 0x17c1341043, 0x16415c1043, 0x16c15c1043, 0x1741641043, 0x17416c1043, 0x13c11c10c3, 0x17c11c10c3]
private def coreWords_1 : List Nat := [0x14c12410c3, 0x17412410c3, 0x17c12410c3, 0x14c13410c3, 0x16413410c3, 0x17c13410c3, 0x14c13c10c3, 0x16413c10c3, 0x17416410c3, 0x15411c1143, 0x16c11c1143, 0x17c11c1143, 0x1441241143, 0x17c1241143, 0x1641341143, 0x16c1341143, 0x17c1341143, 0x1541441143, 0x16c1441143, 0x1641541143, 0x15412c11c3, 0x15c12c11c3, 0x17c12c11c3, 0x15413c11c3, 0x15c13c11c3, 0x16c15c11c3, 0x17412c1243, 0x17c12c1243, 0x14c1441243, 0x1741441243, 0x15c14c1243, 0x17415412c3, 0x16c14c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x16415413c3, 0x16415c13c3, 0x16c14c1443, 0x1741541443, 0x17416c1443, 0x16c15c14c3, 0x1741641543, 0x1dc1ac1843, 0x1f41ac1843, 0x1fc1ac1843, 0x1e41b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1e41dc1843, 0x1ec1dc1843, 0x1f41e41843, 0x1f41ec1843, 0x1bc19c18c3, 0x1fc19c18c3, 0x1cc1a418c3, 0x1f41a418c3, 0x1fc1a418c3, 0x1cc1b418c3, 0x1e41b418c3, 0x1fc1b418c3, 0x1cc1bc18c3, 0x1e41bc18c3, 0x1f41e418c3, 0x1d419c1943, 0x1ec19c1943, 0x1fc19c1943, 0x1c41a41943, 0x1fc1a41943, 0x1e41b41943, 0x1ec1b41943, 0x1fc1b41943, 0x1d41c41943, 0x1ec1c41943, 0x1e41d41943, 0x1d41ac19c3, 0x1dc1ac19c3, 0x1fc1ac19c3, 0x1d41bc19c3, 0x1dc1bc19c3, 0x1ec1dc19c3, 0x1dc1ac1a43, 0x1f41ac1a43, 0x1fc1ac1a43, 0x1cc1c41a43, 0x1f41c41a43, 0x1dc1cc1a43, 0x1f41d41ac3, 0x1ec1cc1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41bc3, 0x1e41dc1bc3, 0x1ec1cc1c43, 0x1f41d41c43, 0x1f41ec1c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x25c22c2043, 0x27422c2043, 0x27c22c2043, 0x2642342043, 0x26c2342043, 0x27c2342043, 0x26425c2043, 0x26c25c2043, 0x2742642043, 0x27426c2043, 0x23c21c20c3, 0x27c21c20c3, 0x24c22420c3, 0x27422420c3, 0x27c22420c3, 0x24c23420c3, 0x26423420c3, 0x27c23420c3, 0x24c23c20c3, 0x26423c20c3, 0x27426420c3]
private def coreWords_2 : List Nat := [0x25421c2143, 0x26c21c2143, 0x27c21c2143, 0x27c2242143, 0x2642342143, 0x26c2342143, 0x27c2342143, 0x2542442143, 0x26c2442143, 0x2642542143, 0x25422c21c3, 0x25c22c21c3, 0x27c22c21c3, 0x25423c21c3, 0x26c25c21c3, 0x25c22c2243, 0x27422c2243, 0x27c22c2243, 0x24c2442243, 0x2742442243, 0x25c24c2243, 0x27425422c3, 0x26c24c2343, 0x25424423c3, 0x25c24c23c3, 0x26425423c3, 0x26c24c2443, 0x2742542443, 0x27426c2443, 0x26c25c24c3, 0x2742642543, 0x2dc2ac2843, 0x2f42ac2843, 0x2fc2ac2843, 0x2e42b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2e42dc2843, 0x2ec2dc2843, 0x2f42e42843, 0x2f42ec2843, 0x2bc29c28c3, 0x2fc29c28c3, 0x2cc2a428c3, 0x2f42a428c3, 0x2fc2a428c3, 0x2cc2b428c3, 0x2e42b428c3, 0x2fc2b428c3, 0x2cc2bc28c3, 0x2e42bc28c3, 0x2f42e428c3, 0x2d429c2943, 0x2ec29c2943, 0x2fc29c2943, 0x2fc2a42943, 0x2e42b42943, 0x2ec2b42943, 0x2fc2b42943, 0x2d42c42943, 0x2ec2c42943, 0x2e42d42943, 0x2d42ac29c3, 0x2dc2ac29c3, 0x2fc2ac29c3, 0x2d42bc29c3, 0x2dc2bc29c3, 0x2ec2dc29c3, 0x2dc2ac2a43, 0x2f42ac2a43, 0x2fc2ac2a43, 0x2cc2c42a43, 0x2f42c42a43, 0x2dc2cc2a43, 0x2f42d42ac3, 0x2ec2cc2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42bc3, 0x2e42dc2bc3, 0x2ec2cc2c43, 0x2f42d42c43, 0x2f42ec2c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x35c32c3043, 0x37432c3043, 0x37c32c3043, 0x3643343043, 0x36c3343043, 0x37c3343043, 0x36435c3043, 0x36c35c3043, 0x3743643043, 0x37436c3043, 0x33c31c30c3, 0x37c31c30c3, 0x34c32430c3, 0x37432430c3, 0x37c32430c3, 0x34c33430c3, 0x36433430c3, 0x37c33430c3, 0x34c33c30c3, 0x36433c30c3, 0x37436430c3, 0x35431c3143, 0x36c31c3143, 0x37c31c3143, 0x37c3243143, 0x3643343143, 0x36c3343143, 0x37c3343143, 0x3543443143, 0x36c3443143, 0x3643543143, 0x35432c31c3, 0x35c32c31c3, 0x37c32c31c3]
private def coreWords_3 : List Nat := [0x35433c31c3, 0x35c33c31c3, 0x36c35c31c3, 0x35c32c3243, 0x37432c3243, 0x37c32c3243, 0x34c3443243, 0x3743443243, 0x35c34c3243, 0x37435432c3, 0x36c34c3343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x36435433c3, 0x36435c33c3, 0x36c34c3443, 0x3743543443, 0x37436c3443, 0x36c35c34c3, 0x3743643543, 0x3dc3ac3843, 0x3f43ac3843, 0x3fc3ac3843, 0x3e43b43843, 0x3ec3b43843, 0x3fc3b43843, 0x3e43dc3843, 0x3ec3dc3843, 0x3f43e43843, 0x3f43ec3843, 0x3bc39c38c3, 0x3fc39c38c3, 0x3cc3a438c3, 0x3f43a438c3, 0x3fc3a438c3, 0x3cc3b438c3, 0x3e43b438c3, 0x3fc3b438c3, 0x3cc3bc38c3, 0x3e43bc38c3, 0x3f43e438c3, 0x3d439c3943, 0x3ec39c3943, 0x3fc39c3943, 0x3c43a43943, 0x3fc3a43943, 0x3e43b43943, 0x3ec3b43943, 0x3fc3b43943, 0x3d43c43943, 0x3ec3c43943, 0x3e43d43943, 0x3d43ac39c3, 0x3dc3ac39c3, 0x3fc3ac39c3, 0x3d43bc39c3, 0x3dc3bc39c3, 0x3ec3dc39c3, 0x3dc3ac3a43, 0x3f43ac3a43, 0x3fc3ac3a43, 0x3cc3c43a43, 0x3f43c43a43, 0x3dc3cc3a43, 0x3f43d43ac3, 0x3ec3cc3b43, 0x3cc3c43bc3, 0x3d43c43bc3, 0x3e43d43bc3, 0x3e43dc3bc3, 0x3ec3cc3c43, 0x3f43d43c43, 0x3f43ec3c43, 0x3ec3dc3cc3, 0x3ac38402c0044, 0x3b43840340044, 0x3dc38405c0044, 0x3e43840640044, 0x3ec38406c0044, 0x39c38c01c00c4, 0x3a438c02400c4, 0x3b438c03400c4, 0x3bc38c03c00c4, 0x3cc38c04c00c4, 0x3e438c06400c4, 0x39c39401c0144, 0x3a43940240144, 0x3b43940340144, 0x3c43940440144, 0x3d43940540144, 0x3e43940640144, 0x3ec39406c0144, 0x3ac39c02c01c4, 0x3bc39c03c01c4, 0x3d439c05401c4, 0x3dc39c05c01c4, 0x3ec39c06c01c4, 0x3ac3a402c0244, 0x3c43a40440244, 0x3cc3a404c0244, 0x3dc3a405c0244, 0x3d43ac05402c4, 0x3dc3ac05c02c4, 0x3f43ac07402c4, 0x3cc3b404c0344, 0x3e43b40640344, 0x3ec3b406c0344, 0x3c43bc04403c4, 0x3cc3bc04c03c4, 0x3d43bc05403c4, 0x3dc3bc05c03c4, 0x3e43bc06403c4, 0x3cc3c404c0444, 0x3d43c40540444, 0x3ec3c406c0444, 0x3ec3cc06c04c4, 0x3e43d40640544, 0x3e43dc06405c4, 0x3ec3dc06c05c4]
private def coreWords_4 : List Nat := [0x3f43ec07406c4, 0x32c3040ac0844, 0x3343040b40844, 0x35c3040dc0844, 0x3643040e40844, 0x36c3040ec0844, 0x3743040f40844, 0x37c3040fc0844, 0x31c30c09c08c4, 0x32430c0a408c4, 0x33430c0b408c4, 0x33c30c0bc08c4, 0x34c30c0cc08c4, 0x36430c0e408c4, 0x37430c0f408c4, 0x37c30c0fc08c4, 0x31c31409c0944, 0x3243140a40944, 0x3343140b40944, 0x3443140c40944, 0x3543140d40944, 0x3643140e40944, 0x36c3140ec0944, 0x37c3140fc0944, 0x32c31c0ac09c4, 0x33c31c0bc09c4, 0x35431c0d409c4, 0x35c31c0dc09c4, 0x36c31c0ec09c4, 0x37c31c0fc09c4, 0x32c3240ac0a44, 0x3443240c40a44, 0x34c3240cc0a44, 0x35c3240dc0a44, 0x3743240f40a44, 0x37c3240fc0a44, 0x35432c0d40ac4, 0x35c32c0dc0ac4, 0x37432c0f40ac4, 0x37c32c0fc0ac4, 0x34c3340cc0b44, 0x3643340e40b44, 0x36c3340ec0b44, 0x37c3340fc0b44, 0x34433c0c40bc4, 0x34c33c0cc0bc4, 0x35433c0d40bc4, 0x35c33c0dc0bc4, 0x36433c0e40bc4, 0x34c3440cc0c44, 0x3543440d40c44, 0x36c3440ec0c44, 0x3743440f40c44, 0x35c34c0dc0cc4, 0x36c34c0ec0cc4, 0x3643540e40d44, 0x3743540f40d44, 0x36435c0e40dc4, 0x36c35c0ec0dc4, 0x3743640f40e44, 0x37436c0f40ec4, 0x2b42841341044, 0x2dc28415c1044, 0x2e42841641044, 0x2ec28416c1044, 0x2f42841741044, 0x2fc28417c1044, 0x29c28c11c10c4, 0x2b428c13410c4, 0x2bc28c13c10c4, 0x2cc28c14c10c4, 0x2e428c16410c4, 0x2f428c17410c4, 0x2fc28c17c10c4, 0x29c29411c1144, 0x2a42941241144, 0x2b42941341144, 0x2c42941441144, 0x2d42941541144, 0x2e42941641144, 0x2ec29416c1144, 0x2fc29417c1144, 0x2ac29c12c11c4, 0x2bc29c13c11c4, 0x2d429c15411c4, 0x2dc29c15c11c4, 0x2ec29c16c11c4, 0x2fc29c17c11c4, 0x2c42a41441244, 0x2cc2a414c1244, 0x2dc2a415c1244, 0x2f42a41741244, 0x2fc2a417c1244, 0x2d42ac15412c4, 0x2dc2ac15c12c4, 0x2f42ac17412c4, 0x2fc2ac17c12c4, 0x2cc2b414c1344, 0x2e42b41641344, 0x2ec2b416c1344, 0x2fc2b417c1344, 0x2c42bc14413c4, 0x2cc2bc14c13c4, 0x2d42bc15413c4, 0x2dc2bc15c13c4, 0x2e42bc16413c4, 0x2cc2c414c1444, 0x2d42c41541444, 0x2ec2c416c1444, 0x2f42c41741444, 0x2dc2cc15c14c4, 0x2ec2cc16c14c4, 0x2e42d41641544, 0x2f42d41741544, 0x2e42dc16415c4, 0x2ec2dc16c15c4, 0x2f42e41741644, 0x2f42ec17416c4, 0x22c2041ac1844, 0x2342041b41844]
private def coreWords_5 : List Nat := [0x25c2041dc1844, 0x2642041e41844, 0x26c2041ec1844, 0x2742041f41844, 0x27c2041fc1844, 0x21c20c19c18c4, 0x22420c1a418c4, 0x23420c1b418c4, 0x23c20c1bc18c4, 0x26420c1e418c4, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x21c21419c1944, 0x2242141a41944, 0x2342141b41944, 0x2442141c41944, 0x2542141d41944, 0x2642141e41944, 0x26c2141ec1944, 0x27c2141fc1944, 0x22c21c1ac19c4, 0x23c21c1bc19c4, 0x25421c1d419c4, 0x25c21c1dc19c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x22c2241ac1a44, 0x2442241c41a44, 0x24c2241cc1a44, 0x25c2241dc1a44, 0x2742241f41a44, 0x27c2241fc1a44, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x27422c1f41ac4, 0x27c22c1fc1ac4, 0x24c2341cc1b44, 0x2642341e41b44, 0x26c2341ec1b44, 0x27c2341fc1b44, 0x24423c1c41bc4, 0x24c23c1cc1bc4, 0x25423c1d41bc4, 0x25c23c1dc1bc4, 0x26423c1e41bc4, 0x24c2441cc1c44, 0x2542441d41c44, 0x26c2441ec1c44, 0x2742441f41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26425c1e41dc4, 0x26c25c1ec1dc4, 0x2742641f41e44, 0x27426c1f41ec4, 0x3ac38422c2044, 0x3ec38426c2044, 0x3f43842742044, 0x3fc38427c2044, 0x39c38c21c20c4, 0x3a438c22420c4, 0x3cc38c24c20c4, 0x3f438c27420c4, 0x3fc38c27c20c4, 0x3a43942242144, 0x3e43942642144, 0x3d439c25421c4, 0x3ec39c26c21c4, 0x3ac3a422c2244, 0x3c43a42442244, 0x3f43a42742244, 0x3fc3a427c2244, 0x3d43ac25422c4, 0x3f43ac27422c4, 0x3c43bc24423c4, 0x3e43bc26423c4, 0x3d43c42542444, 0x3f43c42742444, 0x3e43d42642544, 0x35c3042dc2844, 0x3743042f42844, 0x37c3042fc2844, 0x31c30c29c28c4, 0x37430c2f428c4, 0x37c30c2fc28c4, 0x31c31429c2944, 0x3443142c42944, 0x3543142d42944, 0x37c3142fc2944, 0x32c31c2ac29c4, 0x35c31c2dc29c4, 0x37c31c2fc29c4, 0x34c3242cc2a44, 0x3743242f42a44, 0x35432c2d42ac4, 0x37432c2f42ac4, 0x37c32c2fc2ac4, 0x3643342e42b44, 0x37c3342fc2b44, 0x35433c2d42bc4, 0x34c3442cc2c44, 0x36c34c2ec2cc4, 0x3743542f42d44, 0x36435c2e42dc4, 0x36c35c2ec2dc4, 0x3743642f42e44, 0x37436c2f42ec4, 0x900880800100080006, 0xc00880800400080006, 0xd00880800500080006, 0xb80900800380100006, 0xc80900800480100006, 0xa00980800200180006, 0xc00980800400180006, 0xc80980800480180006, 0xb80a00800380200006, 0xd00a00800500200006, 0xd00c80800500480006]
private def coreWords_6 : List Nat := [0xa80900880280100086, 0xd80900880580100086, 0xc00a80880400280086, 0xe80a80880680280086, 0xd80c00880580400086, 0xd80d00880580500086, 0xe80d00880680500086, 0xb80a80900380280106, 0xc80a80900480280106, 0xf00b80900700380106, 0xf00c80900700480106, 0xf00d80900700580106, 0xb00a00980300200186, 0xe00a00980600200186, 0xc00b00980400300186, 0xf00b00980700300186, 0xe00c00980600400186, 0xe00c80980600480186, 0xf00c80980700480186, 0xb80b00a00380300206, 0xd00b00a00500300206, 0xe80b80a00680380206, 0xe80d00a00680500206, 0xe80e00a00680600206, 0xb80b00a80380300286, 0xc00b00a80400300286, 0xe80b80a80680380286, 0xe00c00a80600400286, 0xe00c80a80600480286, 0xe80e00a80680600286, 0xf00b80b00700380306, 0xd80c00b00580400306, 0xd80d00b00580500306, 0xf00d80b00700580306, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80d80c00780580406, 0xf80e00c00780600406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80d80d00780580506, 0xf80e80d00780680506, 0xf80f00d80780700586, 0xf80e80e00780680606, 0x1101081000100080006, 0x1401081000400080006, 0x1501081000500080006, 0x1381101000380100006, 0x1481101000480100006, 0x1201181000200180006, 0x1401181000400180006, 0x1481181000480180006, 0x1381201000380200006, 0x1501201000500200006, 0x1501481000500480006, 0x1281101080280100086, 0x1581101080580100086, 0x1401281080400280086, 0x1681281080680280086, 0x1581401080580400086, 0x1581501080580500086, 0x1681501080680500086, 0x1381281100380280106, 0x1481281100480280106, 0x1701381100700380106, 0x1701481100700480106, 0x1701581100700580106, 0x1301201180300200186, 0x1601201180600200186, 0x1401301180400300186, 0x1701301180700300186, 0x1601401180600400186, 0x1601481180600480186, 0x1701481180700480186, 0x1381301200380300206, 0x1501301200500300206, 0x1681381200680380206, 0x1681501200680500206, 0x1681601200680600206, 0x1381301280380300286, 0x1401301280400300286, 0x1681381280680380286, 0x1601401280600400286, 0x1601481280600480286, 0x1681601280680600286, 0x1701381300700380306, 0x1581401300580400306, 0x1581501300580500306, 0x1701581300700580306, 0x1781681380780680386, 0x1781581400780580406, 0x1781601400780600406, 0x1781501480780500486, 0x1781601480780600486, 0x1781581500780580506, 0x1781681500780680506, 0x1781681600780680606, 0x1901881800100080006, 0x1d01881800500080006, 0x1b81901800380100006, 0x1c81901800480100006, 0x1a01981800200180006, 0x1c01981800400180006, 0x1c81981800480180006, 0x1b81a01800380200006, 0x1d01a01800500200006, 0x1d01c81800500480006, 0x1a81901880280100086, 0x1d81901880580100086, 0x1c01a81880400280086, 0x1e81a81880680280086, 0x1d81c01880580400086, 0x1d81d01880580500086, 0x1e81d01880680500086, 0x1b81a81900380280106, 0x1c81a81900480280106, 0x1f01b81900700380106, 0x1f01c81900700480106, 0x1f01d81900700580106]
private def coreWords_7 : List Nat := [0x1b01a01980300200186, 0x1e01a01980600200186, 0x1c01b01980400300186, 0x1f01b01980700300186, 0x1e01c01980600400186, 0x1e01c81980600480186, 0x1f01c81980700480186, 0x1b81b01a00380300206, 0x1d01b01a00500300206, 0x1e81b81a00680380206, 0x1e81d01a00680500206, 0x1e81e01a00680600206, 0x1b81b01a80380300286, 0x1c01b01a80400300286, 0x1e81b81a80680380286, 0x1e01c01a80600400286, 0x1e01c81a80600480286, 0x1e81e01a80680600286, 0x1f01b81b00700380306, 0x1d81c01b00580400306, 0x1d81d01b00580500306, 0x1f01d81b00700580306, 0x1f81e81b80780680386, 0x1f81f01b80780700386, 0x1f81d81c00780580406, 0x1f81e01c00780600406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81f01c80780700486, 0x1f81d81d00780580506, 0x1f81e81d00780680506, 0x1f81f01d80780700586, 0x1f81e81e00780680606, 0x2102082000100080006, 0x2482102000480100006, 0x2482182000480180006, 0x2582402080580400086, 0x2702382100700380106, 0x2702582100700580106, 0x2602482180600480186, 0x2702482180700480186, 0x2682502200680500206, 0x2682602200680600206, 0x2602402280600400286, 0x2682602280680600286, 0x2702582300700580306, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780580406, 0x2782602400780600406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780580506, 0x2782682500780680506, 0x2782702580780700586, 0x2782682600780680606, 0x2902882800100080006, 0x2b82902800380100006, 0x2c82902800480100006, 0x2a02982800200180006, 0x2c02982800400180006, 0x2c82982800480180006, 0x2d02a02800500200006, 0x2a82902880280100086, 0x2d82902880580100086, 0x2c02a82880400280086, 0x2e82a82880680280086, 0x2d82c02880580400086, 0x2e82d02880680500086, 0x2b82a82900380280106, 0x2c82a82900480280106, 0x2f02b82900700380106, 0x2f02c82900700480106, 0x2f02d82900700580106, 0x2b02a02980300200186, 0x2e02a02980600200186, 0x2c02b02980400300186, 0x2f02b02980700300186, 0x2e02c02980600400186, 0x2e02c82980600480186, 0x2f02c82980700480186, 0x2e82b82a00680380206, 0x2e82d02a00680500206, 0x2e82e02a00680600206, 0x2b82b02a80380300286, 0x2e82b82a80680380286, 0x2e02c02a80600400286, 0x2e02c82a80600480286, 0x2e82e02a80680600286, 0x2f02b82b00700380306, 0x2d82c02b00580400306, 0x2d82d02b00580500306, 0x2f02d82b00700580306, 0x2f82e82b80780680386, 0x2f82f02b80780700386, 0x2f82d82c00780580406, 0x2f82e02c00780600406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82f02c80780700486, 0x2f82d82d00780580506, 0x2f82e82d00780680506, 0x2f82f02d80780700586, 0x2f82e82e00780680606, 0x3203183000200180006, 0x3403183000400180006, 0x3483183000480180006, 0x3583103080580100086, 0x3683283080680280086, 0x3583403080580400086, 0x3583503080580500086, 0x3683503080680500086, 0x3703383100700380106, 0x3703483100700480106, 0x3703583100700580106, 0x3303203180300200186, 0x3603203180600200186, 0x3403303180400300186, 0x3703303180700300186]
private def coreWords_8 : List Nat := [0x3603403180600400186, 0x3603483180600480186, 0x3703483180700480186, 0x3503303200500300206, 0x3683383200680380206, 0x3683503200680500206, 0x3683603200680600206, 0x3403303280400300286, 0x3683383280680380286, 0x3603403280600400286, 0x3603483280600480286, 0x3683603280680600286, 0x3703383300700380306, 0x3583403300580400306, 0x3583503300580500306, 0x3703583300700580306, 0x3783683380780680386, 0x3783703380780700386, 0x3783583400780580406, 0x3783603400780600406, 0x3783503480780500486, 0x3783603480780600486, 0x3783703480780700486, 0x3783583500780580506, 0x3783683500780680506, 0x3783703580780700586, 0x3783683600780680606, 0x1101081000900880806, 0x1401081000c00880806, 0x1501081000d00880806, 0x1381101000b80900806, 0x1481101000c80900806, 0x1201181000a00980806, 0x1401181000c00980806, 0x1481181000c80980806, 0x1381201000b80a00806, 0x1501201000d00a00806, 0x1501481000d00c80806, 0x1281101080a80900886, 0x1581101080d80900886, 0x1401281080c00a80886, 0x1681281080e80a80886, 0x1581401080d80c00886, 0x1581501080d80d00886, 0x1681501080e80d00886, 0x1381281100b80a80906, 0x1481281100c80a80906, 0x1701381100f00b80906, 0x1701481100f00c80906, 0x1701581100f00d80906, 0x1301201180b00a00986, 0x1601201180e00a00986, 0x1401301180c00b00986, 0x1701301180f00b00986, 0x1601401180e00c00986, 0x1601481180e00c80986, 0x1701481180f00c80986, 0x1381301200b80b00a06, 0x1501301200d00b00a06, 0x1681381200e80b80a06, 0x1681501200e80d00a06, 0x1681601200e80e00a06, 0x1381301280b80b00a86, 0x1401301280c00b00a86, 0x1681381280e80b80a86, 0x1601401280e00c00a86, 0x1601481280e00c80a86, 0x1681601280e80e00a86, 0x1701381300f00b80b06, 0x1581401300d80c00b06, 0x1581501300d80d00b06, 0x1701581300f00d80b06, 0x1781681380f80e80b86, 0x1781581400f80d80c06, 0x1781601400f80e00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781581500f80d80d06, 0x1781681500f80e80d06, 0x1781681600f80e80e06, 0x1901881800900880806, 0x1c01881800c00880806, 0x1d01881800d00880806, 0x1b81901800b80900806, 0x1c81901800c80900806, 0x1a01981800a00980806, 0x1c01981800c00980806, 0x1c81981800c80980806, 0x1b81a01800b80a00806, 0x1d01a01800d00a00806, 0x1d01c81800d00c80806, 0x1a81901880a80900886, 0x1d81901880d80900886, 0x1c01a81880c00a80886, 0x1e81a81880e80a80886, 0x1d81c01880d80c00886, 0x1d81d01880d80d00886, 0x1e81d01880e80d00886, 0x1b81a81900b80a80906, 0x1c81a81900c80a80906, 0x1f01b81900f00b80906, 0x1f01c81900f00c80906, 0x1f01d81900f00d80906, 0x1b01a01980b00a00986, 0x1e01a01980e00a00986, 0x1c01b01980c00b00986, 0x1f01b01980f00b00986, 0x1e01c01980e00c00986, 0x1e01c81980e00c80986, 0x1f01c81980f00c80986, 0x1b81b01a00b80b00a06, 0x1d01b01a00d00b00a06, 0x1e81b81a00e80b80a06, 0x1e81d01a00e80d00a06, 0x1e81e01a00e80e00a06, 0x1b81b01a80b80b00a86, 0x1c01b01a80c00b00a86, 0x1e81b81a80e80b80a86, 0x1e01c01a80e00c00a86, 0x1e01c81a80e00c80a86]
private def coreWords_9 : List Nat := [0x1e81e01a80e80e00a86, 0x1f01b81b00f00b80b06, 0x1d81c01b00d80c00b06, 0x1d81d01b00d80d00b06, 0x1f01d81b00f00d80b06, 0x1f81e81b80f80e80b86, 0x1f81f01b80f80f00b86, 0x1f81d81c00f80d80c06, 0x1f81e01c00f80e00c06, 0x1f81e01c80f80e00c86, 0x1f81d81d00f80d80d06, 0x1f81e81d00f80e80d06, 0x1f81f01d80f80f00d86, 0x1f81e81e00f80e80e06, 0x2102082000900880806, 0x2402082000c00880806, 0x2502082000d00880806, 0x2382102000b80900806, 0x2202182000a00980806, 0x2402182000c00980806, 0x2482182000c80980806, 0x2382202000b80a00806, 0x2282102080a80900886, 0x2582402080d80c00886, 0x2702582100f00d80906, 0x2302202180b00a00986, 0x2402302180c00b00986, 0x2702302180f00b00986, 0x2602402180e00c00986, 0x2602482180e00c80986, 0x2702482180f00c80986, 0x2682382200e80b80a06, 0x2682502200e80d00a06, 0x2682602280e80e00a86, 0x2702382300f00b80b06, 0x2702582300f00d80b06, 0x2782582400f80d80c06, 0x2782602400f80e00c06, 0x2782602480f80e00c86, 0x2782582500f80d80d06, 0x2782682500f80e80d06, 0x2782682600f80e80e06, 0x2902882800900880806, 0x2c02882800c00880806, 0x2d02882800d00880806, 0x2b82902800b80900806, 0x2c82902800c80900806, 0x2a02982800a00980806, 0x2c02982800c00980806, 0x2c82982800c80980806, 0x2b82a02800b80a00806, 0x2d02a02800d00a00806, 0x2d02c82800d00c80806, 0x2a82902880a80900886, 0x2d82902880d80900886, 0x2c02a82880c00a80886, 0x2e82a82880e80a80886, 0x2d82c02880d80c00886, 0x2d82d02880d80d00886, 0x2e82d02880e80d00886, 0x2b82a82900b80a80906, 0x2c82a82900c80a80906, 0x2f02b82900f00b80906, 0x2f02c82900f00c80906, 0x2f02d82900f00d80906, 0x2b02a02980b00a00986, 0x2c02b02980c00b00986, 0x2f02b02980f00b00986, 0x2e02c02980e00c00986, 0x2f02c82980f00c80986, 0x2b82b02a00b80b00a06, 0x2d02b02a00d00b00a06, 0x2e82b82a00e80b80a06, 0x2e82d02a00e80d00a06, 0x2e82e02a00e80e00a06, 0x2b82b02a80b80b00a86, 0x2e82b82a80e80b80a86, 0x2e02c82a80e00c80a86, 0x2e82e02a80e80e00a86, 0x2f02b82b00f00b80b06, 0x2d82c02b00d80c00b06, 0x2d82d02b00d80d00b06, 0x2f02d82b00f00d80b06, 0x2f82e82b80f80e80b86, 0x2f82d82c00f80d80c06, 0x2f82e02c00f80e00c06, 0x2f82d02c80f80d00c86, 0x2f82d82d00f80d80d06, 0x2f82e82d00f80e80d06, 0x2f82e82e00f80e80e06, 0x3d03883800d00880806, 0x3a03983800a00980806, 0x3c83983800c80980806, 0x3b83a03800b80a00806, 0x3d03a03800d00a00806, 0x3a83903880a80900886, 0x3c03a83880c00a80886, 0x3e83a83880e80a80886, 0x3d83c03880d80c00886, 0x3d83d03880d80d00886, 0x3e83d03880e80d00886, 0x3b83a83900b80a80906, 0x3c83a83900c80a80906, 0x3f03b83900f00b80906, 0x3f03d83900f00d80906, 0x3b03a03980b00a00986, 0x3e03a03980e00a00986, 0x3c03b03980c00b00986, 0x3f03b03980f00b00986, 0x3e03c83980e00c80986, 0x3f03c83980f00c80986, 0x3b83b03a00b80b00a06, 0x3d03b03a00d00b00a06, 0x3e83b83a00e80b80a06, 0x3e83d03a00e80d00a06, 0x3e83e03a00e80e00a06, 0x3b83b03a80b80b00a86, 0x3c03b03a80c00b00a86, 0x3e83b83a80e80b80a86, 0x3e03c03a80e00c00a86]
private def coreWords_10 : List Nat := [0x3e03c83a80e00c80a86, 0x3e83e03a80e80e00a86, 0x3f03b83b00f00b80b06, 0x3d83c03b00d80c00b06, 0x3d83d03b00d80d00b06, 0x3f03d83b00f00d80b06, 0x3f83e83b80f80e80b86, 0x3f83f03b80f80f00b86, 0x3f83d83c00f80d80c06, 0x3f83e03c00f80e00c06, 0x3f83e03c80f80e00c86, 0x3f83f03c80f80f00c86, 0x3f83d83d00f80d80d06, 0x3f83e83d00f80e80d06, 0x3f83f03d80f80f00d86, 0x3f83e83e00f80e80e06, 0x1901881801101081006, 0x1c01881801401081006, 0x1d01881801501081006, 0x1b81901801381101006, 0x1c81901801481101006, 0x1a01981801201181006, 0x1c01981801401181006, 0x1c81981801481181006, 0x1b81a01801381201006, 0x1d01a01801501201006, 0x1d01c81801501481006, 0x1a81901881281101086, 0x1d81901881581101086, 0x1c01a81881401281086, 0x1e81a81881681281086, 0x1d81c01881581401086, 0x1d81d01881581501086, 0x1e81d01881681501086, 0x1b81a81901381281106, 0x1c81a81901481281106, 0x1f01b81901701381106, 0x1f01c81901701481106, 0x1f01d81901701581106, 0x1b01a01981301201186, 0x1e01a01981601201186, 0x1c01b01981401301186, 0x1f01b01981701301186, 0x1e01c01981601401186, 0x1e01c81981601481186, 0x1f01c81981701481186, 0x1b81b01a01381301206, 0x1d01b01a01501301206, 0x1e81b81a01681381206, 0x1e81d01a01681501206, 0x1e81e01a01681601206, 0x1b81b01a81381301286, 0x1c01b01a81401301286, 0x1e81b81a81681381286, 0x1e01c01a81601401286, 0x1e01c81a81601481286, 0x1e81e01a81681601286, 0x1f01b81b01701381306, 0x1d81c01b01581401306, 0x1d81d01b01581501306, 0x1f01d81b01701581306, 0x2102082001101081006, 0x2502082001501081006, 0x2482102001481101006, 0x2202182001201181006, 0x2482182001481181006, 0x2382202001381201006, 0x2282102081281101086, 0x2582102081581101086, 0x2402282081401281086, 0x2682282081681281086, 0x2682502081681501086, 0x2702382101701381106, 0x2302202181301201186, 0x2602202181601201186, 0x2702302181701301186, 0x2602402181601401186, 0x2682382201681381206, 0x2682502201681501206, 0x2682602201681601206, 0x2602402281601401286, 0x2682602281681601286, 0x2582402301581401306, 0x2702582301701581306, 0x3103083001101081006, 0x3403083001401081006, 0x3503083001501081006, 0x3383103001381101006, 0x3483103001481101006, 0x3203183001201181006, 0x3403183001401181006, 0x3483183001481181006, 0x3383203001381201006, 0x3503203001501201006, 0x3503483001501481006, 0x3283103081281101086, 0x3583103081581101086, 0x3403283081401281086, 0x3683283081681281086, 0x3583403081581401086, 0x3583503081581501086, 0x3683503081681501086, 0x3383283101381281106, 0x3483283101481281106, 0x3703383101701381106, 0x3703583101701581106, 0x3303203181301201186, 0x3603203181601201186, 0x3403303181401301186, 0x3703303181701301186, 0x3603403181601401186, 0x3603483181601481186, 0x3703483181701481186, 0x3383303201381301206, 0x3683383201681381206, 0x3683503201681501206, 0x3683603201681601206, 0x3683383281681381286, 0x3603403281601401286, 0x3603483281601481286]
private def coreWords_11 : List Nat := [0x3683603281681601286, 0x3583403301581401306, 0x3583503301581501306, 0x3703583301701581306, 0x3783583501781581506, 0x3783683601781681606, 0x3903883801101081006, 0x3c03883801401081006, 0x3d03883801501081006, 0x3b83903801381101006, 0x3c83903801481101006, 0x3a03983801201181006, 0x3c03983801401181006, 0x3c83983801481181006, 0x3b83a03801381201006, 0x3d03a03801501201006, 0x3d03c83801501481006, 0x3a83903881281101086, 0x3d83903881581101086, 0x3c03a83881401281086, 0x3e83a83881681281086, 0x3d83c03881581401086, 0x3d83d03881581501086, 0x3e83d03881681501086, 0x3b83a83901381281106, 0x3c83a83901481281106, 0x3f03b83901701381106, 0x3f03c83901701481106, 0x3f03d83901701581106, 0x3b03a03981301201186, 0x3e03a03981601201186, 0x3c03b03981401301186, 0x3f03b03981701301186, 0x3e03c03981601401186, 0x3b83b03a01381301206, 0x3d03b03a01501301206, 0x3e83b83a01681381206, 0x3e83d03a01681501206, 0x3e83e03a01681601206, 0x3c03b03a81401301286, 0x3e83b83a81681381286, 0x3e03c03a81601401286, 0x3e03c83a81601481286, 0x3e83e03a81681601286, 0x3f03b83b01701381306, 0x3d83c03b01581401306, 0x3d83d03b01581501306, 0x3f83e83b81781681386, 0x3f83d83c01781581406, 0x3f83e03c01781601406, 0x3f83d03c81781501486, 0x3f83e03c81781601486, 0x3f83d83d01781581506, 0x3f83e83d01781681506, 0x3f83e83e01781681606, 0x2902882801901881806, 0x2c02882801c01881806, 0x2d02882801d01881806, 0x2b82902801b81901806, 0x2c82902801c81901806, 0x2a02982801a01981806, 0x2c02982801c01981806, 0x2c82982801c81981806, 0x2b82a02801b81a01806, 0x2d02a02801d01a01806, 0x2a82902881a81901886, 0x2d82902881d81901886, 0x2c02a82881c01a81886, 0x2e82a82881e81a81886, 0x2d82c02881d81c01886, 0x2d82d02881d81d01886, 0x2b82a82901b81a81906, 0x2f02b82901f01b81906, 0x2f02c82901f01c81906, 0x2f02d82901f01d81906, 0x2b02a02981b01a01986, 0x2c02b02981c01b01986, 0x2f02b02981f01b01986, 0x2b82b02a01b81b01a06, 0x2d02b02a01d01b01a06, 0x2e82b82a01e81b81a06, 0x2e82d02a01e81d01a06, 0x2e82e02a01e81e01a06, 0x2b82b02a81b81b01a86, 0x2c02b02a81c01b01a86, 0x2e02c02a81e01c01a86, 0x2e82e02a81e81e01a86, 0x2f02b82b01f01b81b06, 0x2d82c02b01d81c01b06, 0x2d82d02b01d81d01b06, 0x2f02d82b01f01d81b06, 0x2f82d82c01f81d81c06, 0x2f82d82d01f81d81d06, 0x2f82e82d01f81e81d06, 0x2f82e82e01f81e81e06, 0x3103083001901881806, 0x3403083001c01881806, 0x3503083001d01881806, 0x3383103001b81901806, 0x3203183001a01981806, 0x3483183001c81981806, 0x3503203001d01a01806, 0x3503483001d01c81806, 0x3283103081a81901886, 0x3583103081d81901886, 0x3403283081c01a81886, 0x3683283081e81a81886, 0x3583503081d81d01886, 0x3683503081e81d01886, 0x3383283101b81a81906, 0x3483283101c81a81906, 0x3703483101f01c81906, 0x3703583101f01d81906, 0x3303203181b01a01986, 0x3403303181c01b01986, 0x3703303181f01b01986, 0x3603483181e01c81986, 0x3703483181f01c81986, 0x3383303201b81b01a06, 0x3503303201d01b01a06]
private def coreWords_12 : List Nat := [0x3683383201e81b81a06, 0x3683503201e81d01a06, 0x3683603201e81e01a06, 0x3383303281b81b01a86, 0x3403303281c01b01a86, 0x3683383281e81b81a86, 0x3603403281e01c01a86, 0x3603483281e01c81a86, 0x3683603281e81e01a86, 0x3703383301f01b81b06, 0x3583403301d81c01b06, 0x3583503301d81d01b06, 0x3703583301f01d81b06, 0x3783583401f81d81c06, 0x3783683601f81e81e06, 0x3c03883801c01881806, 0x3a03983801a01981806, 0x3a83903881a81901886, 0x3d83903881d81901886, 0x3c03a83881c01a81886, 0x3e83a83881e81a81886, 0x3d83c03881d81c01886, 0x3c83a83901c81a81906, 0x3f03c83901f01c81906, 0x3e03a03981e01a01986, 0x3c03b03981c01b01986, 0x3f03b03981f01b01986, 0x3e03c83981e01c81986, 0x3b83b03a01b81b01a06, 0x3e83b83a01e81b81a06, 0x3e83d03a01e81d01a06, 0x3e83e03a01e81e01a06, 0x3b83b03a81b81b01a86, 0x3c03b03a81c01b01a86, 0x3e83e03a81e81e01a86, 0x3f03b83b01f01b81b06, 0x3d83c03b01d81c01b06, 0x3d83d03b01d81d01b06, 0x3f03d83b01f01d81b06, 0x3f83e83b81f81e81b86, 0x3f83d83c01f81d81c06, 0x3f83e03c01f81e01c06, 0x3f83d03c81f81d01c86, 0x3f83e03c81f81e01c86, 0x3f83f03c81f81f01c86, 0x3f83d83d01f81d81d06, 0x3f83e83d01f81e81d06, 0x3f83f03d81f81f01d86, 0x3f83e83e01f81e81e06, 0x2a02982802202182006, 0x2d02a02802502202006, 0x3103083002102082006, 0x3203183002202182006, 0x3403183002402182006, 0x3303203182302202186, 0x3403303282402302286, 0x3c03883802c02882806, 0x3d03883802d02882806, 0x3a03983802a02982806, 0x3c03983802c02982806, 0x3d03a03802d02a02806, 0x3d03c83802d02c82806, 0x3d83903882d82902886, 0x3c03a83882c02a82886, 0x3d83c03882d82c02886, 0x3f03d83902f02d82906, 0x3f03b03982f02b02986, 0x3b83b03a02b82b02a06, 0x3c03b03a82c02b02a86, 0x3d83c03b02d82c02b06, 0x3d83d03b02d82d02b06, 0x3f03d83b02f02d82b06, 0x3f83f03c82f82f02c86, 0x3f83f03d82f82f02d86, 0x3903883803103083006, 0x3c03883803403083006, 0x3d03883803503083006, 0x3e83d03883683503086, 0x3b03a03983303203186, 0x3e03a03983603203186, 0x3c03b03983403303186, 0x3f03b03983703303186, 0x3e03c83983603483186, 0x3b83b03a03383303206, 0x3d03b03a03503303206, 0x3e83d03a03683503206, 0x3e83e03a03683603206, 0x3c03b03a83403303286, 0x3e83e03a83683603286, 0x3d83c03b03583403306, 0x3d83d03b03583503306, 0x3f03d83b03703583306, 0x1081000880800080006, 0x1101000900800100006, 0x1181000980800180006, 0x1201000a00800200006, 0x1381000b80800380006, 0x1401000c00800400006, 0x1481000c80800480006, 0x1501000d00800500006, 0x1101080900880100086, 0x1281080a80880280086, 0x1401080c00880400086, 0x1501080d00880500086, 0x1581080d80880580086, 0x1681080e80880680086, 0x1281100a80900280106, 0x1381100b80900380106, 0x1481100c80900480106, 0x1581100d80900580106, 0x1701100f00900700106, 0x1201180a00980200186, 0x1301180b00980300186, 0x1401180c00980400186, 0x1481180c80980480186, 0x1601180e00980600186, 0x1701180f00980700186, 0x1301200b00a00300206, 0x1381200b80a00380206, 0x1501200d00a00500206]
private def coreWords_13 : List Nat := [0x1601200e00a00600206, 0x1681200e80a00680206, 0x1301280b00a80300286, 0x1381280b80a80380286, 0x1401280c00a80400286, 0x1481280c80a80480286, 0x1601280e00a80600286, 0x1681280e80a80680286, 0x1381300b80b00380306, 0x1401300c00b00400306, 0x1501300d00b00500306, 0x1581300d80b00580306, 0x1701300f00b00700306, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1581400d80c00580406, 0x1601400e00c00600406, 0x1781400f80c00780406, 0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1581500d80d00580506, 0x1681500e80d00680506, 0x1781500f80d00780506, 0x1701580f00d80700586, 0x1781580f80d80780586, 0x1681600e80e00680606, 0x1781600f80e00780606, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x1881800880800080006, 0x1901800900800100006, 0x1981800980800180006, 0x1a01800a00800200006, 0x1b81800b80800380006, 0x1c01800c00800400006, 0x1c81800c80800480006, 0x1d01800d00800500006, 0x1901880900880100086, 0x1a81880a80880280086, 0x1c01880c00880400086, 0x1d01880d00880500086, 0x1d81880d80880580086, 0x1e81880e80880680086, 0x1a81900a80900280106, 0x1c81900c80900480106, 0x1d81900d80900580106, 0x1f01900f00900700106, 0x1a01980a00980200186, 0x1b01980b00980300186, 0x1c01980c00980400186, 0x1c81980c80980480186, 0x1e01980e00980600186, 0x1f01980f00980700186, 0x1b01a00b00a00300206, 0x1b81a00b80a00380206, 0x1d01a00d00a00500206, 0x1e01a00e00a00600206, 0x1e81a00e80a00680206, 0x1b01a80b00a80300286, 0x1b81a80b80a80380286, 0x1c01a80c00a80400286, 0x1c81a80c80a80480286, 0x1e01a80e00a80600286, 0x1e81a80e80a80680286, 0x1b81b00b80b00380306, 0x1c01b00c00b00400306, 0x1d01b00d00b00500306, 0x1d81b00d80b00580306, 0x1f01b00f00b00700306, 0x1e81b80e80b80680386, 0x1f01b80f00b80700386, 0x1f81b80f80b80780386, 0x1e01c00e00c00600406, 0x1f81c00f80c00780406, 0x1d01c80d00c80500486, 0x1e01c80e00c80600486, 0x1f01c80f00c80700486, 0x1f81c80f80c80780486, 0x1d81d00d80d00580506, 0x1e81d00e80d00680506, 0x1f81d00f80d00780506, 0x1f01d80f00d80700586, 0x1f81d80f80d80780586, 0x1e81e00e80e00680606, 0x1f81e00f80e00780606, 0x1f81e80f80e80780686, 0x1f81f00f80f00780706, 0x2102000900800100006, 0x2182000980800180006, 0x2102080900880100086, 0x2682080e80880680086, 0x2282100a80900280106, 0x2702100f00900700106, 0x2402180c00980400186, 0x2602180e00980600186, 0x2702180f00980700186, 0x2602200e00a00600206, 0x2482280c80a80480286, 0x2602280e00a80600286, 0x2682280e80a80680286, 0x2402300c00b00400306, 0x2702300f00b00700306, 0x2782380f80b80780386, 0x2782400f80c00780406, 0x2602480e00c80600486, 0x2702480f00c80700486, 0x2582500d80d00580506, 0x2682500e80d00680506, 0x2782500f80d00780506, 0x2702580f00d80700586, 0x2782580f80d80780586, 0x2682600e80e00680606, 0x2782600f80e00780606, 0x2782680f80e80780686, 0x2782700f80f00780706, 0x2882800880800080006, 0x2902800900800100006]
private def coreWords_14 : List Nat := [0x2982800980800180006, 0x2a02800a00800200006, 0x2b82800b80800380006, 0x2c02800c00800400006, 0x2d02800d00800500006, 0x2902880900880100086, 0x2a82880a80880280086, 0x2c02880c00880400086, 0x2d02880d00880500086, 0x2d82880d80880580086, 0x2e82880e80880680086, 0x2a82900a80900280106, 0x2c82900c80900480106, 0x2d82900d80900580106, 0x2f02900f00900700106, 0x2a02980a00980200186, 0x2e02980e00980600186, 0x2f02980f00980700186, 0x2b02a00b00a00300206, 0x2b82a00b80a00380206, 0x2d02a00d00a00500206, 0x2e02a00e00a00600206, 0x2e82a00e80a00680206, 0x2b02a80b00a80300286, 0x2b82a80b80a80380286, 0x2c02a80c00a80400286, 0x2c82a80c80a80480286, 0x2e02a80e00a80600286, 0x2e82a80e80a80680286, 0x2b82b00b80b00380306, 0x2c02b00c00b00400306, 0x2d02b00d00b00500306, 0x2f02b00f00b00700306, 0x2e82b80e80b80680386, 0x2f82b80f80b80780386, 0x2f82c00f80c00780406, 0x2f02c80f00c80700486, 0x2f82c80f80c80780486, 0x2d82d00d80d00580506, 0x2e82d00e80d00680506, 0x2f82d00f80d00780506, 0x2f02d80f00d80700586, 0x2f82d80f80d80780586, 0x2e82e00e80e00680606, 0x2f82e00f80e00780606, 0x2f82e80f80e80780686, 0x2f82f00f80f00780706, 0x1881801081000080006, 0x1901801101000100006, 0x1981801181000180006, 0x1a01801201000200006, 0x1b81801381000380006, 0x1c01801401000400006, 0x1d01801501000500006, 0x1901881101080100086, 0x1a81881281080280086, 0x1c01881401080400086, 0x1d01881501080500086, 0x1d81881581080580086, 0x1e81881681080680086, 0x1a81901281100280106, 0x1b81901381100380106, 0x1c81901481100480106, 0x1d81901581100580106, 0x1f01901701100700106, 0x1a01981201180200186, 0x1b01981301180300186, 0x1c01981401180400186, 0x1c81981481180480186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1b81a01381200380206, 0x1d01a01501200500206, 0x1e01a01601200600206, 0x1b01a81301280300286, 0x1b81a81381280380286, 0x1c01a81401280400286, 0x1c81a81481280480286, 0x1e01a81601280600286, 0x1e81a81681280680286, 0x1b81b01381300380306, 0x1c01b01401300400306, 0x1d01b01501300500306, 0x1d81b01581300580306, 0x1f01b01701300700306, 0x1f01b81701380700386, 0x1e01c01601400600406, 0x1d01c81501480500486, 0x1f01c81701480700486, 0x1d81d01581500580506, 0x1e81d01681500680506, 0x1f01d81701580700586, 0x1e81e01681600680606, 0x2082001081000080006, 0x2102001101000100006, 0x2182001181000180006, 0x2502001501000500006, 0x2102081101080100086, 0x2282081281080280086, 0x2502081501080500086, 0x2582081581080580086, 0x2682081681080680086, 0x2282101281100280106, 0x2482101481100480106, 0x2602181601180600186, 0x2382281381280380286, 0x2482281481280480286, 0x2602281601280600286, 0x2682281681280680286, 0x2402301401300400306, 0x2502301501300500306, 0x2702301701300700306, 0x2602401601400600406, 0x2502481501480500486, 0x2602481601480600486, 0x2582501581500580506, 0x2682501681500680506, 0x2702581701580700586, 0x2682601681600680606]
private def coreWords_15 : List Nat := [0x2782601781600780606, 0x3083001081000080006, 0x3103001101000100006, 0x3183001181000180006, 0x3203001201000200006, 0x3383001381000380006, 0x3403001401000400006, 0x3103081101080100086, 0x3283081281080280086, 0x3683081681080680086, 0x3283101281100280106, 0x3483101481100480106, 0x3583101581100580106, 0x3703101701100700106, 0x3203181201180200186, 0x3403181401180400186, 0x3483181481180480186, 0x3603181601180600186, 0x3703181701180700186, 0x3383201381200380206, 0x3503201501200500206, 0x3603201601200600206, 0x3683201681200680206, 0x3303281301280300286, 0x3383281381280380286, 0x3403281401280400286, 0x3483281481280480286, 0x3603281601280600286, 0x3683281681280680286, 0x3403301401300400306, 0x3503301501300500306, 0x3703301701300700306, 0x3703381701380700386, 0x3603401601400600406, 0x3603481601480600486, 0x3703481701480700486, 0x3783481781480780486, 0x3583501581500580506, 0x3783501781500780506, 0x3703581701580700586, 0x3683601681600680606, 0x3783601781600780606, 0x2902801901800100006, 0x2982801981800180006, 0x2a02801a01800200006, 0x2b82801b81800380006, 0x2c02801c01800400006, 0x2d02801d01800500006, 0x2d02881d01880500086, 0x2e82881e81880680086, 0x2a82901a81900280106, 0x2d82901d81900580106, 0x2f02901f01900700106, 0x2b02981b01980300186, 0x2c02981c01980400186, 0x2f02981f01980700186, 0x2e82a01e81a00680206, 0x2b02a81b01a80300286, 0x2b82a81b81a80380286, 0x2c02a81c01a80400286, 0x2c82a81c81a80480286, 0x2e02a81e01a80600286, 0x2e82a81e81a80680286, 0x2d02b01d01b00500306, 0x2f02b01f01b00700306, 0x2f02b81f01b80700386, 0x2f82b81f81b80780386, 0x2d82c01d81c00580406, 0x2f82c01f81c00780406, 0x2d02c81d01c80500486, 0x2f02c81f01c80700486, 0x2d82d01d81d00580506, 0x2e82d01e81d00680506, 0x2f82d01f81d00780506, 0x2f02d81f01d80700586, 0x2f82d81f81d80780586, 0x2e82e01e81e00680606, 0x2f82e01f81e00780606, 0x2f82e81f81e80780686, 0x2f82f01f81f00780706, 0x3183001981800180006, 0x3403001c01800400006, 0x3483001c81800480006, 0x3503001d01800500006, 0x3283081a81880280086, 0x3403081c01880400086, 0x3583081d81880580086, 0x3283101a81900280106, 0x3483101c81900480106, 0x3583101d81900580106, 0x3703101f01900700106, 0x3303181b01980300186, 0x3403181c01980400186, 0x3483181c81980480186, 0x3603181e01980600186, 0x3703181f01980700186, 0x3303201b01a00300206, 0x3383201b81a00380206, 0x3503201d01a00500206, 0x3603201e01a00600206, 0x3683201e81a00680206, 0x3303281b01a80300286, 0x3383281b81a80380286, 0x3403281c01a80400286, 0x3483281c81a80480286, 0x3603281e01a80600286, 0x3683281e81a80680286, 0x3403301c01b00400306, 0x3503301d01b00500306, 0x3703301f01b00700306, 0x3683381e81b80680386, 0x3783381f81b80780386, 0x3603401e01c00600406, 0x3783401f81c00780406, 0x3703481f01c80700486, 0x3683501e81d00680506, 0x3783501f81d00780506, 0x3703581f01d80700586, 0x3783581f81d80780586, 0x3683601e81e00680606]
private def coreWords_16 : List Nat := [0x3783601f81e00780606, 0x3783681f81e80780686, 0x3783701f81f00780706, 0x2902802102000100006, 0x2c02882402080400086, 0x2c02982402180400186, 0x3203182202180200186, 0x3403282402280400286, 0x3703482702480700486, 0x3783702782700780706, 0x1881801081000880806, 0x1901801101000900806, 0x1981801181000980806, 0x1a01801201000a00806, 0x1b81801381000b80806, 0x1c01801401000c00806, 0x1c81801481000c80806, 0x1d01801501000d00806, 0x1901881101080900886, 0x1a81881281080a80886, 0x1c01881401080c00886, 0x1d01881501080d00886, 0x1d81881581080d80886, 0x1e81881681080e80886, 0x1a81901281100a80906, 0x1b81901381100b80906, 0x1d81901581100d80906, 0x1a01981201180a00986, 0x1b01981301180b00986, 0x1c01981401180c00986, 0x1c81981481180c80986, 0x1e01981601180e00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1d01a01501200d00a06, 0x1e01a01601200e00a06, 0x1e81a01681200e80a06, 0x1b01a81301280b00a86, 0x1b81a81381280b80a86, 0x1c01a81401280c00a86, 0x1c81a81481280c80a86, 0x1e01a81601280e00a86, 0x1e81a81681280e80a86, 0x1b81b01381300b80b06, 0x1c01b01401300c00b06, 0x1d01b01501300d00b06, 0x1d81b01581300d80b06, 0x1f01b01701300f00b06, 0x1d81c01581400d80c06, 0x1e01c01601400e00c06, 0x1e81e01681600e80e06, 0x2082001081000880806, 0x2102001101000900806, 0x2182001181000980806, 0x2202001201000a00806, 0x2382001381000b80806, 0x2402001401000c00806, 0x2502001501000d00806, 0x2282081281080a80886, 0x2502081501080d00886, 0x2282101281100a80906, 0x2202181201180a00986, 0x2302181301180b00986, 0x2482181481180c80986, 0x2602181601180e00986, 0x2302201301200b00a06, 0x2502201501200d00a06, 0x2602201601200e00a06, 0x2682201681200e80a06, 0x2302281301280b00a86, 0x2382281381280b80a86, 0x2602281601280e00a86, 0x2682281681280e80a86, 0x2402301401300c00b06, 0x2502301501300d00b06, 0x2582301581300d80b06, 0x2602401601400e00c06, 0x2502481501480d00c86, 0x2682501681500e80d06, 0x2682601681600e80e06, 0x3883801081000880806, 0x3903801101000900806, 0x3983801181000980806, 0x3a03801201000a00806, 0x3b83801381000b80806, 0x3c03801401000c00806, 0x3d03801501000d00806, 0x3903881101080900886, 0x3a83881281080a80886, 0x3d83881581080d80886, 0x3e83881681080e80886, 0x3a83901281100a80906, 0x3b83901381100b80906, 0x3d83901581100d80906, 0x3f03901701100f00906, 0x3a03981201180a00986, 0x3b03981301180b00986, 0x3c03981401180c00986, 0x3c83981481180c80986, 0x3e03981601180e00986, 0x3b03a01301200b00a06, 0x3b83a01381200b80a06, 0x3d03a01501200d00a06, 0x3e03a01601200e00a06, 0x3e83a01681200e80a06, 0x3b03a81301280b00a86, 0x3b83a81381280b80a86, 0x3c03a81401280c00a86, 0x3c83a81481280c80a86, 0x3e03a81601280e00a86, 0x3e83a81681280e80a86, 0x3c03b01401300c00b06, 0x3d03b01501300d00b06, 0x3d83b01581300d80b06, 0x3f03b01701300f00b06, 0x3e83b81681380e80b86, 0x3d83c01581400d80c06, 0x3e03c01601400e00c06, 0x3f83c01781400f80c06, 0x3d83d01581500d80d06]
private def coreWords_17 : List Nat := [0x3e83d01681500e80d06, 0x3f83d01781500f80d06, 0x3f03d81701580f00d86, 0x3f83d81781580f80d86, 0x3e83e01681600e80e06, 0x3f83e01781600f80e06, 0x3f83e81781680f80e86, 0x3f83f01781700f80f06, 0x2882801881800880806, 0x2902801901800900806, 0x2982801981800980806, 0x2a02801a01800a00806, 0x2b82801b81800b80806, 0x2d02801d01800d00806, 0x2902881901880900886, 0x2a82881a81880a80886, 0x2c02881c01880c00886, 0x2d02881d01880d00886, 0x2d82881d81880d80886, 0x2a82901a81900a80906, 0x2d82901d81900d80906, 0x2a02981a01980a00986, 0x2b02981b01980b00986, 0x2e02981e01980e00986, 0x2b02a01b01a00b00a06, 0x2b82a01b81a00b80a06, 0x2d02a01d01a00d00a06, 0x2e02a01e01a00e00a06, 0x2e82a01e81a00e80a06, 0x2b02a81b01a80b00a86, 0x2c82a81c81a80c80a86, 0x2e02a81e01a80e00a86, 0x2e82a81e81a80e80a86, 0x2b82b01b81b00b80b06, 0x2c02b01c01b00c00b06, 0x2d82b01d81b00d80b06, 0x3883801881800880806, 0x3903801901800900806, 0x3a03801a01800a00806, 0x3c03801c01800c00806, 0x3d03801d01800d00806, 0x3c03881c01880c00886, 0x3d83881d81880d80886, 0x3e83881e81880e80886, 0x3a83901a81900a80906, 0x3f03901f01900f00906, 0x3a03981a01980a00986, 0x3c03981c01980c00986, 0x3e03981e01980e00986, 0x3b03a01b01a00b00a06, 0x3d03a01d01a00d00a06, 0x3e03a01e01a00e00a06, 0x3e83a01e81a00e80a06, 0x3b03a81b01a80b00a86, 0x3c03a81c01a80c00a86, 0x3e03a81e01a80e00a86, 0x3e83a81e81a80e80a86, 0x3b83b01b81b00b80b06, 0x3c03b01c01b00c00b06, 0x3d03b01d01b00d00b06, 0x3d83b01d81b00d80b06, 0x3f03b01f01b00f00b06, 0x3f83b81f81b80f80b86, 0x3f83c01f81c00f80c06, 0x3d83d01d81d00d80d06, 0x3f83d01f81d00f80d06, 0x3f83d81f81d80f80d86, 0x3f83f01f81f00f80f06, 0x2a82882282080a80886, 0x2e02982602180e00986, 0x3a03802a02800a00806, 0x3c83902c82900c80906, 0x3a03982a02980a00986, 0x3b03982b02980b00986, 0x3c83982c82980c80986, 0x3b03a02b02a00b00a06, 0x3b83a02b82a00b80a06, 0x3e83a02e82a00e80a06, 0x3b83b02b82b00b80b06, 0x3c03b02c02b00c00b06, 0x3d83b02d82b00d80b06, 0x3f03b02f02b00f00b06, 0x3e83b82e82b80e80b86, 0x3083001881801081006, 0x3103001901801101006, 0x3183001981801181006, 0x3203001a01801201006, 0x3383001b81801381006, 0x3403001c01801401006, 0x3503001d01801501006, 0x3103081901881101086, 0x3283081a81881281086, 0x3683081e81881681086, 0x3383101b81901381106, 0x3303181b01981301186, 0x3403181c01981401186, 0x3483181c81981481186, 0x3603181e01981601186, 0x3603201e01a01601206, 0x3683201e81a01681206, 0x3383281b81a81381286, 0x3403281c01a81401286, 0x3483281c81a81481286, 0x3603281e01a81601286, 0x3683501e81d01681506, 0x3883801881801081006, 0x3903801901801101006, 0x3983801981801181006, 0x3a03801a01801201006, 0x3b83801b81801381006, 0x3c03801c01801401006, 0x3d03801d01801501006, 0x3903881901881101086, 0x3a83881a81881281086, 0x3c03881c01881401086, 0x3d83881d81881581086, 0x3a83901a81901281106, 0x3c83901c81901481106, 0x3d83901d81901581106, 0x3f03901f01901701106]
private def coreWords_18 : List Nat := [0x3b03981b01981301186, 0x3b03a01b01a01301206, 0x3e83a01e81a01681206, 0x3b03a81b01a81301286, 0x3c03a81c01a81401286, 0x3e03a81e01a81601286, 0x3e83a81e81a81681286, 0x3c03b01c01b01401306, 0x3f03b01f01b01701306, 0x3d83c01d81c01581406, 0x3203182202181201186, 0x3683202682201681206, 0x3883803083001081006, 0x3983803183001181006, 0x3c83983483181481186, 0x3e03a03603201601206, 0x3e83a03683201681206, 0x3b03a83303281301286, 0x3c83a83483281481286, 0x3e83a83683281681286, 0x3c03b03403301401306, 0x3d03c83503481501486, 0x3e83d03683501681506, 0x3d83882d82881d81886, 0x3a83902a82901a81906, 0x3f03902f02901f01906, 0x3f03982f02981f01986, 0x3b03a82b02a81b01a86, 0x3d03b02d02b01d01b06, 0x3983803183001981806, 0x3a03983203181a01986, 0x3b03983303181b01986, 0x3b03a03303201b01a06, 0x3e03a03603201e01a06, 0x3b03a83303281b01a86, 0x3c03b03403301c01b06, 0x3d03b03503301d01b06, 0x3d83b03583301d81b06, 0x3f03b03703301f01b06, 0x1801000800004, 0x1881080880084, 0x1901100900104, 0x1981180980184, 0x1a01200a00204, 0x1a81280a80284, 0x1b01300b00304, 0x1b81380b80384, 0x1c01400c00404, 0x1c81480c80484, 0x1d01500d00504, 0x1d81580d80584, 0x1e01600e00604, 0x1e81680e80684, 0x1f01700f00704, 0x1f81780f80784, 0x2001000800004, 0x2081080880084, 0x2101100900104, 0x2181180980184, 0x2201200a00204, 0x2281280a80284, 0x2301300b00304, 0x2381380b80384, 0x2401400c00404, 0x2481480c80484, 0x2501500d00504, 0x2581580d80584, 0x2601600e00604, 0x2681680e80684, 0x2701700f00704, 0x2781780f80784, 0x2801800800004, 0x2881880880084, 0x2901900900104, 0x2981980980184, 0x2a01a00a00204, 0x2a81a80a80284, 0x2b01b00b00304, 0x2b81b80b80384, 0x2c01c00c00404, 0x2c81c80c80484, 0x2d01d00d00504, 0x2d81d80d80584, 0x2e01e00e00604, 0x2e81e80e80684, 0x2f01f00f00704, 0x2f81f80f80784, 0x2802000800004, 0x2882080880084, 0x2902100900104, 0x2982180980184, 0x2a02200a00204, 0x2a82280a80284, 0x2b02300b00304, 0x2c02400c00404, 0x2c82480c80484, 0x2d02500d00504, 0x2d82580d80584, 0x2e02600e00604, 0x2e82680e80684, 0x2f02700f00704, 0x2f82780f80784, 0x3001801000004, 0x3081881080084, 0x3101901100104, 0x3181981180184, 0x3201a01200204, 0x3281a81280284, 0x3301b01300304, 0x3381b81380384, 0x3401c01400404, 0x3481c81480484, 0x3501d01500504, 0x3581d81580584, 0x3601e01600604, 0x3681e81680684, 0x3701f01700704, 0x3002001000004, 0x3082081080084, 0x3102101100104]
private def coreWords_19 : List Nat := [0x3182181180184, 0x3202201200204, 0x3282281280284, 0x3302301300304, 0x3382381380384, 0x3402401400404, 0x3502501500504, 0x3582581580584, 0x3602601600604, 0x3682681680684, 0x3702701700704, 0x3801801000804, 0x3881881080884, 0x3901901100904, 0x3981981180984, 0x3a01a01200a04, 0x3a81a81280a84, 0x3b01b01300b04, 0x3b81b81380b84, 0x3c01c01400c04, 0x3c81c81480c84, 0x3d01d01500d04, 0x3d81d81580d84, 0x3e01e01600e04, 0x3e81e81680e84, 0x3802801800804, 0x3882881880884, 0x3902901900904, 0x3982981980984, 0x3a02a01a00a04, 0x3a82a81a80a84, 0x3b02b01b00b04, 0x3b82b81b80b84, 0x3c02c01c00c04, 0x3d02d01d00d04, 0x3d82d81d80d84, 0x3e02e01e00e04, 0x3e82e81e80e84, 0x3803001801004, 0x3883081881084, 0x3903101901104, 0x3983181981184, 0x3a03201a01204, 0x3a83281a81284, 0x3b03301b01304, 0x3b83381b81384, 0x3c03401c01404, 0x3c83481c81484, 0x3d03501d01504, 0x3d83581d81584, 0x3e03601e01604, 0x3e83681e81684, 0x3f03701f01704, 0x78070068060058040038020018010008000c, 0x78070068060058040038030028010008000c, 0x78070068050048040038030028018008000c, 0x78070060058050040038030020018010000c, 0x78060058050048040038030028020010000c, 0x78070060058050040038030028020010000c, 0x78070068060058050040038030020010000c, 0x78070060058050048040038030028018000c, 0x78070060058050048040038030028018010c, 0xfc1782, 0x4001780f83, 0x17c0fc4003, 0x4040f41703, 0x4044081700f04, 0x4041740f44084, 0x40c0ec1683, 0x40c4101680e84, 0x40c16c0ec4104, 0x4140e41603, 0x4144181600e04, 0x4141640e44184, 0x41c0dc1583, 0x41c4201580d84, 0x41c15c0dc4204, 0x4240d41503, 0x4244281500d04, 0x42c0cc1483, 0x7c0f82, 0x5f80f80783, 0xfc07c5f83, 0x5fc0740f03, 0x5fc6000f00704, 0x5fc0f40746004, 0x60406c0e83, 0x6046080e80684, 0x6040ec06c6084, 0x60c0640e03, 0x60c6100e00604, 0x60c0e40646104, 0x61405c0d83, 0x7c1782, 0x9f01780783, 0x9f40741703, 0x9f41740749f84, 0x9fc06c1683, 0x9fc16c06ca004, 0xa040641603, 0xde80f80783, 0xdecdf00f00704, 0xdec0f4074df04, 0xdf40ec06cdf84, 0xdfc0640e03, 0xdfce000e00604, 0xe0405c0d83, 0x7c1f82, 0x15d81f80783, 0x1fc07d5d83, 0x15dc0741f03, 0x15dd5e01f00704, 0x15e406c1e83, 0x15e55e81e80684, 0x15e41ec06d5e84, 0x15ec0641e03, 0x15ed5f01e00604, 0x15ec1e40655f04, 0x15f405c1d83, 0x7c1f82]
private def coreWords_20 : List Nat := [0x17d01f80783, 0x17d40741f03, 0x17d57d81f00704, 0x17d41f40757d84, 0x17dc06c1e83, 0x17dc1ec06d7e04, 0x17e40641e03, 0x17e57e81e00604, 0x17e41e40657e84, 0x17ec05c1d83, 0x740682, 0x1bc80700683, 0x7406dbc83, 0x1bcdbd00700684, 0x1bcc07406dbd04, 0x1bd40640583, 0x1bd5bd80600584, 0x1bd406405dbd84, 0x1bddbe00600584, 0x1bdc06405dbe04, 0x1be40540483, 0x1be5be80500484, 0x1be405404dbe84, 0x1bedbf00500484, 0x1bec05404dbf04, 0x1bf40340283, 0x1bf5bf80300284, 0x1bf403402dbf84, 0x1bfdc000300284, 0x1bfc03402dc004, 0x1c040240103, 0x1c05c080200104, 0x1c04024015c084, 0x1c0c01c0083, 0x1c0dc100180084, 0x1c0c01c00dc104, 0x1c15c180200104, 0x1c14024015c184, 0x1c1dc200180084, 0x1c1c01c00dc204, 0x1c240f40e83, 0x1c25c280f00e84, 0x1c240f40edc284, 0x1c2dc300f00e84, 0x1c2c0f40edc304, 0x1c340e40d83, 0x7c0402, 0x1ec00780403, 0x7c045ec03, 0x1ec40740083, 0x1ec5ec80700084, 0x1ec407400dec84, 0x1ecc06c0183, 0x1ecded00680184, 0x1ecc06c01ded04, 0x1ed40540303, 0x1ed5ed80500304, 0x1ed4054035ed84, 0x1edc04c0283, 0x1eddee00480284, 0x1edc04c02dee04, 0x1ee5ee80780404, 0x1ee407c045ee84, 0x1eec03c0003, 0x1eedef00380004, 0x1eec03c005ef04, 0x1ef5ef80500304, 0x1ef4054035ef84, 0x1efdf000480284, 0x1efc04c02df004, 0x1f05f080680184, 0x1f0406c01df084, 0x1f0df100700084, 0x1f0c07400df104, 0x1f15f180380004, 0x1f1403c005f184, 0x1f1c0fc0c03, 0x1f1df200f80c04, 0x1f1c0fc0c5f204, 0x1f240f40883, 0x1f25f280f00884, 0x1f240f408df284, 0x1f2c0ec0983, 0x1f2df300e80984, 0x1f340d40b03, 0x7c0402, 0x21b80780403, 0x7c0461b83, 0x21bc0740183, 0x21be1c00700184, 0x21bc07401e1c04, 0x21c406c0083, 0x21c61c80680084, 0x21c406c00e1c84, 0x21cc0640583, 0x21ce1d00600584, 0x21cc06405e1d04, 0x21d61d80600584, 0x21d406405e1d84, 0x21dc0540283, 0x21de1e00500284, 0x21dc05402e1e04, 0x21e404c0303, 0x21e61e80480304, 0x21ec0440783, 0x21ee1f00780404, 0x21ec07c0461f04, 0x21f403c0003, 0x21f61f80380004, 0x21f403c0061f84, 0x21fe2000480304, 0x22062080500284, 0x220e2100200104, 0x220c0240162104, 0x22162180700184, 0x221e2200200104, 0x221c0240162204, 0x222406c00e2284, 0x222e2300380004, 0x222c03c0062304]
private def coreWords_21 : List Nat := [0x22340fc0c03, 0x22362380f80c04, 0x223c0f40983, 0x223c0f409e2404, 0x22440ec0883, 0x7c0382, 0x25b00780383, 0x25b65b80700684, 0x25b407406e5b84, 0x25be5c00700684, 0x25bc07406e5c04, 0x25c40640103, 0x25c65c80600104, 0x25cc05c0203, 0x25ce5d00580204, 0x25cc05c0265d04, 0x25d40540303, 0x25d65d80500304, 0x25d40540365d84, 0x25dc04c0283, 0x25de5e00480284, 0x25dc04c02e5e04, 0x25e40440003, 0x25e65e80400004, 0x25e40440065e84, 0x25ee5f00780384, 0x25f65f80500304, 0x25f40540365f84, 0x25fe6000480284, 0x25fc04c02e6004, 0x26066080580204, 0x260405c0266084, 0x260c01c0083, 0x260c01c00e6104, 0x26166180600104, 0x261c01c00e6204, 0x26266280400004, 0x26240440066284, 0x262c0fc0b83, 0x262c0fc0be6304, 0x26340f40e83, 0x7c0382, 0x29a80780383, 0x7c03e9a83, 0x29ac0640203, 0x29ae9b00600204, 0x29ac0640269b04, 0x29b405c0103, 0x29b69b80580104, 0x29b405c0169b84, 0x29bc0540283, 0x29be9c00500284, 0x29bc05402e9c04, 0x29c404c0303, 0x29c69c80480304, 0x29c404c0369c84, 0x29cc0440003, 0x29ce9d00400004, 0x29cc0440069d04, 0x29d69d80780384, 0x29d407c03e9d84, 0x29de9e00480304, 0x29dc04c0369e04, 0x29e69e80500284, 0x29e405402e9e84, 0x29ee9f00600204, 0x29ec0640269f04, 0x29f69f80580104, 0x29f405c0169f84, 0x29fea000400004, 0x29fc044006a004, 0x2a040fc0b83, 0x2a06a080f80b84, 0x2a040fc0bea084, 0x2a0c0e40a03, 0x2a0ea100e00a04, 0x2a0c0e40a6a104, 0x2a140dc0903, 0x2a16a180d80904, 0x2a140dc096a184, 0x2a1c0d40a83, 0x2a1ea200d00a84, 0x2a26a280c80b04, 0x2a2c0c40803, 0x2a2c0c4086a304, 0x2a340fc0bea384, 0x2a3ea400c80b04, 0x2a46a480d00a84, 0x2a4ea500e00a04, 0x2a4c0e40a6a504, 0x2a56a580d80904, 0x2a5c0c4086a604, 0x2a6417c1383, 0x2a6417c13ea684, 0x2a6c1641203, 0x7c0002, 0x2ca00780003, 0x7c006ca03, 0x2ca40740183, 0x2ca6ca80700184, 0x2ca407401eca84, 0x2cac06c0083, 0x2caecb00680084, 0x2cac06c00ecb04, 0x2cb40640103, 0x2cb6cb80600104, 0x2cb4064016cb84, 0x2cbc05c0203, 0x2cbecc00580204, 0x2cbc05c026cc04, 0x2cc40440383, 0x2cc6cc80400384, 0x2cc404403ecc84, 0x2ccecd00400384, 0x2ccc04403ecd04, 0x2cd6cd80580204, 0x2cd405c026cd84, 0x2cdece00700184, 0x2cdc07401ece04, 0x2ce6ce80600104]
private def coreWords_22 : List Nat := [0x2ce4064016ce84, 0x2ceecf00680084, 0x2cec06c00ecf04, 0x2cf6cf80780004, 0x2cf407c006cf84, 0x2cfc0fc0803, 0x2cfed000f80804, 0x2cfc0fc086d004, 0x2d040f40983, 0x2d06d080f00984, 0x2d040f409ed084, 0x2d0c0ec0883, 0x2d0ed100e80884, 0x2d140e40903, 0x2f980780003, 0x2f9c0740083, 0x2f9efa00700084, 0x2fa406c0183, 0x2fa6fa80680184, 0x2fa406c01efa84, 0x2fac0640203, 0x2faefb00600204, 0x2fac064026fb04, 0x2fb405c0103, 0x2fb6fb80580104, 0x2fb405c016fb84, 0x2fbc0540483, 0x2fbefc00500484, 0x2fc6fc80500484, 0x2fcc0440383, 0x2fcc04403efd04, 0x2fd404403efd84, 0x2fdc0340283]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21 ++ coreWords_22
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 36770304 0 ps39 [] 2673 c39_fullinput = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 36770304 0 ps39 [] 2673 c39_fullinput, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x16c0f409c0940340040d87078, 0x37c31406c3301f81f01b01a88092, 0x12c1242093, 0x14c0941e81e00f00e00980688182, 0x1f41841f80f80e80e061a8, 0x1040f409c09403400461ac, 0x3743043201e81e01a061ae, 0x17c10c33032031851b2, 0x17c11433032031851d0, 0x1f41e417c1a819011010871d8, 0x3ec09407406c0f00b009871e0, 0x14402401c1101081000100008296, 0x154144110070038010629d, 0x174154360340328140629e, 0x1f41e41b417c1a8110108729f, 0x12c12422a4, 0x1e41b418011010810062aa, 0x1fc18c3303203181b062ad, 0x1d018816815815010810072b0, 0x1fc19433032031852b1, 0x3ac3a43b01f01d81b062b8, 0x3ac39c17815815052bd, 0x1b419c1f81d8180110108100058050010b2c0, 0xf80f00c807004852f8, 0x1f01c8198048018534e, 0x1f81f01d80700585367, 0x6c04c3403303180186369, 0x2e405c04c2e82a0068050739a, 0x1341c81a819018812811073b1, 0x2cc14c29028011010003801000093b7, 0xe40840f807807005863bc, 0x40417011009007001063be, 0x3fc3a43a81a819018863c3, 0x16c1641540f41480f80e80d80d00c80b00a0078068060048040028019346c, 0x13c10c054035c20168128120118068060b47c, 0x1c340e40bc347d, 0x1ac1a407434a4, 0x1ac18407005844f6, 0x1bd406404434f8, 0x16c1c0198118048040018750e, 0xec1e81e01a81a01980f80f00e00c0098078068060e536, 0x1f41e43503083005542, 0x3643043f03d83b03306557, 0x1e41b43503083001d06558, 0x7406c0183559, 0x340140f80e80e0078655a, 0x17c134190188180110655b, 0x1f01c8198048018555c, 0x1fc19c128110108555e, 0x1bd4064020356c, 0x1bd406402c3574, 0x1c1e81b81a8188068028757b, 0x1bd0070068357c, 0x15413c1e01c01985580, 0x21c406402c0780705585, 0xfc0c40a4128110108658c, 0x2741f4328128028558e, 0x1fc1f41a41281101086592, 0x1641d01b81a01801201007594, 0x1f81581401300f80e80c8078068048a595, 0x9c06c04c0f80f0559a, 0x1bd406404c359b, 0xdf460406404c0e0070659d, 0x2fc2941b01a0198559e, 0x14c15010806805805000875a4, 0x6040f80e80e045a5, 0x2e41641d80d805855a7, 0x2e416418008000055aa, 0x3dc06c05c03c0240e80b80a085ab, 0x38c06401c00c1e01980e009885b0, 0x29bc05401c35b2, 0x17c12c32031830010065b6, 0x2fc17c3a01a00a055b7, 0x3a40440243d80f80d80c008885bf, 0x15413c1e01c019855c0, 0x541e01a019807802001875c1, 0x64036fa007807055c4, 0x1fc1f0198070058048038030018010a5c5, 0x1dc1cc1800b80a008065c6, 0x1f817825c7, 0x30c0f409c08c07004803001885c8, 0x2e416438018008055c9, 0x10c054024170160158140128110078070060c5ca, 0xec0f009007005804801075cc, 0x2e41f41841640f008007000085cd, 0x5c03c0f00c809807065ce, 0x19c1f81e81e01a806865d0, 0x14c1240fc0dc0a455d4, 0x5401416014011806065d5, 0x6c04c2d82c02b055d6, 0xb40940f00e845d7, 0x14c1440e80b80a055d9, 0x1c340e408435db, 0x1ac1a41e81e045e2, 0x5f80f825e3, 0xcc0bc1581401300b065e4, 0x1f81e81e01d007006865e6, 0x16014814012011806001875e8, 0x3e406418010008055eb, 0x3c43943b035033032065ed, 0x5416014814012812011807806095ee, 0x15c14c0e80b80a055f0, 0x17c1141300b00a009865f2, 0x741f81e835f3, 0x2e41641b00b003055f7, 0x1741641d018818010065f9, 0x17c1641140b00a009865fa, 0x2e41643d81d80d855fb, 0x1781702637, 0x2ec16c3981980985709, 0x14c10c1300b80b00a0670c, 0x2e41641f00f0070574d, 0x12c1300d00b00a0098675c, 0x3c43a4170148110575d, 0x1fc19c14c0e41301281100d00b00a0a763, 0x16c0f405c0340041701581301281101080f80e80d80d00b00a00380113765, 0x2141941180980185768, 0x3e43843d80f00d80b0676b, 0x3ec3843d80f00d80b0676d, 0x16410c1580f00d80b06778]
private def patchWords0_1 : List Nat := [0x5c04c0e80b80a00686786, 0x4c1581401080f00e80b80b00a0070068b787, 0x26c1ec05c0340042801581300d80b0080b7cb, 0x5c04402c15012010007806087f9, 0x2741f435015005057fb, 0x1741241c01a818857fe, 0x4c0241c01a818802867ff, 0x13410c148078060048681c, 0x6c0140f00b00980706821, 0x17c14c10c1000a00980807828, 0x17c1641040b00a00980700580109831, 0x2741f41500d00505833, 0x1bd5be00600584836, 0x1b41840780680605839, 0x1bd4054034024160148128060028983a, 0x2ec16c14c1141040d00c8080070048028010c83b, 0x16c10c054034005c20170160158128110b83f, 0x16c0c405c0340041301281081000f80e80d80d00b00880800480380113847, 0x16c15410c0f41701301281000f80e80d80d00b00a00780680600480280114848, 0x1701581481381100700107849, 0x15c14c1341e81b81a81287850, 0xf41381301281200b80b07853, 0x15412c0541481100700487854, 0x241701581481100700107858, 0x20c18c2f80f80785859, 0x22c1ac2f80f8078585c, 0xf409c1681581301281201180e80b0068028018d85e, 0x26c1ec1580d8058585f, 0x27c1fc320120020586a, 0xf40ac310170128110070028010986b, 0x3140e40c409c094060040018886d, 0x16c10405c0340042e80f80e80d80b0080b86f, 0x5c04e9b0078060587a, 0x3fc39c390128110108687b, 0x3ec06c300180100587e, 0x29b405e9b8387f, 0x1dc1bc1980600480186880, 0x2ec2e02980600480400187885, 0x1c05c180180100085886, 0x1c04025c180180085888, 0x1641541280380280106889, 0x2841641541242e80f80e80d00b00a0078068060028e88b, 0x2ec26c1ec17c12c1141181000f80d80c80b00a0080078068060048028011488c, 0x5c0340042e81581300f80e80d80d00b0080038d88f, 0x15412c0f40e40c409c094140070060040018010d890, 0x2ec2cc0d80c00b05892, 0x1641541700700380106893, 0x24c1cc2e80e80685894, 0x1fc1ac1201181005895, 0x2ec16c15c12c0f80d80c00b0070048028010c896, 0x15414812806004802801078a6, 0x2d41641541442980600400188939, 0x10c148128070060048028018893f, 0x1fc1ac2a02982801281101088947, 0x2241a4108088008595f, 0x2241a42d80d80585963, 0x2241a41580d8058596b, 0x2a01080a0088020008696d, 0x16c0f80e80d80a0088078068058020008b970, 0x26c1ec1480c80485972, 0x10c1580f80d80a00780580208982, 0x2641e43701700705a71, 0x1a01301201000b00a0080078068060aa72, 0x26c2201301201000b00a00808a73, 0x940f80e80680500106a74, 0x3a405c02400c1581080d80888a75, 0xf409c09403401c0041080d80489a76, 0x1541681280680600380280108a77, 0x10c0c409c0941681000d80880800780680600480380280110a78]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x12c104206d, 0x12c104206e, 0x9c0940340044078, 0x12410c2079, 0x1240f80a0088078020008707a, 0x15412c1000b80a0080060040018911f, 0xf4094034004412e, 0x17c0940340041980806182, 0x3dc39c39013812811061a1, 0x17c12c09403400408061ab, 0x16c16012806004804002871ac, 0x12c0941681180f80f00e80c0098078068060028d1af, 0x16c0fc0f40c40340040e80b00a0098a1b1, 0x17c16c0f40ec0340040f80e00c00b00a0098050d1d9, 0x19c17c16c1281080f80f00b00a8098080078070028e24e, 0x2541d41380b80385282, 0x27c22c1081000b80a0088080060048018b292, 0x17c0ac0940340040806293, 0x1e01980e00c80c00a0098729c, 0xfc0f40c40540340040e80b00a0098a2a5, 0x1c0404402432a6, 0xb40940f032a7, 0x16c09c1280f80f00e80d80d00c00b0078068060028e2b9, 0x9c0340040f80f00e80d80d00c00b0a2ba, 0x19c1e81681080f80f0078068060008a36c, 0x17c12c2e02c807806004802883a0, 0x19c17c134190180138100744b, 0x17c16c0940340041081000f80a0080a44c, 0x17c12c0a0098080544d, 0x16c0f40c40340040f80e80b00a0098a46c, 0x2ec17416c1340f00d80b80b0060048040018c487, 0x1d417c17416c16415c13412c0e80e00d80d00b80b00a80780680600593489, 0x17c1140b00a0098549b, 0x1741640f40e40d00a064ba, 0x4040f440834dd, 0x1f41841f807806806064ef, 0x17c16c0f40ec0340040e00c00b00a0098050c531, 0x54044170138110070656f, 0x15413c0600400185571, 0x16c15c17007004801865ca, 0x1ec1d01681581501081000d00b00a0080078068060048f5de, 0x19c13812811010807806805805095e7, 0x400178264d, 0x1f41840680600285665, 0x1f41a4140128108568c, 0x1e41b411010810007806806086a3, 0x2441c41480c804856b1, 0xcc0c43181481401180480400189718, 0x17c1b01981480c80c00b00a0098080070058c743, 0x2ec16c1980980185765, 0x38412c0940340041681180f80d80c00b0b76b, 0x1841980f00b0098078068060028976c, 0x1e41d407003801057b7, 0x16c15c1400c009808067ca, 0x1f41740941981801681281080e80a0098080c7cb, 0x17c10c1400c00b009867cd, 0x1d417c17416413c12405401c0e80e00d00b00a009807807006117d4, 0x1e41842f02d807005867ea, 0x1e41d419c1f807807003877f7, 0x1981800c80c00a00980807805, 0x1981701480c00b00a0098080078068060b811, 0x1bd40f80d80d00780600580488812, 0xf40e41501000d00a06819, 0x12c1000f80f00e80d80d00c00b0078068060028d81a, 0x1ec1cc2d82b00d80b0681b, 0x1f419c17c16c1040340041f81e81801101080b0080e832, 0x17c12c1981800980806835, 0x16c0fc0f40540340040e80d00c00b00a0098c83a, 0x26c1ec2c00c0040583e, 0x1b01980c00b00a00980700480109841, 0x39c16415411c01c170158128110108100070038d842, 0x2e82a00e80d00b80a00600400189843, 0x12c1000d00b80a00800600400189845, 0x16c0f40340040e80d00c00b00a0098050b846, 0x16c0c405c0440340041281081000f80e80d80d00b00880810847, 0x1501000d00a00880806848, 0x26c1ec1700f0070585e, 0x19c1701581281101080f80e8078068060040c86f, 0x1be405403402c025c206888, 0x31c0ac09c08c310128110108888b, 0x2e426c1ec1640f0070688c, 0x2fc17c198098018588f, 0x26c1ec3181180185890, 0x17c16c14c0d80c00b00887896, 0x2ec17c11c2e007806004804001898c0, 0x5401c00c1701381100707927, 0x1ac19c0f80d80d0592b, 0x1be5bf00500484975, 0x1e41dc1d41381101006977, 0x1bf4035c00397b, 0x5c04c0440340069f8050797d, 0x1c0402401dc204985, 0x5404c034005f19c200f80e80c00a8088b9a3, 0x2441c41380b803859a6, 0x260c01c00e62006001069f9, 0x17c17415c15413c1242e80e80d00b80a0078068058050f9fa, 0x5403402c024005c2069fb, 0x39c05c01c01400c15811010889fd, 0x17c16c1140b00a009869ff, 0x1c04025c200e00c00980607a00, 0x29b69b80103a08, 0x16c12c0f80f00e80d80d00b80b00a0078068060028ea76, 0x17c11c2e02c80780600480188a78, 0x2fc17c12c1142c80480280108a79, 0x2241a42f80f80785a7a, 0x2fc17c12c1142880d80c0088048038028010ca7b, 0x1b418c1980c80980800780680609a7c, 0x1dc19c1681280680286a7d, 0x17c12c2e80f80e80a80780680289a7e, 0x1541140540141180606a7f, 0x1fc1a42a82902881201181008a80, 0x17c16c13412c0f80f00e80d80b80b00780680600480400280191a81, 0x3103001481381101081007a82, 0x2e81700f00e80685a83, 0x32c3043101701581106a84, 0x17412c1680e80d00a06a85, 0x1642e80f80f00e80d00b80a0078068060028ca86, 0x22c1ac1700f00705a87, 0x1f41ec1401000c00806a88, 0x17c16c3b01f81e81101081000b0078068060ca89]
private def patchWords1_1 : List Nat := [0xc409c0540440f80f00e8078068060aa8a, 0x3402c0041a81301281000b00a8080aa8b, 0x1f41ac1501000d00800700588a8c, 0x16c1040f00d80b05a8d, 0x3ac05402c0041501000d00808a8e, 0x1040340040f80f00e80d80b08a8f, 0x38403402c0041301280b00a88a90, 0xb40940e80780680606a91, 0x16c1700f00e80c00680407a92, 0x2f42ec17410c0c00880807a93, 0x17c1581400d80c00b00887a94, 0x2441c42f00f00705a95, 0x26c1ec2f00f00705a96, 0x1ec1cc0d80c00b05a97, 0x2741f42c00c00405a98, 0x1680f00e80c00680406a99, 0x16c15c1000c80980806a9a, 0x17c16c1980f80e80980780680189a9b, 0x16c05c0340041701280f80e80b80b00a0098040018ea9c, 0x1a01980b00a00980800780680609a9d, 0x16413c0d80d00885a9e, 0x16c0540340041601401280400089a9f, 0x2fc26c1ec17c0980186aa0, 0x1681500e80d00a00886aa1, 0x26c1ec3701700705aa2, 0x16c154144054034170160078068060048028caa3, 0x17c10c0b00a00985aa4, 0xf40e41401080c00a80887aa5, 0x2541d41180980185aa6, 0x1d41c41701380700386aa7, 0x4c0340241581401080587aa8, 0x1d417c17416c16415c13412c1080e80e00c80b00a80980780680600580400095aa9, 0x2641e41500d00505aaa, 0xf40e41401081000c06aab, 0x1d01501301000d00b0080078068060aaac, 0x1d419c1381281105aad, 0x5401c1381281100286aae, 0x26c1ec1180980185aaf, 0x1d419c0fc0f40ac054140128110108078070028dab0, 0x1b01981801481401181000b00a0098aab1, 0x1ec1842f02d82b00780680608ab2, 0x1601500e00d00600506ab3, 0x17c16c0541701381281101080f80e80c00980780680600290ab4, 0x1ac19c1f80780580506ab5, 0x1ec1cc1581401305ab6, 0x1781680e80780685ab7, 0x17c05403402c0041080f80980889ab8, 0x17415411c0541401281100600289ab9, 0x19c17c16c0340041f81801581401101081000c00b0080faba, 0x541381281100e00c00980600289abb, 0x1bd4034025bf0158140108060058050aabc, 0xf40e40941680e80780680508abd, 0x17c0f40e41400c00b00a80980889abe, 0x2ec16c3b01b00b05abf, 0x16c0ec1701401100f80e00c00b0078070060048010eac0, 0x5404c0440341281101080e00a0098060bac1, 0x17c16c0f40ec0540340040e00c00b00a0098cac2, 0x21c19c2a80a80285ac3, 0x17416c0fc0f40ec0540341281101080e00c00b00a00980780680600293ac4, 0x19c1381281101080f80d00780509ac6, 0x29c17c15411c0f80d00780508ac7, 0x1080f80a00880780200087ac8, 0x17c0ec03402c0041080f80d0098088048bac9, 0x1741601280e00c00a80a00600209aca, 0x29c17c13c11c0f80b80780388acb, 0x14c1181000c00a00980807acc, 0x17c15411c3981281101080f80d0098078050cacd, 0xf408c1701601080e00700600089ace, 0x1d01281080f80d00a0078050028020008bacf, 0x17c16c11c3981980f80e00d0098078068060050038ead0, 0x39c05c04c04401c0141701581281101080f80e00c80c0fad1, 0x17c15411c04c04401c1701581281101080f80e00d00c80c00980780700514ad2, 0x1401080c00a80880806ad3, 0x5c01c0041381280b80a87ad4, 0x39c05c01c00c1581080d80888ad5, 0x1981401000c00b00a0098080078068060048010dad6, 0x1f81d00d80c00b00780680500489ad7, 0x19c0441f81701381281100d80c00b0078068048dad8, 0x1ac19c0f80d00780506ad9, 0x17c16c1543981701401281101081000c00980800780680510ada, 0x19c17c0ec0e40340041701080f80d00c00a80980880800490adb, 0x1f41e41b419c17c1581101088adc, 0x17c16c11c01c3981981080f80e0098078068060050eadd, 0x17c1441141680680500207ade, 0x1e41641500e00d00b80600500389adf, 0x17c16c11c0f40ec04c0340041981701101081000e00c00a00980512ae0, 0x29b41701581100700106ae1, 0x1ac19c1701481100f80d80c00b0078068050cae2, 0x19c144158128110108078068058050008bae3, 0x39c02c01c00c1281080a80888ae4, 0x2441c41500d00505ae5, 0x19c18417411c0ec1e81581401281101080f00b00980780680600292ae6, 0x1c41ac18401c0780700487ae7, 0x1e419c11c01c158128110108078068058050cae8, 0x41581401281080400087ae9, 0x1ec19c1f81581401101081000c0080078070038daea, 0x1bd40ec0f80d00780600580488aeb, 0x3640f40e40dc1701580700588aec, 0x19c04c0440341080f80e0088078070060baee, 0x19c17c10c1000f80b0098088080078068060008daef, 0x19c10c0e41681301280f80d00b00a8068060028daf0, 0x19c2a81301181000f80e00b00a8098080078060028eaf1, 0x19c2f81301181000f80b0098080078aaf2, 0x19c18c0f80e00780700600388af3, 0x1c0042a81a81181000a80980809af4, 0x17c10c1041981800f80a8098088080078028008daf5, 0x1841301280b00a80780680600589af6, 0x19c2f81301281180f80b00a8098078aaf7, 0x19c10c1681281180a8098078068060028baf8, 0x19c16c0940340041801401281101081000e80a0080028fafb, 0x1f41f81e81681080780680600089afd, 0x1f419c1f81e8168150128108078068060028caff, 0x1f417c0ec0940340041680a00809b00, 0x1be41f40341f81e8168108078068060ab01, 0x19c0ec1f01e81681501281101081000f00b00980780680600291b02, 0x1be41f41ac19c0940440341801281101080a00980800780600591b03, 0x19c1740ec0341f01681281101080f00c00b00980780680600291b04, 0x19c1840f00d80b00780680600289b05]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x94034004312e, 0x2d42c42f80b80a8090080078070058a13d, 0x1fc1a41a80d80900880480280109174, 0x16c0e40340041080e80d00880809182, 0xf40340040884188, 0x16c0e40340041080f80e808881ab, 0x1641781681400d80c007806881b0, 0xf403400431b1, 0x4141740f40e41681080e808881c7, 0xf40ac1681500e808861d9, 0x17c16c1140940b0098624e, 0x17c10c0f80a0088078020008825e, 0x3542441c40d41380386280, 0x25c1dc1380b80385283, 0x1fc180120118110108100728e, 0x16c1141700f00e80c8090080068048a292, 0x1840f00d80b00980780680600289293, 0x1f41981801501201081000c0098080a299, 0x17c16c05c05403c16006004802892a5, 0x17c0540141081000d0090088080060a2ba, 0x17c12c10c0f40ec0e40f8090088078068060028d351, 0x1040841681300f00b00680600289373, 0x17c10c0f80e80d00c00a8090088080078028c38d, 0x20c18c1700f0070539b, 0x17c16c0fc0f40e40c0090078068060028b3b5, 0x840f80f0078068060058744c, 0x1be416c11c034178150108078058944f, 0x16412c0940540341801781681301200f00d80c00980880780700612452, 0x1fc1801501201101081000f00c00b0098b453, 0x1fc1981301181080b00980888454, 0x1440ec09c1581281080d0090088946c, 0x39c01c188108088547b, 0x10c168128068060038028747c, 0x1fc0d41301201181000b00a0090088a487, 0x17c16c0fc0f41080e00d00c00900880780680600580480210489, 0x1be4055bf0349a, 0x1fc19c18011010810064b4, 0x1701680f00e806854b8, 0x1e81a006806005003802074f7, 0x29417c16c1140f80e80780688505, 0x17c17416c10c04c060018750b, 0x1fc0d41301201181000a0090088080a51d, 0x27c1fc1280a80285520, 0x17c12c10c0f40f80c80b8098090088080078c529, 0x17c10c04c0f80d00c00b80a0098090088080078068060058050009252b, 0x17c16c1141180c00b00987531, 0x10c0f40e40a42f81680f8090088078068060058050e532, 0x1fc1801101081000b00a00988536, 0x1b01981801501201081000f00c00b0098b53f, 0x1641201000d00b80a00807558, 0x19c17c1141f80f80e8090078068010a55d, 0x19c17c16c0341881801101081000b0088078068060e562, 0xf40f80e8078068060050756e, 0xe40440f80f00d0078068060058958a, 0x2641e41380b80385595, 0xf40ec08c05c168108090078068060048028c5c9, 0xc409405c0440f80f00d0078068060028b5ce, 0x941401301201180b009875d0, 0x1781080f808807800865d7, 0x2141942f80f807855da, 0x1f41a418014010810065e5, 0xd409c05c1501181100a8090078068050028010d5f1, 0xdc0841681601280a865f4, 0xdc0840f807806806065f5, 0x5c0441a01200f80d80c00a00889612, 0x3a40242901900905678, 0x2fc17c10c1040d00c0090088080050008b683, 0x27c1fc1200a00205685, 0x27c1fc108088008568a, 0x1e413c0f40d41d01701601280e00c0070060050d697, 0x1f41f81581401300d0088080078068060048c6e6, 0x4041701680f006856fa, 0xf40e41081000c009008076fb, 0x16c1181000c80c00980807710, 0x1e41d40b80a8090080070058871b, 0x1f81101000f80e00c0090080078068060058050048e71c, 0xf40a4360170160120070060020971d, 0x1fc1941301201185723, 0x1f41f8198140128120118108100078068060c740, 0x19c1940780680505742, 0x1fc1b41801101081006754, 0xf4084068060028575d, 0x214194360160060576b, 0x16c0d41701201081000f00e8090088080078068060048f799, 0x19c1a81900b80a8090088779e, 0x2541d411009001057ab, 0x1f41a41f81801101081000c00b00a8078068060d7b8, 0xdc0840a806806002867d0, 0x17c1681600e009006806002001097d4, 0x1c0c03c01c37dc, 0x17c16c1141580d80c00b077fa, 0x17c16c1141600600400187808, 0x16c1081000c0090088080780e, 0x16c0f40a41281080906816, 0x1be5bf00483829, 0x3740f40e40c40ac160140128883a, 0x9c158128110108090088783b, 0x5403402c005c20160120118883f, 0x17c12c1141301201181000f80a8090078028010d842, 0x2fc17c10c1042900900880808847, 0x1f41f81e00f80e8078068060040984b, 0x2a82880d80d00c00a8090088080068060028c87d, 0x1be405403402dc201401080c00889886, 0x16c15c13c128060048028788d, 0x1e01281101080f80e00a0078060020a8df, 0x1f41d0180150120108100790b, 0x1c0417c17410c025c201400608970, 0x17c12c0ec08c0e00a0080060058038020b978, 0x1fc1e41dc1b01101081000b80b00a0a982, 0x31c0fc0d409c0780680580508986, 0x1f81f01581400d80c0078070048038a9f3, 0x10c0540143701401180c007006099f7, 0x17c16c0ec1601280f80d80d00c0088078060050048028f9f8, 0x1fc1a41801101081006a76, 0xec0cc1581401300c06a7b, 0x17c1141000a00980806aa3, 0x21c19c2f80f80785aba, 0x22c1ac1200a00205ac0, 0x1f41e41800d00880806ac1, 0x17c1141500d00b00a06ac2]
private def patchWords2_1 : List Nat := [0x2a82880e80c00a80900887ac9, 0x17c1641140d00a00500207acc, 0x17c17410c1400600400187acf, 0x17c0f40d408c0341081000f80c00900780680600580500490ad0, 0xf40ec0e41701401280c0068060040028bad1, 0x3bc04c03c01c1481180c80988ad2, 0x2fc17c10c0e80d00c00a8090088080aada, 0xf40ac3601701601280700600289add, 0x1bc18c0e00c80c00a00987ae0, 0x23c1bc1480c80485ae6, 0x1fc1301201181000a80900888aea, 0x3740f40ec0e40ac0680600288af8, 0x19c1a01800d00b80a00807af9, 0x17c1641140f41280a00500280209afa, 0x17c1280f80a80a00780280208afb, 0x2fc17c11410c0a80900880808afc, 0x2f81301201180f80a8090088078028aafe, 0x17416c10c0f42f81f81401180e80c00a80880780680600290b00, 0x19c1201181000b80a8090088078068058050cb02, 0x1f41f81401000d00c0088080078068060bb03, 0x3743603280680600400287b04, 0xcc0bc3783700780700480388b08, 0x1f41a40c00880800680600288b09, 0x1cc1a40d80c00885b0a, 0x35c3783600780680600487b0b, 0xfc0d409c02c1201181000e80a8090088078068058050fb0e, 0x31c3783700780700580387b0f, 0x13c10c1280e00c80a86b10, 0x3740f40ec0d40a40680500208b12]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x7c02c2002, 0xe40340040e80885003, 0x1e41740f40ec02c0680607025, 0x1e41740f40e406c5092, 0x1e41740f40e440df, 0x1e41740f406840e2, 0x1e41741b0130070050040038030028a106, 0xf40f80d0078068060058050048910a, 0x1c240f40e40cc4119, 0x1e41741040f4411b, 0x6c066cb00d00880800780180009122, 0x2ca69b406c06405400c0707160, 0x17c1140dc0cc0ac1000807182, 0x3942740340141701601501301201180a0060c192, 0x3b039817014013012011871a7, 0x3942740143b03981701301201180a0a1ab, 0x25e65e800031d7, 0x2041841780784211, 0x2841041b00b0030521d, 0x1781600e00780605261, 0x1ec1840f00d80b00780680608262, 0x1a41240f406c1f81f01d8140110100a285, 0x13410c0780600485292, 0x1fc18c13012011852a0, 0x1e41740f40e405452a9, 0x17410406806002852af, 0x3643043701f01d81b062ba, 0x3140ac09c09406c04c02c1601400e00d0070c369, 0x1b01880b00880300086373, 0xf40ec08c05404c02c0e006002093b5, 0x1e41840e40b41601501301000d0088080060030d449, 0x1e41741040f404c5455, 0x1bd406405c015c00050048028847c, 0x1e418c070038030547d, 0x1ec1941401301185487, 0x1741640fc0b41000d06489, 0x17c1901600f80e00c0098090040010a4a3, 0x1f41941f8140130118078068060050a4f1, 0x25d40565d83501, 0x1741640d00880805502, 0x1f41981401201181000680600289505, 0x10c034024288188160130118088060a508, 0x2ec2902880d8090088080751d, 0x1ec1f81f0078070058048754b, 0x1e41f01b0070058038030755d, 0x1a418c1f80780700486562, 0x17415411c0541401100600288563, 0x1be41ec0340241f8078070060058048a565, 0x6c0161c00780705566, 0x1ec1941a0130120118657b, 0x1740f40e405c02401c0140680009593, 0x17c12c10002001800065ac, 0x14c1e81b81a818816812875bd, 0x1740f41600e006806004804002895de, 0x17c1541801081000a0090088080078070048c5e8, 0x2041fc1841341f01d01b00f8078070050030028d5fa, 0x38406c06402c0041681601288610, 0x1e41dc1cc2e82b82a06620, 0x2641e41100900105623, 0x1740f41601400e00c00a8080078060050048020d628, 0x1e41a41741240f41f81281108636, 0x160128068060048040028763c, 0x1fc1ec19c1f0070058010763e, 0x1e41900d0090070050038010865b, 0x1741040e80e0068060665e, 0xfc0b41101081000806660, 0x1640ec08c0441781500e00d0078060048b669, 0x1ec1941801401181006675, 0x2641e4100080000567b, 0x40c0ec4103689, 0x2dc15c1a80a80285698, 0x1f41ec1f807806005805004804096ac, 0x1f41ec18c1f807806004076b4, 0xf405c02c1081000e80e006806096b7, 0xac0a40f007807005866e6, 0x1e41740f40e406456f9, 0x2dc2842f80780680606703, 0x17416c1180c80c00980807708, 0x1bd417c0f40ec4100d0078060058048a70d, 0x1e41bc1d80d80d0088670e, 0x2641e41300b0030571c, 0x1e41a41740f41f8140128110108070058040c725, 0xe40ac084078070058672a, 0x1e4184070058030572d, 0x2041bc1841340f41f01d01b00f8070050048040030028f741, 0x1ecc06ded03747, 0x16c15c1000480180006749, 0x2d4154210090010574b, 0x1741441500e80d00a0675a, 0xf40c40d0068050020677d, 0x1f4198180140120118100777f, 0x1741081000d00c00880807788, 0x141a01201181100a0098090078068050b799, 0x17410c0f40ec0e40c0068060050048030028c7a6, 0x17815007806805805004877b8, 0x1e40f4190180110108100080070038a7b9, 0x8c05c02c0e00a008006003802097c9, 0x1ec1f019807004803001877ce, 0xf40841681601280e067d4, 0x5404c04402e9c006067ea, 0x1ec1c419007004801067ef, 0x17c10c1b01a019857f2, 0x1c41941d00e80d00a067f3, 0x17410c0f40e4180068058050030008a80c, 0x17416c14c1f81f01400e8078068048018010c822, 0x2ec17416c14c0780700480180109823, 0x1e41800d00880800700380300109832, 0x2841041d80d80585834, 0x1ec1c81800480180100007838, 0xf404c034150108100050783f, 0x17416411408c1000c00a8080068058050038030020e846, 0x1701080f00880700086849, 0x5c04c078060050030028784c, 0x1f41f81e80780680600507858, 0x10c1500d00b00780500307870, 0x1fc1b40900880805873, 0x1fc1b41740f40e40941280b8078050030008c876, 0x2641e41940ec06c1681301100c00b0010b877, 0x1f1c0fdf203885, 0x29b40540440284886]
private def patchWords3_1 : List Nat := [0x15c1c81b819018011010078cf, 0x1ac06c1e81d01401281080e80d00a0078b8ee, 0x1742001f81f0080070000790a, 0x17c1641b00f80e00b0078060030991e, 0x17c1341080900880806955, 0x2b41341080f80880780087972, 0xec1301280a80480300280108975, 0x1781080880780085976, 0x6c0161c0078497d, 0x25cc05e5d0398a, 0x1741641000d0088080698c, 0x17c10c160060020018698d, 0xf40ec0940b004003001879a3, 0x1ec1e41740f404c1f8150128120110108070058040e9ae, 0x241581401100d80c009005889ea, 0x17414416006806002069ef, 0x29b405404402e9c059f0, 0x1601280e80b80a006004804002899f4, 0x4c16815012010806805079f8, 0xf40c415012010008069fa, 0x1600e80d00b80a0080060048040028018b9fb, 0x1e41000f80e00a8080078060028000aa00, 0xf40ac1501201000806a01, 0x29ac0669b03a06, 0x17c0fc0b40ac1081000a00808a09, 0x2fcc046fd83a6d, 0x7406c0f80d80c05a6e, 0x1e41941f01301201180d80c00b00a0088078070048ea6f, 0xf41581401300f80e0078068060048aa72, 0x1e41841340f4084100070050048040038030028000ea73, 0x32c0f40ac09c1f01980700188a81, 0x17412c0f40e40a05a89, 0x29ac0669b03a8f, 0x17c1341901881805a9b, 0x1f41e40d00880805a9c, 0x13c11c0cc1681080d00a00888a9f, 0x1740f41300b00a80500400300289aa9, 0x17413c0f41681601301280e0050048040030028000eaac, 0x1e41d41681381200d80c00b0088070048010cab0, 0x3540f40d40bc094168138120070058048010cab1, 0x14c13c1300d80c00b06ab4, 0x1cc1b81681381200d80c00b00889ab8, 0x1e41840f406c0040586ab9, 0x1f01c81301201180780700480109abb, 0x1e41c81900700480100007abc, 0x1f41e41741040f41200c00888abd, 0x1e41901880d80900880807ac4, 0x1fc1e41841301280b00a87ac5, 0x6c02c01c0f80d80d06aca, 0x6c02c0140f80e00c00707ad0, 0x6c02c0f80e00d80c00407ad6, 0xac06c04c02c0140e00d00a00709ad8, 0x3141e40941601401300e0060040030aadb, 0x1f41e41a00d00a00806ae7, 0x3140941c01400405ae8, 0x1fc1a41281101085aed, 0x1ec40740243af0]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0xf40ec0b40a44001, 0x17c17412c10c0f40e40a4070058038030010c008, 0x2141942781501481080e80b80b00a0078058050048008f0ed, 0x26420c27807003850ee, 0x6c1100f008007805004800880f5, 0x6c07800800040fd, 0x1e41a41740f4412b, 0x2fc1dc17c1541240f402c0241d01b81b01a01801281101081000a00780514131, 0x16415c1141701681301180e80e0090088070058030010f13d, 0x1e417c1740f40145162, 0x3fc3943a01301201186199, 0x3e83e01201181000f80e80e00a8919f, 0xf40e40141401000e80c00a8090088060040038d1c3, 0xf40e405000800051d2, 0x1d419416014011851d9, 0x540141601401185248, 0x1e41a41740f4178010626d, 0x27c10c0f402c0241781601280e00b80a8010c284, 0x17416c10c0f40042f81f81e01401180e80d00c00a80880800780680600494289, 0x1e41d417c17415c15412406c1a011010810007807005805003001000932ba, 0xfc1b01100f00e80e00b00a809007805805004803001000902c5, 0xe408808005001000800072c7, 0x17c14411406805002062d2, 0x940842f81b01101080f00b80b009807805805004803001000912fd, 0x1fc17c164180170070058010008000a332, 0x1b41941d00e80b80a0078058050048a333, 0x17413c0f40141781681000e0048040000b369, 0x1a417412c0f406c1781600e0836d, 0x1b4190148110108048010008837d, 0x17c10c1b01a01501381301208381, 0x2fc17c12c1140480380280100089388, 0x2fc2d02a01d01b01a018073a4, 0x40c17816816043b1, 0x1e41b411010810053c3, 0x40c1781600e00c8078058040840c, 0x1a41a81880c00a8090088740f, 0x16c15c1200a00980806441, 0xdc0a40f00700480106457, 0x6c014140130118545e, 0xf40cc0bc1401281081007461, 0x144168120068050038020746c, 0x1481100c80a809008064a3, 0x3140c409c09416014013011884ab, 0xf40d41601401280e064b0, 0x16c1440c80a809008064b9, 0x9c09406c0f007054f2, 0x22021816013012011810074fa, 0x1541701300f00b80b009874fb, 0x7406c138120100551b, 0x17ec1f81f01d8070551e, 0x17c10c0f40ec0e40f80c80c00a80900880780700580500410529, 0xf41781600e00c05532, 0x6c0140c00b0098554e, 0xc409c1901601401301181100109551, 0x1e406c150128110108100078058030018b566, 0xf40cc08c138130120656d, 0x6c01c1381101081000007572, 0x2fc2f02d80700580300107577, 0x168160128068058028657c, 0x2141941300b0030557d, 0x37c3143181b01a01986599, 0x1140fc08c0a045c4, 0x6402401c015c2007004875d5, 0x1781681201181000c80c00a8078048040028c60b, 0x21c406400c0584628, 0x1f41740941c01b01981281080e80b00a0098c635, 0x17c05c1201101000e00c00a8060040018000c636, 0xfc0b41101081005660, 0x1440c80a8090088080068050038020a683, 0xf40e41081000c0090669c, 0x1740f40841601280e00c076cd, 0x1cc1c41f816815012003876e1, 0x17412c0d008005000066ee, 0x1f41d41740941b01281101080e80b80b00a009807804801000916f4, 0x1b413c1301100e80b80a0090078058050048030010e6f8, 0x1e418406c1900700586725, 0x17c1141400400300186726, 0xf00d80700580300106743, 0x1e41740f41801401101080d00a0070038030010d748, 0x1e41dc17415c0f41d0180140128110108078070050030f790, 0x17c17414c1441a80f80c00a8070048040028c794, 0x1740f40c41681200e067c2, 0x1140fc0f408c47c3, 0x1fc18c17c18012011867c5, 0xf406c02c0241781601201180e00a807807005805004801107c6, 0x1f41e405000800057c7, 0x6c05c14811810057cc, 0x17416405000800057cf, 0x3b406c03400c1681080e808887da, 0x17c1241b01a01101000a0078030020018b7e5, 0x1e406c1f81e80f80e80d007087e7, 0x641d01601501400e00d00c0078010a7f5, 0x14c1440dc0cc0e857fd, 0x2341b42f80f84807, 0x1741441d01a0180100680a, 0x1ac1201000a0080070058780d, 0xf41c01a81881800c00887818, 0x2341b41080880085850, 0x6c0141601401181000787862, 0x1e41b01a01980e80d00a0070040030018b86e, 0xf40ec0e41601080c80c00a8090088078070040d87d, 0xf40ac1501201005884, 0x1641540700380105893, 0x27817807838b6, 0x2fc2902881a819018818078fa, 0xdc08406c1701381301281180f0078070058c914, 0x40c410168392d, 0x7c024128110108594a, 0xf40ec09406c014594b, 0x29417c1441140f80c0078040894e, 0x8406c0f80f00780700587950, 0x11c1140f41600e0595d, 0x17c11c0900880100086961, 0x6c1f81f00780700580487964, 0x740780083991, 0x10c1680680380205994, 0x1ecc06c04c03c02c005f08078050030a996, 0x1ed5ed80303998, 0x1e418818015011010810079ae, 0x1e41740f41d0150110108070050030a9b1]
private def patchWords4_1 : List Nat := [0x2f9eca406c1601180e0098070018010a9b5, 0x17c11c0a809008808069e3, 0x10c0f40ec1780c059ea, 0x1f41c416815012059f3, 0xf40b40840c007806004079f7, 0x1740f41781600e00c069ff, 0x40c1341141780e05a5f, 0x27c1fc1100900105a61, 0x1ac1a40700584a63, 0x1681380e80b80a80a06a64, 0x16415c2f81b00e80e00b80b00a80a0078070058030ea66, 0xbc0f80d00780580500487a68, 0xbc09c0940780580506a6b, 0x1ac06c120118100078070058050048aa6c, 0x17c1a80f80a80880780280088a6d, 0xf80f00780700580480387a70, 0xf40cc08c1d01b01a00d07a80, 0x1ec1c41d00e80d00a00700480109a82, 0xdc1701381301180f00b07ac5, 0x2f417412c10c0e80c00a80900889ac9, 0xf404c0340d00880800507ad1, 0x1b01701501300e00c00a8070050030aadb, 0xf41a81901881681601200e80e00c0088070048010eae6, 0x1f41e41501201081006af1, 0x1e41a41941a80c00b00a87af2, 0xf40c41681501205af5, 0x1f41e41a41741201081007afa, 0x1c41a41900700480106aff, 0x1f81e01a81681501200e00c80c00a8038bb00, 0x1b41c00f80c00880400087b06, 0x6c0140f80e00c00780587b07, 0x1e41d41101000700580100008b0b, 0x1a41f81d00580500486b0c, 0xfc0941601201180e06b0d, 0x1a417c1b01801101000f80b00309b11, 0x1e41d41a40700580480107b13, 0x9c0941f81e81d05b14, 0xf41601401201180e00987b15, 0xf40a41601401280e06b16, 0x7406c1201000a00806b17, 0x1741341140f41200e06b18, 0x6c0140f80e00c00b00a80708b19, 0x1ac1201181000780700580508b1a, 0x1a418c0780700485b1b, 0xf407406c1781405b1c, 0x4c00c1381301200306b1d, 0x2fc17c1880880085b1e, 0x1140f41601200e00a00987b1f, 0x1b418c0f40a403c1f80f8068058050ab20, 0x1c41f81c80780700500487b21, 0x17c1b00f80b00880300087b22, 0x17c1340900880805b23, 0x10c1780f80c00680600407b24, 0x3c0f80e00c80c00606b25, 0x1941681501301201180f80c0078040ab26, 0x1101080a80900880806b27, 0x17c10c0f80980880180087b28, 0x10c0f41780e00c05b29, 0x29c40f404c0444b2a, 0x17c1881301201180f8090088010008ab2b, 0x1e417412c0f40700580380300109b2c, 0x1bd00682b2d, 0x2fc17c10c0900880800200180009b2e, 0x17c1443901900f80c00900780409b2f, 0x39417c1740f40640141600e08b30, 0xf40f80c80780600500487b31, 0x10c0480380300200186b32, 0x1740f40e41a01681201180d8090088080058010db33, 0x1cc1f80f80d80b80580387b34, 0x1fc1301201180a8090088080030018ab35, 0xf41780f80e00c00880780088b36, 0x1c81301201180f80c8090078048010ab37, 0xfc0f40a41281085b38, 0x10c0f41780c80c00780500488b39, 0x6c1f81681501200f80c0078070058048040cb3a, 0x1fc1f412c1e01681501080e00c00a8ab3b, 0x2f82f00700580480386b3c, 0x5402c1701301180306b3d, 0xf40e40bc0b00580500307b3e, 0x2141600e00d0090070060050038010ab3f, 0x11c0fc0c40a44b40, 0x2782580780700580500407b41, 0x640569b80784b42, 0x6405401c0784b43, 0x15c1201180e00a00980807b44, 0x17c1240900880100086b45, 0x17c2f81301180f8090088078010008ab46, 0x44081701680f00e86b47, 0x5c0041681601285b48, 0x6c05eca80780705b49, 0xfc0f408c1280280100087b4a, 0x17c1280b00a00980280100088b4b, 0x6c04c0780280085b4c, 0xa408c0f80700485b4d, 0xac0a40780700585b4e, 0x27c1fc1300b00305b4f, 0x3740f41801000005b50, 0x2ac18c17c12c0f80880780088b51, 0x17c1041280f80a8080078070058028000bb52, 0x40c1041783b53, 0x1781000800780005b54, 0xac09c0f80780580506b55, 0x27c2140b00a00985b56, 0xac0840900700580106b57, 0x15c1241600e00c80a86b58, 0xf41e01c01a81681501201000e09b59, 0x1fc1ac18c17c1201186b5a, 0x1fc1ac1501201000e00a0098070058038010cb5b, 0xac1601201180e00780700580509b5c, 0xb409408c0f80780600487b5d, 0x1741441300d00b00a06b5e, 0xf402c0241a81781601281200e00a8010bb5f, 0x1fc1301201181000280100088b60, 0xac0840f80780700586b61, 0x1e01a81681601401280700480109b62, 0x5401c1281100480280100088b63, 0x28417c15c10406c148110078070058050010cb64, 0x3ac02c1a01200a05b65, 0x18406c1681601381301281201101080e00a0078050008fb66, 0x2741f41d41841501000500008b67]
private def patchWords4_2 : List Nat := [0x1e01601281180e00a8098078058050ab68, 0x1e01601281200e00a80a00700589b69, 0x15c1600e80e00c80a80a00988b6a, 0x2f41741541040d00800500008b6b, 0x1841e01681601281101080e00a0098070058010db6c, 0xf41e81e01c01a80e00a87b6d, 0x17c0f41e81e01c01a81701201181000e0078070058050fb6e]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x6c0082008, 0xf40a43801e01681601281200e00c0078070058030e06f, 0x6c008207c, 0x7c06c20ed, 0x1e40f406c0041501381200e00c0070058038010d0f5, 0x1e413c1040f4054078070058048030a0fa, 0x21c406e1d805840fd, 0x6c04400407002850ff, 0x12c0fc0ac0a04107, 0x1c41741440f00900700107124, 0xe40840700580300106131, 0xf41e0160078060058050030010008a13d, 0x1ec184070058030517b, 0x12c0ac06c004070028618f, 0x1fc17c17412c06c0041801000e00d00b00a80a00700600500480292191, 0xf40d40f80780600406199, 0xf406c0540440041e01501401201181000f80e80e00d00a0078070058048011519f, 0x16c0cc0a41e01781601401281201000e80c008807807005804801121a2, 0xd40c407003803001061ad, 0x12405404417007005804801081c7, 0x2f42840e80e00a851c9, 0xf408416816012851dc, 0xf41780c008807804000871f2, 0xd00a80a0098080070058028820b, 0xf41701381200e0070038030010921d, 0x13c0541e01701300e0078070058030a224, 0x2f02d80780700580300107225, 0x1140f80b0090078030010722c, 0x27c1fc308108008525f, 0x2141941400c00405267, 0x1a81801201000d00a0088080070060048040038030028011026d, 0xdf460404c0f80e00c00780700409280, 0x1ac17c10c1000780700580508284, 0x1141400f80c00b0078040030829b, 0x154144070038010529d, 0x1040f4178329e, 0x1a80f80d00a8078070058050048028a2a2, 0x17c1040e80e00a807005803082a4, 0x38406c06402c0041e81e01a882a8, 0x1a41e016014012807005804801092a9, 0x15c1381200e80b80a008072ba, 0xfc0b80a803803002801072c0, 0x1c41a407004801052c5, 0x1240f408c178078058048030010008a2d0, 0x1ac12c1780d807805862d1, 0xe41781100f80c007805004001092fd, 0xfc09406c1301201180f00708333, 0xfc0dc0840540f0078070048038030a33c, 0x2840e80e00a8078070058030010933d, 0xec0c4148110100080635b, 0x1fc1f01d8070058030010735d, 0x17c164104070058030636d, 0x6c1f80e80e00b80a80a0070060058050048028d373, 0xfc0dc0ac128098078070058050028a375, 0x2141942b00b0030537d, 0x2a040fea083388, 0xf40ec0941401181006389, 0x1ac0ac0f80d00a0078070058050938d, 0xfc0ac06c0041000f0098080070028a39d, 0x15c1101000c80b809008073a3, 0x15c13c1000c809808063b4, 0x36c0ec0dc0c40b405804003083cd, 0x6c06402c0041000e80e00a8080070058b3ce, 0x32c0fc0ac078070058050048038030010b3d4, 0x1ac17c114100078070058050840c, 0xfc06c1700b0070030018010842c, 0x32c0f40dc0ac078070058030010945d, 0x1fc0fc0d0078070058030028010946b, 0x1a41741241a8078070048010847e, 0x1c0042a81a8120118100098080078070058c482, 0x1f41ec19c17c15c1341e01a8140128a484, 0x1ac0d00a00980800700587485, 0x2f82f00f80e80b8078070058048948b, 0x16c1040700580305491, 0x16410c0f41200e00700380300109498, 0x27c22c2a0298280218649c, 0x1701301100f0070030010749f, 0xac06c0041000f0098080070048028a4a5, 0x17c15c3a81a80a8078070058050040a4a6, 0x37035807807005803001074b2, 0x540441a80f80d80a8078070058048030028010d4bd, 0x1e01c81a819816014807805805094dc, 0xd409c06c0f007003801074fc, 0x1941e01a00e80e00a00987500, 0x17c13c1281080c00a8088070048030028010c506, 0x6c0f80f0070058048650d, 0x1741641141301200b80a0080058050030b526, 0xf40d80b00580500400307527, 0x17c1701580700580300107529, 0x1041600e80e00a8070058030852d, 0xdc09c06c0f00700380107538, 0x1f41e01a01681501201000e00c00a8070058c54f, 0x6c1f81e01681501200f80e00c0078070058048d556, 0x18c17c1340f80b00880780300089575, 0xf40ec1401181000986576, 0xf406c02c380180100078070058050040030010d577, 0x17c1040b00a8030028658b, 0x38412406c02c004168160138859d, 0x1f41ac0d00a008007005875ba, 0x17412c1000d00a008065bb, 0x22c1ac1580d805855bc, 0x1ac0f40cc08c1101081000e0098078070058050d5c0, 0x12c0f41a81780f80e00d00a8078070058038030028010f5c3, 0x1140fc08c35c4, 0x1c018814012810810007005885c8, 0x2fc2ac22c1ac06c07005804803895d1, 0x29417c1641140f80e007806085d6, 0xf40ac1781280f80d8078060058048038030028010e5d8, 0x27827007807005804803875df, 0x1fc0fc0a41201181000a8030028010a5e8, 0x1681601281200e80e0078070058960c, 0x17c17415c12406c02c004168160138080078070058e640, 0x1fc0f41e01a01681501381201000e00c00a00700580480380111647, 0x1fc1940fc1201181000a80300289648, 0x1240900880780100086668, 0x3783700780700580480380300109674, 0x1f41ac12c1501080700587681, 0x1141581300580500400307695, 0x1501100d0090050010669d, 0x17c10c0dc0ac1000a008076c6]
private def patchWords5_1 : List Nat := [0x1ac1a01201180e00d00a0098070038010b6c9, 0x1e01a81601000e80e00a8080070058030b6ce, 0xdc08416816012856e2, 0x1dc1e01a00e80e00a009876f2, 0x17c17410c1200e00a009876f4, 0x17c1040f40ec0dc0d007805004896f8, 0x1741640f40e4080570f, 0x1381201100b80a80a00900808713, 0x1781280a8078028571f, 0x15c13c128060048028672c, 0x1741440e80d00a0575a, 0x12c0f80e80d00a8078070058050048028b75f, 0x17c17412c1141500a8078070058050030028c761, 0x17c1381280380300280107790, 0x1c419416815012007003801087a9, 0x1781300b007803057b1, 0x1741141c00f00c009007004001097c0, 0x2e417416413c11407003801087c3, 0x1e40f40cc08c1b01a00d00b887c6, 0x2fc2ac1a019818057cb, 0x1840f408407005803067d4, 0x1ec1c407004801057ef, 0x15c13c0e00c809857fc, 0x28417c17415c104078070058880f, 0x54044170110070058048010881f, 0xf00b80700380300106820, 0x1840e80e00a8070058030782a, 0x17c02c01c1a81981801180a8098080a835, 0x184168160128070058030783d, 0x1301080b0088030008684a, 0x2f417416c15410c0e80d00888854, 0x1a41740f40e00c00a8070058048010a857, 0x16c1440700480105865, 0x1d41c40700380105867, 0x3040fc0dc0840780700580500409874, 0x1440f40c41200700480380108875, 0x1e81e01a81a00e80e00780700589876, 0x1ac1f81e0160120118078070058050a881, 0x17c1140dc0ac1000800780700589883, 0x1e41740f406c0041401101080d00a0070058038010e8ec, 0x15c13c0dc0bc0985914, 0x1ac1f81101081000e00b00a0098078070058050d918, 0xfc0941301201180986934, 0x1341140f41200e0595d, 0x17c10c0dc1000a00980807996, 0x32c0fc0dc0ac07807005805089ad, 0x38406c02c0041681280e80a889b0, 0x1e41740f406c0041200a008005899b1, 0x17c17415c38018008007807005899b2, 0x2ac17c15c12c07807005805004099b3, 0xfc0b41101080f001000879b4, 0x12c1000d00a00980806a20, 0x1ec1d41ac0700480300187a21, 0x1dc1cc1381200b80a06a6b, 0x1e01c00f80e00c00a80987a80, 0x1e40f406c0041a0150138120100058aa88, 0x12c11c0780580505aaa, 0x2f80f80f00e00d00780700600509ab1, 0x1780f80e00d0078070060050038010aabd, 0x1e01a80f80e80e00c80c00a80989ae0, 0x2fc0f80e00d0090078070060050038010baff, 0xbc04c0f80f00e0090078070050040038010cb15, 0xfc09c06c1101081000f00800709b2b, 0x1540e00d00900700600500380109b36, 0x17c0e00d0090078070060050040038010bb37, 0xdc1481201181000980807b3f, 0x3ac02c02401c0040a00980808b44, 0x1f41e41b40900880800700580309b70, 0x1140fc1200e00a00980580500309b71, 0xdc06c0f80f00700486b72, 0x1f41e41f80b80a0080078070058050048030cb75, 0x1f81d00e80b80a00780580500489b76, 0x2fc2341b417c0880086b7a]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x1240f42009, 0xf40741781404025, 0xf404c010302e, 0xbc0641f81c00f80786034, 0x16c1041400d80c00b06070, 0x37c124310308110100607a, 0x1f41a414c14409c1981801681181101000f80f00d80b0088019107b, 0x64020207c, 0x6c0040700284092, 0x1440f40540441f805804870f5, 0xf41780a007004850f7, 0x3a41243a838814011060f8, 0x40c17816806840f9, 0xf415012005003002000070ff, 0x1ec40f405404c0680600580300189113, 0x1640f40ac3700f80c0078068060040028b114, 0x1840f40c42a01f80f8080068020000a116, 0xf404c160070068060058040038030a131, 0x1bd40f4054044078070048713d, 0x32430c0780700485152, 0x1a41240780700580480107154, 0xf40ec0a41784183, 0xe40bc1f81c00f80780580108188, 0x17c0f40e40f80d0070050040038030020b18f, 0xf405c0540440240780700488191, 0x1fc1e00e00a80980600280188196, 0x29ae5b43c40f40c40540443a00a0048a19a, 0x1e4180150110100050010000819f, 0x38406c06402c0040e80e00a881ad, 0x17c1342d00f80d00b007805003091bc, 0x17c0f40e41081000f80d00c0088070050040038030e1c3, 0xf404c070068060058040038030008a1f2, 0x1741541e01c01a814061f3, 0xbc06c0640040f80e00a8070038010a20e, 0x1040f406c064054004080070038010a20f, 0x1ec1f01900700580480107238, 0xf41501401080880500400088260, 0xdc0cc1681501200d06268, 0x21de1e0028326d, 0x3681e81b01981180d80c00b0088068060048028018e279, 0x240160140130090088080060040030a282, 0x1fc1b01a01981301280d00a0080070040030028018e285, 0x17c16410c0380300206286, 0x1cc1c01a80c00b00a80887294, 0xbc06c0640041800f80e0070038010a2ad, 0x2fc17c12411c0b00a009808082bb, 0xf40b41101081000f8080068060048a2bc, 0x37031007807005804803803001092c0, 0x1e41f007005803803001072c7, 0x12404402400c1780a80a004882d0, 0xf417812807802800062dc, 0x5c04c0780104332, 0x3640f40e4078070058038030010933c, 0x1040f406c0640540d0088080078070038010c35c, 0x248218060048018000636b, 0x1ec1840841f81f0078070068060028a36f, 0x14c0dc0cc1d81c01881087370, 0x224214248078060050048737a, 0x15c13c060048018537b, 0x1741041681200e80e00780700589382, 0x2fc17c1b00b00305393, 0x15dc1d41ac06c0700480300188395, 0xac084078070058539d, 0x2414012811010802800873b2, 0xf405404c07006005803803083b5, 0xf405c05404c0141080f8080068020a3b8, 0x1bc0d40c41f81c0150140078060050040b3bc, 0x17c17415c1243a01a00a0078070058a3c7, 0x2f417c11c2f80f80e80d0088080078060048040018e3c8, 0x1040f40ec0f80d007805805004893cb, 0x154144130070038030641a, 0x1e41cc1bc1880d80c0088741f, 0x1ec1c40f00c80905425, 0x40c1740f40ec1081000c00888437, 0x31c09c1e8168068543b, 0x740042446, 0xf41501201000e0080078060040030020018c455, 0x1fc1241100900880800300200189468, 0x18417c0f40141f81100f80b0068060050048c46a, 0x17c1280b00a8090088030028846b, 0x17c1300f80b0080068060030000947a, 0x1a4174124158078070048010847e, 0x1a41e0148128110108078070060058040b47f, 0x2fc2901d81901800e80e00a8058010000b486, 0x6c0f80f00a009807005804002894a5, 0x3a404402c02400c14012810884a7, 0x17c39038838033032031810084bf, 0x6c014078070060058048040030028a4d4, 0x16c1101080d809008808074f5, 0x3740f40ec06402c02400c3801e81e01a81000e00a80700380300112506, 0x3a412402c02400c1100487511, 0x3340f40ec06c0640043801e81e01a80e00a8070038010f514, 0xf4170088070068060058040038030020b527, 0x1e41740f41800d00a0080070038010a52d, 0x1440cc0bc3701701480d0070050048038b52f, 0x1e40d00880800700580380300109532, 0x3a404c0240141701481281108543, 0x17c1243a00a00780700580480109555, 0x17c17412402c02400c1a01400a0048038b564, 0x2fc2e42f0078070058038030010956c, 0x2041843f03701700706573, 0x1b01a01980e80e00d00a0070060048040030018d57a, 0x2fc17c12411c030020018000859d, 0x3ac05402c0240040d00a0080859f, 0x1241100a809008855a0, 0x3a412404402400c11004875a2, 0x2041842f80f807855ae, 0xf40e41e81d01a01401081000a095be, 0x1b411010810007806806004885c2, 0xf40e40d0080078070060058038030010b5c3, 0x40417c0f40e4080060048040028018a5d1, 0x6c0540e00c80a802801075d8, 0x40c1741440d00a055e0, 0x1a41e012811010807806004804095e1, 0x34c3341601300f80e0078060048030a5ea, 0x31437836007806806004075ec, 0x1e40fc0f401445ed, 0x10c05c02c1301180b80b00a8060018a5ee, 0x10c1301280b80b00a8070060048028018b5ef, 0x1ec1f81181000f00d80b0090088078068060040018000f5f6]
private def patchWords6_1 : List Nat := [0x4041701300f00d80b006804801895f8, 0x1740fc1600d00a8080078070060058050040030028e60b, 0xf40f80e00780680600407625, 0x640140780584628, 0x1ec0e40041681300e80b0088068962c, 0xfc06c1701181000f0080070030018a647, 0x10c1180f00a00700600200188648, 0x2e417416415c0780700580300109652, 0x1741e00e0070060058050038030010a65b, 0x2f81000f80800780006669, 0xf40e40700600580380300108697, 0x11417013807003803066a2, 0x14412407004801056a5, 0x1ec1f81501201000f00d80c00b00a808807806806004801106a7, 0x1e41bc0d80d008856a8, 0x2fc17c10c03402401c188130118088a6aa, 0x17c1241380b80a809066ad, 0x14c13c0d80c008856c9, 0xa40340040e808807806806002896ce, 0x1440f404c04416812007876e3, 0x31c0a409c0540440f0088068048038a6f2, 0x14c12405804000856f9, 0xf40e415010810056fb, 0xf4085be01081000680607701, 0x31c368338068038028670e, 0x31c09c1701680f00700687721, 0x3a405c0440240f80d80c00888735, 0x16c144118070048018675f, 0xcc0c41681381205761, 0x2fc17c14c0dc0cc06c05c04403c0241d81c01080e80700490773, 0x1dc1841e80680600286790, 0x8c0f009007004803801077bb, 0x9c09406805001057d5, 0x1c0c01c00dc2002001067e2, 0x1fc1241e011006002001877e5, 0x1c41940e80d00a057f3, 0xb409407806806057f8, 0x1241301180700400300187811, 0x33c0e40cc0bc09c0600480188812, 0x16c1341000480100006817, 0x2041840f80f0078070068060881c, 0x10c1400e00c00b0098078060882f, 0x17c1141000200180006837, 0x5c04c0d00a00800780500300209846, 0x1041780e00780605850, 0x19c1c01b01581401301287851, 0x1b41940f80e00780606860, 0x2fc17c10c05c0442901500d8090088080078068060e861, 0x1241140a0078070058048020010986f, 0x1841f81c80780700600487878, 0x6405c078010487c, 0xf408407c060487d, 0xf40e4080078070060058038030010a885, 0x2fc17c1800800005889, 0x2241a4310110010588d, 0x1cc05c03c1f81f01e01d80f80009891, 0x15e41dc1cc18406002868ec, 0xec0dc04801800058fc, 0x2a417c174124070058048038891d, 0x1f41e40f40a40f80600407920, 0x1740f41e00600500080007923, 0x17dd5e418406c05c1e00607925, 0x4041e40f4068493a, 0x2f41741e80e8068593f, 0x37c3343101101081006950, 0x6c05c026cc00780700600108961, 0x17c0e80e00a80800700580300009969, 0x4040f40e41684982, 0x16c1701100700580480180108983, 0x6c05c0780700600200107987, 0xf40ac0800500200006990, 0x3740f41d0150050599b, 0xf40f80d00a006805004803002099a4, 0xf406c04c0141781400f806089a6, 0x1d41f81c807807006004879a8, 0x17c1241e01a01100f80a002001899af, 0x2a406c2f82f007807004802001099c8]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xf41782025, 0xf404c202e, 0xf40202031, 0x740442032, 0xf40e00783036, 0xf4100078303e, 0xf406c02c1700e80780600308042, 0xf40a41700e80a8078058040018010000b050, 0xf40540440780600580307061, 0x2041841280a80285069, 0xf41801180f8090078010000806f, 0xf402c1a81281080a80a00788070, 0x1640f405402c1700a80a0078010000a0b1, 0x17c11405402c17003060c9, 0x1841740840241e01a81000e80e00a8078060000d0db, 0x1bd402c025be040de, 0x1bd5be005830e1, 0x7406c1f806004850ea, 0x17c10c17007003001860eb, 0xdc0e00a806806004802870ee, 0x1ec1c41f807807004860f4, 0x1040f406c06405c1700a807880f7, 0x5c04c00407806005003070f9, 0x2041841680e806850ff, 0x1e01800e00800600006102, 0x29b40f40ac06c05c170130078038030a112, 0x1f41ac1501201005113, 0x2041843701700705116, 0x3740f40e40ac068060040028811d, 0x1741e01200e0070060058050038030020b131, 0x1e41d4170110070010614f, 0x74024078315c, 0x174164120050020000616b, 0x26c1ec3401400405183, 0x29b4164170110070038010718f, 0x7c04c21a2, 0x17814806005004851ea, 0x6c0141f01b01980706218, 0x178118098018422d, 0x1ec1cc17416c1000480180100009259, 0x17c0f80a0088078020008725e, 0x22420c2480780700486275, 0x17c0f80a00880780200087291, 0x4c0e80d00a0088068050729e, 0xec0b41481100a808062a1, 0x1741281080e80c00a808872ad, 0x2fc17c1a80f80a80a002802082bd, 0x17c1041400c00b00a862c6, 0x1f41a40c00a808852d1, 0x1b418c0f80e006052dc, 0x1a41a80c00a80880780700480109378, 0xf40e406c01c0700600580308379, 0x1f41741e81e01201000e80e00a8060a390, 0x17c16c11404003001863bf, 0x32437034807807004801073c2, 0x1f41a4180140108540a, 0x74014240b, 0x1a41941e00780600406455, 0x1a41f81e0078060048040745c, 0x2fc2a41a8190188545d, 0x1041080e80a8088070058030847a]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0xf41001, 0x6c0782004, 0x1fc1281101080b00a00980808007, 0x9c02c0780480185008, 0x17412c0500200005009, 0x17416c0e80c0068040600d, 0xfc02c024098080078070050048038030010c00e, 0x2f417416c1240e80a00680208012, 0x17c17412411c02c00c1281101080f80a0078058048e013, 0x17c09c0141101000780480188015, 0x10c0fc0943018, 0x2c0041780e80b00a8080078048901a, 0x1000f8080078060000601c, 0x2c0240041281201000a80a0080070a022, 0x1ac1f80a00980800780700580509024, 0x17c12411c1101081000f8078060030020018000d025, 0x3040ec0ac0843381681381288027, 0x17c1700b00800700300007029, 0x17c09c0941101000f8078048018902a, 0x2741f4100080000502e, 0x17c1101000f80a80900780280109030, 0x1a41401281101080f80787031, 0x13c10c1180600480186033, 0x2f41741241281101080f80a0078020a036, 0x641301280f80d0078070068048028a03d, 0xfc0e4084070058030603e, 0x2741f41600e00605042, 0x1c25c300e83049, 0x1fc17c0f80b0080078030000804f, 0x2741f41800e00800600007050, 0x1000a80800700280006051, 0xcc0a41581401080d8605c, 0x17c17416c14c1281101080f80d8078048020010d05f, 0x17c0f80a80a00780280207061, 0xfc0dc09c120118100078058050040018b069, 0x4041700d8068058048018706a, 0xdc09c0940541101000f8078048018a06c, 0x2f417414412c0c00a8040028806e, 0x17c11c1100a8090088606f, 0x1701100700580480380107070, 0x1701180e80d80b00680480188084, 0x17c17414c1241281101080f80d8078048020010d092, 0x17c1341f80f80c00b0078048040030a0a6, 0x15412c1140e007006060b1, 0x17c11402c1000f807801800080c9, 0x2741f430010000050db, 0x1fc1201181101081000b00a8030028a0df, 0x1701100e80b80a007005804801090e2, 0x1f41280a809807807005802801890f3, 0x1b01681501200c00b007004003090f5, 0x17412c0a808007002800070f6, 0x1fc17c3001000f80b007803000090f7, 0x17c12c0a809807807005802801890fa, 0x3ac3a038015012011810070fb, 0x3ac03402c0140041501201181000d80b0090c0fd, 0x17c17410c0600200186102, 0x1281000a80800280006103, 0x17c11c1100d80900880680380289104, 0x17c1741240cc1101080f80a8078020a108, 0x17c12c1300300200186109, 0x1cc19c1681501381200d80c00b0088a10a, 0x2741f4340140040510f, 0x1f41a41801681281101080e80900880800780700600580480400300193112, 0x1fc1801281101080a00980808114, 0x1ec19c1f80780700580480408115, 0x1fc17c3281281101081000f80b0078030028c116, 0xfc0e408c1381301206119, 0x1fc180130120118090088080811b, 0x1541140c00b0098018611d, 0x12c11c1780f80d80d0611e, 0x17c0dc0cc09c0f8078028020811f, 0x1f41d41401280400286120, 0x13c1201000d00a00980807122, 0x11c1141780780505124, 0x2f42f82d80f80d80d00c0712a, 0x1140fc0dc0cc0ac100612b, 0x21c19c1280a8028512f, 0x2741f41400c00405132, 0x2741f40ac0841281000280008137, 0x1f41501201081000e00a8060028913d, 0x2ac17c17412c0700580480388142, 0xe40dc09c1381101000907146, 0x1fc1b01281101080b00a0098814b, 0x2741f4320120020514d, 0x1741041200e80e0078070058814f, 0x3242741f40a41400406154, 0x11c1781500f80d80c00b00a8090078070028010d155, 0xe40900700580380106156, 0x1fc1841281101080b00a00988158, 0x2341b4100080000515c, 0x1141780f80c0090078070040010915d, 0x1fc1281101081000b00a0098815f, 0x1541141180600400186160, 0x1f41681501201081000600400289161, 0x21c19c1500d00505162, 0x11c1041700e80680480400180009164, 0x1f81e0168160120078070060048040a169, 0x1b418c168160130120118078060048040b16e, 0x12409c0941181101000f8078060048040018c170, 0x1701280a80700285172, 0x17c1140ac1000d80b0098078070060048028018010000f173, 0x1fc1a40d80900880480280108174, 0x2a0c0fc0e40c40bc086a500d80d00b00a8090c175, 0x5c03402c01400c1b01701281101081000e80b00680480180011176, 0x3001781000780005177, 0x1f41840e80e00a85182, 0x17416c11c0cc1281201101080f80d8078020c183, 0x1981681501200c00980700400189188, 0x1741541141300c00b00a8718e, 0x1541140e00a8070060028718f, 0x1fc19c1681281080d80c00b0048028010b191, 0x1f41f81681501201000c00b00a80900880780600480280110196, 0x27c1fc3281280285198, 0x17c1741241281101080f80a0078020a199, 0x19c1681381281101080f80d80d0068028b19a, 0x2741f41200a0020519b, 0x1741401281101000f80d80b80b00a0078060048040028019019c, 0x1740cc1281201101080f80e8078040020b19f, 0x30411c1140cc0840141780f807891a8, 0x3001000f807806000061a9]
private def patchWords8_1 : List Nat := [0x17416c16412c1f006806002881ad, 0xdc09c1181101000a8090088068060048028018d1ae, 0x9c0940f807805051b1, 0x1f01681381200d80c807005804891b2, 0x1241e01981100d80c0088078060048020018c1b6, 0x37432c31812011810061b7, 0x1841b00d80b007806002871c3, 0x17c17411c1981801401100f80c0078060048040028018f1c4, 0x17416c15c12c180120118108100068060048028018e1c7, 0x17409c1281181101000f80d8090078060048040018e1c9, 0x17c11c09c1101000f80d80d0090078060048040018e1cb, 0x17c17416c12c1181101000f80d809007806004804002801901d2, 0x16c0cc0b41101080f80d8090078060a1d3, 0x1681501201181101081000f80d8090078060048040028f1d4, 0xcc0b41101081000f809007806091d7, 0x3940141b01300b051da, 0x1f81f01b01801381201000d80b0078048b1db, 0x1b01501201000b00a807003002891dc, 0x28c17c17414c10c07804871dd, 0x17c10c0242881b01601501381201180b0088078060048f1de]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x780182000, 0xfc0b41101080100086001, 0x17c11c08c198170168100098078058a008, 0x14c1240dc198170168128108098080068058050038020f012, 0x11c0cc1781101000980780600489013, 0x1701281000f80780600280008015, 0x1b417c1341981100f80e00c8098080078060c01b, 0x21c19c1080880085025, 0x3081701080700085027, 0x16c1041701100d8078060702a, 0x17c11c100090088068038028802c, 0x17c17416c11c0cc04c0f8078802f, 0x30c2741f408c1200206033, 0x1f41e4150108100504a, 0x1741f81f00e8078058048706a, 0x2a040b8078038406e, 0x1f4150120108100068060040028907b, 0x10409c1100780600286084, 0x1ac198120118100070058708c, 0x2fc17c0f80800780600007092, 0x1f41f81d015010810007806004090b4, 0x1ec1e41681601580d806806005890c9, 0x1fc19c1301201180a809008880dc, 0x2a417c17415c12407805870e4, 0x2ac17c17415c12c07805870e5, 0x3ac02c02400415012011810080e9, 0x2800f808007806000060ea, 0x29c11c19009001050eb, 0x17c11c0fc09c40ec, 0x1f419c1901401281101081000b80a0078060038020e0f3, 0x5c04c00407803050f9, 0x1f418416816006806060fa, 0x1741241a81881681080c809080fb, 0x30408417016806850fe, 0x19c11c168128110108078058050008a0ff, 0x1f419c1601301281201181000f80a8078028c101, 0x19c1681501281201080f80d80c00b0068048028010e108, 0x31c09c1701080700086109, 0x17c11c0fc0a4410a, 0x27c1fc2a80a8028510d, 0x2ec2741f416c10c0fc2801701300e00b8090088060e10f, 0xec0341901681101000d80b0078060010b115, 0x17c1240a80900885117, 0x17412c1680680500206119, 0x17c17415c3a81a80a8078058811a, 0x1ec19c1f8078058040611f, 0x2ec16c0f8080078060000712a, 0x19c1140fc0dc0cc120118100090078058050c12b, 0x17c1041681480a80680480300289155, 0x17c1740cc1401101081000f8098078060058050048e16b, 0xec0900700580480106176, 0x17c16c1140cc1180b00987183, 0x17c17411409c1f01500f8078048010a19a, 0xcc09c08c13813012061ae, 0x12c0941681180f80e80c0098078068060028c1af, 0x17c14411404401416806871c2, 0x1f41741f8180168128108100078060040028c1c4, 0x17c12c1a81301201180f80a8090088078028c1cb, 0xf80d807807005851cf, 0x1f419c138128110108100078060050a1d2, 0xcc0b41101081000f807806081d3, 0x17416c1641f007806002802081db, 0x17c12c2e02a807806004804002891df, 0xcc0b40341000f807806071e2, 0x2f02281a80e80a806802871e3, 0x2ac17c17412c0f807861e6, 0x2f01680e806841f2, 0xd80b00700580305202, 0x1e01a80d80c00b00680600480289206, 0x17c16c1140fc0cc1401181000989208, 0x19c1381281101080d80c00b0078050048b20e, 0xdc0cc1201181000f8098078060920f, 0xf80c80700484210, 0xc80980700480185219, 0x12c0fc0ac321b, 0x5fc600070321c, 0x1f01d80d80700585224, 0xf80b80780700385225, 0xb80900700380105226, 0xc8090070048010522b, 0xb0098070030018522c, 0x1f01b00b00700305232, 0xb80b00700380305238, 0x1701580d8070058523d, 0x3f83f03b80f80b85245, 0x2f02d80d80700585246, 0x2f02c82900c80905247, 0x3f03901f01900905252, 0x3f03d83b00d80b05256, 0x3f83f03d80f80d85258, 0x1701381100b80905259, 0x1701381300b80b0525a, 0x1701380b8070038525c, 0x3f83f03c80f80c85260, 0x1ec1840d80b00780680607262, 0x4044081703264, 0x1701100900700105266, 0x2f02900900700105267, 0xd80900700580105268, 0x1701481100c80905269, 0x1701481180c8098526b, 0x1701480c8070048526c, 0x3f03d83900d8090526d, 0x2f02d82900d8090526e, 0x1701581100d80905272, 0x4c1581401080e80b80b00a0070068a277, 0x1f81f00f80780705279, 0x1f0170070327c, 0x2f01f0070327d, 0x1f0190090070010527f, 0x1f01b81900b80905281, 0x1f01d81b00d80b05285, 0x1f01d81900d80905286, 0x1f01b01980b00985287, 0x1f01c81980c80985289, 0x1f01b80b8070038528a, 0x1840d80b00980780680600288293, 0x1701581300d80b05294, 0x1701300b0070030529b, 0x27017007032a2]
private def patchWords9_1 : List Nat := [0x1701301180b009852a5, 0xb409422a7, 0x2f82f00f807807052a8, 0x2f027007032a9, 0x2782700f807807052b2, 0x2702482180c809852b6, 0x16c09c1280f80e80d80d00c00b0078068060028d2b9, 0x1680e80c006804052bc, 0x22c1ac17007042bd, 0xcc0a415814010852be, 0x2e41641f007042bf, 0x26c1ec2f007042c0, 0x16c1040d80b042c3, 0x17c17411c1400f80a007802082c5, 0x2e81700e806842c7, 0x26c1ec17007042c8, 0x2e426c1ec16407052c9, 0x16c1700e80c006804062cc, 0x12c1000f80e80d80d00c00b0078068060028c2cd, 0x19c1e81681080f807806806000892cf, 0x17010808807000852d0, 0x1701680e806842d9, 0x40417016806842da, 0x840f807806806005862db, 0xac0a407807005852de, 0x1841980b009807806806002882e1, 0x16412c0940540341801781681301200d80c009808807807006112e2, 0x1fc1801501201101081000c00b0098a2e8, 0x1b01981801501201081000c00b0098a2eb, 0xe40440f80d007806806005882ef, 0x19c1840d80b007806806002882f1, 0xf807807005804803862f2, 0x8c09007004803801062f3, 0xdc0a407004801052f4, 0x1541701300b80b009862f6, 0xdc1701381301180b062f7, 0x1ec1c40c809042f8, 0x1ec1f81501201000d80c00b00a8088078068060048010f2f9, 0x2041840f807807006806072fb, 0x1f41f81401281101081000a0098090080078060050028f304, 0x2f80f80e00d0078070060050831a]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x17c0980783001, 0x17c02c0f80a80780606003, 0x17c1701680780585007, 0x17c0b00783008, 0x17c1100783009, 0x17c054078060400d, 0x3ac02c1f8170100080078060800e, 0x17c02c1281000a8078060700f, 0x17c0f80780600580500287010, 0x17c1041700780600586011, 0x15c11c1280680380286012, 0x5404c0783015, 0x5c04c00c078050501b, 0x16413c058050008501d, 0xbc0f80e80780505023, 0x17c10c0e402c2882801681601281180e80a80880800780500091024, 0x1141301281201181000f80a8078028a026, 0xdc09c0a80880780286027, 0xa40f80780580485029, 0x1ac17c114100078058602c, 0x1f41981681601301201180d0090088080078060048040f02d, 0xcc0c40a80680380286033, 0x541681280d80d00880780600289037, 0xb40840780500385038, 0x10c05401c128110048028703c, 0xfc09c03c02c1201181000d80a8078a03d, 0xfc09c03c02c1981180d8078803e, 0x1ec0fc09c03402c0241f81180d8078a041, 0x32c0ac09c0841981801181008043, 0xb405c0541000f80780607049, 0x17c11410c05c04c2901401280f8078060050028d04e, 0xa4054128110078048028704f, 0x1740a41281181101080b0098078060048038028d05c, 0x1840d80b0078060028605d, 0x540780583069, 0xfc0d409c02c014198118078806b, 0x1c0041a81281181000a8098080906c, 0x1ac19c078058050506f, 0x17c1140341281000a8080078060050028b070, 0x1f81e80780600500386071, 0x17412c0d00a80700500287072, 0x1ec17c16c114034090078060050038a078, 0xfc09c02c00c198168160128118108078038c07c, 0x1f41f81581401300780600500489081, 0x19c0fc02c0241601301281201180a8090088078058040f08c, 0x1681280d80d00880680600380289090, 0x17c11405c04c1401281080d0090088078060050028e094, 0x17c12c11405c04c014090078060050a096, 0xb40f807805004803860a9, 0xfc0b405c1f81281200c80a8078060048040c0b9, 0x29417c16c11407806005003880c1, 0x2f82e807806005003860dc, 0x1fc1801501201181000d80c00b009008806806004803802801110e8, 0x29417c1141f8150078060050048040038b0ef, 0xfc0a412811010850f0, 0x1f41f819814011810007806005090fb, 0x2401c014290190160130120118090a10c, 0x17c17416412c150120078060048040028b10f, 0x17c17412c0240142901f81501401301201180900780600500480292112, 0xb40840780584125]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree10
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
  checkChunk 12 4095 95 97 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 36770304 0 ps39 [] 2673 c39_fullinput, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c39_full

private theorem c39_full (h0 : CheckpointCase_c39_full.chunkGoal0) (h1 : CheckpointCase_c39_full.chunkGoal1) (h2 : CheckpointCase_c39_full.chunkGoal2) (h3 : CheckpointCase_c39_full.chunkGoal3) (h4 : CheckpointCase_c39_full.chunkGoal4) (h5 : CheckpointCase_c39_full.chunkGoal5) (h6 : CheckpointCase_c39_full.chunkGoal6) (h7 : CheckpointCase_c39_full.chunkGoal7) (h8 : CheckpointCase_c39_full.chunkGoal8) (h9 : CheckpointCase_c39_full.chunkGoal9) (h10 : CheckpointCase_c39_full.chunkGoal10) (h11 : CheckpointCase_c39_full.chunkGoal11) : ReplayGoal 36770304 0 [] :=
  recipe_sound (pairPermsOK (ps := ps39) permsOK39) (by decide)
    (fun v => CheckpointCase_c39_full.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop := CheckpointCase_c39_full.chunkGoal0 ∧ CheckpointCase_c39_full.chunkGoal1 ∧ CheckpointCase_c39_full.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c39_full.chunkGoal3 ∧ CheckpointCase_c39_full.chunkGoal4 ∧ CheckpointCase_c39_full.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c39_full.chunkGoal6 ∧ CheckpointCase_c39_full.chunkGoal7 ∧ CheckpointCase_c39_full.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c39_full.chunkGoal9 ∧ CheckpointCase_c39_full.chunkGoal10 ∧ CheckpointCase_c39_full.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c39_full h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
