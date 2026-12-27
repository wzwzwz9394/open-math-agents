import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps29 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 3, 2, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 7, 6], #[1, 0, 2, 3, 4, 5, 6, 7], #[1, 0, 2, 3, 4, 5, 7, 6], #[1, 0, 3, 2, 4, 5, 6, 7], #[1, 0, 3, 2, 4, 5, 7, 6], #[2, 3, 0, 1, 5, 4, 6, 7], #[2, 3, 0, 1, 5, 4, 7, 6], #[3, 2, 0, 1, 5, 4, 6, 7], #[3, 2, 0, 1, 5, 4, 7, 6], #[2, 3, 1, 0, 5, 4, 6, 7], #[2, 3, 1, 0, 5, 4, 7, 6], #[3, 2, 1, 0, 5, 4, 6, 7], #[3, 2, 1, 0, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK29 : ps29.all (permOK (FixedA 31969024)) = true := by decide +kernel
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

private def c29_n12_n28input : List Nat := [0x5800100700021110004026000814200100940020c04004088800810300104410020142004018400820480100890020806004008c008440401008480220030040206008020c01003040210108040061008011201060020208804040140808204101001820204084040050808, 0x5080200610042012008102401004480210030040806008008c010440402100480401090084006010040c02004180400608084021010404202001840420048080089010300102044020400a0408402081020410200182042008408081081000a1020e0000215000040a80008, 0x8820400304082010810202102000c204100240802048100089020300104044020800a0410402082020410400182082008410081082000a1040e0000415000080a8001005800200700041810008222001004c0020284004012800818080101110021006004040c0081104010, 0x380040c08008111001002600201420040114008012801018080202810040222008200c010081802008300404410080142010018402080480404090080112010400c0202018040023008120101022020200a0404100480802090100212020800c04008180800830102401020, 0xa0408100481002090200212040800c0800818100083020240104008820800304102010820202104000c208100241002048200089040300108044021000a0420402084020410800182102008420081084000a1080e000081a000102a000202a000402a000802a001002c0020, 0xa1100e000101a000202a000402a000802a001002a002002c00400380080c08010111002002600401420080114010012802018080402810080222010200c020081804008300804410100142020018404080480804090100112020400c040201808002301012010202202040, 0x803010010602008820400284080030810100902008120400224080801810002302012010402202080802410010482001090404006080040c10004182012008400441080018210100842010108400061080801210060022008804400140880804110001822020084400810880, 0x182201008440101088000611008012200102440004488018009002201200050240201048000609008021200204240002848038000806800100a800200a800400a800800a801000b002000e0040302008044401000980200508040045008004a01006020200a040400888080, 0x404240001848008105003800100680020054004002a008030201004440200284040012808018081002810200222040040c080041810022082000610402006080100c100011820090084011010800502100802420010484001090804006100040c20004184012008800441100, 0x400421008084200810840012108000c2108004420040884004110800422100024420400484010090800812100082420008484150040060408008881000882200022440048048008809001010a004010c005400400c0808001301000888200204840010488020031000106200, 0xc41002048200209040021208001241020028200805040040a0800414100042820c000840a0010822002102200420140084018010804802100500420060084102010804402100180420408084021010800a0210202042000c084020410802082100210420012084000c108, 0x100122004024400204880010910101081000610200822040084408004881000310200092040006408004281000250204006040020c08002181028008204401040180208048041040808201101040808208003041008108200821040084208004841000308200811040012208, 0x404022040804401100880060110802022020404401080880050110801022040204404040880088110003022100104408020880204110020822002104400060884002110400422008084400810880012110000c22100044410008880081110008222000244420004881000910, 0x42042001408408041080808210011042100108401021080104210010842000308400811080012210800242002048400209080009210800142040028400805080010a106000220a000440c000882200110140022044004404400880280110030022009004400a00884020110, 0x8001140400228040045001008a000811400082280008450300041044008202801040880208024041002808210041040404208020441002088200031042000a0800414102001820c000840c001082200210140042044008404401080280210030042009008400a01081020210, 0xc0141004028040805004100a00420140014028200405010080a01010140102028004405000180a08008140401028010205001040a00108140003028200105020020a00804140080828008105000120a0000c141000428100085004010a00102140010428001085000090a0, 0x80444004088800091100006220800244080048802009100081220200144004028800205100010a206000140a000280c0005024000a02800140880028050005011000a00a00140220028014005001800a0088014009002800a005000c00a08040140808028081005002200a0, 0x80028401005080040a104000c20020184001030818001102400220220044014008804401100280220030044011008800a011000c0220804044080808800301104010220102044010408801081100050220801044040208802041100088220040844004108800421102002220, 0x18181000830100106004020c00404180040830000306040010c04002180100430004086000410c08001180400230040046001008c0008118000823000084600500420110084011010800602104020420404084001810820042100408420011084100110820012100402420, 0x2800180880030050006011000c00a00180220030014006001800c0088018009003000a006000c00c08040180808030081006002200c000c0181004030040806004100c00420180014030200406010080c01010180102030004406040040c02008180081030008206000840c0, 0x220048022009001401200180240028048003009020101202020240204048001809020081200810240082048008409000281204008240201048010209000441200018240800848008109010011200102240800248002049000805200010a406000180a000300c0006024000c0, 0x20430000486020008c02001180010230000246020004c008009800201300c001100c00220220044022008800601102010220102044000c088100411004082200050440801088100091010012200102440800288080051020006203000240300048090009011001200a00240, 0x144032012806401500c920101912020320c0406480880c8111019100a032005406480180c88030190c01032820206424040ca0088190411032801206420240c800a8190007032a0006012000c00a001800a0030022006000c00c00810180082030020206020010c02002180, 0x400905210120a4041414800a829040305200160a4001c14cc000198c00033840006684000cc480019c080033410006461000c84a00194220032824006484800c81300190160032842006418400ca0480190250032301006502200c88440194028032420806482100c8842019, 0x212005204c00a4058014a108029061005281200a40940148c04029408805221100a500a0149082029208405221080a441101480a2029009405200a80a49008148901029060205240440a40888148805029002a052400c0a44018148600829410105212020a50044148208829, 0x100a092005412480182488030490c010928202124240424a00884904110928012124202424800a84904030920016124001c24cc00029a40005318000a7080014c900029860005382000a6840014c480029c08005341000a64200148c20029124005212800a5088014a090029, 0x8c000934200126240024d0400499080092308012449002484a004942200928240124848024813004901600928420124184024a04804902500923010125022024884404940280924208124821024884204910440920288124025024802a049240209224041241808249011049, 0x4120112424022409804480b008906101128120224602044a04408910881128050224841044904208910841122088224051044920108912021120c0422480884488050892006112200c224300444a08088909011128022224104444a0048890809112020a226600024d200049, 0x100a06200540c480181888030310c0106282020c4240418a008831041106280120c42024188082831001506208060c4002c18800383198001134800226300044e10008992001130c00227040044d08008989001138100226820044c84008918401122480224250044a110089, 0x860006342000c6820018c840031184006224800c4250018a110031412006242400c409801880b003142100620c200c50240188128031180806281100c4422018a014031210406241080c44210188822031014406201280c4015018920103112020620c040c48088188111031, 0x10880a28050144841028904205110840a22088144051028804a05100540a24804144480828830105120220a20444144402828801505120060a2200c144300428a08085109010a28022144104428a00485108090a2020a1440054288201851000b0a2000e146900018c900031, 0x2022122044424440284880150912006122200c244300448a08089109011228022244104448a0048910809122020a2440054488201891000b122000e244610028892005109400a28440145048028909005102600a202c0145084028830805140900a204a0144602028a044051, 0x1050c2002a184100c30800586100070c30c002468400488c20091124012212802450480489090091026012202c02450840488308091409012204a0244602048a04409110881228050244841048904209110841222088244051048804a091005412248042444808488301091, 0x42200c28240184848030813006101600c28420184184030a04806102500c28110184422030a01406121040c24108184421030882206101440c20128184015030920106112020c20c041848088308111061100a0c20054184801830880306141010c28022184104430a004861, 0x2084242210848441109080a2121009424200a84849008908901121060224240444840888908805121002a242400c484401890860092141012428022484104490a0049210809242020a4840054908201921000b242000e486900030c90006186000c342001864200308920061, 0x105282002a504100ca0800594100072834800486300090e10012192002430c00487040090c480121c08024341004864200908c2012112402421280485088090a090121212024204c0484058090a108121061024281204840940908c041214088242211048500a0909082121, 0x422028242405040980a080b0141061028281205040940a08c041414088282211050500a0a09082141208428221085044110a080a2141009428200a85049008a08901141060228240445040888a08805141002a282400c5044018a08600941410128212025041044a08404941, 0x41205024240a0409814080b0281061050204a0a04602140884428120845022108a0441114080a2281009450200a8a04900940890128106025024044a040889408805281002a502200ca050045408208a810809502002aa04100d408005a81a40028230805044900a084a0141, 0x26060202c0c050841808308301409060204a0c04602180a04430110886028050c04051180804a30124026022404c048089808805301002a6021802c050405808480b0104116028012c042025808082b010403602000ec04801a40e08028190805023080a0449014084a0281, 0x610a0204a140460228088445012104a024109404051280802a5012402a022405404808a808805501002aa02200d404104680cc00301a4006031800c06480180c300301c1006034200c06240180e040301a0806032100c04610180892030109406028440c050481809090301, 0x8600c038201806840300c480601c080c032101805088300a0486014088c02210980402530083016010222c02201580400ab0090036014101c0280238041047008082e010015c020017804001f00c3005018900a02308140449028084a05012120a0204c1404058280a108501, 0x401007208200e408401c8048039005007280100e420201c8044039002807240080e440101c8082039008407200880e400501c9001039100207208040e400881c8005039400107210020e410041c8080839001107200120e400141c80018399800c034801807080300c900601, 0x220b2001416400182ca00085908010b2080216400442c800285900030b380000e680001cc400039180007248000e430001cc100039420007224000e418001ca080039210007212000e602001ca040039208007221000e421001c8120039402007240400e408801c8030039, 0x42000b2240016418002c908005909000b2810016482002c884005910400b2108016409002ca01005920200b2044016404802c803005940100b2082016402402c802805940080b2101016402202c801405920040b2200816402102c802205900140b2400416440082c8201059, 0x4020132404026408804c80900990060132802026410404c8108099009013200a026500204c84040990088132005026480104c88020990104132010826400504c90010991002132004426400284c80030994001132100226400444c80028990003132300016490002c8600059, 0x20020d220041a4100834810106900220d200141a4001834a00086904010d200221a4002434800286900030d3800026680004cc4000991800132480026430004cc1000994200132240026418004ca0800992100132120026602004ca0400992080132210026421004c8120099, 0x24000d304001a5080034890006906000d282001a4840034c04006940800d241001a4420034882006902400d202801a5008034901006902200d200c01a5004034820806900900d200a01a5002034880406900880d200501a4801034880206901040d201081a4011034800a069, 0x40100e208201c4084038804807100500e280101c4402038804407100280e240081c4401038808207100840e200881c4005038900107110020e208041c40808388011071000a0e2000c1c4100438808087100110e200121c40014388001871c0000d340001a6400034c200069, 0x10042c202085840210b0802216100142c240045844008b0820116102022c200445840028b0800316140012c208025840404b0800896100092c2000a584000cb0920007112000e20c001c4840038884007110400e204801c4050038a01007120200e204401c40480388030071, 0x11d020007a064000b0c20016124002c304005850800b0890016106002c282005848400b0c04016140802c241005844200b0882016102402c280405848080b0811016101202c200c05850040b0820816102102c201205840140b0a00416110082c2011058400a0b09002161, 0x200f200201e400203c800207900020f200021e64003808c007018400e028401c04180380c0807018080e024101c0441038081207010140e020241c0402438084047010088e020051c0402138090017011002e020045c0401434080226810202d020045a04002b408003681, 0x40c028041805000300a02040140208028001005010100a01020140004028080005008000a000001400080180408030001006020000c020001800000334c1c216983822d307025a60e02a00003ca00007920000f220001e420003c820007902000f202001e402003c8020079, 0x20007800280b0084016020602c000c05808100b0082016000402c040405804080b0080016000602402080480010090101012010202400040480400090000012000801c040c038041807000300e020401c0208038001007010100e010201c0004038080007008000e0008014, 0x141180420230083046010408c00081180808230081046000208c0200118000023000102a0100054000c0980410130002026020204c02040980008130080026000a04402100880818110003022020404402080880010110101022010204400040880400110000022000203c, 0x218128042825000504a0108094040c128041825000304a01040940008128040825000104a010009400001280088230110046012008c0040118087823010e046011a08c0430118085823000b046021408c02281180050230089046011008c021c1180830230105046010a08c, 0x234148086029010b05202140a402241480440290087052020c0a40414148002829008405201060a4000c148041029000205202020a40204148000829008005200000a40018138042827000504e010809c040c138001827008204e000409c0204138040027000004e000e094, 0x21416800282d008405a01060b4000c16808102d008205a00040b4040416804082d000105a01000b4000016800482b0088056020e0ac041815804282b008405602060ac020815800102b010105601020ac000415804002b000005600220a40440148008029010f052021c0a4, 0x40c17804182f000305e02040bc020817800102f010105e01020bc000417804002f000005e00240b4024416800882d011005a00200b4043c16804782d010e05a011c0b4003816804682d010c05a02160b4042816804482d008805a010e0b4041816804302d000605a020a0b4, 0xa05e02120bc022017808382f000705e020c0bc001817804282f000505e01080bc]


namespace CheckpointCase_c29_n12_n28
private def coreWords_0 : List Nat := [0xf00580043, 0x1900580043, 0xf00680043, 0x1b00680043, 0x1300780043, 0x1b00980043, 0x1b00c80043, 0x11004800c3, 0xf006800c3, 0x1d006800c3, 0x11007800c3, 0x1300380143, 0x1500380143, 0x1f00380143, 0x1500580143, 0x1d00a80143, 0x11004801c3, 0x1b004801c3, 0x15006801c3, 0x1b006801c3, 0x13008801c3, 0x15008801c3, 0x1b009801c3, 0x1900580243, 0x1900880243, 0x1b00c80243, 0x15007802c3, 0x1900a802c3, 0x1500780343, 0x1d00a80343, 0x13008803c3, 0x15008803c3, 0x1900a80443, 0x1d00c80543, 0x1d00d80643, 0x2f01580843, 0x3901580843, 0x3f01580843, 0x2f01680843, 0x3b01680843, 0x3f01680843, 0x3301780843, 0x3b01980843, 0x3b01c80843, 0x31014808c3, 0x3f014808c3, 0x2f016808c3, 0x3d016808c3, 0x3f016808c3, 0x31017808c3, 0x3301380943, 0x3501380943, 0x3f01380943, 0x3501580943, 0x3f01580943, 0x3d01a80943, 0x31014809c3, 0x3b014809c3, 0x3f014809c3, 0x35016809c3, 0x3b016809c3, 0x3f016809c3, 0x33018809c3, 0x35018809c3, 0x3b019809c3, 0x3901580a43, 0x3f01580a43, 0x3901880a43, 0x3b01c80a43, 0x3501780ac3, 0x3901a80ac3, 0x3501780b43, 0x3d01a80b43, 0x3d01d80b43, 0x3301880bc3, 0x3501880bc3, 0x3901a80c43, 0x3d01c80d43, 0x3d01d80e43, 0x4f02581043, 0x5902581043, 0x5f02581043, 0x4f02681043, 0x5b02681043, 0x5f02681043, 0x5302781043, 0x5b02981043, 0x5b02c81043, 0x51024810c3, 0x57024810c3, 0x5f024810c3, 0x4f026810c3, 0x5d026810c3, 0x5f026810c3, 0x51027810c3, 0x57027810c3, 0x5d02b810c3, 0x5302381143, 0x5502381143, 0x5f02381143, 0x5502581143, 0x5702581143, 0x5f02581143, 0x5702981143, 0x5d02a81143, 0x5d02b81143, 0x51024811c3, 0x5b024811c3, 0x5f024811c3, 0x55026811c3, 0x5b026811c3, 0x5f026811c3, 0x53028811c3, 0x55028811c3, 0x5b029811c3, 0x5702581243, 0x5902581243, 0x5f02581243, 0x5902881243, 0x5b02b81243]
private def coreWords_1 : List Nat := [0x5b02c81243, 0x55027812c3, 0x57027812c3, 0x5902a812c3, 0x5502781343, 0x5d02a81343, 0x5d02d81343, 0x53028813c3, 0x55028813c3, 0x57029813c3, 0x5902a81443, 0x5b02b814c3, 0x5d02c81543, 0x5d02d815c3, 0x5d02d81643, 0x6f03581843, 0x7903581843, 0x7f03581843, 0x6f03681843, 0x7b03681843, 0x7f03681843, 0x7303781843, 0x7b03981843, 0x7b03c81843, 0x71034818c3, 0x77034818c3, 0x7f034818c3, 0x6f036818c3, 0x7d036818c3, 0x7f036818c3, 0x71037818c3, 0x77037818c3, 0x7d03b818c3, 0x7303381943, 0x7503381943, 0x7f03381943, 0x7503581943, 0x7703581943, 0x7f03581943, 0x7703981943, 0x7d03a81943, 0x7d03b81943, 0x71034819c3, 0x7b034819c3, 0x7f034819c3, 0x75036819c3, 0x7b036819c3, 0x7f036819c3, 0x73038819c3, 0x75038819c3, 0x7b039819c3, 0x7703581a43, 0x7903581a43, 0x7f03581a43, 0x7903881a43, 0x7b03b81a43, 0x7b03c81a43, 0x7503781ac3, 0x7703781ac3, 0x7903a81ac3, 0x7503781b43, 0x7d03a81b43, 0x7d03d81b43, 0x7303881bc3, 0x7503881bc3, 0x7703981bc3, 0x7903a81c43, 0x7b03b81cc3, 0x7d03c81d43, 0x7d03d81dc3, 0x7d03d81e43, 0x8f04582043, 0x9904582043, 0x9f04582043, 0x8f04682043, 0x9f04682043, 0x9304782043, 0x9b04982043, 0x9b04c82043, 0x9f044820c3, 0x8f046820c3, 0x9d046820c3, 0x9f046820c3, 0x91047820c3, 0x97047820c3, 0x9d04b820c3, 0x9304382143, 0x9504382143, 0x9f04382143, 0x9504582143, 0x9704582143, 0x9f04582143, 0x9d04a82143, 0x9d04b82143, 0x91044821c3, 0x9f044821c3, 0x95046821c3, 0x9b046821c3, 0x9f046821c3, 0x93048821c3, 0x95048821c3, 0x9b049821c3, 0x9704582243, 0x9f04582243, 0x9904882243, 0x9b04b82243, 0x9b04c82243, 0x95047822c3, 0x97047822c3, 0x9904a822c3, 0x9504782343, 0x9d04a82343, 0x9d04d82343, 0x93048823c3, 0x95048823c3, 0x97049823c3, 0x9904a82443, 0x9b04b824c3, 0x9d04c82543, 0x9d04d825c3]
private def coreWords_2 : List Nat := [0x9d04d82643, 0xaf05582843, 0xb905582843, 0xbf05582843, 0xaf05682843, 0xbf05682843, 0xb305782843, 0xbb05982843, 0xbb05c82843, 0xb1054828c3, 0xb7054828c3, 0xbf054828c3, 0xaf056828c3, 0xbd056828c3, 0xbf056828c3, 0xb1057828c3, 0xb7057828c3, 0xbd05b828c3, 0xb305382943, 0xb505382943, 0xbf05382943, 0xb505582943, 0xb705582943, 0xbf05582943, 0xb705982943, 0xbd05a82943, 0xbd05b82943, 0xb1054829c3, 0xbb054829c3, 0xbf054829c3, 0xb3058829c3, 0xbb059829c3, 0xb705582a43, 0xb905582a43, 0xb905882a43, 0xbb05b82a43, 0xbb05c82a43, 0xb505782ac3, 0xb905a82ac3, 0xbd05a82b43, 0xbd05d82b43, 0xb705982bc3, 0xbb05b82cc3, 0xbd05d82dc3, 0xbd05d82e43, 0xdb06683043, 0xcf066830c3, 0xdd066830c3, 0xd306383143, 0xdf06383143, 0xd706583143, 0xdb066831c3, 0xd906883243, 0xd506783343, 0xdd06d83343, 0xdd06c83543, 0xff07583843, 0xfd076838c3, 0xfd07a83943, 0xfd07b83943, 0xf5076839c3, 0xfb079839c3, 0xfd07a83b43, 0xfd07d83b43, 0xfb07b83cc3, 0x1560a100580044, 0x15a0a100680044, 0x15e0a100780044, 0x1660a100980044, 0x1720a100c80044, 0x1520a3004800c4, 0x15a0a3006800c4, 0x15e0a3007800c4, 0x1620a3008800c4, 0x17a0a300e800c4, 0x14e0a500380144, 0x1560a500580144, 0x1660a500980144, 0x16a0a500a80144, 0x17a0a500e80144, 0x1520a7004801c4, 0x15a0a7006801c4, 0x1620a7008801c4, 0x1660a7009801c4, 0x16a0a700a801c4, 0x1560a900580244, 0x1720a900c80244, 0x15e0ab007802c4, 0x16a0ab00a802c4, 0x1720ab00c802c4, 0x15e0ad00780344, 0x16a0ad00a80344, 0x1760ad00d80344, 0x1620af008803c4, 0x1660af009803c4, 0x16a0af00a803c4, 0x1660b100980444, 0x16a0b100a80444, 0x1720b100c80444, 0x1760b300d804c4, 0x1720b500c80544, 0x1760b900d80644, 0x1960c100580044, 0x19a0c100680044, 0x19e0c100780044, 0x1a60c100980044, 0x1b20c100c80044, 0x1920c3004800c4, 0x19a0c3006800c4, 0x19e0c3007800c4, 0x1a20c3008800c4, 0x18e0c500380144, 0x1960c500580144, 0x1a60c500980144, 0x1920c7004801c4, 0x19a0c7006801c4, 0x1a20c7008801c4, 0x1a60c7009801c4, 0x1aa0c700a801c4, 0x1960c900580244]
private def coreWords_3 : List Nat := [0x1b20c900c80244, 0x1aa0cd00a80344, 0x1b60cd00d80344, 0x1aa0cf00a803c4, 0x1a60d100980444, 0x1b20d100c80444, 0x1b20d500c80544, 0x1d60e100580044, 0x1da0e100680044, 0x1f20e100c80044, 0x1d20e3004800c4, 0x1da0e3006800c4, 0x1ce0e500380144, 0x1d60e500580144, 0x1d20e7004801c4, 0x1da0e7006801c4, 0x1e20e7008801c4, 0x1e60e7009801c4, 0x1d60e900580244, 0x1f20e900c80244, 0x1560a101580844, 0x15e0a101780844, 0x1660a101980844, 0x1720a101c80844, 0x1760a101d80844, 0x17e0a101f80844, 0x1520a3014808c4, 0x15e0a3017808c4, 0x1620a3018808c4, 0x17a0a301e808c4, 0x17e0a301f808c4, 0x14e0a501380944, 0x1560a501580944, 0x1660a501980944, 0x16a0a501a80944, 0x17a0a501e80944, 0x17e0a501f80944, 0x1520a7014809c4, 0x1620a7018809c4, 0x1660a7019809c4, 0x16a0a701a809c4, 0x1760a701d809c4, 0x17e0a701f809c4, 0x1560a901580a44, 0x1620a901880a44, 0x1720a901c80a44, 0x1760a901d80a44, 0x17e0a901f80a44, 0x15e0ab01780ac4, 0x16a0ab01a80ac4, 0x1720ab01c80ac4, 0x17e0ab01f80ac4, 0x15e0ad01780b44, 0x16a0ad01a80b44, 0x1760ad01d80b44, 0x17a0ad01e80b44, 0x17e0ad01f80b44, 0x1660af01980bc4, 0x16a0af01a80bc4, 0x1660b101980c44, 0x16a0b101a80c44, 0x1720b101c80c44, 0x1760b301d80cc4, 0x1720b501c80d44, 0x17a0b501e80d44, 0x1760b901d80e44, 0x17a0b901e80e44, 0x17a0bb01e80ec4, 0x1960c101580844, 0x1a60c101980844, 0x1b60c101d80844, 0x1be0c101f80844, 0x1920c3014808c4, 0x19e0c3017808c4, 0x1a20c3018808c4, 0x1be0c301f808c4, 0x1960c501580944, 0x1a60c501980944, 0x1920c7014809c4, 0x1a20c7018809c4, 0x1a60c7019809c4, 0x1aa0c701a809c4, 0x1be0c701f809c4, 0x1a20c901880a44, 0x1b20c901c80a44, 0x1b60c901d80a44, 0x19e0cb01780ac4, 0x1aa0cb01a80ac4, 0x1b60cd01d80b44, 0x1a60cf01980bc4, 0x1aa0cf01a80bc4, 0x1a60d101980c44, 0x1aa0d101a80c44, 0x1b20d101c80c44, 0x1b60d301d80cc4, 0x1b20d501c80d44, 0x1ba0d501e80d44, 0x1b60d901d80e44, 0x1ba0db01e80ec4, 0x1f60e101d80844, 0x1de0e3017808c4, 0x1fe0e301f808c4, 0x1d20e7014809c4, 0x1e60e7019809c4, 0x1ea0e701a809c4, 0x1f20e901c80a44, 0x1fe0eb01f80ac4, 0x1e60ef01980bc4, 0x1ea0ef01a80bc4, 0x1f60f301d80cc4, 0x1f20f501c80d44, 0x1fa0f501e80d44, 0x1fa0fb01e80ec4, 0x11608102581044, 0x11a08102681044, 0x11e08102781044, 0x12608102981044, 0x13208102c81044, 0x13608102d81044, 0x13e08102f81044]
private def coreWords_4 : List Nat := [0x112083024810c4, 0x11a083026810c4, 0x11e083027810c4, 0x122083028810c4, 0x12e08302b810c4, 0x13a08302e810c4, 0x13e08302f810c4, 0x10e08502381144, 0x11608502581144, 0x12608502981144, 0x12a08502a81144, 0x12e08502b81144, 0x13a08502e81144, 0x13e08502f81144, 0x112087024811c4, 0x122087028811c4, 0x126087029811c4, 0x12a08702a811c4, 0x13608702d811c4, 0x13e08702f811c4, 0x11608902581244, 0x12208902881244, 0x12e08902b81244, 0x13208902c81244, 0x13608902d81244, 0x13e08902f81244, 0x11e08b027812c4, 0x12a08b02a812c4, 0x12e08b02b812c4, 0x13208b02c812c4, 0x13e08b02f812c4, 0x11e08d02781344, 0x12a08d02a81344, 0x13608d02d81344, 0x13a08d02e81344, 0x13e08d02f81344, 0x12208f028813c4, 0x12608f029813c4, 0x12a08f02a813c4, 0x12e08f02b813c4, 0x12609102981444, 0x12a09102a81444, 0x13209102c81444, 0x12e09302b814c4, 0x13609302d814c4, 0x13209502c81544, 0x13a09502e81544, 0x13609702d815c4, 0x13a09702e815c4, 0x13609902d81644, 0x13a09902e81644, 0x13a09b02e816c4, 0x1960c102581044, 0x19e0c102781044, 0x1a60c102981044, 0x1b60c102d81044, 0x1a20c3028810c4, 0x1ae0c302b810c4, 0x1ba0c302e810c4, 0x1be0c302f810c4, 0x18e0c502381144, 0x1960c502581144, 0x1a60c502981144, 0x1ae0c502b81144, 0x1ba0c502e81144, 0x1a20c7028811c4, 0x1a60c7029811c4, 0x1aa0c702a811c4, 0x1a20c902881244, 0x1ae0c902b81244, 0x1b60c902d81244, 0x1be0c902f81244, 0x19e0cb027812c4, 0x1aa0cb02a812c4, 0x1ae0cb02b812c4, 0x1b20cb02c812c4, 0x1be0cb02f812c4, 0x19e0cd02781344, 0x1ba0cd02e81344, 0x1be0cd02f81344, 0x1a20cf028813c4, 0x1a60cf029813c4, 0x1ae0cf02b813c4, 0x1a60d102981444, 0x1aa0d102a81444, 0x1b20d102c81444, 0x1ae0d302b814c4, 0x1b60d302d814c4, 0x1ba0d702e815c4, 0x1ba0db02e816c4, 0x1de0e102781044, 0x1e60e102981044, 0x1fe0e102f81044, 0x1e20e3028810c4, 0x1ee0e302b810c4, 0x1fe0e302f810c4, 0x1ee0e502b81144, 0x1fe0e502f81144, 0x1fe0e702f811c4, 0x1e20e902881244, 0x1ee0e902b81244, 0x1fe0e902f81244, 0x1de0ed02781344, 0x1fa0ed02e81344, 0x1fe0ed02f81344, 0x1e20ef028813c4, 0x1ee0ef02b813c4, 0x1f20f102c81444, 0x1ee0f302b814c4, 0x11608103581844, 0x11a08103681844, 0x11e08103781844, 0x12608103981844, 0x13208103c81844, 0x13608103d81844, 0x13e08103f81844, 0x11e083037818c4, 0x122083038818c4, 0x12e08303b818c4, 0x13a08303e818c4]
private def coreWords_5 : List Nat := [0x13e08303f818c4, 0x10e08503381944, 0x12608503981944, 0x12a08503a81944, 0x12e08503b81944, 0x13a08503e81944, 0x13e08503f81944, 0x112087034819c4, 0x122087038819c4, 0x126087039819c4, 0x12a08703a819c4, 0x13608703d819c4, 0x13e08703f819c4, 0x12208903881a44, 0x12e08903b81a44, 0x13208903c81a44, 0x13608903d81a44, 0x13e08903f81a44, 0x11e08b03781ac4, 0x12a08b03a81ac4, 0x12e08b03b81ac4, 0x13208b03c81ac4, 0x13e08b03f81ac4, 0x11e08d03781b44, 0x12a08d03a81b44, 0x13608d03d81b44, 0x13a08d03e81b44, 0x13e08d03f81b44, 0x12208f03881bc4, 0x12608f03981bc4, 0x12a08f03a81bc4, 0x12e08f03b81bc4, 0x12609103981c44, 0x12a09103a81c44, 0x13209103c81c44, 0x12e09303b81cc4, 0x13609303d81cc4, 0x13209503c81d44, 0x13a09503e81d44, 0x13609703d81dc4, 0x13a09703e81dc4, 0x13609903d81e44, 0x13a09903e81e44, 0x13a09b03e81ec4, 0x1960c103581844, 0x1a60c103981844, 0x1a20c3038818c4, 0x1be0c303f818c4, 0x1a60c503981944, 0x1ba0c503e81944, 0x1aa0c703a819c4, 0x1be0c703f819c4, 0x1960c903581a44, 0x1a20c903881a44, 0x1ae0c903b81a44, 0x1b60c903d81a44, 0x1be0c903f81a44, 0x19e0cb03781ac4, 0x1aa0cb03a81ac4, 0x1ae0cb03b81ac4, 0x1b20cb03c81ac4, 0x1be0cb03f81ac4, 0x19e0cd03781b44, 0x1b60cd03d81b44, 0x1ba0cd03e81b44, 0x1be0cd03f81b44, 0x1a20cf03881bc4, 0x1a60cf03981bc4, 0x1a60d103981c44, 0x1aa0d103a81c44, 0x1b20d103c81c44, 0x1b60d303d81cc4, 0x1b20d503c81d44, 0x1ba0d503e81d44, 0x1ba0d703e81dc4, 0x1b60d903d81e44, 0x1ba0db03e81ec4, 0x1fe0e103f81844, 0x1fa0e303e818c4, 0x1fe0e303f818c4, 0x1e60e503981944, 0x1fa0e503e81944, 0x1fe0e503f81944, 0x1fe0e903f81a44, 0x1de0eb03781ac4, 0x1f20eb03c81ac4, 0x1fe0eb03f81ac4, 0x1de0ed03781b44, 0x1f60ed03d81b44, 0x1fe0ed03f81b44, 0x1e60f103981c44, 0x1f60f303d81cc4, 0x1fa0f503e81d44, 0x1f60f903d81e44, 0x1fa0fb03e81ec4, 0x1660a104982044, 0x1720a104c82044, 0x17e0a104f82044, 0x1520a3044820c4, 0x1620a3048820c4, 0x17a0a304e820c4, 0x17e0a304f820c4, 0x1560a504582144, 0x1660a504982144, 0x17a0a504e82144, 0x17e0a504f82144, 0x1720a904c82244, 0x16e0ab04b822c4, 0x1720ab04c822c4, 0x1660b104982444, 0x1720b104c82444, 0x16e0b304b824c4, 0x1720b504c82544, 0x17a0b704e825c4, 0x17a0b904e82644, 0x12008804000400100006, 0x14009004000800200006, 0x4c02000300004, 0x1e009804001c00300006, 0x1a00a004001400400006]
private def coreWords_6 : List Nat := [0x1e00a004001c00400006, 0x6002000800004, 0x1e00c004001c00800006, 0x6802000a00004, 0x1c009004401800200086, 0x1d009004401a00200086, 0x15009804400a00300086, 0x1c009804401800300086, 0x1900a804401200500086, 0x1d00a804401a00500086, 0x1a00c804401400900086, 0x1c00c804401800900086, 0x1d00d004401a00a00086, 0x1600a004800c00400106, 0x1700a004800e00400106, 0x1800b004801000600106, 0x1c00b804801800700106, 0x1d00b804801a00700106, 0x1d00c004801a00800106, 0x1e00a804c01c00500186, 0x1c00b804c01800700186, 0x1e00b804c01c00700186, 0x7002600c00184, 0x1900b005001200600206, 0x1e00b805001c00700206, 0x1a00c805001400900206, 0x1e00c805001c00900206, 0x1800b005401000600286, 0x1900b005401200600286, 0x1d00c005401a00800286, 0x1e00c005401c00800286, 0x1e00c805401c00900286, 0x6002c00800304, 0x7002c00c00304, 0x1f00e805c01e00d00386, 0x1f00f005c01e00e00386, 0x7c03000f00404, 0x1f00e806001e00d00406, 0x1f00f006401e00e00486, 0x7c03400f00504, 0x7c03800f00604, 0x22010808000400100006, 0x23010808000600100006, 0x2a010808001400100006, 0x24011008000800200006, 0x28011008001000200006, 0x15808c04000300005, 0x2e011808001c00300006, 0x2a012008001400400006, 0x2e012008001c00400006, 0x1580a004000800005, 0x2e014008001c00800006, 0x1580a804000a00005, 0x2c011008401800200086, 0x2d011008401a00200086, 0x25011808400a00300086, 0x2c011808401800300086, 0x29012808401200500086, 0x2d012808401a00500086, 0x2a014808401400900086, 0x2c014808401800900086, 0x2d015008401a00a00086, 0x26012008800c00400106, 0x27012008800e00400106, 0x28013008801000600106, 0x2c013008801800600106, 0x2c013808801800700106, 0x2d013808801a00700106, 0x2d014008801a00800106, 0x2e012808c01c00500186, 0x2c013808c01800700186, 0x2e013808c01c00700186, 0x1600ac04600c00185, 0x29013009001200600206, 0x2e013809001c00700206, 0x2a014809001400900206, 0x2e014809001c00900206, 0x28013009401000600286, 0x29013009401200600286, 0x2d014009401a00800286, 0x2e014009401c00800286, 0x2e014809401c00900286, 0x1580a004c00800305, 0x2c014809801800900306, 0x1600ac04c00c00305, 0x2f016009c01e00c00386, 0x2f016809c01e00d00386, 0x2f017009c01e00e00386, 0x1780ac05000f00405, 0x2f01680a001e00d00406, 0x2f01700a001e00e00406, 0x2f01500a401e00a00486, 0x2f01600a401e00c00486, 0x2f01700a401e00e00486, 0x1780ac05400f00505, 0x2f01680a801e00d00506, 0x1780b005600f00605, 0x3201880c000400100006, 0x3301880c000600100006, 0x3a01880c001400100006, 0x3401900c000800200006, 0x1d80cc06000300005, 0x3e01980c001c00300006, 0x3a01a00c001400400006, 0x3e01a00c001c00400006, 0x1d80e006000800005, 0x3e01c00c001c00800006, 0x1d80e806000a00005, 0x3c01900c401800200086, 0x3d01900c401a00200086, 0x3501980c400a00300086, 0x3c01980c401800300086, 0x3d01a80c401a00500086, 0x3a01c80c401400900086, 0x3c01c80c401800900086, 0x3d01d00c401a00a00086, 0x3601a00c800c00400106, 0x3701a00c800e00400106, 0x3801b00c801000600106, 0x3c01b00c801800600106]
private def coreWords_7 : List Nat := [0x3c01b80c801800700106, 0x3d01b80c801a00700106, 0x3d01c00c801a00800106, 0x3e01a80cc01c00500186, 0x3c01b80cc01800700186, 0x3e01b80cc01c00700186, 0x1e00ec06600c00185, 0x3901b00d001200600206, 0x3e01b80d001c00700206, 0x3a01c80d001400900206, 0x3e01c80d001c00900206, 0x3801b00d401000600286, 0x3901b00d401200600286, 0x3d01c00d401a00800286, 0x3e01c00d401c00800286, 0x3e01c80d401c00900286, 0x1d80e006c00800305, 0x3c01c80d801800900306, 0x1e00ec06c00c00305, 0x3f01e00dc01e00c00386, 0x3f01e80dc01e00d00386, 0x1f80ec07000f00405, 0x3f01e80e001e00d00406, 0x1f80ec07400f00505, 0x3f01e80e801e00d00506, 0x1f80f007600f00605, 0x48021010001000200006, 0x25810c08000300005, 0x4e021810001c00300006, 0x4a022010001400400006, 0x4e022010001c00400006, 0x25812008000800005, 0x4e024010001c00800006, 0x25812808000a00005, 0x4c021010401800200086, 0x4d021010401a00200086, 0x4c021810401800300086, 0x4d022810401a00500086, 0x4a024810401400900086, 0x4c024810401800900086, 0x4d025010401a00a00086, 0x48023010801000600106, 0x4c023010801800600106, 0x4c023810801800700106, 0x4d023810801a00700106, 0x4d024010801a00800106, 0x4e022810c01c00500186, 0x4c023810c01800700186, 0x4e023810c01c00700186, 0x26012c08600c00185, 0x4e023811001c00700206, 0x4a024811001400900206, 0x48023011401000600286, 0x49023011401200600286, 0x4d024011401a00800286, 0x4e024011401c00800286, 0x4e024811401c00900286, 0x25812008c00800305, 0x4c024811801800900306, 0x26012c08c00c00305, 0x4f026011c01e00c00386, 0x4f026811c01e00d00386, 0x4f027011c01e00e00386, 0x27812c09000f00405, 0x4f026812001e00d00406, 0x4f027012001e00e00406, 0x4f025012401e00a00486, 0x4f026012401e00c00486, 0x4f027012401e00e00486, 0x27812c09400f00505, 0x4f026812801e00d00506, 0x27813009600f00605, 0x22010808002401100806, 0x23010808002601100806, 0x2a010808003401100806, 0x24011008002801200806, 0x28011008003001200806, 0x15808c04001300805, 0x2e011808003c01300806, 0x2a012008003401400806, 0x2e012008003c01400806, 0x1580a004001800805, 0x2e014008003c01800806, 0x1580a804001a00805, 0x2c011008403801200886, 0x2d011008403a01200886, 0x25011808402a01300886, 0x2c011808403801300886, 0x29012808403201500886, 0x2d012808403a01500886, 0x2a014808403401900886, 0x2c014808403801900886, 0x2d015008403a01a00886, 0x26012008802c01400906, 0x27012008802e01400906, 0x28013008803001600906, 0x2c013008803801600906, 0x2c013808803801700906, 0x2d013808803a01700906, 0x2d014008803a01800906, 0x2e012808c03c01500986, 0x2c013808c03801700986, 0x2e013808c03c01700986, 0x1600ac04601c00985, 0x29013009003201600a06, 0x2e013809003c01700a06, 0x2a014809003401900a06, 0x2e014809003c01900a06, 0x28013009403001600a86, 0x29013009403201600a86, 0x2d014009403a01800a86, 0x2e014009403c01800a86, 0x2e014809403c01900a86, 0x1580a004c01800b05, 0x2c014809803801900b06, 0x1600ac04c01c00b05, 0x2f016009c03e01c00b86, 0x2f016809c03e01d00b86, 0x2f01680a003e01d00c06, 0x2f01500a403e01a00c86]
private def coreWords_8 : List Nat := [0x2f01600a403e01c00c86, 0x2f01680a803e01d00d06, 0x3201880c002401100806, 0x3301880c002601100806, 0x3a01880c003401100806, 0x3401900c002801200806, 0x3801900c003001200806, 0x1d80cc06001300805, 0x3e01980c003c01300806, 0x3a01a00c003401400806, 0x3e01a00c003c01400806, 0x1d80e006001800805, 0x3e01c00c003c01800806, 0x1d80e806001a00805, 0x3c01900c403801200886, 0x3d01900c403a01200886, 0x3501980c402a01300886, 0x3c01980c403801300886, 0x3901a80c403201500886, 0x3d01a80c403a01500886, 0x3a01c80c403401900886, 0x3c01c80c403801900886, 0x3d01d00c403a01a00886, 0x3601a00c802c01400906, 0x3701a00c802e01400906, 0x3801b00c803001600906, 0x3c01b00c803801600906, 0x3c01b80c803801700906, 0x3d01b80c803a01700906, 0x3d01c00c803a01800906, 0x3e01a80cc03c01500986, 0x3c01b80cc03801700986, 0x3e01b80cc03c01700986, 0x1e00ec06601c00985, 0x3901b00d003201600a06, 0x3e01b80d003c01700a06, 0x3a01c80d003401900a06, 0x3e01c80d003c01900a06, 0x3801b00d403001600a86, 0x3901b00d403201600a86, 0x3d01c00d403a01800a86, 0x3e01c00d403c01800a86, 0x3e01c80d403c01900a86, 0x1d80e006c01800b05, 0x3c01c80d803801900b06, 0x1e00ec06c01c00b05, 0x42020810002401100806, 0x43020810002601100806, 0x4a020810003401100806, 0x44021010002801200806, 0x48021010003001200806, 0x25810c08001300805, 0x4e021810003c01300806, 0x4a022010003401400806, 0x4e022010003c01400806, 0x25812008001800805, 0x4e024010003c01800806, 0x25812808001a00805, 0x4c021010403801200886, 0x4d021010403a01200886, 0x45021810402a01300886, 0x4c021810403801300886, 0x49022810403201500886, 0x4d022810403a01500886, 0x4a024810403401900886, 0x4c024810403801900886, 0x4d025010403a01a00886, 0x46022010802c01400906, 0x47022010802e01400906, 0x48023010803001600906, 0x4c023010803801600906, 0x4c023810803801700906, 0x4d023810803a01700906, 0x4d024010803a01800906, 0x4e022810c03c01500986, 0x4c023810c03801700986, 0x4e023810c03c01700986, 0x26012c08601c00985, 0x49023011003201600a06, 0x4e023811003c01700a06, 0x4a024811003401900a06, 0x4e024811003c01900a06, 0x48023011403001600a86, 0x49023011403201600a86, 0x4d024011403a01800a86, 0x4e024011403c01800a86, 0x25812008c01800b05, 0x4c024811803801900b06, 0x26012c08c01c00b05, 0x4f026812003e01d00c06, 0x4f025012403e01a00c86, 0x3201880c004402101006, 0x3301880c004602101006, 0x3a01880c005402101006, 0x3401900c004802201006, 0x3801900c005002201006, 0x3e01980c005c02301006, 0x3a01a00c005402401006, 0x3e01a00c005c02401006, 0x3e01c00c005c02801006, 0x3c01900c405802201086, 0x3d01900c405a02201086, 0x3501980c404a02301086, 0x3c01980c405802301086, 0x3901a80c405202501086, 0x3d01a80c405a02501086, 0x3a01c80c405402901086, 0x3c01c80c405802901086, 0x3d01d00c405a02a01086, 0x3601a00c804c02401106, 0x3701a00c804e02401106, 0x3801b00c805002601106, 0x3c01b00c805802601106, 0x3c01b80c805802701106, 0x3d01b80c805a02701106, 0x3d01c00c805a02801106, 0x3e01a80cc05c02501186, 0x3c01b80cc05802701186, 0x3e01b80cc05c02701186, 0x3901b00d005202601206]
private def coreWords_9 : List Nat := [0x3e01b80d005c02701206, 0x3a01c80d005402901206, 0x3e01c80d005c02901206, 0x3801b00d405002601286, 0x3901b00d405202601286, 0x3d01c00d405a02801286, 0x3e01c00d405c02801286, 0x3e01c80d405c02901286, 0x3c01c80d805802901306, 0x3f01e00dc05e02c01386, 0x3f01e80e005e02d01406, 0x3f01d00e405e02a01486, 0x3f01e00e405e02c01486, 0x3f01e80e805e02d01506, 0x52028814004402101006, 0x53028814004602101006, 0x5a028814005402101006, 0x54029014004802201006, 0x58029014005002201006, 0x5b029814005602301006, 0x5e029814005c02301006, 0x5a02a014005402401006, 0x5e02a014005c02401006, 0x5e02c014005c02801006, 0x5b02d014005602a01006, 0x5c029014405802201086, 0x5d029014405a02201086, 0x55029814404a02301086, 0x5c029814405802301086, 0x5902a814405202501086, 0x5d02a814405a02501086, 0x5a02c814405402901086, 0x5c02c814405802901086, 0x5d02d014405a02a01086, 0x5602a014804c02401106, 0x5702a014804e02401106, 0x5802b014805002601106, 0x5c02b014805802601106, 0x5c02b814805802701106, 0x5d02b814805a02701106, 0x5d02c014805a02801106, 0x5e02a814c05c02501186, 0x5c02b814c05802701186, 0x5e02b814c05c02701186, 0x5c02d814c05802b01186, 0x5902b015005202601206, 0x5e02b815005c02701206, 0x5a02c815005402901206, 0x5e02c815005c02901206, 0x5802b015405002601286, 0x5902b015405202601286, 0x5d02c015405a02801286, 0x5e02c015405c02801286, 0x5e02c815405c02901286, 0x5b02c015805602801306, 0x5c02c815805802901306, 0x5c02d815805802b01306, 0x5f02e015c05e02c01386, 0x5f02e815c05e02d01386, 0x5f02f015c05e02e01386, 0x5f02d816005e02b01406, 0x5f02f016005e02e01406, 0x5f02d016405e02a01486, 0x5f02e016405e02c01486, 0x5f02f016405e02e01486, 0x5f02d816805e02b01506, 0x5f02e816805e02d01506, 0x52028814006403101806, 0x53028814006603101806, 0x5a028814007403101806, 0x54029014006803201806, 0x58029014007003201806, 0x5b029814007603301806, 0x5a02a014007403401806, 0x5b02c014007603801806, 0x5e02c014007c03801806, 0x5b02d014007603a01806, 0x5c029014407803201886, 0x5d029014407a03201886, 0x55029814406a03301886, 0x5c029814407803301886, 0x5902a814407203501886, 0x5d02a814407a03501886, 0x5a02c814407403901886, 0x5c02c814407803901886, 0x5d02d014407a03a01886, 0x5602a014806c03401906, 0x5702a014806e03401906, 0x5802b014807003601906, 0x5c02b014807803601906, 0x5c02b814807803701906, 0x5d02b814807a03701906, 0x5d02c014807a03801906, 0x5e02a814c07c03501986, 0x5c02b814c07803701986, 0x5e02b814c07c03701986, 0x5c02d814c07803b01986, 0x5902b015007203601a06, 0x5e02b815007c03701a06, 0x5a02c815007403901a06, 0x5802b015407003601a86, 0x5902b015407203601a86, 0x5d02c015407a03801a86, 0x5e02c815407c03901a86, 0x5b02c015807603801b06, 0x5c02c815807803901b06, 0x5c02d815807803b01b06, 0x5f02e816807e03d01d06, 0x63030818008604102006, 0x6a030818009404102006, 0x64031018008804202006, 0x6b031818009604302006, 0x6a032018009404402006, 0x6e032018009c04402006, 0x6c031018409804202086, 0x65031818408a04302086, 0x6c031818409804302086, 0x69032818409204502086, 0x6d032818409a04502086, 0x6a034818409404902086]
private def coreWords_10 : List Nat := [0x6c034818409804902086, 0x6d035018409a04a02086, 0x66032018808c04402106, 0x67032018808e04402106, 0x68033018809004602106, 0x6c033018809804602106, 0x6c033818809804702106, 0x6d033818809a04702106, 0x6c033818c09804702186, 0x6c035818c09804b02186, 0x69033019009204602206, 0x6a034819009404902206, 0x68033019409004602286, 0x69033019409204602286, 0x6d034019409a04802286, 0x6e034019409c04802286, 0x6b034019809604802306, 0x6c034819809804902306, 0x6c035819809804b02306, 0x6f036019c09e04c02386, 0x6f03701a009e04e02406, 0x7d03901c409a04202086, 0x6203081800a405102806, 0x6a03081800b405102806, 0x6803101800b005202806, 0x6b03181800b605302806, 0x6e03181800bc05302806, 0x6a03201800b405402806, 0x6b03401800b605802806, 0x6e03401800bc05802806, 0x6b03501800b605a02806, 0x6503181840aa05302886, 0x6c03181840b805302886, 0x6d03281840ba05502886, 0x6c03481840b805902886, 0x6d03501840ba05a02886, 0x6703201880ae05402906, 0x6803301880b005602906, 0x6e032818c0bc05502986, 0x6c033818c0b805702986, 0x6e033818c0bc05702986, 0x6c035818c0b805b02986, 0x6903301900b205602a06, 0x6e03381900bc05702a06, 0x6a03481900b405902a06, 0x6e03481900bc05902a06, 0x6803301940b005602a86, 0x6903301940b205602a86, 0x6d03401940ba05802a86, 0x6e03401940bc05802a86, 0x6e03481940bc05902a86, 0x6b03401980b605802b06, 0x6c03481980b805902b06, 0x6c03581980b805b02b06, 0x6f036019c0be05c02b86, 0x6f036819c0be05d02b86, 0x6f037019c0be05e02b86, 0x6f03581a00be05b02c06, 0x6f03681a00be05d02c06, 0x6f03701a00be05e02c06, 0x6f03501a40be05a02c86, 0x6f03601a40be05c02c86, 0x6f03581a80be05b02d06, 0x6f03681a80be05d02d06, 0x6f03601ac0be05c02d86, 0x7a03a01c00b405402806, 0x7c03901c40b805202886, 0x7503981c40aa05302886, 0x7c03981c40b805302886, 0x7d03a81c40ba05502886, 0x7c03c81c40b805902886, 0x7d03d01c40ba05a02886, 0x7603a01c80ac05402906, 0x7803b01c80b005602906, 0x7d03b81c80ba05702906, 0x7d03c01c80ba05802906, 0x7c03b81cc0b805702986, 0x7c03d81cc0b805b02986, 0x7903b01d00b205602a06, 0x7a03c81d00b405902a06, 0x7e03c81d00bc05902a06, 0x7803b01d40b005602a86, 0x7903b01d40b205602a86, 0x7d03c01d40ba05802a86, 0x7b03c01d80b605802b06, 0x7c03c81d80b805902b06, 0x7c03d81d80b805b02b06, 0x7f03d81e00be05b02c06, 0x7f03d01e40be05a02c86, 0x7203881c00c406103006, 0x7303881c00c606103006, 0x7403901c00c806203006, 0x7803901c00d006203006, 0x7a03a01c00d406403006, 0x7e03a01c00dc06403006, 0x7e03c01c00dc06803006, 0x7d03901c40da06203086, 0x7503981c40ca06303086, 0x7c03981c40d806303086, 0x7903a81c40d206503086, 0x7a03c81c40d406903086, 0x7703a01c80ce06403106, 0x7c03b81c80d806703106, 0x7e03b81cc0dc06703186, 0x7e03b81d00dc06703206, 0x7e03c81d40dc06903286, 0x7f03e01dc0de06c03386, 0x7f03f01dc0de06e03386, 0x7f03d81e00de06b03406, 0x7f03e81e00de06d03406, 0x7f03f01e00de06e03406, 0x7f03d01e40de06a03486, 0x7f03e01e40de06c03486, 0x7f03f01e40de06e03486, 0x7f03e81e80de06d03506, 0x7f03e01ec0de06c03586, 0x21010004402000100006, 0x22010004802000200006, 0x23010004c02000300006, 0x24010005002000400006]
private def coreWords_11 : List Nat := [0x28010006002000800006, 0x2a010006802000a00006, 0xac04001000004, 0x2e010007802000e00006, 0x23010804c02200300086, 0x25010805402200500086, 0x2a010806802200a00086, 0x2c010807002200c00086, 0x2d010807402200d00086, 0x24011005002400400106, 0x26011005802400600106, 0x27011005c02400700106, 0x28011006002400800106, 0x2c011007002400c00106, 0x2d011007402400d00106, 0x25011805402600500186, 0x27011805c02600700186, 0xac04601300184, 0x2e011807802600e00186, 0x26012005802800600206, 0x27012005c02800700206, 0x29012006402800900206, 0x2a012006802800a00206, 0x2e012007802800e00206, 0x26012805802a00600286, 0x29012806402a00900286, 0x2d012807402a00d00286, 0x2e012807802a00e00286, 0x29013006402c00900306, 0xac04c01600304, 0x2c013807002e00c00386, 0x2d013807402e00d00386, 0x2e013807802e00e00386, 0x2f013807c02e00f00386, 0xac05001800404, 0x2d014007403000d00406, 0x2e014007803000e00406, 0x2a014806803200a00486, 0x2c014807003200c00486, 0x2e014807803200e00486, 0x2f014807c03200f00486, 0xac05401a00504, 0x2d015007403400d00506, 0xb005601c00604, 0xbc05601f00784, 0x2f016807c03a00f00686, 0x2f017007c03c00f00706, 0x31018004402000100006, 0x32018004802000200006, 0x34018005002000400006, 0x3a018006802000a00006, 0xec06001000004, 0x3e018007802000e00006, 0x32018804802200200086, 0x33018804c02200300086, 0x35018805402200500086, 0x3a018806802200a00086, 0x3c018807002200c00086, 0x3d018807402200d00086, 0x34019005002400400106, 0x36019005802400600106, 0x37019005c02400700106, 0x3c019007002400c00106, 0x3d019007402400d00106, 0x35019805402600500186, 0x37019805c02600700186, 0xec06601300184, 0x3e019807802600e00186, 0x3601a005802800600206, 0x3701a005c02800700206, 0x3a01a006802800a00206, 0x3e01a007802800e00206, 0x3601a805802a00600286, 0x3801a806002a00800286, 0x3901a806402a00900286, 0x3d01a807402a00d00286, 0x3e01a807802a00e00286, 0x3901b006402c00900306, 0xec06c01600304, 0x3c01b007002c00c00306, 0x3c01b807002e00c00386, 0x3d01b807402e00d00386, 0x3e01b807802e00e00386, 0xec07001800404, 0x3d01c007403000d00406, 0x3a01c806803200a00486, 0x3c01c807003200c00486, 0x3e01c807803200e00486, 0xec07401a00504, 0x3d01d007403400d00506, 0xf007601c00604, 0x41020004402000100006, 0x42020004802000200006, 0x44020005002000400006, 0x12c08001000004, 0x4e020007802000e00006, 0x42020804802200200086, 0x43020804c02200300086, 0x45020805402200500086, 0x4c020807002200c00086, 0x4d020807402200d00086, 0x44021005002400400106, 0x47021005c02400700106, 0x48021006002400800106, 0x4c021007002400c00106, 0x4d021007402400d00106, 0x45021805402600500186, 0x47021805c02600700186, 0x12c08601300184, 0x4e021807802600e00186, 0x46022005802800600206, 0x47022005c02800700206, 0x49022006402800900206, 0x4a022006802800a00206, 0x4e022007802800e00206, 0x46022805802a00600286, 0x48022806002a00800286, 0x49022806402a00900286, 0x4d022807402a00d00286, 0x4e022807802a00e00286]
private def coreWords_12 : List Nat := [0x49023006402c00900306, 0x12c08c01600304, 0x4c023807002e00c00386, 0x4d023807402e00d00386, 0x4e023807802e00e00386, 0x4f023807c02e00f00386, 0x12c09001800404, 0x4d024007403000d00406, 0x4e024007803000e00406, 0x4a024806803200a00486, 0x4c024807003200c00486, 0x4e024807803200e00486, 0x4f024807c03200f00486, 0x12c09401a00504, 0x4d025007403400d00506, 0x13009601c00604, 0x13c09601f00784, 0x4f026807c03a00f00686, 0x4f027007c03c00f00706, 0x31018008404000100006, 0x32018008804000200006, 0x33018008c04000300006, 0x34018009004000400006, 0x3a01800a804000a00006, 0x3e01800b804000e00006, 0x32018808804200200086, 0x33018808c04200300086, 0x35018809404200500086, 0x3901880a404200900086, 0x3a01880a804200a00086, 0x3c01880b004200c00086, 0x3d01880b404200d00086, 0x34019009004400400106, 0x36019009804400600106, 0x37019009c04400700106, 0x3801900a004400800106, 0x3c01900b004400c00106, 0x3d01900b404400d00106, 0x35019809404600500186, 0x37019809c04600700186, 0x3c01980b004600c00186, 0x3e01980b804600e00186, 0x3601a009804800600206, 0x3701a009c04800700206, 0x3a01a00a804800a00206, 0x3e01a00b804800e00206, 0x3601a809804a00600286, 0x3901a80a404a00900286, 0x3d01a80b404a00d00286, 0x3e01a80b804a00e00286, 0x3801b00a004c00800306, 0x3901b00a404c00900306, 0x3c01b00b004c00c00306, 0x3c01b80b004e00c00386, 0x3d01b80b404e00d00386, 0x3e01b80b804e00e00386, 0x3f01b80bc04e00f00386, 0x3d01c00b405000d00406, 0x3e01c00b805000e00406, 0x3a01c80a805200a00486, 0x3c01c80b005200c00486, 0x3e01c80b805200e00486, 0x3f01c80bc05200f00486, 0x3d01d00b405400d00506, 0x3f01d00bc05400f00506, 0x3f01e00bc05800f00606, 0x3f01e80bc05a00f00686, 0x3f01f00bc05c00f00706, 0x31018008404001100806, 0x32018008804001200806, 0x33018008c04001300806, 0x34018009004001400806, 0x3801800a004001800806, 0x3a01800a804001a00806, 0x32018808804201200886, 0x33018808c04201300886, 0x35018809404201500886, 0x3901880a404201900886, 0x3a01880a804201a00886, 0x3c01880b004201c00886, 0x3d01880b404201d00886, 0x34019009004401400906, 0x36019009804401600906, 0x37019009c04401700906, 0x3801900a004401800906, 0x3c01900b004401c00906, 0x3d01900b404401d00906, 0x35019809404601500986, 0x37019809c04601700986, 0x3c01980b004601c00986, 0x3e01980b804601e00986, 0x3601a009804801600a06, 0x3701a009c04801700a06, 0x3901a00a404801900a06, 0x3a01a00a804801a00a06, 0x3e01a00b804801e00a06, 0x3601a809804a01600a86, 0x3801a80a004a01800a86, 0x3901a80a404a01900a86, 0x3d01a80b404a01d00a86, 0x3e01a80b804a01e00a86, 0x3801b00a004c01800b06, 0x3901b00a404c01900b06, 0x3c01b00b004c01c00b06, 0x3c01b80b004e01c00b86, 0x3d01c00b405001d00c06, 0x3a01c80a805201a00c86, 0x3c01c80b005201c00c86, 0x3d01d00b405401d00d06, 0x5102800c406002101006, 0x5202800c806002201006, 0x5302800cc06002301006, 0x5402800d006002401006, 0x5802800e006002801006, 0x5a02800e806002a01006, 0x5e02800f806002e01006, 0x5202880c806202201086, 0x5302880cc06202301086, 0x5502880d406202501086, 0x5902880e406202901086]
private def coreWords_13 : List Nat := [0x5a02880e806202a01086, 0x5c02880f006202c01086, 0x5d02880f406202d01086, 0x5402900d006402401106, 0x5602900d806402601106, 0x5702900dc06402701106, 0x5802900e006402801106, 0x5c02900f006402c01106, 0x5d02900f406402d01106, 0x5502980d406602501186, 0x5702980dc06602701186, 0x5c02980f006602c01186, 0x5e02980f806602e01186, 0x5602a00d806802601206, 0x5702a00dc06802701206, 0x5902a00e406802901206, 0x5a02a00e806802a01206, 0x5e02a00f806802e01206, 0x5602a80d806a02601286, 0x5802a80e006a02801286, 0x5902a80e406a02901286, 0x5d02a80f406a02d01286, 0x5e02a80f806a02e01286, 0x5902b00e406c02901306, 0x5c02b00f006c02c01306, 0x5c02b80f006e02c01386, 0x5d02b80f406e02d01386, 0x5e02b80f806e02e01386, 0x5f02b80fc06e02f01386, 0x5d02c00f407002d01406, 0x5e02c00f807002e01406, 0x5a02c80e807202a01486, 0x5c02c80f007202c01486, 0x5e02c80f807202e01486, 0x5f02c80fc07202f01486, 0x5d02d00f407402d01506, 0x5f02d00fc07402f01506, 0x5f02e00fc07802f01606, 0x7103801840c004102006, 0x7403801900c004402006, 0x7203881880c204202086, 0x73038818c0c204302086, 0x7503881940c204502086, 0x7903881a40c204902086, 0x7603901980c404602106, 0x7603a01980c804602206, 0x7503881940c205502886, 0x7c03881b00c205c02886, 0x7d03881b40c205d02886, 0x77039019c0c405702906, 0x7503981940c605502986, 0x77039819c0c605702986, 0x7b03981ac0c605b02986, 0x7703a019c0c805702a06, 0x7803a81a00ca05802a86, 0x7803b01a00cc05802b06, 0x7903b01a40cc05902b06, 0x7c03b01b00cc05c02b06, 0x7d03b81b40ce05d02b86, 0x7f03b81bc0ce05f02b86, 0x7f03c01bc0d005f02c06, 0x7a03c81a80d205a02c86, 0x7e03c81b80d205e02c86, 0x7f03d01bc0d405f02d06, 0x7c03d81b00d605c02d86, 0x7f03e01bc0d805f02e06, 0xc004001000004, 0xc404201100084, 0xc804401200104, 0xcc04601300184, 0xd004801400204, 0xd404a01500284, 0xd804c01600304, 0xdc04e01700384, 0xe005001800404, 0xe405201900484, 0xe805401a00504, 0x3b01582, 0xf005801c00604, 0xf405a01d00684, 0xf805c01e00704, 0xfc05e01f00784, 0x3e01d00c804c02200500180048, 0x7e03d01c80cc06202501180848, 0xbe05d02c814c0a204502181048, 0xfe07d03c81cc0e206503181848, 0x6f83f82, 0x10007f03783, 0xff06f84003, 0x10106e83f03, 0x20210207e03704, 0x10306d83e83, 0x2f81f82, 0x13e03f01783, 0x7f02f84f83, 0x13f02e81f03, 0x27e14003e01704, 0x27e07d02e85004, 0x14102d81e83, 0x28214203d01684, 0x28207b02d85084, 0x14302c81e03, 0x28614403c01604, 0x28607902c85104, 0x14502b81d83, 0x17c03f01783, 0x7f02f85f03, 0x17d02e81f03, 0x2fa17e03e01704, 0x2fa07d02e85f84, 0x17f02d81e83, 0x2fe18003d01684, 0x2fe07b02d86004, 0x18102c81e03, 0x30218203c01604, 0x30207902c86084, 0x18302b81d83, 0xf80f82, 0x1fa01f00783, 0x1fb00e80f03]
private def coreWords_14 : List Nat := [0x3f61fc01e00704, 0x3f603d00e87f04, 0x1fd00d80e83, 0x3fa1fe01d00684, 0x1ff00c80e03, 0x23801f00783, 0x47223a01e00704, 0x47203d00e88e84, 0x23b00d80e83, 0x47623c01d00684, 0x47603b00d88f04, 0x23d00c80e03, 0x47a03900c88f84, 0x11f89002, 0x24100a80d03, 0x33401f00783, 0x33500e80f03, 0xf81782, 0x3f202f00783, 0x3f300e81703, 0x7e63f402e00704, 0x7e605d00e8fd04, 0x3f500d81683, 0x7ea3f602d00684, 0x7ea05b00d8fd84, 0x3f700c81603, 0x7ee05900c8fe04, 0x3f91fd01583, 0x3fb00a81503, 0x4b002f00783, 0x4b100e81703, 0x9624b202e00704, 0x96205d00e92c84, 0x4b300d81683, 0x9664b402d00684, 0x4b500c81603, 0x5ae03f00783, 0x5af00e81f03, 0xf80602, 0xae200f00603, 0xae300e80483, 0x15c6ae400e00484, 0x15c601d009ab904, 0x572806c2, 0xae557300683, 0x15ceae800c00104, 0xae957500383, 0xaeb00a80183, 0x15d6aec00a00184, 0x15d6015003abb04, 0x15da013001abb84, 0x15deaf000f00404, 0x15e2af200700304, 0x15e6af400d00304, 0xaf500580503, 0x15eaaf600a00284, 0x15ea015005abd84, 0xaf700480283, 0x15ee00b004abe04, 0x15f2009003abe84, 0x15f6afc00800104, 0x15fa003000abf84, 0x15fe01d000ac004, 0xb0101f80e03, 0x1602b0201f00e04, 0x160203f01cac084, 0xb0301e80c83, 0xf80482, 0xbe000f00483, 0xbe100e80783, 0x17c2be200f00704, 0xbe300d80203, 0x17c6be400d00204, 0xbe500c80083, 0x17cabe600c00084, 0x17ca019001af984, 0xbe75f400283, 0xbe900a80303, 0x17d2bea00a00304, 0x17d6bec00c00484, 0xbed00880703, 0xf80702, 0xcde00f00703, 0x19bece000e00404, 0xce100d80183, 0x19c2ce200d00184, 0xce300c80483, 0x19c6019009b3904, 0xce567300203, 0xce700a80383, 0x19cece800a00384, 0xce900980783, 0xf80102, 0xddc00f00103, 0xddd00e80083, 0x1bbadde00e00084, 0x1bba01d001b7784, 0xddf00d80383, 0x1bbede000d00384, 0xde100c80403, 0x1bc2de200c00404, 0xde36f200303, 0xde500a80203, 0x1bca015004b7984, 0x1bce013000b7a04, 0x1bd2dea00c00404, 0x1bd6dec00d00384, 0xded6f700303, 0x1bde00b003b7c04, 0x1be2015004b7c84, 0x1be600b003b7d04, 0x1beadf600f00104, 0x1bee01d001b7e04, 0x1bf2013000b7e84, 0xdfb01f80903, 0x1bf603f012b7f04, 0xdfd01e80883, 0xf80082, 0xeda00f00083, 0xedb00e80603]
private def coreWords_15 : List Nat := [0x1db6edc00e00604, 0x1db601d00cbb704, 0xedd00d80283, 0x1dbaede00d00284, 0x1dbe019000bb804, 0xee177100503, 0x1dc6ee400d00504, 0x1dca013002bb984, 0x1dce013008bba04, 0x1dd2eea00700184, 0xeeb00680203, 0xf80402, 0xfd800f00403, 0xfd900e80003, 0x1fb2fda00e00004, 0x1fb201d000bf684, 0xfdb00d80303, 0x1fb6fdc00d00304, 0x1fb601b006bf704, 0xfdd00c80783, 0x1fbafde00f00604, 0xfdf7f000683, 0xfe100a80283, 0x1fc2fe200a00284, 0x1fc2015005bf884, 0xfe300980703, 0x1fc6fe400e00484, 0x1fc601d009bf904, 0x1fcafe600800104, 0xfe77f400383, 0x1fd2fea00700304, 0x1fd600b004bfb04, 0x1fda009003bfb84, 0x1fde015003bfc04, 0x1fe2ff200c00104, 0xff300180483, 0x1fe6ff400900084, 0x1fe6013001bfd04, 0x1feaff600100004, 0x1fea003000bfd84, 0xff701f80c03, 0x1fee03f018bfe04, 0xff901e80803, 0x1ff2ffa01e00804, 0xffb01d80b03, 0xf80002, 0x10d600f00003, 0x10d700e80103, 0x21af0d800e00104, 0x21ae01d002c3604, 0x10d900d80503, 0x21b30da00d00504, 0x21b201b00ac3684, 0x10db00c80703, 0x21b70dc00e00604, 0x21b601d00cc3704, 0x10dd86f00183, 0x86f80542, 0x10df87000503, 0x10e100980403, 0x21c2013008c3884, 0x10e300880083, 0x21c6011001c3904, 0x21cb0e600700204, 0x21ce00d005c3a04, 0x10e900580683]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15
private def coreClauses := coreWords.map fun w => (unpackEntry 0 13 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 31969024 0 ps29 [(11, false), (27, false)] 1866 c29_n12_n28input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 31969024 0 ps29 [(11, false), (27, false)] 1866 c29_n12_n28input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x1ec0c003e00e005050ce, 0x1ec0f803e00e005050f3, 0xd80640f8068030007060f5, 0x8c04200d005802400e005001800490f8, 0x3d011801c00a0b003e01c00cc06403101700a00460220108f0fd, 0x2a41480a203301880b40460220108910c, 0x3d811c08803e00e0050610d, 0x1a80ac02203e01e0070611d, 0xfd80d404a0260050018611e, 0x3201102e013809004000f0070811f, 0xc804401e01e00e00686120, 0x13207903a817c0a204f026812c07a03b01880a404200d005801c00a003000832817409a0480230114088042020810007c03d01980c805c02b011a4121, 0x5702481a80cc06201800b004801e00d0050b123, 0x3d80640c003e00e00506127, 0x7f03d81c402207803b01b00c805c029012008c04000e0060f128, 0x2b812c0dc06800700206129, 0xd404a0a003a01900c00540220100912a, 0xf605702881240f00620290118812b, 0xf406a07803b01b0512c, 0x2f81340d40660310128612d, 0x8803c0f00720310060612e, 0x2e81540f006c0320110612f, 0x1fc0ce05f02381b05130, 0x2cc06602f00d804c00a07a03701909153, 0xd406207803b01985158, 0x1a81e00ec06c03300e06170, 0x7b02f015007c01c00d00507171, 0xf406a0a803e01d00d005c02a01209172, 0x28811c0e807200a00486173, 0xae04a01e00e805401c00d00288174, 0x1f40ca07803b01c80d003e01300509175, 0x2980f006a03301800b004a02301009176, 0x1a80cc04a00d001800415007803a01c80d806a031015009804802201012177, 0x2a40ba035019809402200d003801400607803b01c80d806a03301900c405002601115178, 0x19e057028813c09a0b605802b08179, 0x1de057028813c09a0b605802b0817b, 0x152039014809c0460580230108818d, 0xbe06c03501980c404a01600a881ac, 0x34407e03b01a80c405202105f02e81680940440200d1af, 0x6781fc0d203501980bc17c0b405902a0a1bc, 0x1f40f6073038819402200707703b01d00e406702e81640b005702b014802c014009151bd, 0x29c0fe07d03d81cc0e206502f81740a204f026812406a033017804400e0b405902b815803a012006991cb, 0x7781fc0d203501980bc17c0b405902a0a1cc, 0xa905180cc04a011006800c0f007603901b00d40500260110f1ce, 0x7501a81e00ec06c01f003071cf, 0x8801c0b8052024007061d0, 0x29406a03301282b015007803901b00d40540240100d1d1, 0x16a03901a80bc04a058027011081d3, 0x5280d4066025006800415007803901b00d40540240100e1d4, 0xd00082a014807203601a809c0480220100b1d6, 0x3f81dc0ce05f02b851d7, 0xa105902b00f007203601a871d8, 0x7f033815c0e406c02601207219, 0x18605f02b81440860be05b02c0821b, 0x338403201503901b00d401a00900289222, 0x1d80e40b804802000a06223, 0x3d81840d803801900b06225, 0x7a03b068032813809a0480228822f, 0x1ba0d702b812c09001c00700208238, 0x640120a403c01a00c80580240110923a, 0x4b00e817009c0480040010723b, 0x2600505602a00e406c0340190823c, 0x2f015007203601a80b804e0240100923d, 0x17a0a9051820c07802800e0020823e, 0xaf05902a80e406c0350188723f, 0x1a80940f806602e01186240, 0x17a0b501a80c40f806602e01188242, 0xbd05302800ec06603101807243, 0xa803c0b805202500706244, 0x15a035013803400600103a01800a80460210100c246, 0x1fa81e80d405a02500286247, 0x1f40ea0b80560290524a, 0x3e40f607903581640a20ba05802a8924b, 0x2702f01500a404801a00c8724c, 0x10607f03e81c40c601e00e00408257, 0x57028810c0f806e03401707286, 0x3301f00e803c01a00800387288, 0x1d80cc06002f01680a805201f00d09289, 0xc405e05402901085291, 0x19a07f03e81bc0da0be05e02b88296, 0x7f03e81b40d405a0250108729b, 0x381780b40540290050629f, 0x19600b0048014002088042020082a0, 0xfc05a046021010052a3, 0x1f80b40a804202000d062a5, 0xf806422a6, 0xbe04101f81b00d0064023009804000c0050018c2a7, 0x1d80b40b804000e000062a8, 0xb406801e00a000052a9, 0xd405a02100c807052ac, 0xb404201900e000052ad, 0x14806402a02000e000062ae, 0x2b012807c02000e000062af, 0x13f02e80f400e056026006872b0, 0x1740b604601c009852b2, 0xfdb00d801c32b3, 0x25815807c02000f000062b5, 0x1f40ea058026011052ba, 0x3a81c40f801c007001863cc, 0x7d03b817407401e00d0060744a, 0x17603d01d80a40f806802e012084a6, 0x59823c0f2073031813c09603d01080340160090038014006001033017124a8, 0x28207a01d006844c4, 0x2a00f00e000044c5, 0x1881e80e806201f00e806801e00d0038a4d0, 0x10d986d005034d1, 0x4e02500f005044d2, 0x7f03b81d40d6018007001074d3, 0x5d027802400e03a01700780300140090038b4df, 0x17c0a604102e007003400e003001094e5, 0x3f81ac0f801c004000064f1, 0xfe07903b817c0f807a035016809401c0070020c4f2, 0x28810c0b801c007002064f3, 0x3f603901a806c04001c004000084f4, 0x11c08a01e00a004854f5, 0x27e07d02e81640f405a00d005084f6, 0x2f81040a403201600a864f7, 0xd405a03e00e003854f8, 0xfa07701d00b805402200d003884f9, 0xf406a078036019054fa]
private def patchWords0_1 : List Nat := [0x4e01503d01900b805202500f007402a00e0068c4fb, 0x2f814409205600c001864fc, 0x7f035809c0e8064014008074fd, 0x1503d01a80c806200d000874ff, 0x10409804801900b805802800700209500, 0xa40460a403401900c404802201089501, 0x13f03e81e00b405602501180380180050018b502, 0x3e817c08e03d014805400a06e034015809803a01a00c0e503, 0xec058027011806803000a00408504, 0x4f004801c00605c01d00c805802a01100780300140090038f505, 0x7702e813c01200701c00c805802a01300780300140090038f506, 0x29814007403000d00406507, 0x29815007403400d00506508, 0x2a813c0a403201600a86509, 0x15409e03001600a8550a, 0x48014007403000d0040650b, 0x3b817c09e04b017817007403201500880340140090040e50c, 0x1b80b805a02700e003801a00c0038950d, 0x3781d806803000a0040650e, 0x7f03901b006402c01500a0750f, 0x3b81cc07402e00d00386510, 0x7703a81bc0e403201600a87511, 0xde05f02c814c0ec05c01c00d006402c01500a003801800a00410512, 0xa605c02700e006803201700b005402800f006002801200800390513, 0x3c81d40b805000e00406514, 0xcc04200d005802400e00500180049515, 0x7d03a81bc0c803801600907516, 0xfc072033012808c04205c029013806802e00e006802801200800391517, 0xcc04a023010814806801e00d00600280120080038d518, 0x1c00a0ae03701980c804e02301109519, 0xbe047036019009404801600a8851a, 0x5b02b825007403400d0050751b, 0x3a817c0b804a02400f005802a0130070a51c, 0x16808c04203200f0048651d, 0x2b814c07402e00d0038651e, 0x16c0b208e01d00e005c01a00c0038951f, 0x1bc0f406a01d00d006002a00d00509520, 0x3a81bc0d403001600a86521, 0x3f81b40f805c02301006523, 0x9503d81dc0aa05102680e806002c00d0040b524, 0x7b03b825007403400d0050753d, 0x7e03e007835e3, 0x5d02a815807401e00d00607623, 0x5902a825807003400c0050763e, 0x4b81dc0b204e01d00e005c01a00c0038a640, 0x4b81dc0b208e01d00e005c01a00c0038a641, 0xa6035010802400e00503b017009c03201800b005002400c00390643, 0x12207903981c407003200c00488648, 0x2e813c06a031004801c06402c01500780300140090038e649, 0x7d03b824007803000e0040764a, 0x9e05602500c806002a0110040864b, 0x278084012007001817007403201100780300140090038e64c, 0x1dc0be04a01700b00540280130090964e, 0x1dc0ba021004801c06402c01400780300140090038d64f, 0x2440e607102e814409a04901e00c805802800e0048d650, 0x5d02b824007803000e00407651, 0x3f81ac0dc04e02401106655, 0xae04f01a00c805802a00a00488656, 0xba07a02700e803c01a00c00388658, 0x3b817007803801900c00380180090040a659, 0x7f03801b00a004c0250110766a, 0x3e817c0a604f01a81a009004402000e006402e015008803801800900392670, 0xee05d003814807003200f00680300140090038c672, 0x1740b605301c00985673, 0x2f85f02682, 0x1810c101e0368a, 0x4b015807003400c0050668d, 0xbe81dc0ba05301c00c805802a00f00680300140080038e69a, 0x558034016009003801400600103301880c004c0240110e6a1, 0x17c07a035018808c01a00b003801400606a03201880a0048023011008002c014009156b4, 0xedb76e006036b5, 0xae3572004836b9, 0x1fc0ce02c014009056d3, 0x15c09e072035018856e1, 0xa3018808c01a00b004801400600103401900c00500260128f6ec, 0x5280d4066025006802c01200500180040f007203601a80c405402401012705, 0x6c03202601000785708, 0xfa03503b016807803a01700700340180080038c713, 0xfd900ebf683717, 0xc40460a403801900c405002201089718, 0xfdb00dbf70371a, 0x3a81bc05802a0060028674a, 0xec05a0760330180574b, 0x2b81140f80720350128674c, 0x15c09606e0340190574d, 0x5703d01b80d00640270110774e, 0x7ea07a02d00e8474f, 0x4f03601a00c806002401107750, 0x491fa01f00d406602e01287751, 0x3501581e00ec06e03601987752, 0x6c01a07603301805753, 0xd81d80e806603000006754, 0x2b813c0e806c03501a00c004801600a8a755, 0x5202300f00404756, 0x7e01f00783757, 0x2b812c09002e01400906758, 0x1f80a40d406603100886759, 0xd404e0a203a01980c40540230108975a, 0x3f02e013809004601e00b8775b, 0x6b03e017009003c0140078775c, 0x2f811c0d80680320120675d, 0x1780b40e807203100c8675e, 0x5703901b00d00640260120775f, 0x5d02b81f007c03a00f00687760, 0x3f81bc0c607600800306761, 0xfdd7ef00783762, 0xec0420b403d01d00c005a02a01009763, 0x27012802400e0a003301800900460220100b764, 0x28407a03b013809404200f00081700b404e0230110d765, 0x25810409c03e01c00b86766, 0x3981f00d406602e013808c01c0080028a767, 0x2f8c03201100780685768, 0x3f81dc0be04d03301806769, 0x15c0a607a0370190576a, 0xee07302b814c476b, 0x780040f80720350078676c, 0xa501a80cc04a00d005801400607403901b00d406202a0108f76d, 0x1e80d40f006c03200e0676e, 0x23b00d88f0376f, 0x2f017003c01200800386770]
private def patchWords0_2 : List Nat := [0x1903e01a80cc06000e00187771, 0x28207b02d81640f806802e01008772, 0x3f818409804a01600a86773, 0x2d815c0f807203401706774, 0x2d815c0b801c00900206775, 0x5f02b81240f806a03301707776, 0x2f815c0f806a03301700380120070020a777, 0x1ec0d206601c00985778, 0xd40bc05a02c013807c03800e00689779, 0xc802c0f80680300070677a, 0x17c09206a0330188577b, 0x28207b02d81640a607c0340170877c, 0xd03e01b80d006000e0020777d, 0x7f02b813c0e406a0290130777e, 0x11e06f03b014007403000d0040877f, 0x152009003800c15404a02301088780, 0x17c08e02c01400905781, 0x9e04b01a00504782, 0x2f81340f806603001706783, 0x3640f607903581640a20ba05802a89784, 0x1c605f02b81440860be05b02c00cc0460130088c785, 0x5180f4066031011808401600103e01c00c005c0290128e786, 0x11c04e01d00e005c01a00c00388787, 0x3f81d40d602e01400906788, 0xf607702f812c07e02903e01b00b804c02000e005c02c01200890789, 0x3e81dc0da06902f811412003001600a004801e00e0040e78a, 0x5d02f013803c01a00c0038778b, 0xa3018808c01a00b002800c0e006c0350190b78c, 0x7702f812c04600d005801c00a00301c00c805802a0140090f78d, 0x5f02d010807402a0120088778e, 0xa604f0180040478f, 0xfe06b023010808002c01400908790, 0x7702e00e806803201700b005402800f00680280120080038f791, 0xfe04f039017008c03401900b005402800a0048c792, 0x13c04205c01a00c805c02c01500a004801e00d006002801200800391793, 0x5602100f00604794, 0xee06d029817009c04a01c00c806002c01500a004801e00d006002801200800394795, 0x7f03881bc0cc046021010006402c01500a0b796, 0x1dc0f806602e013809404600e00389797, 0x17c0d0062025012008802c01400909798, 0xee06f01a00c805802a00a00488799, 0x5b029808406803201800b005001e00d00600280120080038f79a, 0x17c0c405202500c805802a0140090979b, 0x9f81c40ba07601c00b004801a00c0050a79c, 0x15c09e0320150088579d, 0x2f814c09e04b02e00e006402e01600a804401c00d00600280120080039279e, 0x1fc0f207103301700a8052025011807402e01400900340140090039179f, 0x1fc0d6048022010057a0, 0xfe06a026012808402c015008887a1, 0x17c0ae04f01d00b0054026012008897a2, 0x3f81a40d402a013008867a3, 0x5040b614201d006857a4, 0x2f813409402a013008867a5, 0x1fc0f406a026012807402c015008897a6, 0x5280f4066025005801c00a07203601a80b804e0230100e7a7, 0xbe03f03501900c4052024011006402c0120088c7a8]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 13)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0xd005802400e005001800470f8, 0x27e07c03d017003801a00c0030810e, 0x12007001817005402201000780300140090038c121, 0x3b817c09206a03301706126, 0x28207d03b817c0d806802401108156, 0x13e069030817c08a02801200808167, 0x13c06605c015008804001e00d00600280120080038d16f, 0x49815c0a605101800406172, 0x16a03d01a80c415405c0280128817a, 0xd605f023810041af, 0x2f802400e005001800461bb, 0x3f81ec0c2018009003061bf, 0x1a203501980c4046094049020881c4, 0x13c09605e00f005051d1, 0x3f81b40c00260110080621b, 0x3b817c09e04b035017005802a00f00680280120080028e22f, 0xfa05601c00d006401800a00488242, 0x3f81dc0d005c02a01480980480220100a24b, 0x1f40be05302781a009004401c00c805c02a011007003001400900391295, 0x15c0a602d02e013805c01c00d00389297, 0x5f02580d40b802c014008072a0, 0xea06e02e016009c01c00c003882bf, 0x34810404607a03701980c8060027011804802000d0038e2c3, 0xd205503601a80c8056026012807002c0120060c2c7, 0x13e06902f8114082028012008082c9, 0x17c09e02d02e00e006402e015009804402000e00680300140090039146b, 0x5a02700f005044a6, 0x5f029012806402c015008874a8, 0xec07205c024010054a9, 0x4f025003c01a00a004864af, 0xb404601e00e003854be, 0x8c044021010004402000f005084bf, 0x3b818c0b804e00e003864df, 0xbe04f02580b40b8048015009804402000e0050c4f0, 0x13e06302f811408202401100808505, 0xcc0b802a013008804001e00d00600280120080038d506, 0x1d40dc06802e013809004400e0038950c, 0x4b010802400e00502e013806402200c0038b512, 0x12a05902a813c08a03801700908513, 0x8303f81dc0e206300f00407515, 0x5f03b01a80b801e00d00500240100060028b517, 0x7b03b81ac0b804e00e0038754d, 0xfa05f01d80d40f407603501a00b404e026011005801e00d005002401000700294572, 0x11607903781ac07002e00c003885aa, 0x5f02401100580280120080763f, 0x17c09602b02e012005002000f00509642, 0x1fc0d602801200805643, 0x3f819c0d004c02401106647, 0x3d81dc0d401c00900286648, 0x7702780cc05a05c02400a804402000f00680280120080038f649, 0x1f40f208e01e00e005c01c00c0038964b, 0x1dc0de0320150088564c, 0x17d09f819406602f01681e80ec05c00a0040b64f, 0x5802400e00500180046659, 0x79038825807003000c00407670, 0x17c09202a01300885672, 0x19c0be06802401100800260110080969a, 0x2e81780ac01e00c005066a1, 0x2fe07d0c101e80b405400d005086ec, 0xfa07504f024803c01a00a00488705, 0x3e01a80b804e02300780240100060028a767, 0x1f40ea05702581a80d003001600a8977f, 0x14103e81dc0be06a02d01087780, 0xbe0680320188094048022010005802400f0040c784, 0x5602900f00604785, 0x1fc0d4062026012008802a01300889789, 0x5f02b810407a03502e016005801c0090028b78a, 0x2f817408605800c00306791, 0x5602500f00504792, 0x6803001700a804802201007793, 0x2f812c09002801200806795, 0xd605f02981e80ec05c00e00680280100070028c799, 0x2b034018009004000f0060779a, 0x13e05f022810c0820240110080879e, 0x18c09207a035016809c04a02300e005c02600d0038d79f, 0x18409207603501a00cc05c01600a004001e00d0060028012008003917a7, 0xbe04901f80b40d0064030007803801800a0038c7a8, 0x13e07f033818c11402a013008887a9, 0x1fc07e029035013009402c015008897aa, 0x11e079035814c09e04301c00c805402200c0048c7ab, 0xfa05302780ec04e05c02b01200300140090040c7ac, 0x7602105a02880f4074031018087ad, 0x5a80f406a03100580040b80500250100a7ae, 0xfe06a026012805802a013008887af, 0x7f03781840d403201600a877b0, 0x2f813408c026011008067b1, 0x4f81fc0fa07503481840780340140080a7b2, 0x5f035012805802a013008877b3, 0x7702f817400e00100f00680280120080028b7b4, 0x4fc07a0aa03e01e80d405c025006897b5, 0xd605f03d01d80b801c00d00500240100060028c7b6, 0x9703e81dc0e609e00f004877b7, 0x13f01681f00f405c00e006877b8, 0x12a05d02a812c08e03c015009887b9, 0x59028827812c01e00c004077ba, 0xd203d01a809c0d8064016009087bb, 0x7d03b81cc0be04f02480ac0f406e03601a80980280120050f7bc, 0x15e02f01680ac0d806a026012887bd, 0x2400e0ae03701a00cc04e024011897be, 0x12e07d03b81bc13c01e00e003887bf, 0x9e04b00d003c01800a004077c0, 0x1fc0da026011008057c1, 0x61027812405605c013008804001e00d00600280120080038f7c2, 0x6f03b00b0030014008003077c3, 0x3b817c01e001035017005801e00d00500240100060028e7c4, 0xbe04903501980c005c013008087c5, 0x13e06d034817c08a02c014009087c6, 0x3e818c0c204901680ac0f407603601a80b804e026012803801a00a003927c7, 0x13e06d02f811411002c014009087c8, 0x75024801c00a0ae03c01b00d4066032013809804a0230110f7c9, 0x1840be04901680ac00e00503b01b00d406602e013809801a00c003917ca, 0x30815c05a07c03501700b404e025010804802200e0038e7cb, 0x1ec0ce06102480ac0ec06c035019009804a00c0050d7cc, 0x3e81ec0be02b03b01a808802c0120050a7cd, 0x2cc07603301880340060aa03d01a80c40500260128d7ce, 0x3e81dc0c0024011008067cf, 0x17c09a06a0330180094048014008097d0, 0x3f818c09804801600a067d1, 0x15200b004801c0d4066025011887d2, 0x7f03d81840d4012006002877d3]
private def patchWords1_1 : List Nat := [0x12a07d03a81c413c01e00e004087d4, 0x1381e80d8068032018805801e00a0040a7d5, 0x25035019809404600f005077d6, 0x3d01d00dc05a01800b005401a00a0038a7d7, 0xe806803000b0040018008003087d8, 0xd205f02481a847d9, 0x13e06502f813411002c014009087da, 0x32817c0a204f026812412c03001600a004801e00d0060028012008003927db, 0x7d02481d80dc06c035017006002c01500a004801e00d0060028012008003937dc, 0x4903501980c005c01600a004001e00d00600280120080038f7dd, 0x17400e05e00f0068030014009003897de, 0x12407a07a03c01c00b401a00c004097df, 0x5f02781040b801c009002877e0, 0xaa05101680a404a023010877e1, 0xee06902f8174096048023008003c01a00c0050c7e2, 0x1dc0be05d02381b009004400d005097e3, 0x2fe07d030817c08e07603501a00cc05a025012008401e00d0060028012008003947e4, 0x3f81840d4066026012808c02a00f0050a7e5, 0x69030817c0ba04301c802c00e00505401a80cc0640260128090046014008137e6, 0x1ec0c205f02e812400e00503501980400180080038d7e7, 0x7f03081a80c404c025010805401e00e0038b7e8, 0xa081f40ee06a025010867e9, 0x16009804402100e004801e00e003897ea, 0x2fe13f03f81f40ba07a0350198094046021007803801a00a003907eb, 0x17c096068032018805802400f004097ec, 0x1b00d4064026012808802c00f005097ed, 0x2fe13f03e81740f406c0350190094046021007803801a00a003907ee, 0x14e00d003801415006c034019087ef, 0x1680f803c01c00a003867f0, 0x3e81dc0c805a022010867f1, 0x3f81ac07602703a008067f2, 0x7f03580fc04e02000f005077f3, 0x28406602100680040f007203601a897f4, 0x17c096068032018057f5, 0x2f812c0d0064030012067f6, 0x5f02d81040a4018009003077f7, 0x7d03b00b0030014008003077f8, 0x4a07a035015808c04001e00780340140090028c7f9, 0xe406a07a035017009004000d002897fa, 0x3b817c09e04b01581a80b801e00d00500240100070028e7fb, 0x3b81780b801e00d00500240100060028a7fc, 0x78032018809804802200e005802400f0040b7fd, 0x15c0f406a02e012803801a009002897fe, 0x3b02a014809004001a00a077ff, 0x7702f812c0f006403100e005802400f0040b800, 0xbe04b015817009001e00c00508801, 0xe207a02d015009c01a00a00388802, 0x2400e0a003401980c004802301009803, 0x1e80e40f407400d00506804, 0x5f02580e405605c00f00507805, 0x1f00d405c027007002401000700289806, 0x3200105302880f006603101808807, 0x14e00d004801c00a04c02401108808, 0x99048022803801a00800287809, 0x3e81dc0e205f02580e005802400f0040a80a, 0x3e817c09607603501900b802c015009003c01a0080028e80b, 0x1f40f607601c00b0580c, 0x76029033018808c04200f0040880d, 0x3f81ac05e02b00f0050680e, 0x35817c07e07602e00e005801e00d00500240100070028e80f, 0x7205c02d012805401c00d00288810, 0x1fc0d603f01c81d80b805a025007803801a00a0028d811, 0x2f812c07207a035017003c01a00a0028a812, 0x7f038819c0d401200600287813, 0x33817c09602601100806814, 0x17c09602d03d01a80cc064031017009001e00e006802801000600291815, 0x1c40be02d03d01980c806202401100700260120088d816, 0x3501780b801e00d00500240100060028a817, 0xee06b02f817005801e00d00500240100060028c818, 0x14c07a02d03d015808c01e00d00509819, 0xfe06b02e013809404601e009803c01c00a0028c81a, 0x2980f405a07a037019008c01e00d0050a81b, 0x1c409602b03b01980c005c02401100800380130090d81c, 0x3f81ac07e02b00f0050681d, 0x76027026012008802c00f0050881e, 0x5f02e80040ec06a00f00680280120080028b81f, 0x5f028811c09401200600287820, 0xbe05d01d80c40d006002c015808c0260100050c821, 0x1f40ee05d02b81685822, 0x3f81c405a07a035016809c04c0240110084040010007803801a00a00392823, 0xba03903601a00b404e024010808002c015007003401000700290824, 0x3e81ec0be02b03b01a808802c00f0050a825, 0x1ec0be05d00081d80d402c00f00700340140080028d826, 0xfa05f02580b40f007603601a808804200f007002801000700290827, 0xfe07b01681d80d806a01300700280120060028c828, 0xfe07d01581e00ec06c03401300900440130050c829, 0xfa05f028812405607602601100840260110050c82a, 0x2fe13f03e81740a207a03b01a00c801a00a0040c82b, 0x9d03e81d40ba05701a0050782c, 0x3e81ec0d605d01d80040ec02c01500700280120080028e82d, 0x40bc05c00f00680280120080028982e, 0x6b01f80ac0dc06803201780b004e00f0050b82f, 0x1f80ac0d006403000906830, 0x2e813c0f406a02f00780340140080028a831, 0xee07101f80e40f806a02c0138098044016007803401400900290832, 0x12e07d03b81bc07802e00e00388833]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 13)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x1ac0be00300080b003c01400400189003, 0xe0050018004400d, 0x17400e005001800450ca, 0x2e81340bc01e00d005060e9, 0x2f801c00a003000817060fd, 0xbe00500180040d401e00a00208101, 0x17c00e0050018004510c, 0x5f02e804400e00500081a80ac0260070020b112, 0x1dc0be001035017005802600f007002800e0040018d11e, 0x33817c0ba02d03b00780380140070020a128, 0x600103b017803c0140040018813a, 0x35817c0ba05702d0120615e, 0x2e801c00a00300081a8615f, 0x17c0ba001035015807802c01300780280120070020d160, 0x3e81ac0ba05e02d011004c02201000780280120070020e163, 0x40bc05c022007802801200700209164, 0x1880bc0500140090020616d, 0xbe04f005801c00a0030008040816f, 0xfa07b027809c0ec05e00f007003401800a0018c171, 0xbe05d02b80b40d404801300780280120070020c173, 0x2703901b00d006401600a07174, 0x3b817c0ba02700381a803801a0090020a177, 0x17c0f0076035016809404802201080540260110020d178, 0x24c0f207703981a40a604f01c00b80500180070020d179, 0x16a03d01a80c405605c0280128817a, 0x17c0ec06a02e013805802600f00600280120070020d17b, 0x5fc28207d02e809c30407a02d012008801e00d0050d1a7, 0x3d815c09202901381e00dc06602d012808c030015007003401800a004921b0, 0xfe06d01f80b404c01e00e003881b1, 0xfe06d034816c09203b01a80cc05e0be05d02d01640ae05602a101bc, 0x17c00e005035017009c018007002091bd, 0x9d03e81dc0ba05501a005071c7, 0x1ac0be05d02d0078028012007002091cb, 0x9c0a004c02200b003c014009002091cc, 0x6602706c0308130092043020881ce, 0x1381b00d0064030016803c01c00d0050a1d4, 0x1f40da06b02f016808804200f006891d5, 0x17f03f81f40d605d02b816809404602100780280120070020f1d6, 0x7207c03d01a805401c00d002881d7, 0x5a02702d015008401e00e003881d8, 0x7a035013009404601600a804c01e00d0050b1e0, 0x1f40d605d02b813c0bc05a02200b003c0140090020d1e5, 0x6203c0140070028012007002081f8, 0x12e07703781a405c02800700208218, 0x7f03881a40b2055029813c07e03d035011007002c01300600280120070021321a, 0x15407206e034012005802a00700209226, 0xee05f027817004c01e00d00500240100070028c22f, 0xc607a03b01d00d805a01800b005401a00a0038c233, 0x1ac0be05d03b00b004c01e00e006802800e0040018d238, 0x3f016815808c04000f0050723e, 0x23c0de06d028813c11403001600a89245, 0x2e81a80bc05a00f005002400e0050020a246, 0x2f80040f406a02d01600ac04801600a004802000d0018e28b, 0x3f018808c0dc06800700207293, 0xee07302c815409e03801a00c8058026011007802801200700210294, 0x1ec0f208e01d00e005c01a00c00389295, 0x2780e40f007603601a80b805a02300b005402600d0050e29e, 0x5f002800c00201e00a002072aa, 0x5f02e013803800e004001872ab, 0xce05f035013008802c00f005082b1, 0x2b401a00b002800c00205a029012808c0440210100d2b7, 0x3e81740ae05503601a809402c00f0050a2be, 0x7f033825807c02600f001872c3, 0x2f80b4006001035007802800e0040018a39a, 0xbe015002800405801e00400188419, 0x2800c00207600f00206452, 0x3e81dc0be02700081a80b802c00f007002800e0040018e46b, 0xfe06b027809c0e804801600780340140070020c483, 0x1b0008078349d, 0x7f01580040d406602e0130094048023010805801e00e0018f4a1, 0x1ac0be00300081d803c014004001894a2, 0xb403a03e00f005054a7, 0x3f819c0d006401800b00480140090020a4aa, 0x13c05e05c02b012008003e01e00c003c01c0090020d4ac, 0x17c09203f014809854b5, 0x5202700e80b003c01a00a003084b9, 0xd006602d81600ac055029074ca, 0x2f80040ec06a00f00500240100060028a4d5, 0x5f026825807c02c00f003074e2, 0x5f02b81140e406a031010874e8, 0x2903c01c00d8064016009074ef, 0x1f40ea08801e00d005001c00a002094f0, 0x1ac0be04f008800c0b802c01300780280120050020d4f2, 0x2f813c09605601a008064fb, 0x75033825806802600a001874fe, 0x2f801400600100f00206502, 0x2b813c0b801c0090028650d, 0x7f03e81b40c805a02201087517, 0x1d40be05c02500f005802a0130070951c, 0x3b817404e003000817803c0140040018a596, 0x17c092039014817008c02600f0050959d, 0x1ac0be05303301700ac03001600700340120070020d5f4, 0xb404601e00a0038561c, 0x3b817c0ba02d035009804401a00a0018a645, 0x1c00a00300080405649, 0x7f03b818c0b804800e0020764d, 0x4f02e01280380120080028764f, 0x55023825806802600a00187652, 0x5202302e014009401e00c005086b4, 0x19be01900a800403801a004001886e9, 0xee05f02b81a80b805202501080380120070020c718, 0x15603f01c80bc05605e02c0138876d, 0xee06b02f800405802600f007002800e0040018c777, 0x6d02f815c0d405c02501080380120070020b786, 0xbe05d02b813c0d402c01300780280120070020c78a, 0x1ec0ee01c0090020578c, 0x51027812407a05600c0050778d, 0x4f02f007803401400900407799, 0xb804a02300f804c01e00c005087a7, 0x2f812400207a02e012804c01c00d0018a7ab, 0x2901381800b401c00d005077ac, 0x7f036825807c02c00f003077ae, 0x162011003800c0cc062023010887b5, 0x205e02e0078034014009004087b6, 0x5702480840b004e0260128084038015009003c01c00c0038f7bc, 0x174016007000817803c01a00a004897c2, 0xbe05d00a80140ec06a016007803400e0040018c7c4, 0x2b812405e023010813009404201c00a804801e00e0038e7c5, 0x2f81f00d405c02b014009004401c00b00380120050020e7c7, 0x9a07403701a0090014007002087c9]
private def patchWords2_1 : List Nat := [0x1c80a40f406a00d002867ca, 0x5f02b812407e02d01581f00d405c02d013804802200e0038f7cb, 0xfc05206a033018857db, 0xe40ec06a034013809002c01500500240100070020d7dc, 0x7202902d012808402a00f004087df, 0x12607f034816c0a604f01700a003c01a0070020c7e2, 0x17c00e0050350138030010007002097e4, 0x1c00a0a203301900c4046022010897e6, 0x5fc27e07d03481740f407602700680300140080038d7e7, 0x1380540ec06a02f017003c01c00d006001c00a0040018e7ef, 0xac05202700a807857f9, 0xfe06b02a813c06a02600f00700300140070018c7fa, 0x3e81dc0be03503d01980b805a02b01500a0048022010005802600d005127fb, 0x1c80d40b804a02300986806, 0x3480540ec06c03300f806002c00f0018a811, 0xac0520ac03601a80d004c02501209815, 0x3981840b404e00d0038681a, 0x38819c0d00140090020682d, 0x7d03b81cc13c03e00f0048782e, 0xee00700280040bc01a0080028882f, 0xfc05606803201805830, 0xec06a02f01680b004e026011008401e00d005002401000600290831, 0x33817404e01500281d80e406c03501a00c805402400b003c01800700212832, 0x2781780ac01e00a00406834, 0x1dc04e06a02f01600ac04c023011003c01c00d005001c00a00400191835, 0x5d02f015805801e00a00307836, 0x77039825006803200a00487837, 0x12a05d02a814409601c00800288838, 0x3b81cc0f405a02701106839, 0xee05d02b81a809c01c0090028883a, 0x5d027817803c01a00a0040783b, 0x2f01e00a80380120080028783c, 0xbe01500280040ec01e0040018883d, 0x1c80c40e80680300080683e, 0xd607602f01680b004e022010805801e00d00500240100060029083f, 0x14602b010804401a00303801800a004c0250100c840, 0xfe07b035815c05a04c023011008401e00e0050c841, 0x1ec0d207600c00185842, 0xee05f02c81f00f406a02e016809401c0070020c843, 0x16c0b205c02b009804001c00900209844, 0x7f035015809804a023010005802600f0060b845, 0xc404e01400900205846, 0x3f81ac05601e00c00506847, 0x7f03e81e40d6027036016805801e00d0060b848, 0xf407207803b01b00b405400d00509849, 0x77039826011803801900b0784a, 0x1f80ec01e00c0050584b, 0x5202702d012803c01a00c0028884c, 0xf405202303801b00c802c00f0050984d, 0xd605f02e015809c02600f005002400e0050020c84e, 0xee06b02b814c0c801c0090020884f, 0xd605f00a81d805801e00e006801c00a0040018c850, 0x5202703d01c00d403a00f00608851, 0xf6076035019803801800500188852, 0xce05f02b80b402a06a034009803c01c00d006001c00a00400190853, 0xfa07702e815c4854, 0x2fa07702e815c4855, 0x5f023825807c02600f00187856, 0xbe04f02581700ac02c01400808857, 0x5d013801400600100f00207858, 0x9903e81e40d2059027813409609201900b005401c0070020f859, 0x7d03b81d407606602a012008003201600a00480180070018f85a, 0x6903e01a803c01c0050018785b, 0x2a813c04e05201600a8685c, 0x55027811c0d80640160090785d, 0x7e03b016009804400f0050785e, 0x3980ac0f407601d00c005c01e00d0038a85f, 0x1d809c0a404c02400b06860, 0x3980d405602703d01d807401e00d0038a861, 0x6a025013007803801400500188862, 0x3c00600103501780b801e00a00289863, 0xfe07d02e815c0d405e016007803401800a0038c864, 0x6f02e809c0ec06a02f007803401800a0038b865, 0x7f03381740ae06a02f007803401800a0038b866, 0x7f033815c0aa04f03501287867, 0x19c0ae06a03401780b801e00e006802800e0050020d868, 0x7f035815409e03500081b009804401300780380140070018f869, 0x6b00081d80bc05c013007802800e0040018b86a, 0x1d80e006c03000c003c01c00a0038986b, 0x2a813c08e0700360190686c, 0xba02703b01a80bc01e00e006803000e0050018c86d, 0x16809c0bc05a00f0068686e, 0xd603903b01780b805a025007803801a00c0028c86f, 0x1fc0d605d02b809c0bc01e00e006803000e0050020d870, 0xfe06703b01a802401000600288871, 0x3380e40ec06a02f017003c01c00d006001c00a0040018e872, 0x7e03b01780b401e00d00607873, 0x1f00d402c014009003c01c00500189874, 0xbc05c02d00f803c01c00d00608875, 0x7202902d012803c01a00c00288876, 0xd607603000d006002000c00188877, 0xe40b404a015009803801a00500189878, 0xfe06b03380e40ec052026012003c01a0070020c879, 0x3b817400206a02f016805802801200780380140050018e87a, 0xfa07903b81a40ba05901e00e005001c00c0020c87b, 0x3b81f80bc05a00f0068687c, 0x23c0de06d029813c11403201600a8987d, 0xfe07702b813c0d406602d013009401c0070018c87e]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 13)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x1ec0c207c03b00e85005, 0x7b02680640f807602200e87006, 0x1b00380703011, 0x3f819c0ae07202601206016, 0xe806c2022, 0x25411a01b04e003850e6, 0x19c0ba05a00d005050f2, 0x1ec09a07c03b00e850f9, 0x24806c0d404e016003860fa, 0x3d81f00ec07203500e86121, 0xba04502800c005801800a00008122, 0x6702f811c3130, 0x1ac0be05d02b8120515e, 0x6f031809c0d806a03300b00280080030000b16a, 0xfc05605802701100500140040000916c, 0x3b816c04e01500281a80bc05c00f006803000e0040018e179, 0x2d8164076031008815807c01c00d0038a17a, 0x3f81b407e02d00e003861b1, 0x37809c0d806a02d014009403001600a8a1c5, 0x19c0ba05a00d005051cf, 0x7f03a819c01e07803b01780b405800d0050b1d6, 0xa404e05e02d014051fb, 0x17c0b605902300f803800e0050018920c, 0x6703e01d80d405a01d00687219, 0x1740ae01b03301805234, 0x7202f03b01c80e006c03400b08238, 0xc204b03b01c00b804e01400700340140080038c23a, 0xd406205c027012008802800e0038923d, 0x7c12a6, 0x3f819c0be05b01c80540ec05c00e0040a2a7, 0x15807c02000e000052af, 0x1b00e004032b3, 0x3605601f008042b5, 0x3f81f40ea067026011062b7, 0x1fc0d209c04700b805001c007002092c2, 0xa505902880e8072035018872c8, 0x21ae057025806401a00703e01c80d401c00d0050c2fd, 0x4c021803000e0030008636c, 0x11403605c027003853be, 0x1c00a00103e01e00e406a03100709412, 0x17c09a04500d81585474, 0x6601b035016809c03a0160038848c, 0xd87f00b804e02400386494, 0x4c0020bc03e01c80c005c02901009499, 0x1700ac04802000f807803a01800700340120070020d4ac, 0x7b02681f00ec06602200e874bf, 0xbe01100180040f406e032006884d5, 0x4207a03500f807401a007002884e4, 0x10d700e801c3512, 0x7f007c01c00c00505516, 0x1f80e405a01400800006529, 0x9f817401e07603601980b401a00a0028a58a, 0xee05b01380040d405e02e007802800e0040018c599, 0x1f40ee05b027811c04e06a02e012809002c014007003000e004001915a2, 0x77033817c0ba05a00d00507613, 0x1240d4066031016809404200d00409624, 0x77013805400a00103501780b801e0040018b635, 0xae04b03401900c001c00d00388639, 0x5f02e81340a801400100007669, 0x1fc0ce03b01380505677, 0xa81f00f007603500b005002400e0018a691, 0x7902f812c0f805c01d0068769a, 0x5a025011008403a011005076b6, 0xee05f02581980c405c01d00680300140030008c6e4, 0x1dce01d00880344710, 0x12c04201d00081d80d804601d00509711, 0x3604e01300384712, 0x22dde027012008801c0070010871a, 0x3a02601000004735, 0x10e100980083743, 0x11003800c0e807203400507744, 0xfa07503381240d806402601108745, 0xe406a01c00800285746, 0x3901a81e00ec07003601900b804e0230098b747, 0x1fc0ce03f01380505748, 0x7f033817c0b603903b01700340100070030b749, 0x5d02a814409c0180070018774e, 0xc803c03801a00900186777, 0x2f812c0f806000e00006783, 0x5f02c812401e05a00d00287784, 0x5f02b80f406a031010804c08c03a00d0038b7a2, 0x7702f8174022007034016809402800d0050b7b4, 0x1f80d4056058027011067b9, 0x5a058027011804c014008000087cc, 0x7d02f806c0ec06a02d01600a804e02200e80680180070028f7cd, 0x1381b00c804c022005067d5, 0x25c0ee06b02d815c07402a00d002897e2, 0x580040b004e023001867ee, 0x3f81c40ce05b02b813c67fa, 0xbe05b02c81f00d401c005001887fd, 0xee04b008817009c03001600a805001c00a0038c80b, 0x9a04700d00504817, 0x5a054023010808001c00d00388821, 0x5f023809c0a404801600a07827, 0x3301e009803800e0030000782b, 0x2e803c00207603501680b004e02600680280100060028e831, 0x1dc0e605a02701105839, 0x25c0fa05f02380b804c01c00700189840, 0x14603f01e808c16005e02e01408859, 0xda06703b00504862, 0x3b809c00600102f017003c0140040018a863, 0x5401607803b01b00b404e02200709876, 0x1fc0fa07703880ec07203101a00c8058028012007003000e0040019187f, 0x9703b81c40d209c033007003000e0040018b880, 0x1fc0fa07701881a80b4056028012806803201600a004801c00d006002800e00400195881, 0xee02700580040d405e02e016803c0140040018c882, 0x1b40aa02703701a00bc05c01500a003c0140070020d883, 0xee00f00180040bc05c00f00508884, 0x2f017007c01e00c00506885, 0x1b409a01d03e01705886, 0x3e81d40d406602801300940180070018a887, 0x16c09205e00f00605888, 0x2b01f00e803c01a00a00387889, 0x16c0ae07c03901a0588a, 0x9e02901380540d405e00f0028888b, 0x2b812409401a0050008688c, 0xe803c288d, 0xae04f024801c0f806a033017809801a00c0040c88e, 0x5a02100e8050488f, 0x3f01e00b803800e00400187890]
private def patchWords3_1 : List Nat := [0x17409a07c00d00505891, 0x3f01681780b401a00300007892, 0x1f809c09804802200506893, 0x1ec04201b00c81f00ec04a01d00709894, 0x1c80c40e806802a01206895, 0xfc0e806802d015009004201d00d09896, 0x14a03f01a80cc04a05e02a01488897, 0x15c09a04b00d817803801800a00089898, 0x5702781340b401a00a00087899, 0x2681680a801a00a0008689a, 0x2f81340f80680300120689b, 0x2b817809c01c00d0038689c, 0x2f81340f801c0030000689d, 0x7203601a00c803800c0018789e, 0xfc05a0140030000589f, 0x2b813c0f8072035017068a0, 0x2f812c0f8068030012068a1, 0x1fc0f603f00d80640ec02000e005098a2, 0x2b81340f8072035017003801a0070018a8a3, 0x5702581f003801a007002078a4, 0x3f813409601900780040ec01c00d0050a8a5, 0x26812c08203e01d006868a6, 0x540b805a027011808801c00d003898a7, 0x3580e406202503e01d00e406c034018005801a00a0008e8a8, 0x2f815c09207c035019868a9, 0x3f01381c80d806803200b078aa, 0xf605b02b86000f804e00d003888ab, 0xf607c03b0198038018003000088ac, 0x5502981440f006e033013878ad, 0x3f03b01c80e006c03401900a805202100f005801c0070018f8ae, 0x1100781e00e406200e006878af, 0x1e00dc06602f016809c01a00a004098b0, 0x2d815c0f8072035012868b1, 0x4903e01c00d406602e012878b2, 0x1f80f406602501180840580180080030a8b3, 0x4b81e40ae04f01d00e005c01a00c0038a8b4, 0x1d006806038b5, 0xec05401d00d006001a00a004088b6, 0x23807400e18203e01e80b801a0080038a8b7, 0xfdb00a802c00efe200d006078b8, 0x7a03b00c003048b9, 0x15c0a605100a817009c01c00d003898ba, 0x3e01d80e003e01600700300100070030a8bb, 0x3f81e00ec038016009868bc, 0x3f819c0e006a01900b005401a0080010a8bd, 0x3501980a404a01900b005402600d0050a8be, 0x3d81e40be04b03e012068bf, 0x3e01a80cc05202500c805802a00d0050a8c0, 0x1f40f40660310068030014003000898c1, 0x8702f816c08e03e01d006878c2, 0x2640f207102d816409603a01800a898c3, 0x2d81640f8068030012068c4, 0x571804400e07c03901a068c5, 0x3c81d40b6049034006068c6, 0x2d811c0e406c034012068c7, 0x2d81040e406c034012068c8, 0x3a816c0ae04f01f81c80d806a01800a8a8c9, 0x2e816c0f0072036014868ca, 0x1dc0be05b02c80440f4068032018808c03e00e0018d8cb, 0x1d80840e406c03500a868cc, 0x17c0b605903e01a058cd, 0x3e816c0b203f01381c80d806802f00b0a8ce, 0xfe07d02d815c09e02703901b00d406802e012008003e016007108cf, 0xbe01100180040d0064024011088d0, 0xfa01100780040f4068031013009001a00a0020c8d1, 0x1781580a004c02000c068d2, 0x5702e011803800e005001878d3, 0x3f81c40ce03401900a068d4, 0xb404203e00d003858d5, 0x9704e021803800e005001878d6, 0x3f81ac0be05702d012008c01c0050018a8d7, 0x87049022006803201600a078d8, 0x25c0fa077034817c0a604f02580d006402c014007002000e005001918d9, 0x13a09504881c406209603d01880b804802000f806802c00d003908da, 0x7602100c805400a0a203d01e00e80640310180c8db, 0x7d02f812c0d006002a012078dc, 0xbe04b01e80ec1a00cc05f02f01740b005602a8c8dd, 0x7a03b06f034017c0bc05d02c088de, 0xce05d03b0168034014005000888df, 0x5880c404e02300c80040f00660310180a8e0, 0x1c80d407801c008002868e1, 0x5d02f0168034014008003878e2, 0x1d80a40b004200c000868e3, 0x15c09201a005000858e4, 0x3a00303b01b008c04202000f088e5, 0x2207c03901b00d006401c006088e6, 0xb40b404a015009803801a005001898e7, 0xba04b02480440bc05a00d005088e8, 0x1fc0ce05b02680fc07a03101181d80d805402000d005c02c00d003918e9, 0x15c0b804802300f005c02a014009898ea, 0x15c0b804602000e004c01c007001898eb, 0x1d00c801c38ec, 0xee06f02b813c48ed, 0x15c07c02e01600a004c024007001898ee, 0x15c03a05e027003858ef, 0x12408e08e01700a004c00e004001898f0, 0x57033017805c026007001878f1, 0x7f03e819c04e01b03b01b00d405a02500a8b8f2, 0xbf816403618203b01a80cc05a00c0028a8f3, 0x15408e05601800b058f4, 0x1b00a802c38f5, 0xee06902e815c03606a02d01500740300150038c8f6, 0x2381780ac030016005068f7, 0x18403607c03b01680a804402100e806002c0120038d8f8, 0x1fc03607c035019806402c015003898f9, 0x220740340188068028011005088fa, 0x7703581740ae01c007002078fb, 0x1cc0ce05a028011058fc, 0xb6049013001848fd, 0x6b03381d807002c00a000078fe, 0x6c0b804e007002058ff, 0xec07201b01400205900, 0x1dc0d604e02401105901, 0xda06702a00504902, 0xd606702f815c03604e02400388903, 0x38819c0a804800a00206904, 0x6701781d80b4054024010807402c00a0020b905, 0x1c806c05002000a00206906, 0x1b40ce05d02b80505907, 0x3201105602900b005002601108908]
private def patchWords3_2 : List Nat := [0x36009035016809c03a01600388909, 0xbe05d01f806c09c04801900c00580180070008c90a, 0x3f805e02d015007c03a00e0060890b, 0x3f81f40d206103501680a804402100e806402c0150090e90c, 0x1740ae07e00c0050590d]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2
private def patch3 : Patch := patchWords3.map (unpackEntry 12 13)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x17c0ba04d00c812809001400400189003, 0x31817c09e04d017809c00e06a01800b005002400a0040e013, 0x2b00880f830cb, 0x2b014804430d8, 0x5601b008803840e1, 0x12a08d00d803840e6, 0x17409a05e00d005050e9, 0x1b027003830f5, 0x6b02f80cc0ec052027013009002c00e0038b0fa, 0x5f002800c00206a00a00207101, 0x20411008401700b00500240070020911d, 0xee05f00081a80b802c013007002800e0040018c11e, 0x19008817009c0480200070711f, 0x13c04e052024011005802801200809120, 0x2b81240d406603100c005802400d0050a123, 0xf601901f00e006402c00e00508127, 0x19c0be05d01681d803801400700209128, 0x300081d80bc0140040018713a, 0x5601101600384160, 0x1f40d605d02f016808802601100800280120070020d163, 0x205e02e011002801200700208164, 0x5f013008803800e00300087171, 0x5f02e815c05a06a02400980280120070020b173, 0xee066013008803800e00300088177, 0x1dc0b602700a80140d405e02e006803000e0040018d179, 0xee05f02680ec052019008801c07c0380120068c17a, 0xbe076035017009c02c01300600280120070020c17b, 0x2fe14103e817404e18203d016809004400d0050c1a7, 0xd605f02e8168028012007002081cb, 0x4e0500260110058014009002081cc, 0x4400e05c029012051d0, 0x9e04b02f005041d1, 0x9c0d806803201800b401c00d005091d4, 0xfa06d03581780b4044021006881d5, 0x2d01381680a804200e003871d8, 0x3d01a809804a02300b005402600d0050a1e0, 0xfa06b02e815c09e05e02d01100580140090020c1e5, 0x3b817c09206a033011861fb, 0x7702f813c0b802600d00500240100070028b22f, 0x1f80b40ac0460200050623e, 0x1740d405e02d005002400e00500209246, 0x33813c07e02b03b00d004401800a0008a24e, 0x38818c0be04d01081d809c04801600a805002400a0038e254, 0x8303f81f40e206300e00407257, 0x3b815c09e07e00d00386267, 0xd605f00a81d809c04800e0038826a, 0x1ac0be03101381880a404a0160050927c, 0x1980f807401a00800386288, 0x7703981640aa04f01c00d006402c01300880280120070020f294, 0xb004c022010807002400e003882a6, 0x5a03400a000042a9, 0x2f801400600100a002062aa, 0x3f81d40ce05b027811c08209601a009804001a0070018e2b0, 0x6702f81a8098044016005072b1, 0x1f40ba05702a81b00d404a016005092be, 0x3f819c12c03e013001862c3, 0xac022009007001852e4, 0xf807402e00d003852f2, 0xf807802e00e003852f3, 0x3e018004032f4, 0xf807403000d004052f5, 0xf807803200e004852f6, 0x3e01a005032f7, 0x3e01c006032f8, 0x3f81dc0d602e0140090631b, 0x1d00880243325, 0x1780b404e00d00385326, 0x1780b804e00e00385327, 0xbc05602800404328, 0x1780b405000d00405329, 0x1780b805000e0040532a, 0x1780a805200a0048532b, 0x1780b005200c0048532c, 0x1780b805200e0048532d, 0xbc05602a0050432e, 0x1780b405400d0050532f, 0xbc05802b00604330, 0x1f80f006e00c0038535b, 0x1f80f406e00d0038535c, 0xfc0760380040435d, 0x1f80f407000d0040535e, 0xfc07603a0050435f, 0x1f80f407400d00505360, 0xfc07803b00604361, 0x1fc09404601600a004802000500189363, 0x3f81840be04904a00680280120040000a365, 0x1b40be04d00d00505383, 0x27813008e00c00385384, 0x27813408e00d00385385, 0x27813808e00e00385386, 0x13c09604800404387, 0x27813409000d00405388, 0x27813809000e00405389, 0x27812809200a0048538a, 0x27813009200c0048538b, 0x27813809200e0048538c, 0x13c09604a0050438d, 0x27813409400d0050538e, 0x13c09804b0060438f, 0x17c05a00300081a802800e0040018939a, 0xd603103b01980c003e00a000083be, 0x12e057027812405c028007002083c1, 0x1d809c1680a203d01d00cc0620230108a401, 0x2540f206102a813c08a03b01481b00d4052026012808c04201f00e005c02c01200395407, 0x24813008804201c00c005802400e0038a408, 0xf206f030813c0fc06c02901288409, 0x5f00a801400202c00400187419, 0xd6034014009004001a00c00208442, 0x3e81dc0ba03a00d0060644a, 0x1400600103b00205452, 0x1f40ee05f01380040d405c016007002800e0040018d46b, 0x34817c07e02703501280840280120050a474, 0x7f035813c04e07402400b00340140070020b483, 0x5d02d80f8348c, 0xfa01b035015807c03a01100608494, 0xd8004249d, 0x1ac056011007001854a1, 0x3f81ac0e8034014008064a2, 0x2d013805034a6, 0x5a01d01f005044a7]
private def patchWords4_1 : List Nat := [0x27812801a00a004854af, 0x6b02f81d809c048007001874b9, 0x5a02300e003844be, 0xc40f407403100f807403400d003894d0, 0x27012805034d2, 0x2f813412c03e016003064e2, 0xd605f027804400605c01600980280120050020c4f2, 0x8e04500a004844f5, 0x17c00a00300080205502, 0x6605c015009804402000d00600280120080038c506, 0x3f81c40ce0570260120650c, 0x7402a01a00700185512, 0x4181fc0ee07103180406515, 0x6602501180840a403400d00600280120080038c518, 0xb40460210190048551d, 0x31817c09e04d00381a806403001600a805002400a0040e534, 0x17809c03e01700385549, 0x1780a403e01900485550, 0x5e02b00f83554, 0x1780b403e01d00685555, 0x1780b803e01e00705556, 0x3e81dc02a06a03301800b404a01200800340180030000e558, 0xd8158058028012008003000e0050020a559, 0x7d02f80ec06a07a03b01a80d005a027013008802c00d005002401000700293572, 0xfe06902f8124458d, 0x1dc0ba02700180040bc01400400189596, 0x7702d809c00206a02f017002800e0040018b599, 0xbe04901c80a40b80460130050859d, 0x3e81dc02a06a00d000865a2, 0xce05702780f805c026007001885a5, 0x27812403e019004855ac, 0x9e04b00f835b0, 0x27813403e01d006855b1, 0x27813803e01e007055b2, 0xaf5004805035cb, 0x1f80dc05e027003855d8, 0x1f80e405e029004855de, 0x1f80e805e02a005055e0, 0x1f80f005e02c006055e1, 0x1f80f405e02d006855e2, 0x3f01f025e3, 0x1a80ac048018007001065e5, 0x3f81ec0ce057026012065e8, 0x5a02300a0038461c, 0x2e81540ac03a00d00606623, 0x3b809c02a00500081a80bc05c0040018a635, 0xbe04b015817009002801000508642, 0x5d03d013807401a00c00387658, 0x17d02e816c3669, 0xfd00f8268e, 0x11c00f82695, 0x19a00f8269f, 0x1740bc05600c005056a1, 0x1f9017826a2, 0x258017826ad, 0x2200702f008003401800a003886b0, 0x2901181700a004a00c005076b4, 0x571006026b7, 0xaef578004036c3, 0x5a02100d003846c6, 0x1b40be04d030011856c7, 0xae02703401900c004c02400b00340140080028c6c9, 0x5f0004826d4, 0x5f0807426d5, 0xbe15f1007036d6, 0x66f007026e2, 0x674804c26eb, 0x6ee001026ed, 0x3e81a407a03501381b00d402c0150090a6f1, 0xdf56fb001036ff, 0x7d03a827812401a00a00487705, 0x76d00082706, 0x3601901300804708, 0x2f815c08e02700a817009c04a02400b00380100070028e712, 0x7ec00402714, 0x13c032011003817807c03801200389718, 0x1740b60270240050571a, 0x7ee8064271b, 0x4100a802c00204e0220038771c, 0x86b00002736, 0x17c0ae04f02681a80900300150040974e, 0xbe816c09e05602400e005801c0040000a751, 0x1fc0ee06b01c00b804801400400009754, 0x2901180403756, 0x3f00f82757, 0x3581f00b804801e00a0675c, 0x2e815c0f803e01d00686760, 0x7eebf782762, 0x1f00d405c027011802401000600289767, 0x3c00207c03901a8576c, 0x3e81740ae07a031016809002c0140090a76f, 0x1780b801200800385770, 0x2b01480603785, 0x5f02e815c09e06a01600980280120070020b78a, 0x2e817809c01a00c0038678b, 0x2781340840140010000678d, 0x2b01280503792, 0x2b01080603794, 0x27817803401400900406799, 0x1581a00c00480200060679a, 0x2e813c0e406c03501780ac0340100060a79c, 0x3c01a054021010057a2, 0x5c025011807c02600c005077a7, 0x5f02480fc05a068032018003801800a0038b7a8, 0x3f81b412c03e016003067ae, 0x102f0170034014009004077b6, 0x4b81f40ee07304f004867b7, 0x2c814413c09600c004067ba, 0x2b8124042058027013009404201c00a804801c00c0038e7bc, 0x9703e81dc0de09e00e003877bf, 0x4f025806801800a004067c0, 0xba00b00380040bc01a00a004887c2, 0x5f02e805400a07603500b003400e0040018b7c4, 0x15c09202f011808409804a02100e005402400e0038d7c5, 0x4f02f00f805c026007001877c7, 0x1c80f805c01c00d003867c8, 0x3e81ac0d006001600a00480140040000a7cd, 0x9503e81d40e209e00e004077d4, 0x1281a80cc04a023005067d6, 0x2481a80cc06002e00b005002000d00600280120080038e7dd]
private def patchWords4_2 : List Nat := [0xba00702f0068030014009003887de, 0x390148168094042015004077df, 0x1fc0c206a0330130094046015005097e5, 0x3f81840d4062026012808402a00e0038a7e8, 0x2e815c09e01500d000867ea, 0x17f09f81fc0fa05d03d01a80cc04a023010803801a00a0038f7eb, 0xbe04b03401900c402c012004087ec, 0xd806a0320130094044016005087ed, 0x3f816c0ae05502781a809402c0140090a7ef, 0xb407c01c00a003857f0, 0x3f81ac07e027010005067f3, 0x56029013805447f9, 0x1dc0bc05c00d0050024010006002897fc, 0x3b817c096078032018807002c0120040a800, 0x5f02580ac0b804800c00507801, 0x2f812c07202b02e00506805, 0x1f40ee07102f812c07002c0120040980a, 0xfa07b01c00b0480c, 0x3b01481980c40460210040780d, 0x1fc0d602f0158050580e, 0x17c09a03f03501980c804a0150050980f, 0x1a402a076036019807c03001600189811, 0x17c09603903d01a80b801a00a00289812, 0x77035817c0b802c00d00500240100060028b818, 0xa603d01681e80ac04600d00508819, 0x14c07a02d03d01b80c804600d0050981b, 0x1fc0d603f0158050581d, 0x3b01381300900440160050781e, 0x2f817400207603500680280120080028a81f, 0x1fc0e202d03d01a80b404e0260120088042020008003801a00a00391823, 0x1f40f605f01581d80d404401600509825, 0xf605f02e80040ec06a01600700340140080028c826, 0x3e81dc0e609e01f0048682e, 0x3b81740b207e02f01686832, 0x13c0bc05600a00405834, 0x3f81dc0b2051027809c0d405a029013009402c0140068e835, 0x2e81780ac02c00a00306836, 0x2e813c0bc01a00a0040683b, 0x4fc0fa05f02e815c02a01100081e80c804600d0018d83d, 0x6b03b01780b4058027011008402c00d00500240100060028f83f, 0x7f03d81ac0ae02d026011808804200e0050b841, 0x3f81a80ac04c025011808002c0130060a845, 0x1fc0d602b00c00505847, 0x3f81f40f206b01381b00b402c00d0060a848, 0xfc07600c0050484b, 0x29013816809401a00c0028784c, 0x7a02901181c00d80640160050884d, 0x2f80f805c0260070018684e, 0x6b02f80540ec02c00e006801c00a0040018b850, 0x2901381e80e006a01d00607851, 0x7f02f815c05e01500881e00ec07203601a80d004601a00a004001a00c00193853, 0x2f811c12c03e01300186856, 0x2e809c00a00300080206858, 0x11004bb70385a, 0x3481f00d401c0050018685b, 0x3f01d80b004c0220050685e, 0x1cc05607a03b00e806002e00d0038985f, 0x1cc06a02b01381e80ec03a00d00389861, 0x1dc04e00300081780b801400400189863, 0xee07300a81a80b404a00d00388864, 0x1dc0d607e00d00385865, 0x6b00c804400207602f009803400e0040018b866, 0xce05703501a00bc05c00e006802800e0050020c868, 0x3f81ac0aa04f01a80040d804c02200980380140070018e869, 0x3580040ec05e02e009802800e0040018a86a, 0xec070036018006001c00a0038886b, 0x7e03501680ac03800e0040018886d, 0xb404e05e02d0068586e, 0x6b01c81d80bc05c02d012803801a00c0028b86f, 0x7f02f815c06a06a033013808c03801700b005001a0070020f870, 0x5b02a811c09802c01400907872, 0x3f01d80bc05a00d00606873, 0xf806a01600a004801c00500188874, 0x5e02e016807c01c00d00607875, 0x7f035819c072076029013009001a0070020b879, 0x6201103d01900c4060014009004001a0070010c87a, 0x2fe06b02c81e80b405401d00d0887b, 0x1dc0fc05e02d0068587c, 0xea07302b813c02a06a034019805802801200800340180070019087f, 0x12e057027812408a02e01400908881, 0x77013802c00206a02f01700b40140040018b882, 0xda05501381b80d005e02e00a80500140070020c883, 0x77007800c00205e02e00507884, 0x1780b803e00c00505885, 0xb604902f00604888, 0x1580f807401a00a00386889, 0x4f014809c02a06a02f0028788b, 0x1ac0d204e00a00385898, 0x7101880440e8066031018005c028012008003000e0030010f8ce, 0x17c0ae047013805402207a01f00d005002000d0018d8cf, 0xbe81f00d4066025011868d5, 0x3101780ac0e8062030008078ee, 0xd6061027003848f3, 0xfe061033013808c04201900b005000e0030008c8f6, 0x1f9815c03601902e002068f8, 0x6b034806038ff, 0x1fc0ce06a02a014809003001600a89903, 0x2e815407e02702400506905, 0x15c0a604e00700105909, 0x3b817c09a06a0330128690a, 0xbf81e80c80620220108690c, 0x7b03b81840f805c0290120790e, 0x4400e05c0290120590f, 0x7f03c01880b004602201087910, 0x7ec817008c04000300006911, 0x17c09603f01580905912, 0x12e05d02b813c09201c00700208913, 0x2b00f807802600e00186914, 0x6c0b804602000185915, 0x17d09f817407a00702600e005802400d0050b916, 0x1f40ea03801600905917, 0x7f02f815c09201900381f00f407402e016807002e013006802801200700213918, 0xae011003817009001c00700208919, 0x3f81f40da07402d01280840140040000a91a, 0x3f81ac0e80140040000691b, 0x15c03200700180040b804a0090038991c, 0x7f02f812403207c02e007002400e0040000b91d, 0xfe07702f812403205c02d00e005802400e005002400e0040001091e, 0x27812c0900140040000691f, 0x19008803c3920]
private def patchWords4_3 : List Nat := [0xfe07c02e012008c01c00400188921, 0xbe01900280040f406a03100208922, 0x4b81f40ee015043016808801a0070018a923, 0x2fa07c01e00704924, 0x25c0fa077034815c09e01c00700209925, 0x7601102b00f806802801000608926, 0x2f816c09205600c00186927, 0xbe816c0b203b01c80a06928, 0x1d80e40b804802300c805001c0070018a929, 0xfe05f02c8114076039013815809004601a00a004001c0070019092a, 0xfa01102b00f80680280100060892b, 0x1ec0ee05f023805402207c00d0060992c, 0x1fc0ce04f01781f00e406a02e01580940340140080d92d, 0xbe81fc0f605700a81f008c03401400800380180070018e92e, 0x7f03781ac0d00340140080792f, 0x7f02f815c05e01503c01d80e406c034017008c034014008003401800700193930, 0xfe05f02b80bc0f007603901b00d406402d015008c044021007003401800700114931, 0x7a03501381b00c802c01400908932, 0x3f81ec0be057017805402204601a00a004001a00c0018e933, 0x7f03d81ac0be04701a00a004001c0070018b934, 0x1f40f606600c00185935, 0x7f033827011c01c00700187936, 0x17c0ae07c035019808c02e01400909937, 0x6b02f813809004400700187938, 0xba05700a81e80d406402500688939, 0xfe06702f815c07202d00a81e808c028012008804001a0070019093a, 0x2fa07f033815c05a02701280540f404601a00a004001a0070019093b, 0xbe84fc0fe07d02e815c05e01503d019808c03401400800340180070019293c, 0x2780bc0ec07003601a80a404a02100b0a93d, 0xee05f02b804400600103d019009001c00d0038c93f, 0xfe06b01700a004801400400008941, 0x7f02f815c06a03801700b005002400d005002400e0040000f943, 0x5d02b805409404200d00087944, 0x13c09004401600a004801400400009945, 0x11007ab903946, 0x7702e806402200700081a808802400e0068b947, 0x27029013009004401600a07948, 0x13a09b02d811c03000e00300088949, 0x7d03d01880740340120088794a, 0x1900081d80bc05a02501080340140040018b94b, 0xc40400140030000594d, 0x3b818c0cc01c0070018694f]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2 ++ patchWords4_3
private def patch4 : Patch := patchWords4.map (unpackEntry 12 13)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0xe80502009, 0x1580442093, 0x15c0fc05e00e0068030014009002090c4, 0x2b00d000030c7, 0x15804420cb, 0x5f01a80ac0b004e013009070d7, 0x2b03f006830d8, 0xba05e00a001840e6, 0xe805020f2, 0x1fc0be05702a80ec072001035017009404802200f0068028013009004001a00a004150fd, 0xba05e00c00504101, 0x1940ba07e02f00505105, 0xee00f00081e80e406a00d00088112, 0x3f015803401400800386122, 0x6502e81240ec05e01600507123, 0xbe81780a001c00d00406125, 0x2f817405602600d00506127, 0xee05d003801400205e00a0040813f, 0x3501680ac05001c00700207152, 0x17409e05e00a00405155, 0x2f815c07202b02a011006802600d0050a157, 0x3f81f40ea06702f817008803c0130080a15f, 0x5d01c80ac01a05e02d00507160, 0x77038814400207e02900687165, 0x2e809c0bc05a0240050616a, 0x1f40ee07a01c00b004801a00a0008916c, 0x3e81ec05602100d00386172, 0x7703880fc0560a603201800b004a0230100b176, 0xa3014808c02600d002800c0e406c0340190b18e, 0x1c40ae05103f01e80a401c00d00389192, 0x7102b80040fc07a00d00407198, 0xfe07703280640cc06000e001881a5, 0x28811c13808e01800b004801c0070018a1b8, 0x2cc06602f0098014170078037019091ba, 0x9903e81e40e2061014009004001c0080028b1c0, 0x47815c0a204f018004061c6, 0x1c40de07e02a014851c9, 0x15c0bc04e00e003851cd, 0xba04501a005041ce, 0x2b01081e00e406c00d003871d2, 0x5c02a012008804001400807221, 0x3f81b40f801c00300006232, 0x7602d06803281740b005602a88235, 0xfe07b02f815c02a00b03e01c80b4034014008003801a00700190249, 0x15c0bc04e00e0038524a, 0x7f03d81a402a07c00e0018724d, 0x15c02200700081a80bc02000d0038924e, 0x2d02c013808c01400800007256, 0xb403601901300705261, 0x51803415406c035018809804a0210028a268, 0xba05503e00e005802400d00508284, 0x17d03f81e40ae01502d012808c03e01a00c805c02c014006802000e0030001328c, 0x5605e00d0000428f, 0x1a207503981c40d20940490220829c, 0x34c06602f00980141900ae0540290929d, 0x2b814c13c09c01f00d006401c0080038a2a4, 0x3601a00b804c02401100780340140050a2a7, 0x7703580a004802000d003872aa, 0x86b813c032007029010803801a00a0008a2ae, 0x15c09602e014009052b6, 0x3f819c07a03503c00e062bb, 0x5b02b824007403000d004072bc, 0x5603400a000042c5, 0x13c03200f0038158034014008000092cb, 0x3d81e40f803c014008062ce, 0x3f81940ae04901c80d404e04c00d0050a2cf, 0x28207f03e81dc0be04d033016882dd, 0x4481640ae04901c006062e4, 0x3101680b004200e00680300080010000a305, 0xd605f02381b04307, 0x86b806400e052025010803801a00a0008a309, 0xec04c01800300005325, 0x5d02c817809c01c00d0000732b, 0x5f02c013803000e00300107359, 0x2fa13f03c81740b205a00d00508365, 0x5502601100300100060010739a, 0x3f81b40f803c013008063be, 0x1980bc02a01300680141900ae05402901280920460220e3f8, 0x1dc0ce05d02b813c0bc01c007002093fa, 0x7f03b815c09e03f01381980c40600230050b3fb, 0x7f03e018007802801300807405, 0x3c81bc0be04702700d006402800e006802000e0050018e407, 0x16806404c01c00300006408, 0x86bbf6c0fa019007801c0f4074035017009401c00d0050e41a, 0x2f9c01e0015f500505442, 0x14408609c04900f006002401100800380120080028d461, 0xe203103c019807803401300880380180070018c480, 0x3f81740ae01b03300e80540180070018a4a1, 0x2b018000034a3, 0x5205a02c0108034018008000884a7, 0x5d02b80c40f406a02c00e005002400d0028b4bd, 0x7d03b803c01a07a01c00b004801c00d0000b4c1, 0x77037817807c01c00d003874c6, 0xae053007001044ce, 0x7903881bc0e803401900a074cf, 0x1740ae07a03500b805002400d002894d4, 0x12e05d02b813c07802e00e003884e0, 0x3e81dc0f0038012008864e1, 0x1ec0f203e00e00505500, 0x7f03b81940d805202601287505, 0x1780b805801f00e006402e00e00409522, 0x1fc0d604f01f80e404a02300881d00a404a021009802800e00300011526, 0x3f6c04e03800d0030552c, 0xf805c02600700185549, 0xfe05f015809c02a07801c00a004802000c0018c55c, 0x17c0960280120080555d, 0x1ac0be04701080b005402600700189560, 0xfe06302e815c0aa07602600b005402800a0000c571, 0xbe055026817009c03801700980340140080000c584, 0xee06a031007003401200500088585, 0x5f02c013807002e01300907590, 0x1740bc05400d00505596, 0x2d816408c01c003000065b2, 0x3b81cc0c801a007001065cb, 0x5d02b80ec03601800a001875d4, 0x16c08e02702f00d006402800e004095d8, 0xf407605802b013055fa, 0xfa06501a005045ff, 0x7603900d8020461d, 0x32817404e07602f00506633]
private def patchWords5_1 : List Nat := [0x7f032818c09804a01600a8763a, 0x23809c0bc03401900a003801a0080038a63d, 0x1d80840a404c02500a86645, 0x9e04b01000004646, 0x1fc0ce04c02401105647, 0xfe05f01600a004802000500188653, 0xec04e05202400f006803201600a09654, 0x1c40de0340190088566e, 0x3381f00dc01c00700206675, 0x3f81940c402a0130088667c, 0x7e02f015007002c0120050767d, 0x7f02f80d405601903d01d80d4066031017009004401c00b805802600e0051367e, 0x1fc04e07a02d013806803201100800340100070028d691, 0x7703300a804c022010007003400e0050018b697, 0x5d01c80ac0ec06a02f00507698, 0xfe0670118258058026012001886a1, 0x19c0ba05700d005056a5, 0xca05d01280440ec05e016005086ae, 0x1dc0ba07e02f006856c0, 0x1660a501980bc0dc066027011886de, 0xfd900c803c01600786c00707705, 0x1fb2019007801e1b001c00400008708, 0x1fc07e06c026012005402600600209709, 0x3601a00c804601600a804c00c0050018a70b, 0xba00f00081d80d405802701300340140080028c70c, 0x6503b01a80cc05802701180680140080028b70d, 0x2b813c08c02a0130088670f, 0x2a813c07e02f01180a86710, 0x3e81d40ce05d01181d80dc06c03401900a404402100b004c00e00400192711, 0x3f81e40d603401400806712, 0x3f815c04e07a02700f806803201600a004402000e006802000e00500192720, 0x2e815c0c806201200886722, 0x7903d01880340140050008772b, 0x5702781e00cc0180070018772c, 0x5f028812409c0380170098772e, 0xfa073020801c0f407003601a80a404c025010803401800800310733, 0x7f02f81f00f406a02e012805002400e0068b734, 0x7f03e81bc0ce05d02b813c0ec06802500e805802a013005001c00800300013739, 0x2f80d405603e0070018673b, 0xf2075035007002000e00500188754, 0xa604f00800004760, 0x1a80ac07c026007001867c7, 0x1fc0fa079038809c02a07402700d0064028011008003801a007001117e0, 0x3f81dc0cc04c01600a804c00c0050018a7f7, 0x2f811c04e05201600a06800, 0x7f03181b80d004801700b00500140010000b835, 0xee01d03f00684868, 0x6903601900b00500260110786d, 0xbe027029013809003401900b005001c0070018c870, 0x47026012806403001600a87876, 0x13c04e05e029012006803201600a09880, 0x7f03a01c806803201400887889, 0x7702b81b80d4068025010805001c0070020b88c, 0x67027806402200103b01780680220040018b8df, 0x16a01900a803c00e07803701988908, 0xe606f01000004916, 0x5f02e013807802e01400987918, 0x3f6c07002c00d0030591e, 0x2c81240f407000d00406934, 0x15c08c02600e006802800e0050018993a, 0x2e815c0f407402100e004802200d0050a93e, 0xee06c03501780b405602a012806802000d0038c940, 0x17d09f81fc0fa05d03d01a80cc04a023010803801a00a0038f942, 0x7f03e81e40ca063030815409e06a0290128b947]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 13)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x5f02e815c3003, 0x4a03800c00184006, 0x4f01380940bc05201600a87013, 0x5d02b806c3016, 0xe8034201d, 0xe80642021, 0x3d818407e02f01080e0608b, 0x7205e00a0020409a, 0x5d02b809c309c, 0x5e02d00e0034014008000070a5, 0x19c05a07600e003850d5, 0x33813c04601503f01d80a402a013007003000e0040018e0da, 0x5d02f005030e6, 0x15407a00103d017809401a00a002090e9, 0xf607703181540d002e01400680280100010000c0f2, 0x5402200d03801b00d4054020008090f7, 0x2a05a025011007402a012006880ff, 0xe40bc01400700205101, 0x7a02d00a00004105, 0x7b02f016803401400900207118, 0x3f81bc0ce05702a813c07e03d01c80c404605201600a8e11d, 0x1740ae04f01580c05120, 0x1fc0c207a03b016808c01a00a00189123, 0xce04f02381f80ec01c00d00408125, 0x5502680f005c02600d00507126, 0xae04f03f01780b401a00c00388128, 0x1ec0be00102700f803801800a00389129, 0xa803c0a404c0250030612f, 0x6702b812c0f801a00a0000713c, 0x1e81780b401a00a0020613f, 0x7b03b815c09e01c00700207142, 0x1d80e407801c0040000614a, 0xfe06b022010808002c0140090814c, 0x2b80e40d806802e014009403c01500680280120040000e14d, 0x3f81e40e6071032814407602700a802c0ec05a02a012808404000e00192155, 0x13e06502f813409202c0140090815e, 0xce01103b014804c02200e0038815f, 0xfe06b02c013008801400400008160, 0x7205e01f00504163, 0x6c0b80460200070516a, 0x5f01d80e409004401600907173, 0x3b013802c0020b403d01d00d406603001680a804a0230100f175, 0x79030825807002000c00007178, 0x1f40f607600c0030517b, 0x1640aa01c00800285188, 0xec04e0aa03d01a80cc05a0250118918d, 0x1fc0d605101e81380880340140080918e, 0xd405a01500680985190, 0xbc05a02a005041bc, 0x1bc0d606000a000051bf, 0x7703500e805802a014009003801a0050018b1c7, 0x3902e015009002800a002071cc, 0x66019009802c07802600a003881d3, 0x1fc0aa07c02f016809402c015006002800e0040018d1d6, 0x3a81c40c8058027011061e5, 0x10e07f03a819c0b604700d005081f4, 0x1b40f801c003000051f7, 0xe40400140080000520e, 0xfe04f00881f00bc05c026012805801c0040000c218, 0x6d03d00680280060010000721a, 0x5b02c81440b801c00400007232, 0x2d815409e04701f80f407202301080a8a246, 0x8402a07603601780b404e00e0068924a, 0x2101e00a00380120070020724e, 0x3f81f407e03903601680b004e02300d00340140080000e256, 0xd40e006c03500a803801800700189259, 0x3f81c406202f039016009c04601a00a0a25c, 0x3f01381f00b804600a0018725f, 0x1d40e203801700985281, 0x9904a81fc0c201c00800007284, 0x5f00a801c0ec0440160090728c, 0xaa078035019808c0380150098828f, 0xfd900c803c00e01400400007294, 0x1a809c0e00640300080629f, 0xfa07502a81a80b004c01600a882a6, 0x9802c0020b405101500a404a0210100a2b0, 0x3f81f40b2055027809c0f405a01c00b00540140070020e2bb, 0xfe05702880fc07607a03601700b4058027011807002a00d0060028010001000142cc, 0x7f03c81e80e806002d01400940140040000b2d4, 0x1fc0c202703d01d808c01a00a001892f5, 0x3380e406607c03a00e80340140010000a2fd, 0x1f00d405c02400a804c02200e0020930f, 0x7501f80e406602501180840d406602e013808c02c0150098f334, 0x2b814409207803301886357, 0xfe06f033815c09e03f01e80c404601500880040a805201d00d005802801000694366, 0xee04901f80f407203301180840b405001700b005402800d0041036b, 0x780040bc01a00a0040638e, 0x7700c801c00600103d01900b404a00d0038b3a9, 0x3981c40f0058027011863be, 0x5d03e005033d4, 0x7b03e01d80b004e02300e80680140080000b3e5, 0x7f03480b40d402a00a003873ea, 0xc404e054029012053f2, 0x2a01300780704408, 0x79037818409e07e02901287409, 0x7f03681ac0ae051027808409804a00e006802000e0060028f417, 0x5a02702a010808002000e00388455, 0xd605f010806402a07603201700b404e0250068c456, 0x5702c01300700320160090745d, 0x7c01e0050345f, 0x3c00600101800b05460, 0x2a815806002c01300186463, 0xfa07503b016009c04601800b08473, 0xaa00702f008003401800a00388475, 0x1b0078070347f, 0x13e07f03681ac12401200600288484, 0x3f81b40d6057029808409804a01600700340120060028e490, 0x5702a813c01e05e02e00707497, 0xae04f01c809c02a01101900b805001c00d0010c49c, 0x3f81f40e206102b812c05e00f036016009c04601800b0034014001000124a3, 0xfe07d03c81c40c606101d809c0d80680160090c4f0, 0x3a01a00700184512, 0x16808c0420010190070651d, 0x15a00d00180040c406002101008527, 0x5b02b813408c01c00300007533, 0xc803c00207603801b0655f, 0x3a815c0a20490330188657f, 0x14408e03401900a05584, 0x3c81d40cc05c02501186596, 0x7f03881a40dc05802701187599]
private def patchWords6_1 : List Nat := [0x3a815c0a204903801980bc05c02700b00540180080000e59a, 0x1d40e20580270118559f, 0xb6057025809c01a04600a001885ae, 0x3380b404e07600e003865b6, 0x7f03380ac01602c00d005075c2, 0x6702b812c05a02600e003875d2, 0x7f03e81840ae02703d01700b404601600680300140070018f5e1, 0x1dc0d605703401800bc05c02500d0054026010007002800e004001915e4, 0xe405201a008002855f5, 0x3b02e011804c01c00c00187617, 0x2c0120bc03e01a80d005c0250120962e, 0x1fc0c205702781500a404802300b004c01a00a0018d633, 0xfe04f02a014809004601600a004c01a00a0018c636, 0x9e04d021009804402000d0050863e, 0xb404202600e00385658, 0x3f815008c02c01500a004c01a00a0018a698, 0x5a05e02d011008403a012006886ae, 0xfe06702080f403200f005816809404401a00b005001a00a000106b0, 0x1103f01d80d805e016005076b6, 0xda05f026818046c7, 0x3d81c00c001c008000066d7, 0x19c6019005803846e7, 0x1c40ae07c035017008c01c007001896e8, 0x7103e0140034010007001876ea, 0x1ac07e02b00d0050570b, 0x3580e40fc07602500d00380140080028a70c, 0x152019004801c0060780330188870d, 0xe405a02300c8050570e, 0xce02b01181d80d401c0070028871a, 0xfd900e8028371e, 0x2902d012808c04201500887720, 0xfe06700780040ec06a0080028873f, 0x1680f805c01c00d00386742, 0x3380ac0ec06a00600286743, 0x3f81dc0d605f02b80440b8034018009804001c00a0038e749, 0x360260100070474a, 0x703f01d803801a00c0038774f, 0x1fc0ce05d02b813c07e015025011804c0220100068d753, 0x1a80b404c01c00700186759, 0x5205a02c015008c04201a0040876f, 0x7b02f805400e04e01f00700340180070010b772, 0x2f81f00d004e00e006803000e0030010a77d, 0x13e07d03d817c09604701d00a803801a0050018c784, 0x7f03381d80a805202100c005800e0040010b798, 0x3f817c0ae04f010806402a00103701a00cc06403001680b00540230108070032016006967a4, 0x4b827811c01c00d003867aa, 0x6d035817c09e02100c80540ec06402d0068b7b5, 0x1d80840b005202600b067c2, 0x14409e031017814857ca, 0x1fc0d605f00c80540d805202600b097cc, 0x1ec0ee05f0238054034018006001097d8, 0x1c80840b404a00d002867d9, 0x1fc0f607603a00d0064028011008097dc, 0x1d80b40ec06000e003867de, 0x3f81bc0d603d014008067e3, 0x17c09203b014806057ee, 0xf606b02f813809003e00e003887ef, 0x3a01100d003847f2, 0x1ec0be015008802c0b404e00d00389819, 0x4f03e01c80d006002e01207831, 0xfe077038819c09203d01c81a00c005a028012808401a00800390835, 0x17c0b604900c00185836, 0x2fa07703801680a001c00d00408838, 0x4c024011007001800a00187841]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 13)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1741003, 0x5102480843016, 0xee05f02481a808c02c0140090805c, 0x3b81ac08c04202000b005002400d0038a060, 0xee051024802c0d402c014009003801a0070018c068, 0x4b02480f83069, 0x77024809c04201d02300b0707d, 0xfa06d013808401e07a01600700340140030000c07e, 0xfdb03e81dc04e00f01c00b004801c00d0000b084, 0x14409e05201f007003401800800389085, 0x1dc0ae015008802c0b4058023010807401c0070018d086, 0x1ec0ee03e00e0050509c, 0x5f028812402a05600e001870c2, 0x13f03b80b40f406402c013808c03a01a008803801a0080010f0ca, 0x4e8218100026011008060cd, 0x12c09201c00a003850d6, 0x2881240bc01c00a003860d9, 0x77014809c04200f003807070dd, 0x9f0440210058028012008070df, 0x168084094046013005060e6, 0x10e07f033814408e01c00d004080ef, 0x3f81c40c405202601200540260110080a0fb, 0x36015025011840fe, 0xa604500d81584102, 0x1fc07e02b034019009804801600a09104, 0xfa077043009803800e00500188107, 0x9c042015007801c0bc05801600709108, 0x7f03e81b40e805a02a01087109, 0x7f01f809c0d006402d01600a804a023010805801c00c0018f112, 0x1dc0e601503e01b80cc01c00d00389113, 0x15404605601e00b004c01c00700189115, 0x3b81c00d401c00800286120, 0xee05f013805400e06802b00b005001a0080038c127, 0xb203101381500a404c01600a8812f, 0x1dc0e601a00700105138, 0x8604100e00540260110080714c, 0x9404603c015007002000e00500189156, 0x16c0a605601300805159, 0x8703f81c40ce01c00d0040715d, 0x2a06c035019805802a01300288160, 0x152019004800c0f006202c01088161, 0x56025011807003401800700188166, 0x6a03100c0018416b, 0x1f80d40560180070010616e, 0xf02c015808c01a0090018718c, 0xee05f028812404e01502b00b005001a0080038c190, 0x1fc0ce03f01380b051a6, 0x1fc0c804c0240110054026011008091a7, 0x3503e01b80d006401700a071a9, 0xd4062015016006051b0, 0xfe06d00a80e004c01a00c003881bb, 0x77030010808001c001000071bc, 0xbe04101081600a404c01900b081be, 0x3e81dc0dc01a007001061c1, 0x2fc14609f01e80ec0420d406803081780b004d0250d1ca, 0x5401e0a803a01b80d0054027012091cb, 0x35817c04201900a81d80b404e0250068a1ce, 0x2f809c01e07602d012808c01a00a0018a1cf, 0x1fc0da02d00a802c0bc05a013006891d5, 0x6a02f008003041d7, 0x1b013008031d9, 0x2a01101c009841e3, 0x3f80fc04e06802d01600a804a023010803401800a0018e1e7, 0xfa07701d00a803400e005001081e8, 0x3c81c40a804801a00a061e9, 0x5701081600a404c01c00b004801a0070010b1ec, 0xfe06b01381b00d005a00d005081ed, 0x3f81c40ce054029012061f5, 0x4206a02d012803801a007002881f9, 0x1dc0e603d01c808c0b004e02300e80340140080038d202, 0x5f028812404e00f03b01b005401a00c0050b210, 0x7703a01880b405402901087212, 0x3e80c404e06c03400506213, 0x2101f006803001400900387214, 0xee03d01c8094046021008801c0d0058027011806802800a0039021a, 0x6d02f81240ec06a0210050721c, 0x7b03b824007403000d0040721d, 0x7ec806401e00b0038050621e, 0x3d01c81e80b004e02300e806001a00a0040b220, 0x5f03b012808c03801600a804c0140070018b224, 0x3f812808c04202000b00540280130090a227, 0xee06a01d00a803801a0090028822d, 0x9c0bc05a01500680240100060028922e, 0x3b00a802c07c02e00d0030723c, 0xd405a058027011804c01c00800289250, 0x8a01502c015804c02201000608261, 0xa81d80d806601600986289, 0xb404205e02d006852be, 0x7f03581d00b405802a01180840340100040b2c3, 0x1ec0ce08e01d00b804c01a007001892c5, 0x1f40ee05a022010852dd, 0x3f81ec0c2012006002862ef, 0x23c0fe06702b814409e026008001892fa, 0x1fc0d202a013008852fc, 0xfe066025011808002a01300808300, 0x7f037819c0ae04f01f80f4072025011805402200102d014005802a01000693365, 0xf40760150130060537a, 0x2502f016809403a00d0028738b, 0xaf00a803c0060740310180739d, 0x240060a403401900c4048022010893ab, 0x3e81dc0dc05a027011063fa, 0xfa07702d015008403801600908432, 0x3e81dc0e805a02a01086481, 0xa801c0e006c032004064bf, 0x3f81b40e8054021010064d4]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 13)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x1241016, 0x2f814408e02701600a06058, 0x1502500683059, 0x3f81dc0be01500d0038605a, 0xa204f018809c405c, 0x27814806803201600a06060, 0x4e019028012803401400800388068, 0x27007817804001a00a00407069, 0x1f809c0d806803200b0606a, 0x3d81dc09c01c0090028606b, 0xfe07700a801406402c00d0038806c, 0x25811804c01c00700186073, 0x3e81dc0ea01800600106074, 0xfc05a05602a010003801a00700189075, 0xee053025011804c01c00d004802000c0050010c076, 0xbe07601900b005000e00600108077, 0x3d81dc0a401a00700106078, 0x6d02f8134307d, 0x17c09a02d01300805085, 0x3f81f40f607602a014806002c00c0018a086, 0x5f023812806403001600a87090, 0x3f81dc08e03f03501780a8032016009802000e0050018e091, 0x5f029811c0b401a00800107094, 0x1fc0ee04f019809c0bc05602a010005801a0050018d099, 0x1780b402800e0068028012004000090a3, 0xcc04e01a008001050a6, 0x7c0280070034010007001870ac, 0x3f81dc0d601a007001060bf, 0x2f80b404604e013004060c0, 0x3f81dc07e027025011808402c0140080a0c2, 0x7f03b81ac02a00500d003870c3, 0x2fa07702d81e807402400d001080c4, 0x13605902a821810403401300800300140090008c0c5, 0x7f03b81ac0a602b02f013870ca, 0xee04f03901b00d4068029012880cd, 0x5f00a80140ec02600e003870d2, 0x1500682c8150054029013070d6, 0x3b817807c01a007001060d9, 0x1c405a02b01081e80c4026011007090da, 0x7800406402c015004860dd, 0x3e81dc0e202d01581e80c00260110070a0e0, 0x7f03880f40f406e03401900c4060027011805802a013004802000c005001130e3, 0x1fc0d6053027811c50e7, 0x2a812c088018007001060eb, 0x2f804400a003020007060ec, 0x7f02b80940ec05a028012808c04201500980340140080038f0ed, 0x2f816c08e02701600a060f2, 0xac042026007001850fc, 0x3f81b405e02b01480986103, 0x3901980f803801a00800387108, 0xbe04b01f80ac4109, 0x1980ac04202e00d00386112, 0x1dc0d405202500e804801a00700109113, 0xc80440bc05a029012804c01a00a0038a115, 0x1e40d605402000605116, 0x77035816809c01c00d00387117, 0x4f01181e80d0056025011806802c01500980340140070020f11d, 0x1fc0ce05b027808c0ec06802600b09125, 0x1c00b803000e00300106127, 0x3f81ac0a603b03b00b004c0120060028a128, 0x1b40d006002a01005129, 0x1c400a06202a014808c04200a0008912b, 0xde04f03901a80c405602a014809803001600a8c142, 0x5606803201800bc02600700188144, 0x19207f03b81c40d20be05b02c08148, 0x2902d012808c04200c00407150, 0xfa077033006803001400300088151, 0x8d03f81f40de06d00e00387154, 0x5102780f804c01000700187155, 0x6602f03501980c4054022010007401a0080038c156, 0x1dc0f405a027012808401c00d0038915e, 0x2b813c07e033012808409404601600a804c0180080030e161, 0xee06e033007003400e00300108174, 0x27029014009804a01600a87175, 0x77035821805402600500187176, 0x77035811c0bc052013006802000e0050018b177, 0x5302f01600ac0260100068718c, 0xc404e0110038050518d, 0x3f81f40e607101380540b004e02300d0064028011008003801a0070011218e, 0xa204f01880bc4190, 0x7d03801a8034010006002871c5, 0xd4056018007001051cf, 0x3b81980c0046021010061d6, 0x29013804031d8, 0x3f81f40da07601a008061d9, 0x3f814408c02c01300680280100070018a1e7, 0xc400e07a03701a00c805201e00a004801c00d0038d1ee, 0xfe07d031818405a02b00381d80d806802d01480a004c02500a0034014008003941f0, 0x17c02200500180045202, 0xf02f016804001a00a0040721d, 0x1a80940940460130050624e, 0x3102c013808c04201c00987252, 0xee05702281c80d405202501088260, 0x1fc0da0760130080526b, 0x52058023010804c01a00800288285, 0xff70180040328a, 0x7205a027011805c02600d0038828b, 0x26412a03c01800a85294, 0x1fc09404601600a80500260120080929c]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 13)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x3a80fc072033012808c04206a033013808c02c0150098e003, 0xa8068200c, 0x138068200e, 0x3b81ac0d802c0140090600f, 0xfe04f03600684012, 0x3b81a80cc04a02301086015, 0x1fc0e206702a01485016, 0x97049023006402c01500a0701a, 0x1fc0ee06c0160068501b, 0x8401e07a03601a00c4052026012805802a00d0040d01c, 0x4409c04600e0038501d, 0xfe06b02f81b008c02c00d0040801f, 0x3e81e40d200700081e80c806200d0040a021, 0x7f038819c09e06803001507026, 0x1440bc05600c0050502e, 0x1fc0ce05f03d01b00d006202300b005001a0080038d033, 0x6603101081e80d401a00700288034, 0x3881d80c001400300006035, 0x1980840f407203601a80d006602f013808c02800d0040e036, 0xee05f02580440d4066031013808002c00d0038c03b, 0x1103d01d00d006202a0068703c, 0x1d40da0660270118503d, 0x3a80440ec06e034019809c04a0230060a03e, 0xfe07d03b81ac05602000a0040803f, 0x1dc09e06c035019809404601600a89040, 0x2200302700704058, 0xfe07703181384059, 0x1f40ee05f02580ac00e0010160068905a, 0x9e04b0228050405c, 0x11c07202501180840f406a02700b005401a0080038d060, 0x3e81dc0da06200d00086061, 0x9604502f00504064, 0x9c04602200a004001a00800008065, 0x4a001035019807002a01300188068, 0xfe07303580ac02605e00d00408069, 0x8400206a033014009404600d0040906a, 0x2981e808c01a00c0018606b, 0xee05f025804400206a033010005801a0070018c06c, 0x5a02b0108050406d, 0x5f02580b005002000a00007073, 0x3981f00cc04e02301006075, 0x2a407602b014802400607a03501889077, 0x17c0f006c03301900c405802301109078, 0x2b804401a0070200070607e, 0x57008803409c04602000707084, 0x2f81040d806a01600a86087, 0x1681980c406000d0038608b, 0x3b811c06602501180840f406a02700b005401a0080038e091, 0x7303d019003401000700107097, 0x2b813c0d406603101186099, 0xb40ec06000d003850a2, 0x5a02302f007040a6, 0x1f40da06200d000850c1, 0x9e03d008801c0f405e00d003880c2, 0x3e80fc04207603a01b00d4062027011805801a0010000e0c3, 0xfe06701680040ec06a00e004080c4, 0x1fc0be02b03d01b008c02c00d004090ca, 0x1dc0be04b01981a80cc06202a010005802a0130070034012008002910cb, 0x2540fe07502d815c0a204704201f007002e00d0060020004001000110cc, 0xbe00700280040a8052021005080cd, 0x1f40ca08e01e00b8034018007001090d2, 0x1fc0fa05b01581d80d406603001500a404c016006802000e005001110d9, 0x27803c00204a00e004060da, 0x6a02d05401d00d806802a013080de, 0x1a00c8044004001050e0, 0xfe07d03981940c606101a81d80d806a033014009804a01e00a900e3, 0x2d03b01980c0014008000070e4, 0x2f815c09602b014005060e5, 0x4fc0ee00f00081f00f406a027011090e8, 0x13808802e014009050e9, 0x6a03e00c004040ea, 0x11003814830eb, 0x14809401c009002850ee, 0xbc05200e004840ef, 0x14807803200e004850f2, 0xbc04e00e003840f7, 0x13808c01c007001850f8, 0x35817c066076029013809802c00e0038a0fa, 0x1fc0e20620290130054026011008090fb, 0x9c01c007002040fc, 0x7f02f815c0aa03b01c80040d404a02200f0068028013009004001a00a004130fd, 0xfe03f01581a00c804c01600a08104, 0x1f00dc04e00e00385107, 0xfc09c04601e00b8510c, 0x13f03e01e803801a00c0030710e, 0x13807802e00e00385113, 0x13808c03c01700985114, 0x9c03c01700a04116, 0x1b80d004e01700a0511b, 0xf806e0340138411d, 0x7702f80040d402c013007002800e0040018b11e, 0x8001c0040000411f, 0x6801400203125, 0xf806800e00204128, 0x8003c0140080412b, 0x7802800e0020412f, 0x15c09602e01400905133, 0x2b81c80d806803201306135, 0x1b00d006402601105139, 0x1c80d80680290130513a, 0x17c08e06c0340190513d, 0x1b00d004c01600a05142, 0x1d00e406802a01485144, 0x1d00d005400a00205146, 0x1a00c806002201005147, 0x1b80d006402701105148, 0x2b814408607c03701a06149, 0xf80680300100414b, 0x15c07206c034014009403c01500680280120040000d14d, 0xf80720340148414f, 0x13008802c01400905150, 0x15008003401400805155, 0x2c81580a80290130515a, 0x2b01500a40260110515c, 0x2b015006c03401305160, 0x2d015007403401505161, 0x3f31fa00703164, 0x7c01e00703165, 0x10007802000e00005166, 0xbc03e01e00704168]
private def patchWords9_1 : List Nat := [0x14009401c00800285169, 0x360460200070416a, 0x12807802a00e0028516d, 0x14007803000e0040516e, 0x16c0ae01c0090020516f, 0x1f00d406602501185172, 0xd404a07c03301185173, 0x1f00e005000e00405174, 0x1f00d404a00e00285179, 0x13f0a001f0317a, 0x17d0bf01f0317c, 0x1f00e006002801005185, 0x1f00e006a02801285187, 0x12808c01c0050018518d, 0x11807802600e0018518e, 0x12808c03c0150098518f, 0x11808003c01300805190, 0xbc05000e00404191, 0x13005802800600205192, 0x11808001c00300005193, 0x1500a403401900a05198, 0x1dc0e6057010813809802c01400389199, 0x14809803201600a0519a, 0xa403c01900a0419b, 0x1a00c00400140080519c, 0x1f00cc0600230100519d, 0x14008001c0080000519e, 0x1f00c004000e000051a0, 0x1f00e406a029012851a1, 0x1f00dc066027011851a6, 0xfe0640260110054026011008081a7, 0x2c8150072034014851ab, 0x2a0140068030010051b0, 0x1780a8050010041b1, 0x2f01640aa029012851b6, 0x1780a803e01a041b7, 0x3b01c810031b9, 0xfe067026011041ba, 0x1a00c0054022010051bb, 0xfe06b022010041bd, 0x1fc0d606e027011051be, 0xfe06a031013008802a013008881c0, 0xbc012008003841c2, 0x5f02381b00c804a01600a871c5, 0xae053016813805c01c00d003881c6, 0x1fc0da07c023010051c7, 0x75037016009c01c00c003871c8, 0x2f8110058028012008061c9, 0x1fc0c604c01600a051ca, 0xe40a802800a002051cc, 0x1200705701b80d0066027011881cd, 0x9f80b40f807a00e006861ce, 0x2f812c056028010005061d0, 0x5202305201a00c8062022010881d4, 0x1e40ea05000e004051d5, 0x5f027812c0ac02c014008071d6, 0x3b81ac0be02c00d00500240100060028a1d7, 0x8178034014009004061d8, 0x3b817c09e02600d00500240100070028a1d9, 0x278128038012008002861da, 0x25011807c02600c005061dd, 0xbe04b01c81e80d401a00a002881e0, 0xbc03e00c005041e1, 0x14808c0a004a00c005061e5, 0xa7006802400e005026011071e8, 0x2f812c06a02c014008061ed, 0x7f03e80ac0f007603601a00980440130050b1ee, 0xec04e05202600b051f0, 0x17c09602b00c005051f6, 0x17c096039015805051f8, 0x1200705001a00cc060023010081fa, 0xae07a035012803801a009002881fb, 0x7702f81640f807a035016809401c0070020b1ff, 0xe205f01681e80cc06403101100700260120088c206, 0x2b804400e01c0070020620c, 0x13c09601400400005210, 0x6102581d80e004e01400700340140080038b214, 0x1100381483215, 0x1c80d40f007603801b00c804e0230098a216, 0x16c08e07203601a05217, 0x5702300f005c02a01400987218, 0xfcc0ae01b00c80205219, 0x7702f815c02200300081e80c801c00d0038b21a, 0x1c40c605f02680840ec04e01600a805002400a0038d21c, 0x15008804001400805221, 0xee06b02701104222, 0x3e817c09606803001506223, 0x17c09a07c03401805224, 0x35018813808802800e00387225, 0x1fc0f606702b81305226, 0x1fc0e206702b81305229, 0x17c09607c0340180522d, 0x3c817c09607c01d0068622e, 0x16c0b207c0340180522f, 0x2d81640a201c00400006232, 0x16c08207203601a05233, 0x1ec0f205f02581f05234, 0xfc04e04c02200505236, 0x5f40b604f02b00e005801c00400009239, 0x3f817c0f807a035012805002400e0068a23a, 0x2b815409e00f02f0070623c, 0xd806802601100780340140050823d, 0x13c0f80720340180523e, 0x1e40ea06602501185240, 0x435dfb607d00c803c00e07a03a01a809401c00d0050d241, 0x6202702a01484242, 0x1fc0be03501580640f407603501980c404401c00b805802600e00511244, 0xb00482f00f806a03401287245, 0x1200305201a00c806202201088247]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 13)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x0]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 13)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 94 401 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (hv : ∀ c ∈ makeRecipeCore 31969024 0 ps29 [(11, false), (27, false)] 1866 c29_n12_n28input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c29_n12_n28

private theorem c29_n12_n28 (h0 : CheckpointCase_c29_n12_n28.chunkGoal0) (h1 : CheckpointCase_c29_n12_n28.chunkGoal1) (h2 : CheckpointCase_c29_n12_n28.chunkGoal2) (h3 : CheckpointCase_c29_n12_n28.chunkGoal3) (h4 : CheckpointCase_c29_n12_n28.chunkGoal4) (h5 : CheckpointCase_c29_n12_n28.chunkGoal5) (h6 : CheckpointCase_c29_n12_n28.chunkGoal6) (h7 : CheckpointCase_c29_n12_n28.chunkGoal7) (h8 : CheckpointCase_c29_n12_n28.chunkGoal8) (h9 : CheckpointCase_c29_n12_n28.chunkGoal9) (h10 : CheckpointCase_c29_n12_n28.chunkGoal10) : ReplayGoal 31969024 0 [(11, false), (27, false)] :=
  recipe_sound (pairPermsOK (ps := ps29) permsOK29) (by decide)
    (fun v => CheckpointCase_c29_n12_n28.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := CheckpointCase_c29_n12_n28.chunkGoal0 ∧ CheckpointCase_c29_n12_n28.chunkGoal1 ∧ CheckpointCase_c29_n12_n28.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c29_n12_n28.chunkGoal3 ∧ CheckpointCase_c29_n12_n28.chunkGoal4 ∧ CheckpointCase_c29_n12_n28.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c29_n12_n28.chunkGoal6 ∧ CheckpointCase_c29_n12_n28.chunkGoal7 ∧ CheckpointCase_c29_n12_n28.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c29_n12_n28.chunkGoal9 ∧ CheckpointCase_c29_n12_n28.chunkGoal10 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c29_n12_n28 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
