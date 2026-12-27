import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps101 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 5, 4, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 2, 3, 5, 4, 7, 6], #[0, 1, 3, 2, 6, 7, 4, 5], #[0, 1, 3, 2, 6, 7, 5, 4], #[0, 1, 3, 2, 7, 6, 4, 5], #[0, 1, 3, 2, 7, 6, 5, 4], #[1, 0, 2, 3, 4, 5, 6, 7], #[1, 0, 2, 3, 5, 4, 6, 7], #[1, 0, 2, 3, 4, 5, 7, 6], #[1, 0, 2, 3, 5, 4, 7, 6], #[1, 0, 3, 2, 6, 7, 4, 5], #[1, 0, 3, 2, 6, 7, 5, 4], #[1, 0, 3, 2, 7, 6, 4, 5], #[1, 0, 3, 2, 7, 6, 5, 4]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK101 : ps101.all (permOK (FixedA 110764545)) = true := by decide +kernel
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

private def c101_n12_28input : List Nat := [0x604001088800201300040a1000804a00106020020444004081800822080100a100200c2004402400820480100890020806004008c008440401008480201030040106008018201080840200308040089008300101044020200a04044020808204101001820204084040050808, 0x14200201140040a04008088801008300200a100400c2008402401020480200890042006008008c010480402014080402090084006010040c0209004040220808402101008120206002042010408102081000c10210042040408408380000854000102a0002016000401c0008, 0x802404010480801090104006020040c0400418081200810044102001820410084081010810006102080120401024080044810180082022010400502082010410102082000c1041004208040841000508206800020a800040a800080a800100a800200b000411100080260010, 0x7000040d00008150001015000201500040150008016001001c0020604004088800801300100a1002008a00400940080c0401014080201110041006008040c010041802022080400a100800c2010402402020480400890082006010100c020011804090080811010100502020, 0x20480800890102006020100c040011808090081011010200502040802408010481001090204006040040c0800418101200820044104001820810084101010820006104080120801024100044820180084022010800502102010420102084000c108100421004084200050840, 0x22011000502202010440102088000c1101004220040844000508807000080d00010150002015000401500080150010016002001c0040604008088801001300200a1004008a00800940100c0402014080401110081006010040c020041804022080800a101000c20204024040, 0x1110101006020040c040041808022081000a102000c2040402408020481000890202006040100c080011810090082011010400502080802410010482001090404006080040c10004182012008400441080018210100842010108400061080801210010242000448401800880, 0x4802200110440006088040211004042200018440200488004091000112200600240088048001409008041200408240200848008109007000100d00020150004015000801500100150020016004001c0080604010088802001300400a1008008a01000940200c040401408080, 0x6800200a800400a800800a801000a802000b004000e0080302010044402000980400508080045010004a02006020400a040800888100803020044104001420800184100804820040904020060802402100440420014084020090800412100042420100184001030800106100, 0x4484010030800806100008c200480440088088002811004012200082440008488020031000206200020c400900480022090000c120080424008084800030900400920008124000224800c005001100a00028140100828008105000060a00802140020428000285003800100, 0x28180100830008106000060c008021800204300002860038002006800400a800800a801000a802000a804000b008000e0100302020044404000980800508100045020004a04006020800a0410008882008030400206080020c1001104200050840006108020121001024200, 0x2810800222100200c200081840008308004411000142200018440080488004091002006200100c400011880090090011012000502400802480010490001092004006400040c8000419001200a00044140001828010085001010a00006140080128000225000c006001100c00, 0x1010030022006010200c01040180108030009006000600c0202018000c030020406001080c10008181001030040206002040c00208180021030e001001a002002a004002a008002a010002a020002c04000380800c0810011102000260400142080011410001282001808400, 0x80444008088800811100012220000c44100048802009100081220008244000848820005101000a20100144004028800205100020a200021440a000060c0000c22000181400030220006014000c01800180480030030006101000c10200180440030018006040800c0210018, 0x11004400a008800c0110044022004804400500880060110402022040404404080880110110006022080204402040880208110021022000a0441002088080411008082200810440022088000c1104004220200844008108800821100084220004844000308820011102002220, 0x3084100110808022100204420020884002110800122104002420400484010090801012100102420000c8410005081000a100401420010284001050820006101000c20100184004030800206100010c206000440a000880c001102400220280044088008805001100500220, 0x81180c0010814002101800420480084050010811002100a00420220084014010804402100280420030084011010801202100140420018084100810810102101020420044084001810820082100810420082084008410800282104008420201084020210802042100088420, 0x440180018030200806008100c00820180084030002806040080c02010180202030020406000880c08008180401030010206001040c00108181000830100106004020c00404180040830000906040010c04002180100430004086000410c08001180400230040046001008c0, 0x800828040105001020a00084140800428080085002010a00102140800228080045000408a000411408001280040250180006028000c030001809000300a0006022000c01400180440030028006008800c00300180110030012006001400c00180181008030101006010200c0, 0x20085000810a02001140040228080025001004a020005401000a800081500c0005014000a01800140480028050005011000a0110014011002800a005000c00a00440140018028100805010100a00060140802028020405002080a0021014000a028100205002040a00088140, 0x80209001041202004240100848080089004011200102240010448080049008009200201240010248080029008005200200a40008148000829010003200800640240028028005002800a000c0140044028004805000500a02010140401028080105002020a002041404004280, 0xc06010040c00208180021030000a06010020c02002180100430001086000030c02001180200230080026008004c00040980004130080016004002c004005800040b006000900a001201200240140048022009000a012000c02400440480048090005012020102401020480, 0x5000a00600140120028014005004400a00440140044028002805000300a00110140012028001405008040a01004140200428040045000408a01000940100128004025000404a010005401000a804000d002001a006000c01200180140030008806010080c010101801020300, 0x408805221100a500a0149082029208405221080a441101480a2029009405200a80a49008148901029060205240440a40888148805029002a052400c0a44018148600829410105212020a50044148208829400905210120a4041414800a829040305200160a4001c14b000500, 0x4110928012124202424800a84904030920016124001c24cc00029a40005318000a7080014c900029860005382000a6840014c480029c08005341000a64200148c20029124005212800a5088014a090029212005204c00a4058014a108029061005281200a40940148c04029, 0x42200928240124848024813004901600928420124184024a04804902500923010125022024884404940280924208124821024884204910440920288124025024802a049240209224041241808249011049100a092005412480182488030490c010928202124240424a008849, 0x2601128420224184044812808940881128050224841044904208910841122088224051044802a08924021124044224300444848088940111128012224202444820188998000934800126300024c90004986000934200126240024d0400499080092308012449002484a0049, 0x222212201442400a884900310910062121802425040484848090940112120822425002484840490904032120016424001c84cc00089a4001131800227080044c90008986001138200226840044c480089c08011341002264200448c20089094011284402250480449090089, 0x74133000426900084c600109c2002138200426240084e040109a080213210042461008484a010942202128240424848084813010901602120c204250240848c041094088212211042500a08490821092084212210842441108480a2109009421200a84241808849011109, 0x26041202c08250841048308209409041204a0824602104a04420910884128050824841104904220910844122088824051104802a2092402412240482418090490112090222412201482400a9049003209100641218028250045048208a0940094121012824100d048005a09, 0x2006812200d024300604a080c0909018128023024104604a004c090809812020b0240056048201c09000b812000f026600104d2002098c004138400826480104c300209c1004134200826240104e040209a08041321008246101048920209094041284408250481049090209, 0xa1008131201026820204c84040918408121281025088204a090409212081204c1024058204a108409061081281210240942048c044094088812211102500a20490824092084812210902441120480a2409009481200a9024900a04890140906028124045024402a048015409, 0x402806242080c48210188842031104406202880c4025018802a031240206224040c41808189011031022206220140c400a8189003031100606282020c500441882088314009062020a0c40054188201831000b062000e0c6600204d2004098c008132401026180204e080409, 0x20060a2200c145040428a00885104110a28012144041428800a85104030a20016144001c28d200031c20006324000c6180018e080031a10006381000c6820018c840031124006284400c50480189090031026006202c00c50840188308031409006204a00c50220188844031, 0xb122000e246480028c300051a0800a22480145088028a09005121200a204c0144058028a10805106100a28120144094028a04405110880a28050144841028904205110840a22088144051028804a05100540a24804144480828830105120220a204441444028288015051, 0x908012224802450880489090091026012202c02450840488308091409012204a0245022048a01409121041224108244421048882209101441220128244015048920109112021220c042448088488111091002a122400c244401848a080891401112280122440054488201891, 0x40282224208444821088884211110442220288444025088802a1112402222240444418088890111110222222201444400a88890031111006222820244500448882089110105222002a444100c88800591100072234800247080048c300091c1001234200247020048d040091, 0x4088422211084500a10890822112084422210884441110880a2211009442200a88449009088901211060242240448440889088805211002a422400c844401908a080a11401142208228450025088082a1100154220806844002d088003a11a400223210044409808880b0111, 0x100a8220055044801a08880341141018228023044104608a004c110105822002b044100e088005c1100078234800847080108c90021186004238200846840108e040211a0804232100844490108a1102114120422424084409810880b021142104220c208450241088128211, 0xa4008232401046180208d080411c0808234101046420208892041142208228241044848208813041101608228421044184208a04841102508228111044422208a01441121048224109044421208882241101448220129044015208920141112028220c05044808a088111411, 0x18080c28110184422030a01406121040c24108184421030882206101440c20128184015030920106112020c20c041848088308111061100a0c2005418480183088030610c010c28202184240430a00886104110c28012184202430808286100150c20806184002c308003861, 0x1006142180228504045084808a10411142801228420245080828a100151420806284001c50d200061c2000c32400186180030e080061a1000c38100186820030c84006118400c22480184250030a11006141200c2424018409803080b006142100c20c201850240308128061, 0x72434800287080050c9000a186001438200287020050d0400a190801421280285088050a0900a1026014202c028508405083080a10250142301028502205088440a14028142410828442105088220a10144142012828401505083010a12022142044428440285080150a1, 0x94024284404850480908130121016024284204850240908128121108824280504848410909042121104424202884840150909201121060224240444840888908805121002a242400c484401890a0809214011242082248500249084049210105242002a484100c908005921, 0x10884828050904841120904224110844822088904051120804a2410054482480490448092083012412022482044490440292080152412006482200c904300520a080a4109014828022904104520a004a410809482020a9040055208201a41000b482000e9046100908920121, 0x10068821803104240620a008c41041188280131042026208082c4100158820807104002e208003c41a4004838400906180120d080241c08048321009046101208920241094048284409050481209090241026048202c09050841208308241409048204a0904602120a044241, 0x7302308110449022084a044142208828241104848220813044101608828421104184220a04844102508823011105022220884444140288824209104821220884244110448820289104025220802a44124028822405104180a2090114410222882201510400aa209003441, 0x4011c0208238050027008404e010105c02002b804100f008005e010007c0384006070400c0e040181184030284406050480c0a1081814090302811060500a0c09042181104430202886040250c0802a1810222302400c6050404c0a008981400930210126040054c08005981, 0x1240c021281805088300a0906010260c0202c180508430083086014090c0204a1804602300a0446011088c02805180484130090426011084c022089804051300804a6010054c024805804480b0083016012022c020445804402b0080156012006c02200d804300700a080e01, 0x2100d201201a4014034a00406910080d210101a4022034801406920040d201081a4011034900106910020d208041a4008834800506900060d280021a4200434820086900110d200121a40014348001869a400c038401806480300c300601c100c0342018064203008c20601, 0x8815200502a402105490010a9400115210022a7000034d00006988000d230001a610003492000690c000d304001a4480034908006909000d301001a5020034904006910800d220801a4210034812006901400d280401a4808034811006901200d200c01a50040348208069, 0xa25280024a42004948200929001125200124a4000c94e0000a9a00015320002a62000548c000a9840015218002a6080054a1000a912001520c002a504005490800a9090015301002a502005488400a9084015280402a480805480300a9401015200a02a500205484040a9, 0x80149208029240045248004a49000549200069248400949040129108025220804a42100948120129402025240404a40880948030129401025208204a40240948028129400825220104a42020948044129002825240084a40210948022129200225220044a40808948011129, 0x24004921800926080124a10024912004921200926020124904024910804922080924210124a01024920204920240924018124a00824904104920120924014124a0042490808492011092400a124900224910044920108924011124800a24920024920804924008924a000a49, 0x6089280211241042248108449009089200a112500222488044490808892011112400a224900244910048920209124021224802244900148924005124100a248011449000a892000d1242006248200c49001189200131240016248001c4990004931000924600124c200249, 0x410312101062400a0c49002189004431240046244008c48101189000a31280026242004c480089890009312000a624000cc48c00449240089218011250802248300449410089212011250202249040449108089220811242102248120449402089240411240882248090449, 0x4008c12201182420230480446090028c12400982440130480426090044c120029824800b048201609000ac12000d8250007048400e090401c120023824000f04e000189a00031320006262000c48c00189840031284006241800c48480189808031280406248080c48030189, 0x60e280021c4100438808087100110e200121c40014388001871c000c134001826400304c4006091800c13080182490030486006098200c128401825040304c0406092080c12210182421030480a06094020c12404182404830480306094010c1208218240243048028609, 0x80800e281001c4820038884007110400e204801c5008038901007102200e202401c4018038a00807104100e204201c4024038802807140080e220101c4022038801407120040e220081c4041038804207100440e200281c4800838880107104020e204041c40088388005071, 0x840016304002c5080058c0800b1808016220802c4050058a0100b1202016204402c4018058a0080b1041016204202c402405880280b1400816201102c480105888020b1008416200882c400505881010b1000616280022c4004458e000071a0000e248001c50800389080071, 0x402026240404c40880988030131401026208204c40840988048131005026201104c400a0989002131100426201084c4011098800a131200226220044c41008988101131002226200144c4001898a000931040126200224c40024988002931000326380002c6800058c8000b1, 0x1404a28040944808128811025101204a200c0945004128820825102104a20120944014128804425100284a24008944401128808225100844a20088944005128900125110024a20804944008928800525100064a280029441005288080a5100114a200129440015289200131, 0x508a22011144022228801445120048a22009144041228804245100448a20029144800a28880145104028a20405144008a28800545100068a208031440046288004c5100058a20007146400128920025182004a20c00946040128a08025140804a241009444201288820251, 0x41032204206440240c89002191100432202086440210c88022191001432240046440808c88011191000a322000c6440044c8800299100033224801144480228830045121008a24101144420228882045120208a20441144048228803045140108a208211440842288048451, 0x4080c22804184480830881106110060c22802184410430880486110050c22801184402230880146112004c22200984404130880226110014c224005844400b0882016110202c220045844002b0880036114001c2208038440047088004e11a00032320006440180c8a008191, 0x88c82005190480132088026410044c820029904100b2081016410022c82000d9050007208200e410101c820023904000f20a0101a1022034202406850040d080441a1002234200146840018d0a0009a100053438001846800308c2006112400c230401844180308c040611, 0x800035280006a48000d488001a9080035208006a40200d480201a9002035200206a40020d480021a9000235200026a490032086006411200c820c0190502032090406411040c820481904050320a0106412020c820441904018320a0086410410c8204219040243208028641, 0x8ca20009944000b288000e51400036240006c44000d882001b1020036201006c40100d880101b1001036200106c40010d880011b10001363000192500032490006491000c92100192410032480806490080c92008192400832480086490008c920009924000b248000e49, 0x20c0180018030102006000400c02040180008030100006010000c0000019ffe002fedd805fdea80bfbcd017fcd602ffe1c05fde380bff17017fb2e02ff95c05e983842d307045a60e02900032890006511000ca2080194408032880806510080ca200819440083288008651, 0x21004800200901030120106024000c048081009008201200040240404048040809000101202000240200048000009000200e020201c0004038080007000400a0206014020c028001805010200a01040140008028080805008100a00020140400028040005000000a000800c, 0x81180808230081046000208c0200118000023000303e010407c00080f808081f008103e000207c02000f800181101020220104044000808808081100810220002044020008800200b0083016000602c040805804100b0002016020202c020405808000b0080016000a024, 0x200138000027000704a010c0940214128002825008404a0206094020c128001825008204a00040940204128000825008004a00000940040118087823010e046011a08c0430118085823010a046011208c02201180438230106046020a08c00141180420230083046010408c, 0x43c148087029008d05202180a4042c148085029008905201100a4021c1480830290006052020a0a40014148042029008305200060a40208148001029010105201020a400041480400290000052000c09c0214138002827008404e020609c000c138041027000204e010209c, 0x1816808282d008505a000a0b4021016804182d000305a02040b4020816800102d010105a01020b4000416804002d000005a00120ac022015808382b0106056010a0ac021015808182b008205600040ac040415804082b000105601000ac0000158008829009005200200a4, 0x21417800282f008405e02060bc020c17800182f010205e01040bc000817808082f008105e00020bc020017800002f001005a021e0b4043816800702d008d05a001a0b4043016804602d010b05a01160b4042816804502d008905a01100b4041c16804382d010605a010c0b4, 0xe05e021a0bc023017804582f008a05e01120bc022017808382f000705e020c0bc]


namespace CheckpointCase_c101_n12_28
private def coreWords_0 : List Nat := [0xf00580043, 0x1900580043, 0xf00680043, 0x1b00680043, 0x1f00680043, 0x1300780043, 0x1b00980043, 0x1b00c80043, 0x11004800c3, 0xf006800c3, 0x1d006800c3, 0x11007800c3, 0x1300380143, 0x1500380143, 0x1500580143, 0x1d00a80143, 0x11004801c3, 0x1b004801c3, 0x15006801c3, 0x1b006801c3, 0x1f006801c3, 0x13008801c3, 0x15008801c3, 0x1b009801c3, 0x1900580243, 0x1900880243, 0x1b00c80243, 0x15007802c3, 0x1900a802c3, 0x1500780343, 0x1d00a80343, 0x1d00d80343, 0x13008803c3, 0x15008803c3, 0x1900a80443, 0x1d00c80543, 0x1d00d80643, 0x3901580843, 0x3f01580843, 0x2f01680843, 0x3b01680843, 0x3f01680843, 0x3b01c80843, 0x14808c2, 0x3f016808c3, 0x17808c2, 0x1e808c2, 0x3501380943, 0x3f01380943, 0x1580942, 0x1980942, 0x1e80942, 0x31014809c3, 0x3f014809c3, 0x35016809c3, 0x3b016809c3, 0x3f016809c3, 0x33018809c3, 0x35018809c3, 0x1580a42, 0x3901880a43, 0x1d80a42, 0x1780ac2, 0x3901a80ac3, 0x3501780b43, 0x3d01a80b43, 0x3501880bc3, 0x1980bc2, 0x3901a80c43, 0x1d80cc2, 0x3d01c80d43, 0x1e80ec2, 0x4f02581043, 0x5902581043, 0x5f02581043, 0x4f02681043, 0x5b02681043, 0x5f02681043, 0x5302781043, 0x5b02981043, 0x5b02c81043, 0x51024810c3, 0x57024810c3, 0x5f024810c3, 0x4f026810c3, 0x5d026810c3, 0x5f026810c3, 0x51027810c3, 0x57027810c3, 0x5d02b810c3, 0x5302381143, 0x5502381143, 0x5f02381143, 0x5502581143, 0x5702581143, 0x5f02581143, 0x5702981143, 0x5d02a81143, 0x5d02b81143, 0x51024811c3, 0x5b024811c3, 0x5f024811c3, 0x55026811c3, 0x5b026811c3, 0x5f026811c3, 0x53028811c3, 0x55028811c3, 0x5b029811c3, 0x5702581243, 0x5902581243, 0x5f02581243, 0x5902881243, 0x5b02b81243, 0x5b02c81243, 0x55027812c3, 0x57027812c3, 0x5902a812c3, 0x5502781343, 0x5d02a81343, 0x5d02d81343]
private def coreWords_1 : List Nat := [0x53028813c3, 0x55028813c3, 0x57029813c3, 0x5902a81443, 0x5b02b814c3, 0x5d02c81543, 0x5d02d815c3, 0x5d02d81643, 0x6f03581843, 0x7903581843, 0x7f03581843, 0x6f03681843, 0x7b03681843, 0x7f03681843, 0x7303781843, 0x7b03981843, 0x7b03c81843, 0x71034818c3, 0x77034818c3, 0x7f034818c3, 0x6f036818c3, 0x7d036818c3, 0x7f036818c3, 0x71037818c3, 0x77037818c3, 0x7d03b818c3, 0x7303381943, 0x7503381943, 0x7f03381943, 0x7503581943, 0x7703581943, 0x7f03581943, 0x7703981943, 0x7d03a81943, 0x7d03b81943, 0x71034819c3, 0x7b034819c3, 0x7f034819c3, 0x75036819c3, 0x7b036819c3, 0x7f036819c3, 0x73038819c3, 0x75038819c3, 0x7b039819c3, 0x7703581a43, 0x7903581a43, 0x7f03581a43, 0x7903881a43, 0x7b03b81a43, 0x7b03c81a43, 0x7503781ac3, 0x7703781ac3, 0x7903a81ac3, 0x7503781b43, 0x7d03a81b43, 0x7d03d81b43, 0x7303881bc3, 0x7503881bc3, 0x7703981bc3, 0x7903a81c43, 0x7b03b81cc3, 0x7d03c81d43, 0x7d03d81dc3, 0x7d03d81e43, 0x8f04582043, 0x9904582043, 0x9f04582043, 0x8f04682043, 0x9b04682043, 0x9f04682043, 0x9304782043, 0x9b04982043, 0x9b04c82043, 0x91044820c3, 0x97044820c3, 0x9f044820c3, 0x8f046820c3, 0x9d046820c3, 0x9f046820c3, 0x91047820c3, 0x97047820c3, 0x9d04b820c3, 0x9304382143, 0x9504382143, 0x9f04382143, 0x9504582143, 0x9704582143, 0x9f04582143, 0x9704982143, 0x9d04a82143, 0x9d04b82143, 0x91044821c3, 0x9b044821c3, 0x9f044821c3, 0x95046821c3, 0x9b046821c3, 0x9f046821c3, 0x93048821c3, 0x95048821c3, 0x9b049821c3, 0x9704582243, 0x9904582243, 0x9f04582243, 0x9904882243, 0x9b04b82243, 0x9b04c82243, 0x95047822c3, 0x97047822c3, 0x9904a822c3, 0x9504782343, 0x9d04a82343, 0x9d04d82343, 0x93048823c3, 0x95048823c3, 0x97049823c3, 0x9904a82443, 0x9b04b824c3, 0x9d04c82543, 0x9d04d825c3, 0x9d04d82643]
private def coreWords_2 : List Nat := [0xb905582843, 0xbf05582843, 0xbb05682843, 0xbf05682843, 0xb305782843, 0xbb05982843, 0xbb05c82843, 0xb1054828c3, 0xb7054828c3, 0xbf054828c3, 0xaf056828c3, 0xbd056828c3, 0xbf056828c3, 0xb1057828c3, 0xb7057828c3, 0xbd05b828c3, 0xb305382943, 0xb505382943, 0xbf05382943, 0xb505582943, 0xb705582943, 0xbf05582943, 0xb705982943, 0xbd05a82943, 0xbd05b82943, 0xbf054829c3, 0xbb056829c3, 0xbf056829c3, 0xb3058829c3, 0xb5058829c3, 0xbb059829c3, 0xbf05582a43, 0xb905882a43, 0xbb05b82a43, 0xbb05c82a43, 0xb505782ac3, 0xb705782ac3, 0xb905a82ac3, 0xb505782b43, 0xbd05a82b43, 0xbd05d82b43, 0xb305882bc3, 0xb505882bc3, 0xb705982bc3, 0xb905a82c43, 0xbb05b82cc3, 0xbd05c82d43, 0xbd05d82dc3, 0xbd05d82e43, 0xcf06583043, 0xd906583043, 0xdf06583043, 0xcf06683043, 0xdb06683043, 0xdf06683043, 0xd306783043, 0xdb06983043, 0xdb06c83043, 0xd1064830c3, 0xd7064830c3, 0xdf064830c3, 0xcf066830c3, 0xdd066830c3, 0xdf066830c3, 0xd1067830c3, 0xd7067830c3, 0xdd06b830c3, 0xd306383143, 0xd506383143, 0xdf06383143, 0xd506583143, 0xd706583143, 0xdf06583143, 0xd706983143, 0xdd06a83143, 0xdd06b83143, 0xd1064831c3, 0xdb064831c3, 0xdf064831c3, 0xd5066831c3, 0xdb066831c3, 0xdf066831c3, 0xd3068831c3, 0xd5068831c3, 0xdb069831c3, 0xd706583243, 0xd906583243, 0xdf06583243, 0xd906883243, 0xdb06b83243, 0xdb06c83243, 0xd5067832c3, 0xd7067832c3, 0xd906a832c3, 0xd506783343, 0xdd06a83343, 0xdd06d83343, 0xd3068833c3, 0xd5068833c3, 0xd7069833c3, 0xd906a83443, 0xdb06b834c3, 0xdd06c83543, 0xdd06d835c3, 0xdd06d83643, 0xef07583843, 0xf907583843, 0xff07583843, 0xef07683843, 0xfb07683843, 0xff07683843, 0xf307783843, 0xfb07983843, 0xfb07c83843, 0xf1074838c3, 0xff074838c3, 0xef076838c3, 0xfd076838c3, 0xff076838c3, 0xf1077838c3]
private def coreWords_3 : List Nat := [0xf7077838c3, 0xfd07b838c3, 0xf307383943, 0xf507383943, 0xff07383943, 0xf507583943, 0xf707583943, 0xff07583943, 0xf707983943, 0xfd07a83943, 0xfd07b83943, 0xf1074839c3, 0xfb074839c3, 0xff074839c3, 0xfb076839c3, 0xff076839c3, 0xf3078839c3, 0xf5078839c3, 0xfb079839c3, 0xf707583a43, 0xf907583a43, 0xff07583a43, 0xf907883a43, 0xfb07b83a43, 0xfb07c83a43, 0xf507783ac3, 0xf707783ac3, 0xf907a83ac3, 0xf507783b43, 0xfd07a83b43, 0xfd07d83b43, 0xf307883bc3, 0xf507883bc3, 0xf707983bc3, 0xf907a83c43, 0xfb07b83cc3, 0xfd07c83d43, 0xfd07d83dc3, 0xfd07d83e43, 0x5602100580044, 0x5a02100680044, 0x5e02100780044, 0x6602100980044, 0x7202100c80044, 0x7602100d80044, 0x5a023006800c4, 0x62023008800c4, 0x4e02500380144, 0x6a02500a80144, 0x52027004801c4, 0x5a027006801c4, 0x62027008801c4, 0x66027009801c4, 0x6a02700a801c4, 0x6202900880244, 0x7202900c80244, 0x6a02b00a802c4, 0x7202b00c802c4, 0x5e02d00780344, 0x6a02d00a80344, 0x7602d00d80344, 0x7a02d00e80344, 0x6202f008803c4, 0x6a02f00a803c4, 0x6603100980444, 0x6a03100a80444, 0x7203100c80444, 0x7203500c80544, 0x7a03500e80544, 0x7603900d80644, 0x7a03900e80644, 0x1960c102581044, 0x19a0c102681044, 0x19e0c102781044, 0x1a60c102981044, 0x1b20c102c81044, 0x1b60c102d81044, 0x1be0c102f81044, 0x19a0c3026810c4, 0x19e0c3027810c4, 0x1a20c3028810c4, 0x1ae0c302b810c4, 0x1be0c302f810c4, 0x18e0c502381144, 0x1960c502581144, 0x1a60c502981144, 0x1aa0c502a81144, 0x1ae0c502b81144, 0x1ba0c502e81144, 0x1be0c502f81144, 0x1920c7024811c4, 0x19a0c7026811c4, 0x1a20c7028811c4, 0x1a60c7029811c4, 0x1aa0c702a811c4, 0x1b60c702d811c4, 0x1be0c702f811c4, 0x1960c902581244, 0x1a20c902881244, 0x1ae0c902b81244, 0x1b20c902c81244, 0x1b60c902d81244, 0x1be0c902f81244, 0x19e0cb027812c4, 0x1aa0cb02a812c4, 0x1ae0cb02b812c4, 0x1b20cb02c812c4, 0x1be0cb02f812c4, 0x19e0cd02781344, 0x1aa0cd02a81344, 0x1b60cd02d81344, 0x1ba0cd02e81344, 0x1be0cd02f81344, 0x1a20cf028813c4, 0x1a60cf029813c4, 0x1aa0cf02a813c4, 0x1ae0cf02b813c4, 0x1a60d102981444, 0x1aa0d102a81444, 0x1b20d102c81444]
private def coreWords_4 : List Nat := [0x1ae0d302b814c4, 0x1b20d502c81544, 0x1ba0d502e81544, 0x1b60d702d815c4, 0x1ba0d702e815c4, 0x1b60d902d81644, 0x1ba0d902e81644, 0x1ba0db02e816c4, 0x1d60e102581044, 0x1de0e102781044, 0x1e60e102981044, 0x1f20e102c81044, 0x1f60e102d81044, 0x1fe0e102f81044, 0x1de0e3027810c4, 0x1e20e3028810c4, 0x1ee0e302b810c4, 0x1fa0e302e810c4, 0x1fe0e302f810c4, 0x1ce0e502381144, 0x1e60e502981144, 0x1ea0e502a81144, 0x1ee0e502b81144, 0x1fa0e502e81144, 0x1fe0e502f81144, 0x1da0e7026811c4, 0x1e20e7028811c4, 0x1e60e7029811c4, 0x1ea0e702a811c4, 0x1f60e702d811c4, 0x1fe0e702f811c4, 0x1d60e902581244, 0x1e20e902881244, 0x1ee0e902b81244, 0x1f20e902c81244, 0x1f60e902d81244, 0x1fe0e902f81244, 0x1de0eb027812c4, 0x1ea0eb02a812c4, 0x1ee0eb02b812c4, 0x1f20eb02c812c4, 0x1fe0eb02f812c4, 0x1de0ed02781344, 0x1ea0ed02a81344, 0x1f60ed02d81344, 0x1fa0ed02e81344, 0x1fe0ed02f81344, 0x1e20ef028813c4, 0x1e60ef029813c4, 0x1ea0ef02a813c4, 0x1ee0ef02b813c4, 0x1e60f102981444, 0x1ea0f102a81444, 0x1f20f102c81444, 0x1ee0f302b814c4, 0x1f60f302d814c4, 0x1f20f502c81544, 0x1fa0f502e81544, 0x1f60f702d815c4, 0x1fa0f702e815c4, 0x1f60f902d81644, 0x1fa0f902e81644, 0x1fa0fb02e816c4, 0x11e08103781844, 0x12608103981844, 0x13208103c81844, 0x13608103d81844, 0x13e08103f81844, 0x11e083037818c4, 0x122083038818c4, 0x12e08303b818c4, 0x13a08303e818c4, 0x13e08303f818c4, 0x11608503581944, 0x12608503981944, 0x12a08503a81944, 0x12e08503b81944, 0x13a08503e81944, 0x13e08503f81944, 0x122087038819c4, 0x126087039819c4, 0x12a08703a819c4, 0x13608703d819c4, 0x13e08703f819c4, 0x12208903881a44, 0x12e08903b81a44, 0x13208903c81a44, 0x13608903d81a44, 0x13e08903f81a44, 0x11e08b03781ac4, 0x12a08b03a81ac4, 0x12e08b03b81ac4, 0x13208b03c81ac4, 0x13e08b03f81ac4, 0x11e08d03781b44, 0x12a08d03a81b44, 0x13608d03d81b44, 0x13a08d03e81b44, 0x13e08d03f81b44, 0x12208f03881bc4, 0x12608f03981bc4, 0x12a08f03a81bc4, 0x12e08f03b81bc4, 0x12609103981c44, 0x13209103c81c44, 0x12e09303b81cc4, 0x13609303d81cc4, 0x13209503c81d44, 0x13a09503e81d44, 0x13609703d81dc4, 0x13a09703e81dc4, 0x13609903d81e44, 0x13a09903e81e44, 0x13a09b03e81ec4, 0x1660a103981844, 0x17e0a103f81844, 0x15e0a3037818c4, 0x1620a3038818c4, 0x17a0a303e818c4, 0x17e0a303f818c4]
private def coreWords_5 : List Nat := [0x1660a503981944, 0x16e0a503b81944, 0x17a0a503e81944, 0x17e0a503f81944, 0x1620a7038819c4, 0x16a0a703a819c4, 0x1760a703d819c4, 0x17e0a703f819c4, 0x1620a903881a44, 0x16e0a903b81a44, 0x17e0a903f81a44, 0x15e0ab03781ac4, 0x16a0ab03a81ac4, 0x16e0ab03b81ac4, 0x1720ab03c81ac4, 0x17e0ab03f81ac4, 0x15e0ad03781b44, 0x17a0ad03e81b44, 0x17e0ad03f81b44, 0x1620af03881bc4, 0x16e0af03b81bc4, 0x1660b103981c44, 0x16a0b103a81c44, 0x1720b103c81c44, 0x1760b303d81cc4, 0x17a0b503e81d44, 0x1760b703d81dc4, 0x17a0b703e81dc4, 0x1760b903d81e44, 0x17a0b903e81e44, 0x17a0bb03e81ec4, 0x19e0c104782044, 0x1b60c104d82044, 0x1be0c104f82044, 0x1ae0c304b820c4, 0x1be0c304f820c4, 0x1ae0c504b82144, 0x1be0c504f82144, 0x1aa0c704a821c4, 0x1b60c704d821c4, 0x1be0c704f821c4, 0x1ae0c904b82244, 0x1b20c904c82244, 0x1be0c904f82244, 0x1be0cb04f822c4, 0x1be0cd04f82344, 0x1a60cf049823c4, 0x1aa0cf04a823c4, 0x1ae0cf04b823c4, 0x1a60d104982444, 0x1b20d504c82544, 0x1b60d704d825c4, 0x1ba0d704e825c4, 0x1f60e104d82044, 0x1fe0e104f82044, 0x1de0e3047820c4, 0x1e20e3048820c4, 0x1ee0e304b820c4, 0x1fa0e304e820c4, 0x1fe0e304f820c4, 0x1e60e504982144, 0x1ee0e504b82144, 0x1fa0e504e82144, 0x1fe0e504f82144, 0x1e60e7049821c4, 0x1ea0e704a821c4, 0x1f60e704d821c4, 0x1fe0e704f821c4, 0x1f60e904d82244, 0x1fe0e904f82244, 0x1ee0eb04b822c4, 0x1fe0eb04f822c4, 0x1f60ed04d82344, 0x1fe0ed04f82344, 0x1e60ef049823c4, 0x1ea0ef04a823c4, 0x1ee0ef04b823c4, 0x1e60f104982444, 0x1ea0f104a82444, 0x1f60f304d824c4, 0x1f60f704d825c4, 0x1fa0f704e825c4, 0x1fa0f904e82644, 0x1fa0fb04e826c4, 0x19e0c105782844, 0x1b20c105c82844, 0x1b60c105d82844, 0x1be0c105f82844, 0x19e0c3057828c4, 0x1a20c3058828c4, 0x1ba0c305e828c4, 0x1be0c305f828c4, 0x1ba0c505e82944, 0x1be0c505f82944, 0x1920c7054829c4, 0x1a20c7058829c4, 0x1b60c705d829c4, 0x1be0c705f829c4, 0x1be0c905f82a44, 0x19e0cb05782ac4, 0x1aa0cb05a82ac4, 0x1ae0cb05b82ac4, 0x1be0cb05f82ac4, 0x19e0cd05782b44, 0x1b60cd05d82b44, 0x1ba0cd05e82b44, 0x1be0cd05f82b44, 0x1ae0cf05b82bc4, 0x1b60d705d82dc4, 0x1ba0d705e82dc4, 0x1b60d905d82e44, 0x1f60e105d82844, 0x1fe0e105f82844, 0x1fa0e305e828c4, 0x1fe0e305f828c4, 0x1ea0e505a82944, 0x1ee0e505b82944, 0x1fa0e505e82944, 0x1fe0e505f82944, 0x1ea0e705a829c4]
private def coreWords_6 : List Nat := [0x1fe0e705f829c4, 0x1fe0e905f82a44, 0x1fe0eb05f82ac4, 0x1fe0ed05f82b44, 0x1e60ef05982bc4, 0x1ea0ef05a82bc4, 0x1ee0ef05b82bc4, 0x1e60f105982c44, 0x1ea0f105a82c44, 0x1f20f105c82c44, 0x1f60f305d82cc4, 0x1fa0f505e82d44, 0x1f60f705d82dc4, 0x1fa0f705e82dc4, 0x1f60f905d82e44, 0x1fa0f905e82e44, 0x1fa0fb05e82ec4, 0x22010808000400100006, 0x23010808000600100006, 0x2a010808001400100006, 0x24011008000800200006, 0x28011008001000200006, 0x15808c04000300005, 0x2e011808001c00300006, 0x2a012008001400400006, 0x2e012008001c00400006, 0x1580a004000800005, 0x2e014008001c00800006, 0x1580a804000a00005, 0x2c011008401800200086, 0x2d011008401a00200086, 0x25011808400a00300086, 0x2c011808401800300086, 0x29012808401200500086, 0x2d012808401a00500086, 0x2a014808401400900086, 0x2c014808401800900086, 0x2d015008401a00a00086, 0x26012008800c00400106, 0x27012008800e00400106, 0x28013008801000600106, 0x2c013008801800600106, 0x2c013808801800700106, 0x2d013808801a00700106, 0x2d014008801a00800106, 0x2e012808c01c00500186, 0x2c013808c01800700186, 0x2e013808c01c00700186, 0x1600ac04600c00185, 0x29013009001200600206, 0x2e013809001c00700206, 0x2a014809001400900206, 0x2e014809001c00900206, 0x28013009401000600286, 0x29013009401200600286, 0x2d014009401a00800286, 0x2e014009401c00800286, 0x2e014809401c00900286, 0x1580a004c00800305, 0x2c014809801800900306, 0x1600ac04c00c00305, 0x2f016009c01e00c00386, 0x2f016809c01e00d00386, 0x2f017009c01e00e00386, 0x1780ac05000f00405, 0x2f01680a001e00d00406, 0x2f01700a001e00e00406, 0x2f01500a401e00a00486, 0x2f01600a401e00c00486, 0x2f01700a401e00e00486, 0x1780ac05400f00505, 0x2f01680a801e00d00506, 0x1780b005600f00605, 0x3201880c000400100006, 0x3301880c000600100006, 0x3a01880c001400100006, 0x3401900c000800200006, 0x1d80cc06000300005, 0x3e01980c001c00300006, 0x3a01a00c001400400006, 0x3e01a00c001c00400006, 0x1d80e006000800005, 0x3e01c00c001c00800006, 0x1d80e806000a00005, 0x3c01900c401800200086, 0x3d01900c401a00200086, 0x3501980c400a00300086, 0x3c01980c401800300086, 0x3d01a80c401a00500086, 0x3a01c80c401400900086, 0x3c01c80c401800900086, 0x3d01d00c401a00a00086, 0x3601a00c800c00400106, 0x3701a00c800e00400106, 0x3801b00c801000600106, 0x3c01b00c801800600106, 0x3c01b80c801800700106, 0x3d01b80c801a00700106, 0x3d01c00c801a00800106, 0x3e01a80cc01c00500186, 0x3c01b80cc01800700186, 0x3e01b80cc01c00700186, 0x1e00ec06600c00185, 0x3901b00d001200600206, 0x3e01b80d001c00700206, 0x3a01c80d001400900206, 0x3e01c80d001c00900206, 0x3801b00d401000600286, 0x3901b00d401200600286, 0x3d01c00d401a00800286, 0x3e01c00d401c00800286, 0x3e01c80d401c00900286, 0x1d80e006c00800305, 0x3c01c80d801800900306, 0x1e00ec06c00c00305, 0x3f01e00dc01e00c00386, 0x3f01e80dc01e00d00386, 0x1f80ec07000f00405, 0x3f01e80e001e00d00406, 0x3f01d00e401e00a00486]
private def coreWords_7 : List Nat := [0x3f01e00e401e00c00486, 0x1f80ec07400f00505, 0x3f01e80e801e00d00506, 0x1f80f007600f00605, 0x4a020810001400100006, 0x25810c08000300005, 0x4e021810001c00300006, 0x4e022010001c00400006, 0x25812008000800005, 0x25812808000a00005, 0x4d022810401a00500086, 0x4d025010401a00a00086, 0x46022010800c00400106, 0x48023010801000600106, 0x4c023010801800600106, 0x4c023810801800700106, 0x4d023810801a00700106, 0x4d024010801a00800106, 0x4e022810c01c00500186, 0x4e023810c01c00700186, 0x49023011001200600206, 0x4a024811001400900206, 0x4e024811001c00900206, 0x49023011401200600286, 0x4d024011401a00800286, 0x4e024011401c00800286, 0x4e024811401c00900286, 0x25812008c00800305, 0x26012c08c00c00305, 0x4f026011c01e00c00386, 0x4f026811c01e00d00386, 0x4f027011c01e00e00386, 0x27812c09000f00405, 0x4f026812001e00d00406, 0x4f027012001e00e00406, 0x4f025012401e00a00486, 0x4f026012401e00c00486, 0x4f027012401e00e00486, 0x27812c09400f00505, 0x4f026812801e00d00506, 0x27813009600f00605, 0x52028814000400100006, 0x53028814000600100006, 0x5a028814001400100006, 0x2d814c0a000300005, 0x5e029814001c00300006, 0x5a02a014001400400006, 0x5e02a014001c00400006, 0x2d81600a000800005, 0x5e02c014001c00800006, 0x2d81680a000a00005, 0x5c029014401800200086, 0x5d029014401a00200086, 0x55029814400a00300086, 0x5c029814401800300086, 0x5902a814401200500086, 0x5d02a814401a00500086, 0x5a02c814401400900086, 0x5602a014800c00400106, 0x5702a014800e00400106, 0x5802b014801000600106, 0x5c02b014801800600106, 0x5c02b814801800700106, 0x5d02b814801a00700106, 0x5d02c014801a00800106, 0x5e02a814c01c00500186, 0x5c02b814c01800700186, 0x5e02b814c01c00700186, 0x2e016c0a600c00185, 0x5e02b815001c00700206, 0x5a02c815001400900206, 0x5802b015401000600286, 0x5902b015401200600286, 0x5d02c015401a00800286, 0x5e02c015401c00800286, 0x5e02c815401c00900286, 0x2d81600ac00800305, 0x2e016c0ac00c00305, 0x5f02e015c01e00c00386, 0x5f02e815c01e00d00386, 0x5f02f015c01e00e00386, 0x2f816c0b000f00405, 0x5f02f016001e00e00406, 0x5f02f016401e00e00486, 0x2f816c0b400f00505, 0x5f02e816801e00d00506, 0x2f81700b600f00605, 0x62030818000400100006, 0x63030818000600100006, 0x6a030818001400100006, 0x35818c0c000300005, 0x6e031818001c00300006, 0x6a032018001400400006, 0x6e032018001c00400006, 0x3581a80c000a00005, 0x6c031018401800200086, 0x6d031018401a00200086, 0x65031818400a00300086, 0x6c031818401800300086, 0x69032818401200500086, 0x6d032818401a00500086, 0x6a034818401400900086, 0x6c034818401800900086, 0x6d035018401a00a00086, 0x66032018800c00400106, 0x68033018801000600106, 0x6c033018801800600106, 0x6c033818801800700106, 0x6d033818801a00700106, 0x6d034018801a00800106, 0x6e032818c01c00500186, 0x6c033818c01800700186, 0x6e033818c01c00700186, 0x3601ac0c600c00185, 0x69033019001200600206, 0x6e033819001c00700206, 0x6a034819001400900206, 0x6e034819001c00900206, 0x68033019401000600286, 0x69033019401200600286]
private def coreWords_8 : List Nat := [0x6d034019401a00800286, 0x6e034019401c00800286, 0x6e034819401c00900286, 0x3581a00cc00800305, 0x6c034819801800900306, 0x3601ac0cc00c00305, 0x6f036019c01e00c00386, 0x6f036819c01e00d00386, 0x6f037019c01e00e00386, 0x3781ac0d000f00405, 0x6f03681a001e00d00406, 0x6f03701a001e00e00406, 0x6f03501a401e00a00486, 0x6f03601a401e00c00486, 0x6f03701a401e00e00486, 0x3781ac0d400f00505, 0x6f03681a801e00d00506, 0x3781b00d600f00605, 0x7203881c000400100006, 0x7303881c000600100006, 0x7a03881c001400100006, 0x7403901c000800200006, 0x7803901c001000200006, 0x3d81cc0e000300005, 0x7e03981c001c00300006, 0x7a03a01c001400400006, 0x7e03a01c001c00400006, 0x3d81e00e000800005, 0x7e03c01c001c00800006, 0x3d81e80e000a00005, 0x7c03901c401800200086, 0x7d03901c401a00200086, 0x7503981c400a00300086, 0x7c03981c401800300086, 0x7d03a81c401a00500086, 0x7a03c81c401400900086, 0x7c03c81c401800900086, 0x7d03d01c401a00a00086, 0x7603a01c800c00400106, 0x7703a01c800e00400106, 0x7803b01c801000600106, 0x7c03b01c801800600106, 0x7c03b81c801800700106, 0x7d03b81c801a00700106, 0x7d03c01c801a00800106, 0x7e03a81cc01c00500186, 0x7c03b81cc01800700186, 0x7e03b81cc01c00700186, 0x3e01ec0e600c00185, 0x7903b01d001200600206, 0x7e03b81d001c00700206, 0x7a03c81d001400900206, 0x7e03c81d001c00900206, 0x7803b01d401000600286, 0x7903b01d401200600286, 0x7d03c01d401a00800286, 0x7e03c01d401c00800286, 0x7e03c81d401c00900286, 0x3d81e00ec00800305, 0x3e01ec0ec00c00305, 0x7f03e01dc01e00c00386, 0x7f03e81dc01e00d00386, 0x3f81ec0f000f00405, 0x7f03e81e001e00d00406, 0x7f03f01e001e00e00406, 0x7f03d01e401e00a00486, 0x7f03e01e401e00c00486, 0x3f81ec0f400f00505, 0x7f03e81e801e00d00506, 0x3f81f00f600f00605, 0x22010808002401100806, 0x23010808002601100806, 0x2a010808003401100806, 0x24011008002801200806, 0x28011008003001200806, 0x2e011808003c01300806, 0x2a012008003401400806, 0x2e012008003c01400806, 0x2e014008003c01800806, 0x2c011008403801200886, 0x2d011008403a01200886, 0x25011808402a01300886, 0x2c011808403801300886, 0x29012808403201500886, 0x2d012808403a01500886, 0x2a014808403401900886, 0x2c014808403801900886, 0x2d015008403a01a00886, 0x26012008802c01400906, 0x27012008802e01400906, 0x28013008803001600906, 0x2c013008803801600906, 0x2c013808803801700906, 0x2d013808803a01700906, 0x2d014008803a01800906, 0x2e012808c03c01500986, 0x2c013808c03801700986, 0x2e013808c03c01700986, 0x29013009003201600a06, 0x2e013809003c01700a06, 0x2a014809003401900a06, 0x2e014809003c01900a06, 0x28013009403001600a86, 0x29013009403201600a86, 0x2d014009403a01800a86, 0x2e014009403c01800a86, 0x2e014809403c01900a86, 0x2c014809803801900b06, 0x2f016009c03e01c00b86, 0x2f016809c03e01d00b86, 0x2f017009c03e01e00b86, 0x2f01680a003e01d00c06, 0x2f01700a003e01e00c06, 0x2f01500a403e01a00c86, 0x2f01600a403e01c00c86, 0x2f01700a403e01e00c86, 0x2f01680a803e01d00d06, 0x3201880c002401100806, 0x3301880c002601100806, 0x3a01880c003401100806]
private def coreWords_9 : List Nat := [0x3401900c002801200806, 0x3801900c003001200806, 0x3e01980c003c01300806, 0x3a01a00c003401400806, 0x3e01a00c003c01400806, 0x3e01c00c003c01800806, 0x3c01900c403801200886, 0x3d01900c403a01200886, 0x3501980c402a01300886, 0x3c01980c403801300886, 0x3901a80c403201500886, 0x3d01a80c403a01500886, 0x3a01c80c403401900886, 0x3c01c80c403801900886, 0x3d01d00c403a01a00886, 0x3601a00c802c01400906, 0x3701a00c802e01400906, 0x3801b00c803001600906, 0x3c01b00c803801600906, 0x3c01b80c803801700906, 0x3d01b80c803a01700906, 0x3d01c00c803a01800906, 0x3e01a80cc03c01500986, 0x3c01b80cc03801700986, 0x3e01b80cc03c01700986, 0x3901b00d003201600a06, 0x3e01b80d003c01700a06, 0x3a01c80d003401900a06, 0x3e01c80d003c01900a06, 0x3801b00d403001600a86, 0x3901b00d403201600a86, 0x3d01c00d403a01800a86, 0x3e01c00d403c01800a86, 0x3e01c80d403c01900a86, 0x3c01c80d803801900b06, 0x3f01e80dc03e01d00b86, 0x3f01d00e403e01a00c86, 0x3f01e00e403e01c00c86, 0x42020810002401100806, 0x43020810002601100806, 0x4a020810003401100806, 0x44021010002801200806, 0x4e021810003c01300806, 0x4e022010003c01400806, 0x4e024010003c01800806, 0x4c021010403801200886, 0x4d021010403a01200886, 0x45021810402a01300886, 0x49022810403201500886, 0x4d022810403a01500886, 0x4a024810403401900886, 0x4c024810403801900886, 0x4d025010403a01a00886, 0x46022010802c01400906, 0x47022010802e01400906, 0x48023010803001600906, 0x4c023010803801600906, 0x4c023810803801700906, 0x4d023810803a01700906, 0x4d024010803a01800906, 0x4e022810c03c01500986, 0x4e023810c03c01700986, 0x49023011003201600a06, 0x4e023811003c01700a06, 0x4a024811003401900a06, 0x4e024811003c01900a06, 0x48023011403001600a86, 0x49023011403201600a86, 0x4d024011403a01800a86, 0x4e024811403c01900a86, 0x4c024811803801900b06, 0x4f026011c03e01c00b86, 0x4f026811c03e01d00b86, 0x4f027011c03e01e00b86, 0x4f026812003e01d00c06, 0x4f027012003e01e00c06, 0x4f025012403e01a00c86, 0x4f027012403e01e00c86, 0x4f026812803e01d00d06, 0x52028814002401100806, 0x53028814002601100806, 0x5a028814003401100806, 0x54029014002801200806, 0x58029014003001200806, 0x5a02a014003401400806, 0x5e02a014003c01400806, 0x5e02c014003c01800806, 0x5c029014403801200886, 0x5d029014403a01200886, 0x55029814402a01300886, 0x5c029814403801300886, 0x5902a814403201500886, 0x5d02a814403a01500886, 0x5a02c814403401900886, 0x5c02c814403801900886, 0x5d02d014403a01a00886, 0x5602a014802c01400906, 0x5702a014802e01400906, 0x5802b014803001600906, 0x5c02b014803801600906, 0x5c02b814803801700906, 0x5d02b814803a01700906, 0x5d02c014803a01800906, 0x5e02a814c03c01500986, 0x5802b015403001600a86, 0x5902b015403201600a86, 0x5f02e015c03e01c00b86, 0x5f02e816803e01d00d06, 0x62030818002401100806, 0x63030818002601100806, 0x6a030818003401100806, 0x64031018002801200806, 0x68031018003001200806, 0x6e031818003c01300806, 0x6a032018003401400806, 0x6e032018003c01400806, 0x6e034018003c01800806, 0x6c031018403801200886, 0x6d031018403a01200886, 0x65031818402a01300886]
private def coreWords_10 : List Nat := [0x6c031818403801300886, 0x69032818403201500886, 0x6d032818403a01500886, 0x6a034818403401900886, 0x6c034818403801900886, 0x6d035018403a01a00886, 0x66032018802c01400906, 0x67032018802e01400906, 0x68033018803001600906, 0x6c033018803801600906, 0x6c033818803801700906, 0x6d033818803a01700906, 0x6d034018803a01800906, 0x6e032818c03c01500986, 0x6c033818c03801700986, 0x6e033818c03c01700986, 0x69033019003201600a06, 0x6e033819003c01700a06, 0x6a034819003401900a06, 0x6e034819003c01900a06, 0x68033019403001600a86, 0x69033019403201600a86, 0x6d034019403a01800a86, 0x6e034019403c01800a86, 0x6e034819403c01900a86, 0x6c034819803801900b06, 0x6f036019c03e01c00b86, 0x6f036819c03e01d00b86, 0x6f037019c03e01e00b86, 0x6f03681a003e01d00c06, 0x6f03701a003e01e00c06, 0x6f03501a403e01a00c86, 0x6f03601a403e01c00c86, 0x6f03701a403e01e00c86, 0x6f03681a803e01d00d06, 0x7203881c002401100806, 0x7303881c002601100806, 0x7a03881c003401100806, 0x7403901c002801200806, 0x7803901c003001200806, 0x7e03981c003c01300806, 0x7a03a01c003401400806, 0x7e03a01c003c01400806, 0x7e03c01c003c01800806, 0x7c03901c403801200886, 0x7d03901c403a01200886, 0x7503981c402a01300886, 0x7c03981c403801300886, 0x7903a81c403201500886, 0x7d03a81c403a01500886, 0x7a03c81c403401900886, 0x7c03c81c403801900886, 0x7d03d01c403a01a00886, 0x7603a01c802c01400906, 0x7703a01c802e01400906, 0x7803b01c803001600906, 0x7c03b01c803801600906, 0x7c03b81c803801700906, 0x7d03b81c803a01700906, 0x7d03c01c803a01800906, 0x7e03a81cc03c01500986, 0x7c03b81cc03801700986, 0x7e03b81cc03c01700986, 0x7903b01d003201600a06, 0x7e03b81d003c01700a06, 0x7a03c81d003401900a06, 0x7e03c81d003c01900a06, 0x7803b01d403001600a86, 0x7903b01d403201600a86, 0x7d03c01d403a01800a86, 0x7e03c01d403c01800a86, 0x7e03c81d403c01900a86, 0x7c03c81d803801900b06, 0x7f03e01dc03e01c00b86, 0x7f03e81dc03e01d00b86, 0x7f03f01dc03e01e00b86, 0x7f03e81e003e01d00c06, 0x7f03d01e403e01a00c86, 0x7f03e01e403e01c00c86, 0x7f03e81e803e01d00d06, 0x3201880c004402101006, 0x3301880c004602101006, 0x3a01880c005402101006, 0x3401900c004802201006, 0x3801900c005002201006, 0x3b01980c005602301006, 0x3e01980c005c02301006, 0x3a01a00c005402401006, 0x3e01a00c005c02401006, 0x3b01c00c005602801006, 0x3e01c00c005c02801006, 0x3b01d00c005602a01006, 0x3c01900c405802201086, 0x3d01900c405a02201086, 0x3501980c404a02301086, 0x3c01980c405802301086, 0x3901a80c405202501086, 0x3d01a80c405a02501086, 0x3a01c80c405402901086, 0x3c01c80c405802901086, 0x3d01d00c405a02a01086, 0x3601a00c804c02401106, 0x3701a00c804e02401106, 0x3801b00c805002601106, 0x3c01b00c805802601106, 0x3c01b80c805802701106, 0x3d01b80c805a02701106, 0x3d01c00c805a02801106, 0x3e01a80cc05c02501186, 0x3c01b80cc05802701186, 0x3e01b80cc05c02701186, 0x3c01d80cc05802b01186, 0x3901b00d005202601206, 0x3e01b80d005c02701206, 0x3a01c80d005402901206, 0x3e01c80d005c02901206, 0x3801b00d405002601286, 0x3901b00d405202601286, 0x3d01c00d405a02801286, 0x3e01c00d405c02801286]
private def coreWords_11 : List Nat := [0x3e01c80d405c02901286, 0x3b01c00d805602801306, 0x3c01c80d805802901306, 0x3c01d80d805802b01306, 0x3f01e00dc05e02c01386, 0x3f01e80dc05e02d01386, 0x3f01f00dc05e02e01386, 0x3f01e80e005e02d01406, 0x3f01f00e005e02e01406, 0x3f01d00e405e02a01486, 0x3f01e00e405e02c01486, 0x3f01f00e405e02e01486, 0x3f01e80e805e02d01506, 0x42020810004402101006, 0x4a020810005402101006, 0x44021010004802201006, 0x48021010005002201006, 0x4b021810005602301006, 0x4e021810005c02301006, 0x4a022010005402401006, 0x4b024010005602801006, 0x4e024010005c02801006, 0x4b025010005602a01006, 0x4c021010405802201086, 0x45021810404a02301086, 0x4c021810405802301086, 0x49022810405202501086, 0x4d022810405a02501086, 0x4a024810405402901086, 0x46022010804c02401106, 0x47022010804e02401106, 0x48023010805002601106, 0x4c023010805802601106, 0x4c023810805802701106, 0x4d023810805a02701106, 0x4e022810c05c02501186, 0x4c023810c05802701186, 0x4e023810c05c02701186, 0x4c025810c05802b01186, 0x49023011005202601206, 0x4a024811005402901206, 0x4e024811005c02901206, 0x48023011405002601286, 0x49023011405202601286, 0x4e024011405c02801286, 0x4e024811405c02901286, 0x4b024011805602801306, 0x4f026011c05e02c01386, 0x4f026811c05e02d01386, 0x4f027011c05e02e01386, 0x4f027012005e02e01406, 0x4f025012405e02a01486, 0x4f026012405e02c01486, 0x4f027012405e02e01486, 0x4f026812805e02d01506, 0x52028814004402101006, 0x53028814004602101006, 0x5a028814005402101006, 0x54029014004802201006, 0x58029014005002201006, 0x5b029814005602301006, 0x5e029814005c02301006, 0x5a02a014005402401006, 0x5e02a014005c02401006, 0x5e02c014005c02801006, 0x5c029014405802201086, 0x5d029014405a02201086, 0x55029814404a02301086, 0x5c029814405802301086, 0x5902a814405202501086, 0x5d02a814405a02501086, 0x5a02c814405402901086, 0x5d02d014405a02a01086, 0x5602a014804c02401106, 0x5802b014805002601106, 0x5c02b014805802601106, 0x5d02b814805a02701106, 0x5d02c014805a02801106, 0x5e02a814c05c02501186, 0x5c02b814c05802701186, 0x5902b015005202601206, 0x5e02b815005c02701206, 0x5e02c815005c02901206, 0x5802b015405002601286, 0x5902b015405202601286, 0x5e02c015405c02801286, 0x5e02c815405c02901286, 0x5b02c015805602801306, 0x5c02c815805802901306, 0x5c02d815805802b01306, 0x62030818006403101806, 0x63030818006603101806, 0x6a030818007403101806, 0x64031018006803201806, 0x68031018007003201806, 0x6b031818007603301806, 0x6e031818007c03301806, 0x6a032018007403401806, 0x6e032018007c03401806, 0x6b034018007603801806, 0x6e034018007c03801806, 0x6b035018007603a01806, 0x6c031018407803201886, 0x6d031018407a03201886, 0x65031818406a03301886, 0x6c031818407803301886, 0x69032818407203501886, 0x6d032818407a03501886, 0x6a034818407403901886, 0x6c034818407803901886, 0x6d035018407a03a01886, 0x66032018806c03401906, 0x67032018806e03401906, 0x68033018807003601906, 0x6c033018807803601906, 0x6c033818807803701906, 0x6d033818807a03701906, 0x6d034018807a03801906, 0x6e032818c07c03501986, 0x6c033818c07803701986]
private def coreWords_12 : List Nat := [0x6e033818c07c03701986, 0x6c035818c07803b01986, 0x69033019007203601a06, 0x6e033819007c03701a06, 0x6a034819007403901a06, 0x6e034819007c03901a06, 0x68033019407003601a86, 0x69033019407203601a86, 0x6d034019407a03801a86, 0x6e034019407c03801a86, 0x6e034819407c03901a86, 0x6b034019807603801b06, 0x6c034819807803901b06, 0x6c035819807803b01b06, 0x6f036019c07e03c01b86, 0x6f037019c07e03e01b86, 0x6f03681a007e03d01c06, 0x6f03501a407e03a01c86, 0x6f03701a407e03e01c86, 0x6f03681a807e03d01d06, 0x7203881c006403101806, 0x7303881c006603101806, 0x7a03881c007403101806, 0x7403901c006803201806, 0x7803901c007003201806, 0x7b03981c007603301806, 0x7e03981c007c03301806, 0x7a03a01c007403401806, 0x7e03a01c007c03401806, 0x7b03c01c007603801806, 0x7b03d01c007603a01806, 0x7c03901c407803201886, 0x7d03901c407a03201886, 0x7503981c406a03301886, 0x7c03981c407803301886, 0x7903a81c407203501886, 0x7d03a81c407a03501886, 0x7a03c81c407403901886, 0x7c03c81c407803901886, 0x7d03d01c407a03a01886, 0x7603a01c806c03401906, 0x7703a01c806e03401906, 0x7803b01c807003601906, 0x7c03b01c807803601906, 0x7c03b81c807803701906, 0x7d03b81c807a03701906, 0x7d03c01c807a03801906, 0x7e03a81cc07c03501986, 0x7c03b81cc07803701986, 0x7e03b81cc07c03701986, 0x7c03d81cc07803b01986, 0x7903b01d007203601a06, 0x7e03b81d007c03701a06, 0x7a03c81d007403901a06, 0x7e03c81d007c03901a06, 0x7803b01d407003601a86, 0x7903b01d407203601a86, 0x7d03c01d407a03801a86, 0x7e03c01d407c03801a86, 0x7e03c81d407c03901a86, 0x7b03c01d807603801b06, 0x7c03c81d807803901b06, 0x7c03d81d807803b01b06, 0x52028814008404102006, 0x53028814008604102006, 0x54029014008804202006, 0x5b029814009604302006, 0x5e029814009c04302006, 0x5e02a014009c04402006, 0x5e02c014009c04802006, 0x5d029014409a04202086, 0x5902a814409204502086, 0x5602a014808c04402106, 0x5702a014808e04402106, 0x5802b014809004602106, 0x5c02b014809804602106, 0x5d02b814809a04702106, 0x5e02a814c09c04502186, 0x5e02b814c09c04702186, 0x5e02b815009c04702206, 0x5e02c815009c04902206, 0x5e02c015409c04802286, 0x5e02c815409c04902286, 0x5c02d815809804b02306, 0x5f02f015c09e04e02386, 0x5f02f016009e04e02406, 0x5f02f016409e04e02486, 0x7203881c00c406103006, 0x7303881c00c606103006, 0x7a03881c00d406103006, 0x7403901c00c806203006, 0x7803901c00d006203006, 0x7b03981c00d606303006, 0x7e03981c00dc06303006, 0x7a03a01c00d406403006, 0x7e03a01c00dc06403006, 0x7e03c01c00dc06803006, 0x7b03d01c00d606a03006, 0x7c03901c40d806203086, 0x7d03901c40da06203086, 0x7503981c40ca06303086, 0x7c03981c40d806303086, 0x7903a81c40d206503086, 0x7d03a81c40da06503086, 0x7a03c81c40d406903086, 0x7c03c81c40d806903086, 0x7d03d01c40da06a03086, 0x7603a01c80cc06403106, 0x7703a01c80ce06403106, 0x7803b01c80d006603106, 0x7c03b01c80d806603106, 0x7c03b81c80d806703106, 0x7d03b81c80da06703106, 0x7d03c01c80da06803106, 0x7e03a81cc0dc06503186, 0x7c03b81cc0d806703186, 0x7e03b81cc0dc06703186, 0x7c03d81cc0d806b03186, 0x7903b01d00d206603206, 0x7e03b81d00dc06703206]
private def coreWords_13 : List Nat := [0x7a03c81d00d406903206, 0x7e03c81d00dc06903206, 0x7803b01d40d006603286, 0x7903b01d40d206603286, 0x7e03c01d40dc06803286, 0x7e03c81d40dc06903286, 0x7b03c01d80d606803306, 0x7c03c81d80d806903306, 0x7c03d81d80d806b03306, 0x7f03e01dc0de06c03386, 0x7f03e81e00de06d03406, 0x7f03f01e00de06e03406, 0x7f03d01e40de06a03486, 0x7f03e01e40de06c03486, 0x7f03f01e40de06e03486, 0x7f03e81e80de06d03506, 0x31018008404000100006, 0x32018008804000200006, 0x33018008c04000300006, 0x34018009004000400006, 0x3a01800a804000a00006, 0x1d80c005602000005, 0x3e01800b804000e00006, 0x32018808804200200086, 0x33018808c04200300086, 0x35018809404200500086, 0x3a01880a804200a00086, 0x3c01880b004200c00086, 0x3d01880b404200d00086, 0x36019009804400600106, 0x37019009c04400700106, 0x3d01900b404400d00106, 0x35019809404600500186, 0x37019809c04600700186, 0x1d80cc05602300185, 0x3c01980b004600c00186, 0x3e01980b804600e00186, 0x3601a009804800600206, 0x3701a009c04800700206, 0x3901a00a404800900206, 0x3a01a00a804800a00206, 0x3e01a00b804800e00206, 0x3601a809804a00600286, 0x3801a80a004a00800286, 0x3901a80a404a00900286, 0x3d01a80b404a00d00286, 0x3e01a80b804a00e00286, 0x3801b00a004c00800306, 0x3901b00a404c00900306, 0x1d80d805602600305, 0x3c01b00b004c00c00306, 0x3c01b80b004e00c00386, 0x3d01b80b404e00d00386, 0x3e01b80b804e00e00386, 0x3f01b80bc04e00f00386, 0x1d80e005602800405, 0x3d01c00b405000d00406, 0x3c01c80b005200c00486, 0x3f01c80bc05200f00486, 0x1d80e805602a00505, 0x3d01d00b405400d00506, 0x3f01d00bc05400f00506, 0x1e00ec05802b00605, 0x1f80ec05e02b00785, 0x3f01e80bc05a00f00686, 0x3f01f00bc05c00f00706, 0x25810005602000005, 0x4e02000b804000e00006, 0x4d02080b404200d00086, 0x47021009c04400700106, 0x45021809404600500186, 0x47021809c04600700186, 0x25810c05602300185, 0x4e02180b804600e00186, 0x46022009804800600206, 0x4e02200b804800e00206, 0x46022809804a00600286, 0x4d02280b404a00d00286, 0x4e02280b804a00e00286, 0x25811805602600305, 0x4c02380b004e00c00386, 0x4e02380b804e00e00386, 0x4f02380bc04e00f00386, 0x25812005602800405, 0x4d02400b405000d00406, 0x4e02400b805000e00406, 0x4a02480a805200a00486, 0x4c02480b005200c00486, 0x4e02480b805200e00486, 0x4f02480bc05200f00486, 0x25812805602a00505, 0x4f02500bc05400f00506, 0x26012c05802b00605, 0x27812c05e02b00785, 0x4f02600bc05800f00606, 0x4f02680bc05a00f00686, 0x4f02700bc05c00f00706, 0x51028008404000100006, 0x53028008c04000300006, 0x54028009004000400006, 0x5a02800a804000a00006, 0x2d814005602000005, 0x5e02800b804000e00006, 0x53028808c04200300086, 0x55028809404200500086, 0x5902880a404200900086, 0x5c02880b004200c00086, 0x5d02880b404200d00086, 0x56029009804400600106, 0x57029009c04400700106, 0x5d02900b404400d00106, 0x55029809404600500186, 0x57029809c04600700186, 0x2d814c05602300185, 0x5c02980b004600c00186, 0x5e02980b804600e00186, 0x5602a009804800600206, 0x5702a009c04800700206, 0x5a02a00a804800a00206, 0x5e02a00b804800e00206]
private def coreWords_14 : List Nat := [0x5602a809804a00600286, 0x5902a80a404a00900286, 0x5d02a80b404a00d00286, 0x5e02a80b804a00e00286, 0x5902b00a404c00900306, 0x2d815805602600305, 0x5c02b00b004c00c00306, 0x5c02b80b004e00c00386, 0x5d02b80b404e00d00386, 0x5d02c00b405000d00406, 0x6103000c406000100006, 0x6203000c806000200006, 0x6303000cc06000300006, 0x6403000d006000400006, 0x6a03000e806000a00006, 0x35818007603000005, 0x6e03000f806000e00006, 0x6503080d406200500086, 0x6a03080e806200a00086, 0x6d03080f406200d00086, 0x6403100d006400400106, 0x6603100d806400600106, 0x6703100dc06400700106, 0x6c03100f006400c00106, 0x6d03100f406400d00106, 0x6503180d406600500186, 0x6703180dc06600700186, 0x35818c07603300185, 0x6e03180f806600e00186, 0x6603200d806800600206, 0x6703200dc06800700206, 0x6a03200e806800a00206, 0x6e03200f806800e00206, 0x6603280d806a00600286, 0x6803280e006a00800286, 0x6d03280f406a00d00286, 0x6e03280f806a00e00286, 0x35819807603600305, 0x6c03300f006c00c00306, 0x6c03380f006e00c00386, 0x6d03380f406e00d00386, 0x6f03380fc06e00f00386, 0x3581a007603800405, 0x6c03480f007200c00486, 0x6e03480f807200e00486, 0x6f03480fc07200f00486, 0x3581a807603a00505, 0x6d03500f407400d00506, 0x6f03500fc07400f00506, 0x3601ac07803b00605, 0x3781ac07e03b00785, 0x6f03600fc07800f00606, 0x7103800c406000100006, 0x7203800c806000200006, 0x7303800cc06000300006, 0x7403800d006000400006, 0x7a03800e806000a00006, 0x3d81c007603000005, 0x7203880c806200200086, 0x7303880cc06200300086, 0x7503880d406200500086, 0x7a03880e806200a00086, 0x7d03880f406200d00086, 0x7403900d006400400106, 0x7603900d806400600106, 0x7703900dc06400700106, 0x7803900e006400800106, 0x7c03900f006400c00106, 0x7d03900f406400d00106, 0x7503980d406600500186, 0x7703980dc06600700186, 0x3d81cc07603300185, 0x7c03980f006600c00186, 0x7e03980f806600e00186, 0x7603a00d806800600206, 0x7703a00dc06800700206, 0x7903a00e406800900206, 0x7a03a00e806800a00206, 0x7e03a00f806800e00206, 0x7603a80d806a00600286, 0x7803a80e006a00800286, 0x7903a80e406a00900286, 0x7d03a80f406a00d00286, 0x7e03a80f806a00e00286, 0x7903b00e406c00900306, 0x3d81d807603600305, 0x7c03b00f006c00c00306, 0x7c03b80f006e00c00386, 0x7d03b80f406e00d00386, 0x7e03b80f806e00e00386, 0x3d81e007603800405, 0x7e03c00f807000e00406, 0x7a03c80e807200a00486, 0x7e03c80f807200e00486, 0x3d81e807603a00505, 0x7d03d00f407400d00506, 0x3e01ec07803b00605, 0x51028010408000100006, 0x52028010808000200006, 0x53028010c08000300006, 0x54028011008000400006, 0x2d814009604000005, 0x5e028013808000e00006, 0x53028810c08200300086, 0x59028812408200900086, 0x5c028813008200c00086, 0x5d028813408200d00086, 0x56029011808400600106, 0x5d029013408400d00106, 0x55029811408600500186, 0x2d814c09604300185, 0x5a02a012808800a00206, 0x5602a811808a00600286, 0x5d02a813408a00d00286, 0x5e02a813808a00e00286, 0x5f02b813c08e00f00386, 0x2d816009604800405, 0x5a02c812809200a00486, 0x5e02c813809200e00486, 0x5f02d013c09400f00506]
private def coreWords_15 : List Nat := [0x2e016c09804b00605, 0x2f816c09e04b00785, 0x5f02e013c09800f00606, 0x5f02e813c09a00f00686, 0x5f02f013c09c00f00706, 0x7103801840c000100006, 0x7403801900c000400006, 0x7a03801a80c000a00006, 0x3d81c00d606000005, 0x7e03801b80c000e00006, 0x7203881880c200200086, 0x73038818c0c200300086, 0x7a03881a80c200a00086, 0x7d03881b40c200d00086, 0x7403901900c400400106, 0x7603901980c400600106, 0x77039019c0c400700106, 0x7c03901b00c400c00106, 0x7d03901b40c400d00106, 0x7503981940c600500186, 0x77039819c0c600700186, 0x3d81cc0d606300185, 0x7c03981b00c600c00186, 0x7e03981b80c600e00186, 0x7603a01980c800600206, 0x7703a019c0c800700206, 0x7a03a01a80c800a00206, 0x7e03a01b80c800e00206, 0x7603a81980ca00600286, 0x7803a81a00ca00800286, 0x7d03a81b40ca00d00286, 0x7e03a81b80ca00e00286, 0x7803b01a00cc00800306, 0x3d81d80d606600305, 0x7c03b81b00ce00c00386, 0x7d03b81b40ce00d00386, 0x7f03b81bc0ce00f00386, 0x7e03c01b80d000e00406, 0x7e03c81b80d200e00486, 0x7f03c81bc0d200f00486, 0x3d81e80d606a00505, 0x7d03d01b40d400d00506, 0x7f03d01bc0d400f00506, 0x3e01ec0d806b00605, 0x3f81ec0de06b00785, 0x7f03e01bc0d800f00606, 0x7f03e81bc0da00f00686, 0x7f03f01bc0dc00f00706, 0x31018008404001100806, 0x32018008804001200806, 0x33018008c04001300806, 0x34018009004001400806, 0x3801800a004001800806, 0x3a01800a804001a00806, 0x3e01800b804001e00806, 0x32018808804201200886, 0x33018808c04201300886, 0x35018809404201500886, 0x3901880a404201900886, 0x3a01880a804201a00886, 0x3c01880b004201c00886, 0x3d01880b404201d00886, 0x34019009004401400906, 0x36019009804401600906, 0x37019009c04401700906, 0x3801900a004401800906, 0x3c01900b004401c00906, 0x3d01900b404401d00906, 0x35019809404601500986, 0x37019809c04601700986, 0x3c01980b004601c00986, 0x3e01980b804601e00986, 0x3601a009804801600a06, 0x3701a009c04801700a06, 0x3901a00a404801900a06, 0x3a01a00a804801a00a06, 0x3e01a00b804801e00a06, 0x3601a809804a01600a86, 0x3801a80a004a01800a86, 0x3901a80a404a01900a86, 0x3d01a80b404a01d00a86, 0x3e01a80b804a01e00a86, 0x3901b00a404c01900b06, 0x3c01b00b004c01c00b06, 0x3c01b80b004e01c00b86, 0x3d01b80b404e01d00b86, 0x3e01b80b804e01e00b86, 0x3f01b80bc04e01f00b86, 0x3d01c00b405001d00c06, 0x3e01c80b805201e00c86, 0x3d01d00b405401d00d06, 0x3f01e80bc05a01f00e86, 0x3f01f00bc05c01f00f06, 0x44020009004001400806, 0x4e02000b804001e00806, 0x42020808804201200886, 0x4902080a404201900886, 0x44021009004401400906, 0x46021009804401600906, 0x47021009c04401700906, 0x4c02100b004401c00906, 0x4d02100b404401d00906, 0x47021809c04601700986, 0x4e02180b804601e00986, 0x46022009804801600a06, 0x47022009c04801700a06, 0x4902200a404801900a06, 0x4a02200a804801a00a06, 0x4e02200b804801e00a06, 0x46022809804a01600a86, 0x4902280a404a01900a86, 0x4d02280b404a01d00a86, 0x4e02280b804a01e00a86, 0x4802300a004c01800b06, 0x4c02300b004c01c00b06, 0x4f02380bc04e01f00b86, 0x4f02400bc05001f00c06, 0x4e02480b805201e00c86, 0x4f02480bc05201f00c86, 0x4f02500bc05401f00d06]
private def coreWords_16 : List Nat := [0x4f02600bc05801f00e06, 0x4f02680bc05a01f00e86, 0x4f02700bc05c01f00f06, 0x51028008404001100806, 0x52028008804001200806, 0x53028008c04001300806, 0x54028009004001400806, 0x5a02800a804001a00806, 0x5e02800b804001e00806, 0x52028808804201200886, 0x53028808c04201300886, 0x55028809404201500886, 0x5902880a404201900886, 0x5a02880a804201a00886, 0x5c02880b004201c00886, 0x5d02880b404201d00886, 0x54029009004401400906, 0x56029009804401600906, 0x57029009c04401700906, 0x5c02900b004401c00906, 0x5d02900b404401d00906, 0x55029809404601500986, 0x57029809c04601700986, 0x5602a009804801600a06, 0x5702a009c04801700a06, 0x5902a00a404801900a06, 0x5a02a00a804801a00a06, 0x5e02a00b804801e00a06, 0x5602a809804a01600a86, 0x5902a80a404a01900a86, 0x5d02a80b404a01d00a86, 0x5e02a80b804a01e00a86, 0x5d02d00b405401d00d06, 0x6203000c806001200806, 0x6303000cc06001300806, 0x6403000d006001400806, 0x6803000e006001800806, 0x6a03000e806001a00806, 0x6e03000f806001e00806, 0x6203080c806201200886, 0x6303080cc06201300886, 0x6503080d406201500886, 0x6a03080e806201a00886, 0x6c03080f006201c00886, 0x6d03080f406201d00886, 0x6403100d006401400906, 0x6603100d806401600906, 0x6703100dc06401700906, 0x6803100e006401800906, 0x6c03100f006401c00906, 0x6d03100f406401d00906, 0x6503180d406601500986, 0x6703180dc06601700986, 0x6603200d806801600a06, 0x6703200dc06801700a06, 0x6903200e406801900a06, 0x6a03200e806801a00a06, 0x6e03200f806801e00a06, 0x6603280d806a01600a86, 0x6803280e006a01800a86, 0x6903280e406a01900a86, 0x6d03280f406a01d00a86, 0x6e03280f806a01e00a86, 0x6803300e006c01800b06, 0x6c03300f006c01c00b06, 0x6c03380f006e01c00b86, 0x6d03380f406e01d00b86, 0x6e03380f806e01e00b86, 0x6e03400f807001e00c06, 0x6f03400fc07001f00c06, 0x6a03480e807201a00c86, 0x6f03480fc07201f00c86, 0x6d03500f407401d00d06, 0x6f03600fc07801f00e06, 0x7103800c406001100806, 0x7203800c806001200806, 0x7303800cc06001300806, 0x7403800d006001400806, 0x7a03800e806001a00806, 0x7203880c806201200886, 0x7303880cc06201300886, 0x7503880d406201500886, 0x7903880e406201900886, 0x7a03880e806201a00886, 0x7c03880f006201c00886, 0x7d03880f406201d00886, 0x7403900d006401400906, 0x7603900d806401600906, 0x7703900dc06401700906, 0x7803900e006401800906, 0x7c03900f006401c00906, 0x7d03900f406401d00906, 0x7503980d406601500986, 0x7703980dc06601700986, 0x7c03980f006601c00986, 0x7603a00d806801600a06, 0x7703a00dc06801700a06, 0x7903a00e406801900a06, 0x7a03a00e806801a00a06, 0x7e03a00f806801e00a06, 0x7603a80d806a01600a86, 0x7803a80e006a01800a86, 0x7903a80e406a01900a86, 0x7d03a80f406a01d00a86, 0x7c03b00f006c01c00b06, 0x7c03b80f006e01c00b86, 0x7d03b80f406e01d00b86, 0x7d03c00f407001d00c06, 0x7a03c80e807201a00c86, 0x7c03c80f007201c00c86, 0x7d03d00f407401d00d06, 0x51028010408001100806, 0x52028010808001200806, 0x54028011008001400806, 0x52028810808201200886, 0x53028810c08201300886, 0x55028811408201500886, 0x59028812408201900886, 0x5d028813408201d00886, 0x54029011008401400906]
private def coreWords_17 : List Nat := [0x56029011808401600906, 0x57029011c08401700906, 0x58029012008401800906, 0x5c029013008401c00906, 0x5d029013408401d00906, 0x5702a011c08801700a06, 0x5902a012408801900a06, 0x5a02a012808801a00a06, 0x5e02a013808801e00a06, 0x5602a811808a01600a86, 0x5f02e013c09801f00e06, 0x5f02e813c09a01f00e86, 0x73038018c0c001300806, 0x7403801900c001400806, 0x7a03801a80c001a00806, 0x7e03801b80c001e00806, 0x7203881880c201200886, 0x73038818c0c201300886, 0x7503881940c201500886, 0x7903881a40c201900886, 0x7a03881a80c201a00886, 0x7c03881b00c201c00886, 0x7d03881b40c201d00886, 0x7403901900c401400906, 0x7603901980c401600906, 0x7803901a00c401800906, 0x7c03901b00c401c00906, 0x7d03901b40c401d00906, 0x7503981940c601500986, 0x77039819c0c601700986, 0x7e03981b80c601e00986, 0x7603a01980c801600a06, 0x7703a019c0c801700a06, 0x7a03a01a80c801a00a06, 0x7e03a01b80c801e00a06, 0x7603a81980ca01600a86, 0x7903a81a40ca01900a86, 0x7d03a81b40ca01d00a86, 0x7e03a81b80ca01e00a86, 0x7e03b81b80ce01e00b86, 0x7f03b81bc0ce01f00b86, 0x7a03c81a80d201a00c86, 0x7f03c81bc0d201f00c86, 0x7d03d01b40d401d00d06, 0x7f03d01bc0d401f00d06, 0x7f03e81bc0da01f00e86, 0x7f03f01bc0dc01f00f06, 0x52028010808002201006, 0x5e028013808002e01006, 0x52028810808202201086, 0x53028810c08202301086, 0x55028811408202501086, 0x57029811c08602701186, 0x5e02a013808802e01206, 0x5802a812008a02801286, 0x5902a812408a02901286, 0x5e02a813808a02e01286, 0x7103801840c003101806, 0x7403801900c003401806, 0x7803801a00c003801806, 0x7a03801a80c003a01806, 0x7e03801b80c003e01806, 0x7203881880c203201886, 0x7503881940c203501886, 0x7903881a40c203901886, 0x7a03881a80c203a01886, 0x7403901900c403401906, 0x7603901980c403601906, 0x7c03901b00c403c01906, 0x7d03901b40c403d01906, 0x7503981940c603501986, 0x77039819c0c603701986, 0x7603a01980c803601a06, 0x7703a019c0c803701a06, 0x7903a01a40c803901a06, 0x7a03a01a80c803a01a06, 0x7e03a01b80c803e01a06, 0x7603a81980ca03601a86, 0x7903a81a40ca03901a86, 0x7d03a81b40ca03d01a86, 0x7e03a81b80ca03e01a86, 0x7803b01a00cc03801b06, 0x7903b01a40cc03901b06, 0x7c03b01b00cc03c01b06, 0x7d03b81b40ce03d01b86, 0x7e03b81b80ce03e01b86, 0x7a03c81a80d203a01c86, 0x7c03c81b00d203c01c86, 0x7b03d01ac0d403b01d06, 0x7d03d01b40d403d01d06, 0x14008002000004, 0x14408202100084, 0x14808402200104, 0x14c08602300184, 0x15008802400204, 0x15408a02500284, 0x15808c02600304, 0x15c08e02700384, 0x16809402a00504, 0xb604b01583, 0x17009802c00604, 0x17409a02d00684, 0x17809c02e00704, 0x17c09e02f00784, 0x1c00c003000004, 0x1c40c203100084, 0x1c80c403200104, 0x1cc0c603300184, 0x1d00c803400204, 0x1d40ca03500284, 0x1d80cc03600304, 0x1dc0ce03700384, 0x1e00d003800404, 0x1e80d403a00504, 0xf606b01d83, 0x1f00d803c00604, 0x1f40da03d00684, 0x1f80dc03e00704, 0x1fc0de03f00784, 0x14008002000804]
private def coreWords_18 : List Nat := [0x14408202100884, 0x14808402200904, 0x14c08602300984, 0x15008802400a04, 0x15408a02500a84, 0x15808c02600b04, 0x15c08e02700b84, 0x16409202900c84, 0x16809402a00d04, 0x17009802c00e04, 0x17409a02d00e84, 0x17809c02e00f04, 0x1c00c003000804, 0x1c40c203100884, 0x1c80c403200904, 0x1cc0c603300984, 0x1d00c803400a04, 0x1d40ca03500a84, 0x1d80cc03600b04, 0x1dc0ce03700b84, 0x1e00d003800c04, 0x1e40d203900c84, 0x1e80d403a00d04, 0x1f00d803c00e04, 0x1f40da03d00e84, 0x1f80dc03e00f04, 0x3e01d00c804c02200500180048, 0xbe05d02c814c0a204502181048, 0xfe07d03c81cc0e206503181848, 0x1e00e006803001400900300100040010000b, 0x1e00e006803001400800380100040010000b, 0x1e00e006803001400900400100040010000b, 0x1e00e006803001200800380180040010000b, 0x1e00e0068030014009004001c0040010000b, 0x1e00e006803001400900300140060010000b, 0x1e00e006803001200800380180060020000b, 0x1e00e006803001200800380180080020000b, 0x1e00e006803001200800300140080020008b, 0x1e00e0068030014009004001c00c0050020b, 0x4f82f82, 0x10005f02783, 0xbf04f84003, 0x10104e82f03, 0x20210205e02704, 0x10304d82e83, 0x2060bb04d84104, 0x10504c82e03, 0x20a10605c02604, 0x10704b82d83, 0x6f83f82, 0x13e07f03783, 0xff06f84f83, 0x13f06e83f03, 0x27e14007e03704, 0x27e0fd06e85004, 0x14106d83e83, 0x28214207d03684, 0x2820fb06d85084, 0x14306c83e03, 0x28614407c03604, 0x2860f906c85104, 0x14506b83d83, 0xbf04f85f03, 0x17d04e82f03, 0x2fa0bd04e85f84, 0x17f04d82e83, 0x2f81f82, 0x1fa03f01783, 0x7f02f87e83, 0x1fb02e81f03, 0x3f61fc03e01704, 0x3f607d02e87f04, 0x1fd02d81e83, 0x3fa1fe03d01684, 0x3fa07b02d87f84, 0x1ff02c81e03, 0x3fe20003c01604, 0x3fe07902c88004, 0x20102b81d83, 0x40220203b01584, 0x20302a81d03, 0x2b803f01783, 0x7f02f8ae03, 0x5722ba03e01704, 0x57207d02e8ae84, 0x2bb02d81e83, 0x5762bc03d01684, 0x57607b02d8af04, 0x2bd02c81e03, 0x57a2be03c01604, 0x2bf02b81d83, 0x4f201f00783, 0x4f300e80f03, 0x9e64f401e00704, 0x9e603d00e93d04, 0x4f500d80e83, 0x9ea4f601d00684, 0x9ea03b00d93d84, 0x4f700c80e03, 0x9e401f00783, 0x9e500e80f03, 0x13ca9e601e00704, 0x13ca03d00ea7984, 0x9e700d80e83, 0x13ce9e801d00684, 0x9e900c80e03, 0xf80602, 0xae200f00603, 0xae300e80483, 0x15c6ae400e00484, 0x15c601d009ab904, 0x572806c2, 0xae557300683, 0x15ceae800c00104, 0xae957500383, 0xaeb00a80183, 0x15d6015003abb04, 0x15da013001abb84, 0x15deaf000f00404, 0x15e2af200700304]
private def coreWords_19 : List Nat := [0x15e6af400d00304, 0x15ea015005abd84, 0x15ee00b004abe04, 0x15f2009003abe84, 0x15f6afc00800104, 0x15fa003000abf84, 0x15fe01d000ac004, 0xb0101f80e03, 0xf80482, 0xbe000f00483, 0xbe100e80783, 0x17c2be200f00704, 0xbe300d80203, 0x17c6be400d00204, 0xbe500c80083, 0x17cabe600c00084, 0x17ca019001af984, 0xbe75f400283, 0xbe900a80303, 0x17d2bea00a00304, 0x17d6bec00c00484, 0xbed00880703, 0xf80702, 0xcde00f00703, 0x19bece000e00404, 0xce100d80183, 0x19c2ce200d00184, 0xce300c80483, 0x19c6019009b3904, 0xce567300203, 0xce700a80383, 0x19cece800a00384, 0xce900980783, 0xf80102, 0xddc00f00103, 0xddd00e80083, 0x1bbadde00e00084, 0x1bba01d001b7784, 0xddf00d80383, 0x1bbede000d00384, 0xde100c80403, 0x1bc2de200c00404, 0xde36f200303, 0xde500a80203, 0x1bca015004b7984, 0xde700980003, 0x1bce013000b7a04, 0x1bd2dea00c00404, 0x1bd6dec00d00384, 0xded6f700303, 0x1bde00b003b7c04, 0x1be2015004b7c84, 0x1be600b003b7d04, 0x1beadf600f00104, 0x1bee01d001b7e04, 0x1bf2013000b7e84, 0xdfb01f80903, 0x1bf6dfc01f00904, 0xdfd01e80883, 0xf80082, 0xeda00f00083, 0xedb00e80603, 0x1db6edc00e00604, 0x1db601d00cbb704, 0xedd00d80283, 0x1dbaede00d00284, 0x1dbe019000bb804, 0xee177100503, 0x1dc6ee400d00504, 0x1dca013002bb984, 0x1dce013008bba04, 0x1dd2eea00700184, 0xeeb00680203, 0xf80402, 0xfd800f00403, 0xfd900e80003, 0x1fb2fda00e00004, 0x1fb201d000bf684, 0xfdb00d80303, 0x1fb6fdc00d00304, 0x1fb601b006bf704, 0xfdd00c80783, 0x1fbafde00f00604, 0xfdf7f000683, 0xfe100a80283, 0x1fc2fe200a00284, 0x1fc2015005bf884, 0xfe300980703, 0x1fc6fe400e00484, 0x1fc601d009bf904, 0x1fcafe600800104, 0x1fca011002bf984, 0xfe77f400383, 0x1fd2fea00700304, 0x1fd6fec00500204, 0x1fd600b004bfb04, 0x1fdafee00400184, 0x1fda009003bfb84, 0x1fdeff000a00184, 0x1fde015003bfc04, 0xff100280603, 0x1fe2ff200c00104, 0xff300180483, 0x1fe6013001bfd04, 0x1fea003000bfd84, 0xff701f80c03, 0xf80002, 0x10d600f00003, 0x10d700e80103, 0x21af0d800e00104, 0x21ae01d002c3604, 0x10d900d80503, 0x21b30da00d00504, 0x21b201b00ac3684, 0x10db00c80703, 0x21b70dc00e00604, 0x21b601d00cc3704, 0x10dd86f00183, 0x86f80542, 0x10df87000503]
private def coreWords_20 : List Nat := [0x21c2013008c3884, 0x10e300880083, 0x21c6011001c3904, 0x21cb0e600700204, 0x21cf0e800600284, 0x21d30ea00d00284, 0x21d70ec00600204, 0x21db0ee00700184, 0x21de013002c3c04, 0x10f100180783]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20
private def coreClauses := coreWords.map fun w => (unpackEntry 0 13 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 110764545 0 ps101 [(11, false), (27, true)] 2410 c101_n12_28input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 110764545 0 ps101 [(11, false), (27, true)] 2410 c101_n12_28input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x3e81ec0f407703b01d40e807303809004, 0xfe07d03583007, 0x3e81ec0f407703b01d40e807303909011, 0xd801c2013, 0x7ec1fa0fb03b81740f406402201089014, 0x783f82017, 0x435c03201a00a0010501f, 0x9f04802100a004c022010070bd, 0xfd07c83ac1d00140040000715a, 0xfe07d0060315c, 0xfe07d01803164, 0x38818c1fc0ee07400206173, 0x3e81ec0f407703b01d40e807303809194, 0x1780b004e00c0038530d, 0x1780b404e00d0038530e, 0x1780b804e00e0038530f, 0xbc05602800404310, 0x1780b405000d00405311, 0x1780b805000e00405312, 0x1780a805200a00485313, 0x1780b005200c00485314, 0x1780b805200e00485315, 0xbc05602a00504316, 0x1780b405400d00505317, 0xbc05802b00604318, 0x1f80f006e00c00385343, 0x1f80f406e00d00385344, 0xfc07603800404345, 0x1f80f407000d00405346, 0x1f80e807200a00485347, 0x1f80f007200c00485348, 0xfc07603a00504349, 0x1f80f407400d0050534a, 0xfc07803b0060434b, 0x27813008e00c00385365, 0x27813408e00d00385366, 0x27813808e00e00385367, 0x13c09604800404368, 0x27813409000d00405369, 0x27813809000e0040536a, 0x27812809200a0048536b, 0x27812401800a0048536c, 0x27813809200e0048536d, 0x13c09604a0050436e, 0x27813409400d0050536f, 0x13c09804b00604370, 0x2f81700ae00c00385396, 0x2f81740ae00d00385397, 0x2f81780ae00e00385398, 0x17c0b605800404399, 0x2f81780b000e0040539a, 0x2f81780b200e0048539b, 0x17c0b605a0050439c, 0x2f81740b400d0050539d, 0x17c0b805b0060439e, 0x35c1960ee074039053c4, 0x3781b00ce00c003853c6, 0x3781b40ce00d003853c7, 0x3781b80ce00e003853c8, 0x1bc0d6068004043c9, 0x3781b40d000d004053ca, 0x3781b80d000e004053cb, 0x3781a80d200a004853cc, 0x3781b00d200c004853cd, 0x3781b80d200e004853ce, 0x1bc0d606a005043cf, 0x3781b40d400d005053d0, 0x1bc0d806b006043d1, 0xfe07d006833de, 0x3f81f00ee00c003853fc, 0x3f81f40f8076032053fd, 0x1fc0f6078004043fe, 0x1de0eb07f005043ff, 0x3f81e001c00d00405400, 0xdd07f03e81f00e406d03087401, 0x1d00a804c03401800700187402, 0x1fc0f607a00504403, 0x1f40ee07203701a40ca06400b88404, 0x1fc0f807b00604405, 0x1b60d703d81841f00f607601b084d0, 0x1e40ea01c008002854fa, 0x7e83dc1f407a032018864fc, 0x27c0fe04d0118170090044021010005402600a0048d535, 0x1b60d706f0048458e, 0xd804825a0, 0x1d60e107f006045b8, 0x8e04500a004845c6, 0x2f810c0a403201600a065c7, 0xfa07a03a01b40d406400d075fc, 0x3f818409804a01600a865fe, 0x77008801c1f40ea03500287601, 0x19a0c700d00504610, 0x3d81841b00d206601b06621, 0xfe06a026012808c02c01500988622, 0x10e08500a00484627, 0x1f80dc05e0270038564e, 0x4600700280b005401800800388651, 0x1f80e405e02900485652, 0x1f80e805e02a00505655, 0xfc07602f01584657, 0x1f80f405e02d00685658, 0x1f80f805e02e00705659, 0x27811c05e0270038566a, 0x1fc0d202a0130088566e, 0xfd81f40c605d02181d80d8058028013809801a0080038e670, 0x27812405e02900485671, 0x27812805e02a00505673, 0x13c09602f01584675, 0x27813005e02c00605676, 0x27813405e02d00685677, 0x27813805e02e00705678, 0x57181fc0ca01b0300000669d, 0x21413c09200a004856a1, 0x24c10209e00d003856b6, 0x37819c07e037003856b9, 0xcb064806036bb, 0x3781a407e039004856bd, 0x3781a807e03a005056c0, 0x1bc0d603f01d846c2, 0x3781b007e03c006056c3]
private def patchWords0_1 : List Nat := [0x2f815c09e04700385703, 0x2f816809e04a00505707, 0x17c0b604f02584709, 0x2f817009e04c0060570a, 0x2f817409e04d0068570b, 0x2f817809e04e0070570c, 0x7f03d81b401a00a00406717, 0x1d00383b81c80ce06200407718, 0x3f81dc0de0670038572c, 0x24c13c09400d0050572f, 0xda06700d00504730, 0x3f81e80de06a00505732, 0x1fc0f606f03584734, 0x3f81f00de06c00605735, 0x9504280f005402600a00487736, 0xfe07e00703737, 0x27c0fe06d02600b057a6, 0x1fc0ee065009002857c0, 0x260fe07e03e847c4, 0xbe35f2002037eb, 0x27c0fe06b02500a857ed, 0x1bc0d606800404817, 0xbe04f01783820, 0xd607a02d015009c01a00a00388825, 0x14c08205e00d00385831, 0xe006803001400900300100040010000a833, 0x573805401601800700186834, 0x3f81b41ac0c606001d86839, 0x7e83d41de0d00660328683f, 0x9f83f41ba0db07c03b0684b, 0xc83d81e80e60700000684c, 0xcc1f40e40710088584e, 0x5f029808c09804a024010005802a01300680300140090038f851, 0xe006803001400800380100040010000a85f, 0x7f01f8286e, 0x1fc0da0460210100588a, 0xe006803001400900400100040010000a88d, 0xe006803001200800380180040010000a88e, 0xe0068030014009004001c0040010000a88f, 0xe006803001400900300140060010000a890, 0xe006803001200800380180060020000a891, 0xe006803001200800380180080020000a892, 0xe006803001200800300140080020008a893, 0xe0068030014009004001c00c0050020a894, 0x27900f82895, 0x4f200f82896, 0x27c0fe06902400a058a2, 0x4a824c12209e00c003868a5, 0x1fb0fe01f038b6, 0x571006028cb, 0xaef578004038d3, 0xeb072805038da, 0x5f0004828db, 0xae3572004838dd, 0x5f0807428e6, 0x6c1f00f6073038058f0, 0xbe15f1007038f1, 0x66f007028f2, 0x674804c28f3, 0x1f40ee0fa072038858f4, 0x4f81fc094046015009868f8, 0x9e00d0060028012008003878fa, 0x36c1a60f6073038058fe, 0x6ee001028ff, 0x670806c2901, 0xdf56fb00103908, 0x38807403207e03d00686909, 0x76d0008290a, 0x7ec0040291d, 0x1fb601500780684923, 0x7ee80642924, 0x7502a814c0fc07a00d00407931, 0xfdd7ef00603932, 0x7800dfb801c00d00006936, 0x7d03401800a804802201007938, 0x86b00002939, 0x878800c293a, 0xbc05c02900484952, 0xe8054026ae800d00606953, 0x10d700e80543957, 0x1dc1f40f403a01c80340140090020995a, 0x4f81fc09804a01600a86969, 0x1fc0fc0780340496a, 0x6b83141f80f20750370696b, 0x1ec0ee0fc07903a0596c, 0x1f40f60f807b03b0596d, 0xfc07703a81cc0e006e0318796e, 0x6d83641f80e80700370696f, 0x1ec0d20f807b03985970, 0x560ee07403904971, 0x3741b60f807b03b05972, 0x6b832c1f80ee07403706973, 0x1bc0d60f607a03805974, 0x3d81b41ec0f407703a01cc0e001700a0a975, 0x1ec0e60f607303805976, 0x36c1920f807b03985977, 0xdb03d83e01ec0ec07303807978, 0x3781ac1e80e807001a06979, 0xd83e01ec0e60700018697a, 0x3c81ac1e80e807001a0697b, 0x640160f607a0380597c, 0x560ce0640310497d, 0xfe07503683f01cc0e000d0050897e, 0x32c1820ce00c0038597f, 0x15c0a605e00d00385980, 0x1b60cf06683d81e80e807303808981, 0x3d81b41ec0e607001d86982, 0x1dc0d60ee07403905983, 0x39819c0d401a00800286984, 0x1b60c906f00604985, 0xf607a03981c001800700007986, 0x1900680041f40ee06d03387987, 0x580041f00ee07300186988, 0x2b00a802c0020f407403807989, 0x3f81a41d40e60050018698a, 0x4fc1f60f70690320598b, 0x3a81d80d80180080030698c, 0x9f03f8298d, 0x1780ac01800a0040598e, 0x1ba0db06f0060498f]
private def patchWords0_2 : List Nat := [0x3d41ca01c00500185990, 0x35419e07003601a85991, 0x3ec1f207c03401805992, 0x3f41ea07803601905993, 0x3341820de00d00385994, 0x36c19207603300185995, 0x1d809c1d80e803601a06996, 0x15802c0020e807203806997, 0x940f807203500a85998, 0x3f41f60e600c00185999, 0x4607c03701a0499a, 0xcd06383e81e80e200d0038799b, 0x1ec0d206600c0018599c, 0x571806c0f80660300018699d, 0x2a07c03701980340180070018899e, 0x3ec1f207c0340180599f, 0xe80540f006c032006069a0, 0x941f80ea073009859a1, 0x7f83a41cc02a013008869a2, 0x6d835c19007c03901a069a3, 0x13f0a003f039a4, 0x3e81e412405c02c014807803200c0048a9a5, 0x1d007800039a6, 0x2300980040f8072034018079a7, 0x1b007807039a8, 0x7f03b81940f801c009002879a9, 0xf41f40e4071008859aa, 0x7f03d81840d8012006002879ab, 0x3ec1e60e6003000059ac, 0x7f03e81b41f40ea072038879ad, 0x1ae0c506f004849ae, 0x3300980040d006403000a079af, 0x7e83d41c8078036019069b0, 0x2f8c032011007806859b1, 0x4f817c09802c01500a069b2, 0xd806402607c034018069b3, 0x5e00d0060028012008003879b4, 0x1fa0e307f03900f006c032005089b5, 0x4a0dc069032849b6, 0x3f81f40ca060003000069b7, 0x760dc069032049b8, 0xfd827c0fa06302a811c08602904201d80d806a02c013809804402000f006402c01500680300120080039a9b9, 0x3f81a40d404a023010869ba, 0x36c1ae0c103383e81c8078036019099bb, 0x9f03f81841480a2042020879bc, 0xc607a02d014009c01a008003889bd, 0x3bc1d607603a018059be, 0x57181fc0ca01b009818069bf, 0x1340e806e034018009004001700a099c0, 0x1aa0cd07f007049c1, 0xc602903c01b00d4058027013005802a00c0038c9c2, 0x7883bc1d40d2065030869c3, 0x5e0d2065030849c5]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 13)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x2400e005001800451e8, 0xfe02b003800c0020140090020822b, 0x1c00a00300080a8523f, 0x4f81fc0da06b00600286242, 0x3f817c05600d00180040d806a02e01300280120040018e258, 0xfd817c0ba04501581a00340140090020a286, 0x1f80340140090038528a, 0x12609107603a8024010006002882a5, 0x53026817803801a00a0038735c, 0x7f036817c0ba02b006801c0060010260050b35d, 0x6683781b401a00a00386363, 0x7f015806400205e00d00500240100060028b364, 0xe0050018004439b, 0x468278034014009003863ba, 0x83f8034014009003063bf, 0x9f04302080540260110080745f, 0x9204100e00680320150088746a, 0x27411a09e00d00505476, 0xff03f83b00d806a025011808400c0050020b483, 0x7ec0da05d02c815003401800a00309535, 0x27c0fe06502200905537, 0x1fc0be011006801c0060010260128078032015009803001400900211539, 0x7f827c0be02b02600b06543, 0x2e815c0f406a03101286546, 0xfa077006801c00606c035017009804a02300a8c549, 0x3f81b40a204d00780040d405c027012808c02a00e0068e54e, 0x1fc1d40e60360130090044015009895df, 0x1fc0da00d00180040d4066026012008802a0130090d651, 0x7e03e00703659, 0xcd02f813403401400900387668, 0x13e06902f80a04669, 0x9f03f81a00900440140090766b, 0x7f02f811c01a003036013009402a01300680280120050020f66c, 0x27c11602b0420080566d, 0x3f81b40c40260110080666f, 0x7f031018004c02401100807670, 0x4f81fc04606e02701206674, 0x3b40be04d00e00685697, 0x9f02f80ac09804a01600807698, 0x11c0bc05c00900405699, 0x3f819c0d004c02401106705, 0xfe05f006800c00206c0260128054026012006802801200500210736, 0x17c09a00d003800c00206c00a00489765, 0x1fc0e200d00180040d805e02e0130094048014009003401400900211770, 0x7f02680ac00205e00d00500240100060028b779, 0x238178034014009004067fa, 0x20209d03e81e414808401c009087fb, 0x2702d0140098044018009077ff, 0x2f814408e01400900206818, 0xbe04701581384827, 0x7ec0ba045036013003401800a00309829, 0xfa07b00c0030482b, 0x9f03f81b00980480060020782c, 0x13e07f02f81a008002801100808851, 0x3fc1da02601100805894, 0xfa07b00c003048af, 0xfa05303f01780ac01a00a00408931, 0x7f02f80ac01a00700180040d806a026012808c0140090040f9a5, 0x27c0fe063021008859b2, 0x13e07f035018808c02a013008889b9, 0x13e07f03601a008802c014009089c2, 0x9e02f0068030014009004079c4, 0x3f81b40d404a023010869c6, 0x17409a05e00d005059c7, 0x2f811c09802c014009069c8, 0x53015803400204c024011079c9, 0x8082740fa07b02d006869ca, 0x27c0be049015008859cb, 0x4605c027012049cc, 0x1bc0c606c008003059cd, 0x2fc14e02b050008059ce, 0x7f0330188054026011008079cf, 0x9f03f8184056046013008079d0, 0x27c0fe06803000a004c024011008099d1, 0x13e07f006801c09804a02300a889d2, 0x27c0fe061020008059d3, 0x4f81fc084040011008069d4, 0x27c0fe06d026003059d5, 0x13c08604c008003059d6, 0x3f81ac0d0028012008069d7, 0x2e82780bc05602601100340140090038a9d8, 0xd806a031017009404601d00c805402200c0030c9d9, 0x248158098018008003069da, 0x7303501880b404a023010879db, 0x17009404801e00c805c02a014008099dc, 0x1f40da07e00d005059dd, 0x13e07f03680a804c022006002889de, 0x1f40d806201d00d004802200c003099df, 0x17c096028012008059e0, 0x27c0fe067023009859e1, 0x64817c0ae051024804069e2, 0x3f81ac0c0048022010069e3, 0x12609103601a8024010006002889e4, 0x24c13c09000d004059e5, 0x1fc01c00d006049e6, 0x5a00d003800c002046021010089e7, 0x7ec0da05d0238128034014008002899e8, 0x27c0fe06b025002859e9, 0x4f81fc09804a006002869ea, 0x25c12609e00d003859eb, 0x5702580ac39ec, 0x3f8034014009004059ed, 0x3781b8012008003859ee, 0x7d03b81ac0d804c024011079ef, 0xba04502f005049f0, 0x1780b8012008003859f1, 0x3e81dc0d607e00d003869f2, 0xfe06d033017809404601500980240100060028c9f3, 0x3fa07e03d006849f4, 0x13e07f036803400e003000813089f5, 0xbc0580260068030012007003089f6, 0x3f81ac0d804c024011069f7, 0x2e815c09605e00d003869f8, 0x4d02f0068028012008003879f9, 0x4f81fc08c042013008869fb, 0x7ec0da0470250068028012008002899fc, 0x1fe0eb03a01b80d0014007002089fd, 0x17c08e027028013009402c015009099fe, 0x1fc01a00700180040d805e02601280540140090020d9ff, 0x3fc0fe05f025811c0d804c01500989a00]
private def patchWords1_1 : List Nat := [0x1fc0d804c025012008c04401500989a01, 0x7f81fc0be02500c803400600103601300940460150098ea02, 0x7f839c1c806c03401906a03, 0x7f81fc0be00d00180041c806c03501300940460150098ea04, 0xff07403900d806803201807a05, 0x3f81b40a206a032017009c04a02300b805002400e0028ea06, 0x3fc17e0a503f809002801200800389a07, 0x7f03680b401a00300080987a08, 0x1fc0da00d003800c00206a02e013009404600a0048da09, 0x71035018806402a01300887a0a, 0x62817c0a604500a00486a0b, 0x1fb03681740d404a00d00287a0c, 0x3f81b401a00700180040bc04c00a0048aa0d, 0x1fe07102a811c1d806c03501a00cc02a013008803801400700210a0e, 0x7f019004801a00a00486a0f, 0x1a00307f01b005401a00a00488a10, 0x7f81fc0be00d004801c00600103601300940460150090ea11, 0x2fc0fe00d00181b00bc04c025011808802a0130040da12, 0x27412e03a01200885a13, 0x3881bc0d001400900206a14, 0x1fe05f02583b00d804000600288a15, 0xfd81940ba04503b00506a16, 0xff071038004c02401100807a17, 0x3fc1ce02b07200b05a18, 0x1bc0e806801a00a004001400900209a19, 0x7903481840d401a00800287a1a, 0xbe045062019004801a00a00488a1b, 0x7ec0ca05d02280505a1c, 0x8504f006802801200800387a1d, 0x7f83b41d406a03301886a1e, 0x11801c00a06c03401900bc05c0270118aa1f, 0xf507683941d001c00700207a20, 0xff03f83b00d806a025011808402e01400900240100060028fa22, 0x3f81b00bc04c02501180540260060028aa23, 0x8b04f006803001400900387a24, 0x9e04b02f00504a25, 0x7f03581240bc04c02501180540100060028ba27, 0x1f40a206e03501980bc05a027012808c01a00a0028da28, 0xde06b03f00504a2a, 0xd606503f00504a2b, 0x3fc1ce07d02a811c0d806800a00209a2c, 0x9604502f00504a2d, 0x3e81dc0d403a01500886a2e, 0x8c0b804e02300985a2f, 0x3981bc0d606c00800306a30, 0x4e812c13c05e02b013808c01a00a0040aa31, 0x27c0fe007002819008c04402100889a32, 0x6c035012808c02a01300680240100060028ba33, 0xfe06c02f012808c02a01300680240100060028ca34, 0x9f03f81b00d404c02401100540260110080ba35, 0x7f03e809c01e00103d01b80d806a03401900bc05c02b010005402801200713a36, 0xbe047015803400204c02201008a38, 0xd606902981440fc05e00d00508a39, 0xfd81b40be05103501980c404a023007003400e0050020ea3a, 0x7f03680b401a00700180047a3b, 0x9f03f816c04606e02700987a3c, 0x340060fe03600a804801a00a00489a3d, 0x3f811401a007035017809804a01500980400140090038ea3e, 0x1fe0bf05501b009804a01600a80340140090038ca3f, 0x9f03f81b009804801600a07a40, 0x3e81cc0de02300181b00d405802b013005802a00d0028ea41, 0x9f03f81b009804401600907a42, 0x3fc1d606303b01b00d005802b01400980140070020da43, 0x13e07f02d81b809c04602100988a44, 0x2b006800409804802201007a45, 0x2f812c05600d00081306a46, 0x7103601900b004c02401107a47, 0x1fc0da05f006801c00600103501300940440140090da48, 0x7303882780a004c02500680300140090038ba49, 0x15d81e80d404a00d00286a4a, 0x15d81f40f205400d00506a4b, 0x3201102c014009804401600908a4c, 0x4281cc0ca09e00a00486a4d, 0x15803400205c02601200880120070020aa4e, 0x11207103482300ac05002601288a4f, 0x17400209e03601a80bc04c02501100340140090038da50, 0x9e02f01700b405600e00687a51, 0x1fc08e00d00081b00bc05c026011004801a0090038da52]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 13)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x1fc05600d00180045003, 0xd80042006, 0x7f02f800c00204a01000287014, 0x11608504f005040cd, 0x7f02f800c00206c035013008c0220100028b16d, 0x7f02f80ac0060010100028717c, 0xfa06103601a009c04c024011006803201700a0c1ec, 0x3f80ac01a007001800461f3, 0x3f80ac01a00300081306252, 0x7f015801c00600101000707258, 0x2a813408c01c00700186286, 0x4d016803400600102300187287, 0xec07201e00e006c03401907356, 0x9e04d016803400600102a01188357, 0x5f80ac1480a001100806358, 0x3fc1da0e607101e00d806401a008804001c0070018d359, 0x17e07f05501a80940460050018835b, 0xfa05d07f01a809401c00d0028835d, 0x1fe05f02381040cc06001300808364, 0x2580ac01600101000406388, 0x3f80ac02200700180046394, 0x2d02e01500900400140080739a, 0x5d02f006803001400800387460, 0x5b02981140ec06603001187462, 0x3f81b40d603401400806535, 0x7f817c08a06c03401900540260110080a539, 0x7f40fa05f02e812c05a02300181b00d4066031013005002000d00291540, 0x5a027009802400e05402901208549, 0xfe07d03281780b804401200708554, 0x3f80ac01a00300080806561, 0x17e07f015805400e06c033017009c048023008002401000600290580, 0x4e00707603a00d806801600308643, 0x3f817c00600103601a808c0260100028a651, 0x1fe05f02681240d806801600a0865d, 0xfe06d01680340060010330018866c, 0x7f03b81a40bc05602400a0766d, 0xfa07904f01780b805800e00608698, 0xa40b404a02100a85736, 0x3f81b40d602701400806765, 0x17e0ab0158080476f, 0x5f81fc0fa06501582a00c40340110080a770, 0xb604707f01e00ec06600e00688779, 0x11c08a05e02600c805802800d0050977a, 0x6f03601a802401000600287796, 0x26817809c01c00d003867f0, 0x5f01782820, 0x3f81b40e805e02e00b003801a00a0038a82e, 0x8e02b010806402a001026012805801c00d0018c82f, 0x17e07f05501a809804a00600288849, 0x9a02d00a803400600101000188851, 0x1a80b40f80660300080685a, 0x1fc0d805e02b0130088024006001098ae, 0x730320188074024011008078b0, 0xfe06502f017008802400e005088b1, 0x27012807438d4, 0x2b03d01900c405c027012079a5, 0x3fc0be04b03601a80cc06201600a899dc, 0x3f81c40d2058023010869e8, 0x3f81b40bc05c02600b003801a0070018a9f5, 0x1ea0eb02a81441d8010006001089f9, 0x1fe02b00580041c80e0011008089fa, 0x7f00882a80d405e025007003400c0050018b9fc, 0xbe053022819004801a00a00488a06, 0x7f03680b401a00300081d07a08, 0x32418e0de03b019807c03a01800189a09, 0x1fd03e81dc0d604e00d00387a10, 0x4f02580340ec07403301187a11, 0xbf03f80ac02a00703401500900460200080ba21, 0x3781a001c00d00405a22, 0x5d04f01a80c405e02601280340140090038ba26, 0x3fc0fe05f01580040d806a034017009804a023011004401c00700191a29, 0xfa07b04f01780b805a00e00688a37, 0xce06c03501a00c805a025010805802a00d0028ca3a, 0x1740b205e00d00505a45, 0x7d01581a00a804802200d07a48, 0x8e01107f01d80e8068033012003801a0040018ca4e, 0xec0b805202400a05a52, 0xff02f811c08202b03501980400140050018ba53, 0x1fc0ce04c02401105a54, 0x3a81b40cc01c00700186a55, 0x3fc17e07f03280ac01600103400d004402000e0018da56, 0x16409603401400805a57, 0x3fa073034818400606a033016009c04600d0028ca58, 0xfe06a02f01700b404a021010004001c00d0028ca59, 0x2e011808404001300806a5a, 0x24811c09401a00800286a5b, 0x5a00d001815008c04202000808a5c, 0x35016807408c04202000807a5d, 0x2d01180743a5e, 0x7b035019803801800500187a5f, 0xfe06b01580804a60, 0x1740bc05600c00505a61, 0x47015817809c04400d00387a63, 0x6f01c80640f406a03200e804802200d0028ba64, 0x1fc0ce02b03400b05a65, 0x7f03a018006802801100807a66, 0x5a00d00180040a804602101008a67, 0x1fc0ce02b01600805a68, 0x9604902380540bc05c02b00708a69, 0x9ee03d00e80644a6a, 0xfb07601d80d806800600207a6b, 0x13a07d03d81940c603a01200888a6c, 0x52027006800c0b804e02401188a6d, 0x3f80ac0d006401600806a6e, 0xfe06902f01680ac04801400688a6f, 0x13a07d03a827807402401100508a71, 0xfa07b03a818c13c05c01d00d004802200e0050ca72, 0x14809c0f806a03401980b804800e0028aa73, 0x7f817c09206801400680300140080038aa74, 0xa604f02f00404a75, 0x7f027811c08202b035017009404802200e804401c0080028fa76, 0x1a80cc05a025007003401800500189a77, 0x1fc0d204a02301085a78, 0xba07803b01d00d805602600508a79, 0x3fc0be04103401980c002801300809a7a, 0x8400209e02f01580a403e00d00389a7b, 0x9604902380540bc05a02b00688a7d, 0xfe04f02682a80d806a02f012808c02e014009004001000600290a7e, 0x17607b05501a80a404a00900288a7f, 0x5202702e013809004600e00388a80]
private def patchWords2_1 : List Nat := [0x35015805400e05802701187a81, 0x7f83a41c406a03301886a83, 0x2a811c09801000600106a86, 0x2f013803801a00c00386a87, 0x3481d80d801800800306a8a, 0x5a82b01500a401700a00480100060010aa8b, 0xff02f83900f806c03401900c005c0120080ba8d, 0x17c09204a02300e805402200c00189a8e]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 13)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x7f03582007, 0x7d83f82024, 0xff00c83c81d80e406e03481940c803d01b80d806a0320000f159, 0x7f0060215c, 0x7e03e01e8315d, 0xf3077806c1f80de0670330716a, 0x7a83c40dc0660070018616b, 0x3f817c0060010100028616d, 0x7d83cc066027010804c616e, 0x758394216f, 0xf40f406403100905173, 0x3fc1d206a03301885174, 0x7d83cc1c406603101806176, 0x7f00180040940480100028717c, 0x6b833418601900181b80cc01a0030000a1ac, 0x3f800c00204a010002861ec, 0x3f81b409200300081a80bc04c0250028a1f9, 0x3d01b80c806201d00906252, 0x13c05e02e015807402401100708258, 0x6d835c09e0150088170627f, 0x6b815c09e01500881706281, 0xcc1b40ce06200905282, 0x1b40ce06403100b805202501088283, 0x6b831419c01c007001862ba, 0xf707782dc17c01c00d003872d6, 0xe805403401800700186354, 0x2dc1540a601d00a804401c00500189357, 0x8b02482780bc04e00d0038735d, 0x940b805202400a05382, 0x3fc1ee0e500482f803401800a00389398, 0xd607e02b00b805002400e0060839f, 0x1b60d706280540220ea060015883a0, 0x3f81bc0d6039012008063ab, 0xfe06d00a80440020ea06e03601a40ca06403080ec068032018103ae, 0x1a40ca06101f80ac03a012007083b2, 0x3d81e41b80ce06401b863bf, 0x7f006823de, 0xfd0790388030014009000873e3, 0xfe069003800c1d80cc03600a883e4, 0x35c19606e034019053fc, 0x5606e034019043fe, 0x1fc0d604802201005400, 0x66837819c01c00d00386405, 0x7f03680b401a00300081987482, 0xa803c1d80ea03601a86486, 0x2781340cc0620300118648b, 0x6403101840c0012008064a4, 0x1ec0f20dc064030054a8, 0xff07483a81a40ca06101d80cc03a0120018b4aa, 0x6e03481940c201900a864b8, 0x3d06a03481980c801900a074c0, 0x1fe05f025810c0d4062015008884d0, 0x7e03c01c80e0018008064db, 0x7906e03501900c0034018074f9, 0xe806c24fb, 0xd106781780b801c008003874fd, 0x7f01f80f405a01d076033074fe, 0x4d825c11609e00e00386535, 0xff07283701ac0c600e00187540, 0xfe06d03401900b804e0240080854e, 0x2fc15602801200805550, 0xf41b40c406100905561, 0x12e08b04f00e804802200e00388580, 0x3fc1da0c606103005581, 0x1960fc07403801bc0dc06b00608588, 0x1fc0da02601100805591, 0x35c1860de00e0038559b, 0x8c19c0c8062009055b0, 0xfe07d03d80540a404c024006085b3, 0x1fe05f025811c0d4066015009885b8, 0x1fc0ce02c014009055fb, 0x1d00a80903609, 0x7f83ec1d20760330018661f, 0xfb079806c3623, 0xfe06507b03980d401c00500188624, 0x1ba01507d03a81bc07a03500688625, 0x7e83d40fe07503581b06626, 0x3f41f607603600305647, 0x2fc0fe06c02e015009004001400809651, 0x6402a00700e0000566c, 0x1fc0d60e807203805691, 0x1fc0d60c80620300569d, 0x3881bc1a40ca06101a8669e, 0x1fe07f02f812c1d806c01600a886a2, 0x6683b00d802c01500680300140090038a6cc, 0x5f81b009804a01600a80340140090038a6d1, 0x1bc0d60ec0360190024010006001096e4, 0x1fe0fd03f81f402a0da06a03381940c406101e8034018007001906f0, 0x1dc0de0d2065030856f3, 0x1fe0e40640310184028012008886fa, 0x1fc0ce0cc0640310570d, 0x3dc1ca0ea00900285717, 0x4a0fc07903a8472c, 0x2f816c01800a00405734, 0x1d00c804c01a01a00a00007735, 0x940b805202500a8573c, 0x1f60f300300004765, 0x7803b01d40d406703200d00140070020a772, 0xddd6ef00083776, 0xe806402200d00080386779, 0x23006800c1580a80520090777c, 0xbf04f812805002401000287782, 0x5e0f207503884784, 0x1f809c1d80e807200906785, 0x3a09e04d0238479f, 0xa604f008000047a2, 0x3fc1b60ea06503080d806a033018897a3, 0x278158080014008000067bb, 0x2bb0fe81f40ba051027815809801a00a0008b7be, 0x3e81ec0f005802b013067ec, 0x15d81ec0b604115f01e06806, 0x17c0ae07803701b00c806002d01600a404c0250108d811, 0x7d03d80040d404c0250030781b, 0x7f03e81ec00600103501680a404c0250108b822, 0x1fb03f81d40ca06602501187824, 0x1ba0c506f00504826, 0xfd81ac0c604502f012808c01c0050018a835, 0x2681040bc01c00d00386838, 0x3181f80f401a00800386839, 0xfe07303580ac0060010360040883f]
private def patchWords3_1 : List Nat := [0xfe06b02f812c4849, 0xd703f81f40e204f00a80441b40d20300158b84a, 0xed07803a803801a00800287876, 0x3300980041c80e003201807889, 0x13f06e850038a6, 0x5903f01780b8056020009004001c00d0038b8a8, 0x1f80e001c00d004058ab, 0x6f836419604b02b006068ac, 0x3fc1d60c8062030058ad, 0x1ea055025811c0d4066015009888bf, 0xfa07a03a81c80e200d000878c0, 0x35c19a0c5060800458c7, 0x1e60e1019839048c9, 0x4f300e93d038ce, 0x75839428da, 0x19a0c106e003848de, 0x6903381f038df, 0x1ae07f03e81c40ca01506d03200c00180070018c8e1, 0x3f01780b405600e006868e3, 0xce000e004038f2, 0x4a07c03901a84900, 0xa803c1f80f007500706908, 0x1d008800c1d80e803601a07916, 0x3c81ac0d001400400006917, 0x107e03b81d40e600e00187918, 0x3441920f807303885919, 0x7681ac03200107403900d00640170090a91a, 0x1f40ea07101b80d00640170090891b, 0x520fa0750388491c, 0x7f83a41f80ea0150098691e, 0x7f83a41d400a0030008691f, 0xec05a0fc07303805920, 0x9ee03b00d80644921, 0x36c19a03c01300805922, 0x3fc1da0df06d83345927, 0x6300c805401a07e03d00687929, 0x3f81b41cc0e20700188692a, 0x1500680140f806a0330070792b, 0x1f80f207503880dc06803200a0892c, 0x360f60730380492d, 0xe307f0320392e, 0x66806c0320f40740320692f, 0x19a01b06e03384930, 0xe107503881b40d20650308796a, 0x3b81bc1a40ca06101c86974, 0x3e81dc1b40c406101e86975, 0x6b07c03d81cc0e003b0198797b, 0x1d60db06781fc02a0dc0690328190076037019005c01800700190981, 0xa41d40e20650308598d, 0x5207a03501884998, 0x540220f807b039859b3, 0xa801c1b40d0062004069bd, 0x9f03f81a8094042015008879d1, 0x707c03d81cc0da06a01e80ec07403801b0b9d9, 0x33418e0c100d003859e3, 0x23803c00600102f017069e6, 0xba04d014812849e7, 0x3e81ec02a076033006069ed, 0x1b00d603c01d80d806600d005089f3, 0x1f40d206303f004059f5, 0xc80541b40d0065004069fc, 0xfd81f00cc060023010069fe, 0xd606903f006049ff, 0x7402a01800700185a02, 0x7e03d01d809c01c00c00387a08, 0x64837019c01c00700186a0d, 0x5f82ac14402401100806a0e, 0xfe07c02e012809001c00500208a0f, 0x3f81a41b40ca06101e86a12, 0x64831c09e015008836819c0ca06203080b80520250120ea21, 0xa83681940c6062030803800e0030008aa23, 0x2b0da06d033818801c00700108a28, 0x7f836c0fe0ea06903281900c203901a8aa29, 0x1be0c305f827c14c08600300088a33, 0x53028003800600100006a34, 0xfa06502281980c005602000188a35, 0x6d812c02a00b06e034819c0c8062015803000e0030008ea36, 0x1be05f02580a84a3a, 0xfe06706503201880c001200108a3d, 0xba05701481284a3e, 0x5f827c0fe0c406102901080640120088aa3f, 0x3fc0be04706300185a41, 0x36c19e04f00a83a81b80d206603281900c2035015808001800700191a43, 0x3ec1da03c01300805a4e, 0x1fe0eb06603201880c201200888a50, 0x1fc05606e03200e805c02400c00189a58, 0x3fc1d40e806603281900c203601a09a59, 0x6b81f40e201506d03200ec07403301900c00180070018ea62, 0xeb06d81fc0fa06f00a80441a40ca06403080ec06401d0090fa68, 0xc40220e806401a05a6d, 0xcf02783701a40ca06101f00e006a03301700ac01c0070018fa70, 0x2e014008804001800806a73, 0xfe01107703a01c80c803d01c00d403a0170090ca7c, 0x1fc0e206706903200e801c00700189a7e, 0xcf06903200e807203601a07a7f, 0x1fa0fb03e81ec4a82, 0x6b81f40ee015008836819c0c80330190aa83, 0x35c0e206f06903280d806a00e00389a84, 0x3e81d40e201800700186a85, 0x1b80d206503080f406e03200a88a88, 0x1ae07f03e80541b40d206503080dc06803301900c001800700190a89, 0x2b00a802c00207403401807a8c, 0x5400a07403901b80d006401700a09a90, 0x541b40ca06101e00e807203701a00c802e00c0038da91]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 13)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x7e80f42004, 0x3f81ac07a07c03100706011, 0xfc07401f00e406e034018070b8, 0x7b81fc0d603d00e80041c40760310018a0c1, 0xa501e82f81780b604e017070c3, 0x2f407a0ba05100d050c4, 0x1f40f605802b013050c5, 0x5d02b80f430c6, 0xf703f81ac07a07c031002070cb, 0x17c0ba03d032010850f2, 0x1e82e014803801700b060fa, 0x17a0b701e82904100, 0x7a02100983c81dc0ec07503a01c807c03b01d00d0066032018006401800a00394101, 0x2fc0fe07d03181780b804201100709103, 0x1f407a06403100e05104, 0x1780841e40ec07500c8610a, 0xca03d00683d80fc07a01a00708113, 0xf403a01907c03981c40ac05402909116, 0x3400e09c04902200bc05600e0060911a, 0x7903b01d40e801900b06159, 0x1720a505f02f013c09c02e01008194, 0xe502f811431b2, 0x7f033817c08a0e4062013071e7, 0x1b00a802c31f8, 0x740320110068050524b, 0xd700a8044327f, 0x67813c05a0de06e016808803a0180090a281, 0x2e815c0b401a0020008628c, 0x3fa07d02e816c428d, 0x3881440fc07a03a01700a401c00d0038a290, 0x19a0bf03880f405a00d003833814406a03300a8c292, 0x3fc0be0e807201f00cc05c02501189294, 0xd80540f806a03300706296, 0xdd01e83080e806403100d07298, 0x3f81b40d203f01300886299, 0x7b07c03981c40e00330188729a, 0x14a08302d82f81780a204f027012405c0210100c29c, 0xff07d83b411a05e02d006872a0, 0xe40320ea06501a852a2, 0x7e83ec0be01503e01a80cc05c00e0018a2ab, 0x3b00d802c0150068030014009003892b2, 0xfe06b01c80ac42b8, 0x1fe0f703f81ec0ee06b01e81f082bc, 0x7b83941d803201600a862c4, 0xff02f812c1d806c006002872c9, 0x7f838c0fe06707201a062cd, 0xf406602707d039052d4, 0x3f81dc0d203d03500a862d7, 0xa80341f00ee07201f00d406600e0060a2db, 0xbf05d82841440320150088734c, 0x7f03580b40dc0640140090734d, 0x741f00f60760060534e, 0xe40320e806401a05351, 0x3fc1f60e901680340ec06601500889353, 0x35c19203d06500a8535e, 0x1d00880243379, 0xdd06b80f43381, 0x2f41760b800c00305395, 0x1740fc05600e0060539f, 0xdb06b833818807a035018873a0, 0x7f82fc15607f06500a863a7, 0x3c019803000e003000863a8, 0x7f839c0d0064014009063a9, 0xfd81f00cc04600e001863ac, 0x6d835c0fe06702f01680ac04601d0018a3ae, 0x7f837c17e0a303f800863b2, 0x7202901080640f8068030007083c2, 0xf703f81ac07a07c031000873e3, 0xfe07b03d03403, 0x3f818c0c804c0240110645e, 0x1e82a814403201500986465, 0x7b83cc1c607f01e804c0f807603a01a00c801a00a0038e466, 0x4f822410402a01300886467, 0x2f817801800a0040546f, 0x1fc05e02107603a80e406a01500889473, 0x7f031807402200307603a0747e, 0x3fc1c607f033839054a3, 0x2bb07481f40be02500283900d806803201580a804c0130068f4a5, 0x15c08605e00e003854a8, 0x1fe0e703f83a01c80e0034019084a9, 0xac1b40ce06200e854aa, 0x7f83ac0d0064014009064ac, 0x7d03b83481940c201d009074c7, 0x1b60d703f819c19c01c007001884c9, 0xbf01e80bc05a0a201500987559, 0x7a0da06203084561, 0xc206001d00cc06403101807582, 0x7f03483681940c200c00187583, 0xfa07b03f00604584, 0x1a20cf02781d80e006c0300158858c, 0x15c1b40ce06403100bc05c00e0038958f, 0xae04f06d03381900c402e0108859d, 0x27a83f825f7, 0x7f838c1c806c03401906602, 0x3fc1be05f0238018560a, 0x7e83a40fa02d01183a81c80e203c01b00c80560260068e611, 0x7f03b81ac19c0c806201a07651, 0x66837019c01c0070018665f, 0x1ae0cf053015809c0460070018869b, 0x7f817c09200706401a00b804a01e00a8a6a0, 0x3f81ec0ca05d0158054016076034019805001c00c0018e6a7, 0x37c0be049034019056bc, 0x1be05f026801c0d804a015008886f0, 0x37c0be0450320090571a, 0x1be07f033817c471e, 0x3ec1d20e600c0018572a, 0x4d016809401a04a024011808404001e0018b760, 0x17c07e03d07603a808804201c00a09767, 0x2f816c09202907603a008402200c0030a769, 0xe803c277a, 0x36c18e07f033831057a3, 0x1fe0fb07680641d40e600e001887b7, 0x9ee02100c800447c6, 0xff07d83b409a05000d00407819, 0x5401a0fc07703985823, 0xfe81e80d404a01d00a86836, 0x3fc05a02300683a819006800500189a83, 0x7607c03901a04a8f, 0xd706181fc0ce0c400e00387a92, 0x68832419c01800700186a97]
private def patchWords4_1 : List Nat := [0xcf06803100e006c03201807a98, 0x1f40ee0da06203085a99, 0x4f03901c00d806a02601287a9a, 0x1b40ca06101b80d006401700908a9d, 0x4f03b01d00e006002b01007a9e, 0x520da06503084a9f, 0x4f03b01c00d806002b01407aa0]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 13)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x3580f42011, 0x2b80f42092, 0x7d03b80f43095, 0x3fc1ce06c03401905096, 0x1e81f020b8, 0x7a03900e803440c1, 0x3d02f006030c6, 0x2f87e820cb, 0x18e0c500a004840cd, 0x3781a801a00a004850d3, 0xc701e81783100, 0x2d815c0f807203401706101, 0x3201100780704113, 0x3d01a81783129, 0x18e0c506601c80d806800e00408133, 0xc80541f80e600e00006146, 0x7f01802164, 0x3d07d039014406602f00a8716a, 0x3f819c0980440160090616e, 0xfb06580f41d80ea07202880cc05e0030000b1ac, 0x1ec0e607100a81f0034018007001891af, 0x3f81b41d40e607101a861b4, 0x2b81441ec0e607001f80e806e00d0038a1e0, 0x31c0fe06706a01a8038014008002891ea, 0x671806402a01c008002061f0, 0x3201503601a00c801c0080020822b, 0x3a0110068050424b, 0x1f20e901e83904254, 0x3f819c07a0e403401886255, 0x7d03d81940c603d02e0070725c, 0x18e0d403d01d00d001a00a0020826e, 0x5f828c14802c0140090627c, 0x435c0e606501e80b401a00704f0178927e, 0x63834003801000600106283, 0x320ec07503a00d806a03400308292, 0x3d01c808403201107403807298, 0x7a0e405101980bc02a0130000829a, 0x5402600f00e004052ac, 0x5f827c0fe06503180f462ae, 0x1fe0e702c8144030010006001082b1, 0x3fc1ce0cc064031052b7, 0x1903b01d00cc06000e000072bb, 0x29004801c1d40e6035019872bc, 0x7d83e407a0a405100e062bf, 0x3dc07a02f075038852c4, 0x38819c0d0014009002062d7, 0xc80440bc05c02700706347, 0x3dc07a0fa07200b8535e, 0xfe06d01e80d04385, 0x2f03801b00c806001800907398, 0x19c0be04301e818853bf, 0xcf00a803c1bc0dc00e00687401, 0x1fc0f606900c00185465, 0x7f83dc1d203d07500a86466, 0x3f81ac0dc06c0140090646d, 0x1b60f207603a01ac07603300188478, 0x7e03e80fc07a03b0068647b, 0x64830c1b403e01d00c0647c, 0xbc0a404a02100885497, 0xd80541f80ea073007064a1, 0x7f03f024a4, 0x8801c0b8052024007064a7]
private def patchWords5 : List Nat := patchWords5_0
private def patch5 : Patch := patchWords5.map (unpackEntry 12 13)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x2680b404a00d025012008c0420200018a004, 0x5f023801c1c007603301587011, 0xc702f815408e01a00a00487014, 0x5f02a811c01a0070028198702e, 0x2d006801c0020fc07303807033, 0x1fc0da0fc07303800cc01a00a00089041, 0x33811c00e07602f00306046, 0xbe04701580b04047, 0x1f81080, 0x4f02581d83081, 0xd702e815c09e01c00700187083, 0x3b81cc1b40ce06201906084, 0xaa04700383980ec06c02f00308089, 0x3c01b80c806201c0090608d, 0x4e00d00380140d806402601108092, 0x3a819c0d805002601106093, 0x1f40ea05f023803400e00503601989095, 0x5f027812c309b, 0x4a05c0290128409c, 0x1e2059028813c0f006e00c0038809e, 0x6a07803701980c806201c0088809f, 0x5d02a813c08e01b03a005070a5, 0x3a01503b01b0098044006001080b8, 0x7b03b01980b0056023010070bf, 0xfd03f81b41cc0e003b019870c1, 0x17c08e06c02500b050c2, 0xc702f815408e00700a001070c3, 0x64831c038010006001060c4, 0x7f80fc05a0e603601a005402801300700300100060010e0c6, 0x19008803c30ca, 0x1aa05d02a813c03800e004001880cf, 0x4f025807430f2, 0xd7062815c09e01c007001870f4, 0x74815c0a204903b01b00380100060028a0f7, 0x12402a07603601a0098028008003090f8, 0x3240920760360130038018008003090fa, 0x3a01503b01b0098048014003080fb, 0xd702b813c08a03301400907100, 0xae04503b01b80d005202400a08104, 0xc600102f01680ac0420110070810a, 0x3ec1ee0ee01700a05116, 0x3dc0e605701981b00d005c02601200740280120030d122, 0x7b03b814809404201700a07123, 0x36c1ae0ce01700a05128, 0x16403201500081f00f006e03401900c005e02b01500a404802101011129, 0x35813c0960480070010612e, 0xee06d02f83a80d404802201000340120060028c132, 0xcf02b813c09a0760360030713a, 0x3d81e40f805c0240100613b, 0x6902f812c00207a03600287146, 0x27c0da0210008130515d, 0x8801c1e80e803a01a06165, 0xe0be05e0090416a, 0x360fc07703984173, 0x7b83f01d003201700a06194, 0xde063008003041a5, 0x6400207803101800b0042020008891a9, 0x1d80d805402400d0050018008003091ac, 0xd804021ae, 0x6402a07602f01600ac054029011803801a0080018d1bc, 0x1ac03201503e01b80d005e02b01500a4048021010004801c007001911d3, 0x550288378038014009004071de, 0x1fe05f02581d80d8056006002881e0, 0xdb06b815c19c04a02100b871e3, 0x1fe0e703381b041e5, 0x6f033803801a00c003861e6, 0x1ee0e803d01900c403201700a081f4, 0x40f806002f01700a404802000a09200, 0x3f01d40dc06500a8520c, 0x6400e00103e01e00dc06603101800bc05a02b01500a404802000a11229, 0x7201900a802400205402401008234, 0x1b40d6059025811c00e00103e01e00dc0560200060d237, 0x3e81d40e403d01d80340120050010923f, 0x3fc1d207f03281885254, 0x1640aa05e00e00405255, 0x3f01dc0e801700a05259, 0xcb02c812c19c0180070010725c, 0x8082740fa07502a00d06260, 0x3f01dc0e601700985269, 0x65817c0b204b06b00606271, 0xb207602f01580a8052020007002000e0020000c277, 0x2780bc05a02b01500a401c00800389278, 0xf407203501900c405c0270120827a, 0x2f00780040c40600210100727c, 0xeb02c813c0960180070010727d, 0x3f01dc0dc06700b8527e, 0xcb02c813c09601800700107282, 0x3e813c02601103d01900b805202501080540180070018e284, 0xfa07705301700ac04600e0018828a, 0x3e81d40c80580260110628f, 0x1e2059028813c08e01800700188290, 0x1d20fc01500984291, 0x37019c0c801700a05292, 0x12c05600b00080405297, 0x1507803a81bc0ce03601a803801a0080028b298, 0xac0bc04e0240050529a, 0x1d6059027812c1cc0180070018829c, 0x3605e02e013842a0, 0x7703782780bc056027003872a2, 0x5e072035018842a5, 0xa802c1bc0ce00e006862ab, 0x3f01e40e801900a052ae, 0x5702480a432b0, 0x1f80e801900a003800e004000082b3, 0xf1028813c02a0ce037015072b4, 0x9604902b006042b5, 0x1fe05f025803c002076036015882b7, 0xff07b83941dc01c007001872ba, 0xff02a812c1e80e803a01a80540140040000b2bd, 0xff02e81540960e803a01a806402a014007002800e0040000f2bf, 0x1fe0e903d01c80d4062003000082c0, 0x6605a027011042c4, 0x17c096001075032852c5, 0xae04b07601d80d806a006002882c6, 0x1902f01680a004e00e006872c7, 0xf607300d81d842cb, 0x3e81dc0de032015008862cc, 0x707e03a01c80e0004000072d4, 0x3f01d007c03400a052d5, 0x52027012801c0d8068032003082d8]
private def patchWords6_1 : List Nat := [0x1f00e406801900a052d9, 0xb2055017803c0bc05c025007082da, 0x1fb03401800a8048022010072db, 0x3f01d00e0014008052dc, 0x3c81ac0ec05602a01006343, 0xa83f82344, 0x16405a00d00380040a804602101009345, 0x3fc0be0ea03b01a80cc05600500189346, 0x66836019c01800700186348, 0x19a05d02c833803801800700188349, 0x1503d01a80c806200d0008734a, 0x1bc0ec07402b01500a40480210100934b, 0x3f01cc0e001300805350, 0x3f01c00dc06000805351, 0x3f01e40ea01900a85353, 0x3701a40ca01900a85354, 0x3701a40c801900a05358, 0x3f01e00ea01800a8535c, 0x3f01cc0dc0630098535e, 0x13c0960e603701a80cc00e00500189360, 0x37019c0c601700985361, 0x1f00dc06601700985362, 0x1f00d406601500985381, 0x1f00cc06001300805385, 0x3f01d40e60150098538d, 0x3f01d00dc06400a0538e, 0x3701900c001400805392, 0x1f00e406a01900a85393, 0xff02f812c0d806201600a8739f, 0x279807423ab, 0x3781b80d201f00c853ae, 0x1f00dc06801700a053b1, 0x1f00d0060014008053b5, 0x1f00e0060018008053bd, 0x4f327a007033bf, 0x9e54f3007033c2, 0x1f00e405c02900c853c5, 0x1700a404a01900a853cb, 0x1700a404801900a053cc, 0x1780b805201f00c853d5, 0x1780b804e01f00b853e3, 0x1f00dc05c02700b853e6, 0x1f00d005c02400a053e9, 0x1f00d405c02500a853f1, 0x17008c0400130080540b, 0x1700900400140080540d, 0x1700a00400180080540e, 0x1f00cc05c0230098541b, 0x1700940460150098541f, 0x17009c04601700985421, 0x17009c04801700a05423, 0x1f00c005c02000805425, 0x1700a004a01800a85429, 0x1780b805001f00c0542a, 0x27011405c02500a8542e, 0x27011005c02400a05430, 0x2f015005c02400a05433, 0x27010005c0200080543a, 0x2f014005c0200080543c, 0x2f01600a00180080543d, 0x2f01500a00140080544e, 0x27012008001800805450, 0x27011008001400805452, 0x3781b80ce01f00b85454, 0x1f00e006a01800a85458, 0x3781b80d001f00c05459, 0x5e0520250108445b, 0x7d03b82780bc05c02b0070745c, 0xd81780b805201f0070645d, 0x2f01540a601500985461, 0x2f015009c04400a05463, 0x27813809201f00c85464, 0x27813808e01f00b85466, 0x27012408801900a0546a, 0x27012408a01900a8546b, 0x27011c08801700a0546c, 0x27011c0860170098546f, 0x27011408601500985472, 0x1f60ed01300804474, 0x3fc0be04900383200d005c02500a89475, 0x27810c1cc06e033018804c0220070018a479, 0x1f40ea05b0208110547d, 0xf406e03201880b805202400a0847e, 0x1f40ee06e03201700a404a02401089481, 0x5207a03701900b805202501088484, 0xff073814c08e03201600a07485, 0x1c40ce03401900a0548c, 0x3dc0ae03b07703900b80520170090948d, 0x5e02e014009404402000c0748e, 0x2c815408e0e603c01d00cc01800a0018a490, 0xd702d815c09e04501980907492, 0x14c09e0e803901b80d003201700a09495, 0x3fc1ce03f07401980c406001400909496, 0x6d835c19c01c0070020649c]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 13)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x11604f00682780bc05600d0038801e, 0x35813c2042, 0x27812c2048, 0x4f00181783072, 0x14c09e01c00800285073, 0xcc0f406e03201885081, 0x1dc0c605e02b01085089, 0x1dc0c604f03701b00cc04c0070018908a, 0x4b827811c01c00d0038608c, 0xbe05b02681b003401400700308093, 0xfa05f02e811c0f40640310108809b, 0x76d81bc0d600b000812860a4, 0x5702781040ec06e030000070b9, 0x3b81840a604f03601780b4056026007003400e0030000e0bc, 0x1d006806030be, 0x13c08601c008002850c4, 0x7702b813c30c6, 0x27804400605600a001860d6, 0x27800c00206c026002860dd, 0xe606703b00e805c024008000080e0, 0x1ac0be0e003b01980c404c024010890f0, 0xee04f02f01580a8052024010880f2, 0x1b20c103b01800bc05600c000080f3, 0x2e815409e0e803a007002800e0040018a0f8, 0x3dc0ae0fa07703900b805202500b890f9, 0x16c0ae01300881e80e0064029012890fb, 0x87033813c0d805e02b013003401800a0038b0fc, 0x2f813c09a03f00081b00b805a0060020a0fd, 0x6b02f814409202800e00407101, 0x1b05602a01480a002f01700a404a0140070b107, 0xff07e03b803800e00400187111, 0x5f827c0ec05602000006115, 0x3dc0ae04f014007003400e00300109116, 0x1dc09e05a02901085123, 0x3b81ac0bc05602500a86129, 0x3b81a40d405e02b0120612e, 0x6d010804400205e02b01480a004c0250038b135, 0x27c0da00300081305138, 0x1ec0f205c0240100513b, 0x38c0d606c00600205159, 0x1700a404a02400c8516a, 0xf705f82dc0ce01b00a82800d801c0030000b173, 0x2d814c09e0560030000617c, 0xe903e81dc0d60e400c00307180, 0xd605f036012808c00a003000881a9, 0x3e81b40f405a02a010861ab, 0x3100881780b805202500a871ad, 0x1cc0b604f02f015808c010003000091bc, 0xce04f03601780ac04c02300680300140070018c1bf, 0x3b81c40de054029010861cf, 0x3b81940d401c005001861d3, 0x1fe0e105f827c150088004000081ee, 0x52028814005a02c011008401c0040000a1f3, 0xd602b005800441f5, 0x57027813402a00703b01b071f7, 0x7702781980bc056023010871f9, 0x77038806401606e03201880b805202500c8b200, 0x1dc0de04f02901085202, 0x1ff02f81e00ec06c03301587205, 0x3681a00380140040000620a, 0x2f816c0d8068024006802800e0060020a218, 0x1c40ce01400900205220, 0xee071027801c0d806802601180280120070020c221, 0x13c09a05600a00005222, 0x3b81c00d401c00800286226, 0x5205a02501084229, 0x3b81940d405e02b0110622c, 0x3981840b605702781980bc02600e0050a235, 0x5b02780440d805e02b011801c0080030000b236, 0xb00081700a004a02000c07237, 0xe6067027804c02205c02901080540180070018c23a, 0xae04f07301d80dc06600700188258, 0x1fb03e814009401c00800287260, 0x57027813400205e02300507263, 0x29813c02600700500086264, 0x1240bc05600c00405265, 0x35803401600103701286266, 0xff02383a00d806803301900980440040018b268, 0xee065027811c0d805e02b01308269, 0x3fc0d205d07401780ac04c00d005002400e0040000d26c, 0xbe05d02781b00d005600e005001c0080030000c26e, 0x7ec0b606e034012808c04201500989276, 0x6d03501a003000a00400007277, 0x180041d006c03501a00c80180040010a27d, 0x2f811c0d80680320130627e, 0x3b81940d402a00e00286282, 0x27804400600100a00186284, 0xff02e815c09e01c00700187288, 0x3b01780ac04c02000680280120070000a28b, 0x3583d81d00e003b01986294, 0x7b82140ca05e02d015803801a0070010a295, 0x13c0bc05a00a00405296, 0x9c04a05e02a01485298, 0xee02b03701a0429c, 0x27800c00206c03401900c404c0040010a29e, 0x435c0ee04f00881b00bc05a02b014809800e0040018d2a4, 0x1f40da01a00a000852a7, 0x6703401780a8052024011804c0140080010b2a8, 0x5b02781340b801c003000072a9, 0x3b813c00600103601a00c804c0040010a2aa, 0x4f026800c00206c00e003872ad, 0x16c0ae04d00381780a404a02300a892c1, 0x4b822c13c01c00d003862cd, 0x4f01f81b00cc04c02300a872dd, 0x19c0d80600280130088014004000092df, 0x1c40e003301900c4060003000082e0, 0x21006800c00207203601a00c805a0250108b305, 0x3b817c09e04903301706313, 0x22c0d600b04f01b803801a00c00389315, 0xd602303700904348, 0x71037813c0a40420080030734b, 0x2d012808c0420050008634d, 0x1960c100c0038434e, 0x17c0bc04f00704357, 0x1ac0be05302381005360, 0x3dc1d006e03501a003000e00500209365, 0x38813c0c405202301086366, 0xda05b027801c00205e02b0040836b, 0xbf05302880940460210100736e, 0x27802c0ec06c02f015809804601500700340180070018e372]
private def patchWords7_1 : List Nat := [0x3b817c0b604f03601700ac04c0030000a377, 0x1cc0ce01a00800105383, 0x1ec0e601503b01a80d006601500800340180070018d384, 0x28813c0a804801a00c86388, 0xda05f0278134438a, 0x3a01500c0018438d, 0xca04f023804401607603601a00bc05602600a804402000e006803000e00400194396, 0x34813c0b404200c00186397, 0x2205c028012808c02a00e00288399, 0x1ac0be043026011053a0, 0x9e07a03601980b404c02300a883a2, 0x1fe05f027809c0d805a02800c005401c00d0038c3b0, 0x3fc0be04f02681b005801c00d003893b3, 0xb605703b01b80d005202600a00400180060010c3b4, 0x17e05702781d80cc046020007003400e0030010c3b7, 0x3e81dc0c805a022010863be, 0x39819c0c801a008001063c1, 0x11604100882780bc05602a007083c3, 0x3583800cc008003000063c4, 0xee04f00881a00bc05a02b014008804200e0020c3e7, 0x1f40da05a02a010853ea, 0x3580640160e8036003063fc, 0x1fe0e9016839805402200c00188401, 0x1cc0ce01503500405402, 0x4400e0540290120540a, 0x1ac0be06c02401105416, 0x6b02f83881c00620260120741a, 0xfa07701681a80cc02a0110080842a, 0x1dc09e07a03601980c405c02b01300900460030000d433, 0x1dc0e204f03d01b80d806603201680980460070018d43e, 0xe6067019800c00207603601700940460120040c444, 0x73033817c0ae04f036007003401800a0038b445, 0x9e00702f01680a401a00c0050844b, 0x2f416e05a02201085450, 0x1dc0e606c03501780ac04c02401109452, 0x5401a07403601a00a804c02400a09461, 0x33817c0b604f03b01b00ac0140030000a463, 0xe206700a80340d806801900a08464, 0xcc0f406402d01105466, 0xfa077027811c03609e03201780ac04c0220050c46f, 0xee071023805401a06c03501a00c806002d013008800800300010471, 0x2bb0fe81f40ba04f000815809801800a0030b477, 0x27c05606e03401105478, 0xce05f02781b00b805a02b01300380080030000c47b, 0x36817c08e03f0158170647f, 0x7d02781b00d006602d01580980460030000b480, 0xfa06902781b00cc05a02b013008c00e0030000c485, 0xfe81f40ee06902781b00b404c0240110a489, 0x1fe05f02e815c09e0490340020848b, 0x1f40f606102e813c0d805600a0000948f, 0x13c03a01100181b00d002400a00189490, 0x9e06c034012002800c00400008495, 0x39819c0be05702080440d005c029012805c01c0040000e496, 0xae04f02483a00dc0680070020849a]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 13)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x13c1014, 0x2e012008c02e00e0038601e, 0x5801c00601a00a00386033, 0x3e817c0ae049003800c0d806a034007003401800a0038e03a, 0x5f009801c0cc05c029012809004200e00680300100070000f03f, 0x15c0a601a00700105041, 0x1fe05f02b812c0d401800700108042, 0x7d031817c09201900381b00d4066021006802800e0040000f047, 0x1f40ea06b005801c0d005c025007003401800a0038d048, 0x17c08e06c0340190504b, 0x2f81f00d406602e0128604e, 0x2500380140d406602501187054, 0x2f81b00d406802500b005402800e0068a057, 0x6302f817400e00303601980ac04a021007003401800a0038f058, 0x15802c00207c03401806072, 0x13e06503181844073, 0x6d02f81343075, 0x7381bc0da05e02b011803801a0070018a078, 0x31817c0ba057003800c0d8066025010803401800a0038e079, 0xbe05702580680300140090038807a, 0x2f801c0ec06c03501a00b8056025012008c01c00d0038e083, 0x17c00e07603601a80d005c02b012808c04200e00680300140080039108a, 0x7f817c08e00703b01b00d406602b0128a08c, 0x740280060010000508d, 0x1d0038008309e, 0x1dc0e601a007001050a5, 0x54016007001000050b8, 0x730380038006001000060b9, 0x7f819c0be06c02b01300380060010000a0ba, 0x7f804400e0e806603280e806e03601a80d00140070020e0bc, 0x3fc1c206702f81b00ac04c003000090bd, 0x5f00381b003801a00c005002000c0020000b0c1, 0x3e817c00e00303b01b00d406803301700ac04a021007003401800a003920c3, 0x6d02f804c00e05c025012003801a00c0038b0c4, 0xe003036017803401800a003880c6, 0x318178084022008003860c7, 0xbf00d81d80cc05002601100380140030008b0cf, 0xc306f0070034018008003870d6, 0xff02f83980cc062030011008401c0030000b0dd, 0x31817c0ba013003815803401800a0038a0e0, 0x1fe0bf03b01980a004c02200700280060010000c0f2, 0x5f02e811400e005035019809001a00a0020b0f4, 0x1f40ce05f009802c00e06c03101700ac04a021007003401800a003910f8, 0xc605e02b010803801a007000880f9, 0x57607d03381740060de03b01b00340140090038c0fb, 0x3fc1d200a003000850fc, 0x17c0ae01300381980c405c011007003401800a0038d0fd, 0x1fe06d02f83980d405c02500888100, 0x29811c08401a00200086104, 0x1fe0e105f819c03800600100008107, 0x4f81880b804a0240108610d, 0xbe05d003800c0d8066031010803401800a0038c116, 0x7103901880300140090008711a, 0x3301780ac04600e00680300140030008a122, 0x1c00a06a033012809004602200989123, 0x34817c0c405c02501086124, 0x36817c00e005024006802800e0040000a128, 0x64830c1bc01a00c0040612a, 0xfa06302f804c00e06c03501980b804c02400680300140070001012c, 0x1fe05f025801c00600100c00388135, 0x9801c0cc06202f012003401800a0038a13a, 0xbe019003800c0d805c021006802800e0040000c14a, 0x10607d03181780b804200e00088150, 0x7d02f800c0d806a03301880b404a0210060b156, 0x4c00206202e014809404201500889158, 0xbe05d00c801c0d8066021006802800e0040000c15a, 0x1fb02e810803401400200087162, 0x6401601a00a00105165, 0x17c08e043008801c0d8066028013009401c00c0050d16b, 0xfe83fc0be0e803d01b00d00620250108a170, 0x1f40b604900383a01bc07603601a80d006602300680280120070021117c, 0x3d81840d806202501180840180060010a180, 0x2f801c0ec06c03501a00b804a024011803801a0070010e181, 0x2f801c0f806c03101700940480210070a18a, 0x7f40fa077031016809404200d0038918e, 0x57607d033817400e00306f01d80d806202d007003401800a003901af, 0x13e063021000841b1, 0x3fc0da0e607101a851b4, 0xff06401e80d4068033018871b7, 0x7d03d01d80ac054026012008804200a0000b1bc, 0x17c0ba0070240068028012007001091be, 0x27009802400e05c029012071bf, 0x2d012808804201d008861c5, 0x4f806400e06c0350188098048022005002400e0040000e1d4, 0x6300380140d805e02b006802800e0040000b1d9, 0x9f034801c0d4066031012071da, 0x15d81f40d605f01280141c806c03401580a804c0130068e1db, 0x4f817c09607600d00600280120070000a1dc, 0x2f014803401800a004861e1, 0xd606c02c0130088014004000081e3, 0x1f40ee05a022010851e8, 0x3e01a002400e004000061e9, 0x2483a00bc05600d005002400e0040000a1f6, 0x2020bc02e007041f7, 0x1fb0368174034014007001071f9, 0x7ec81b40be05c024006802800e0020000a1fb, 0x17c086062011007003401800800389200, 0x5205a02501084202, 0x1fe0c901683980f4076035019805401a00c0018c205, 0x6d02f814c0d405c0250108720c, 0x3681ac0be0530210100620f, 0xf207103181840f406e03601700a404c0250120c210, 0x7a03501880b804a02401087211, 0x1fe05f02581e80d806202e01208212, 0x31c0be053023807003401800a00489221, 0x1ce055029811c1d001400900208235, 0x31c0aa053023806802801200400089247, 0xda02d00e80544259, 0x1d00a8018325a, 0xfd814009401c00800286260, 0x2f81240d002800e00680300140080038a27d, 0xc7028811c03801000600107283, 0x7ed81240ac04c0080030648b, 0x6702f81b00d404c02400680280120070020b490, 0x3fc0be0e803b01a00c00560040000949e, 0x1fe0ed036839844a1, 0xda02d00e809844b2]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 13)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x2c1000, 0x7f817c09a06c02e014809004600e0038a001, 0x5600d00180044003, 0xff02f81a80b8048023005001c0080030000b00e, 0x8040fa05d02b81685014, 0x1fe05f02b813400e06c02e012008c01c00a0038c018, 0x17c0ba057023806c501b, 0x1f40ba05700d83980cc05a02200a8901c, 0x17c09201c00d005001c00800300009028, 0x7f817c0ae00703b019809004602200700280100070000e033, 0x17809004600d006002800600100009039, 0xcb02f81640960de00c0038703c, 0x2200702400680300140010000803f, 0x2f806c1fc06a03301186040, 0x1fe05f00e817009404802300188042, 0x3e818c0be00703601a80b8056025012003801a0070010e044, 0x7f83540be04d03601080580140010000a048, 0x1b00bc05c025012003801a00c005002000c0030000d072, 0x640bc01c00d005001c00800300009078, 0xff05f819c0380060010000707b, 0x1fe0e303383904080, 0x3581842082, 0x3681842085, 0x34818c208b, 0x36818c208e, 0x3381942094, 0x17c0ba00d003812809002600d00600280100010000d095, 0x3581942097, 0x5f02480680300140070018709b, 0x34819c209d, 0x36819c20a0, 0x1780b804802300b850a4, 0x3581a420a6, 0x6c026012809002c01500a070b8, 0x3e017009404800a000060bc, 0x3301780b404a023010805001a00c005002000c0030000e0c0, 0xe01c00d0060028010006000080c1, 0x12402200702e0068030014001000090c4, 0xff02f81b00b8052026012008c04400e0038b0cf, 0x7803400e05c00d00600280100010000a0d1, 0x1780b805a02c0118034018006001890d6, 0xbe057025807003401800a004080d9, 0x7605c029012040db, 0x1fe05f02b803c1d807603601a80cc05c0230098c0dd, 0xb805202400a040e1, 0x1780b804800d0060028006001000090e4, 0x1fe05f02b813401e00900381d80d806a0330170090046015007100e8, 0x5f007803400e04800d00600280100010000b0f8, 0x5b02b813400e05e02500a870fa, 0x12c0d805e02e012003801a00c005002000c0030000d0fd, 0x17e07d03181780b804201100708103, 0xbe05d015804400e04800d00508104, 0x5f81f40cc048022010007402a01100700280060010000e107, 0x13c05e02e01680b001c00d0060810d, 0x26812408e05e00d0050611a, 0xbf024011808000800300007122, 0x4b02480603125, 0xf806a02e00c805401c00800388127, 0x4b0248060312a, 0x1ae05d02b812403605a0140020812b, 0x883681a00ca02e014809002a00e0038a12c, 0x2bb0fe81f40ba059033016803401800a0018b131, 0x1902f01700a404c024006802800e0040000b144, 0x17c006fdc024006802800800300009148, 0x9c03a04c0240110514e, 0xd803400606c035016809804a02100a8a150, 0x3380ac03600d02d01106156, 0x5f02e811c09001c00d005001c0080030000b157, 0x2f800c09004600d005001c0080030000a162, 0xff02f815c0aa04b03500507163, 0x3fc0be04b00e800409002a00c00189165, 0x740bc05c025012008c01a00700189167, 0x2c81040360f607300606168, 0x1b40d402a0130088516b, 0x17c0060010100028516d, 0x19c0980440160090516e, 0x1f809c0bc05c02901206170, 0x2b02401103171, 0x2e816008c0180030008617e, 0x8817009404800d005001c00c0040018a180, 0x17c0a604103601a009404802100b09181, 0x3c006fdc00d00005183, 0x9c0bc05c02901205184, 0xfa04b020817809804800e00680280060010000c186, 0x1b40cc00600100005187, 0xcc02600702e0118518a, 0x2706d03401980ca01800a8718f, 0xf806602e012005402600a000081a0, 0xfa07702c013008801a00a000881a6, 0xb804a023009841ab, 0x7d02f01680b004c024011008401a00c005002000c0030000f1ac, 0xfa0770330068030014003000881ad, 0x3601a80cc05e02b01300900460220018a1b0, 0xbf033014809804a01d00a804c0240110080b1b6, 0x3901b00d405e02c01580a40500260120a1b9, 0x1f40ee01a002000851ba, 0x1fe05f026807402200307401a081c5, 0x5f02e012806402a013006802000e0060010b1d6, 0x6902d016008401a00c000871db, 0x7f817c0ba04507101580280040010000a1dc, 0x1fe06702f83a00d005602600700280080030000c1e1, 0x33817c08a0e4062013061e7, 0x18e06706a01a8038014008002881ea, 0xc00204a010002851ec, 0x11c0bc05600a004051f5, 0xba00702f0068030014008000881fb, 0x1380740d806402601106200, 0x3381240bc01a00700186205, 0x3181f00b804800800306218, 0x3b81940f801c0090028621e, 0xde06b00a0000421f, 0x9f04081843223, 0x9f041818c3228, 0x9f0428194322e, 0x9f043819c3233, 0x1b00bc05c026011005802400e00509235, 0x3d01880b805202501206236, 0x9f04481a43238, 0x9f04581ac323d, 0x27c0da06b00600285242]
private def patchWords9_1 : List Nat := [0x2f817409a05600a00006246, 0x2bb0ff81f40ba05900d00507252, 0xbf05081843253, 0xbf04f81e80b404400d00107256, 0xbf051818c3257, 0x13e06500380140c405e02e012008c04400e0050c258, 0x2b02e01203259, 0xbf0528194325b, 0xbf053819c325f, 0xee06500900284261, 0xbf05481a43262, 0xbf05581ac3267, 0xbf05681b4326a, 0x9f03181f00d00420080030726e, 0x1f40ca06000300005272, 0x7d03c81cc0e206503181847276, 0xbc05a00d00384278, 0x1fe0ec03601a80d002c01500a0827a, 0x1e80dc05a00d0038527e, 0x1e80dc05a01d00b85281, 0x1780b403e01d00b85284, 0x1f00dc06602e01185288, 0xbc05c01f00b8428b, 0xbc05c00e00384295, 0x17008c01c00700185296, 0xff076815409a01400100007297, 0x5605e0240050429a, 0x1b02f017032a0, 0x3b81bc13c05e02b003862a2, 0x1f00dc06802e012052a3, 0x17009001c007002052a4, 0x2e81340b401a00a000862a6, 0x16808801a007001052a9, 0x12008800e004001052aa, 0x1b80c8044007001052ad, 0x2b8148044007001052b2, 0x16808803a017009052b4, 0x6b01c80ac32b8, 0x12008802e014009052ba, 0x1b80d0064024011052c1, 0x1ac09004400a000052c2, 0x3302d011032c4, 0xc81780b405000e006862c7, 0x1e00dc06402c011052ca, 0x1e80dc06402d011052cb, 0x160088038017009052dd, 0xb804801700a042de, 0x23811004801700a052e4, 0x2b815004801700a052e5, 0x1b80d0048007002052f3, 0x1b80d004801700a052f4, 0x1e00dc06602c011852f7, 0x16008c018007001852fa, 0xbc05800c003842fb, 0x1b80cc046007001852fe, 0x1e00dc05801c00b852ff, 0x1b80cc04601700985301, 0xb804601700984302, 0x23810c0460170098530b, 0x1780b003e01c00b8530d, 0x16008c0380170098530e, 0x27811c05e01f00b85313, 0x13c08e02f00384315, 0x3d81840d801200600286324, 0x2f8ae0232a, 0x2b814c04600700185330, 0x2e015c0a602c01185341, 0x27813408e02f01685345, 0x27813008e02f01605346, 0x6402205e02e00705347, 0x7f83b00d806a025011808400c0050020a357, 0x18409804a01600a8535a, 0xbf05501a80940460050018735b, 0x45812413c05e00d0038635d, 0x4f818405604601300806360, 0x13e06102000804362, 0x1ac0d002801200805364, 0x19c0d004c02401105366, 0x8c00e00503601a00c805e02e01189367, 0x3301880540260110080636b, 0x9f03680a804c0220060028736e, 0x27c08c04201300885372, 0x13e007002819008c04402100888373, 0xd202a01300884376, 0x13e06302100884377, 0x4605c0230098437e, 0xd804c025012008c04401500988384, 0x13e06702300984387, 0x27409609e02f015808c01a00a00409388, 0x6b03d01680a801a00a0038738a, 0xda0460210100438b, 0x1b40d404a0230108538d, 0x5f02380ac338e, 0xac02200700180045394, 0x9f006801c09804a02300a87396, 0x13e06d0260030439a, 0x27c09804a0060028539e, 0x13e06b025002843a2, 0x3fc17e0ab06500a853a7, 0x13e06d02600b043b0, 0x3fc1be0bf051800853b2, 0x4f81b0098044016009063b4, 0x9f03601a008802c014009073b7, 0x13e065022009043bc, 0x4f816c0dc046021009863bd, 0x2302e012033be, 0x13e023037012043c1, 0x9f035018808c02a013008873c5, 0x1ac0d804c024011053dd, 0x4f81b0098048006002063e3, 0x27c084040011008053e7, 0x17803801a00c003853f2, 0xd204a023010843f4, 0x1c40d2058023010853fa, 0xce02b03400b043fb, 0xd604802201004400, 0xac0d006401600805402, 0x7d03281780b804401200707407, 0x6502f017008802400e00507409, 0x1a80ac02a00702c0118640e]
private def patchWords9_2 : List Nat := [0x29013817009004600e0038740f, 0x3681a00c805c02400806412, 0xce04c02401104413, 0x2380ac0bc04400d00386417, 0xfe81f40ee06b00d00386419, 0x1340bc01c00d0038541d, 0x3680b401a0030008198641e, 0xd706782980ac04600700187420, 0xff07383a01c80e003401907421, 0xd60e807203804423, 0xce02c01400904425, 0xff02f812c1d806c01600a87426, 0x3e81ec00600103501680a404c0250108a428, 0x6507b03980d401c0050018742a, 0x3f41ea07503581b0542d, 0x6b02f812c342e, 0xda0260110080442f, 0xdf033817c3431, 0x1ac0dc06c01400905433, 0x5e02107603a80e406a0150088843d, 0x18c0c804c0240110543e, 0xda05e02e013003801a00a00308444]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1 ++ patchWords9_2
private def patch9 : Patch := patchWords9.map (unpackEntry 12 13)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x15c1001, 0x701002, 0x481003, 0x1701004, 0x6c1005, 0x3c1006, 0x641007, 0x3f81008, 0x341009, 0x178100a, 0x7e8100b, 0x6b02f811c300d, 0xce05f0258130401f, 0x1ac0cc04600700185026, 0x1fe06b02f81d80cc04802300308041, 0xbe06c032012803400e00600108042, 0x7f817c09606c03300306059]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 13)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x0]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 13)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 78 19 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 110764545 0 ps101 [(11, false), (27, true)] 2410 c101_n12_28input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c101_n12_28

private theorem c101_n12_28 (h0 : CheckpointCase_c101_n12_28.chunkGoal0) (h1 : CheckpointCase_c101_n12_28.chunkGoal1) (h2 : CheckpointCase_c101_n12_28.chunkGoal2) (h3 : CheckpointCase_c101_n12_28.chunkGoal3) (h4 : CheckpointCase_c101_n12_28.chunkGoal4) (h5 : CheckpointCase_c101_n12_28.chunkGoal5) (h6 : CheckpointCase_c101_n12_28.chunkGoal6) (h7 : CheckpointCase_c101_n12_28.chunkGoal7) (h8 : CheckpointCase_c101_n12_28.chunkGoal8) (h9 : CheckpointCase_c101_n12_28.chunkGoal9) (h10 : CheckpointCase_c101_n12_28.chunkGoal10) (h11 : CheckpointCase_c101_n12_28.chunkGoal11) : ReplayGoal 110764545 0 [(11, false), (27, true)] :=
  recipe_sound (pairPermsOK (ps := ps101) permsOK101) (by decide)
    (fun v => CheckpointCase_c101_n12_28.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

def H1 : Prop := CheckpointCase_c101_n12_28.chunkGoal0 ∧ CheckpointCase_c101_n12_28.chunkGoal1 ∧ CheckpointCase_c101_n12_28.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c101_n12_28.chunkGoal3 ∧ CheckpointCase_c101_n12_28.chunkGoal4 ∧ CheckpointCase_c101_n12_28.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c101_n12_28.chunkGoal6 ∧ CheckpointCase_c101_n12_28.chunkGoal7 ∧ CheckpointCase_c101_n12_28.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c101_n12_28.chunkGoal9 ∧ CheckpointCase_c101_n12_28.chunkGoal10 ∧ CheckpointCase_c101_n12_28.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c101_n12_28 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
