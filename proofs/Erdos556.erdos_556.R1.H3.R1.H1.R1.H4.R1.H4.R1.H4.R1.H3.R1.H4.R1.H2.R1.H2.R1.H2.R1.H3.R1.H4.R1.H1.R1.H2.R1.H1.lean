import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

namespace H10R1Ch_H4_H1_s1_TT1

open SimpleGraph Finset
open Sum (inl inr)
open scoped Classical

private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2 K u < D * bipEdgesIn G K →
        phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E))

private def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/- ### Auxiliary Computable Functions for `H1` and `H2` -/

private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

private def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

private def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

private def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)

private def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)

/- ### Engine Specifications `H1` and `H2` -/

private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

private def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1

private def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

private def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)

private def TradeoffAndZipperEngines : Prop :=
  -- (1) Cyclic Gap-Partition Sumset Theorem (powering exact Gap-DP tradeoffs on `ZMod L`)
  (∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
      ∃ gaps : List ℕ,
        gaps.length = S.card ∧
        gaps.sum = L ∧
        (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
        (∀ i : Fin gaps.length,
          gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
        T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum) ∧
  -- (2) Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin m d wa wb`)
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  -- (3) Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine
  (∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k)

/- ### Auxiliary Computable Functions for `H3.R1.H3.R1` -/

private def minFcapD1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v

private def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

private def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

private def eC10_11 (m d W0 : ℕ) : ℕ :=
  if m = 10 ∧ d = 1 ∧ W0 = 3 then 49
  else if m = 10 ∧ d = 1 ∧ W0 = 4 then 43
  else if m = 10 ∧ d = 1 ∧ W0 = 5 then 39
  else if m = 10 ∧ d = 2 ∧ W0 = 3 then 40
  else if m = 10 ∧ d = 2 ∧ W0 = 4 then 36
  else if m = 11 ∧ d = 1 ∧ W0 = 2 then 71
  else if m = 11 ∧ d = 1 ∧ W0 = 3 then 60
  else if m = 11 ∧ d = 1 ∧ W0 = 4 then 52
  else if m = 11 ∧ d = 1 ∧ W0 = 5 then 44
  else if m = 11 ∧ d = 1 ∧ W0 = 6 then 42
  else if m = 11 ∧ d = 2 ∧ W0 = 3 then 50
  else if m = 11 ∧ d = 2 ∧ W0 = 4 then 43
  else if m = 11 ∧ d = 2 ∧ W0 = 5 then 26
  else chordBound m d W0

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1 == 0)
    else true

private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

private def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !forb ((s + L - t) % L) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def isCherry10_11 (m d W0 : ℕ) : Bool :=
  (m == 10 && ((d == 1 && (W0 == 2 || W0 == 3 || W0 == 4 || W0 == 5)) ||
               (d == 2 && W0 == 4) || (d == 3 && W0 == 4))) ||
  (m == 11 && ((d == 1 && (W0 == 2 || W0 == 4 || W0 == 5 || W0 == 6)) ||
               (d == 3 && W0 == 4)))

private def pred11b1 (d W0 : ℕ) : Bool := d == 1 && W0 == 6


/- ### Shared Micro Core Engine (`K` decomposition, `BipGHLM`, `Zipper-Hall`, `exactMaxT` tables, `Kneser` cliques) -/
private lemma bipEdgesIn_univ_eq {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    bipEdgesIn G Finset.univ =
      (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  unfold bipEdgesIn; simp only [Finset.mem_univ, true_and]
private lemma bip_walk_parity {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) :
    (u.isLeft = v.isLeft ↔ P.length % 2 = 0) := by
  induction P with
  | nil => simp
  | @cons x y z hxy Q ih =>
    have hneq : x.isLeft ≠ y.isLeft := by
      rcases hbip x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> cases x <;> cases y <;> simp_all
    simp only [SimpleGraph.Walk.length_cons]
    cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;> simp_all <;> omega
private lemma walk_len_le_two_sides {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) (hP : P.IsPath) :
    (u.isLeft → v.isLeft → P.length ≤ 2 * (a - 1) ∧ P.length ≤ 2 * b) ∧
    (u.isRight → v.isRight → P.length ≤ 2 * a ∧ P.length ≤ 2 * (b - 1)) ∧
    (u.isLeft ≠ v.isLeft → P.length ≤ 2 * a - 1 ∧ P.length ≤ 2 * b - 1) := by
  have hnodup : P.support.Nodup := hP.support_nodup
  have hlen_s : P.support.length = P.length + 1 := SimpleGraph.Walk.length_support P
  let L_list := P.support.filter fun z => z.isLeft
  let R_list := P.support.filter fun z => z.isRight
  have hL_le : L_list.length ≤ a := by
    have hnd : L_list.Nodup := hnodup.filter _
    let f : Fin a ⊕ Fin b → Finset (Fin a) := fun z => match z with | Sum.inl x => {x} | Sum.inr _ => ∅
    have hsub : L_list.toFinset ⊆ Finset.univ.image Sum.inl := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ x)
      | inr y => simp at hz
    calc L_list.length = L_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image Sum.inl : Finset (Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
      _ ≤ a := Finset.card_image_le.trans (by simp)
  have hR_le : R_list.length ≤ b := by
    have hnd : R_list.Nodup := hnodup.filter _
    have hsub : R_list.toFinset ⊆ Finset.univ.image Sum.inr := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => simp at hz
      | inr y => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ y)
    calc R_list.length = R_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image Sum.inr : Finset (Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
      _ ≤ b := Finset.card_image_le.trans (by simp)
  have hcount : ∀ {x y : Fin a ⊕ Fin b} (Q : G.Walk x y),
      (x.isLeft → (Q.support.filter (·.isLeft)).length = Q.length / 2 + 1 ∧
                  (Q.support.filter (·.isRight)).length = (Q.length + 1) / 2) ∧
      (x.isRight → (Q.support.filter (·.isLeft)).length = (Q.length + 1) / 2 ∧
                   (Q.support.filter (·.isRight)).length = Q.length / 2 + 1) := by
    intro x y Q; induction Q with
    | @nil x0 =>
      constructor <;> intro h <;> cases x0 <;> simp [List.filter] at h ⊢
    | @cons x0 y0 z0 hxy Q ih =>
      rcases hbip x0 y0 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hyr : y0.isRight = true := hy
        have hyl : y0.isLeft = false := by cases y0 <;> simp_all
        have hxr : x0.isRight = false := by cases x0 <;> simp_all
        have hih := ih.2 hyr
        constructor
        · intro _; simp only [SimpleGraph.Walk.support_cons, List.filter_cons, hx, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, SimpleGraph.Walk.length_cons]
          omega
        · intro h; rw [hxr] at h; cases h
      · have hyl : y0.isLeft = true := hy
        have hxr : x0.isRight = true := hx
        have hxl : x0.isLeft = false := by cases x0 <;> simp_all
        have hih := ih.1 hyl
        constructor
        · intro h; rw [hxl] at h; cases h
        · intro _; simp only [SimpleGraph.Walk.support_cons, List.filter_cons, hxl, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, SimpleGraph.Walk.length_cons]
          omega
  have hpar := bip_walk_parity hbip P
  refine ⟨?_, ?_, ?_⟩
  · intro hul hvl
    have hev : P.length % 2 = 0 := hpar.mp (by rw [hul, hvl])
    have hc := (hcount P).1 hul
    change L_list.length = P.length / 2 + 1 ∧ R_list.length = (P.length + 1) / 2 at hc
    omega
  · intro hur hvr
    have hul : u.isLeft = false := by cases u <;> simp_all
    have hvl : v.isLeft = false := by cases v <;> simp_all
    have hev : P.length % 2 = 0 := hpar.mp (by rw [hul, hvl])
    have hc := (hcount P).2 hur
    change L_list.length = (P.length + 1) / 2 ∧ R_list.length = P.length / 2 + 1 at hc
    omega
  · intro hneq
    have hodd : P.length % 2 = 1 := by
      have hne0 : P.length % 2 ≠ 0 := fun h0 => hneq (hpar.mpr h0)
      omega
    by_cases hul : u.isLeft = true
    · have hc := (hcount P).1 hul
      change L_list.length = P.length / 2 + 1 ∧ R_list.length = (P.length + 1) / 2 at hc
      omega
    · have hur : u.isRight = true := by cases u <;> simp_all
      have hc := (hcount P).2 hur
      change L_list.length = (P.length + 1) / 2 ∧ R_list.length = P.length / 2 + 1 at hc
      omega
/-- Extract a typed bipartite subgraph `H : SimpleGraph (Fin aK ⊕ Fin bK)` from any subset `K`. -/
private lemma extract_bip_sub {aR bR : ℕ} (R : SimpleGraph (Fin aR ⊕ Fin bR))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin aR ⊕ Fin bR)) :
    let KA : Finset (Fin aR) := Finset.univ.filter fun x => Sum.inl x ∈ K
    let KY : Finset (Fin bR) := Finset.univ.filter fun y => Sum.inr y ∈ K
    ∃ (H : SimpleGraph (Fin KA.card ⊕ Fin KY.card))
      (emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR))),
      (∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val) ∧
      (∀ u, (emb u).val.isLeft ↔ u.isLeft) ∧
      (∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      K.card = KA.card + KY.card ∧
      bipEdgesIn R K = (Finset.univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ∧
      (∀ u : Fin KA.card ⊕ Fin KY.card,
        (Finset.univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card) ∧
      (∀ x : Fin KA.card,
        (Finset.univ.filter fun y : Fin KY.card => H.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (emb (Sum.inl x)).val)).card) ∧
      (∀ y : Fin KY.card,
        (Finset.univ.filter fun x : Fin KA.card => H.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (emb (Sum.inr y)).val)).card) := by
  intro KA KY
  let eA : Fin KA.card ≃ {x : Fin aR // x ∈ KA} := KA.equivFin.symm
  let eY : Fin KY.card ≃ {y : Fin bR // y ∈ KY} := KY.equivFin.symm
  let emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR)) :=
    { toFun := fun v => match v with
        | Sum.inl x => ⟨Sum.inl (eA x).1, (Finset.mem_filter.mp (eA x).2).2⟩
        | Sum.inr y => ⟨Sum.inr (eY y).1, (Finset.mem_filter.mp (eY y).2).2⟩
      invFun := fun ⟨z, hz⟩ => match z, hz with
        | Sum.inl x, hx => Sum.inl (eA.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        | Sum.inr y, hy => Sum.inr (eY.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
      left_inv := fun v => by
        cases v with
        | inl x => simp
        | inr y => simp
      right_inv := fun ⟨z, hz⟩ => by
        cases z with
        | inl x => simp
        | inr y => simp }
  let H : SimpleGraph (Fin KA.card ⊕ Fin KY.card) :=
    { Adj := fun u v => R.Adj (emb u).val (emb v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; have h1 := hRb (emb u).val (emb v).val h; cases u <;> cases v <;> exact h1
  have hKcard : K.card = KA.card + KY.card := by
    have h1 := Fintype.card_congr emb
    simp only [Fintype.card_sum, Fintype.card_fin] at h1
    exact (Fintype.card_coe K).symm.trans h1.symm
  have hE : bipEdgesIn R K = (Finset.univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    unfold bipEdgesIn; symm
    refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(Finset.mem_filter.mp (eA p.1).2).2, (Finset.mem_filter.mp (eY p.2).2).2, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eY.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(eA.symm ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩,
               eY.symm ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eY (eY.symm _)).1)
        rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
  have hdeg : ∀ u : Fin KA.card ⊕ Fin KY.card,
      (Finset.univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card := by
    intro u
    refine Finset.card_bij (fun w _ => (emb w).val) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨(emb w).2, hw⟩
    · intro w1 _ w2 _ h; exact emb.injective (Subtype.ext h)
    · intro z hz; rw [Finset.mem_filter] at hz
      refine ⟨emb.symm ⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (emb.apply_symm_apply _)⟩
      change R.Adj (emb u).val (emb (emb.symm ⟨z, hz.1⟩)).val
      rw [emb.apply_symm_apply]; exact hz.2
  refine ⟨H, emb, fun _ _ => Iff.rfl, fun u => by cases u <;> rfl, hHb, hKcard, hE, hdeg, ?_, ?_⟩
  · intro x; rw [← hdeg (Sum.inl x)]
    refine Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => by simpa using hy) (fun _ _ _ _ h => Sum.inr.inj h) ?_
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | inl x' => exfalso; rcases hHb _ _ hw with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
    | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  · intro y; rw [← hdeg (Sum.inr y)]
    refine Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.symm)
      (fun _ _ _ _ h => Sum.inl.inj h) ?_
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.symm⟩, rfl⟩
    | inr y' => exfalso; rcases hHb _ _ hw with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
/-- Transport 2-connectivity across a graph isomorphism `emb : H ≃g R.induce K`. -/
private lemma two_conn_of_iso {a b aR bR : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (emb : (Fin a ⊕ Fin b) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val)
    (hc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (h2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  let iso : H ≃g R.induce (K : Set (Fin aR ⊕ Fin bR)) :=
    { toEquiv := emb, map_rel_iff' := fun {u v} => (hadj u v).symm }
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := by obtain ⟨z⟩ := hc.nonempty; exact ⟨emb.symm z⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨P⟩ := hc (emb u) (emb v)
    exact ⟨(P.map iso.symm.toHom).copy (emb.symm_apply_apply u) (emb.symm_apply_apply v)⟩
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      obtain ⟨⟨z, hz⟩⟩ := (h2c (emb v)).nonempty
      exact ⟨⟨emb.symm z, fun h => hz (by rw [← h, emb.apply_symm_apply])⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
    have hu' : emb u ≠ emb v := fun h => hu (emb.injective h)
    have hw' : emb w ≠ emb v := fun h => hw (emb.injective h)
    obtain ⟨P⟩ := h2c (emb v) ⟨emb u, hu'⟩ ⟨emb w, hw'⟩
    let hom : (R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ emb v} →g H.induce {q | q ≠ v} :=
      { toFun := fun ⟨z, hz⟩ => ⟨emb.symm z, fun h => hz (by rw [← h, emb.apply_symm_apply])⟩
        map_rel' := fun {z1 z2} h => (hadj _ _).mpr (by simpa [emb.apply_symm_apply] using h) }
    exact ⟨(P.map hom).copy (Subtype.ext (emb.symm_apply_apply u)) (Subtype.ext (emb.symm_apply_apply w))⟩
/-- Apply `BipGHLM` in a 2-connected bipartite graph `H` to get `delta - 1` consecutive paths
between any distinct `x, y` (same-side, opp-side non-adj, OR opp-side adj by deleting edge `xy`!). -/
private lemma bipghlm_in_2conn {a b delta : ℕ} (hghlm : BipGHLM)
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h2c : H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected)
    (hd : 2 ≤ delta)
    (hdeg : ∀ v : Fin a ⊕ Fin b, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card)
    (h3 : 3 ≤ a + b) (x y : Fin a ⊕ Fin b) (hxy : x ≠ y) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < delta - 1 →
      ∃ P : H.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  let H' : SimpleGraph (Fin a ⊕ Fin b) :=
    { Adj := fun u v => H.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by tauto)⟩⟩
      loopless := ⟨fun u ⟨h1, _⟩ => h1.ne rfl⟩ }
  have hH'b : ∀ u v, H'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
    fun u v h => hHb u v h.1
  have hnotadj : ¬ H'.Adj x y := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
  have hsup_eq : H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
    ext u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, H']
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have hne : u ≠ v := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      simp [h, hne]
    · simp [h]
  have h2c_sup : (H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : Fin a ⊕ Fin b, ((H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected := by
    rw [hsup_eq]
    have hle : H ≤ H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := le_sup_left
    constructor
    · haveI : Nonempty (Fin a ⊕ Fin b) := h2c.1.nonempty
      refine ⟨fun u v => ?_⟩
      obtain ⟨P⟩ := h2c.1 u v
      exact ⟨P.map (SimpleGraph.Hom.ofLE hle)⟩
    · intro v
      haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := (h2c.2 v).nonempty
      refine ⟨fun u w => ?_⟩
      obtain ⟨P⟩ := h2c.2 v u w
      let hom : H.induce {w | w ≠ v} →g (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v} :=
        { toFun := id, map_rel' := fun h => hle h }
      exact ⟨P.map hom⟩
  have hdeg' : ∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
      (delta - 1) + 1 ≤ (Finset.univ.filter fun w => H'.Adj v w).card := by
    intro v hvx hvy
    have heq : (Finset.univ.filter fun w => H'.Adj v w) = (Finset.univ.filter fun w => H.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, H']
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction⟩⟩
    rw [heq]; have := hdeg v; omega
  obtain ⟨ℓ, hℓ2, hpaths⟩ := hghlm a b h3 H' hH'b x y hxy hnotadj h2c_sup (delta - 1) (by omega)
    (fun v hvx hvy => by convert hdeg' v hvx hvy)
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hpaths j hj
  let hom : H' →g H := { toFun := id, map_rel' := fun h => h.1 }
  exact ⟨P.map hom, hPp.map Function.injective_id, by rw [SimpleGraph.Walk.length_map, hPl]⟩
/-- Helper: `exactMaxT` lookup for same-side `k` consecutive even paths `2*l0 .. 2*(l0+k-1)` with `l0 ∈ [l0_min, l0_max]`. -/
private def checkSameTradeTable (m d W k l0_min l0_max : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0)
private lemma same_trade_of_table {a b m d W k l0_min l0_max : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w v ≤ W)
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (tbl : List ℕ) (hchk : checkSameTradeTable m d W k l0_min l0_max tbl = true)
    {x y : Fin a ⊕ Fin b} (hxy : x ≠ y) (hsame : x.isLeft = y.isLeft)
    (hwx : w x < tbl.length)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (_hl_pos : 1 ≤ l0)
    (hpaths : ∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)) :
    w y ≤ tbl.getD (w x) 0 := by
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      (List.range k).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr
    dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [List.any_eq_true] at hfr2; obtain ⟨j, hj, hdec⟩ := hfr2; rw [List.mem_range] at hj
    rw [decide_eq_true_eq] at hdec
    exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, hpaths j hj⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  have hdi : l0_min + (l0 - l0_min) = l0 := by omega
  simp only [hdi, decide_eq_true_eq] at h2
  exact (le_min (hw y) h1).trans h2
/-- Helper: `exactMaxT` lookup for opposite-side `k` consecutive odd paths `2*l0-1 .. 2*(l0+k-1)-1`
(plus optional length-1 edge if `hasEdge = true`), symmetric in both directions (`w y ≤ tbl[w x]` AND `w x ≤ tbl[w y]`). -/
private def checkOppTradeTable (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0 ∧
              min W (exactMaxT L d (fun r => forb ((L - r) % L)) wS) ≤ tbl.getD wS 0)
private lemma opp_trade_of_table {a b m d W k l0_min l0_max : ℕ} {hasEdge : Bool}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w v ≤ W)
    (htrade : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))
    (tbl : List ℕ) (hchk : checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true)
    {x y : Fin a ⊕ Fin b} (hxl : x.isLeft) (hyr : y.isRight)
    (hwx : w x < tbl.length) (hwy : w y < tbl.length)
    (hadj : hasEdge = true → R.Adj x y)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (_hl_pos : 1 ≤ l0)
    (hpaths : ∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) :
    w y ≤ tbl.getD (w x) 0 ∧ w x ≤ tbl.getD (w y) 0 := by
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
      (List.range k).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
  have h1 := htrade x y hxl hyr forb (by
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [Bool.or_eq_true] at hfr2
    rcases hfr2 with hedge | hpath
    · cases hhe : hasEdge
      · rw [hhe] at hedge; simp at hedge
      · rw [hhe] at hedge; simp only [↓reduceIte, decide_eq_true_eq] at hedge
        exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hedge,
          SimpleGraph.Walk.cons (hadj hhe) SimpleGraph.Walk.nil,
          by simp [SimpleGraph.Walk.isPath_def, (hadj hhe).ne], rfl⟩
    · rw [List.any_eq_true] at hpath; obtain ⟨j, hj, hdec⟩ := hpath; rw [List.mem_range] at hj
      rw [decide_eq_true_eq] at hdec
      exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, hpaths j hj⟩)
  have hdi : l0_min + (l0 - l0_min) = l0 := by omega
  have h2x := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  have h2y := List.all_eq_true.mp (List.all_eq_true.mp hchk (w y) (List.mem_range.mpr hwy))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  simp only [hdi, decide_eq_true_eq] at h2x h2y
  exact ⟨(le_min (hw y) h1.1).trans h2x.1, (le_min (hw x) h1.2).trans h2y.2⟩
/-- Kneser clique excess verifier: checks that every `(a, b) ∈ [0..W1] × [0..W2]` with `a + b > Wkn`
lies in some clique of mutually `exactKneserFullForb`-incompatible pairs, and sums max excess per clique. -/
private lemma cycle_of_path_and_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (k : ℕ) (hk : 2 ≤ k)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * k - 1) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hsup_len : P.support.length = 2 * k := by rw [SimpleGraph.Walk.length_support, hlen]; omega
  let f : Fin (2 * k) → V := fun i => P.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnd := hP.support_nodup
    have h1 : P.support[i.val]'(by omega) = P.support[j.val]'(by omega) := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : i.val ≤ P.length),
          ← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : j.val ≤ P.length)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hf0 : f ⟨0, by omega⟩ = x := SimpleGraph.Walk.getVert_zero P
  have hflast : f ⟨2 * k - 1, by omega⟩ = y := by
    simp only [f, ← hlen]; exact SimpleGraph.Walk.getVert_length P
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro u v huv
  have h1val : (1 : Fin (2 * k)).val = 1 := by
    change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1)) := by
    intro t
    have htv : (t + 1).val = (t.val + 1) % (2 * k) := by
      rw [Fin.val_add, h1val]
    by_cases hlt : t.val + 1 < 2 * k
    · have ht1 : (t + 1).val = t.val + 1 := htv.trans (Nat.mod_eq_of_lt hlt)
      have h := SimpleGraph.Walk.adj_getVert_succ P (by omega : t.val < P.length)
      simpa only [f, ht1] using h
    · have hlast : t.val = 2 * k - 1 := by have := t.isLt; omega
      have ht0 : (t + 1).val = 0 := by rw [htv, show t.val + 1 = 2 * k by omega, Nat.mod_self]
      have ht_eq : t = ⟨2 * k - 1, by omega⟩ := Fin.ext hlast
      have ht1_eq : t + 1 = ⟨0, by omega⟩ := Fin.ext ht0
      have hft : f t = y := by rw [ht_eq]; exact hflast
      have hft1 : f (t + 1) = x := by rw [ht1_eq]; exact hf0
      rw [hft, hft1]; exact hxy.symm
  have hsub_add : ∀ a b : Fin (2 * k), (b - a).val = 1 → b = a + 1 := fun a b h => by
    have hba : b - a = 1 := Fin.ext (by rw [h, h1val])
    have : (b - a) + a = 1 + a := congrArg (· + a) hba
    simpa [sub_add_cancel, add_comm] using this
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · rw [hsub_add v u h]; exact (hstep v).symm
  · rw [hsub_add u v h]; exact hstep u
/-- Lift paths from `H : SimpleGraph (Fin aK ⊕ Fin bK)` back to `R` along `emb`. -/
private lemma lift_walk_emb {aK bK aR bR : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin aK ⊕ Fin bK)}
    (emb : (Fin aK ⊕ Fin bK) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val)
    {u v : Fin aK ⊕ Fin bK} (P : H.Walk u v) (hP : P.IsPath) :
    ∃ Q : R.Walk (emb u).val (emb v).val, Q.IsPath ∧ Q.length = P.length := by
  let hom : H →g R :=
    { toFun := fun z => (emb z).val
      map_rel' := fun h => (hadj _ _).mp h }
  have hinj : Function.Injective hom := fun x y h => emb.injective (Subtype.ext h)
  exact ⟨P.map hom, hP.map hinj, SimpleGraph.Walk.length_map hom P⟩
/-- Auxiliary foldl max bound over `List.range n`. -/
private def checkDfreeTree (L d : ℕ) (dfC : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, hi => if isDfreeMask L d hi then dfC.any (fun c => c.contains hi) else true
  | k + 1, hi =>
    checkDfreeTree L d dfC k (2 * hi) &&
    (if (List.range d).all (fun j => if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true)
     then checkDfreeTree L d dfC k (2 * hi + 1)
     else true)
private lemma shiftRight_succ_eq_div2 (mk k : ℕ) : mk >>> (k + 1) = (mk >>> k) / 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
private lemma shiftRight_add_eq (mk k t : ℕ) : (mk >>> k) >>> t = mk >>> (k + t) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
private lemma checkDfreeTree_sound (L d : ℕ) (dfC : List (List ℕ)) :
    ∀ (k hi : ℕ), k ≤ L → checkDfreeTree L d dfC k hi = true →
      ∀ mk : ℕ, mk >>> k = hi → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro k; induction k with
  | zero =>
    intro hi _ hchk mk hmk hdf
    simp only [Nat.shiftRight_zero] at hmk
    subst hmk
    unfold checkDfreeTree at hchk
    rw [if_pos hdf, List.any_eq_true] at hchk
    obtain ⟨c, hc, hmc⟩ := hchk
    exact ⟨c, hc, List.contains_iff_mem.mp hmc⟩
  | succ k ih =>
    intro hi hk hchk mk hmk hdf
    unfold checkDfreeTree at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨h0, h1⟩
    have hdiv : (mk >>> k) / 2 = hi := by rw [← shiftRight_succ_eq_div2, hmk]
    rcases Nat.mod_two_eq_zero_or_one (mk >>> k) with hm0 | hm1
    · have hq : mk >>> k = 2 * hi := by omega
      exact ih (2 * hi) (by omega) h0 mk hq hdf
    · have hq : mk >>> k = 2 * hi + 1 := by omega
      have hcan : (List.range d).all (fun j =>
          if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true) = true := by
        rw [List.all_eq_true]
        intro j hj; rw [List.mem_range] at hj
        split_ifs with hlt
        · unfold isDfreeMask at hdf
          have hx := List.all_eq_true.mp hdf k (List.mem_range.mpr (by omega))
          have hbit : ((mk >>> k) &&& 1 == 1) = true := by
            rw [Nat.and_one_is_mod, hm1]; rfl
          rw [if_pos hbit] at hx
          have hjx := List.all_eq_true.mp hx j (List.mem_range.mpr hj)
          dsimp only at hjx
          rw [Nat.mod_eq_of_lt hlt] at hjx
          rw [← hq, shiftRight_add_eq]
          exact hjx
        · rfl
      rw [if_pos hcan] at h1
      exact ih (2 * hi + 1) (by omega) h1 mk hq hdf
private lemma dfree_cover_of_tree (L d : ℕ) (dfC : List (List ℕ))
    (hchk : checkDfreeTree L d dfC L 0 = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro mk hlt hdf
  have hsh : mk >>> L = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    exact Nat.div_eq_of_lt hlt
  exact checkDfreeTree_sound L d dfC L 0 (le_refl L) hchk mk hsh hdf
/-- Constant-stack-depth kernel checker for `exactMaxT L d forb wS ≤ bound` using chunked `dfC`! -/
private lemma map_range_getD_eq (L : ℕ) (f : ℕ → Bool) (r : ℕ) (hr : r < L) :
    ((List.range L).map f).getD r false = f r := by
  simp [List.getD_eq_getElem?_getD, hr]
private def checkExactMaxTLe (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ)) : Bool :=
  if L == 0 then true else
  let fb := (List.range L).map forb
  let sMasks := dfC.flatMap (fun cs => cs.filter (fun sm => popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1))))
  let tMasks := dfC.flatMap (fun ct => ct.filter (fun tm => Nat.blt bound (popcntL L tm)))
  sMasks.all fun sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    tMasks.all fun tm => (tm &&& allowedT) != tm
private lemma foldl_le_const {α : Type*} (l : List α) (f : ℕ → α → ℕ) (C : ℕ)
    (hf : ∀ acc x, x ∈ l → acc ≤ C → f acc x ≤ C) :
    ∀ init, init ≤ C → l.foldl f init ≤ C := by
  induction l with
  | nil => intro init h; exact h
  | cons hd tl ih =>
    intro init h
    exact ih (fun acc x hx => hf acc x (List.mem_cons_of_mem hd hx)) (f init hd) (hf init hd (List.mem_cons_self ..) h)
private lemma exactMaxT_le_of_check (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hchk : checkExactMaxTLe L forb wS bound dfC = true) :
    exactMaxT L d forb wS ≤ bound := by
  unfold exactMaxT
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : ∀ m : ℕ, popcntL 0 m = 0 := fun _ => rfl
    refine foldl_le_const _ _ bound (fun best sm _ hbest => ?_) 0 (Nat.zero_le bound)
    refine max_le hbest (foldl_le_const _ _ bound (fun b tm _ hb => ?_) 0 (Nat.zero_le bound))
    split_ifs
    · rw [h0]; exact max_le hb (Nat.zero_le bound)
    · exact hb
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    unfold checkExactMaxTLe at hchk
    have hbeq : (L == 0) = false := beq_false_of_ne hL0
    rw [hbeq] at hchk
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
    let fb := (List.range L).map forb
    let sMasks := dfC.flatMap (fun cs => cs.filter (fun sm => popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1))))
    let tMasks := dfC.flatMap (fun ct => ct.filter (fun tm => Nat.blt bound (popcntL L tm)))
    let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
    have hall_sub : ∀ mk ∈ allDfree, ∃ c ∈ dfC, mk ∈ c := by
      intro mk hmk; rw [List.mem_filter, List.mem_range] at hmk
      exact hcov mk hmk.1 hmk.2
    have hfb_eq : ∀ s t : ℕ, fb.getD ((s + L - t) % L) false = forb ((s + L - t) % L) :=
      fun s t => map_range_getD_eq L forb _ (Nat.mod_lt _ hLpos)
    refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
    rw [List.mem_filter] at hsm
    obtain ⟨cs, hcs, hsm_c⟩ := hall_sub sm hsm.1
    have hsm_in : sm ∈ sMasks := List.mem_flatMap.mpr ⟨cs, hcs, List.mem_filter.mpr ⟨hsm_c, hsm.2⟩⟩
    have h1 := List.all_eq_true.mp hchk sm hsm_in
    have hallow_eq :
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
          if ok then acc ||| (1 <<< t) else acc) 0 =
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
          if ok then acc ||| (1 <<< t) else acc) 0 := by
      congr 1; funext acc t
      have hok_eq : ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true) =
          ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true) := by
        congr 1; funext s; simp only [hfb_eq]
      dsimp only; rw [hok_eq]
    rw [hallow_eq] at h1
    refine max_le hbest ?_
    refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
    split_ifs with hok
    · by_cases hle : popcntL L tm ≤ bound
      · exact max_le hb hle
      · obtain ⟨ct, hct, htm_c⟩ := hall_sub tm htm
        have htm_in : tm ∈ tMasks :=
          List.mem_flatMap.mpr ⟨ct, hct, List.mem_filter.mpr ⟨htm_c, Nat.blt_eq.mpr (by omega)⟩⟩
        have h2 := List.all_eq_true.mp h1 tm htm_in
        exact absurd (beq_iff_eq.mp hok) (bne_iff_ne.mp h2)
    · exact hb
private def checkDfByW (L : ℕ) (dfC dfByW dfSByW : List (List ℕ)) : Bool :=
  dfC.all fun c => c.all fun mk =>
    let w := popcntL L mk
    (dfByW.getD w []).contains mk &&
    (if w == 0 || (mk &&& 1 == 1) then (dfSByW.getD w []).contains mk else true)
private lemma covByW_of_cov (L d : ℕ) (dfC dfByW dfSByW : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hchk : checkDfByW L dfC dfByW dfSByW = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true →
      mk ∈ dfByW.getD (popcntL L mk) [] ∧
      ((popcntL L mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL L mk) []) := by
  intro mk hlt hdf
  obtain ⟨c, hc, hmk⟩ := hcov mk hlt hdf
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk c hc) mk hmk
  rw [Bool.and_eq_true] at h1
  refine ⟨List.contains_iff_mem.mp h1.1, fun hcond => ?_⟩
  rw [if_pos hcond] at h1
  exact List.contains_iff_mem.mp h1.2
private lemma mem_flatten_drop_of_mem_getD {l : List (List ℕ)} {wt bound x : ℕ}
    (hgt : bound < wt) (hmem : x ∈ l.getD wt []) :
    x ∈ (l.drop (bound + 1)).flatten := by
  by_cases hlt : wt < l.length
  · have hget : l.getD wt [] = l[wt] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget] at hmem
    refine List.mem_flatten.mpr ⟨l[wt], ?_, hmem⟩
    have hidx : wt - (bound + 1) < (l.drop (bound + 1)).length := by simp; omega
    have heq : (l.drop (bound + 1))[wt - (bound + 1)] = l[wt] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx
  · have hget : l.getD wt [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ wt)]
    rw [hget] at hmem
    cases hmem
private def checkExactMaxTLeByW (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfByW dfSByW : List (List ℕ)) : Bool :=
  if L == 0 then true else
  let fb := (List.range L).map forb
  let sMasks := dfSByW.getD wS []
  let tMasks := (dfByW.drop (bound + 1)).flatten
  sMasks.all fun sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    tMasks.all fun tm => (tm &&& allowedT) != tm
private lemma exactMaxT_le_of_checkByW (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfByW dfSByW : List (List ℕ))
    (hcovW : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true →
      mk ∈ dfByW.getD (popcntL L mk) [] ∧
      ((popcntL L mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL L mk) []))
    (hchk : checkExactMaxTLeByW L forb wS bound dfByW dfSByW = true) :
    exactMaxT L d forb wS ≤ bound := by
  unfold exactMaxT
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : ∀ m : ℕ, popcntL 0 m = 0 := fun _ => rfl
    refine foldl_le_const _ _ bound (fun best sm _ hbest => ?_) 0 (Nat.zero_le bound)
    refine max_le hbest (foldl_le_const _ _ bound (fun b tm _ hb => ?_) 0 (Nat.zero_le bound))
    split_ifs
    · rw [h0]; exact max_le hb (Nat.zero_le bound)
    · exact hb
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    unfold checkExactMaxTLeByW at hchk
    have hbeq : (L == 0) = false := beq_false_of_ne hL0
    rw [hbeq] at hchk
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
    let fb := (List.range L).map forb
    let sMasks := dfSByW.getD wS []
    let tMasks := (dfByW.drop (bound + 1)).flatten
    let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
    have hfb_eq : ∀ s t : ℕ, fb.getD ((s + L - t) % L) false = forb ((s + L - t) % L) :=
      fun s t => map_range_getD_eq L forb _ (Nat.mod_lt _ hLpos)
    refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
    rw [List.mem_filter] at hsm
    rcases List.mem_filter.mp hsm.1 with ⟨hsm_r, hsm_df⟩
    have hsm_lt : sm < 1 <<< L := List.mem_range.mp hsm_r
    rcases Bool.and_eq_true _ _ |>.mp hsm.2 with ⟨hp_eq, hcond⟩
    have hp_val : popcntL L sm = wS := beq_iff_eq.mp hp_eq
    have hsm_in : sm ∈ sMasks := by
      have h2 := (hcovW sm hsm_lt hsm_df).2 (by rw [hp_val]; exact hcond)
      rw [hp_val] at h2; exact h2
    have h1 := List.all_eq_true.mp hchk sm hsm_in
    have hallow_eq :
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
          if ok then acc ||| (1 <<< t) else acc) 0 =
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
          if ok then acc ||| (1 <<< t) else acc) 0 := by
      congr 1; funext acc t
      have hok_eq : ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true) =
          ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true) := by
        congr 1; funext s; simp only [hfb_eq]
      dsimp only; rw [hok_eq]
    rw [hallow_eq] at h1
    refine max_le hbest ?_
    refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
    split_ifs with hok
    · by_cases hle : popcntL L tm ≤ bound
      · exact max_le hb hle
      · rcases List.mem_filter.mp htm with ⟨htm_r, htm_df⟩
        have htm_in : tm ∈ tMasks :=
          mem_flatten_drop_of_mem_getD (by omega) (hcovW tm (List.mem_range.mp htm_r) htm_df).1
        have h2 := List.all_eq_true.mp h1 tm htm_in
        exact absurd (beq_iff_eq.mp hok) (bne_iff_ne.mp h2)
    · exact hb
private def checkSameTradeTableFastByW (m d W k l0_min l0_max : ℕ) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
        checkExactMaxTLeByW L forb wS (tbl.getD wS 0) dfByW dfSByW
private lemma checkSameTradeTable_of_fastByW (m d W k l0_min l0_max : ℕ) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ)
    (hcovW : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true →
      mk ∈ dfByW.getD (popcntL (m + d) mk) [] ∧
      ((popcntL (m + d) mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL (m + d) mk) []))
    (hfast : checkSameTradeTableFastByW m d W k l0_min l0_max dfByW dfSByW tbl = true) :
    checkSameTradeTable m d W k l0_min l0_max tbl = true := by
  unfold checkSameTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact (min_le_left _ _).trans hW
  · rw [if_neg hW] at hf
    have h1 := List.all_eq_true.mp hf di hdi
    exact (min_le_right _ _).trans (exactMaxT_le_of_checkByW (m + d) d _ wS (tbl.getD wS 0) dfByW dfSByW hcovW h1)
private def checkOppTradeTableFastByW (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
        checkExactMaxTLeByW L forb wS (tbl.getD wS 0) dfByW dfSByW &&
        checkExactMaxTLeByW L (fun r => forb ((L - r) % L)) wS (tbl.getD wS 0) dfByW dfSByW
private lemma checkOppTradeTable_of_fastByW (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ)
    (hcovW : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true →
      mk ∈ dfByW.getD (popcntL (m + d) mk) [] ∧
      ((popcntL (m + d) mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL (m + d) mk) []))
    (hfast : checkOppTradeTableFastByW m d W k l0_min l0_max hasEdge dfByW dfSByW tbl = true) :
    checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true := by
  unfold checkOppTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact ⟨(min_le_left _ _).trans hW, (min_le_left _ _).trans hW⟩
  · rw [if_neg hW] at hf
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hf di hdi)
    exact ⟨(min_le_right _ _).trans (exactMaxT_le_of_checkByW (m + d) d _ wS (tbl.getD wS 0) dfByW dfSByW hcovW h1.1),
           (min_le_right _ _).trans (exactMaxT_le_of_checkByW (m + d) d _ wS (tbl.getD wS 0) dfByW dfSByW hcovW h1.2)⟩

private def df_11_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36, 38, 48, 49, 50, 51], [64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102, 128, 129, 130, 131, 132, 134, 136, 137, 140, 144], [145, 146, 147, 152, 153, 192, 193, 194, 195, 196, 198, 200, 201, 204, 256, 257, 258, 259, 260, 262, 264, 265, 268, 272, 273], [274, 275, 280, 281, 288, 289, 290, 291, 292, 294, 304, 305, 306, 307, 384, 385, 386, 387, 388, 390, 392, 393, 396, 400, 401], [402, 403, 408, 409, 512, 513, 514, 515, 516, 518, 520, 521, 524, 528, 529, 530, 531, 536, 537, 544, 545, 546, 547, 548, 550], [560, 561, 562, 563, 576, 577, 578, 579, 580, 582, 584, 585, 588, 608, 609, 610, 611, 612, 614, 768, 769, 770, 771, 772, 774], [776, 777, 780, 784, 785, 786, 787, 792, 793, 800, 801, 802, 803, 804, 806, 816, 817, 818, 819, 1024, 1026, 1028, 1030, 1032, 1036], [1040, 1042, 1048, 1056, 1058, 1060, 1062, 1072, 1074, 1088, 1090, 1092, 1094, 1096, 1100, 1120, 1122, 1124, 1126, 1152, 1154, 1156, 1158, 1160, 1164], [1168, 1170, 1176, 1216, 1218, 1220, 1222, 1224, 1228, 1536, 1538, 1540, 1542, 1544, 1548, 1552, 1554, 1560, 1568, 1570, 1572, 1574, 1584, 1586, 1600], [1602, 1604, 1606, 1608, 1612, 1632, 1634, 1636, 1638, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2072, 2073, 2080, 2081, 2084, 2096, 2097, 2112], [2113, 2116, 2120, 2121, 2124, 2144, 2145, 2148, 2176, 2177, 2180, 2184, 2185, 2188, 2192, 2193, 2200, 2201, 2240, 2241, 2244, 2248, 2249, 2252, 2304], [2305, 2308, 2312, 2313, 2316, 2320, 2321, 2328, 2329, 2336, 2337, 2340, 2352, 2353, 2432, 2433, 2436, 2440, 2441, 2444, 2448, 2449, 2456, 2457, 3072], [3076, 3080, 3084, 3088, 3096, 3104, 3108, 3120, 3136, 3140, 3144, 3148, 3168, 3172, 3200, 3204, 3208, 3212, 3216, 3224, 3264, 3268, 3272, 3276]]
private def dfByW_11_1 : List (List ℕ) := [[0], [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048], [3, 6, 9, 12, 17, 18, 24, 33, 34, 36, 48, 65, 66, 68, 72, 96, 129, 130, 132, 136, 144, 192, 257, 258, 260, 264, 272, 288, 384, 513, 514, 516, 520, 528, 544, 576, 768, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1536, 2049, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 3072], [19, 25, 35, 38, 49, 50, 67, 70, 73, 76, 97, 98, 100, 131, 134, 137, 140, 145, 146, 152, 193, 194, 196, 200, 259, 262, 265, 268, 273, 274, 280, 289, 290, 292, 304, 385, 386, 388, 392, 400, 515, 518, 521, 524, 529, 530, 536, 545, 546, 548, 560, 577, 578, 580, 584, 608, 769, 770, 772, 776, 784, 800, 1030, 1036, 1042, 1048, 1058, 1060, 1072, 1090, 1092, 1096, 1120, 1154, 1156, 1160, 1168, 1216, 1538, 1540, 1544, 1552, 1568, 1600, 2057, 2060, 2065, 2072, 2081, 2084, 2096, 2113, 2116, 2120, 2144, 2177, 2180, 2184, 2192, 2240, 2305, 2308, 2312, 2320, 2336, 2432, 3076, 3080, 3088, 3104, 3136, 3200], [51, 99, 102, 147, 153, 195, 198, 201, 204, 275, 281, 291, 294, 305, 306, 387, 390, 393, 396, 401, 402, 408, 531, 537, 547, 550, 561, 562, 579, 582, 585, 588, 609, 610, 612, 771, 774, 777, 780, 785, 786, 792, 801, 802, 804, 816, 1062, 1074, 1094, 1100, 1122, 1124, 1158, 1164, 1170, 1176, 1218, 1220, 1224, 1542, 1548, 1554, 1560, 1570, 1572, 1584, 1602, 1604, 1608, 1632, 2073, 2097, 2121, 2124, 2145, 2148, 2185, 2188, 2193, 2200, 2241, 2244, 2248, 2313, 2316, 2321, 2328, 2337, 2340, 2352, 2433, 2436, 2440, 2448, 3084, 3096, 3108, 3120, 3140, 3144, 3168, 3204, 3208, 3216, 3264], [307, 403, 409, 563, 611, 614, 787, 793, 803, 806, 817, 818, 1126, 1222, 1228, 1574, 1586, 1606, 1612, 1634, 1636, 2201, 2249, 2252, 2329, 2353, 2441, 2444, 2449, 2456, 3148, 3172, 3212, 3224, 3268, 3272], [819, 1638, 2457, 3276]]
private def dfSByW_11_1 : List (List ℕ) := [[0], [1], [3, 9, 17, 33, 65, 129, 257, 513, 2049], [19, 25, 35, 49, 67, 73, 97, 131, 137, 145, 193, 259, 265, 273, 289, 385, 515, 521, 529, 545, 577, 769, 2057, 2065, 2081, 2113, 2177, 2305], [51, 99, 147, 153, 195, 201, 275, 281, 291, 305, 387, 393, 401, 531, 537, 547, 561, 579, 585, 609, 771, 777, 785, 801, 2073, 2097, 2121, 2145, 2185, 2193, 2241, 2313, 2321, 2337, 2433], [307, 403, 409, 563, 611, 787, 793, 803, 817, 2201, 2249, 2329, 2353, 2441, 2449], [819, 2457]]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private lemma cov_11_1 : ∀ mk : ℕ, mk < 1 <<< 12 → isDfreeMask 12 1 mk = true → ∃ c ∈ df_11_1, mk ∈ c :=
  dfree_cover_of_tree 12 1 df_11_1 (by decide +kernel)
private lemma covW_11_1 : ∀ mk : ℕ, mk < 1 <<< 12 → isDfreeMask 12 1 mk = true →
    mk ∈ dfByW_11_1.getD (popcntL 12 mk) [] ∧
    ((popcntL 12 mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW_11_1.getD (popcntL 12 mk) []) :=
  covByW_of_cov 12 1 df_11_1 dfByW_11_1 dfSByW_11_1 cov_11_1 (by decide +kernel)

private abbrev sTT := checkSameTradeTable
private abbrev oTT := checkOppTradeTable
private abbrev cST := @checkSameTradeTable_of_fastByW
private abbrev cOT := @checkOppTradeTable_of_fastByW

lemma s0 : sTT 11 1 6 1 1 1 [6, 5, 5, 4, 4, 2, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s1 : sTT 11 1 6 2 1 1 [6, 5, 5, 4, 4, 2, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s2 : sTT 11 1 6 3 1 1 [6, 4, 3, 3, 1, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s3 : sTT 11 1 6 4 1 1 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s4 : sTT 11 1 6 5 1 1 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s5 : sTT 11 1 6 6 1 1 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s6 : sTT 11 1 6 7 1 1 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s7 : sTT 11 1 6 8 1 1 [6, 2, 2, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s8 : sTT 11 1 6 9 1 1 [6, 1, 0, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s9 : sTT 11 1 6 10 1 1 [6, 0, 0, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s10 : sTT 11 1 6 1 1 2 [6, 6, 6, 6, 6, 6, 6] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s11 : sTT 11 1 6 2 1 2 [6, 5, 5, 4, 4, 2, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s12 : sTT 11 1 6 2 1 3 [6, 5, 5, 4, 4, 2, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s13 : sTT 11 1 6 3 1 2 [6, 4, 4, 3, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s14 : sTT 11 1 6 3 1 3 [6, 5, 4, 4, 4, 1, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s15 : sTT 11 1 6 4 1 2 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s16 : sTT 11 1 6 3 1 4 [6, 5, 4, 4, 4, 1, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s17 : sTT 11 1 6 4 1 3 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s18 : sTT 11 1 6 5 1 2 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s19 : sTT 11 1 6 4 1 4 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s20 : sTT 11 1 6 5 1 3 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s21 : sTT 11 1 6 6 1 2 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s22 : sTT 11 1 6 4 1 5 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s23 : sTT 11 1 6 5 1 4 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s24 : sTT 11 1 6 6 1 3 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s25 : sTT 11 1 6 7 1 2 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s26 : sTT 11 1 6 5 1 5 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s27 : sTT 11 1 6 6 1 4 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s28 : sTT 11 1 6 7 1 3 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s29 : sTT 11 1 6 8 1 2 [6, 2, 2, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s30 : sTT 11 1 6 5 1 6 [6, 4, 4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s31 : sTT 11 1 6 6 1 5 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s32 : sTT 11 1 6 7 1 4 [6, 3, 2, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s33 : sTT 11 1 6 8 1 3 [6, 2, 2, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)
lemma s34 : sTT 11 1 6 9 1 2 [6, 1, 0, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ dfByW_11_1 dfSByW_11_1 _ covW_11_1 (by decide +kernel)

private def zhTbls_1_6 : List (List ℕ) := [[6, 6, 6, 6, 6, 6, 6], [6, 5, 5, 4, 4, 2, 0], [6, 5, 5, 4, 4, 2, 0], [6, 4, 3, 3, 1, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 2, 2, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0]]
private def st2cA_1_6 (a0 t0 : ℕ) : List ℕ := match a0, t0 with
  | 2, 2 => [6, 5, 5, 4, 4, 2, 0]
  | 3, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 4 => [6, 4, 3, 3, 1, 0, 0]
  | 5, 4 => [6, 4, 4, 3, 2, 0, 0]
  | 5, 5 => [6, 3, 2, 1, 0, 0, 0]
  | 6, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 6, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 6 => [6, 3, 2, 1, 0, 0, 0]
  | 7, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 10 => [6, 1, 0, 0, 0, 0, 0]
  | _, _ => [6, 6, 6, 6, 6, 6, 6]
private def st2cY_1_6 (a0 t0 : ℕ) : List ℕ := match a0, t0 with
  | 2, 2 => [6, 6, 6, 6, 6, 6, 6]
  | 3, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 3 => [6, 5, 5, 4, 4, 2, 0]
  | 4, 4 => [6, 4, 4, 3, 2, 0, 0]
  | 5, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 5, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 6, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 9 => [6, 2, 2, 0, 0, 0, 0]
  | 10, 10 => [6, 1, 0, 0, 0, 0, 0]
  | _, _ => [6, 6, 6, 6, 6, 6, 6]

private lemma ok_zh_chk_1_6 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk ≤ 10) :
    checkSameTradeTable 11 1 6 kk 1 1 (zhTbls_1_6.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 ∨ kk = 7 ∨ kk = 8 ∨ kk = 9 ∨ kk = 10 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9

private lemma ok_st2c_chk_1_6 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 ≤ 10) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    checkSameTradeTable 11 1 6 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_1_6 a0 t0) = true ∧
    checkSameTradeTable 11 1 6 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_1_6 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 ∨ a0 = 8 ∨ a0 = 9 ∨ a0 = 10 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s0, s10⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s1, s11⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s11, s12⟩
    · exact ⟨s2, s13⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s13, s14⟩
    · exact ⟨s3, s15⟩
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s14, s16⟩
    · exact ⟨s15, s17⟩
    · exact ⟨s4, s18⟩
  · have ht : t0 = 5 ∨ t0 = 6 ∨ t0 = 7 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s17, s19⟩
    · exact ⟨s18, s20⟩
    · exact ⟨s5, s21⟩
  · have ht : t0 = 5 ∨ t0 = 6 ∨ t0 = 7 ∨ t0 = 8 := by omega
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨s19, s22⟩
    · exact ⟨s20, s23⟩
    · exact ⟨s21, s24⟩
    · exact ⟨s6, s25⟩
  · have ht : t0 = 6 ∨ t0 = 7 ∨ t0 = 8 ∨ t0 = 9 := by omega
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨s23, s26⟩
    · exact ⟨s24, s27⟩
    · exact ⟨s25, s28⟩
    · exact ⟨s7, s29⟩
  · have ht : t0 = 6 ∨ t0 = 7 ∨ t0 = 8 ∨ t0 = 9 ∨ t0 = 10 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨s26, s30⟩
    · exact ⟨s27, s31⟩
    · exact ⟨s28, s32⟩
    · exact ⟨s29, s33⟩
    · exact ⟨s8, s34⟩

lemma main : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  ⟨ok_zh_chk_1_6, ok_st2c_chk_1_6⟩

end H10R1Ch_H4_H1_s1_TT1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  H10R1Ch_H4_H1_s1_TT1.main
