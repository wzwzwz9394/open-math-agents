import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1

namespace Erdos556EvenH4R1H3R1H4Split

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

private def FiniteEngines : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 ≤ k → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 ≤ k → k ≤ 2 * d + 2 → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) ∧
      (d = 1 → (3 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → 5 * (S.card + T.card) ≤ 4 * L) ∧
      (d = 2 → (3 : ZMod L) ∉ D → (4 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) ≤ 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)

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

private def Top1PeelAndKonig : Prop :=
  -- (1) Exact non-strict Top-1 Core (`F1-Exact`: `phi1 <= D * e` -> 2-connected core with strict `u_min < D * deg`)
  (∀ (D a b u_min : ℕ), 1 ≤ D → D < u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u ≤ D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u ≤ D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  -- (2) Exact Integer-Floor Peeling (`F14-Exact`)
  (∀ (a b W0 p T0 : ℕ), 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ w : Fin a ⊕ Fin b → ℕ, (∀ v, w v ≤ W0) →
      T0 ≤ bipEdgesIn G Finset.univ + ∑ v : Fin a ⊕ Fin b, w v →
      (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
      ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
        T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
        ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v) ∧
  -- (3) Bipartite Konig Matching / Vertex-Cover Theorem
  (∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
      (∀ e ∈ M, G.Adj (Sum.inl e.1) (Sum.inr e.2)) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ x : Fin a, ∀ y : Fin b, G.Adj (Sum.inl x) (Sum.inr y) → x ∈ CA ∨ y ∈ CY) ∧
      CA.card + CY.card = M.card) ∧
  -- (4) Iterative Degree Peeling for Case-I layers
  (∀ (a b t : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    1 ≤ t →
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      bipEdgesIn G Finset.univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card))

/- ### Auxiliary Computable Functions for Micro-Cycle Engines (`H1`, `H2`) -/

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1) == 0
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
        if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def diffWinMask (L m sm tm : ℕ) : ℕ :=
  (List.range (m - 3)).foldl (fun acc j =>
    let r := j + 1
    let hit := (List.range L).any fun s =>
      ((sm >>> s) &&& 1 == 1) && ((tm >>> ((s + L - r) % L)) &&& 1 == 1)
    if hit then acc ||| (1 <<< j) else acc) 0

private def exactKneserR2Forb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
  let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
  let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (p1 == 0 || (mk &&& 1 == 1))
  let t1s := df1.filter fun mk => popcntL L1 mk == q1
  let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (p2 == 0 || (mk &&& 1 == 1))
  let t2s := df2.filter fun mk => popcntL L2 mk == q2
  let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffWinMask L1 m sm tm).eraseDups
  let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffWinMask L2 m sm tm).eraseDups
  w1s.all fun m1 =>
    w2s.all fun m2 =>
      (List.range (m - 3)).any fun j =>
        let r := j + 1
        let r2 := m - 2 - r
        ((m1 >>> j) &&& 1 == 1) && (1 ≤ r2) && (r2 ≤ m - 3) && ((m2 >>> (r2 - 1)) &&& 1 == 1)

private def singleVertexCKVal (m d W0 : ℕ) : ℕ :=
  match m, d, W0 with
  | 6, 1, 2 => 20
  | 6, 1, 3 => 19
  | 6, 2, 2 => 20
  | 7, 1, 2 => 24
  | 7, 1, 3 => 24
  | 7, 1, 4 => 24
  | 7, 2, 2 => 27
  | 7, 2, 3 => 23
  | 8, 1, 2 => 37
  | 8, 1, 3 => 30
  | 8, 1, 4 => 28
  | 8, 2, 2 => 35
  | 8, 2, 3 => 28
  | 8, 2, 4 => 28
  | 9, 1, 2 => 44
  | 9, 1, 3 => 36
  | 9, 1, 4 => 34
  | 9, 2, 2 => 41
  | 9, 2, 3 => 32
  | 9, 2, 4 => 32
  | _, _, _ => eCSharp m d

private def edgeCKVal (m wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, lo, hi with
  | 5, 2, 2 => 14
  | 6, 1, 3 => 16
  | 6, 2, 3 => 0
  | 6, 3, 3 => 0
  | 7, 1, 3 => 21
  | 7, 2, 3 => 20
  | 7, 3, 3 => 19
  | 7, 1, 4 => 20
  | 7, 2, 4 => 20
  | 7, 3, 4 => 0
  | 7, 4, 4 => 0
  | 8, 3, 4 => 24
  | 8, 4, 4 => 24
  | _, _, _ => eCSharp m 1

private def crossGhlmCKVal (m delta wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, delta, lo, hi with
  | 6, 3, 1, 2 => 17
  | 6, 3, 2, 2 => 14
  | 7, 4, 1, 2 => 20
  | 7, 4, 2, 2 => 16
  | 8, 4, 1, 2 => 25
  | 8, 4, 2, 2 => 20
  | 8, 4, 1, 3 => 23
  | 9, 4, 1, 4 => 26
  | 9, 4, 2, 4 => 24
  | _, _, _, _ => eCSharp m 1

/- ### Engine Specifications `H1` and `H2` -/

private def TradeoffsAndTwoCycleMicro : Prop :=
  -- (1) Universal finite-`ZMod L` bitmask reflection bound `exactMaxT`
  (∀ (L d : ℕ) [NeZero L], 2 ≤ L → 1 ≤ d →
    ∀ (forb : ℕ → Bool) (S T : Finset (ZMod L)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∀ s ∈ S, ∀ t ∈ T, forb (s - t).val = false) →
      T.card ≤ exactMaxT L d forb S.card) ∧
  -- (2) Universal finite-`ZMod` `r = 2` Kneser window incompatibility `exactKneserR2Forb`
  (∀ (m d1 d2 : ℕ) [NeZero (m + d1)] [NeZero (m + d2)], 5 ≤ m → 1 ≤ d1 → 1 ≤ d2 →
    ∀ (S1 T1 : Finset (ZMod (m + d1))) (S2 T2 : Finset (ZMod (m + d2))),
      (∀ x ∈ S1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → x + (t : ZMod (m + d1)) ∉ S1) →
      (∀ y ∈ T1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → y + (t : ZMod (m + d1)) ∉ T1) →
      (∀ x ∈ S2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → x + (t : ZMod (m + d2)) ∉ S2) →
      (∀ y ∈ T2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → y + (t : ZMod (m + d2)) ∉ T2) →
      exactKneserR2Forb m d1 d2 S1.card T1.card S2.card T2.card = true →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ m - 3 ∧
        (∃ s1 ∈ S1, ∃ t1 ∈ T1, s1 - t1 = (r : ZMod (m + d1))) ∧
        (∃ s2 ∈ S2, ∃ t2 ∈ T2, s2 - t2 = ((m - 2 - r : ℕ) : ZMod (m + d2)))) ∧
  -- (3) Exact `m = 5` joint two-cycle bound: `e(C_1) + e(C_2) + e_{12} <= 38`
  (∀ G : SimpleGraph (Fin 12 ⊕ Fin 12),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ i : Fin 6, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
      (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    ¬ (cycleGraph 10 ⊑ G) →
    (Finset.univ.filter fun p : Fin 12 × Fin 12 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 38) ∧
  -- (4) Exact `d1 = d2 = 1` two-cycle cross bounds for `m ∈ {6, 7, 8}`: `e_{12} <= 14, 16, 22`
  (∀ (m : ℕ) (_hm : m = 6 ∨ m = 7 ∨ m = 8),
    let L := m + 1
    let cap := if m = 6 then 14 else if m = 7 then 16 else 22
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ cap)

private def exactDmax (m d : ℕ) : ℕ :=
  exactMaxT (m + d) d (fun _ => false) 0

private def svBoundMicro (m d W0 : ℕ) : ℕ :=
  if m = 5 ∧ d = 1 then 16
  else if d = 1 ∨ d = 2 then singleVertexCKVal m d W0
  else eCSharp m d

private def R1Micro (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ exactDmax m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ) (eC : ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    eC ≤ svBoundMicro m d W0 ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v) ∧
    (d = 1 → m ≤ 8 → ∀ x y, R.Adj x y →
      (edgeCKVal m (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal m (w x) (w y)) ∧
    (d = 1 → 6 ≤ m → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        eC ≤ crossGhlmCKVal m delta (w x) (w y)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x)) ∧
    (∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))

private def Close714Helpers : Prop :=
  (Top2CoreEngine → JacksonVZ →
  ∀ {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ} {u1 : Fin 19 ⊕ Fin 18 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0) →
    ∀ (cn ds4 ds3 bonus : ℕ) (no22 : Bool),
      ((cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
       (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
       (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true)) →
      ∀ {K1 S24 N0 E4 : Finset (Fin 19 ⊕ Fin 18)},
        (no22 = true → ∀ u v, R.Adj u v → u ∈ K1 → v ∈ K1 → w u = 2 → w v = 2 → False) →
        S24 ⊆ K1 → N0 ⊆ K1 → Disjoint S24 N0 → Disjoint E4 K1 →
        ((S24.card ≤ 3 * E4.card ∧ bonus = 0) ∨
         (cn = 59217 ∧ ((N0.card = 4 ∧ 11 ≤ S24.card ∧ 2 ≤ E4.card ∧ bonus = (S24.card - 8) * 3275) ∨
                        (N0.card = 5 ∧ 16 ≤ S24.card ∧ 4 ≤ E4.card ∧ bonus = (S24.card - 12) * 3275) ∨
                        (N0.card = 6 ∧ S24.card = 19 ∧ 6 ≤ E4.card ∧ bonus = 6550)))) →
        (((∀ a ∈ S24, a.isLeft) ∧ (∀ y ∈ N0, y.isRight) ∧ (∀ x ∈ E4, x.isRight)) ∨
         ((∀ a ∈ S24, a.isRight) ∧ (∀ y ∈ N0, y.isLeft) ∧ (∀ x ∈ E4, x.isLeft))) →
        (∀ a ∈ S24, ∀ y ∈ K1, R.Adj a y → y ∈ N0) →
        (∀ v ∈ K1, 4 ≤ (K1.filter (R.Adj v)).card) →
        (∀ v ∈ K1, w v ≤ 2) → (∀ v ∈ S24, w v = 2) → (∀ y ∈ N0, w y = 0) →
        (∀ y ∈ N0, cn ≤ u1 y) → (S24.card * (cn - 20000 - ds4) + bonus ≤ ∑ v ∈ S24, u1 v) →
        (∀ v ∈ K1 \ S24, (w v = 0 → cn - ds4 ≤ u1 v) ∧ (w v = 1 → cn - 10000 - ds4 ≤ u1 v) ∧ (w v = 2 → cn - 20000 - ds3 ≤ u1 v)) →
        (∀ v ∈ K1 \ S24, (∃ z ∈ K1, R.Adj v z ∧ w z = 2) → (w v = 0 → cn ≤ u1 v) ∧ (w v = 1 → cn - 10000 ≤ u1 v)) →
        (∀ v ∈ K1, u1 v ≤ cn) →
        phi2 K1 u1 < 10000 * bipEdgesIn R K1 →
        (N0.card - 2) * (cn - 40001) < S24.card * (40001 - (cn - 20000 - ds4)) → False) ∧
  (∀ {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w u1 u2 : Fin 19 ⊕ Fin 18 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0) →
    ∀ (cn ds4 ds3 B0 B1 : ℕ),
      ((cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ B0 = 67474 ∧ B1 = 0) ∨
       (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
       (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104)) →
      ∀ {K2 S5 B N4 E4 S34 S24 S2r : Finset (Fin 19 ⊕ Fin 18)},
        K2 = S5 ∪ B → Disjoint S5 B → S5.card = 5 → 13 ≤ B.card → B.card ≤ 19 →
        ((∀ a ∈ S5, a.isLeft) ∧ (∀ y ∈ B, y.isRight) ∨ (∀ a ∈ S5, a.isRight) ∧ (∀ y ∈ B, y.isLeft)) →
        (∀ y ∈ B, 5 ≤ (S5.filter (R.Adj y)).card) →
        (∀ u ∈ K2, ∀ v ∈ K2, R.Adj u v → w u = 4 → w v = 0) →
        (∀ y ∈ N4, ∃ x, R.Adj x y ∧ w x = 4) →
        (∀ v ∈ K2, (w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                   (w v = 1 → (if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v)) →
        (∀ v ∈ K2, 40001 ≤ u2 v) → (∀ v ∈ K2, u2 v ≤ u1 v) → (∀ v ∈ K2, u2 v ≤ cn) →
        ((∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ B0 + B1) →
        (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ B1) →
        (cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card) →
        (cn = 59217 → ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ 1176 * S2r.card) →
        (cn = 59217 → S24.card ≤ 3 * E4.card) →
        (cn = 59217 → (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4.card ≤ 37) →
        (cn = 59217 → 4 * S34.card + S34.card + S24.card + S2r.card + E4.card + (K2.filter fun v => w v = 1).card ≤ 37) →
        phi2 K2 u2 < 10000 * bipEdgesIn R K2 → False) ∧
  (∀ {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w u1 u2 : Fin 19 ⊕ Fin 18 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0) →
    ∀ (cn ds4 ds3 B0 B1 : ℕ),
      ((cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
       (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) ∨
       (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ B0 = 69951 ∧ B1 = 0)) →
      ∀ {K2 S6 B N4 E4 S34 S24 S2r : Finset (Fin 19 ⊕ Fin 18)},
        K2 = S6 ∪ B → Disjoint S6 B → S6.card = 6 → 9 ≤ B.card → B.card ≤ 19 →
        ((∀ a ∈ S6, a.isLeft) ∧ (∀ y ∈ B, y.isRight) ∨ (∀ a ∈ S6, a.isRight) ∧ (∀ y ∈ B, y.isLeft)) →
        (∀ y ∈ B, 5 ≤ (S6.filter (R.Adj y)).card) →
        (∀ a ∈ S6, 5 ≤ (B.filter (R.Adj a)).card) →
        (∀ y ∈ N4, ∃ x, R.Adj x y ∧ w x = 4) →
        (∀ v ∈ K2, (w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                   (w v = 1 → (if cn = 58378 then cn - 10000 - ds3 else if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v)) →
        (∀ v ∈ K2, 40001 ≤ u2 v) → (∀ v ∈ K2, u2 v ≤ u1 v) → (∀ v ∈ K2, u2 v ≤ cn) →
        ((∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ B0 + B1) →
        (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ B1) →
        (cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card) →
        (cn = 59217 → ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ 1176 * S2r.card) →
        (cn = 59217 → (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4.card ≤ 37 ∧ S24.card ≤ 3 * E4.card ∧ S34.card ≤ 7) →
        (cn = 58378 → ∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v) ≤ 9993 * S34.card + 1623 * S24.card) →
        (cn = 58378 → ((K2.filter fun v => w v = 0) ∩ N4).card ≤ 2 * (E4.card + S34.card) ∧ 5 * S34.card + 3 * E4.card ≤ 37 ∧ (K2.filter fun v => w v = 0).card + E4.card + S34.card + S24.card ≤ 37) →
        (cn = 58378 → ∀ u ∈ K2, ∀ v ∈ K2, R.Adj u v → 2 ≤ w u → 2 ≤ w v → False) →
        phi2 K2 u2 < 10000 * bipEdgesIn R K2 → False)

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
private def checkExactMaxTLe (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ)) : Bool :=
  dfC.all fun cs => cs.all fun sm =>
    if popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1)) then
      let allowedT := (List.range L).foldl (fun acc t =>
        let ok := (List.range L).all fun s =>
          if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
        if ok then acc ||| (1 <<< t) else acc) 0
      dfC.all fun ct => ct.all fun tm =>
        if (tm &&& allowedT) == tm then decide (popcntL L tm ≤ bound) else true
    else true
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
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  have hall_sub : ∀ mk ∈ allDfree, ∃ c ∈ dfC, mk ∈ c := by
    intro mk hmk; rw [List.mem_filter, List.mem_range] at hmk
    exact hcov mk hmk.1 hmk.2
  refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
  rw [List.mem_filter] at hsm
  obtain ⟨cs, hcs, hsm_c⟩ := hall_sub sm hsm.1
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk cs hcs) sm hsm_c
  rw [if_pos hsm.2] at h1
  refine max_le hbest ?_
  refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
  obtain ⟨ct, hct, htm_c⟩ := hall_sub tm htm
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ct hct) tm htm_c
  split_ifs with hok
  · rw [if_pos hok, decide_eq_true_eq] at h2; exact max_le hb h2
  · exact hb
private def checkSameTradeTableFast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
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
        checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
private lemma checkSameTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkSameTradeTableFast m d W k l0_min l0_max dfC tbl = true) :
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
    exact (min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1)
private def checkOppTradeTableFast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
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
        checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC &&
        checkExactMaxTLe L (fun r => forb ((L - r) % L)) wS (tbl.getD wS 0) dfC
private lemma checkOppTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkOppTradeTableFast m d W k l0_min l0_max hasEdge dfC tbl = true) :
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
    exact ⟨(min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1.1),
           (min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1.2)⟩
private lemma cycle_of_path_and_cherry {V : Type*} {G : SimpleGraph V}
    {x y z : V} (hxz : G.Adj x z) (hzy : G.Adj z y) (j : ℕ) (hj : 1 ≤ j)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * j) (hz_not : z ∉ P.support) :
    cycleGraph (2 * (j + 1)) ⊑ G := by
  have hsup_len : P.support.length = 2 * j + 1 := by rw [SimpleGraph.Walk.length_support, hlen]
  let Q : G.Walk z y := SimpleGraph.Walk.cons hxz.symm P
  have hQ_path : Q.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hP, hz_not⟩
  have hQ_len : Q.length = 2 * (j + 1) - 1 := by
    simp only [Q, SimpleGraph.Walk.length_cons, hlen]; omega
  exact cycle_of_path_and_adj hzy (j + 1) (by omega) Q hQ_path hQ_len
private def checkCherryJ1Table (m d : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h)
    decide (exactMaxT L d forb wS ≤ tbl.getD wS 0)
private lemma cherry_j1_of_table {a b m d : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (tbl : List ℕ) (hchk : checkCherryJ1Table m d tbl = true)
    {x y z : Fin a ⊕ Fin b} (hxy : x ≠ y) (hxz : R.Adj x z) (hzy : R.Adj z y)
    (hwx : w x < tbl.length) :
    w y ≤ tbl.getD (w x) 0 := by
  have hsame : x.isLeft = y.isLeft := by
    rcases hRb x z hxz with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;>
    rcases hRb z y hzy with ⟨hz2, hy⟩ | ⟨hz2, hy⟩ <;>
    cases x <;> cases y <;> cases z <;> simp at hx hz hz2 hy ⊢
  have hP : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * 1 := by
    refine ⟨SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzy SimpleGraph.Walk.nil), ?_, rfl⟩
    simp [SimpleGraph.Walk.isPath_def, hxz.ne, hzy.ne, hxy]
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h)
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hdec⟩ := hfr; rw [List.mem_range] at hdh
    rw [decide_eq_true_eq] at hdec
    exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hdec, hP⟩
  have h2 := decide_eq_true_eq.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
  exact h1.trans h2
private def checkCherryJ1TableFast (m d : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h)
    checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
private lemma checkCherryJ1Table_of_fast (m d : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkCherryJ1TableFast m d dfC tbl = true) :
    checkCherryJ1Table m d tbl = true := by
  unfold checkCherryJ1Table; rw [List.all_eq_true]; intro wS hwS; rw [decide_eq_true_eq]
  exact exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov (List.all_eq_true.mp hfast wS hwS)
private def checkK23Forb (m d w0 : ℕ) : Bool :=
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
  decide (exactMaxT L d forb w0 < w0)
private def checkK23ForbFast (m d w0 : ℕ) (dfC : List (List ℕ)) : Bool :=
  if w0 = 0 then false
  else
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    checkExactMaxTLe L forb w0 (w0 - 1) dfC
private lemma checkK23Forb_of_fast (m d w0 : ℕ) (dfC : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkK23ForbFast m d w0 dfC = true) :
    checkK23Forb m d w0 = true := by
  unfold checkK23ForbFast at hfast
  by_cases h0 : w0 = 0
  · rw [if_pos h0] at hfast; cases hfast
  · rw [if_neg h0] at hfast
    unfold checkK23Forb; rw [decide_eq_true_eq]
    have hle := exactMaxT_le_of_check (m + d) d _ w0 (w0 - 1) dfC hcov hfast
    omega
private lemma zarankiewicz_k23_bound {a b m d w0 delta : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (hchk : checkK23Forb m d w0 = true)
    (S N : Finset (Fin a ⊕ Fin b))
    (hSside : ∀ x ∈ S, ∀ y ∈ S, x.isLeft = y.isLeft)
    (hSw : ∀ x ∈ S, w x = w0)
    (hSdeg : ∀ x ∈ S, delta ≤ (N.filter (R.Adj x)).card) :
    delta * (delta - 1) * S.card ≤ 2 * N.card * (N.card - 1) := by
  have hno3 : ∀ z1 ∈ N, ∀ z2 ∈ N, z1 ≠ z2 →
      (S.filter fun x => R.Adj x z1 ∧ R.Adj x z2).card ≤ 2 := by
    intro z1 _ z2 _ hz12
    by_contra hgt; push_neg at hgt
    obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rw [Finset.mem_filter] at hx1 hx2 hx3
    have hneq_z : ∀ x ∈ S, x ≠ z1 ∧ x ≠ z2 := fun x hx => by
      have hsame := hSside x hx x1 hx1.1
      constructor
      · intro h; subst h; rcases hRb x1 x hx1.2.1 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
      · intro h; subst h; rcases hRb x1 x hx1.2.2 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
    have hP1 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 1 := by
      refine ⟨SimpleGraph.Walk.cons hx1.2.1 (SimpleGraph.Walk.cons hx2.2.1.symm SimpleGraph.Walk.nil), ?_, rfl⟩
      simp [SimpleGraph.Walk.isPath_def, hx1.2.1.ne, hx2.2.1.ne.symm, h12]
    have hP2 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 2 := by
      refine ⟨SimpleGraph.Walk.cons hx1.2.1 (SimpleGraph.Walk.cons hx3.2.1.symm
        (SimpleGraph.Walk.cons hx3.2.2 (SimpleGraph.Walk.cons hx2.2.2.symm SimpleGraph.Walk.nil))), ?_, rfl⟩
      have h1z1 := (hneq_z x1 hx1.1).1; have h1z2 := (hneq_z x1 hx1.1).2
      have h2z1 := (hneq_z x2 hx2.1).1; have h2z2 := (hneq_z x2 hx2.1).2
      have h3z1 := (hneq_z x3 hx3.1).1; have h3z2 := (hneq_z x3 hx3.1).2
      simp [SimpleGraph.Walk.isPath_def, h12, h13, h23, h12.symm, h13.symm, h23.symm, hz12, h1z1, h1z2, h2z1, h2z2, h3z1, h3z2,
        h1z1.symm, h1z2.symm, h2z1.symm, h2z2.symm, h3z1.symm, h3z2.symm, hz12.symm]
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    have hle : w x2 ≤ exactMaxT L d forb (w x1) := by
      refine htrade x1 x2 h12 (hSside x1 hx1.1 x2 hx2.1) forb ?_
      intro r _ hfr; dsimp only [forb] at hfr
      rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hdec⟩ := hfr; rw [List.mem_range] at hdh
      rw [decide_eq_true_eq] at hdec
      rcases hdec with h1 | h1 | h2 | h2
      · exact ⟨m + dh, by omega, by omega, 1, le_refl 1, Or.inl h1, hP1⟩
      · exact ⟨m + dh, by omega, by omega, 1, le_refl 1, Or.inr h1, hP1⟩
      · exact ⟨m + dh, by omega, by omega, 2, by omega, Or.inl h2, hP2⟩
      · exact ⟨m + dh, by omega, by omega, 2, by omega, Or.inr h2, hP2⟩
    rw [hSw x1 hx1.1, hSw x2 hx2.1] at hle
    have hlt := decide_eq_true_eq.mp hchk
    dsimp only [L, forb] at hle hlt; omega
  let T := (S ×ˢ N.offDiag).filter fun t => R.Adj t.1 t.2.1 ∧ R.Adj t.1 t.2.2
  have hlower : delta * (delta - 1) * S.card ≤ T.card := by
    have h1 : T.card = ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    rw [h1]
    calc delta * (delta - 1) * S.card = ∑ _ ∈ S, delta * (delta - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.offDiag_card]
        have hd := hSdeg x hx
        have h1' : delta * (delta - 1) ≤ (N.filter (R.Adj x)).card * ((N.filter (R.Adj x)).card - 1) :=
          Nat.mul_le_mul hd (Nat.sub_le_sub_right hd 1)
        have h2' : (N.filter (R.Adj x)).card * (N.filter (R.Adj x)).card - (N.filter (R.Adj x)).card =
            (N.filter (R.Adj x)).card * ((N.filter (R.Adj x)).card - 1) := by
          cases hn : (N.filter (R.Adj x)).card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        omega
  have hupper : T.card ≤ 2 * (N.card * (N.card - 1)) := by
    have h1 : T.card = ∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    calc (∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card)
        ≤ ∑ _ ∈ N.offDiag, 2 := Finset.sum_le_sum fun p hp =>
          hno3 p.1 (Finset.mem_offDiag.mp hp).1 p.2 (Finset.mem_offDiag.mp hp).2.1 (Finset.mem_offDiag.mp hp).2.2
      _ = N.offDiag.card * 2 := by simp
      _ = 2 * (N.card * (N.card - 1)) := by
        rw [Finset.offDiag_card, mul_comm]
        have : N.card * N.card - N.card = N.card * (N.card - 1) := by
          cases hn : N.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        rw [this]
  exact (hlower.trans hupper).trans_eq (mul_assoc 2 N.card (N.card - 1)).symm
private lemma top2_subcore_on_K {aR bR D u_min : ℕ}
    (ht2 : Top2CoreEngine)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hD : 1 ≤ D) (hu_2D : 2 * D ≤ u_min)
    (K : Finset (Fin aR ⊕ Fin bR)) (hK3 : 3 ≤ K.card)
    (u : Fin aR ⊕ Fin bR → ℕ)
    (hu_ge : ∀ v ∈ K, u_min ≤ u v)
    (hphi : phi2 K u < D * bipEdgesIn R K) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR), K' ⊆ K ∧ 4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K' u < D * bipEdgesIn R K' ∧
      ∀ v ∈ K', u_min < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, _, _⟩ := extract_bip_sub R hRb K
  let uH : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card ⊕
           Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card → ℕ := fun z => u (emb z).1
  have hphiH : phi2 Finset.univ uH = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin _ ⊕ Fin _, uH z) = ∑ v ∈ K, u v :=
      Finset.sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
        (fun _ _ _ _ h => emb.injective (Subtype.ext h))
        (fun v hv => ⟨emb.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
    have himg : (Finset.univ.offDiag.image fun p => uH p.1 + uH p.2) = K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩; refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩; simp only [uH, emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 Finset.univ uH < D * bipEdgesIn H Finset.univ := by rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphi
  obtain ⟨S, hS4, hSc, hS2c, hS3c, hSphi, hSdeg⟩ :=
    ht2.1 D _ _ u_min hD hu_2D (by omega) H hHb uH (fun z => hu_ge (emb z).1 (emb z).2) hphiH_lt
  let K' : Finset (Fin aR ⊕ Fin bR) := S.image fun z => (emb z).1
  have hK'sub : K' ⊆ K := fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (emb z).2
  have hinj_e : Function.Injective (fun z => (emb z).1) := fun _ _ h => emb.injective (Subtype.ext h)
  have hK'card : K'.card = S.card := Finset.card_image_of_injective S hinj_e
  let iso : H.induce (S : Set _) ≃g R.induce (K' : Set _) :=
    { toFun := fun z => ⟨(emb z.1).1, Finset.mem_image_of_mem _ z.2⟩
      invFun := fun v => ⟨emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩, by
        obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
        have hz_eq : emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩ = z := emb.injective (by rw [emb.apply_symm_apply]; exact Subtype.ext hzv.symm)
        rwa [hz_eq]⟩
      left_inv := fun z => Subtype.ext (emb.symm_apply_apply z.1)
      right_inv := fun v => by apply Subtype.ext; change (emb (emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩)).1 = v.1; rw [emb.apply_symm_apply]
      map_rel_iff' := fun {z1 z2} => (hadj z1.1 z2.1).symm }
  have hphiK' : phi2 K' u = phi2 S uH := by
    unfold phi2
    have hsum : (∑ v ∈ K', u v) = ∑ z ∈ S, uH z := by rw [Finset.sum_image (fun _ _ _ _ h => hinj_e h)]
    have himg : (K'.offDiag.image fun p => u p.1 + u p.2) = S.offDiag.image (fun p => uH p.1 + uH p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hv1; obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hv2
        exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun t => (emb t).1) h)⟩, rfl⟩
      · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨Finset.mem_image_of_mem _ hz1, Finset.mem_image_of_mem _ hz2, fun h => hne (hinj_e h)⟩, rfl⟩
    rw [hsum, himg]
  have hEK' : bipEdgesIn R K' = bipEdgesIn H S := by
    symm; unfold bipEdgesIn
    have haR_pos : 0 < aR := by
      by_cases h0 : (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card = 0
      · exfalso; obtain ⟨z⟩ := hSc.nonempty; cases hz1 : z.1 with
        | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_univ _⟩) (by simp [h0])
        | inr y => have hyS : Sum.inr y ∈ S := by rw [← hz1]; exact Finset.mem_coe.mp z.2
                   have h1 := hSdeg (Sum.inr y) hyS
                   obtain ⟨w, hw⟩ := Finset.card_pos.mp (by by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at h1; omega : 0 < (S.filter (H.Adj (Sum.inr y))).card)
                   rw [Finset.mem_filter] at hw; rcases hHb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩
                   · cases hl
                   · cases w with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_univ _⟩) (by simp [h0]) | inr _ => cases hl
      · obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card); exact Nat.pos_of_ne_zero (fun ha => Fin.elim0 (ha ▸ x))
    have hbR_pos : 0 < bR := by
      by_cases h0 : (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card = 0
      · exfalso; obtain ⟨z⟩ := hSc.nonempty; cases hz1 : z.1 with
        | inr y => exact absurd (Finset.card_pos.mpr ⟨y, Finset.mem_univ _⟩) (by simp [h0])
        | inl x => have hxS : Sum.inl x ∈ S := by rw [← hz1]; exact Finset.mem_coe.mp z.2
                   have h1 := hSdeg (Sum.inl x) hxS
                   obtain ⟨w, hw⟩ := Finset.card_pos.mp (by by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at h1; omega : 0 < (S.filter (H.Adj (Sum.inl x))).card)
                   rw [Finset.mem_filter] at hw; rcases hHb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩
                   · cases w with | inr y => exact absurd (Finset.card_pos.mpr ⟨y, Finset.mem_univ _⟩) (by simp [h0]) | inl _ => cases hr
                   · cases hr
      · obtain ⟨y, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card); exact Nat.pos_of_ne_zero (fun hb => Fin.elim0 (hb ▸ y))
    let fA : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card → Fin aR := fun x =>
      match (emb (Sum.inl x)).1 with | Sum.inl a => a | Sum.inr _ => ⟨0, haR_pos⟩
    let fY : Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card → Fin bR := fun y =>
      match (emb (Sum.inr y)).1 with | Sum.inr b => b | Sum.inl _ => ⟨0, hbR_pos⟩
    have hfA_eq : ∀ x, (emb (Sum.inl x)).1 = Sum.inl (fA x) := fun x => by
      dsimp only [fA]; cases h : (emb (Sum.inl x)).1 with
      | inl a => rfl
      | inr _ => exfalso; have := (hisL (Sum.inl x)).mpr rfl; rw [h] at this; cases this
    have hfY_eq : ∀ y, (emb (Sum.inr y)).1 = Sum.inr (fY y) := fun y => by
      dsimp only [fY]; cases h : (emb (Sum.inr y)).1 with
      | inr b => rfl
      | inl _ => exfalso; have := (hisL (Sum.inr y)).mp (by rw [h]; rfl); cases this
    refine Finset.card_bij (fun q _ => (fA q.1, fY q.2)) ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [← hfA_eq q.1]; exact Finset.mem_image_of_mem _ hq.2.1
      · rw [← hfY_eq q.2]; exact Finset.mem_image_of_mem _ hq.2.2.1
      · rw [← hfA_eq q.1, ← hfY_eq q.2]; exact (hadj _ _).mp hq.2.2.2
    · intro q1 _ q2 _ h
      have h1 : Sum.inl (fA q1.1) = (Sum.inl (fA q2.1) : Fin aR ⊕ Fin bR) := congrArg Sum.inl (congrArg Prod.fst h)
      have h2 : Sum.inr (fY q1.2) = (Sum.inr (fY q2.2) : Fin aR ⊕ Fin bR) := congrArg Sum.inr (congrArg Prod.snd h)
      rw [← hfA_eq, ← hfA_eq] at h1; rw [← hfY_eq, ← hfY_eq] at h2
      exact Prod.ext (Sum.inl.inj (hinj_e h1)) (Sum.inr.inj (hinj_e h2))
    · intro p hp; rw [Finset.mem_filter] at hp
      obtain ⟨z1, hz1, hz1v⟩ := Finset.mem_image.mp hp.2.1; obtain ⟨z2, hz2, hz2v⟩ := Finset.mem_image.mp hp.2.2.1
      cases z1 with
      | inr y => exfalso; have := (hisL (Sum.inr y)).mp (by rw [hz1v]; rfl); cases this
      | inl x1 => cases z2 with
        | inl x => exfalso; have := (hisL (Sum.inl x)).mpr rfl; rw [hz2v] at this; cases this
        | inr y2 =>
          refine ⟨(x1, y2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2, (hadj _ _).mpr (by rw [hz1v, hz2v]; exact hp.2.2.2)⟩, ?_⟩
          exact Prod.ext (Sum.inl.inj ((hfA_eq x1).symm.trans hz1v)) (Sum.inr.inj ((hfY_eq y2).symm.trans hz2v))
  refine ⟨K', hK'sub, by omega, ?_, ?_, ?_, by rw [hphiK', hEK']; exact hSphi, ?_⟩
  · haveI : Nonempty (K' : Set (Fin aR ⊕ Fin bR)) := ⟨iso (Classical.choice hSc.nonempty)⟩
    refine ⟨fun u v => ?_⟩; obtain ⟨P⟩ := hSc (iso.symm u) (iso.symm v)
    exact ⟨(P.map iso.toHom).copy (iso.apply_symm_apply u) (iso.apply_symm_apply v)⟩
  · intro x
    haveI : Nonempty ↑{z : (K' : Set (Fin aR ⊕ Fin bR)) | z ≠ x} := by
      obtain ⟨⟨z, hz⟩⟩ := (hS2c (iso.symm x)).nonempty
      exact ⟨⟨iso z, fun h => hz ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    obtain ⟨P⟩ := hS2c (iso.symm x) ⟨iso.symm u, fun h => hu (iso.symm.injective h)⟩ ⟨iso.symm v, fun h => hv (iso.symm.injective h)⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x} →g (R.induce (K' : Set _)).induce {z | z ≠ x} :=
      { toFun := fun ⟨z, hz⟩ => ⟨iso z, fun h => hz ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro x y hxy
    have hxy' : iso.symm x ≠ iso.symm y := fun h => hxy (iso.symm.injective h)
    haveI : Nonempty ↑{z : (K' : Set (Fin aR ⊕ Fin bR)) | z ≠ x ∧ z ≠ y} := by
      obtain ⟨⟨z, hz1, hz2⟩⟩ := (hS3c (iso.symm x) (iso.symm y) hxy').nonempty
      exact ⟨⟨iso z, fun h => hz1 ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h)), fun h => hz2 ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩⟩
    refine ⟨fun ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ => ?_⟩
    obtain ⟨P⟩ := hS3c (iso.symm x) (iso.symm y) hxy'
      ⟨iso.symm u, fun h => hu1 (iso.symm.injective h), fun h => hu2 (iso.symm.injective h)⟩
      ⟨iso.symm v, fun h => hv1 (iso.symm.injective h), fun h => hv2 (iso.symm.injective h)⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x ∧ z ≠ iso.symm y} →g (R.induce (K' : Set _)).induce {z | z ≠ x ∧ z ≠ y} :=
      { toFun := fun z => ⟨iso z.1, fun h => z.2.1 ((iso.symm_apply_apply z.1).symm.trans (congrArg (fun q => iso.symm q) h)), fun h => z.2.2 ((iso.symm_apply_apply z.1).symm.trans (congrArg (fun q => iso.symm q) h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro v hv; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv; have hdeg := hSdeg z hz
    have heq : (K'.filter (R.Adj (emb z).1)).card = (S.filter (H.Adj z)).card := by
      refine Finset.card_bij (fun w hw => emb.symm ⟨w, hK'sub (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw.1
        rw [emb.symm_apply_apply]; exact ⟨hq, (hadj z q).mpr hw.2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val (emb.symm.injective h)
      · intro q hq; rw [Finset.mem_filter] at hq
        exact ⟨(emb q).1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq.1, (hadj z q).mp hq.2⟩, emb.symm_apply_apply q⟩
    rw [heq]; exact hdeg

lemma close_case2_voss7 {a b : ℕ} (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin a ⊕ Fin b)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin a ⊕ Fin b)}
    (hKc : (R.induce (K : Set (Fin a ⊕ Fin b))).Connected)
    (hK2c : ∀ x : (K : Set (Fin a ⊕ Fin b)), ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected)
    (hdeg5 : ∀ v ∈ K, 5 ≤ (K.filter (R.Adj v)).card)
    (hmin7 : 7 ≤ min (Finset.univ.filter fun x : Fin a => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin b => Sum.inr y ∈ K).card) : False := by
  obtain ⟨H, emb, hadj, _, hHb, _, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  have hdegA : ∀ x, 5 ≤ (Finset.univ.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := fun x => by
    have h1 := hdeg5 (emb (Sum.inl x)).1 (emb (Sum.inl x)).2; rw [← hdegH (Sum.inl x)] at h1
    have hle : (Finset.univ.filter fun q => H.Adj (Sum.inl x) q).card ≤ (Finset.univ.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card :=
      Finset.card_le_card_of_injOn (fun q => match q with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩)
        (fun q hq => by rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; cases q with | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h | inr y => exact ⟨Finset.mem_univ _, hq.2⟩)
        (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases q1 with | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => cases q2 with | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => exact congrArg Sum.inr h)
    omega
  have hdegB : ∀ y, 5 ≤ (Finset.univ.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := fun y => by
    have h1 := hdeg5 (emb (Sum.inr y)).1 (emb (Sum.inr y)).2; rw [← hdegH (Sum.inr y)] at h1
    have hle : (Finset.univ.filter fun q => H.Adj (Sum.inr y) q).card ≤ (Finset.univ.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card :=
      Finset.card_le_card_of_injOn (fun q => match q with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩)
        (fun q hq => by rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; cases q with | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h | inl x => exact ⟨Finset.mem_univ _, hq.2.symm⟩)
        (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases q1 with | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => cases q2 with | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => exact congrArg Sum.inl h)
    omega
  obtain ⟨k, hk7, hcyc⟩ := hjvz.2 7 _ _ (by omega) (by omega) (by omega) H hHb hH2c hdegA hdegB
  have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1, fun h => (hadj _ _).mp h⟩, fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
  exact hRf k hk7 (hcyc.trans hHR)
private lemma card_univ_isLeft (a b : ℕ) : (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isLeft).card = a := by
  calc (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isLeft).card
      = (Finset.univ : Finset (Fin a)).card :=
        (Finset.card_bij (fun (i : Fin a) _ => (Sum.inl i : Fin a ⊕ Fin b))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h)
          (fun v hv => by cases v with | inl i => exact ⟨i, Finset.mem_univ _, rfl⟩ | inr _ => simp at hv)).symm
    _ = a := by simp
private lemma card_univ_isRight (a b : ℕ) : (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isRight).card = b := by
  calc (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isRight).card
      = (Finset.univ : Finset (Fin b)).card :=
        (Finset.card_bij (fun (j : Fin b) _ => (Sum.inr j : Fin a ⊕ Fin b))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h)
          (fun v hv => by cases v with | inr j => exact ⟨j, Finset.mem_univ _, rfl⟩ | inl _ => simp at hv)).symm
    _ = b := by simp


lemma complete_bip_paths_714 {R : SimpleGraph (Fin 19 ⊕ Fin 18)}
    (A B : Finset (Fin 19 ⊕ Fin 18)) (hdisj : Disjoint A B)
    (hadj : ∀ x ∈ A, ∀ y ∈ B, R.Adj x y) :
    ∀ k : ℕ, 1 ≤ k → k ≤ A.card → k + 1 ≤ B.card →
      ∀ y1 ∈ B, ∀ y2 ∈ B, y1 ≠ y2 →
        ∃ P : R.Walk y1 y2, P.IsPath ∧ P.length = 2 * k ∧ ∀ v ∈ P.support, v ∈ A ∪ B := by
  intro k
  induction k generalizing A B with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hA hB y1 hy1 y2 hy2 hne
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      refine ⟨Walk.cons (hadj x hx y1 hy1).symm (Walk.cons (hadj x hx y2 hy2) Walk.nil), ?_, rfl, ?_⟩
      · rw [Walk.isPath_def]; simp [hne, (hadj x hx y1 hy1).ne.symm, (hadj x hx y2 hy2).ne]
      · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
        · exact Finset.mem_union_right _ hy1
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ hy2
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hB2 : 0 < ((B.erase y1).erase y2).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hB2
      have hzy2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
      have hz1 := Finset.mem_erase.mp (Finset.mem_erase.mp hz).2
      have hzy1 : z ≠ y1 := hz1.1
      have hzB : z ∈ B := hz1.2
      obtain ⟨Q, hQp, hQl, hQsup⟩ := ih (A.erase x) (B.erase y1)
        (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj)
        (fun a ha b hb => hadj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
        (by omega) (by rw [Finset.card_erase_of_mem hx]; omega) (by rw [Finset.card_erase_of_mem hy1]; omega)
        z (Finset.mem_erase.mpr ⟨hzy1, hzB⟩) y2 (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩) hzy2
      have hxQ : x ∉ Q.support := fun h => by
        rcases Finset.mem_union.mp (hQsup x h) with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase h2)
      have hy1Q : y1 ∉ Q.support := fun h => by
        rcases Finset.mem_union.mp (hQsup y1 h) with h1 | h2
        · exact Finset.disjoint_right.mp hdisj hy1 (Finset.mem_of_mem_erase h1)
        · exact (Finset.mem_erase.mp h2).1 rfl
      refine ⟨Walk.cons (hadj x hx y1 hy1).symm (Walk.cons (hadj x hx z hzB) Q), ?_, ?_, ?_⟩
      · rw [Walk.isPath_def] at hQp ⊢
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨(hadj x hx y1 hy1).ne.symm, hy1Q⟩, hxQ, hQp⟩
      · simp [hQl]; omega
      · intro v hv; simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | rfl | hQ
        · exact Finset.mem_union_right _ hy1
        · exact Finset.mem_union_left _ hx
        · rcases Finset.mem_union.mp (hQsup v hQ) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h1)
          · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h2)
lemma paths_len10_6_big_714 {R : SimpleGraph (Fin 19 ⊕ Fin 18)}
    (S6 B : Finset (Fin 19 ⊕ Fin 18)) (hdisj : Disjoint S6 B)
    (hS6 : S6.card = 6) (hB9 : 9 ≤ B.card) (hB19 : B.card ≤ 19)
    (hdegB : ∀ y ∈ B, 5 ≤ (S6.filter (R.Adj y)).card)
    (y1 y2 : Fin 19 ⊕ Fin 18) (hy1 : y1 ∈ B) (hy2 : y2 ∈ B) (hne : y1 ≠ y2) :
    ∀ j : ℕ, j < 5 → ∃ P : R.Walk y1 y2, P.IsPath ∧ P.length = 2 * (j + 1) := by
  let B' := (B.erase y1).erase y2
  have hB' : B'.card = B.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
  let miss : (Fin 19 ⊕ Fin 18) → ℕ := fun x => (B'.filter fun y => ¬ R.Adj x y).card
  have hsum_miss : ∑ x ∈ S6, miss x ≤ B'.card := by
    have hswap : ∑ x ∈ S6, (B'.filter fun y => ¬ R.Adj x y).card = ∑ y ∈ B', (S6.filter fun x => ¬ R.Adj y x).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases h : R.Adj x y <;> simp [h, show R.Adj y x ↔ R.Adj x y from R.adj_comm y x]
    rw [hswap]
    have h1 : ∀ y ∈ B', (S6.filter fun x => ¬ R.Adj y x).card ≤ 1 := fun y hy => by
      have hyB : y ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have htot := Finset.card_filter_add_card_filter_not (s := S6) (p := R.Adj y)
      have := hdegB y hyB; omega
    calc ∑ y ∈ B', (S6.filter fun x => ¬ R.Adj y x).card ≤ ∑ _y ∈ B', 1 := Finset.sum_le_sum h1
      _ = B'.card := by simp
  obtain ⟨xmax, hxmax, hxmax_ge⟩ := Finset.exists_max_image S6 miss (Finset.card_pos.mp (by omega))
  let S5 := S6.erase xmax
  have hS5_card : S5.card = 5 := by rw [Finset.card_erase_of_mem hxmax, hS6]
  obtain ⟨x2m, hx2m, hx2m_ge⟩ := Finset.exists_max_image S5 miss (Finset.card_pos.mp (by omega))
  have hcn : ∀ u ∈ S5, ∀ v ∈ S5, u ≠ v →
      (if u = x2m ∨ v = x2m then 3 else 4) ≤ (B'.filter fun z => R.Adj u z ∧ R.Adj v z).card := by
    intro u hu v hv huv
    have hu6 : u ∈ S6 := Finset.mem_of_mem_erase hu
    have hv6 : v ∈ S6 := Finset.mem_of_mem_erase hv
    have hum : u ≠ xmax := (Finset.mem_erase.mp hu).1
    have hvm : v ≠ xmax := (Finset.mem_erase.mp hv).1
    have hcompl : B' \ (B'.filter fun z => R.Adj u z ∧ R.Adj v z) ⊆ (B'.filter fun z => ¬ R.Adj u z) ∪ (B'.filter fun z => ¬ R.Adj v z) := by
      intro z hz; rw [Finset.mem_sdiff, Finset.mem_filter] at hz
      by_cases h1 : R.Adj u z
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz.1, fun h2 => hz.2 ⟨hz.1, h1, h2⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz.1, h1⟩)
    have hcd := Finset.card_le_card hcompl
    have hun := Finset.card_union_le (B'.filter fun z => ¬ R.Adj u z) (B'.filter fun z => ¬ R.Adj v z)
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z => R.Adj u z ∧ R.Adj v z) B')
    by_cases h2 : u = x2m ∨ v = x2m
    · rw [if_pos h2]
      have hsub3 : ({u, v, xmax} : Finset _) ⊆ S6 := by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
      have h3 := Finset.sum_le_sum_of_subset (f := miss) hsub3
      rw [Finset.sum_insert (by simp [huv, hum]), Finset.sum_insert (by simp [hvm]), Finset.sum_singleton] at h3
      have hm1 := hxmax_ge u hu6; have hm2 := hxmax_ge v hv6
      dsimp only [miss] at h3 hm1 hm2 hsum_miss; omega
    · rw [if_neg h2]; push_neg at h2
      have h2m6 : x2m ∈ S6 := Finset.mem_of_mem_erase hx2m
      have h2mm : x2m ≠ xmax := (Finset.mem_erase.mp hx2m).1
      have hsub4 : ({u, v, x2m, xmax} : Finset _) ⊆ S6 := by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
      have h4 := Finset.sum_le_sum_of_subset (f := miss) hsub4
      rw [Finset.sum_insert (by simp [huv, h2.1, hum]), Finset.sum_insert (by simp [h2.2, hvm]), Finset.sum_insert (by simp [h2mm]), Finset.sum_singleton] at h4
      have hm1 := hx2m_ge u hu; have hm2 := hx2m_ge v hv; have hm3 := hxmax_ge x2m h2m6
      dsimp only [miss] at h4 hm1 hm2 hm3 hsum_miss; omega
  have hS5_y1 : 4 ≤ (S5.filter (R.Adj y1)).card := by
    have hsub : S6.filter (R.Adj y1) ⊆ insert xmax (S5.filter (R.Adj y1)) := fun v hv => by
      rw [Finset.mem_filter] at hv; by_cases hvm : v = xmax
      · rw [hvm]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvm, hv.1⟩, hv.2⟩)
    have := Finset.card_le_card hsub; have := Finset.card_insert_le xmax (S5.filter (R.Adj y1)); have := hdegB y1 hy1; omega
  have hS5_y2 : 4 ≤ (S5.filter (R.Adj y2)).card := by
    have hsub : S6.filter (R.Adj y2) ⊆ insert xmax (S5.filter (R.Adj y2)) := fun v hv => by
      rw [Finset.mem_filter] at hv; by_cases hvm : v = xmax
      · rw [hvm]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvm, hv.1⟩, hv.2⟩)
    have := Finset.card_le_card hsub; have := Finset.card_insert_le xmax (S5.filter (R.Adj y2)); have := hdegB y2 hy2; omega
  obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp (by omega : 0 < (S5.filter (R.Adj y1)).card)
  have ha1 : a1 ∈ S5 := (Finset.mem_filter.mp ha1f).1
  have hy1a1 : R.Adj y1 a1 := (Finset.mem_filter.mp ha1f).2
  have ha5_pos : 0 < ((S5.filter (R.Adj y2)).erase a1).card := by
    have := Finset.pred_card_le_card_erase (s := S5.filter (R.Adj y2)) (a := a1); omega
  obtain ⟨a5, ha5f⟩ := Finset.card_pos.mp ha5_pos
  have ha51 : a5 ≠ a1 := (Finset.mem_erase.mp ha5f).1
  have ha5 : a5 ∈ S5 := (Finset.mem_filter.mp (Finset.mem_erase.mp ha5f).2).1
  have hy2a5 : R.Adj y2 a5 := (Finset.mem_filter.mp (Finset.mem_erase.mp ha5f).2).2
  have hrem3 : ((S5.erase a1).erase a5).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha51, ha5⟩), Finset.card_erase_of_mem ha1, hS5_card]
  obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp (by omega : 0 < ((S5.erase a1).erase a5).card)
  have ha25 : a2 ≠ a5 := (Finset.mem_erase.mp ha2f).1
  have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2f).2).1
  have ha2 : a2 ∈ S5 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2f).2).2
  have hrem2 : (((S5.erase a1).erase a5).erase a2).card = 2 := by rw [Finset.card_erase_of_mem ha2f, hrem3]
  obtain ⟨a3, ha3f⟩ := Finset.card_pos.mp (by omega : 0 < (((S5.erase a1).erase a5).erase a2).card)
  have ha32 : a3 ≠ a2 := (Finset.mem_erase.mp ha3f).1
  have ha35 : a3 ≠ a5 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3f).2).1
  have ha31 : a3 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha3f).2).2).1
  have ha3 : a3 ∈ S5 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha3f).2).2).2
  have hrem1 : ((((S5.erase a1).erase a5).erase a2).erase a3).card = 1 := by rw [Finset.card_erase_of_mem ha3f, hrem2]
  obtain ⟨a4, ha4f⟩ := Finset.card_pos.mp (by omega : 0 < ((((S5.erase a1).erase a5).erase a2).erase a3).card)
  have ha43 : a4 ≠ a3 := (Finset.mem_erase.mp ha4f).1
  have ha42 : a4 ≠ a2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha4f).2).1
  have ha45 : a4 ≠ a5 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha4f).2).2).1
  have ha41 : a4 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha4f).2).2).2).1
  have ha4 : a4 ∈ S5 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha4f).2).2).2).2
  have hne_SB : ∀ x ∈ S5, ∀ y ∈ B, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hx) (h ▸ hy)
  have hpick4 : ∀ (C1 C2 C3 C4 : Finset (Fin 19 ⊕ Fin 18)),
      3 ≤ C1.card → 3 ≤ C2.card → 3 ≤ C3.card → 3 ≤ C4.card →
      ((4 ≤ C1.card ∧ 4 ≤ C2.card) ∨ (4 ≤ C1.card ∧ 4 ≤ C3.card) ∨ (4 ≤ C1.card ∧ 4 ≤ C4.card) ∨
       (4 ≤ C2.card ∧ 4 ≤ C3.card) ∨ (4 ≤ C2.card ∧ 4 ≤ C4.card) ∨ (4 ≤ C3.card ∧ 4 ≤ C4.card)) →
      ∃ z1 ∈ C1, ∃ z2 ∈ C2, ∃ z3 ∈ C3, ∃ z4 ∈ C4, z1 ≠ z2 ∧ z1 ≠ z3 ∧ z1 ≠ z4 ∧ z2 ≠ z3 ∧ z2 ≠ z4 ∧ z3 ≠ z4 := by
    have h4 : ∀ (A B C D : Finset (Fin 19 ⊕ Fin 18)), 3 ≤ A.card → 3 ≤ B.card → 4 ≤ C.card → 4 ≤ D.card →
        ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := fun A B C D hA hB hC hD => by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := B) (a := a); omega : 0 < (B.erase a).card)
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1; have hbB : b ∈ B := (Finset.mem_erase.mp hb).2
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := C) (a := a); have := Finset.pred_card_le_card_erase (s := C.erase a) (a := b); omega : 0 < ((C.erase a).erase b).card)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1; have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1; have hcC : c ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (s := D) (a := a)
        have := Finset.pred_card_le_card_erase (s := D.erase a) (a := b)
        have := Finset.pred_card_le_card_erase (s := (D.erase a).erase b) (a := c); omega : 0 < (((D.erase a).erase b).erase c).card)
      have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
      have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
      have hdD : d ∈ D := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
      exact ⟨a, ha, b, hbB, c, hcC, d, hdD, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩
    intro C1 C2 C3 C4 h1 h2 h3 h4c hor
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨z3, hz3, z4, hz4, z1, hz1, z2, hz2, h34, h31, h32, h41, h42, h12⟩ := h4 C3 C4 C1 C2 h3 h4c ha hb
      exact ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h12, h31.symm, h41.symm, h32.symm, h42.symm, h34⟩
    · obtain ⟨z2, hz2, z4, hz4, z1, hz1, z3, hz3, h24, h21, h23, h41, h43, h13⟩ := h4 C2 C4 C1 C3 h2 h4c ha hb
      exact ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h21.symm, h13, h41.symm, h23, h24, h43.symm⟩
    · obtain ⟨z2, hz2, z3, hz3, z1, hz1, z4, hz4, h23, h21, h24, h31, h34, h14⟩ := h4 C2 C3 C1 C4 h2 h3 ha hb
      exact ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h21.symm, h31.symm, h14, h23, h24, h34⟩
    · obtain ⟨z1, hz1, z4, hz4, z2, hz2, z3, hz3, h14, h12, h13, h42, h43, h23⟩ := h4 C1 C4 C2 C3 h1 h4c ha hb
      exact ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h12, h13, h14, h23, h42.symm, h43.symm⟩
    · obtain ⟨z1, hz1, z3, hz3, z2, hz2, z4, hz4, h13, h12, h14, h32, h34, h24⟩ := h4 C1 C3 C2 C4 h1 h3 ha hb
      exact ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h12, h13, h14, h32.symm, h24, h34⟩
    · obtain ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h12, h13, h14, h23, h24, h34⟩ := h4 C1 C2 C3 C4 h1 h2 ha hb
      exact ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h12, h13, h14, h23, h24, h34⟩
  intro j hj
  interval_cases j
  · -- j = 0 (len 2)
    have h12 : 0 < (S6.filter fun x => R.Adj y1 x ∧ R.Adj y2 x).card := by
      have hun := Finset.card_union_add_card_inter (S6.filter (R.Adj y1)) (S6.filter (R.Adj y2))
      have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (R.Adj y1) S6) (Finset.filter_subset (R.Adj y2) S6))
      have hi : (S6.filter (R.Adj y1)) ∩ (S6.filter (R.Adj y2)) = S6.filter fun x => R.Adj y1 x ∧ R.Adj y2 x := by ext v; simp [and_left_comm, and_assoc]
      rw [hi] at hun; have := hdegB y1 hy1; have := hdegB y2 hy2; omega
    obtain ⟨xc, hxc⟩ := Finset.card_pos.mp h12; have hxc' := Finset.mem_filter.mp hxc
    exact ⟨Walk.cons hxc'.2.1 (Walk.cons hxc'.2.2.symm Walk.nil), by rw [Walk.isPath_def]; simp [hne, hxc'.2.1.ne, hxc'.2.2.ne.symm], rfl⟩
  · -- j = 1 (len 4): y1 - a1 - z1 - a5 - y2
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by have := hcn a1 ha1 a5 ha5 ha51.symm; split_ifs at this <;> omega : 0 < (B'.filter fun z => R.Adj a1 z ∧ R.Adj a5 z).card)
    have hz1' := Finset.mem_filter.mp hz1
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1
    have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1
    have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    refine ⟨Walk.cons hy1a1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hy2a5.symm Walk.nil))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, ha51.symm,
      (hne_SB a1 ha1 y1 hy1).symm, (hne_SB a1 ha1 z1 hz1B), (hne_SB a1 ha1 y2 hy2),
      (hne_SB a5 ha5 y1 hy1).symm, (hne_SB a5 ha5 z1 hz1B).symm, (hne_SB a5 ha5 y2 hy2)]
  · -- j = 2 (len 6): y1 - a1 - z1 - a2 - z2 - a5 - y2
    have h1 := hcn a1 ha1 a2 ha2 ha21.symm; have h2 := hcn a2 ha2 a5 ha5 ha25
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by split_ifs at h1 <;> omega : 0 < (B'.filter fun z => R.Adj a1 z ∧ R.Adj a2 z).card)
    have hz1' := Finset.mem_filter.mp hz1
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1; have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1; have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := B'.filter fun z => R.Adj a2 z ∧ R.Adj a5 z) (a := z1); split_ifs at h2 <;> omega : 0 < ((B'.filter fun z => R.Adj a2 z ∧ R.Adj a5 z).erase z1).card)
    have hz21 : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1; have hz2' := Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2
    have hz2y2 : z2 ≠ y2 := (Finset.mem_erase.mp hz2'.1).1; have hz2y1 : z2 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).1; have hz2B : z2 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).2
    refine ⟨Walk.cons hy1a1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hz2'.2.1 (Walk.cons hz2'.2.2.symm (Walk.cons hy2a5.symm Walk.nil))))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, hz2y1.symm, hz2y2, hz21.symm, ha21.symm, ha51.symm, ha25,
      (hne_SB a1 ha1 y1 hy1).symm, (hne_SB a1 ha1 z1 hz1B), (hne_SB a1 ha1 z2 hz2B), (hne_SB a1 ha1 y2 hy2),
      (hne_SB a2 ha2 y1 hy1).symm, (hne_SB a2 ha2 z1 hz1B).symm, (hne_SB a2 ha2 z2 hz2B), (hne_SB a2 ha2 y2 hy2),
      (hne_SB a5 ha5 y1 hy1).symm, (hne_SB a5 ha5 z1 hz1B).symm, (hne_SB a5 ha5 z2 hz2B).symm, (hne_SB a5 ha5 y2 hy2)]
  · -- j = 3 (len 8): y1 - a1 - z1 - a2 - z2 - a3 - z3 - a5 - y2
    have h1 := hcn a1 ha1 a2 ha2 ha21.symm; have h2 := hcn a2 ha2 a3 ha3 ha32.symm; have h3 := hcn a3 ha3 a5 ha5 ha35
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by split_ifs at h1 <;> omega : 0 < (B'.filter fun z => R.Adj a1 z ∧ R.Adj a2 z).card)
    have hz1' := Finset.mem_filter.mp hz1
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1; have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1; have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := B'.filter fun z => R.Adj a2 z ∧ R.Adj a3 z) (a := z1); split_ifs at h2 <;> omega : 0 < ((B'.filter fun z => R.Adj a2 z ∧ R.Adj a3 z).erase z1).card)
    have hz21 : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1; have hz2' := Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2
    have hz2y2 : z2 ≠ y2 := (Finset.mem_erase.mp hz2'.1).1; have hz2y1 : z2 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).1; have hz2B : z2 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).2
    obtain ⟨z3, hz3⟩ := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := B'.filter fun z => R.Adj a3 z ∧ R.Adj a5 z) (a := z1)
      have := Finset.pred_card_le_card_erase (s := (B'.filter fun z => R.Adj a3 z ∧ R.Adj a5 z).erase z1) (a := z2)
      split_ifs at h3 <;> omega : 0 < (((B'.filter fun z => R.Adj a3 z ∧ R.Adj a5 z).erase z1).erase z2).card)
    have hz32 : z3 ≠ z2 := (Finset.mem_erase.mp hz3).1; have hz31 : z3 ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3).2).1
    have hz3' := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz3).2).2
    have hz3y2 : z3 ≠ y2 := (Finset.mem_erase.mp hz3'.1).1; have hz3y1 : z3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3'.1).2).1; have hz3B : z3 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3'.1).2).2
    refine ⟨Walk.cons hy1a1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hz2'.2.1 (Walk.cons hz2'.2.2.symm (Walk.cons hz3'.2.1 (Walk.cons hz3'.2.2.symm (Walk.cons hy2a5.symm Walk.nil))))))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, hz2y1.symm, hz2y2, hz21.symm, hz3y1.symm, hz3y2, hz31.symm, hz32.symm,
      ha21.symm, ha31.symm, ha51.symm, ha32.symm, ha25, ha35,
      (hne_SB a1 ha1 y1 hy1).symm, (hne_SB a1 ha1 z1 hz1B), (hne_SB a1 ha1 z2 hz2B), (hne_SB a1 ha1 z3 hz3B), (hne_SB a1 ha1 y2 hy2),
      (hne_SB a2 ha2 y1 hy1).symm, (hne_SB a2 ha2 z1 hz1B).symm, (hne_SB a2 ha2 z2 hz2B), (hne_SB a2 ha2 z3 hz3B), (hne_SB a2 ha2 y2 hy2),
      (hne_SB a3 ha3 y1 hy1).symm, (hne_SB a3 ha3 z1 hz1B).symm, (hne_SB a3 ha3 z2 hz2B).symm, (hne_SB a3 ha3 z3 hz3B), (hne_SB a3 ha3 y2 hy2),
      (hne_SB a5 ha5 y1 hy1).symm, (hne_SB a5 ha5 z1 hz1B).symm, (hne_SB a5 ha5 z2 hz2B).symm, (hne_SB a5 ha5 z3 hz3B).symm, (hne_SB a5 ha5 y2 hy2)]
  · -- j = 4 (len 10): y1 - a1 - z1 - a2 - z2 - a3 - z3 - a4 - z4 - a5 - y2
    have h1 := hcn a1 ha1 a2 ha2 ha21.symm
    have h2 := hcn a2 ha2 a3 ha3 ha32.symm
    have h3 := hcn a3 ha3 a4 ha4 ha43.symm
    have h4 := hcn a4 ha4 a5 ha5 ha45
    have hor : (4 ≤ (B'.filter fun z => R.Adj a1 z ∧ R.Adj a2 z).card ∧ 4 ≤ (B'.filter fun z => R.Adj a2 z ∧ R.Adj a3 z).card) ∨
               (4 ≤ (B'.filter fun z => R.Adj a1 z ∧ R.Adj a2 z).card ∧ 4 ≤ (B'.filter fun z => R.Adj a3 z ∧ R.Adj a4 z).card) ∨
               (4 ≤ (B'.filter fun z => R.Adj a1 z ∧ R.Adj a2 z).card ∧ 4 ≤ (B'.filter fun z => R.Adj a4 z ∧ R.Adj a5 z).card) ∨
               (4 ≤ (B'.filter fun z => R.Adj a2 z ∧ R.Adj a3 z).card ∧ 4 ≤ (B'.filter fun z => R.Adj a3 z ∧ R.Adj a4 z).card) ∨
               (4 ≤ (B'.filter fun z => R.Adj a2 z ∧ R.Adj a3 z).card ∧ 4 ≤ (B'.filter fun z => R.Adj a4 z ∧ R.Adj a5 z).card) ∨
               (4 ≤ (B'.filter fun z => R.Adj a3 z ∧ R.Adj a4 z).card ∧ 4 ≤ (B'.filter fun z => R.Adj a4 z ∧ R.Adj a5 z).card) := by
      by_cases e1 : a1 = x2m
      · subst e1; simp [ha21, ha31, ha41, ha51] at h2 h3 h4; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
      · by_cases e2 : a2 = x2m
        · subst e2; simp [ha32, ha42, ha25.symm] at h3 h4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))))
        · by_cases e3 : a3 = x2m
          · subst e3; simp [e1, e2, ha43, ha35.symm] at h1 h4; exact Or.inr (Or.inr (Or.inl ⟨h1, h4⟩))
          · by_cases e4 : a4 = x2m
            · subst e4; simp [e1, e2, e3] at h1 h2; exact Or.inl ⟨h1, h2⟩
            · simp [e1, e2, e3, e4] at h1 h2; exact Or.inl ⟨h1, h2⟩
    obtain ⟨z1, hz1, z2, hz2, z3, hz3, z4, hz4, h12, h13, h14, h23, h24, h34⟩ :=
      hpick4 _ _ _ _ (by split_ifs at h1 <;> omega) (by split_ifs at h2 <;> omega) (by split_ifs at h3 <;> omega) (by split_ifs at h4 <;> omega) hor
    have hz1' := Finset.mem_filter.mp hz1; have hz2' := Finset.mem_filter.mp hz2; have hz3' := Finset.mem_filter.mp hz3; have hz4' := Finset.mem_filter.mp hz4
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1; have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1; have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    have hz2y2 : z2 ≠ y2 := (Finset.mem_erase.mp hz2'.1).1; have hz2y1 : z2 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).1; have hz2B : z2 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).2
    have hz3y2 : z3 ≠ y2 := (Finset.mem_erase.mp hz3'.1).1; have hz3y1 : z3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3'.1).2).1; have hz3B : z3 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3'.1).2).2
    have hz4y2 : z4 ≠ y2 := (Finset.mem_erase.mp hz4'.1).1; have hz4y1 : z4 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz4'.1).2).1; have hz4B : z4 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz4'.1).2).2
    refine ⟨Walk.cons hy1a1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hz2'.2.1 (Walk.cons hz2'.2.2.symm (Walk.cons hz3'.2.1 (Walk.cons hz3'.2.2.symm (Walk.cons hz4'.2.1 (Walk.cons hz4'.2.2.symm (Walk.cons hy2a5.symm Walk.nil))))))))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, hz2y1.symm, hz2y2, hz3y1.symm, hz3y2, hz4y1.symm, hz4y2,
      h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm,
      ha21.symm, ha31.symm, ha41.symm, ha51.symm, ha32.symm, ha42.symm, ha25, ha43.symm, ha35, ha45,
      (hne_SB a1 ha1 y1 hy1).symm, (hne_SB a1 ha1 z1 hz1B), (hne_SB a1 ha1 z2 hz2B), (hne_SB a1 ha1 z3 hz3B), (hne_SB a1 ha1 z4 hz4B), (hne_SB a1 ha1 y2 hy2),
      (hne_SB a2 ha2 y1 hy1).symm, (hne_SB a2 ha2 z1 hz1B).symm, (hne_SB a2 ha2 z2 hz2B), (hne_SB a2 ha2 z3 hz3B), (hne_SB a2 ha2 z4 hz4B), (hne_SB a2 ha2 y2 hy2),
      (hne_SB a3 ha3 y1 hy1).symm, (hne_SB a3 ha3 z1 hz1B).symm, (hne_SB a3 ha3 z2 hz2B).symm, (hne_SB a3 ha3 z3 hz3B), (hne_SB a3 ha3 z4 hz4B), (hne_SB a3 ha3 y2 hy2),
      (hne_SB a4 ha4 y1 hy1).symm, (hne_SB a4 ha4 z1 hz1B).symm, (hne_SB a4 ha4 z2 hz2B).symm, (hne_SB a4 ha4 z3 hz3B).symm, (hne_SB a4 ha4 z4 hz4B), (hne_SB a4 ha4 y2 hy2),
      (hne_SB a5 ha5 y1 hy1).symm, (hne_SB a5 ha5 z1 hz1B).symm, (hne_SB a5 ha5 z2 hz2B).symm, (hne_SB a5 ha5 z3 hz3B).symm, (hne_SB a5 ha5 z4 hz4B).symm, (hne_SB a5 ha5 y2 hy2)]


private def missCount5 (m : List ℕ) (y : ℕ) : ℕ := (m.filter (· == y)).length
private def insertYDesc (m : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | h :: t => if Nat.ble (missCount5 m h) (missCount5 m x) then x :: h :: t else h :: insertYDesc m x t
private def sortYDesc (m : List ℕ) : List ℕ :=
  [0, 1, 2, 3, 4].foldr (insertYDesc m) []
private def idxOfB (x : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 10
  | h :: t, i => if h == x then i else idxOfB x t (i + 1)
private def yRank (ys : List ℕ) (x : ℕ) : ℕ := idxOfB x ys 0
private def pickMinRank (ys : List ℕ) (m : List ℕ) (cands : List ℕ) : ℕ :=
  cands.foldl (fun best a => if Nat.blt (yRank ys (m.getD a 5)) (yRank ys (m.getD best 5)) then a else best) (cands.getD 0 0)
private def pickMaxRank (ys : List ℕ) (m : List ℕ) (cands : List ℕ) : ℕ :=
  cands.foldl (fun best a => if Nat.blt (yRank ys (m.getD best 5)) (yRank ys (m.getD a 5)) then a else best) (cands.getD 0 0)
private def listNodupB (xs : List ℕ) : Bool :=
  (List.range xs.length).all fun i =>
    (List.range xs.length).all fun j =>
      !(Nat.blt i j) || xs.getD i 99 != xs.getD j 99
private lemma inj_of_listNodupB {xs : List ℕ} (h : listNodupB xs = true)
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (heq : xs.getD i 0 = xs.getD j 0) : i = j := by
  dsimp only [listNodupB] at h
  have hgd : ∀ k, k < xs.length → xs.getD k 99 = xs.getD k 0 := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    have hltb : Nat.blt i j = true := Nat.blt_eq.mpr hlt
    rw [hltb, hgd i hi, hgd j hj, heq] at h1; simp at h1
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj)) i (List.mem_range.mpr hi)
    have hltb : Nat.blt j i = true := Nat.blt_eq.mpr hlt
    rw [hltb, hgd i hi, hgd j hj, heq] at h1; simp at h1
private def solveMiss6 (m : List ℕ) : List ℕ × List ℕ :=
  let ys := sortYDesc m
  let y0 := ys.getD 0 0; let y1 := ys.getD 1 1; let y2 := ys.getD 2 2; let y3 := ys.getD 3 3; let y4 := ys.getD 4 4
  if missCount5 m y0 + missCount5 m y1 == 6 then
    let m0 := [0, 1, 2, 3, 4, 5].filter (fun a => m.getD a 5 == y0)
    let m1 := [0, 1, 2, 3, 4, 5].filter (fun a => m.getD a 5 == y1)
    let a0 := m1.getD 0 0; let a1 := m1.getD 1 1
    let a4 := m0.getD 0 2; let a5 := m0.getD 1 3
    let rest := [0, 1, 2, 3, 4, 5].filter (fun a => a != a0 && a != a1 && a != a4 && a != a5)
    ([a0, a1, rest.getD 0 4, rest.getD 1 5, a4, a5], [y0, y2, y3, y4, y1])
  else
    let c1 := [0, 1, 2, 3, 4, 5].filter (fun a => m.getD a 5 != y0 && m.getD a 5 != y1)
    let a1 := pickMaxRank ys m c1
    let c0 := [0, 1, 2, 3, 4, 5].filter (fun a => a != a1 && m.getD a 5 != y0)
    let a0 := pickMinRank ys m c0
    let c2 := [0, 1, 2, 3, 4, 5].filter (fun a => a != a0 && a != a1 && m.getD a 5 != y1 && m.getD a 5 != y2)
    let a2 := pickMinRank ys m c2
    let c3 := [0, 1, 2, 3, 4, 5].filter (fun a => a != a0 && a != a1 && a != a2 && m.getD a 5 != y2 && m.getD a 5 != y3)
    let a3 := pickMinRank ys m c3
    let c4 := [0, 1, 2, 3, 4, 5].filter (fun a => a != a0 && a != a1 && a != a2 && a != a3 && m.getD a 5 != y3 && m.getD a 5 != y4)
    let a4 := pickMinRank ys m c4
    let c5 := [0, 1, 2, 3, 4, 5].filter (fun a => a != a0 && a != a1 && a != a2 && a != a3 && a != a4)
    let a5 := c5.getD 0 0
    ([a0, a1, a2, a3, a4, a5], [y0, y1, y2, y3, y4])
private def checkP10_6 (m : List ℕ) (sol : List ℕ × List ℕ) : Bool :=
  let A := sol.1; let Y := sol.2
  A.length == 6 && Y.length == 5 &&
  A.all (fun x => Nat.blt x 6) && Y.all (fun y => Nat.blt y 5) &&
  listNodupB A && listNodupB Y &&
  (List.range 5).all (fun j =>
    let aj := A.getD j 0; let aj1 := A.getD (j + 1) 0; let yj := Y.getD j 0
    m.getD aj 5 != yj && m.getD aj1 5 != yj)
private def findPath6Go (m : List ℕ) (v : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, cur, pA, pY => if cur == v then some (pA.reverse, pY.reverse) else none
  | 1, cur, pA, pY =>
    match [0, 1, 2, 3, 4].find? (fun y => !(pY.contains y) && m.getD cur 5 != y && m.getD v 5 != y) with
    | some y => some ((v :: pA).reverse, (y :: pY).reverse)
    | none => none
  | k + 2, cur, pA, pY =>
    ([0, 1, 2, 3, 4].filter (fun y => !(pY.contains y) && m.getD cur 5 != y)).findSome? fun y =>
      ([0, 1, 2, 3, 4, 5].filter (fun nxt => nxt != v && !(pA.contains nxt) && m.getD nxt 5 != y)).findSome? fun nxt =>
        findPath6Go m v (k + 1) nxt (nxt :: pA) (y :: pY)
private def checkPk_6 (m : List ℕ) (u v k : ℕ) (opt : Option (List ℕ × List ℕ)) : Bool :=
  match opt with
  | none => false
  | some (A, Y) =>
    A.length == k + 1 && Y.length == k &&
    A.getD 0 9 == u && A.getD k 9 == v &&
    A.all (fun x => Nat.blt x 6) && Y.all (fun y => Nat.blt y 5) &&
    listNodupB A && listNodupB Y &&
    (List.range k).all (fun j =>
      let aj := A.getD j 0; let aj1 := A.getD (j + 1) 0; let yj := Y.getD j 0
      m.getD aj 5 != yj && m.getD aj1 5 != yj)
private def rangeFrom (lo hi : ℕ) : List ℕ :=
  (List.range (hi - lo)).map (· + lo)
private lemma mem_rangeFrom {x lo hi : ℕ} (h1 : lo ≤ x) (h2 : x < hi) : x ∈ rangeFrom lo hi := by
  dsimp only [rangeFrom]
  exact List.mem_map.mpr ⟨x - lo, List.mem_range.mpr (by omega), by omega⟩
private def checkOneMiss6 (a b c d e f : ℕ) : Bool :=
  let ml := [a, b, c, d, e, f]
  !((List.range 5).all fun y => Nat.ble (missCount5 ml y) 4) ||
  (let sol := solveMiss6 ml
   let u := sol.1.getD 0 0
   let v := sol.1.getD 5 0
   checkP10_6 ml sol &&
   checkPk_6 ml u v 2 (findPath6Go ml v 2 u [u] []) &&
   checkPk_6 ml u v 3 (findPath6Go ml v 3 u [u] []) &&
   checkPk_6 ml u v 4 (findPath6Go ml v 4 u [u] []))
private def checkMiss6_abcd (a b c d : ℕ) : Bool :=
  (rangeFrom d 6).all fun e => (rangeFrom e 6).all fun f => checkOneMiss6 a b c d e f
private def checkMiss6_abc (a b c : ℕ) : Bool :=
  (rangeFrom c 6).all fun d => checkMiss6_abcd a b c d
private def checkMiss6_ab (a b : ℕ) : Bool :=
  (rangeFrom b 6).all fun c => checkMiss6_abc a b c
private def checkMiss6_a (a : ℕ) : Bool :=
  (rangeFrom a 6).all fun b => checkMiss6_ab a b
private lemma of_checkMiss6_abcd {a b c d e f : ℕ} (h : checkMiss6_abcd a b c d = true)
    (hde : d ≤ e) (hef : e ≤ f) (hf : f < 6) : checkOneMiss6 a b c d e f = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h e (mem_rangeFrom hde (by omega))) f (mem_rangeFrom hef hf)
private lemma of_checkMiss6_abc {a b c d e f : ℕ} (h : checkMiss6_abc a b c = true)
    (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hf : f < 6) : checkOneMiss6 a b c d e f = true :=
  of_checkMiss6_abcd (List.all_eq_true.mp h d (mem_rangeFrom hcd (by omega))) hde hef hf
private lemma of_checkMiss6_ab {a b c d e f : ℕ} (h : checkMiss6_ab a b = true)
    (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hf : f < 6) : checkOneMiss6 a b c d e f = true :=
  of_checkMiss6_abc (List.all_eq_true.mp h c (mem_rangeFrom hbc (by omega))) hcd hde hef hf
private lemma of_checkMiss6_a {a b c d e f : ℕ} (h : checkMiss6_a a = true)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hf : f < 6) : checkOneMiss6 a b c d e f = true :=
  of_checkMiss6_ab (List.all_eq_true.mp h b (mem_rangeFrom hab (by omega))) hbc hcd hde hef hf
private lemma ok_m6_0000 : checkMiss6_abcd 0 0 0 0 = true := by decide
private lemma ok_m6_0001 : checkMiss6_abcd 0 0 0 1 = true := by decide
private lemma ok_m6_0002 : checkMiss6_abcd 0 0 0 2 = true := by decide
private lemma ok_m6_0003 : checkMiss6_abcd 0 0 0 3 = true := by decide
private lemma ok_m6_0004 : checkMiss6_abcd 0 0 0 4 = true := by decide
private lemma ok_m6_0005 : checkMiss6_abcd 0 0 0 5 = true := by decide
private lemma ok_m6_0011 : checkMiss6_abcd 0 0 1 1 = true := by decide
private lemma ok_m6_0012 : checkMiss6_abcd 0 0 1 2 = true := by decide
private lemma ok_m6_0013 : checkMiss6_abcd 0 0 1 3 = true := by decide
private lemma ok_m6_0014 : checkMiss6_abcd 0 0 1 4 = true := by decide
private lemma ok_m6_0015 : checkMiss6_abcd 0 0 1 5 = true := by decide
private lemma ok_m6_002 : checkMiss6_abc 0 0 2 = true := by decide
private lemma ok_m6_003 : checkMiss6_abc 0 0 3 = true := by decide
private lemma ok_m6_004 : checkMiss6_abc 0 0 4 = true := by decide
private lemma ok_m6_005 : checkMiss6_abc 0 0 5 = true := by decide
private lemma ok_m6_0111 : checkMiss6_abcd 0 1 1 1 = true := by decide
private lemma ok_m6_0112 : checkMiss6_abcd 0 1 1 2 = true := by decide
private lemma ok_m6_0113 : checkMiss6_abcd 0 1 1 3 = true := by decide
private lemma ok_m6_0114 : checkMiss6_abcd 0 1 1 4 = true := by decide
private lemma ok_m6_0115 : checkMiss6_abcd 0 1 1 5 = true := by decide
private lemma ok_m6_012 : checkMiss6_abc 0 1 2 = true := by decide
private lemma ok_m6_013 : checkMiss6_abc 0 1 3 = true := by decide
private lemma ok_m6_014 : checkMiss6_abc 0 1 4 = true := by decide
private lemma ok_m6_015 : checkMiss6_abc 0 1 5 = true := by decide
private lemma ok_m6_022 : checkMiss6_abc 0 2 2 = true := by decide
private lemma ok_m6_023 : checkMiss6_abc 0 2 3 = true := by decide
private lemma ok_m6_024 : checkMiss6_abc 0 2 4 = true := by decide
private lemma ok_m6_025 : checkMiss6_abc 0 2 5 = true := by decide
private lemma ok_m6_03 : checkMiss6_ab 0 3 = true := by decide
private lemma ok_m6_04 : checkMiss6_ab 0 4 = true := by decide
private lemma ok_m6_05 : checkMiss6_ab 0 5 = true := by decide
private lemma ok_m6_1111 : checkMiss6_abcd 1 1 1 1 = true := by decide
private lemma ok_m6_1112 : checkMiss6_abcd 1 1 1 2 = true := by decide
private lemma ok_m6_1113 : checkMiss6_abcd 1 1 1 3 = true := by decide
private lemma ok_m6_1114 : checkMiss6_abcd 1 1 1 4 = true := by decide
private lemma ok_m6_1115 : checkMiss6_abcd 1 1 1 5 = true := by decide
private lemma ok_m6_112 : checkMiss6_abc 1 1 2 = true := by decide
private lemma ok_m6_113 : checkMiss6_abc 1 1 3 = true := by decide
private lemma ok_m6_114 : checkMiss6_abc 1 1 4 = true := by decide
private lemma ok_m6_115 : checkMiss6_abc 1 1 5 = true := by decide
private lemma ok_m6_122 : checkMiss6_abc 1 2 2 = true := by decide
private lemma ok_m6_123 : checkMiss6_abc 1 2 3 = true := by decide
private lemma ok_m6_124 : checkMiss6_abc 1 2 4 = true := by decide
private lemma ok_m6_125 : checkMiss6_abc 1 2 5 = true := by decide
private lemma ok_m6_13 : checkMiss6_ab 1 3 = true := by decide
private lemma ok_m6_14 : checkMiss6_ab 1 4 = true := by decide
private lemma ok_m6_15 : checkMiss6_ab 1 5 = true := by decide
private lemma ok_m6_222 : checkMiss6_abc 2 2 2 = true := by decide
private lemma ok_m6_223 : checkMiss6_abc 2 2 3 = true := by decide
private lemma ok_m6_224 : checkMiss6_abc 2 2 4 = true := by decide
private lemma ok_m6_225 : checkMiss6_abc 2 2 5 = true := by decide
private lemma ok_m6_23 : checkMiss6_ab 2 3 = true := by decide
private lemma ok_m6_24 : checkMiss6_ab 2 4 = true := by decide
private lemma ok_m6_25 : checkMiss6_ab 2 5 = true := by decide
private lemma ok_m6_3 : checkMiss6_a 3 = true := by decide
private lemma ok_m6_4 : checkMiss6_a 4 = true := by decide
private lemma ok_m6_5 : checkMiss6_a 5 = true := by decide
private lemma rf0 : rangeFrom 0 6 = [0, 1, 2, 3, 4, 5] := by decide
private lemma rf1 : rangeFrom 1 6 = [1, 2, 3, 4, 5] := by decide
private lemma rf2 : rangeFrom 2 6 = [2, 3, 4, 5] := by decide
private lemma ok_m6_000 : checkMiss6_abc 0 0 0 = true := by
  simp only [checkMiss6_abc, rf0, List.all_cons, List.all_nil, Bool.and_true, ok_m6_0000, ok_m6_0001, ok_m6_0002, ok_m6_0003, ok_m6_0004, ok_m6_0005]
private lemma ok_m6_001 : checkMiss6_abc 0 0 1 = true := by
  simp only [checkMiss6_abc, rf1, List.all_cons, List.all_nil, Bool.and_true, ok_m6_0011, ok_m6_0012, ok_m6_0013, ok_m6_0014, ok_m6_0015]
private lemma ok_m6_011 : checkMiss6_abc 0 1 1 = true := by
  simp only [checkMiss6_abc, rf1, List.all_cons, List.all_nil, Bool.and_true, ok_m6_0111, ok_m6_0112, ok_m6_0113, ok_m6_0114, ok_m6_0115]
private lemma ok_m6_111 : checkMiss6_abc 1 1 1 = true := by
  simp only [checkMiss6_abc, rf1, List.all_cons, List.all_nil, Bool.and_true, ok_m6_1111, ok_m6_1112, ok_m6_1113, ok_m6_1114, ok_m6_1115]
private lemma ok_m6_00 : checkMiss6_ab 0 0 = true := by
  simp only [checkMiss6_ab, rf0, List.all_cons, List.all_nil, Bool.and_true, ok_m6_000, ok_m6_001, ok_m6_002, ok_m6_003, ok_m6_004, ok_m6_005]
private lemma ok_m6_01 : checkMiss6_ab 0 1 = true := by
  simp only [checkMiss6_ab, rf1, List.all_cons, List.all_nil, Bool.and_true, ok_m6_011, ok_m6_012, ok_m6_013, ok_m6_014, ok_m6_015]
private lemma ok_m6_02 : checkMiss6_ab 0 2 = true := by
  simp only [checkMiss6_ab, rf2, List.all_cons, List.all_nil, Bool.and_true, ok_m6_022, ok_m6_023, ok_m6_024, ok_m6_025]
private lemma ok_m6_11 : checkMiss6_ab 1 1 = true := by
  simp only [checkMiss6_ab, rf1, List.all_cons, List.all_nil, Bool.and_true, ok_m6_111, ok_m6_112, ok_m6_113, ok_m6_114, ok_m6_115]
private lemma ok_m6_12 : checkMiss6_ab 1 2 = true := by
  simp only [checkMiss6_ab, rf2, List.all_cons, List.all_nil, Bool.and_true, ok_m6_122, ok_m6_123, ok_m6_124, ok_m6_125]
private lemma ok_m6_22 : checkMiss6_ab 2 2 = true := by
  simp only [checkMiss6_ab, rf2, List.all_cons, List.all_nil, Bool.and_true, ok_m6_222, ok_m6_223, ok_m6_224, ok_m6_225]
private lemma ok_m6_0 : checkMiss6_a 0 = true := by
  simp only [checkMiss6_a, rf0, List.all_cons, List.all_nil, Bool.and_true, ok_m6_00, ok_m6_01, ok_m6_02, ok_m6_03, ok_m6_04, ok_m6_05]
private lemma ok_m6_1 : checkMiss6_a 1 = true := by
  simp only [checkMiss6_a, rf1, List.all_cons, List.all_nil, Bool.and_true, ok_m6_11, ok_m6_12, ok_m6_13, ok_m6_14, ok_m6_15]
private lemma ok_m6_2 : checkMiss6_a 2 = true := by
  simp only [checkMiss6_a, rf2, List.all_cons, List.all_nil, Bool.and_true, ok_m6_22, ok_m6_23, ok_m6_24, ok_m6_25]
private lemma ok_oneMiss6 {a b c d e f : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hf : f < 6) :
    checkOneMiss6 a b c d e f = true := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_checkMiss6_a ok_m6_0 hab hbc hcd hde hef hf
  · exact of_checkMiss6_a ok_m6_1 hab hbc hcd hde hef hf
  · exact of_checkMiss6_a ok_m6_2 hab hbc hcd hde hef hf
  · exact of_checkMiss6_a ok_m6_3 hab hbc hcd hde hef hf
  · exact of_checkMiss6_a ok_m6_4 hab hbc hcd hde hef hf
  · exact of_checkMiss6_a ok_m6_5 hab hbc hcd hde hef hf
private lemma bip_path_of_seq {V : Type*} {R : SimpleGraph V} :
    ∀ (k : ℕ) (gA : Fin (k + 1) → V) (gY : Fin k → V),
      Function.Injective gA → Function.Injective gY → (∀ i j, gA i ≠ gY j) →
      (∀ j : Fin k, R.Adj (gA ⟨j.val, by omega⟩) (gY j) ∧ R.Adj (gY j) (gA ⟨j.val + 1, by omega⟩)) →
      ∃ P : R.Walk (gA ⟨0, by omega⟩) (gA ⟨k, by omega⟩), P.IsPath ∧ P.length = 2 * k ∧
        ∀ v ∈ P.support, (∃ i : Fin (k + 1), v = gA i) ∨ (∃ j : Fin k, v = gY j)
  | 0, gA, _, _, _, _, _ =>
    ⟨Walk.nil, Walk.IsPath.nil, rfl, fun v hv => by simp at hv; exact Or.inl ⟨0, hv⟩⟩
  | k + 1, gA, gY, hAi, hYi, hAY, hstep => by
    let gA' : Fin (k + 1) → V := fun i => gA i.succ
    let gY' : Fin k → V := fun j => gY j.succ
    obtain ⟨P, hPp, hPl, hPsup⟩ := bip_path_of_seq k gA' gY'
      (fun _ _ h => Fin.succ_injective _ (hAi h))
      (fun _ _ h => Fin.succ_injective _ (hYi h))
      (fun i j => hAY i.succ j.succ)
      (fun j => hstep j.succ)
    have h0 : R.Adj (gA ⟨0, by omega⟩) (gY 0) ∧ R.Adj (gY 0) (gA ⟨1, by omega⟩) := hstep 0
    refine ⟨Walk.cons h0.1 (Walk.cons h0.2 P), ?_, by rw [Walk.length_cons, Walk.length_cons, hPl]; omega, ?_⟩
    · rw [Walk.isPath_def]; simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
      have hY0 : gY 0 ∉ P.support := fun hm => by
        rcases hPsup _ hm with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact hAY i.succ 0 hi.symm
        · exact Fin.succ_ne_zero j (hYi hj.symm)
      have hA0 : gA ⟨0, by omega⟩ ∉ P.support := fun hm => by
        rcases hPsup _ hm with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact (Fin.succ_ne_zero i).symm (hAi hi)
        · exact hAY ⟨0, by omega⟩ j.succ hj
      exact ⟨⟨hAY ⟨0, by omega⟩ 0, hA0⟩, hY0, hPp.support_nodup⟩
    · intro v hv; rw [Walk.support_cons, Walk.support_cons] at hv; simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hvP
      · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · rcases hPsup v hvP with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨i.succ, rfl⟩
        · exact Or.inr ⟨j.succ, rfl⟩
lemma exists_p10_of_six_miss1 {V : Type*} [DecidableEq V] {R : SimpleGraph V}
    {S6 N5 : Finset V} (hdisj : Disjoint S6 N5) (hS6 : S6.card = 6) (hN5 : N5.card = 5)
    (hdegA : ∀ a ∈ S6, 4 ≤ (N5.filter (R.Adj a)).card)
    (hdegB : ∀ y ∈ N5, 2 ≤ (S6.filter (R.Adj y)).card) :
    ∃ a1 ∈ S6, ∃ a6 ∈ S6, a1 ≠ a6 ∧ ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk a1 a6, P.IsPath ∧ P.length = 2 * j := by
  classical
  have eA : Fin 6 ≃ S6 := (Fintype.equivFinOfCardEq (by simp [hS6])).symm
  have eB : Fin 5 ≃ N5 := (Fintype.equivFinOfCardEq (by simp [hN5])).symm
  let miss0 : Fin 6 → Fin 6 := fun i =>
    if h : ∃ j : Fin 5, ¬ R.Adj (eA i).1 (eB j).1 then ⟨(Classical.choose h).val, by omega⟩ else ⟨5, by omega⟩
  have hmiss_adj : ∀ (i : Fin 6) (j : Fin 5), (miss0 i).val ≠ j.val → R.Adj (eA i).1 (eB j).1 := by
    intro i j hne; by_contra hna
    have hex : ∃ j' : Fin 5, ¬ R.Adj (eA i).1 (eB j').1 := ⟨j, hna⟩
    have hspec : ¬ R.Adj (eA i).1 (eB (Classical.choose hex)).1 := Classical.choose_spec hex
    have hm : (miss0 i).val = (Classical.choose hex).val := by simp [miss0, hex]
    have hjne : j ≠ Classical.choose hex := fun h => hne (by rw [hm, h])
    have hsub : N5.filter (R.Adj (eA i).1) ⊆ (N5.erase (eB j).1).erase (eB (Classical.choose hex)).1 := by
      intro y hy; rw [Finset.mem_filter] at hy
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun heq => hspec (heq ▸ hy.2), fun heq => hna (heq ▸ hy.2), hy.1⟩
    have hle := Finset.card_le_card hsub
    have hene : (eB j).1 ≠ (eB (Classical.choose hex)).1 := fun h => hjne (eB.injective (Subtype.ext h))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hene.symm, (eB (Classical.choose hex)).2⟩),
        Finset.card_erase_of_mem (eB j).2, hN5] at hle
    have := hdegA (eA i).1 (eA i).2; omega
  let σ : Equiv.Perm (Fin 6) := Tuple.sort miss0
  let m : Fin 6 → Fin 6 := miss0 ∘ σ
  have hmono : Monotone m := Tuple.monotone_sort miss0
  let ml : List ℕ := [(m 0).val, (m 1).val, (m 2).val, (m 3).val, (m 4).val, (m 5).val]
  have hmc : ∀ y : Fin 5, missCount5 ml y.val ≤ 4 := by
    intro y
    have hlen : missCount5 ml y.val = (Finset.univ.filter fun i : Fin 6 => (m i).val = y.val).card := by
      have : (Finset.univ.filter fun i : Fin 6 => (m i).val = y.val).card =
          ((List.finRange 6).filter fun i : Fin 6 => (m i).val == y.val).length := by
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 6))]
        congr 1; ext i; simp
      rw [this]; dsimp only [missCount5]
      have hml_map : ml = (List.finRange 6).map (fun i => (m i).val) := rfl
      rw [hml_map, List.filter_map, List.length_map]; rfl
    rw [hlen]
    have hle : (Finset.univ.filter fun i : Fin 6 => (m i).val = y.val).card ≤ (S6.filter fun a => ¬ R.Adj a (eB y).1).card := by
      refine Finset.card_le_card_of_injOn (fun i => (eA (σ i)).1) ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨(eA (σ i)).2, ?_⟩
        have hmi : (miss0 (σ i)).val = y.val := hi
        by_cases hex : ∃ j : Fin 5, ¬ R.Adj (eA (σ i)).1 (eB j).1
        · have hspec := Classical.choose_spec hex
          have hch : (Classical.choose hex).val = y.val := by simp [miss0, hex] at hmi; exact hmi
          have heq : Classical.choose hex = y := Fin.ext hch
          rwa [heq] at hspec
        · simp [miss0, hex] at hmi; omega
      · intro i1 _ i2 _ heq; exact σ.injective (eA.injective (Subtype.ext heq))
    have hcomp : (S6.filter (R.Adj (eB y).1)).card + (S6.filter fun a => ¬ R.Adj a (eB y).1).card = 6 := by
      have : (S6.filter (R.Adj (eB y).1)) = S6.filter (fun a => R.Adj a (eB y).1) := by ext a; simp [R.adj_comm]
      rw [this, Finset.card_filter_add_card_filter_not, hS6]
    have := hdegB (eB y).1 (eB y).2; omega
  have hall : checkP10_6 ml (solveMiss6 ml) = true ∧
      checkPk_6 ml ((solveMiss6 ml).1.getD 0 0) ((solveMiss6 ml).1.getD 5 0) 2 (findPath6Go ml ((solveMiss6 ml).1.getD 5 0) 2 ((solveMiss6 ml).1.getD 0 0) [((solveMiss6 ml).1.getD 0 0)] []) = true ∧
      checkPk_6 ml ((solveMiss6 ml).1.getD 0 0) ((solveMiss6 ml).1.getD 5 0) 3 (findPath6Go ml ((solveMiss6 ml).1.getD 5 0) 3 ((solveMiss6 ml).1.getD 0 0) [((solveMiss6 ml).1.getD 0 0)] []) = true ∧
      checkPk_6 ml ((solveMiss6 ml).1.getD 0 0) ((solveMiss6 ml).1.getD 5 0) 4 (findPath6Go ml ((solveMiss6 ml).1.getD 5 0) 4 ((solveMiss6 ml).1.getD 0 0) [((solveMiss6 ml).1.getD 0 0)] []) = true := by
    have h5 := ok_oneMiss6
      (hmono (by decide : (0 : Fin 6) ≤ 1))
      (hmono (by decide : (1 : Fin 6) ≤ 2))
      (hmono (by decide : (2 : Fin 6) ≤ 3))
      (hmono (by decide : (3 : Fin 6) ≤ 4))
      (hmono (by decide : (4 : Fin 6) ≤ 5))
      (m 5).isLt
    dsimp only [checkOneMiss6] at h5
    have hmcB : ((List.range 5).all fun y => Nat.ble (missCount5 ml y) 4) = true :=
      List.all_eq_true.mpr fun y hy => Nat.ble_eq.mpr (hmc ⟨y, List.mem_range.mp hy⟩)
    simp only [ml] at hmcB
    simp only [hmcB, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h5
    exact ⟨h5.1.1.1, h5.1.1.2, h5.1.2, h5.2⟩
  set sol := solveMiss6 ml
  have hok := hall.1
  simp only [checkP10_6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.blt_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hAlen, hYlen⟩, hAlt⟩, hYlt⟩, hAnd⟩, hYnd⟩, hAdjOk⟩
  have hgetA : ∀ k : Fin 6, sol.1.getD k.val 0 < 6 := fun k => by
    have hgd : sol.1.getD k.val 0 = sol.1[k.val]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [hgd]; exact hAlt _ (List.getElem_mem _)
  have hgetY : ∀ k : Fin 5, sol.2.getD k.val 0 < 5 := fun k => by
    have hgd : sol.2.getD k.val 0 = sol.2[k.val]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [hgd]; exact hYlt _ (List.getElem_mem _)
  let fA : Fin 6 → V := fun k => (eA (σ ⟨sol.1.getD k.val 0, hgetA k⟩)).1
  let fY : Fin 5 → V := fun k => (eB ⟨sol.2.getD k.val 0, hgetY k⟩).1
  have hfA_inj : Function.Injective fA := fun i j heq =>
    Fin.ext (inj_of_listNodupB hAnd (by omega) (by omega) (congrArg Fin.val (σ.injective (eA.injective (Subtype.ext heq)))))
  have hfY_inj : Function.Injective fY := fun i j heq =>
    Fin.ext (inj_of_listNodupB hYnd (by omega) (by omega) (congrArg Fin.val (eB.injective (Subtype.ext heq))))
  have hfAY_ne : ∀ (i : Fin 6) (j : Fin 5), fA i ≠ fY j := fun i j heq => by
    have hmemA : fA i ∈ S6 := (eA (σ ⟨sol.1.getD i.val 0, hgetA i⟩)).2
    have hmemB : fY j ∈ N5 := (eB ⟨sol.2.getD j.val 0, hgetY j⟩).2
    rw [heq] at hmemA; exact Finset.disjoint_left.mp hdisj hmemA hmemB
  have hml_getD : ∀ i : Fin 6, ml.getD i.val 5 = (m i).val := fun i => by fin_cases i <;> rfl
  have hadj_step : ∀ j : Fin 5, R.Adj (fA ⟨j.val, by omega⟩) (fY j) ∧ R.Adj (fY j) (fA ⟨j.val + 1, by omega⟩) := by
    intro j
    have hj := hAdjOk j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hj
    have h1 : R.Adj (fA ⟨j.val, by omega⟩) (fY j) := by
      apply hmiss_adj (σ ⟨sol.1.getD j.val 0, hgetA ⟨j.val, by omega⟩⟩) ⟨sol.2.getD j.val 0, hgetY j⟩
      have := hj.1; rwa [hml_getD ⟨sol.1.getD j.val 0, hgetA ⟨j.val, by omega⟩⟩] at this
    have h2 : R.Adj (fA ⟨j.val + 1, by omega⟩) (fY j) := by
      apply hmiss_adj (σ ⟨sol.1.getD (j.val + 1) 0, hgetA ⟨j.val + 1, by omega⟩⟩) ⟨sol.2.getD j.val 0, hgetY j⟩
      have := hj.2; rwa [hml_getD ⟨sol.1.getD (j.val + 1) 0, hgetA ⟨j.val + 1, by omega⟩⟩] at this
    exact ⟨h1, h2.symm⟩
  have hP10 : ∃ P : R.Walk (fA 0) (fA 5), P.IsPath ∧ P.length = 10 := by
    obtain ⟨P, hPp, hPl, _⟩ := bip_path_of_seq 5 fA fY hfA_inj hfY_inj hfAY_ne hadj_step
    exact ⟨P, hPp, hPl⟩
  have hbuild : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (opt : Option (List ℕ × List ℕ)),
      checkPk_6 ml (sol.1.getD 0 0) (sol.1.getD 5 0) k opt = true →
      ∃ P : R.Walk (fA 0) (fA 5), P.IsPath ∧ P.length = 2 * k := by
    intro k hk2 hk4 opt hck
    cases opt with
    | none => simp [checkPk_6] at hck
    | some p =>
      rcases p with ⟨A, Y⟩
      simp only [checkPk_6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.blt_eq] at hck
      rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨hAl, hYl⟩, hA0⟩, hAk⟩, hAlt⟩, hYlt⟩, hAnd⟩, hYnd⟩, hAdj⟩
      have hgA : ∀ i : ℕ, i ≤ k → A.getD i 0 < 6 := fun i hi => by
        have hgd : A.getD i 0 = A[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [hgd]; exact hAlt _ (List.getElem_mem _)
      have hgY : ∀ i : ℕ, i < k → Y.getD i 0 < 5 := fun i hi => by
        have hgd : Y.getD i 0 = Y[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [hgd]; exact hYlt _ (List.getElem_mem _)
      let gA : Fin (k + 1) → V := fun i => (eA (σ ⟨A.getD i.val 0, hgA i.val (by omega)⟩)).1
      let gY : Fin k → V := fun i => (eB ⟨Y.getD i.val 0, hgY i.val i.isLt⟩).1
      have hgA_inj : Function.Injective gA := fun i j heq =>
        Fin.ext (inj_of_listNodupB hAnd (by omega) (by omega) (congrArg Fin.val (σ.injective (eA.injective (Subtype.ext heq)))))
      have hgY_inj : Function.Injective gY := fun i j heq =>
        Fin.ext (inj_of_listNodupB hYnd (by omega) (by omega) (congrArg Fin.val (eB.injective (Subtype.ext heq))))
      have hgAY_ne : ∀ (i : Fin (k + 1)) (j : Fin k), gA i ≠ gY j := fun i j heq => by
        have hmemA : gA i ∈ S6 := (eA (σ ⟨A.getD i.val 0, hgA i.val (by omega)⟩)).2
        have hmemB : gY j ∈ N5 := (eB ⟨Y.getD j.val 0, hgY j.val j.isLt⟩).2
        rw [heq] at hmemA; exact Finset.disjoint_left.mp hdisj hmemA hmemB
      have hgstep : ∀ j : Fin k, R.Adj (gA ⟨j.val, by omega⟩) (gY j) ∧ R.Adj (gY j) (gA ⟨j.val + 1, by omega⟩) := fun j => by
        have hj := hAdj j.val (List.mem_range.mpr j.isLt)
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hj
        have h1 : R.Adj (gA ⟨j.val, by omega⟩) (gY j) := by
          apply hmiss_adj (σ ⟨A.getD j.val 0, hgA j.val (by omega)⟩) ⟨Y.getD j.val 0, hgY j.val j.isLt⟩
          have := hj.1; rwa [hml_getD ⟨A.getD j.val 0, hgA j.val (by omega)⟩] at this
        have h2 : R.Adj (gA ⟨j.val + 1, by omega⟩) (gY j) := by
          apply hmiss_adj (σ ⟨A.getD (j.val + 1) 0, hgA (j.val + 1) (by omega)⟩) ⟨Y.getD j.val 0, hgY j.val j.isLt⟩
          have := hj.2; rwa [hml_getD ⟨A.getD (j.val + 1) 0, hgA (j.val + 1) (by omega)⟩] at this
        exact ⟨h1, h2.symm⟩
      have hA0_eq : gA ⟨0, by omega⟩ = fA 0 := by
        have : A.getD 0 0 = A.getD 0 9 := by rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have h0v : (0 : Fin 6).val = 0 := rfl
        exact congrArg (fun z : Fin 6 => (eA (σ z)).1) (Fin.ext (by dsimp only; rw [h0v]; omega))
      have hAk_eq : gA ⟨k, by omega⟩ = fA 5 := by
        have : A.getD k 0 = A.getD k 9 := by rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have h5v : (5 : Fin 6).val = 5 := rfl
        exact congrArg (fun z : Fin 6 => (eA (σ z)).1) (Fin.ext (by dsimp only; rw [h5v]; omega))
      obtain ⟨Q, hQp, hQl, _⟩ := bip_path_of_seq k gA gY hgA_inj hgY_inj hgAY_ne hgstep
      refine ⟨Q.copy hA0_eq hAk_eq, ?_, by rw [Walk.length_copy, hQl]⟩
      rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup
  refine ⟨fA 0, (eA _).2, fA 5, (eA _).2, fun h => by have := hfA_inj h; omega, fun j hj1 hj2 => ?_⟩
  have hjc : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hjc with rfl | rfl | rfl | rfl
  · exact hbuild 2 (by omega) (by omega) _ hall.2.1
  · exact hbuild 3 (by omega) (by omega) _ hall.2.2.1
  · exact hbuild 4 (by omega) (by omega) _ hall.2.2.2
  · exact hP10
lemma e_s24_bound_nb5 {R : SimpleGraph (Fin 19 ⊕ Fin 18)}
    {S24 N0 : Finset (Fin 19 ⊕ Fin 18)}
    (hdisj : Disjoint S24 N0) (hN5 : N0.card = 5) (hS6 : 6 ≤ S24.card)
    (hside : (∀ a ∈ S24, a.isLeft) ∧ (∀ y ∈ N0, y.isRight) ∨ (∀ a ∈ S24, a.isRight) ∧ (∀ y ∈ N0, y.isLeft))
    (hdeg4 : ∀ a ∈ S24, 4 ≤ (N0.filter (R.Adj a)).card)
    (hnoP10 : ∀ a1 ∈ S24, ∀ a2 ∈ S24, a1 ≠ a2 → ¬ (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk a1 a2, P.IsPath ∧ P.length = 2 * j)) :
    ∑ a ∈ S24, (N0.filter (R.Adj a)).card ≤ 4 * S24.card + 1 := by
  have hex_lo : ∃ y0 ∈ N0, (S24.filter (R.Adj y0)).card ≤ 1 := by
    by_contra hall; push_neg at hall
    obtain ⟨y0, hy0, hmax⟩ := Finset.exists_max_image N0 (fun y => (S24.filter fun a => ¬ R.Adj a y).card) (by rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hN5; simp at hN5)
    have hy0_2 : 2 ≤ (S24.filter (R.Adj y0)).card := hall y0 hy0
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S24.filter (R.Adj y0)).card)
    have hu1S : u1 ∈ S24 := (Finset.mem_filter.mp hu1).1; have hu2S : u2 ∈ S24 := (Finset.mem_filter.mp hu2).1
    have hu1y0 : R.Adj y0 u1 := (Finset.mem_filter.mp hu1).2; have hu2y0 : R.Adj y0 u2 := (Finset.mem_filter.mp hu2).2
    have hS6_ex : ∃ S6 ⊆ S24, S6.card = 6 ∧ ∀ y ∈ N0, 2 ≤ (S6.filter (R.Adj y)).card := by
      by_cases hm0 : (S24.filter fun a => ¬ R.Adj a y0).card ≤ 1
      · obtain ⟨S6, hsub, hc6⟩ := Finset.exists_subset_card_eq hS6
        refine ⟨S6, hsub, hc6, fun y hy => ?_⟩
        have hmy : (S6.filter fun a => ¬ R.Adj a y).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans ((hmax y hy).trans hm0)
        have hcomp : (S6.filter (R.Adj y)).card + (S6.filter fun a => ¬ R.Adj a y).card = 6 := by
          have : S6.filter (R.Adj y) = S6.filter (fun a => R.Adj a y) := by ext a; simp [R.adj_comm]
          rw [this, Finset.card_filter_add_card_filter_not, hc6]
        omega
      · obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S24.filter fun a => ¬ R.Adj a y0).card)
        have hv1S := (Finset.mem_filter.mp hv1).1; have hv2S := (Finset.mem_filter.mp hv2).1
        have hv1n : ¬ R.Adj v1 y0 := (Finset.mem_filter.mp hv1).2; have hv2n : ¬ R.Adj v2 y0 := (Finset.mem_filter.mp hv2).2
        have hbase_sub : ({u1, u2, v1, v2} : Finset _) ⊆ S24 := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> assumption
        have huv11 : u1 ≠ v1 := fun h => hv1n (h ▸ hu1y0.symm)
        have huv12 : u1 ≠ v2 := fun h => hv2n (h ▸ hu1y0.symm)
        have huv21 : u2 ≠ v1 := fun h => hv1n (h ▸ hu2y0.symm)
        have huv22 : u2 ≠ v2 := fun h => hv2n (h ▸ hu2y0.symm)
        have hbase_card : ({u1, u2, v1, v2} : Finset _).card = 4 := by simp [hu12, huv11, huv12, huv21, huv22, hv12]
        have hrem_card : 2 ≤ (S24 \ {u1, u2, v1, v2}).card := by
          have := Finset.card_sdiff_add_card_eq_card hbase_sub; omega
        obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hrem_card
        have hdisj_T : Disjoint ({u1, u2, v1, v2} : Finset _) T2 :=
          Finset.disjoint_of_subset_right hT2_sub Finset.disjoint_sdiff
        refine ⟨{u1, u2, v1, v2} ∪ T2, Finset.union_subset hbase_sub (hT2_sub.trans Finset.sdiff_subset), by rw [Finset.card_union_of_disjoint hdisj_T, hbase_card, hT2_card], ?_⟩
        intro y hy
        by_cases hyy0 : y = y0
        · subst hyy0
          have hsub : ({u1, u2} : Finset _) ⊆ ({u1, u2, v1, v2} ∪ T2).filter (R.Adj y) := by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> simp [hu1y0, hu2y0]
          have := Finset.card_le_card hsub; rw [Finset.card_pair hu12] at this; exact this
        · have hv1y : R.Adj y v1 := by
            by_contra hna
            have hsub : N0.filter (R.Adj v1) ⊆ (N0.erase y0).erase y := by
              intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_erase, Finset.mem_erase]
              exact ⟨fun h => hna (h ▸ hz.2.symm), fun h => hv1n (h ▸ hz.2), hz.1⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyy0, hy⟩), Finset.card_erase_of_mem hy0, hN5] at hle
            have := hdeg4 v1 hv1S; omega
          have hv2y : R.Adj y v2 := by
            by_contra hna
            have hsub : N0.filter (R.Adj v2) ⊆ (N0.erase y0).erase y := by
              intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_erase, Finset.mem_erase]
              exact ⟨fun h => hna (h ▸ hz.2.symm), fun h => hv2n (h ▸ hz.2), hz.1⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyy0, hy⟩), Finset.card_erase_of_mem hy0, hN5] at hle
            have := hdeg4 v2 hv2S; omega
          have hsub : ({v1, v2} : Finset _) ⊆ ({u1, u2, v1, v2} ∪ T2).filter (R.Adj y) := by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> simp [hv1y, hv2y]
          have := Finset.card_le_card hsub; rw [Finset.card_pair hv12] at this; exact this
    obtain ⟨S6, hS6_sub, hS6_c, hS6_degB⟩ := hS6_ex
    obtain ⟨a1, ha1, a6, ha6, hne, hPs⟩ :=
      exists_p10_of_six_miss1 (Finset.disjoint_of_subset_left hS6_sub hdisj) hS6_c hN5 (fun a ha => hdeg4 a (hS6_sub ha)) hS6_degB
    exact hnoP10 a1 (hS6_sub ha1) a6 (hS6_sub ha6) hne hPs
  obtain ⟨y0, hy0, hdeg1⟩ := hex_lo
  have hdc : ∑ a ∈ S24, (N0.filter (R.Adj a)).card = ∑ y ∈ N0, (S24.filter (R.Adj y)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by simp [R.adj_comm]
  rw [hdc, ← Finset.add_sum_erase _ _ hy0]
  have hrest : ∑ y ∈ N0.erase y0, (S24.filter (R.Adj y)).card ≤ (N0.erase y0).card * S24.card :=
    (Finset.sum_le_sum fun y _ => Finset.card_filter_le S24 (R.Adj y)).trans (by simp)
  rw [Finset.card_erase_of_mem hy0, hN5] at hrest; omega
lemma e_s24_bound_nb6 {R : SimpleGraph (Fin 19 ⊕ Fin 18)}
    {S24 N0 : Finset (Fin 19 ⊕ Fin 18)}
    (hdisj : Disjoint S24 N0) (hN6 : N0.card = 6)
    (hnoP10 : ∀ a1 ∈ S24, ∀ a2 ∈ S24, a1 ≠ a2 → ¬ (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk a1 a2, P.IsPath ∧ P.length = 2 * j)) :
    ∑ a ∈ S24, (N0.filter (R.Adj a)).card ≤ 4 * S24.card + 10 := by
  let S5 := S24.filter fun a => 5 ≤ (N0.filter (R.Adj a)).card
  have hS5_le5 : S5.card ≤ 5 := by
    by_contra hgt; push_neg at hgt
    obtain ⟨S6, hS6_sub, hS6_c⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ S5.card)
    have hS6_S24 : S6 ⊆ S24 := hS6_sub.trans (Finset.filter_subset _ _)
    have hdeg5 : ∀ a ∈ S6, 5 ≤ (N0.filter (R.Adj a)).card := fun a ha => (Finset.mem_filter.mp (hS6_sub ha)).2
    obtain ⟨y0, hy0, hmax⟩ := Finset.exists_max_image N0 (fun y => (S6.filter fun a => ¬ R.Adj a y).card) (by rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hN6; simp at hN6)
    have hsum_miss : ∑ y ∈ N0, (S6.filter fun a => ¬ R.Adj a y).card ≤ 6 := by
      have hdc : ∑ y ∈ N0, (S6.filter fun a => ¬ R.Adj a y).card = ∑ a ∈ S6, (N0.filter fun y => ¬ R.Adj a y).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      rw [hdc]
      calc ∑ a ∈ S6, (N0.filter fun y => ¬ R.Adj a y).card ≤ ∑ _a ∈ S6, 1 := Finset.sum_le_sum fun a ha => by
            have hcomp := Finset.card_filter_add_card_filter_not (s := N0) (p := R.Adj a)
            have := hdeg5 a ha; omega
        _ = 6 := by simp [hS6_c]
    let N5 := N0.erase y0
    have hN5_c : N5.card = 5 := by rw [Finset.card_erase_of_mem hy0, hN6]
    have hdegA4 : ∀ a ∈ S6, 4 ≤ (N5.filter (R.Adj a)).card := fun a ha => by
      have h1 : (N0.filter (R.Adj a)).card ≤ (N5.filter (R.Adj a)).card + 1 := by
        have hsub : N0.filter (R.Adj a) ⊆ insert y0 (N5.filter (R.Adj a)) := by
          intro y hy; rw [Finset.mem_filter] at hy; rw [Finset.mem_insert, Finset.mem_filter]
          by_cases h : y = y0; exact Or.inl h; exact Or.inr ⟨Finset.mem_erase.mpr ⟨h, hy.1⟩, hy.2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have := hdeg5 a ha; omega
    have hdegB2 : ∀ y ∈ N5, 2 ≤ (S6.filter (R.Adj y)).card := fun y hy => by
      have hyN0 : y ∈ N0 := Finset.mem_of_mem_erase hy
      have hyne : y ≠ y0 := (Finset.mem_erase.mp hy).1
      have h2m : (S6.filter fun a => ¬ R.Adj a y).card + (S6.filter fun a => ¬ R.Adj a y0).card ≤ 6 := by
        have hsub : ({y, y0} : Finset _) ⊆ N0 := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset hsub (f := fun z => (S6.filter fun a => ¬ R.Adj a z).card)
        rw [Finset.sum_pair hyne] at this; omega
      have hle := hmax y hyN0
      have hcomp : (S6.filter (R.Adj y)).card + (S6.filter fun a => ¬ R.Adj a y).card = 6 := by
        have : S6.filter (R.Adj y) = S6.filter (fun a => R.Adj a y) := by ext a; simp [R.adj_comm]
        rw [this, Finset.card_filter_add_card_filter_not, hS6_c]
      omega
    obtain ⟨a1, ha1, a6, ha6, hne, hPs⟩ :=
      exists_p10_of_six_miss1 (Finset.disjoint_of_subset_left hS6_S24 (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj)) hS6_c hN5_c hdegA4 hdegB2
    exact hnoP10 a1 (hS6_S24 ha1) a6 (hS6_S24 ha6) hne hPs
  have hpart : ∑ a ∈ S24, (N0.filter (R.Adj a)).card =
      (∑ a ∈ S5, (N0.filter (R.Adj a)).card) + (∑ a ∈ S24 \ S5, (N0.filter (R.Adj a)).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have h1 : ∑ a ∈ S5, (N0.filter (R.Adj a)).card ≤ 6 * S5.card :=
    (Finset.sum_le_sum fun a _ => (Finset.card_filter_le N0 (R.Adj a)).trans (by rw [hN6])).trans (by simp [mul_comm])
  have h2 : ∑ a ∈ S24 \ S5, (N0.filter (R.Adj a)).card ≤ 4 * (S24 \ S5).card := by
    calc ∑ a ∈ S24 \ S5, (N0.filter (R.Adj a)).card ≤ ∑ _a ∈ S24 \ S5, 4 := Finset.sum_le_sum fun a ha => by
          have haS := (Finset.mem_sdiff.mp ha).1; have haN := (Finset.mem_sdiff.mp ha).2
          simp only [S5, Finset.mem_filter, not_and, not_le] at haN; have := haN haS; omega
      _ = 4 * (S24 \ S5).card := by simp [mul_comm]
  have hc : S5.card + (S24 \ S5).card = S24.card := by rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega
lemma paths_len12_6_big_714 {V : Type*} [DecidableEq V] {R : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B) (hA6 : A.card = 6) (hB9 : 9 ≤ B.card)
    (hdegB : ∀ y ∈ B, 5 ≤ (A.filter (R.Adj y)).card)
    (hdegA : ∀ a ∈ A, 5 ≤ (B.filter (R.Adj a)).card) :
    ∀ y1 ∈ B, ∀ y2 ∈ B, y1 ≠ y2 → ∃ P : R.Walk y1 y2, P.IsPath ∧ P.length = 12 := by
  classical
  intro y1 hy1 y2 hy2 hne
  have hne_AB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  let B' := (B.erase y1).erase y2
  have hB'_c : 7 ≤ B'.card := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
  let c : V → ℕ := fun a => (B'.filter fun z => ¬ R.Adj z a).card
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v1, hv1, hv1m⟩ := Finset.exists_max_image A c hA_ne
  let A1 := A.erase v1
  have hA1_c : A1.card = 5 := by rw [Finset.card_erase_of_mem hv1, hA6]
  obtain ⟨v2, hv2, hv2m⟩ := Finset.exists_max_image A1 c (Finset.card_pos.mp (by omega))
  let A2 := A1.erase v2
  have hA2_c : A2.card = 4 := by rw [Finset.card_erase_of_mem hv2, hA1_c]
  obtain ⟨v3, hv3, hv3m⟩ := Finset.exists_max_image A2 c (Finset.card_pos.mp (by omega))
  let A3 := A2.erase v3
  have hA3_c : A3.card = 3 := by rw [Finset.card_erase_of_mem hv3, hA2_c]
  obtain ⟨v4, hv4, hv4m⟩ := Finset.exists_max_image A3 c (Finset.card_pos.mp (by omega))
  let A4 := A3.erase v4
  have hA4_c : A4.card = 2 := by rw [Finset.card_erase_of_mem hv4, hA3_c]
  obtain ⟨v5, hv5, hv5m⟩ := Finset.exists_max_image A4 c (Finset.card_pos.mp (by omega))
  let A5 := A4.erase v5
  have hA5_c : A5.card = 1 := by rw [Finset.card_erase_of_mem hv5, hA4_c]
  obtain ⟨v6, hv6⟩ := Finset.card_eq_one.mp hA5_c
  have hv6m : v6 ∈ A5 := by rw [hv6]; exact Finset.mem_singleton_self v6
  have hv2A : v2 ∈ A := Finset.mem_of_mem_erase hv2
  have hv3A : v3 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv3)
  have hv4A : v4 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv4))
  have hv5A : v5 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv5)))
  have hv6A : v6 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv6m))))
  have h21 : v2 ≠ v1 := (Finset.mem_erase.mp hv2).1
  have h32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3).1; have h31 : v3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv3)).1
  have h43 : v4 ≠ v3 := (Finset.mem_erase.mp hv4).1; have h42 : v4 ≠ v2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv4)).1; have h41 : v4 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv4))).1
  have h54 : v5 ≠ v4 := (Finset.mem_erase.mp hv5).1; have h53 : v5 ≠ v3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv5)).1; have h52 : v5 ≠ v2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv5))).1; have h51 : v5 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv5)))).1
  have h65 : v6 ≠ v5 := (Finset.mem_erase.mp hv6m).1; have h64 : v6 ≠ v4 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv6m)).1; have h63 : v6 ≠ v3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv6m))).1; have h62 : v6 ≠ v2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv6m)))).1; have h61 : v6 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv6m))))).1
  have hc12 : c v2 ≤ c v1 := hv1m v2 hv2A
  have hc23 : c v3 ≤ c v2 := hv2m v3 (Finset.mem_of_mem_erase hv3)
  have hc34 : c v4 ≤ c v3 := hv3m v4 (Finset.mem_of_mem_erase hv4)
  have hc45 : c v5 ≤ c v4 := hv4m v5 (Finset.mem_of_mem_erase hv5)
  have hc56 : c v6 ≤ c v5 := hv5m v6 (Finset.mem_of_mem_erase hv6m)
  have hA_eq : A = {v1, v2, v3, v4, v5, v6} := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by simp [hA6, h21.symm, h31.symm, h41.symm, h51.symm, h61.symm, h32.symm, h42.symm, h52.symm, h62.symm, h43.symm, h53.symm, h63.symm, h54.symm, h64.symm, h65.symm])
    by_cases h1 : x = v1; · simp [h1]
    by_cases h2 : x = v2; · simp [h2]
    by_cases h3 : x = v3; · simp [h3]
    by_cases h4 : x = v4; · simp [h4]
    by_cases h5 : x = v5; · simp [h5]
    have hx5 : x ∈ A5 := Finset.mem_erase.mpr ⟨h5, Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩⟩⟩⟩
    rw [hv6] at hx5; simp [Finset.mem_singleton.mp hx5]
  have hsum_c : c v1 + c v2 + c v3 + c v4 + c v5 + c v6 ≤ B'.card := by
    have hdc : ∑ a ∈ A, c a = ∑ z ∈ B', (A.filter fun a => ¬ R.Adj z a).card := by
      simp only [c, Finset.card_filter]; rw [Finset.sum_comm]
    have hle : ∑ z ∈ B', (A.filter fun a => ¬ R.Adj z a).card ≤ B'.card := by
      calc ∑ z ∈ B', (A.filter fun a => ¬ R.Adj z a).card ≤ ∑ _z ∈ B', 1 := Finset.sum_le_sum fun z hz => by
            have hzB : z ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
            have hcomp := Finset.card_filter_add_card_filter_not (s := A) (p := R.Adj z)
            have := hdegB z hzB; omega
        _ = B'.card := by simp
    conv_lhs at hdc => rw [hA_eq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h21.symm, h31.symm, h41.symm, h51.symm, h61.symm, h32.symm, h42.symm, h52.symm, h62.symm, h43.symm, h53.symm, h63.symm, h54.symm, h64.symm, h65.symm, or_self, not_false_eq_true, Finset.sum_singleton] at hdc
    omega
  have hc1_le : c v1 + 3 ≤ B'.card := by
    have hdeg1 : 3 ≤ (B'.filter (R.Adj v1)).card := by
      have hsub : B.filter (R.Adj v1) ⊆ insert y1 (insert y2 (B'.filter (R.Adj v1))) := by
        intro z hz; rw [Finset.mem_filter] at hz; simp only [Finset.mem_insert, Finset.mem_filter, B', Finset.mem_erase]
        by_cases h1 : z = y1; · exact Or.inl h1
        by_cases h2 : z = y2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨⟨h2, h1, hz.1⟩, hz.2⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le y1 (insert y2 (B'.filter (R.Adj v1)))
      have h3 := Finset.card_insert_le y2 (B'.filter (R.Adj v1))
      have := hdegA v1 hv1; omega
    have hcomp : (B'.filter (R.Adj v1)).card + c v1 = B'.card := by
      have : B'.filter (R.Adj v1) = B'.filter (fun z => R.Adj z v1) := by ext z; simp [R.adj_comm]
      rw [this, Finset.card_filter_add_card_filter_not]
    omega
  have hA2_eq : A2 = {v3, v4, v5, v6} := by
    ext x; simp only [A2, A1, Finset.mem_erase, hA_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx2, hx1, rfl | rfl | rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hx1
      · exact absurd rfl hx2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨h32, h31, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨h42, h41, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨h52, h51, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · exact ⟨h62, h61, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hN1_ne : (A2.filter (R.Adj y1)).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : A.filter (R.Adj y1) ⊆ insert v1 (insert v2 (A2.filter (R.Adj y1))) := by
      intro x hx; rw [Finset.mem_filter] at hx; simp only [Finset.mem_insert, Finset.mem_filter, A2, A1, Finset.mem_erase]
      by_cases h1 : x = v1; · exact Or.inl h1
      by_cases h2 : x = v2; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨⟨h2, h1, hx.1⟩, hx.2⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v1 (insert v2 (A2.filter (R.Adj y1)))
    have h3 := Finset.card_insert_le v2 (A2.filter (R.Adj y1))
    have := hdegB y1 hy1; omega
  obtain ⟨a1, ha1f, ha1m⟩ := Finset.exists_max_image (A2.filter (R.Adj y1)) c hN1_ne
  have ha1_A2 : a1 ∈ A2 := (Finset.mem_filter.mp ha1f).1; have ha1y1 : R.Adj y1 a1 := (Finset.mem_filter.mp ha1f).2
  have hN2_ne : ((A2.erase a1).filter (R.Adj y2)).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : A.filter (R.Adj y2) ⊆ insert v1 (insert v2 (insert a1 ((A2.erase a1).filter (R.Adj y2)))) := by
      intro x hx; rw [Finset.mem_filter] at hx; simp only [Finset.mem_insert, Finset.mem_filter, A2, A1, Finset.mem_erase]
      by_cases h1 : x = v1; · exact Or.inl h1
      by_cases h2 : x = v2; · exact Or.inr (Or.inl h2)
      by_cases h3 : x = a1; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr ⟨⟨h3, h2, h1, hx.1⟩, hx.2⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v1 (insert v2 (insert a1 ((A2.erase a1).filter (R.Adj y2))))
    have h3 := Finset.card_insert_le v2 (insert a1 ((A2.erase a1).filter (R.Adj y2)))
    have h4 := Finset.card_insert_le a1 ((A2.erase a1).filter (R.Adj y2))
    have := hdegB y2 hy2; omega
  obtain ⟨a6, ha6f, ha6m⟩ := Finset.exists_max_image ((A2.erase a1).filter (R.Adj y2)) c hN2_ne
  have ha6_er : a6 ∈ A2.erase a1 := (Finset.mem_filter.mp ha6f).1; have ha6y2 : R.Adj y2 a6 := (Finset.mem_filter.mp ha6f).2
  have ha61 : a6 ≠ a1 := (Finset.mem_erase.mp ha6_er).1; have ha6_A2 : a6 ∈ A2 := Finset.mem_of_mem_erase ha6_er
  let R2 := (A2.erase a1).erase a6
  have hR2_c : R2.card = 2 := by rw [Finset.card_erase_of_mem ha6_er, Finset.card_erase_of_mem ha1_A2, hA2_c]
  obtain ⟨a3, ha3_R, ha3m⟩ := Finset.exists_max_image R2 c (Finset.card_pos.mp (by omega))
  obtain ⟨a4, ha4_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha3_R, hR2_c] : (R2.erase a3).card = 1)
  have ha4_er : a4 ∈ R2.erase a3 := by rw [ha4_eq]; exact Finset.mem_singleton_self a4
  have ha43 : a4 ≠ a3 := (Finset.mem_erase.mp ha4_er).1; have ha4_R : a4 ∈ R2 := Finset.mem_of_mem_erase ha4_er
  have ha36 : a3 ≠ a6 := (Finset.mem_erase.mp ha3_R).1; have ha31 : a3 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha3_R)).1
  have ha46 : a4 ≠ a6 := (Finset.mem_erase.mp ha4_R).1; have ha41 : a4 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha4_R)).1
  have ha3_A2 : a3 ∈ A2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3_R)
  have ha4_A2 : a4 ∈ A2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha4_R)
  have hA2_perm : {a1, a6, a3, a4} = A2 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by rw [hA2_c]; simp [ha61.symm, ha31.symm, ha41.symm, ha36.symm, ha46.symm, ha43.symm])
  have hca_le3 : ∀ x ∈ A2, c x ≤ c v3 := fun x hx => hv3m x hx
  have hca4_le5 : c a4 ≤ c v5 := by
    have h4_le_a1 : c v4 ≤ c a1 := by
      by_cases h3 : R.Adj y1 v3
      · exact hc34.trans (ha1m v3 (Finset.mem_filter.mpr ⟨hv3, h3⟩))
      · have h4 : R.Adj y1 v4 := by
          by_contra h4
          have hsub : A.filter (R.Adj y1) ⊆ (A.erase v3).erase v4 := by
            intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h => h4 (h ▸ hx.2), fun h => h3 (h ▸ hx.2), hx.1⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h43, hv4A⟩), Finset.card_erase_of_mem hv3A, hA6] at hle
          have := hdegB y1 hy1; omega
        exact ha1m v4 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv4, h4⟩)
    have h4_le_a3 : c a4 ≤ c a3 := ha3m a4 ha4_R
    by_contra hgt; push_neg at hgt
    have hcv4 : c v5 < c v4 := by
      have h3m := ha3_A2; have h4m := ha4_A2; rw [hA2_eq] at h3m h4m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3m h4m
      rcases h3m with rfl | rfl | rfl | rfl <;> rcases h4m with rfl | rfl | rfl | rfl <;> first | exact absurd rfl ha43 | omega
    have hsub3 : ({a1, a3, a4} : Finset _) ⊆ ({v3, v4} : Finset _) := by
      intro x hx
      have hxA2 : x ∈ A2 := by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hcx : c v5 < c x := by simp at hx; rcases hx with rfl | rfl | rfl <;> omega
      rw [hA2_eq] at hxA2; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2 ⊢
      rcases hxA2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
      · omega
    have hle := Finset.card_le_card hsub3
    have hc3 : ({a1, a3, a4} : Finset _).card = 3 := by simp [ha31.symm, ha41.symm, ha43.symm]
    have hc2 : ({v3, v4} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  have hpick : ∀ (u v : V) (used : Finset V), c u + c v + used.card < B'.card →
      ∃ z ∈ B', z ∉ used ∧ R.Adj z u ∧ R.Adj z v := by
    intro u v used hlt
    let G := (B' \ used).filter fun z => R.Adj z u ∧ R.Adj z v
    have hpos : 0 < G.card := by
      have hsub : B' ⊆ G ∪ used ∪ (B'.filter fun z => ¬ R.Adj z u) ∪ (B'.filter fun z => ¬ R.Adj z v) := by
        intro z hz; simp only [Finset.mem_union, G, Finset.mem_filter, Finset.mem_sdiff]
        by_cases h1 : z ∈ used; · exact Or.inl (Or.inl (Or.inr h1))
        by_cases h2 : R.Adj z u
        · by_cases h3 : R.Adj z v
          · exact Or.inl (Or.inl (Or.inl ⟨⟨hz, h1⟩, h2, h3⟩))
          · exact Or.inr ⟨hz, h3⟩
        · exact Or.inl (Or.inr ⟨hz, h2⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (G ∪ used ∪ (B'.filter fun z => ¬ R.Adj z u)) (B'.filter fun z => ¬ R.Adj z v)
      have h3 := Finset.card_union_le (G ∪ used) (B'.filter fun z => ¬ R.Adj z u)
      have h4 := Finset.card_union_le G used
      dsimp only [c] at hlt
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_sdiff] at hz
    exact ⟨z, hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have hca1 : c a1 ≤ c v3 := hca_le3 a1 ha1_A2
  have hca3 : c a3 ≤ c v3 := hca_le3 a3 ha3_A2
  have hca6 : c a6 ≤ c v3 := hca_le3 a6 ha6_A2
  obtain ⟨z1, hz1B', _, hz1a1, hz1v1⟩ := hpick a1 v1 ∅ (by simp; omega)
  obtain ⟨z2, hz2B', hz2u, hz2v1, hz2a3⟩ := hpick v1 a3 {z1} (by simp; omega)
  obtain ⟨z5, hz5B', hz5u, hz5v2, hz5a6⟩ := hpick v2 a6 {z1, z2} (by have := Finset.card_le_two (a := z1) (b := z2); omega)
  obtain ⟨z4, hz4B', hz4u, hz4a4, hz4v2⟩ := hpick a4 v2 {z1, z2, z5} (by
    have h3 : ({z1, z2, z5} : Finset _).card ≤ 3 := (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := z2) (b := z5); omega); omega)
  obtain ⟨z3, hz3B', hz3u, hz3a3, hz3a4⟩ := hpick a3 a4 {z1, z2, z5, z4} (by
    have h1 := Finset.card_insert_le z1 ({z2, z5, z4} : Finset _)
    have h2 := Finset.card_insert_le z2 ({z5, z4} : Finset _)
    have h3 := Finset.card_le_two (a := z5) (b := z4)
    omega)
  have hz1B : z1 ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz1B')
  have hz2B : z2 ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz2B')
  have hz3B : z3 ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz3B')
  have hz4B : z4 ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz4B')
  have hz5B : z5 ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz5B')
  have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1B').1; have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz1B')).1
  have hz2y2 : z2 ≠ y2 := (Finset.mem_erase.mp hz2B').1; have hz2y1 : z2 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz2B')).1
  have hz3y2 : z3 ≠ y2 := (Finset.mem_erase.mp hz3B').1; have hz3y1 : z3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz3B')).1
  have hz4y2 : z4 ≠ y2 := (Finset.mem_erase.mp hz4B').1; have hz4y1 : z4 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz4B')).1
  have hz5y2 : z5 ≠ y2 := (Finset.mem_erase.mp hz5B').1; have hz5y1 : z5 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz5B')).1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz2u hz5u hz4u hz3u
  have ha1A : a1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha1_A2)
  have ha3A : a3 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3_A2)
  have ha4A : a4 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha4_A2)
  have ha6A : a6 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha6_A2)
  have ha1v1 : a1 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha1_A2)).1; have ha1v2 : a1 ≠ v2 := (Finset.mem_erase.mp ha1_A2).1
  have ha3v1 : a3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha3_A2)).1; have ha3v2 : a3 ≠ v2 := (Finset.mem_erase.mp ha3_A2).1
  have ha4v1 : a4 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha4_A2)).1; have ha4v2 : a4 ≠ v2 := (Finset.mem_erase.mp ha4_A2).1
  have ha6v1 : a6 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha6_A2)).1; have ha6v2 : a6 ≠ v2 := (Finset.mem_erase.mp ha6_A2).1
  refine ⟨Walk.cons ha1y1 (Walk.cons hz1a1.symm (Walk.cons hz1v1 (Walk.cons hz2v1.symm (Walk.cons hz2a3
    (Walk.cons hz3a3.symm (Walk.cons hz3a4 (Walk.cons hz4a4.symm (Walk.cons hz4v2 (Walk.cons hz5v2.symm
      (Walk.cons hz5a6 (Walk.cons ha6y2.symm Walk.nil))))))))))), ?_, rfl⟩
  rw [Walk.isPath_def]
  simp [hne, hz1y1.symm, hz1y2, hz2y1.symm, hz2y2, hz3y1.symm, hz3y2, hz4y1.symm, hz4y2, hz5y1.symm, hz5y2,
    hz2u, Ne.symm hz2u, hz5u.1, hz5u.2, Ne.symm hz5u.1, Ne.symm hz5u.2,
    hz4u.1, hz4u.2.1, hz4u.2.2, Ne.symm hz4u.1, Ne.symm hz4u.2.1, Ne.symm hz4u.2.2,
    hz3u.1, hz3u.2.1, hz3u.2.2.1, hz3u.2.2.2, Ne.symm hz3u.1, Ne.symm hz3u.2.1, Ne.symm hz3u.2.2.1, Ne.symm hz3u.2.2.2,
    h21, h21.symm, ha1v1, ha1v1.symm, ha1v2, ha1v2.symm, ha3v1, ha3v1.symm, ha3v2, ha3v2.symm,
    ha4v1, ha4v1.symm, ha4v2, ha4v2.symm, ha6v1, ha6v1.symm, ha6v2, ha6v2.symm,
    ha61, ha61.symm, ha31, ha31.symm, ha41, ha41.symm, ha36, ha36.symm, ha46, ha46.symm, ha43, ha43.symm,
    hne_AB a1 ha1A y1 hy1, (hne_AB a1 ha1A y1 hy1).symm, hne_AB a1 ha1A z1 hz1B, (hne_AB a1 ha1A z1 hz1B).symm,
    hne_AB a1 ha1A z2 hz2B, (hne_AB a1 ha1A z2 hz2B).symm, hne_AB a1 ha1A z3 hz3B, (hne_AB a1 ha1A z3 hz3B).symm,
    hne_AB a1 ha1A z4 hz4B, (hne_AB a1 ha1A z4 hz4B).symm, hne_AB a1 ha1A z5 hz5B, (hne_AB a1 ha1A z5 hz5B).symm, hne_AB a1 ha1A y2 hy2,
    hne_AB v1 hv1 y1 hy1, (hne_AB v1 hv1 y1 hy1).symm, hne_AB v1 hv1 z1 hz1B, (hne_AB v1 hv1 z1 hz1B).symm,
    hne_AB v1 hv1 z2 hz2B, (hne_AB v1 hv1 z2 hz2B).symm, hne_AB v1 hv1 z3 hz3B, (hne_AB v1 hv1 z3 hz3B).symm,
    hne_AB v1 hv1 z4 hz4B, (hne_AB v1 hv1 z4 hz4B).symm, hne_AB v1 hv1 z5 hz5B, (hne_AB v1 hv1 z5 hz5B).symm, hne_AB v1 hv1 y2 hy2,
    hne_AB a3 ha3A y1 hy1, (hne_AB a3 ha3A y1 hy1).symm, hne_AB a3 ha3A z1 hz1B, (hne_AB a3 ha3A z1 hz1B).symm,
    hne_AB a3 ha3A z2 hz2B, (hne_AB a3 ha3A z2 hz2B).symm, hne_AB a3 ha3A z3 hz3B, (hne_AB a3 ha3A z3 hz3B).symm,
    hne_AB a3 ha3A z4 hz4B, (hne_AB a3 ha3A z4 hz4B).symm, hne_AB a3 ha3A z5 hz5B, (hne_AB a3 ha3A z5 hz5B).symm, hne_AB a3 ha3A y2 hy2,
    hne_AB a4 ha4A y1 hy1, (hne_AB a4 ha4A y1 hy1).symm, hne_AB a4 ha4A z1 hz1B, (hne_AB a4 ha4A z1 hz1B).symm,
    hne_AB a4 ha4A z2 hz2B, (hne_AB a4 ha4A z2 hz2B).symm, hne_AB a4 ha4A z3 hz3B, (hne_AB a4 ha4A z3 hz3B).symm,
    hne_AB a4 ha4A z4 hz4B, (hne_AB a4 ha4A z4 hz4B).symm, hne_AB a4 ha4A z5 hz5B, (hne_AB a4 ha4A z5 hz5B).symm, hne_AB a4 ha4A y2 hy2,
    hne_AB v2 hv2A y1 hy1, (hne_AB v2 hv2A y1 hy1).symm, hne_AB v2 hv2A z1 hz1B, (hne_AB v2 hv2A z1 hz1B).symm,
    hne_AB v2 hv2A z2 hz2B, (hne_AB v2 hv2A z2 hz2B).symm, hne_AB v2 hv2A z3 hz3B, (hne_AB v2 hv2A z3 hz3B).symm,
    hne_AB v2 hv2A z4 hz4B, (hne_AB v2 hv2A z4 hz4B).symm, hne_AB v2 hv2A z5 hz5B, (hne_AB v2 hv2A z5 hz5B).symm, hne_AB v2 hv2A y2 hy2,
    hne_AB a6 ha6A y1 hy1, (hne_AB a6 ha6A y1 hy1).symm, hne_AB a6 ha6A z1 hz1B, (hne_AB a6 ha6A z1 hz1B).symm,
    hne_AB a6 ha6A z2 hz2B, (hne_AB a6 ha6A z2 hz2B).symm, hne_AB a6 ha6A z3 hz3B, (hne_AB a6 ha6A z3 hz3B).symm,
    hne_AB a6 ha6A z4 hz4B, (hne_AB a6 ha6A z4 hz4B).symm, hne_AB a6 ha6A z5 hz5B, (hne_AB a6 ha6A z5 hz5B).symm, hne_AB a6 ha6A y2 hy2]
lemma paths_4_10_S6_714 {V : Type*} [DecidableEq V] {R : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B) (hA6 : A.card = 6) (hB9 : 9 ≤ B.card)
    (hdegB : ∀ y ∈ B, 5 ≤ (A.filter (R.Adj y)).card)
    (hdegA : ∀ a ∈ A, 5 ≤ (B.filter (R.Adj a)).card) :
    ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 →
      ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk a1 a2, P.IsPath ∧ P.length = 2 * j := by
  classical
  have hne_AB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  let miss : V → ℕ := fun a => (B.filter fun y => ¬ R.Adj a y).card
  have hmiss_le : ∀ a ∈ A, miss a + 5 ≤ B.card := fun a ha => by
    have hcomp := Finset.card_filter_add_card_filter_not (s := B) (p := R.Adj a)
    have := hdegA a ha; dsimp only [miss]; omega
  have hsum_miss : ∑ a ∈ A, miss a ≤ B.card := by
    have hswap : ∑ a ∈ A, (B.filter fun y => ¬ R.Adj a y).card = ∑ y ∈ B, (A.filter fun a => ¬ R.Adj y a).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases h : R.Adj a y <;> simp [h, show R.Adj y a ↔ R.Adj a y from R.adj_comm y a]
    rw [hswap]
    have h1 : ∀ y ∈ B, (A.filter fun a => ¬ R.Adj y a).card ≤ 1 := fun y hy => by
      have hcomp := Finset.card_filter_add_card_filter_not (s := A) (p := R.Adj y)
      have := hdegB y hy; omega
    calc ∑ y ∈ B, (A.filter fun a => ¬ R.Adj y a).card ≤ ∑ _y ∈ B, 1 := Finset.sum_le_sum h1
      _ = B.card := by simp
  have hcn : ∀ u ∈ A, ∀ v ∈ A, B.card ≤ (B.filter fun y => R.Adj u y ∧ R.Adj v y).card + miss u + miss v := by
    intro u _ v _
    have hcompl : B \ (B.filter fun y => R.Adj u y ∧ R.Adj v y) ⊆ (B.filter fun y => ¬ R.Adj u y) ∪ (B.filter fun y => ¬ R.Adj v y) := by
      intro y hy; rw [Finset.mem_sdiff, Finset.mem_filter] at hy
      by_cases h1 : R.Adj u y
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy.1, fun h2 => hy.2 ⟨hy.1, h1, h2⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy.1, h1⟩)
    have hcd := Finset.card_le_card hcompl
    have hun := Finset.card_union_le (B.filter fun y => ¬ R.Adj u y) (B.filter fun y => ¬ R.Adj v y)
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => R.Adj u y ∧ R.Adj v y) B)
    dsimp only [miss]; omega
  have hpick : ∀ (u v : V) (S : Finset V), S.card < (B.filter fun y => R.Adj u y ∧ R.Adj v y).card →
      ∃ y ∈ B, R.Adj u y ∧ R.Adj v y ∧ y ∉ S := by
    intro u v S hlt
    have hpos : 0 < ((B.filter fun y => R.Adj u y ∧ R.Adj v y) \ S).card := by
      have := Finset.card_sdiff_add_card_inter (B.filter fun y => R.Adj u y ∧ R.Adj v y) S
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B.filter fun y => R.Adj u y ∧ R.Adj v y) (s₂ := S))
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_filter] at hy
    exact ⟨y, hy.1.1, hy.1.2.1, hy.1.2.2, hy.2⟩
  have hcore : ∀ u1 ∈ A, ∀ u2 ∈ A, u1 ≠ u2 → miss u2 ≤ miss u1 →
      ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk u1 u2, P.IsPath ∧ P.length = 2 * j := by
    intro u1 hu1 u2 hu2 hne hmu j hj1 hj2
    let R4 := (A.erase u1).erase u2
    have hR4c : R4.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hu2⟩), Finset.card_erase_of_mem hu1, hA6]
    obtain ⟨x1, hx1, hx1m⟩ := Finset.exists_max_image R4 miss (Finset.card_pos.mp (by omega))
    let R3 := R4.erase x1
    have hR3c : R3.card = 3 := by rw [Finset.card_erase_of_mem hx1, hR4c]
    obtain ⟨x2, hx2, hx2m⟩ := Finset.exists_max_image R3 miss (Finset.card_pos.mp (by omega))
    let R2 := R3.erase x2
    have hR2c : R2.card = 2 := by rw [Finset.card_erase_of_mem hx2, hR3c]
    obtain ⟨x3, hx3, hx3m⟩ := Finset.exists_max_image R2 miss (Finset.card_pos.mp (by omega))
    let R1 := R2.erase x3
    have hR1c : R1.card = 1 := by rw [Finset.card_erase_of_mem hx3, hR2c]
    obtain ⟨x4, hx4eq⟩ := Finset.card_eq_one.mp hR1c
    have hx4 : x4 ∈ R1 := by rw [hx4eq]; exact Finset.mem_singleton_self x4
    have hx1R4 : x1 ∈ R4 := hx1
    have hx2R4 : x2 ∈ R4 := Finset.mem_of_mem_erase hx2
    have hx3R4 : x3 ∈ R4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3)
    have hx4R4 : x4 ∈ R4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx4))
    have hx1A : x1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx1R4)
    have hx2A : x2 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2R4)
    have hx3A : x3 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3R4)
    have hx4A : x4 ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx4R4)
    have hx1_u2 : x1 ≠ u2 := (Finset.mem_erase.mp hx1R4).1; have hx1_u1 : x1 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx1R4)).1
    have hx2_u2 : x2 ≠ u2 := (Finset.mem_erase.mp hx2R4).1; have hx2_u1 : x2 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx2R4)).1
    have hx3_u2 : x3 ≠ u2 := (Finset.mem_erase.mp hx3R4).1; have hx3_u1 : x3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx3R4)).1
    have hx4_u2 : x4 ≠ u2 := (Finset.mem_erase.mp hx4R4).1; have hx4_u1 : x4 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx4R4)).1
    have hx21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2).1
    have hx32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3).1; have hx31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx3)).1
    have hx43 : x4 ≠ x3 := (Finset.mem_erase.mp hx4).1; have hx42 : x4 ≠ x2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx4)).1; have hx41 : x4 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx4))).1
    have hm12 : miss x2 ≤ miss x1 := hx1m x2 hx2R4
    have hm23 : miss x3 ≤ miss x2 := hx2m x3 (Finset.mem_of_mem_erase hx3)
    have hm34 : miss x4 ≤ miss x3 := hx3m x4 (Finset.mem_of_mem_erase hx4)
    have hsum6 : miss u1 + miss u2 + miss x1 + miss x2 + miss x3 + miss x4 ≤ B.card := by
      have hsub : ({u1, u2, x1, x2, x3, x4} : Finset V) ⊆ A := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hs := Finset.sum_le_sum_of_subset (f := miss) hsub
      rw [Finset.sum_insert (by simp [hne, hx1_u1.symm, hx2_u1.symm, hx3_u1.symm, hx4_u1.symm]),
          Finset.sum_insert (by simp [hx1_u2.symm, hx2_u2.symm, hx3_u2.symm, hx4_u2.symm]),
          Finset.sum_insert (by simp [hx21.symm, hx31.symm, hx41.symm]),
          Finset.sum_insert (by simp [hx32.symm, hx42.symm]),
          Finset.sum_insert (by simp [hx43.symm]), Finset.sum_singleton] at hs
      omega
    have hmu1 := hmiss_le u1 hu1; have hmu2 := hmiss_le u2 hu2
    have hmx1 := hmiss_le x1 hx1A; have hmx2 := hmiss_le x2 hx2A; have hmx3 := hmiss_le x3 hx3A; have hmx4 := hmiss_le x4 hx4A
    have hjc : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hjc with rfl | rfl | rfl | rfl
    · obtain ⟨y1, hy1B, h1a, h1b, _⟩ := hpick u1 x4 ∅ (by have := hcn u1 hu1 x4 hx4A; simp only [Finset.card_empty]; omega)
      obtain ⟨y2, hy2B, h2a, h2b, hy21⟩ := hpick x4 u2 {y1} (by have := hcn x4 hx4A u2 hu2; simp only [Finset.card_singleton]; omega)
      simp only [Finset.mem_singleton] at hy21
      refine ⟨Walk.cons h1a (Walk.cons h1b.symm (Walk.cons h2a (Walk.cons h2b.symm Walk.nil))), ?_, rfl⟩
      rw [Walk.isPath_def]; simp [hne, hx4_u1.symm, hx4_u2, Ne.symm hy21, hne_AB u1 hu1 y1 hy1B, hne_AB u1 hu1 y2 hy2B,
        hne_AB x4 hx4A y1 hy1B, (hne_AB x4 hx4A y1 hy1B).symm, hne_AB x4 hx4A y2 hy2B, (hne_AB x4 hx4A y2 hy2B).symm,
        (hne_AB u2 hu2 y1 hy1B).symm, (hne_AB u2 hu2 y2 hy2B).symm]
    · obtain ⟨y1, hy1B, h1a, h1b, _⟩ := hpick u1 x4 ∅ (by have := hcn u1 hu1 x4 hx4A; simp only [Finset.card_empty]; omega)
      obtain ⟨y3, hy3B, h3a, h3b, hy31⟩ := hpick x3 u2 {y1} (by have := hcn x3 hx3A u2 hu2; simp only [Finset.card_singleton]; omega)
      obtain ⟨y2, hy2B, h2a, h2b, hy2n⟩ := hpick x4 x3 {y1, y3} (by have := hcn x4 hx4A x3 hx3A; have := Finset.card_insert_le y1 ({y3} : Finset V); simp only [Finset.card_singleton] at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy31 hy2n
      refine ⟨Walk.cons h1a (Walk.cons h1b.symm (Walk.cons h2a (Walk.cons h2b.symm (Walk.cons h3a (Walk.cons h3b.symm Walk.nil))))), ?_, rfl⟩
      rw [Walk.isPath_def]; simp [hne, hx4_u1.symm, hx3_u1.symm, hx4_u2, hx3_u2, hx43, Ne.symm hy31, Ne.symm hy2n.1, hy2n.2,
        hne_AB u1 hu1 y1 hy1B, hne_AB u1 hu1 y2 hy2B, hne_AB u1 hu1 y3 hy3B,
        hne_AB x4 hx4A y1 hy1B, (hne_AB x4 hx4A y1 hy1B).symm, hne_AB x4 hx4A y2 hy2B, (hne_AB x4 hx4A y2 hy2B).symm, hne_AB x4 hx4A y3 hy3B,
        hne_AB x3 hx3A y1 hy1B, (hne_AB x3 hx3A y1 hy1B).symm, hne_AB x3 hx3A y2 hy2B, (hne_AB x3 hx3A y2 hy2B).symm, hne_AB x3 hx3A y3 hy3B, (hne_AB x3 hx3A y3 hy3B).symm,
        (hne_AB u2 hu2 y1 hy1B).symm, (hne_AB u2 hu2 y2 hy2B).symm, (hne_AB u2 hu2 y3 hy3B).symm]
    · obtain ⟨y1, hy1B, h1a, h1b, _⟩ := hpick u1 x4 ∅ (by have := hcn u1 hu1 x4 hx4A; simp only [Finset.card_empty]; omega)
      obtain ⟨y4, hy4B, h4a, h4b, hy41⟩ := hpick x2 u2 {y1} (by have := hcn x2 hx2A u2 hu2; simp only [Finset.card_singleton]; omega)
      obtain ⟨y3, hy3B, h3a, h3b, hy3n⟩ := hpick x3 x2 {y1, y4} (by have := hcn x3 hx3A x2 hx2A; have := Finset.card_insert_le y1 ({y4} : Finset V); simp only [Finset.card_singleton] at this; omega)
      obtain ⟨y2, hy2B, h2a, h2b, hy2n⟩ := hpick x4 x3 {y1, y4, y3} (by have := hcn x4 hx4A x3 hx3A; have h1 := Finset.card_insert_le y1 ({y4, y3} : Finset V); have h2 := Finset.card_insert_le y4 ({y3} : Finset V); simp only [Finset.card_singleton] at h2; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy41 hy3n hy2n
      refine ⟨Walk.cons h1a (Walk.cons h1b.symm (Walk.cons h2a (Walk.cons h2b.symm (Walk.cons h3a (Walk.cons h3b.symm (Walk.cons h4a (Walk.cons h4b.symm Walk.nil))))))), ?_, rfl⟩
      rw [Walk.isPath_def]; simp [hne, hx4_u1.symm, hx3_u1.symm, hx2_u1.symm, hx4_u2, hx3_u2, hx2_u2, hx43, hx42, hx32,
        Ne.symm hy41, Ne.symm hy3n.1, hy3n.2, Ne.symm hy2n.1, hy2n.2.1, hy2n.2.2,
        hne_AB u1 hu1 y1 hy1B, hne_AB u1 hu1 y2 hy2B, hne_AB u1 hu1 y3 hy3B, hne_AB u1 hu1 y4 hy4B,
        hne_AB x4 hx4A y1 hy1B, (hne_AB x4 hx4A y1 hy1B).symm, hne_AB x4 hx4A y2 hy2B, (hne_AB x4 hx4A y2 hy2B).symm, hne_AB x4 hx4A y3 hy3B, hne_AB x4 hx4A y4 hy4B,
        hne_AB x3 hx3A y1 hy1B, (hne_AB x3 hx3A y1 hy1B).symm, hne_AB x3 hx3A y2 hy2B, (hne_AB x3 hx3A y2 hy2B).symm, hne_AB x3 hx3A y3 hy3B, (hne_AB x3 hx3A y3 hy3B).symm, hne_AB x3 hx3A y4 hy4B,
        hne_AB x2 hx2A y1 hy1B, (hne_AB x2 hx2A y1 hy1B).symm, hne_AB x2 hx2A y2 hy2B, (hne_AB x2 hx2A y2 hy2B).symm, hne_AB x2 hx2A y3 hy3B, (hne_AB x2 hx2A y3 hy3B).symm, hne_AB x2 hx2A y4 hy4B, (hne_AB x2 hx2A y4 hy4B).symm,
        (hne_AB u2 hu2 y1 hy1B).symm, (hne_AB u2 hu2 y2 hy2B).symm, (hne_AB u2 hu2 y3 hy3B).symm, (hne_AB u2 hu2 y4 hy4B).symm]
    · obtain ⟨y5, hy5B, h5a, h5b, _⟩ := hpick x1 u2 ∅ (by have := hcn x1 hx1A u2 hu2; simp only [Finset.card_empty]; omega)
      obtain ⟨y4, hy4B, h4a, h4b, hy45⟩ := hpick x3 x1 {y5} (by have := hcn x3 hx3A x1 hx1A; simp only [Finset.card_singleton]; omega)
      obtain ⟨y3, hy3B, h3a, h3b, hy3n⟩ := hpick x2 x3 {y5, y4} (by have := hcn x2 hx2A x3 hx3A; have := Finset.card_insert_le y5 ({y4} : Finset V); simp only [Finset.card_singleton] at this; omega)
      obtain ⟨y1, hy1B, h1a, h1b, hy1n⟩ := hpick u1 x4 {y5, y4, y3} (by have := hcn u1 hu1 x4 hx4A; have h1 := Finset.card_insert_le y5 ({y4, y3} : Finset V); have h2 := Finset.card_insert_le y4 ({y3} : Finset V); simp only [Finset.card_singleton] at h2; omega)
      obtain ⟨y2, hy2B, h2a, h2b, hy2n⟩ := hpick x4 x2 {y5, y4, y3, y1} (by have := hcn x4 hx4A x2 hx2A; have h1 := Finset.card_insert_le y5 ({y4, y3, y1} : Finset V); have h2 := Finset.card_insert_le y4 ({y3, y1} : Finset V); have h3 := Finset.card_insert_le y3 ({y1} : Finset V); simp only [Finset.card_singleton] at h3; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy45 hy3n hy1n hy2n
      refine ⟨Walk.cons h1a (Walk.cons h1b.symm (Walk.cons h2a (Walk.cons h2b.symm (Walk.cons h3a (Walk.cons h3b.symm (Walk.cons h4a (Walk.cons h4b.symm (Walk.cons h5a (Walk.cons h5b.symm Walk.nil))))))))), ?_, rfl⟩
      rw [Walk.isPath_def]; simp [hne, hx4_u1.symm, hx2_u1.symm, hx3_u1.symm, hx1_u1.symm, hx4_u2, hx2_u2, hx3_u2, hx1_u2,
        hx42, hx43, hx41, hx32.symm, hx21, hx31,
        hy45, hy3n.1, hy3n.2, hy1n.1, hy1n.2.1, hy1n.2.2, hy2n.1, hy2n.2.1, hy2n.2.2.1, hy2n.2.2.2,
        Ne.symm hy45, Ne.symm hy3n.1, Ne.symm hy3n.2, Ne.symm hy1n.1, Ne.symm hy1n.2.1, Ne.symm hy1n.2.2, Ne.symm hy2n.1, Ne.symm hy2n.2.1, Ne.symm hy2n.2.2.1, Ne.symm hy2n.2.2.2,
        hne_AB u1 hu1 y1 hy1B, hne_AB u1 hu1 y2 hy2B, hne_AB u1 hu1 y3 hy3B, hne_AB u1 hu1 y4 hy4B, hne_AB u1 hu1 y5 hy5B,
        hne_AB x4 hx4A y1 hy1B, (hne_AB x4 hx4A y1 hy1B).symm, hne_AB x4 hx4A y2 hy2B, (hne_AB x4 hx4A y2 hy2B).symm, hne_AB x4 hx4A y3 hy3B, hne_AB x4 hx4A y4 hy4B, hne_AB x4 hx4A y5 hy5B,
        hne_AB x2 hx2A y1 hy1B, (hne_AB x2 hx2A y1 hy1B).symm, hne_AB x2 hx2A y2 hy2B, (hne_AB x2 hx2A y2 hy2B).symm, hne_AB x2 hx2A y3 hy3B, (hne_AB x2 hx2A y3 hy3B).symm, hne_AB x2 hx2A y4 hy4B, hne_AB x2 hx2A y5 hy5B,
        hne_AB x3 hx3A y1 hy1B, (hne_AB x3 hx3A y1 hy1B).symm, hne_AB x3 hx3A y2 hy2B, (hne_AB x3 hx3A y2 hy2B).symm, hne_AB x3 hx3A y3 hy3B, (hne_AB x3 hx3A y3 hy3B).symm, hne_AB x3 hx3A y4 hy4B, (hne_AB x3 hx3A y4 hy4B).symm, hne_AB x3 hx3A y5 hy5B,
        hne_AB x1 hx1A y1 hy1B, (hne_AB x1 hx1A y1 hy1B).symm, hne_AB x1 hx1A y2 hy2B, (hne_AB x1 hx1A y2 hy2B).symm, hne_AB x1 hx1A y3 hy3B, (hne_AB x1 hx1A y3 hy3B).symm, hne_AB x1 hx1A y4 hy4B, (hne_AB x1 hx1A y4 hy4B).symm, hne_AB x1 hx1A y5 hy5B, (hne_AB x1 hx1A y5 hy5B).symm,
        (hne_AB u2 hu2 y1 hy1B).symm, (hne_AB u2 hu2 y2 hy2B).symm, (hne_AB u2 hu2 y3 hy3B).symm, (hne_AB u2 hu2 y4 hy4B).symm, (hne_AB u2 hu2 y5 hy5B).symm]
  intro a1 ha1 a2 ha2 hne j hj1 hj2
  by_cases hle : miss a2 ≤ miss a1
  · exact hcore a1 ha1 a2 ha2 hne hle j hj1 hj2
  · obtain ⟨P, hPp, hPl⟩ := hcore a2 ha2 a1 ha1 hne.symm (by omega) j hj1 hj2
    exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
private lemma arith_714_H2_t5 (U0 U1 n0 ar b a0 a1 a2 b0 b1 b2 kB eK m2 a0' a1' a2' b0' b1' b2' : ℕ)
    (hmode : (U0 = 51000 ∧ U1 = 43000 ∧ b ≤ 16) ∨
             (U0 = 50500 ∧ U1 = 41500 ∧ b ≤ 13) ∨
             (U0 = 43200 ∧ U1 = 43200 ∧ b ≤ 16 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                          ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))) ∨
             (U0 = 40001 ∧ U1 = 40001 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                         ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1)) ∧
                                         ¬(5 ≤ ar ∧ 13 ≤ max (n0 + b0 + b1) (if 1 ≤ b2 then n0 + b0 + 1 else 0)) ∧
                                         ¬(5 ≤ b ∧ 13 ≤ max (a0 + a1) (if 1 ≤ a2 then a0 + 1 else 0))) ∨
             (U0 = 52000 ∧ U1 = 43400 ∧ b = 17) ∨
             (U0 = 43600 ∧ U1 = 43600 ∧ b = 17 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                          ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))))
    (hB6 : 6 ≤ kB) (hB17 : kB ≤ 17) (hB_le : kB ≤ b) (h5ar : 5 ≤ ar)
    (heK : eK ≤ 5 * kB) (hm2_20 : m2 ≤ 2 * U0)
    (hm2_0 : a0' + b0' = 0 → m2 ≤ 2 * U1) (hm2_1 : a0' + b0' = 1 → m2 ≤ U0 + U1)
    (ha' : a0' + a1' + a2' = 5) (hb' : b0' + b1' + b2' = kB) (hb_zh : b2' = 0 ∨ b1' + b2' ≤ 1)
    (ha0' : a0' ≤ a0) (ha1' : a1' ≤ a1) (ha2' : a2' ≤ a2) (hb0' : b0' ≤ n0 + b0) (hb1' : b1' ≤ b1) (hb2' : b2' ≤ b2)
    (hphi_triv : (5 + kB - 2) * 40001 < 10000 * eK)
    (hphi : (a0' + b0') * U0 + (a1' + b1') * U1 + (a2' + b2') * 40001 - m2 < 10000 * eK) : False := by
  rcases hmode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, hno5A, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, _⟩
  · by_cases h00 : a0' + b0' = 0
    · have := hm2_0 h00; omega
    · by_cases h01 : a0' + b0' = 1
      · have := hm2_1 h01; omega
      · omega
  · by_cases h00 : a0' + b0' = 0
    · have := hm2_0 h00; omega
    · by_cases h01 : a0' + b0' = 1
      · have := hm2_1 h01; omega
      · omega
  · by_cases h00 : a0' + b0' = 0
    · have := hm2_0 h00; omega
    · by_cases h01 : a0' + b0' = 1
      · have := hm2_1 h01; omega
      · omega
  · exfalso; apply hno5A; refine ⟨h5ar, ?_⟩
    have h13 : 13 ≤ kB := by omega
    rcases hb_zh with hb20 | hb12
    · exact le_trans (by omega : 13 ≤ n0 + b0 + b1) (le_max_left _ _)
    · by_cases h1 : 1 ≤ b2
      · simp only [h1, ↓reduceIte]; exact le_trans (by omega : 13 ≤ n0 + b0 + 1) (le_max_right _ _)
      · exact le_trans (by omega : 13 ≤ n0 + b0 + b1) (le_max_left _ _)
  · by_cases h00 : a0' + b0' = 0
    · have := hm2_0 h00; omega
    · by_cases h01 : a0' + b0' = 1
      · have := hm2_1 h01; omega
      · omega
  · by_cases h00 : a0' + b0' = 0
    · have := hm2_0 h00; omega
    · by_cases h01 : a0' + b0' = 1
      · have := hm2_1 h01; omega
      · omega
private lemma arith_714_H2_t6A (U0 U1 n0 ar b a0 a1 a2 b0 b1 b2 kB eK m2 a0' a1' a2' b0' b1' b2' : ℕ)
    (hmode : (U0 = 51000 ∧ U1 = 43000 ∧ b ≤ 16) ∨
             (U0 = 50500 ∧ U1 = 41500 ∧ b ≤ 13) ∨
             (U0 = 43200 ∧ U1 = 43200 ∧ b ≤ 16 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                          ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))) ∨
             (U0 = 40001 ∧ U1 = 40001 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                         ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1)) ∧
                                         ¬(5 ≤ ar ∧ 13 ≤ max (n0 + b0 + b1) (if 1 ≤ b2 then n0 + b0 + 1 else 0)) ∧
                                         ¬(5 ≤ b ∧ 13 ≤ max (a0 + a1) (if 1 ≤ a2 then a0 + 1 else 0))) ∨
             (U0 = 52000 ∧ U1 = 43400 ∧ b = 17) ∨
             (U0 = 43600 ∧ U1 = 43600 ∧ b = 17 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                          ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))))
    (hB9 : 9 ≤ kB) (hB17 : kB ≤ 17) (hB_le : kB ≤ b) (h6ar : 6 ≤ ar)
    (heK : eK ≤ 6 * kB) (hm2_20 : m2 ≤ 2 * U0)
    (ha' : a0' + a1' + a2' = 6) (hb' : b0' + b1' + b2' = kB) (hb_zh : b1' + b2' ≤ 1) (ha_zh : a2' = 0 ∨ a1' + a2' ≤ 1)
    (ha0' : a0' ≤ a0) (ha1' : a1' ≤ a1) (ha2' : a2' ≤ a2) (hb0' : b0' ≤ n0 + b0) (hb1' : b1' ≤ b1) (hb2' : b2' ≤ b2)
    (hphi_triv : (6 + kB - 2) * 40001 < 10000 * eK)
    (hphi : (a0' + b0') * U0 + (a1' + b1') * U1 + (a2' + b2') * 40001 - m2 < 10000 * eK) : False := by
  rcases hmode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, hno6A, _⟩ | ⟨rfl, rfl, hno6A, _, _, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, hno6A, _⟩
  · omega
  · omega
  · exfalso; apply hno6A; refine ⟨h6ar, ?_, by omega⟩
    by_cases h1 : 1 ≤ b1 + b2 <;> simp only [h1, ↓reduceIte] <;> omega
  · exfalso; apply hno6A; refine ⟨h6ar, ?_, by omega⟩
    by_cases h1 : 1 ≤ b1 + b2 <;> simp only [h1, ↓reduceIte] <;> omega
  · omega
  · exfalso; apply hno6A; refine ⟨h6ar, ?_, by omega⟩
    by_cases h1 : 1 ≤ b1 + b2 <;> simp only [h1, ↓reduceIte] <;> omega
private lemma arith_714_H2_t6B (U0 U1 n0 ar b a0 a1 a2 b0 b1 b2 kA eK m2 a0' a1' a2' b0' b1' b2' : ℕ)
    (hmode : (U0 = 51000 ∧ U1 = 43000 ∧ b ≤ 16) ∨
             (U0 = 50500 ∧ U1 = 41500 ∧ b ≤ 13) ∨
             (U0 = 43200 ∧ U1 = 43200 ∧ b ≤ 16 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                          ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))) ∨
             (U0 = 40001 ∧ U1 = 40001 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                         ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1)) ∧
                                         ¬(5 ≤ ar ∧ 13 ≤ max (n0 + b0 + b1) (if 1 ≤ b2 then n0 + b0 + 1 else 0)) ∧
                                         ¬(5 ≤ b ∧ 13 ≤ max (a0 + a1) (if 1 ≤ a2 then a0 + 1 else 0))) ∨
             (U0 = 52000 ∧ U1 = 43400 ∧ b = 17) ∨
             (U0 = 43600 ∧ U1 = 43600 ∧ b = 17 ∧ ¬(6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∧
                                          ¬(6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))))
    (hA9 : 9 ≤ kA) (hA12 : kA ≤ 12) (h6b : 6 ≤ b)
    (heK : eK ≤ kA * 6) (hm2_20 : m2 ≤ 2 * U0)
    (ha' : a0' + a1' + a2' = kA) (hb' : b0' + b1' + b2' = 6) (ha_zh : a1' + a2' ≤ 1) (hb_zh : b2' = 0 ∨ b1' + b2' ≤ 1)
    (ha0' : a0' ≤ a0) (ha1' : a1' ≤ a1) (ha2' : a2' ≤ a2) (hb0' : b0' ≤ n0 + b0) (hb1' : b1' ≤ b1) (hb2' : b2' ≤ b2)
    (hphi_triv : (kA + 6 - 2) * 40001 < 10000 * eK)
    (hphi : (a0' + b0') * U0 + (a1' + b1') * U1 + (a2' + b2') * 40001 - m2 < 10000 * eK) : False := by
  rcases hmode with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, hno6B⟩ | ⟨rfl, rfl, _, hno6B, _, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, hno6B⟩
  · omega
  · omega
  · exfalso; apply hno6B; refine ⟨h6b, ?_, by omega⟩
    by_cases h1 : 1 ≤ a1 + a2 <;> simp only [h1, ↓reduceIte] <;> omega
  · exfalso; apply hno6B; refine ⟨h6b, ?_, by omega⟩
    by_cases h1 : 1 ≤ a1 + a2 <;> simp only [h1, ↓reduceIte] <;> omega
  · omega
  · exfalso; apply hno6B; refine ⟨h6b, ?_, by omega⟩
    by_cases h1 : 1 ≤ a1 + a2 <;> simp only [h1, ↓reduceIte] <;> omega
private lemma sub_lt_to_lt_add {a b c : ℕ} (h : a - b < c) : a < c + b := by omega
private lemma le_sub_to_add_le {a b c d e : ℕ} (h : a ≤ b + c + d - e) (hle : e ≤ b) : a + e ≤ b + c + d := by omega
private lemma cancel_eH2 {L R B c eS eH2 : ℕ} (h1 : L < 10000 * (eS + eH2) + c) (h2 : 10000 * eH2 + B ≤ R) : L + B < 10000 * eS + R + c := by omega
private lemma subst_eS {L M R C eS : ℕ} (h1 : L < 10000 * eS + R + C) (h2 : eS ≤ M) : L < 10000 * M + R + C := by omega
private lemma subst_eS_eH2 {L MS MH C eS eH2 : ℕ} (h1 : L < 10000 * (eS + eH2) + C) (hS : eS ≤ MS) (hH : eH2 ≤ MH) : L < 10000 * (MS + MH) + C := by omega
private lemma simp_59_k6le {s24 bon n0 ar b a0 b0 a1 b1 a2 b2 bhit b2b eS cS : ℕ}
    (h : (s24 * (59217 - 20000 - 3667) + bon + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
          (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
          bhit * 3667 + b2b) + 2 * 50500 <
         10000 * eS + ((n0 + a0 + b0) * 50500 + (a1 + b1) * 41500 + (a2 + b2) * 40001) + 2 * 59217)
    (heS : eS ≤ 4 * s24 + cS) (hA : a0 + a1 + a2 = ar) (hB : n0 + b0 + b1 + b2 = b) :
    n0 * 9893 + bon + (a0 + b0) * 6226 + (a1 + b1) * 5226 + b2b <
    s24 * 4450 + (ar + b) * 1176 + cS * 10000 + 17434 := by
  have h1 : 10000 * eS ≤ 10000 * (4 * s24 + cS) := Nat.mul_le_mul_left 10000 heS
  have h2 : (s24 * 35550 + bon + n0 * 59217 + (a0 + b0) * 55550 +
      (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + b2b) + 101000 <
      10000 * (4 * s24 + cS) + ((n0 + a0 + b0) * 50500 + (a1 + b1) * 41500 + (a2 + b2) * 40001) + 118434 :=
    lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have h3 : (n0 + a0 + b0 + a1 + b1) * 1176 + (a2 + b2) * 1176 = (ar + b) * 1176 := by
    rw [← Nat.add_mul]; congr 1; omega
  linarith
private lemma simp_59_k6gt {s24 bon n0 ar b a0 b0 a1 b1 a2 b2 bhit b2b eS cS : ℕ}
    (h : (s24 * (59217 - 20000 - 3667) + bon + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
          (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
          bhit * 3667 + b2b) + 2 * 51000 <
         10000 * eS + ((n0 + a0 + b0) * 51000 + (a1 + b1) * 43000 + (a2 + b2) * 40001) + 2 * 59217)
    (heS : eS ≤ 4 * s24 + cS) (hA : a0 + a1 + a2 = ar) (hB : n0 + b0 + b1 + b2 = b) :
    n0 * 9393 + bon + (a0 + b0) * 5726 + (a1 + b1) * 3726 + b2b <
    s24 * 4450 + (ar + b) * 1176 + cS * 10000 + 16434 := by
  have h1 : 10000 * eS ≤ 10000 * (4 * s24 + cS) := Nat.mul_le_mul_left 10000 heS
  have h2 : (s24 * 35550 + bon + n0 * 59217 + (a0 + b0) * 55550 +
      (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + b2b) + 102000 <
      10000 * (4 * s24 + cS) + ((n0 + a0 + b0) * 51000 + (a1 + b1) * 43000 + (a2 + b2) * 40001) + 118434 :=
    lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have h3 : (n0 + a0 + b0 + a1 + b1) * 1176 + (a2 + b2) * 1176 = (ar + b) * 1176 := by
    rw [← Nat.add_mul]; congr 1; omega
  linarith
private lemma simp_59_k5 {s24 bon n0 ar b a0 b0 a1 b1 a2 b2 bhit b2b eS cS : ℕ}
    (h : (s24 * (59217 - 20000 - 3667) + bon + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
          (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
          bhit * 3667 + b2b) + 2 * 43200 <
         10000 * eS + ((n0 + a0 + b0) * 43200 + (a1 + b1) * 43200 + (a2 + b2) * 40001) + 2 * 59217)
    (heS : eS ≤ 4 * s24 + cS) (hA : a0 + a1 + a2 = ar) (hB : n0 + b0 + b1 + b2 = b) :
    n0 * 17193 + bon + (a0 + b0) * 13526 + (a1 + b1) * 3526 + bhit * 3667 + b2b <
    s24 * 4450 + (ar + b) * 1176 + cS * 10000 + 32034 := by
  have h1 : 10000 * eS ≤ 10000 * (4 * s24 + cS) := Nat.mul_le_mul_left 10000 heS
  have h2 : (s24 * 35550 + bon + n0 * 59217 + (a0 + b0) * 55550 +
      (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + b2b) + 86400 <
      10000 * (4 * s24 + cS) + ((n0 + a0 + b0) * 43200 + (a1 + b1) * 43200 + (a2 + b2) * 40001) + 118434 :=
    lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have h3 : (n0 + a0 + b0 + a1 + b1) * 1176 + (a2 + b2) * 1176 = (ar + b) * 1176 := by
    rw [← Nat.add_mul]; congr 1; omega
  linarith
private lemma simp_59_b3 (bon b2b cS : ℕ) {s24 n0 ar b a0 b0 a1 b1 a2 b2 bhit eS : ℕ}
    (heS : eS ≤ 4 * s24 + cS) (hA : a0 + a1 + a2 = ar) (hB : n0 + b0 + b1 + b2 = b)
    (h : (s24 * (59217 - 20000 - 3667) + bon + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
          (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
          bhit * 3667 + b2b) + 2 * 40001 <
         10000 * eS + ((n0 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001) + 2 * 59217) :
    n0 * 20392 + bon + (a0 + b0) * 16725 + (a1 + b1) * 6725 + bhit * 3667 + b2b <
    s24 * 4450 + (ar + b) * 1176 + cS * 10000 + 38432 := by
  have h1 : 10000 * eS ≤ 10000 * (4 * s24 + cS) := Nat.mul_le_mul_left 10000 heS
  have h2 : (s24 * 35550 + bon + n0 * 59217 + (a0 + b0) * 55550 +
      (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + b2b) + 80002 <
      10000 * (4 * s24 + cS) + ((n0 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001) + 118434 :=
    lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have h3 : (n0 + a0 + b0 + a1 + b1) * 1176 + (a2 + b2) * 1176 = (ar + b) * 1176 := by
    rw [← Nat.add_mul]; congr 1; omega
  linarith
private lemma simp_59_k5_b20 (bon cS : ℕ) {s24 n0 ar b a0 b0 a1 b1 b2 bhit : ℕ}
    (hB : n0 + b0 + b1 + b2 = b) (hb20 : b2 = 0)
    (h : n0 * 17193 + bon + (a0 + b0) * 13526 + (a1 + b1) * 3526 + bhit * 3667 + 0 <
         s24 * 4450 + (ar + b) * 1176 + cS * 10000 + 32034) :
    n0 * 13667 + bon + (a0 + a1) * 3526 + b * 2350 + bhit * 3667 <
    s24 * 4450 + ar * 1176 + cS * 10000 + 32034 := by
  have hB1 : (b0 + b1) * 3526 + n0 * 3526 = b * 3526 := by rw [← Nat.add_mul]; congr 1; omega
  linarith
private lemma simp_59_b3_b20 (bon cS : ℕ) {s24 n0 ar b a0 b0 a1 b1 b2 bhit : ℕ}
    (hB : n0 + b0 + b1 + b2 = b) (hb20 : b2 = 0)
    (h : n0 * 20392 + bon + (a0 + b0) * 16725 + (a1 + b1) * 6725 + bhit * 3667 + 0 <
         s24 * 4450 + (ar + b) * 1176 + cS * 10000 + 38432) :
    n0 * 13667 + bon + (a0 + a1) * 6725 + b * 5549 + bhit * 3667 <
    s24 * 4450 + ar * 1176 + cS * 10000 + 38432 := by
  have hB1 : (b0 + b1) * 6725 + n0 * 6725 = b * 6725 := by rw [← Nat.add_mul]; congr 1; omega
  linarith
private lemma simp_60_k5 {a0 b0 a1 b1 a2 b2 bhit b2b eS : ℕ}
    (h : (14 * (60271 - 20000 - 3250) + 0 + 4 * 60271 + (a0 + b0) * (60271 - 3250) +
          (a1 + b1) * (60271 - 10000 - 3250) + (a2 + b2) * (60271 - 20000 - 0) +
          bhit * 3250 + b2b) + 2 * 43200 <
         10000 * eS + ((4 + a0 + b0) * 43200 + (a1 + b1) * 43200 + (a2 + b2) * 40001) + 2 * 60271)
    (heS : eS ≤ 4 * 14) :
    (a0 + b0) * 13821 + (a1 + b1) * 3821 + (a2 + b2) * 270 + bhit * 3250 + b2b < 7564 := by
  have h1 : 10000 * eS ≤ 560000 := (Nat.mul_le_mul_left 10000 heS).trans (by decide)
  have h2 : (14 * 37021 + 0 + 4 * 60271 + (a0 + b0) * 57021 +
      (a1 + b1) * 47021 + (a2 + b2) * 40271 + bhit * 3250 + b2b) + 86400 <
      560000 + ((4 + a0 + b0) * 43200 + (a1 + b1) * 43200 + (a2 + b2) * 40001) + 120542 :=
    lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  linarith
private lemma simp_60_b3 {a0 b0 a1 b1 a2 b2 bhit b2b eS : ℕ}
    (h : (14 * (60271 - 20000 - 3250) + 0 + 4 * 60271 + (a0 + b0) * (60271 - 3250) +
          (a1 + b1) * (60271 - 10000 - 3250) + (a2 + b2) * (60271 - 20000 - 0) +
          bhit * 3250 + b2b) + 2 * 40001 <
         10000 * eS + ((4 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001) + 2 * 60271)
    (heS : eS ≤ 4 * 14) :
    (a0 + b0) * 17020 + (a1 + b1) * 7020 + (a2 + b2) * 270 + bhit * 3250 + b2b < 1166 := by
  have h1 : 10000 * eS ≤ 560000 := (Nat.mul_le_mul_left 10000 heS).trans (by decide)
  have h2 : (14 * 37021 + 0 + 4 * 60271 + (a0 + b0) * 57021 +
      (a1 + b1) * 47021 + (a2 + b2) * 40271 + bhit * 3250 + b2b) + 80002 <
      560000 + ((4 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001) + 120542 :=
    lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  linarith
private lemma simp_59_raw_no22 {s24 bon n0 ar b a0 b0 a1 b1 a2 b2 bhit eS eH2 cS : ℕ}
    (h : s24 * (59217 - 20000 - 3667) + bon + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
         (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
         bhit * 3667 + 0 < 10000 * (eS + eH2) + 2 * 59217)
    (heS : eS ≤ 4 * s24 + cS) (hH : eH2 ≤ (a0 + a1) * b + a2 * (n0 + bhit))
    (hA : a0 + a1 + a2 = ar) (hB : n0 + b0 + b1 + b2 = b) (hb20 : b2 = 0) :
    n0 * 13667 + bon + b * 45550 + (a0 + a1) * 6725 + (a0 + a1) * (n0 + bhit) * 10000 +
    ar * 38825 + bhit * 3667 <
    s24 * 4450 + cS * 10000 + (a0 + a1) * b * 10000 + ar * (n0 + bhit) * 10000 + 118434 := by
  have h1 : 10000 * (eS + eH2) ≤ 10000 * (4 * s24 + cS + ((a0 + a1) * b + a2 * (n0 + bhit))) :=
    Nat.mul_le_mul_left 10000 (Nat.add_le_add heS hH)
  have h2 : s24 * 35550 + bon + n0 * 59217 + (a0 + b0) * 55550 +
      (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 0 <
      10000 * (4 * s24 + cS + ((a0 + a1) * b + a2 * (n0 + bhit))) + 118434 :=
    lt_of_lt_of_le h (Nat.add_le_add_right h1 _)
  have hB1 : (b0 + b1) * 45550 + n0 * 45550 = b * 45550 := by rw [← Nat.add_mul]; congr 1; omega
  have hA1 : (a0 + a1) * 38825 + a2 * 38825 = ar * 38825 := by rw [← Nat.add_mul, hA]
  have hM1 : (a0 + a1) * (n0 + bhit) * 10000 + a2 * (n0 + bhit) * 10000 = ar * (n0 + bhit) * 10000 := by
    rw [← Nat.add_mul, ← Nat.add_mul, hA]
  have hM2 : 10000 * (4 * s24 + cS + ((a0 + a1) * b + a2 * (n0 + bhit))) =
      40000 * s24 + cS * 10000 + (a0 + a1) * b * 10000 + a2 * (n0 + bhit) * 10000 := by ring
  rw [hM2] at h2
  linarith
private lemma simp_59_raw_a2 {s24 bon n0 ar b a0 b0 a1 b1 a2 b2 bhit eS eH2 cS M : ℕ}
    (h : s24 * (59217 - 20000 - 3667) + bon + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
         (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
         bhit * 3667 + 0 < 10000 * (eS + eH2) + 2 * 59217)
    (heS : eS ≤ 4 * s24 + cS) (hH : eH2 ≤ M)
    (hA : a0 + a1 + a2 = ar) (hB : n0 + b0 + b1 + b2 = b) (hb20 : b2 = 0) (ha01 : a0 + a1 = 0) :
    n0 * 13667 + bon + b * 45550 + ar * 38825 + bhit * 3667 <
    s24 * 4450 + cS * 10000 + M * 10000 + 118434 := by
  have h1 : 10000 * (eS + eH2) ≤ 10000 * (4 * s24 + cS + M) := Nat.mul_le_mul_left 10000 (Nat.add_le_add heS hH)
  have h2 : s24 * 35550 + bon + n0 * 59217 + (a0 + b0) * 55550 +
      (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 0 <
      10000 * (4 * s24 + cS + M) + 118434 :=
    lt_of_lt_of_le h (Nat.add_le_add_right h1 _)
  have hB1 : (b0 + b1) * 45550 + n0 * 45550 = b * 45550 := by rw [← Nat.add_mul]; congr 1; omega
  have hA2 : a2 = ar := by omega
  rw [hA2] at h2
  linarith
private lemma arith_714_H2_smallA (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true))
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24)
    (hjump : (n0 - 2) * (cn - 40001) < s24 * (40001 - (cn - 20000 - ds4)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : no22 = true → 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (cn - 20000 - ds4) + bonus + n0 * cn + (a0 + b0) * (cn - ds4) +
            (a1 + b1) * (cn - 10000 - ds4) + (a2 + b2) * (cn - 20000 - ds3) +
            bhit * ds4 + (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) - 2 * cn <
            10000 * (eS + eH2))
    (heH2_triv : eH2 ≤ ar * b) (hA4 : ar ≤ 4) : False := by
  have hrhs' := sub_lt_to_lt_add hrhs
  clear hrhs
  have hite_f : no22 = false → (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0 := fun h => by simp [h]
  have hite_b2 : no22 = true →
      (b2 = 0 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0) ∨
      (1 ≤ b2 ∧ 4 ≤ a0 + a1 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 4 * ds4) := fun hno => by
    by_cases h1 : 1 ≤ b2
    · exact Or.inr ⟨h1, hB2_no hno h1, by simp [hno, h1]⟩
    · exact Or.inl ⟨by omega, by simp [hno, h1]⟩
  rcases (by omega : ar = 0 ∨ ar = 1 ∨ ar = 2 ∨ ar = 3 ∨ ar = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases (by omega : n0 = 4 ∨ n0 = 5 ∨ n0 = 6) with rfl | rfl | rfl <;>
    simp only [show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte] at heS <;>
    have hrhs'' := subst_eS_eH2 hrhs' heS heH2_triv <;>
    clear hrhs' heS heH2_triv <;>
    rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨h59, ⟨hn04, hs11, he2, rfl⟩ | ⟨hn05, hs16, he4, rfl⟩ | ⟨hn06, hs19, he6, rfl⟩⟩
  all_goals (try (exfalso; omega))
  all_goals
    rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · first | omega | (rw [hite_f rfl] at hrhs''; omega)
    · first | omega | (rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs'' <;> omega)
    · rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs'' <;> omega
private lemma arith_714_H2_smallB (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true))
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24)
    (hjump : (n0 - 2) * (cn - 40001) < s24 * (40001 - (cn - 20000 - ds4)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : no22 = true → 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (cn - 20000 - ds4) + bonus + n0 * cn + (a0 + b0) * (cn - ds4) +
            (a1 + b1) * (cn - 10000 - ds4) + (a2 + b2) * (cn - 20000 - ds3) +
            bhit * ds4 + (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) - 2 * cn <
            10000 * (eS + eH2))
    (heH2_triv : eH2 ≤ ar * b)
    (heH2_no22 : no22 = true → eH2 ≤ (a0 + a1) * b + a2 * (n0 + bhit))
    (heH2_nb5 : no22 = true → a0 + a1 = 0 → bhit = 1 → n0 = 4 → 6 ≤ ar → eH2 ≤ 4 * ar + 1)
    (hB5 : b ≤ 5) : False := by
  have hrhs' := sub_lt_to_lt_add hrhs
  clear hrhs
  have hite_f : no22 = false → (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0 := fun h => by simp [h]
  have hite_b2 : no22 = true →
      (b2 = 0 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0) ∨
      (1 ≤ b2 ∧ 4 ≤ a0 + a1 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 4 * ds4) := fun hno => by
    by_cases h1 : 1 ≤ b2
    · exact Or.inr ⟨h1, hB2_no hno h1, by simp [hno, h1]⟩
    · exact Or.inl ⟨by omega, by simp [hno, h1]⟩
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by rcases hS24_le3E with h | ⟨h59, _⟩; exact h; omega
    subst hbon; have hn0 : n0 = 4 := by omega
    subst hn0; simp only [↓reduceIte] at heS; rw [hite_f rfl] at hrhs'
    rcases (by omega : b = 4 ∨ b = 5) with rfl | rfl <;> omega
  · have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by rcases hS24_le3E with h | ⟨h59, _⟩; exact h; omega
    subst hbon; have hn0 : n0 = 4 := by omega
    subst hn0; simp only [↓reduceIte] at heS; have hno := heH2_no22 rfl
    rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs'
    · rcases (by omega : b = 4 ∨ b = 5) with rfl | rfl <;>
      rcases (by omega : bhit = 0 ∨ bhit = 1) with rfl | rfl <;> omega
    · rcases (by omega : b = 4 ∨ b = 5) with rfl | rfl <;> omega
  · have hno := heH2_no22 rfl
    rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs'
    · rcases (by omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
      · simp only [↓reduceIte] at heS
        rcases (by omega : b = 4 ∨ b = 5) with rfl | rfl
        · rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, rfl⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩ <;> omega
        · rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, rfl⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
          · rcases (by omega : bhit = 0 ∨ bhit = 1) with rfl | rfl
            · omega
            · by_cases hA01 : a0 + a1 = 0
              · by_cases hA6 : 6 ≤ ar
                · have := heH2_nb5 rfl hA01 rfl rfl hA6; omega
                · omega
              · omega
          · rcases (by omega : bhit = 0 ∨ bhit = 1) with rfl | rfl
            · omega
            · by_cases hA01 : a0 + a1 = 0
              · by_cases hA6 : 6 ≤ ar
                · have := heH2_nb5 rfl hA01 rfl rfl hA6; omega
                · omega
              · omega
          · omega
          · omega
      · simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at heS
        have hb5 : b = 5 := by omega
        have hbh0 : bhit = 0 := by omega
        subst hb5; subst hbh0
        rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨h4, _⟩ | ⟨_, hs16, he4, rfl⟩ | ⟨h6, _⟩⟩ <;> omega
    · rcases (by omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
      · simp only [↓reduceIte] at heS
        have hb5 : b = 5 := by omega
        subst hb5
        rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, rfl⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩ <;> omega
      · omega
private lemma arith_714_H2_big_k6_le13 (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true))
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24) (hA5 : 5 ≤ ar) (hB6 : 6 ≤ b) (hB13 : b ≤ 13)
    (hjump : (n0 - 2) * (cn - 40001) < s24 * (40001 - (cn - 20000 - ds4)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : no22 = true → 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (cn - 20000 - ds4) + bonus + n0 * cn + (a0 + b0) * (cn - ds4) +
            (a1 + b1) * (cn - 10000 - ds4) + (a2 + b2) * (cn - 20000 - ds3) +
            bhit * ds4 + (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) - 2 * cn <
            10000 * (eS + eH2))
    (hB1b : 10000 * eH2 ≤ (n0 + a0 + b0) * 50500 + (a1 + b1) * 41500 + (a2 + b2) * 40001 - 2 * 50500)
    (hK6 : (6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∨
           (6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))) : False := by
  have hrhs' := cancel_eH2 (sub_lt_to_lt_add hrhs) (le_sub_to_add_le hB1b (by omega))
  have hK6' : (6 ≤ ar ∧ (9 ≤ n0 + b0 ∨ (1 ≤ b1 + b2 ∧ 8 ≤ n0 + b0)) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∨
              (8 ≤ a0 ∧ (9 ≤ a0 ∨ (1 ≤ a1 + a2 ∧ 8 ≤ a0)) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1)) := by
    rcases hK6 with ⟨h0, h1, h2⟩ | ⟨_, h1, h2⟩
    · left; refine ⟨h0, ?_, h2⟩; split_ifs at h1 <;> omega
    · right; refine ⟨by split_ifs at h1 <;> omega, ?_, h2⟩; split_ifs at h1 <;> omega
  have hA6 : 6 ≤ ar := by rcases hK6' with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  clear hrhs hB1b hK6
  have hite_f : no22 = false → (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0 := fun h => by simp [h]
  have hite_b2 : no22 = true →
      (b2 = 0 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0) ∨
      (1 ≤ b2 ∧ 4 ≤ a0 + a1 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 4 * ds4) := fun hno => by
    by_cases h1 : 1 ≤ b2
    · exact Or.inr ⟨h1, hB2_no hno h1, by simp [hno, h1]⟩
    · exact Or.inl ⟨by omega, by simp [hno, h1]⟩
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hn0 : n0 = 4 := by clear hrhs'; omega
    subst hn0; have hs24 : 15 ≤ s24 := by clear hrhs'; omega
    clear hrhs'; omega
  · have hn0 : n0 = 4 := by clear hrhs'; omega
    subst hn0; have hs24 : 14 ≤ s24 := by clear hrhs'; omega
    clear hrhs'; omega
  · rcases (by clear hrhs'; omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
    · have hs24 : 9 ≤ s24 := by clear hrhs'; omega
      clear hjump; simp only [↓reduceIte] at heS
      have hS_ub : s24 * 4450 + ar * 1176 ≤ bonus + 64906 := by
        rcases hS24_le3E with ⟨_, rfl⟩ | ⟨_, ⟨_, hs11, _, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
        · linarith only [hA6, hSA19]
        · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
          linarith only [hbon, hsub, hSA19]
        · linarith only [h5]
        · linarith only [h6]
      have hrhs'' := simp_59_k6le hrhs' (by clear hrhs' hS_ub; omega : eS ≤ 4 * s24 + 0) hAsum hBsum
      clear hrhs' heS hbhit hS24_7 hN0_B hB2_no hite_f
      rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs''
      · rcases hK6' with ⟨_, h1, h2⟩ | ⟨ha8, _, h2⟩
        · have hA : 31130 ≤ a0 * 6226 + a1 * 5226 := by rcases h2 with h | h <;> linarith only [h]
          have hB : 19546 + b * 1176 ≤ b0 * 6226 + b1 * 5226 := by
            rcases h1 with h | ⟨h1a, h1b⟩
            · linarith only [h, hBsum, hb20]
            · linarith only [h1a, h1b, hBsum, hb20]
          linarith only [hrhs'', hS_ub, hA, hB]
        · have hA : 49808 ≤ a0 * 6226 + a1 * 5226 := by linarith only [ha8]
          have hB : 3396 + b * 1176 ≤ b0 * 6226 + b1 * 5226 := by linarith only [hB6, hBsum, hb20]
          have hS2 : s24 * 4450 + ar * 1176 ≤ bonus + 58358 := by
            rcases hS24_le3E with ⟨_, rfl⟩ | ⟨_, ⟨_, hs11, _, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
            · linarith only [ha8, hAsum, hSA19]
            · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
              linarith only [hbon, hsub, hSA19]
            · linarith only [h5]
            · linarith only [h6]
          linarith only [hrhs'', hS2, hA, hB]
      · rcases hK6' with ⟨_, h1, h2⟩ | ⟨ha8, _, h2⟩
        · have hA : 31130 ≤ a0 * 6226 + a1 * 5226 := by rcases h2 with h | h <;> linarith only [h]
          have hB : 39572 ≤ b0 * 6226 + b1 * 5226 + 4 * 3667 := by rcases h1 with h | ⟨_, h⟩ <;> linarith only [h]
          have hb_ub : b * 1176 ≤ 15288 := by linarith only [hB13]
          linarith only [hrhs'', hS_ub, hA, hB, hb_ub]
        · have hA : 49808 ≤ a0 * 6226 + a1 * 5226 := by linarith only [ha8]
          have hB : 20894 ≤ b0 * 6226 + b1 * 5226 + 4 * 3667 := by rcases h2 with h | h <;> linarith only [h]
          have hb_ub : b * 1176 ≤ 15288 := by linarith only [hB13]
          have hS2 : s24 * 4450 + ar * 1176 ≤ bonus + 58358 := by
            rcases hS24_le3E with ⟨_, rfl⟩ | ⟨_, ⟨_, hs11, _, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
            · linarith only [ha8, hAsum, hSA19]
            · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
              linarith only [hbon, hsub, hSA19]
            · linarith only [h5]
            · linarith only [h6]
          linarith only [hrhs'', hS2, hA, hB, hb_ub]
    · have hs24 : s24 = 13 := by clear hrhs'; omega
      subst hs24; clear hjump; simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at heS
      have ⟨h3e, hbon⟩ : 13 ≤ 3 * e4 ∧ bonus = 0 := by
        clear hrhs'; rcases hS24_le3E with h | ⟨_, ⟨h4, _⟩ | ⟨_, hs16, _⟩ | ⟨h6, _⟩⟩; exact h; omega; omega; omega
      subst hbon; have har6 : ar = 6 := by clear hrhs'; omega
      have hrhs'' := simp_59_k6le hrhs' heS hAsum hBsum
      clear hrhs' heS hbhit hS24_7 hN0_B hB2_no hite_f
      rcases hK6' with ⟨_, h1, h2⟩ | ⟨ha8, _, _⟩
      · have hA : 31130 ≤ a0 * 6226 + a1 * 5226 := by rcases h2 with h | h <;> linarith only [h]
        rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs''
        · have hB : 13320 + b * 1176 ≤ b0 * 6226 + b1 * 5226 := by
            rcases h1 with h | ⟨h1a, h1b⟩
            · linarith only [h, hBsum, hb20]
            · linarith only [h1a, h1b, hBsum, hb20]
          linarith only [hrhs'', hA, hB, har6]
        · have hB : 33346 ≤ b0 * 6226 + b1 * 5226 + 4 * 3667 := by rcases h1 with h | ⟨_, h⟩ <;> linarith only [h]
          have hb_ub : b * 1176 ≤ 15288 := by linarith only [hB13]
          linarith only [hrhs'', hA, hB, hb_ub, har6]
      · linarith only [ha8, har6, hAsum]
private lemma arith_714_H2_big_k6_gt13 (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true))
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24) (hA5 : 5 ≤ ar) (hB14 : 14 ≤ b)
    (hjump : (n0 - 2) * (cn - 40001) < s24 * (40001 - (cn - 20000 - ds4)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : no22 = true → 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (cn - 20000 - ds4) + bonus + n0 * cn + (a0 + b0) * (cn - ds4) +
            (a1 + b1) * (cn - 10000 - ds4) + (a2 + b2) * (cn - 20000 - ds3) +
            bhit * ds4 + (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) - 2 * cn <
            10000 * (eS + eH2))
    (hB1 : 10000 * eH2 ≤ (n0 + a0 + b0) * 51000 + (a1 + b1) * 43000 + (a2 + b2) * 40001 - 2 * 51000)
    (hK6 : (6 ≤ ar ∧ 9 ≤ n0 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∨
           (6 ≤ b ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1))) : False := by
  have hrhs' := cancel_eH2 (sub_lt_to_lt_add hrhs) (le_sub_to_add_le hB1 (by omega))
  have hK6' : (6 ≤ ar ∧ (9 ≤ n0 + b0 ∨ (1 ≤ b1 + b2 ∧ 8 ≤ n0 + b0)) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∨
              (8 ≤ a0 ∧ (9 ≤ a0 ∨ (1 ≤ a1 + a2 ∧ 8 ≤ a0)) ∧ (5 ≤ n0 + b0 ∨ 6 ≤ n0 + b0 + b1)) := by
    rcases hK6 with ⟨h0, h1, h2⟩ | ⟨_, h1, h2⟩
    · left; refine ⟨h0, ?_, h2⟩; split_ifs at h1 <;> omega
    · right; refine ⟨by split_ifs at h1 <;> omega, ?_, h2⟩; split_ifs at h1 <;> omega
  have hA6 : 6 ≤ ar := by rcases hK6' with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  clear hrhs hB1 hK6
  have hite_f : no22 = false → (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0 := fun h => by simp [h]
  have hite_b2 : no22 = true →
      (b2 = 0 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0) ∨
      (1 ≤ b2 ∧ 4 ≤ a0 + a1 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 4 * ds4) := fun hno => by
    by_cases h1 : 1 ≤ b2
    · exact Or.inr ⟨h1, hB2_no hno h1, by simp [hno, h1]⟩
    · exact Or.inl ⟨by omega, by simp [hno, h1]⟩
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hn0 : n0 = 4 := by clear hrhs'; omega
    subst hn0; have hs24 : 15 ≤ s24 := by clear hrhs'; omega
    clear hrhs'; omega
  · have hn0 : n0 = 4 := by clear hrhs'; omega
    subst hn0; have hs24 : 14 ≤ s24 := by clear hrhs'; omega
    clear hrhs'; omega
  · have hn0 : n0 = 4 := by clear hrhs'; omega
    subst hn0; have hs24 : 9 ≤ s24 := by clear hrhs'; omega
    clear hjump; simp only [↓reduceIte] at heS
    have hrhs'' := simp_59_k6gt hrhs' (by clear hrhs'; omega : eS ≤ 4 * s24 + 0) hAsum hBsum
    clear hrhs' heS hbhit hS24_7 hN0_B hB2_no hite_f
    rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs''
    · rcases hK6' with ⟨_, h1, h2⟩ | ⟨ha8, _, h2⟩
      · have hA : 22356 ≤ a0 * 5726 + a1 * 3726 := by rcases h2 with h | h <;> linarith only [h]
        have hB : 28796 + b * 1176 ≤ b0 * 5726 + b1 * 3726 := by
          rcases h1 with h | ⟨_, h⟩ <;> linarith only [h, hB14, hBsum, hb20]
        have hS : s24 * 4450 + ar * 1176 ≤ bonus + 61632 := by
          rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, _, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
          · have h12 : s24 ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (by linarith only [h3e, hB14, hA6, hsum_AB] : 4 * s24 < 4 * 13))
            linarith only [h12, hSA19]
          · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
            linarith only [hbon, hsub, hSA19]
          · linarith only [h5]
          · linarith only [h6]
        linarith only [hrhs'', hS, hA, hB]
      · have hA : 45808 ≤ a0 * 5726 + a1 * 3726 := by linarith only [ha8]
        have hB : 20796 + b * 1176 ≤ b0 * 5726 + b1 * 3726 := by linarith only [hB14, hBsum, hb20]
        have hS : s24 * 4450 + ar * 1176 ≤ bonus + 58358 := by
          rcases hS24_le3E with ⟨_, rfl⟩ | ⟨_, ⟨_, hs11, _, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
          · linarith only [ha8, hAsum, hSA19]
          · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
            linarith only [hbon, hsub, hSA19]
          · linarith only [h5]
          · linarith only [h6]
        linarith only [hrhs'', hS, hA, hB]
    · rcases hK6' with ⟨_, h1, h2⟩ | ⟨ha8, _, h2⟩
      · have hA : 22356 ≤ a0 * 5726 + a1 * 3726 := by rcases h2 with h | h <;> linarith only [h]
        have hB : 37572 ≤ b0 * 5726 + b1 * 3726 + 4 * 3667 := by rcases h1 with h | ⟨_, h⟩ <;> linarith only [h]
        have hS : s24 * 4450 + (ar + b) * 1176 ≤ bonus + 78096 := by
          rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
          · have h12 : s24 ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (by linarith only [h3e, hB14, hA6, hsum_AB] : 4 * s24 < 4 * 13))
            linarith only [h12, h3e, hsum_AB]
          · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
            linarith only [hbon, hsub, he2, hsum_AB]
          · linarith only [h5]
          · linarith only [h6]
        linarith only [hrhs'', hS, hA, hB]
      · have hA : 45808 ≤ a0 * 5726 + a1 * 3726 := by linarith only [ha8]
        have hB : 20394 ≤ b0 * 5726 + b1 * 3726 + 4 * 3667 := by rcases h2 with h | h <;> linarith only [h]
        have hS : s24 * 4450 + (ar + b) * 1176 ≤ bonus + 75214 := by
          rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
          · linarith only [ha8, hAsum, hSA19, h3e, hsum_AB]
          · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
            linarith only [hbon, hsub, he2, hsum_AB]
          · linarith only [h5]
          · linarith only [h6]
        linarith only [hrhs'', hS, hA, hB]
private lemma arith_714_H2_big_k5 (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true))
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24) (hA5 : 5 ≤ ar) (hB6 : 6 ≤ b)
    (hjump : (n0 - 2) * (cn - 40001) < s24 * (40001 - (cn - 20000 - ds4)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : no22 = true → 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (cn - 20000 - ds4) + bonus + n0 * cn + (a0 + b0) * (cn - ds4) +
            (a1 + b1) * (cn - 10000 - ds4) + (a2 + b2) * (cn - 20000 - ds3) +
            bhit * ds4 + (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) - 2 * cn <
            10000 * (eS + eH2))
    (heH2_no22 : no22 = true → eH2 ≤ (a0 + a1) * b + a2 * (n0 + bhit))
    (hB2 : 10000 * eH2 ≤ (n0 + a0 + b0) * 43200 + (a1 + b1) * 43200 + (a2 + b2) * 40001 - 2 * 43200)
    (hK5 : (5 ≤ ar ∧ 13 ≤ max (n0 + b0 + b1) (if 1 ≤ b2 then n0 + b0 + 1 else 0)) ∨
           (5 ≤ b ∧ 13 ≤ max (a0 + a1) (if 1 ≤ a2 then a0 + 1 else 0))) : False := by
  have hrhs' := sub_lt_to_lt_add hrhs
  have hB2' := le_sub_to_add_le hB2 (by omega : 2 * 43200 ≤ (n0 + a0 + b0) * 43200)
  have hcomb := cancel_eH2 hrhs' hB2'
  have h13_b : 13 ≤ b ∧ (13 ≤ n0 + b0 + b1 ∨ (1 ≤ b2 ∧ 12 ≤ n0 + b0)) := by
    rcases hK5 with ⟨_, h1⟩ | ⟨_, h1⟩
    · split_ifs at h1 <;> omega
    · exfalso; split_ifs at h1 <;> omega
  clear hrhs hB2 hB2' hK5
  have hite_f : no22 = false → (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0 := fun h => by simp [h]
  have hite_b2 : no22 = true →
      (b2 = 0 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0) ∨
      (1 ≤ b2 ∧ 4 ≤ a0 + a1 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 4 * ds4) := fun hno => by
    by_cases h1 : 1 ≤ b2
    · exact Or.inr ⟨h1, hB2_no hno h1, by simp [hno, h1]⟩
    · exact Or.inl ⟨by omega, by simp [hno, h1]⟩
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hn0 : n0 = 4 := by clear hrhs' hcomb; omega
    subst hn0; have hs24 : 15 ≤ s24 := by clear hrhs' hcomb; omega
    clear hrhs' hcomb; omega
  · have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by clear hrhs' hcomb; rcases hS24_le3E with h | ⟨h59, _⟩; exact h; omega
    subst hbon; have hn0 : n0 = 4 := by clear hrhs' hcomb; omega
    subst hn0; have hs24 : s24 = 14 := by clear hrhs' hcomb; omega
    subst hs24; clear hjump hrhs' heH2_no22; simp only [↓reduceIte] at heS
    have hcomb' := simp_60_k5 hcomb heS; clear hcomb heS
    rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hcomb'
    · have hB : 7564 ≤ (b0 + b1) * 3821 := by linarith only [h13_b.1, hBsum, hb20]
      linarith only [hcomb', hB]
    · linarith only [hcomb']
  · have hno := heH2_no22 rfl
    rcases (by clear hrhs' hcomb; omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
    · have hs24 : 9 ≤ s24 := by clear hrhs' hcomb; omega
      clear hjump; simp only [↓reduceIte] at heS
      have hcomb' := simp_59_k5 hcomb (by clear hrhs' hcomb; omega : eS ≤ 4 * s24 + 0) hAsum hBsum; clear hcomb
      rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
      · rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs' hcomb'
        · have hcomb0 := simp_59_k5_b20 0 0 hBsum hb20 hcomb'
          by_cases hbig : 5 ≤ bhit ∨ 16 ≤ b
          · rcases hbig with hbh | hb16
            · have hS : s24 * 4450 + ar * 1176 ≤ 68180 := by linarith only [hA5, hSA19]
              have hB : 48885 ≤ b * 2350 + bhit * 3667 := by linarith only [h13_b.1, hbh]
              linarith only [hcomb0, hS, hB]
            · have hS : s24 * 4450 + ar * 1176 ≤ 51810 := by linarith only [hb16, hBE19, h3e, hSA19]
              have hB : 37600 ≤ b * 2350 := by linarith only [hb16]
              linarith only [hcomb0, hS, hB]
          · have hno0 := simp_59_raw_no22 hrhs' (by clear hrhs' hcomb' hcomb0; omega : eS ≤ 4 * s24 + 0) hno hAsum hBsum hb20
            obtain ⟨a01, ha01_eq⟩ : ∃ x, x = a0 + a1 := ⟨a0 + a1, rfl⟩
            rw [← ha01_eq] at hcomb0 hno0
            have h3b : s24 + 3 * b ≤ 57 := by linarith only [h3e, hBE19]
            have h3s : 4 * s24 + 3 * ar + 3 * b ≤ 111 := by linarith only [h3e, hsum_AB]
            have ha01_le : a01 ≤ ar := by linarith only [ha01_eq, hAsum]
            have hbh_b : 4 + bhit ≤ b := by linarith only [hbhit, hBsum, hb20]
            rcases (by clear hrhs' hcomb' hcomb0 hno0; omega : b = 13 ∨ b = 14 ∨ b = 15) with rfl | rfl | rfl <;>
            rcases (by clear hrhs' hcomb' hcomb0 hno0; omega : bhit = 0 ∨ bhit = 1 ∨ bhit = 2 ∨ bhit = 3 ∨ bhit = 4) with rfl | rfl | rfl | rfl | rfl <;>
            linarith only [hcomb0, hno0, hA5, hSA19, hs24, h3b, h3s, ha01_le, hbh_b]
        · have hA : 14104 ≤ a0 * 13526 + a1 * 3526 := by linarith only [ha01]
          have hB : 31734 ≤ b0 * 13526 + b1 * 3526 := by rcases h13_b.2 with h | ⟨_, h⟩ <;> linarith only [h]
          have hS : s24 * 4450 + (ar + b) * 1176 ≤ 83860 := by linarith only [hA5, hSA19, h3e, hsum_AB]
          linarith only [hcomb', hA, hB, hS]
      · clear hrhs' heH2_no22 hno heS hite_f hB2_no
        have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
        rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hcomb'
        · have hcomb0 := simp_59_k5_b20 bonus 0 hBsum hb20 hcomb'
          have hS : s24 * 4450 + ar * 1176 ≤ bonus + 48544 := by linarith only [hbon, hsub, hSA19]
          have hB : 30550 ≤ b * 2350 := by linarith only [h13_b.1]
          linarith only [hcomb0, hS, hB]
        · have hA : 14104 ≤ a0 * 13526 + a1 * 3526 := by linarith only [ha01]
          have hB : 31734 ≤ b0 * 13526 + b1 * 3526 := by rcases h13_b.2 with h | ⟨_, h⟩ <;> linarith only [h]
          have hS : s24 * 4450 + (ar + b) * 1176 ≤ bonus + 67360 := by linarith only [hbon, hsub, he2, hsum_AB]
          linarith only [hcomb', hA, hB, hS]
      · linarith only [h5]
      · linarith only [h6]
    · have hs24 : 13 ≤ s24 := by clear hrhs' hcomb; omega
      clear hjump; simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at heS
      have hcomb' := simp_59_k5 hcomb heS hAsum hBsum; clear hcomb
      have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by
        clear hrhs' hcomb'; rcases hS24_le3E with h | ⟨_, ⟨h4, _⟩ | ⟨_, hs16, _⟩ | ⟨h6, _⟩⟩; exact h; omega; omega; omega
      subst hbon
      rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hrhs' hcomb'
      · have hcomb0 := simp_59_k5_b20 0 1 hBsum hb20 hcomb'
        by_cases hbig : 5 ≤ bhit ∨ 15 ≤ b
        · rcases hbig with hbh | hb15
          · have hS : s24 * 4450 + ar * 1176 ≤ 68180 := by linarith only [hA5, hSA19]
            have hB : 48885 ≤ b * 2350 + bhit * 3667 := by linarith only [h13_b.1, hbh]
            linarith only [hcomb0, hS, hB]
          · linarith only [hb15, hBE19, h3e, hs24]
        · have hno0 := simp_59_raw_no22 hrhs' heS hno hAsum hBsum hb20
          obtain ⟨a01, ha01_eq⟩ : ∃ x, x = a0 + a1 := ⟨a0 + a1, rfl⟩
          rw [← ha01_eq] at hcomb0 hno0
          have h3b : s24 + 3 * b ≤ 57 := by linarith only [h3e, hBE19]
          have h3s : 4 * s24 + 3 * ar + 3 * b ≤ 111 := by linarith only [h3e, hsum_AB]
          have ha01_le : a01 ≤ ar := by linarith only [ha01_eq, hAsum]
          have hbh_b : 5 + bhit ≤ b := by linarith only [hbhit, hBsum, hb20]
          rcases (by clear hrhs' hcomb' hcomb0 hno0; omega : b = 13 ∨ b = 14) with rfl | rfl <;>
          rcases (by clear hrhs' hcomb' hcomb0 hno0; omega : bhit = 0 ∨ bhit = 1 ∨ bhit = 2 ∨ bhit = 3 ∨ bhit = 4) with rfl | rfl | rfl | rfl | rfl <;>
          linarith only [hcomb0, hno0, hA5, hSA19, hs24, h3b, h3s, ha01_le, hbh_b]
      · have hA : 14104 ≤ a0 * 13526 + a1 * 3526 := by linarith only [ha01]
        have hB : 28208 ≤ b0 * 13526 + b1 * 3526 := by rcases h13_b.2 with h | ⟨_, h⟩ <;> linarith only [h]
        have hS : s24 * 4450 + (ar + b) * 1176 ≤ 83860 := by linarith only [hA5, hSA19, h3e, hsum_AB]
        linarith only [hcomb', hA, hB, hS]
private lemma arith_714_H2_big_b3_12 (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true))
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24) (hA5 : 5 ≤ ar) (hB6 : 6 ≤ b)
    (hjump : (n0 - 2) * (cn - 40001) < s24 * (40001 - (cn - 20000 - ds4)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : no22 = true → 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (cn - 20000 - ds4) + bonus + n0 * cn + (a0 + b0) * (cn - ds4) +
            (a1 + b1) * (cn - 10000 - ds4) + (a2 + b2) * (cn - 20000 - ds3) +
            bhit * ds4 + (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) - 2 * cn <
            10000 * (eS + eH2))
    (heH2_no22 : no22 = true → eH2 ≤ (a0 + a1) * b + a2 * (n0 + bhit))
    (hB3 : 10000 * eH2 ≤ (n0 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001 - 2 * 40001) : False := by
  have hrhs' := sub_lt_to_lt_add hrhs
  have hB3' := le_sub_to_add_le hB3 (by omega : 2 * 40001 ≤ (n0 + a0 + b0) * 40001)
  have hcomb := cancel_eH2 hrhs' hB3'
  have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by rcases hS24_le3E with h | ⟨h59, _⟩; exact h; rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  subst hbon; clear hrhs hB3 hB3' hS24_le3E
  have hite_f : no22 = false → (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0 := fun h => by simp [h]
  have hite_b2 : no22 = true →
      (b2 = 0 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 0) ∨
      (1 ≤ b2 ∧ 4 ≤ a0 + a1 ∧ (if no22 = true ∧ 1 ≤ b2 then 4 * ds4 else 0) = 4 * ds4) := fun hno => by
    by_cases h1 : 1 ≤ b2
    · exact Or.inr ⟨h1, hB2_no hno h1, by simp [hno, h1]⟩
    · exact Or.inl ⟨by omega, by simp [hno, h1]⟩
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hn0 : n0 = 4 := by clear hrhs' hcomb; omega
    subst hn0; have hs24 : 15 ≤ s24 := by clear hrhs' hcomb; omega
    clear hrhs' hcomb; omega
  · have hn0 : n0 = 4 := by clear hrhs' hcomb; omega
    subst hn0; have hs24 : s24 = 14 := by clear hrhs' hcomb; omega
    subst hs24; clear hjump hrhs' heH2_no22; simp only [↓reduceIte] at heS
    have hcomb' := simp_60_b3 hcomb heS; clear hcomb heS
    have hA : 1350 ≤ (a0 + a1 + a2) * 270 := by linarith only [hA5, hAsum]
    rcases hite_b2 rfl with ⟨hb20, h0⟩ | ⟨hb21, ha01, h0⟩ <;> rw [h0] at hcomb' <;> linarith only [hcomb', hA]
private lemma arith_714_H2_big_b3_20 (bonus s24 n0 e4 ar b a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hS24_le3E : (s24 ≤ 3 * e4 ∧ bonus = 0) ∨
                 (59217 = 59217 ∧ ((n0 = 4 ∧ 11 ≤ s24 ∧ 2 ≤ e4 ∧ bonus = (s24 - 8) * 3275) ∨
                                   (n0 = 5 ∧ 16 ≤ s24 ∧ 4 ≤ e4 ∧ bonus = (s24 - 12) * 3275) ∨
                                   (n0 = 6 ∧ s24 = 19 ∧ 6 ≤ e4 ∧ bonus = 6550))))
    (hsum_AB : (s24 + ar) + (b + e4) ≤ 37) (hSA19 : s24 + ar ≤ 19) (hBE19 : b + e4 ≤ 19)
    (hN0_4 : 4 ≤ n0) (hN0_6 : n0 ≤ 6) (hN0_B : n0 ≤ b) (hS24_7 : 7 ≤ s24) (hA5 : 5 ≤ ar) (hB6 : 6 ≤ b)
    (hjump : (n0 - 2) * (59217 - 40001) < s24 * (40001 - (59217 - 20000 - 3667)))
    (hAsum : a0 + a1 + a2 = ar) (hBsum : n0 + b0 + b1 + b2 = b) (hbhit : bhit ≤ b0 + b1)
    (hB2_no : 1 ≤ b2 → 4 ≤ a0 + a1)
    (heS : eS ≤ (if n0 = 4 then 4 * s24 else if n0 = 5 then 4 * s24 + 1 else 4 * s24 + 10))
    (hrhs : s24 * (59217 - 20000 - 3667) + bonus + n0 * 59217 + (a0 + b0) * (59217 - 3667) +
            (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
            bhit * 3667 + (if true = true ∧ 1 ≤ b2 then 4 * 3667 else 0) - 2 * 59217 <
            10000 * (eS + eH2))
    (heH2_no22 : eH2 ≤ (a0 + a1) * b + a2 * (n0 + bhit))
    (heH2_nb5 : a0 + a1 = 0 → bhit = 1 → n0 = 4 → 6 ≤ ar → eH2 ≤ 4 * ar + 1)
    (heH2_a2_b6 : a0 + a1 = 0 → 6 ≤ ar → b = 6 → eH2 ≤ 4 * ar + 10)
    (hB3 : 10000 * eH2 ≤ (n0 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001 - 2 * 40001) : False := by
  have hrhs' := sub_lt_to_lt_add hrhs
  have hB3' := le_sub_to_add_le hB3 (by omega : 2 * 40001 ≤ (n0 + a0 + b0) * 40001)
  have hcomb := cancel_eH2 hrhs' hB3'
  clear hrhs hB3 hB3'
  by_cases hb2_pos : 1 ≤ b2
  · have h4 := hB2_no hb2_pos
    simp only [hb2_pos, and_self, ↓reduceIte] at hcomb
    clear hrhs' heH2_no22 heH2_nb5 heH2_a2_b6 hB2_no
    rcases (by clear hcomb; omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
    · have hs24 : 9 ≤ s24 := by clear hcomb; omega
      clear hjump; simp only [↓reduceIte] at heS
      have hcomb' := simp_59_b3 bonus (4 * 3667) 0 (by clear hcomb; omega : eS ≤ 4 * s24 + 0) hAsum hBsum hcomb; clear hcomb heS
      have hA : 26900 ≤ a0 * 16725 + a1 * 6725 := by linarith only [h4]
      have hS : s24 * 4450 + (ar + b) * 1176 ≤ bonus + 83860 := by
        rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
        · linarith only [hA5, hSA19, h3e, hsum_AB]
        · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
          linarith only [hbon, hsub, he2, hsum_AB]
        · linarith only [h5]
        · linarith only [h6]
      linarith only [hcomb', hA, hS]
    · have hs24 : 13 ≤ s24 := by clear hcomb; omega
      clear hjump; simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at heS
      have hcomb' := simp_59_b3 bonus (4 * 3667) 1 heS hAsum hBsum hcomb; clear hcomb heS
      have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by
        clear hcomb'; rcases hS24_le3E with h | ⟨_, ⟨h4, _⟩ | ⟨_, hs16, _⟩ | ⟨h6, _⟩⟩; exact h; omega; omega; omega
      subst hbon
      have hA : 26900 ≤ a0 * 16725 + a1 * 6725 := by linarith only [h4]
      have hS : s24 * 4450 + (ar + b) * 1176 ≤ 83860 := by linarith only [hA5, hSA19, h3e, hsum_AB]
      linarith only [hcomb', hA, hS]
  · have hb20 : b2 = 0 := by clear hrhs' hcomb; omega
    simp only [hb2_pos, and_false, ↓reduceIte] at hrhs' hcomb
    clear hB2_no
    rcases (by clear hrhs' hcomb; omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
    · have hs24 : 9 ≤ s24 := by clear hrhs' hcomb; omega
      clear hjump; simp only [↓reduceIte] at heS
      have hcomb' := simp_59_b3 bonus 0 0 (by clear hrhs' hcomb; omega : eS ≤ 4 * s24 + 0) hAsum hBsum hcomb; clear hcomb
      have hcomb0 := simp_59_b3_b20 bonus 0 hBsum hb20 hcomb'
      rcases hS24_le3E with ⟨h3e, rfl⟩ | ⟨_, ⟨_, hs11, he2, hbon⟩ | ⟨h5, _⟩ | ⟨h6, _⟩⟩
      · by_cases hbig : 10 ≤ b ∨ 4 ≤ bhit
        · have hS : s24 * 4450 + ar * 1176 ≤ 68180 := by linarith only [hA5, hSA19]
          rcases hbig with hb10 | hbh4
          · have hB : 55490 ≤ b * 5549 := by linarith only [hb10]
            linarith only [hcomb0, hS, hB]
          · have hB : 59060 ≤ b * 5549 + bhit * 3667 := by linarith only [hbh4, hbhit, hBsum, hb20]
            linarith only [hcomb0, hS, hB]
        · have hno0 := simp_59_raw_no22 hrhs' (by clear hrhs' hcomb' hcomb0; omega : eS ≤ 4 * s24 + 0) heH2_no22 hAsum hBsum hb20
          have hb6_opt : a0 + a1 = 0 → 6 ≤ ar → b = 6 →
              4 * 13667 + 0 + 6 * 45550 + ar * 38825 + bhit * 3667 <
              s24 * 4450 + 0 * 10000 + (4 * ar + 10) * 10000 + 118434 := fun h0 h6 hb => by
            subst hb; exact simp_59_raw_a2 hrhs' (by clear hrhs' hcomb' hcomb0 hno0; omega : eS ≤ 4 * s24 + 0) (heH2_a2_b6 h0 h6 rfl) hAsum hBsum hb20 h0
          obtain ⟨a01, ha01_eq⟩ : ∃ x, x = a0 + a1 := ⟨a0 + a1, rfl⟩
          rw [← ha01_eq] at hcomb0 hno0 hb6_opt
          have h3b : s24 + 3 * b ≤ 57 := by linarith only [h3e, hBE19]
          have h3s : 4 * s24 + 3 * ar + 3 * b ≤ 111 := by linarith only [h3e, hsum_AB]
          have ha01_le : a01 ≤ ar := by linarith only [ha01_eq, hAsum]
          have hbh_b : 4 + bhit ≤ b := by linarith only [hbhit, hBsum, hb20]
          rcases (by clear hrhs' hcomb' hcomb0 hno0 hb6_opt; omega : b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9) with rfl | rfl | rfl | rfl <;>
          rcases (by clear hrhs' hcomb' hcomb0 hno0 hb6_opt; omega : bhit = 0 ∨ bhit = 1 ∨ bhit = 2 ∨ bhit = 3) with rfl | rfl | rfl | rfl <;>
          first
          | linarith only [hcomb0, hno0, hA5, hSA19, hs24, h3b, h3s, ha01_le, hbh_b]
          | (rcases (by clear hrhs' hcomb' hcomb0 hno0 hb6_opt; omega : a01 = 0 ∨ 1 ≤ a01) with rfl | ha1
             · rcases (by clear hrhs' hcomb' hcomb0 hno0 hb6_opt; omega : ar = 5 ∨ 6 ≤ ar) with rfl | ha6
               · linarith only [hno0, hSA19, hs24, h3b, h3s]
               · have h6 := hb6_opt rfl ha6 rfl; linarith only [h6, ha6, hSA19, hs24, h3b, h3s]
             · linarith only [hcomb0, hno0, ha1, hA5, hSA19, hs24, h3b, h3s, ha01_le])
      · have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by linarith only [hs11])
        have hS : s24 * 4450 + ar * 1176 ≤ bonus + 48544 := by linarith only [hbon, hsub, hSA19]
        have hB : 33294 ≤ b * 5549 := by linarith only [hB6]
        linarith only [hcomb0, hS, hB]
      · linarith only [h5]
      · linarith only [h6]
    · have hs24 : 13 ≤ s24 := by clear hrhs' hcomb; omega
      clear hjump; simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at heS
      have hcomb' := simp_59_b3 bonus 0 1 heS hAsum hBsum hcomb; clear hcomb
      have hcomb0 := simp_59_b3_b20 bonus 1 hBsum hb20 hcomb'
      have ⟨h3e, hbon⟩ : s24 ≤ 3 * e4 ∧ bonus = 0 := by
        clear hrhs' hcomb' hcomb0; rcases hS24_le3E with h | ⟨_, ⟨h4, _⟩ | ⟨_, hs16, _⟩ | ⟨h6, _⟩⟩; exact h; omega; omega; omega
      subst hbon
      by_cases hbig : 10 ≤ b ∨ 4 ≤ bhit
      · have hS : s24 * 4450 + ar * 1176 ≤ 68180 := by linarith only [hA5, hSA19]
        rcases hbig with hb10 | hbh4
        · have hB : 55490 ≤ b * 5549 := by linarith only [hb10]
          linarith only [hcomb0, hS, hB]
        · have hB : 64609 ≤ b * 5549 + bhit * 3667 := by linarith only [hbh4, hbhit, hBsum, hb20]
          linarith only [hcomb0, hS, hB]
      · have hno0 := simp_59_raw_no22 hrhs' heS heH2_no22 hAsum hBsum hb20
        obtain ⟨a01, ha01_eq⟩ : ∃ x, x = a0 + a1 := ⟨a0 + a1, rfl⟩
        rw [← ha01_eq] at hcomb0 hno0
        have h3b : s24 + 3 * b ≤ 57 := by linarith only [h3e, hBE19]
        have h3s : 4 * s24 + 3 * ar + 3 * b ≤ 111 := by linarith only [h3e, hsum_AB]
        have ha01_le : a01 ≤ ar := by linarith only [ha01_eq, hAsum]
        have hbh_b : 5 + bhit ≤ b := by linarith only [hbhit, hBsum, hb20]
        rcases (by clear hrhs' hcomb' hcomb0 hno0; omega : b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9) with rfl | rfl | rfl | rfl <;>
        rcases (by clear hrhs' hcomb' hcomb0 hno0; omega : bhit = 0 ∨ bhit = 1 ∨ bhit = 2 ∨ bhit = 3) with rfl | rfl | rfl | rfl <;>
        linarith only [hcomb0, hno0, hA5, hSA19, hs24, h3b, h3s, ha01_le, hbh_b]
private lemma arith_714_H2_b17 (bonus s24 e4 ar a0 a1 a2 b0 b1 b2 bhit eS eH2 : ℕ)
    (hs11 : 11 ≤ s24) (he2 : 2 ≤ e4) (hbon : bonus = (s24 - 8) * 3275)
    (hsum_AB : (s24 + ar) + (17 + e4) ≤ 37) (hA5 : 5 ≤ ar)
    (hAsum : a0 + a1 + a2 = ar) (hBsum : 4 + b0 + b1 + b2 = 17)
    (hB2_no : 1 ≤ b2 → 4 ≤ a0 + a1) (heS : eS ≤ 4 * s24)
    (hrhs : s24 * (59217 - 20000 - 3667) + bonus + 4 * 59217 + (a0 + b0) * (59217 - 3667) +
            (a1 + b1) * (59217 - 10000 - 3667) + (a2 + b2) * (59217 - 20000 - 392) +
            bhit * 3667 + (if true = true ∧ 1 ≤ b2 then 4 * 3667 else 0) - 2 * 59217 <
            10000 * (eS + eH2))
    (hbound :
      (((6 ≤ ar ∧ 9 ≤ 4 + b0 + (if 1 ≤ b1 + b2 then 1 else 0) ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1)) ∨
        (6 ≤ 17 ∧ 9 ≤ a0 + (if 1 ≤ a1 + a2 then 1 else 0) ∧ (5 ≤ 4 + b0 ∨ 6 ≤ 4 + b0 + b1))) ∧
       10000 * eH2 ≤ (4 + a0 + b0) * 52000 + (a1 + b1) * 43400 + (a2 + b2) * 40001 - 2 * 52000) ∨
      (((5 ≤ ar ∧ 13 ≤ max (4 + b0 + b1) (if 1 ≤ b2 then 4 + b0 + 1 else 0)) ∨
        (5 ≤ 17 ∧ 13 ≤ max (a0 + a1) (if 1 ≤ a2 then a0 + 1 else 0))) ∧
       10000 * eH2 ≤ (4 + a0 + b0) * 43600 + (a1 + b1) * 43600 + (a2 + b2) * 40001 - 2 * 43600) ∨
      (10000 * eH2 ≤ (4 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001 - 2 * 40001)) : False := by
  have hrhs' := sub_lt_to_lt_add hrhs
  have hsub : s24 - 8 + 8 = s24 := Nat.sub_add_cancel (by omega)
  have h1 : 10000 * eS ≤ 40000 * s24 := by omega
  have hbonus_eq : bonus + 26200 = s24 * 3275 := by linarith only [hbon, hsub]
  rcases hbound with ⟨hK6, hB⟩ | ⟨hK5, hB⟩ | hB
  · have hB' := le_sub_to_add_le hB (by omega : 2 * 52000 ≤ (4 + a0 + b0) * 52000)
    have hcomb := cancel_eH2 hrhs' hB'
    have hK6' : 4 ≤ b0 ∧ (5 ≤ a0 ∨ 6 ≤ a0 + a1) := by
      rcases hK6 with ⟨_, hb9, ha⟩ | ⟨_, ha9, _⟩
      · refine ⟨?_, ha⟩; by_cases h : 1 ≤ b1 + b2 <;> simp only [h, ↓reduceIte] at hb9 <;> omega
      · exfalso; by_cases h : 1 ≤ a1 + a2 <;> simp only [h, ↓reduceIte] at ha9 <;> omega
    by_cases hb2 : 1 ≤ b2
    · simp only [hb2, and_self, ↓reduceIte] at hcomb
      change (s24 * 35550 + bonus + 4 * 59217 + (a0 + b0) * 55550 + (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 14668) + 104000 <
             10000 * eS + ((4 + a0 + b0) * 52000 + (a1 + b1) * 43400 + (a2 + b2) * 40001) + 118434 at hcomb
      rcases hK6'.2 with ha5 | ha6
      · linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hK6'.1, ha5]
      · linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hK6'.1, ha6]
    · simp only [hb2, and_false, ↓reduceIte] at hcomb
      change (s24 * 35550 + bonus + 4 * 59217 + (a0 + b0) * 55550 + (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 0) + 104000 <
             10000 * eS + ((4 + a0 + b0) * 52000 + (a1 + b1) * 43400 + (a2 + b2) * 40001) + 118434 at hcomb
      have hb20 : b2 = 0 := by omega
      rcases hK6'.2 with ha5 | ha6
      · linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hb20, hK6'.1, ha5]
      · linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hb20, hK6'.1, ha6]
  · have hB' := le_sub_to_add_le hB (by omega : 2 * 43600 ≤ (4 + a0 + b0) * 43600)
    have hcomb := cancel_eH2 hrhs' hB'
    have hK5' : 9 ≤ b0 + b1 := by
      rcases hK5 with ⟨_, hmax⟩ | ⟨_, hmax⟩
      · by_cases h : 1 ≤ b2 <;> simp only [h, ↓reduceIte] at hmax <;> omega
      · exfalso; by_cases h : 1 ≤ a2 <;> simp only [h, ↓reduceIte] at hmax <;> omega
    by_cases hb2 : 1 ≤ b2
    · have ha4 := hB2_no hb2
      simp only [hb2, and_self, ↓reduceIte] at hcomb
      change (s24 * 35550 + bonus + 4 * 59217 + (a0 + b0) * 55550 + (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 14668) + 87200 <
             10000 * eS + ((4 + a0 + b0) * 43600 + (a1 + b1) * 43600 + (a2 + b2) * 40001) + 118434 at hcomb
      linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hK5', ha4]
    · simp only [hb2, and_false, ↓reduceIte] at hcomb
      change (s24 * 35550 + bonus + 4 * 59217 + (a0 + b0) * 55550 + (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 0) + 87200 <
             10000 * eS + ((4 + a0 + b0) * 43600 + (a1 + b1) * 43600 + (a2 + b2) * 40001) + 118434 at hcomb
      have hb20 : b2 = 0 := by omega
      linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hb20, hK5']
  · have hB' := le_sub_to_add_le hB (by omega : 2 * 40001 ≤ (4 + a0 + b0) * 40001)
    have hcomb := cancel_eH2 hrhs' hB'
    by_cases hb2 : 1 ≤ b2
    · have ha4 := hB2_no hb2
      simp only [hb2, and_self, ↓reduceIte] at hcomb
      change (s24 * 35550 + bonus + 4 * 59217 + (a0 + b0) * 55550 + (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 14668) + 80002 <
             10000 * eS + ((4 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001) + 118434 at hcomb
      linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, ha4]
    · simp only [hb2, and_false, ↓reduceIte] at hcomb
      change (s24 * 35550 + bonus + 4 * 59217 + (a0 + b0) * 55550 + (a1 + b1) * 45550 + (a2 + b2) * 38825 + bhit * 3667 + 0) + 80002 <
             10000 * eS + ((4 + a0 + b0) * 40001 + (a1 + b1) * 40001 + (a2 + b2) * 40001) + 118434 at hcomb
      have hb20 : b2 = 0 := by omega
      linarith only [hcomb, h1, hbonus_eq, hs11, he2, hsum_AB, hAsum, hBsum, hb20]
set_option maxHeartbeats 2400000 in
private lemma close_714_H2_top2 (ht2 : Top2CoreEngine) (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0)
    (hzh6 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0)
    {K1 S24 N0 H2 Arest BK1 Brest A0 A1 A2 B0 B1 B2 : Finset (Fin 19 ⊕ Fin 18)}
    (isA : Fin 19 ⊕ Fin 18 → Bool)
    (hisA_side : (∀ v, isA v = v.isLeft) ∨ (∀ v, isA v = v.isRight))
    (hRb_AB : ∀ u v, R.Adj u v → (isA u = true ∧ (!isA v) = true) ∨ ((!isA u) = true ∧ isA v = true))
    (hN0_sub : N0 ⊆ K1) (hdisj_SN : Disjoint S24 N0) (hN0_B : ∀ y ∈ N0, (!isA y) = true)
    (hN0_w0 : ∀ y ∈ N0, w y = 0) (hN0_ge4 : 4 ≤ N0.card) (hK1_w2 : ∀ v ∈ K1, w v ≤ 2)
    (hH2_mem : ∀ v, v ∈ H2 ↔ v ∈ K1 ∧ v ∉ S24)
    (hArest_mem : ∀ v, v ∈ Arest ↔ v ∈ H2 ∧ isA v = true)
    (hBK1_mem : ∀ v, v ∈ BK1 ↔ v ∈ H2 ∧ (!isA v) = true)
    (hBrest_mem : ∀ v, v ∈ Brest ↔ v ∈ BK1 ∧ v ∉ N0)
    (hA0_mem : ∀ v, v ∈ A0 ↔ v ∈ Arest ∧ w v = 0)
    (hA1_mem : ∀ v, v ∈ A1 ↔ v ∈ Arest ∧ w v = 1)
    (hA2_mem : ∀ v, v ∈ A2 ↔ v ∈ Arest ∧ w v = 2)
    (hB0_mem : ∀ v, v ∈ B0 ↔ v ∈ Brest ∧ w v = 0)
    (hB1_mem : ∀ v, v ∈ B1 ↔ v ∈ Brest ∧ w v = 1)
    (hB2_mem : ∀ v, v ∈ B2 ↔ v ∈ Brest ∧ w v = 2)
    (hA_ge5 : 5 ≤ Arest.card) (hA_le12 : Arest.card ≤ 12)
    (hB_ge5 : 5 ≤ BK1.card) (hB_le17 : BK1.card ≤ 17)
    (U0 U1 : ℕ) (hU1 : 40001 ≤ U1) (hU0 : U1 ≤ U0)
    (hmode :
      (U0 = 51000 ∧ U1 = 43000 ∧ BK1.card ≤ 16) ∨
      (U0 = 50500 ∧ U1 = 41500 ∧ BK1.card ≤ 13) ∨
      (U0 = 43200 ∧ U1 = 43200 ∧ BK1.card ≤ 16 ∧
        ¬(6 ≤ Arest.card ∧ 9 ≤ N0.card + B0.card + (if 1 ≤ B1.card + B2.card then 1 else 0) ∧ (5 ≤ A0.card ∨ 6 ≤ A0.card + A1.card)) ∧
        ¬(6 ≤ BK1.card ∧ 9 ≤ A0.card + (if 1 ≤ A1.card + A2.card then 1 else 0) ∧ (5 ≤ N0.card + B0.card ∨ 6 ≤ N0.card + B0.card + B1.card))) ∨
      (U0 = 40001 ∧ U1 = 40001 ∧
        ¬(6 ≤ Arest.card ∧ 9 ≤ N0.card + B0.card + (if 1 ≤ B1.card + B2.card then 1 else 0) ∧ (5 ≤ A0.card ∨ 6 ≤ A0.card + A1.card)) ∧
        ¬(6 ≤ BK1.card ∧ 9 ≤ A0.card + (if 1 ≤ A1.card + A2.card then 1 else 0) ∧ (5 ≤ N0.card + B0.card ∨ 6 ≤ N0.card + B0.card + B1.card)) ∧
        ¬(5 ≤ Arest.card ∧ 13 ≤ max (N0.card + B0.card + B1.card) (if 1 ≤ B2.card then N0.card + B0.card + 1 else 0)) ∧
        ¬(5 ≤ BK1.card ∧ 13 ≤ max (A0.card + A1.card) (if 1 ≤ A2.card then A0.card + 1 else 0))) ∨
      (U0 = 52000 ∧ U1 = 43400 ∧ BK1.card = 17) ∨
      (U0 = 43600 ∧ U1 = 43600 ∧ BK1.card = 17 ∧
        ¬(6 ≤ Arest.card ∧ 9 ≤ N0.card + B0.card + (if 1 ≤ B1.card + B2.card then 1 else 0) ∧ (5 ≤ A0.card ∨ 6 ≤ A0.card + A1.card)) ∧
        ¬(6 ≤ BK1.card ∧ 9 ≤ A0.card + (if 1 ≤ A1.card + A2.card then 1 else 0) ∧ (5 ≤ N0.card + B0.card ∨ 6 ≤ N0.card + B0.card + B1.card)))) :
    10000 * bipEdgesIn R H2 ≤ (N0.card + A0.card + B0.card) * U0 + (A1.card + B1.card) * U1 + (A2.card + B2.card) * 40001 - 2 * U0 := by
  classical
  have hH2_card : H2.card = Arest.card + BK1.card := by
    have hdisj : Disjoint Arest BK1 := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h1' := ((hArest_mem v).mp h1).2; have h2' := ((hBK1_mem v).mp h2).2; simp [h1'] at h2'
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext v; simp only [Finset.mem_union, hArest_mem, hBK1_mem]; cases isA v <;> simp
  let uH : Fin 19 ⊕ Fin 18 → ℕ := fun v => if w v = 0 then U0 else if w v = 1 then U1 else 40001
  have hsum_uH : ∑ v ∈ H2, uH v = (N0.card + A0.card + B0.card) * U0 + (A1.card + B1.card) * U1 + (A2.card + B2.card) * 40001 := by
    have hH2p : H2 = Arest ∪ (N0 ∪ Brest) := by
      ext v; simp only [Finset.mem_union, hArest_mem, hBrest_mem, hBK1_mem]
      constructor
      · intro hv; by_cases hA : isA v = true; exact Or.inl ⟨hv, hA⟩
        have hB : (!isA v) = true := by simp [hA]
        by_cases hN : v ∈ N0; exact Or.inr (Or.inl hN); exact Or.inr (Or.inr ⟨⟨hv, hB⟩, hN⟩)
      · rintro (⟨h, _⟩ | h | ⟨⟨h, _⟩, _⟩); exact h; exact (hH2_mem v).mpr ⟨hN0_sub h, Finset.disjoint_right.mp hdisj_SN h⟩; exact h
    have hd1 : Disjoint Arest (N0 ∪ Brest) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hA := ((hArest_mem v).mp h1).2
      have hB : (!isA v) = true := by rcases Finset.mem_union.mp h2 with h | h; exact hN0_B v h; exact ((hBK1_mem v).mp ((hBrest_mem v).mp h).1).2
      simp [hA] at hB
    have hd2 : Disjoint N0 Brest := Finset.disjoint_left.mpr fun v h1 h2 => ((hBrest_mem v).mp h2).2 h1
    rw [hH2p, Finset.sum_union hd1, Finset.sum_union hd2]
    have hN : ∑ v ∈ N0, uH v = N0.card * U0 :=
      (Finset.sum_congr rfl fun v hv => show uH v = U0 by simp only [uH, hN0_w0 v hv, ↓reduceIte]).trans (by simp)
    have hA : ∑ v ∈ Arest, uH v = A0.card * U0 + A1.card * U1 + A2.card * 40001 := by
      have hAu : Arest = A0 ∪ A1 ∪ A2 := by
        ext v; simp only [Finset.mem_union, hA0_mem, hA1_mem, hA2_mem]
        constructor
        · intro hv; have := hK1_w2 v ((hH2_mem v).mp ((hArest_mem v).mp hv).1).1
          rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inl (Or.inr ⟨hv, h⟩)
          · exact Or.inr ⟨hv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have d1 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun v h1 h2 => by have := ((hA0_mem v).mp h1).2; have := ((hA1_mem v).mp h2).2; omega
      have d2 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun v h1 h2 => by
        have h2' := ((hA2_mem v).mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := ((hA0_mem v).mp h).2; omega
        · have := ((hA1_mem v).mp h).2; omega
      rw [hAu, Finset.sum_union d2, Finset.sum_union d1]
      have hs0 : ∑ v ∈ A0, uH v = A0.card * U0 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U0 by simp only [uH, ((hA0_mem v).mp hv).2, ↓reduceIte]).trans (by simp)
      have hs1 : ∑ v ∈ A1, uH v = A1.card * U1 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U1 by simp only [uH, ((hA1_mem v).mp hv).2, one_ne_zero, ↓reduceIte]).trans (by simp)
      have hs2 : ∑ v ∈ A2, uH v = A2.card * 40001 :=
        (Finset.sum_congr rfl fun v hv => show uH v = 40001 by simp only [uH, ((hA2_mem v).mp hv).2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]).trans (by simp)
      rw [hs0, hs1, hs2]
    have hB : ∑ v ∈ Brest, uH v = B0.card * U0 + B1.card * U1 + B2.card * 40001 := by
      have hBu : Brest = B0 ∪ B1 ∪ B2 := by
        ext v; simp only [Finset.mem_union, hB0_mem, hB1_mem, hB2_mem]
        constructor
        · intro hv; have := hK1_w2 v ((hH2_mem v).mp ((hBK1_mem v).mp ((hBrest_mem v).mp hv).1).1).1
          rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inl (Or.inr ⟨hv, h⟩)
          · exact Or.inr ⟨hv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have d1 : Disjoint B0 B1 := Finset.disjoint_left.mpr fun v h1 h2 => by have := ((hB0_mem v).mp h1).2; have := ((hB1_mem v).mp h2).2; omega
      have d2 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_left.mpr fun v h1 h2 => by
        have h2' := ((hB2_mem v).mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := ((hB0_mem v).mp h).2; omega
        · have := ((hB1_mem v).mp h).2; omega
      rw [hBu, Finset.sum_union d2, Finset.sum_union d1]
      have hs0 : ∑ v ∈ B0, uH v = B0.card * U0 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U0 by simp only [uH, ((hB0_mem v).mp hv).2, ↓reduceIte]).trans (by simp)
      have hs1 : ∑ v ∈ B1, uH v = B1.card * U1 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U1 by simp only [uH, ((hB1_mem v).mp hv).2, one_ne_zero, ↓reduceIte]).trans (by simp)
      have hs2 : ∑ v ∈ B2, uH v = B2.card * 40001 :=
        (Finset.sum_congr rfl fun v hv => show uH v = 40001 by simp only [uH, ((hB2_mem v).mp hv).2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]).trans (by simp)
      rw [hs0, hs1, hs2]
    rw [hN, hA, hB]; ring
  have hmax_ge : 2 * U0 ≤ (H2.offDiag.image (fun p => uH p.1 + uH p.2)).max.getD 0 := by
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < N0.card)
    have hp : (y1, y2) ∈ H2.offDiag := Finset.mem_offDiag.mpr ⟨(hH2_mem y1).mpr ⟨hN0_sub hy1, Finset.disjoint_right.mp hdisj_SN hy1⟩, (hH2_mem y2).mpr ⟨hN0_sub hy2, Finset.disjoint_right.mp hdisj_SN hy2⟩, hy12⟩
    have hmem : uH y1 + uH y2 ∈ H2.offDiag.image (fun p => uH p.1 + uH p.2) := Finset.mem_image.mpr ⟨(y1, y2), hp, rfl⟩
    obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨_, hmem⟩
    rw [hm]; change 2 * U0 ≤ m
    have hm' : uH y1 + uH y2 ≤ m := WithBot.coe_le_coe.mp (hm ▸ Finset.le_max hmem)
    simp [uH, hN0_w0 y1 hy1, hN0_w0 y2 hy2] at hm'; omega
  by_contra hgt; push_neg at hgt
  have hphiH : phi2 H2 uH < 10000 * bipEdgesIn R H2 := by unfold phi2; omega
  obtain ⟨KH, hKH_sub, hKH4, hKHc, hKH2c, _, hKH_phi, hKH_deg'⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 40001) (by omega) (by omega) H2 (by omega) uH (fun v _ => by dsimp only [uH]; split_ifs <;> omega) hphiH
  have hKH_deg : ∀ v ∈ KH, 5 ≤ (KH.filter (R.Adj v)).card := fun v hv => by have := hKH_deg' v hv; omega
  let KHA := KH.filter fun v => isA v
  let KHB := KH.filter fun v => !isA v
  have hKHA_sub : KHA ⊆ Arest := fun v hv => (hArest_mem v).mpr ⟨hKH_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  have hKHB_sub : KHB ⊆ BK1 := fun v hv => (hBK1_mem v).mpr ⟨hKH_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  have hKHA_K1 : KHA ⊆ K1 := fun v hv => ((hH2_mem v).mp (hKH_sub (Finset.mem_filter.mp hv).1)).1
  have hKHB_K1 : KHB ⊆ K1 := fun v hv => ((hH2_mem v).mp (hKH_sub (Finset.mem_filter.mp hv).1)).1
  have hKHA_degB : ∀ a ∈ KHA, 5 ≤ (KHB.filter (R.Adj a)).card := fun a ha => by
    have hsub : KH.filter (R.Adj a) ⊆ KHB.filter (R.Adj a) := fun y hy => by
      rw [Finset.mem_filter] at hy ⊢; refine ⟨Finset.mem_filter.mpr ⟨hy.1, ?_⟩, hy.2⟩
      have hA := (Finset.mem_filter.mp ha).2; rcases hRb_AB a y hy.2 with ⟨_, hB⟩ | ⟨hB, _⟩; exact hB; simp [hA] at hB
    exact (hKH_deg a (Finset.mem_filter.mp ha).1).trans (Finset.card_le_card hsub)
  have hKHB_degA : ∀ y ∈ KHB, 5 ≤ (KHA.filter (R.Adj y)).card := fun y hy => by
    have hsub : KH.filter (R.Adj y) ⊆ KHA.filter (R.Adj y) := fun a ha => by
      rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_filter.mpr ⟨ha.1, ?_⟩, ha.2⟩
      have hB := (Finset.mem_filter.mp hy).2; rcases hRb_AB y a ha.2 with ⟨hA, _⟩ | ⟨_, hA⟩; simp [hA] at hB; exact hA
    exact (hKH_deg y (Finset.mem_filter.mp hy).1).trans (Finset.card_le_card hsub)
  have hKHA_ge5 : 5 ≤ KHA.card := by
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < KH.card)
    by_cases hA : isA v0 = true
    · obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by have := hKHA_degB v0 (Finset.mem_filter.mpr ⟨hv0, hA⟩); omega : 0 < (KHB.filter (R.Adj v0)).card)
      exact (hKHB_degA y0 (Finset.mem_filter.mp hy0).1).trans (Finset.card_filter_le _ _)
    · exact (hKHB_degA v0 (Finset.mem_filter.mpr ⟨hv0, by simp [hA]⟩)).trans (Finset.card_filter_le _ _)
  have hKHB_ge5 : 5 ≤ KHB.card := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < KHA.card)
    exact (hKHA_degB a0 ha0).trans (Finset.card_filter_le _ _)
  have hKHA_le : KHA.card ≤ Arest.card := Finset.card_le_card hKHA_sub
  have hKHB_le : KHB.card ≤ BK1.card := Finset.card_le_card hKHB_sub
  have hKHB_le17 : KHB.card ≤ 17 := by omega
  have hKHA_le12 : KHA.card ≤ 12 := by omega
  have hnot77 : ¬(7 ≤ KHA.card ∧ 7 ≤ KHB.card) := by
    rintro ⟨h7A, h7B⟩
    have hL : (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ KH).card = (KH.filter fun v => v.isLeft).card :=
      Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inr _ => simp at hv)
    have hR : (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ KH).card = (KH.filter fun v => v.isRight).card :=
      Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inl _ => simp at hv)
    have hmin7 : 7 ≤ min (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ KH).card (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ KH).card := by
      rcases hisA_side with hL_eq | hR_eq
      · have h1 : (KH.filter fun v => v.isLeft).card = KHA.card := by congr 1; ext v; simp [KHA, hL_eq]
        have h2 : (KH.filter fun v => v.isRight).card = KHB.card := by congr 1; ext v; simp only [KHB, Finset.mem_filter, hL_eq]; cases v <;> simp
        omega
      · have h1 : (KH.filter fun v => v.isRight).card = KHA.card := by congr 1; ext v; simp [KHA, hR_eq]
        have h2 : (KH.filter fun v => v.isLeft).card = KHB.card := by congr 1; ext v; simp only [KHB, Finset.mem_filter, hR_eq]; cases v <;> simp
        omega
    exact close_case2_voss7 hjvz hRb hRf hKHc hKH2c hKH_deg hmin7
  have heKH_le : bipEdgesIn R KH ≤ KHA.card * KHB.card := by
    unfold bipEdgesIn
    have hsub : (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ KH ∧ Sum.inr p.2 ∈ KH ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆
        (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ KH) ×ˢ (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ KH) := by
      intro p hp; rw [Finset.mem_filter] at hp; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]; exact ⟨⟨Finset.mem_univ _, hp.2.1⟩, ⟨Finset.mem_univ _, hp.2.2.1⟩⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_product] at hc
    have hL : (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ KH).card = (KH.filter fun v => v.isLeft).card :=
      Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inr _ => simp at hv)
    have hR : (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ KH).card = (KH.filter fun v => v.isRight).card :=
      Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inl _ => simp at hv)
    rcases hisA_side with hL_eq | hR_eq
    · have h1 : (KH.filter fun v => v.isLeft).card = KHA.card := by congr 1; ext v; simp [KHA, hL_eq]
      have h2 : (KH.filter fun v => v.isRight).card = KHB.card := by congr 1; ext v; simp only [KHB, Finset.mem_filter, hL_eq]; cases v <;> simp
      rw [hL, hR, h1, h2] at hc; exact hc
    · have h1 : (KH.filter fun v => v.isRight).card = KHA.card := by congr 1; ext v; simp [KHA, hR_eq]
      have h2 : (KH.filter fun v => v.isLeft).card = KHB.card := by congr 1; ext v; simp only [KHB, Finset.mem_filter, hR_eq]; cases v <;> simp
      rw [hL, hR, h1, h2, mul_comm] at hc; exact hc
  have hdisj_KH : Disjoint KHA KHB := Finset.disjoint_left.mpr fun v h1 h2 => by
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; simp [h1'] at h2'
  have hKH_eq : KH = KHA ∪ KHB := by ext v; simp only [KHA, KHB, Finset.mem_union, Finset.mem_filter]; cases isA v <;> simp
  have hKH_card_eq : KH.card = KHA.card + KHB.card := by rw [hKH_eq, Finset.card_union_of_disjoint hdisj_KH]
  have hphiKH_triv : (KHA.card + KHB.card - 2) * 40001 ≤ phi2 KH uH := by
    unfold phi2
    cases hm : (KH.offDiag.image (fun p => uH p.1 + uH p.2)).max with
    | bot =>
      change (KHA.card + KHB.card - 2) * 40001 ≤ (∑ v ∈ KH, uH v) - 0; simp only [Nat.sub_zero]
      have hge : KH.card * 40001 ≤ ∑ v ∈ KH, uH v :=
        (by simp : KH.card * 40001 = ∑ _v ∈ KH, 40001).trans_le (Finset.sum_le_sum fun v _ => by dsimp only [uH]; split_ifs <;> omega)
      have hle : (KHA.card + KHB.card - 2) * 40001 ≤ KH.card * 40001 :=
        Nat.mul_le_mul_right 40001 (by rw [hKH_card_eq]; exact Nat.sub_le _ _)
      exact hle.trans hge
    | coe m =>
      change (KHA.card + KHB.card - 2) * 40001 ≤ (∑ v ∈ KH, uH v) - m
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      rw [Finset.mem_offDiag] at hp
      have hpair : ({p.1, p.2} : Finset _) ⊆ KH := by intro v hv; simp at hv; rcases hv with rfl | rfl; exact hp.1; exact hp.2.1
      have hrest : (KH \ {p.1, p.2}).card = KH.card - 2 := by
        have := Finset.card_sdiff_add_card_eq_card hpair; rw [Finset.card_pair hp.2.2] at this; omega
      have hsum_eq : ∑ v ∈ KH, uH v = (uH p.1 + uH p.2) + ∑ v ∈ KH \ {p.1, p.2}, uH v := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hpair]
        rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_pair hp.2.2]
      have hrest_ge : (KH \ {p.1, p.2}).card * 40001 ≤ ∑ v ∈ KH \ {p.1, p.2}, uH v :=
        (by simp : (KH \ {p.1, p.2}).card * 40001 = ∑ _v ∈ KH \ {p.1, p.2}, 40001).trans_le
          (Finset.sum_le_sum fun v _ => by dsimp only [uH]; split_ifs <;> omega)
      rw [hsum_eq, hpeq, Nat.add_sub_cancel_left]
      rw [hrest, hKH_card_eq] at hrest_ge; exact hrest_ge
  let m2 := (KH.offDiag.image (fun p => uH p.1 + uH p.2)).max.getD 0
  have hmaxKH_le : m2 ≤ 2 * U0 := by
    dsimp only [m2]
    cases hm : (KH.offDiag.image (fun p => uH p.1 + uH p.2)).max with
    | bot => change 0 ≤ 2 * U0; omega
    | coe m =>
      change m ≤ 2 * U0
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      have hle : ∀ v, uH v ≤ U0 := fun v => by dsimp only [uH]; split_ifs <;> omega
      have := hle p.1; have := hle p.2; omega
  let a0' := (KHA.filter fun v => w v = 0).card; let a1' := (KHA.filter fun v => w v = 1).card; let a2' := (KHA.filter fun v => w v = 2).card
  let b0' := (KHB.filter fun v => w v = 0).card; let b1' := (KHB.filter fun v => w v = 1).card; let b2' := (KHB.filter fun v => w v = 2).card
  have ha'_sum : a0' + a1' + a2' = KHA.card := by
    have h1 : (KHA.filter fun v => w v = 0) ∪ (KHA.filter fun v => w v = 1) ∪ (KHA.filter fun v => w v = 2) = KHA := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv; have := hK1_w2 v (hKHA_K1 hv)
        rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
    have d1 : Disjoint (KHA.filter fun v => w v = 0) (KHA.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have d2 : Disjoint ((KHA.filter fun v => w v = 0) ∪ (KHA.filter fun v => w v = 1)) (KHA.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at this; exact this
  have hb'_sum : b0' + b1' + b2' = KHB.card := by
    have h1 : (KHB.filter fun v => w v = 0) ∪ (KHB.filter fun v => w v = 1) ∪ (KHB.filter fun v => w v = 2) = KHB := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv; have := hK1_w2 v (hKHB_K1 hv)
        rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
    have d1 : Disjoint (KHB.filter fun v => w v = 0) (KHB.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have d2 : Disjoint ((KHB.filter fun v => w v = 0) ∪ (KHB.filter fun v => w v = 1)) (KHB.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at this; exact this
  have hsum_KH : ∑ v ∈ KH, uH v = (a0' + b0') * U0 + (a1' + b1') * U1 + (a2' + b2') * 40001 := by
    rw [hKH_eq, Finset.sum_union hdisj_KH]
    have hA : ∑ v ∈ KHA, uH v = a0' * U0 + a1' * U1 + a2' * 40001 := by
      have h1 : KHA = (KHA.filter fun v => w v = 0) ∪ (KHA.filter fun v => w v = 1) ∪ (KHA.filter fun v => w v = 2) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hv; have := hK1_w2 v (hKHA_K1 hv)
          rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inl (Or.inr ⟨hv, h⟩)
          · exact Or.inr ⟨hv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have d1 : Disjoint (KHA.filter fun v => w v = 0) (KHA.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
      have d2 : Disjoint ((KHA.filter fun v => w v = 0) ∪ (KHA.filter fun v => w v = 1)) (KHA.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
      conv_lhs => rw [h1, Finset.sum_union d2, Finset.sum_union d1]
      have hs0 : ∑ v ∈ KHA.filter (fun v => w v = 0), uH v = a0' * U0 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U0 by simp only [uH, (Finset.mem_filter.mp hv).2, ↓reduceIte]).trans (by simp [a0'])
      have hs1 : ∑ v ∈ KHA.filter (fun v => w v = 1), uH v = a1' * U1 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U1 by simp only [uH, (Finset.mem_filter.mp hv).2, one_ne_zero, ↓reduceIte]).trans (by simp [a1'])
      have hs2 : ∑ v ∈ KHA.filter (fun v => w v = 2), uH v = a2' * 40001 :=
        (Finset.sum_congr rfl fun v hv => show uH v = 40001 by simp only [uH, (Finset.mem_filter.mp hv).2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]).trans (by simp [a2'])
      rw [hs0, hs1, hs2]
    have hB : ∑ v ∈ KHB, uH v = b0' * U0 + b1' * U1 + b2' * 40001 := by
      have h1 : KHB = (KHB.filter fun v => w v = 0) ∪ (KHB.filter fun v => w v = 1) ∪ (KHB.filter fun v => w v = 2) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hv; have := hK1_w2 v (hKHB_K1 hv)
          rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inl (Or.inr ⟨hv, h⟩)
          · exact Or.inr ⟨hv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have d1 : Disjoint (KHB.filter fun v => w v = 0) (KHB.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
      have d2 : Disjoint ((KHB.filter fun v => w v = 0) ∪ (KHB.filter fun v => w v = 1)) (KHB.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
      conv_lhs => rw [h1, Finset.sum_union d2, Finset.sum_union d1]
      have hs0 : ∑ v ∈ KHB.filter (fun v => w v = 0), uH v = b0' * U0 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U0 by simp only [uH, (Finset.mem_filter.mp hv).2, ↓reduceIte]).trans (by simp [b0'])
      have hs1 : ∑ v ∈ KHB.filter (fun v => w v = 1), uH v = b1' * U1 :=
        (Finset.sum_congr rfl fun v hv => show uH v = U1 by simp only [uH, (Finset.mem_filter.mp hv).2, one_ne_zero, ↓reduceIte]).trans (by simp [b1'])
      have hs2 : ∑ v ∈ KHB.filter (fun v => w v = 2), uH v = b2' * 40001 :=
        (Finset.sum_congr rfl fun v hv => show uH v = 40001 by simp only [uH, (Finset.mem_filter.mp hv).2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]).trans (by simp [b2'])
      rw [hs0, hs1, hs2]
    rw [hA, hB]; ring
  have ha0'_le : a0' ≤ A0.card := Finset.card_le_card (fun v hv => (hA0_mem v).mpr ⟨hKHA_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
  have ha1'_le : a1' ≤ A1.card := Finset.card_le_card (fun v hv => (hA1_mem v).mpr ⟨hKHA_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
  have ha2'_le : a2' ≤ A2.card := Finset.card_le_card (fun v hv => (hA2_mem v).mpr ⟨hKHA_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
  have hb0'_le : b0' ≤ N0.card + B0.card := by
    have hsub : KHB.filter (fun v => w v = 0) ⊆ N0 ∪ B0 := fun v hv => by
      by_cases hN : v ∈ N0; exact Finset.mem_union_left _ hN
      exact Finset.mem_union_right _ ((hB0_mem v).mpr ⟨(hBrest_mem v).mpr ⟨hKHB_sub (Finset.mem_filter.mp hv).1, hN⟩, (Finset.mem_filter.mp hv).2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hb1'_le : b1' ≤ B1.card := Finset.card_le_card (fun v hv => (hB1_mem v).mpr ⟨(hBrest_mem v).mpr ⟨hKHB_sub (Finset.mem_filter.mp hv).1, fun hN => by have := hN0_w0 v hN; have := (Finset.mem_filter.mp hv).2; omega⟩, (Finset.mem_filter.mp hv).2⟩)
  have hb2'_le : b2' ≤ B2.card := Finset.card_le_card (fun v hv => (hB2_mem v).mpr ⟨(hBrest_mem v).mpr ⟨hKHB_sub (Finset.mem_filter.mp hv).1, fun hN => by have := hN0_w0 v hN; have := (Finset.mem_filter.mp hv).2; omega⟩, (Finset.mem_filter.mp hv).2⟩)
  have hzh5_side : ∀ (S : Finset (Fin 19 ⊕ Fin 18)), S ⊆ K1 →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j) →
      (S.filter fun v => w v = 2).card = 0 ∨ (S.filter fun v => 1 ≤ w v).card ≤ 1 := by
    intro S hSK hP10
    by_cases h2 : (S.filter fun v => w v = 2).card = 0; · exact Or.inl h2
    right; obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun v => w v = 2).card)
    have hu0S := (Finset.mem_filter.mp hu0).1; have hu0w := (Finset.mem_filter.mp hu0).2
    have hsub : S.filter (fun v => 1 ≤ w v) ⊆ {u0} := by
      intro v hv; rw [Finset.mem_singleton]; by_contra hne
      have hvS := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
      have := hzh5 u0 v (Ne.symm hne) (hP10 u0 hu0S v hvS (Ne.symm hne))
      rw [hu0w] at this; simp at this; omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hzh6_side : ∀ (S : Finset (Fin 19 ⊕ Fin 18)), S ⊆ K1 →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j) →
      (S.filter fun v => 1 ≤ w v).card ≤ 1 := by
    intro S hSK hP12
    by_contra hgt; push_neg at hgt
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hgt
    have huS := (Finset.mem_filter.mp hu).1; have huw := (Finset.mem_filter.mp hu).2
    have hvS := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
    have := hzh6 u v hne (hP12 u huS v hvS hne)
    have huw2 := hK1_w2 u (hSK huS)
    rcases (by omega : w u = 1 ∨ w u = 2) with hw | hw <;> (rw [hw] at this; simp at this; omega)
  have hmaxKH_le2 : a0' + b0' = 0 → m2 ≤ 2 * U1 := by
    intro h0; dsimp only [m2]
    cases hm : (KH.offDiag.image (fun p => uH p.1 + uH p.2)).max with
    | bot => change 0 ≤ 2 * U1; omega
    | coe m =>
      change m ≤ 2 * U1
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      rw [Finset.mem_offDiag] at hp
      have hle : ∀ v ∈ KH, uH v ≤ U1 := fun v hv => by
        have hw0 : w v ≠ 0 := fun h => by
          rw [hKH_eq] at hv; rcases Finset.mem_union.mp hv with hvA | hvB
          · have : 0 < a0' := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, h⟩⟩; omega
          · have : 0 < b0' := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, h⟩⟩; omega
        dsimp only [uH]; simp [hw0]; split_ifs <;> omega
      have := hle p.1 hp.1; have := hle p.2 hp.2.1; omega
  have hmaxKH_le1 : a0' + b0' = 1 → m2 ≤ U0 + U1 := by
    intro h1; dsimp only [m2]
    cases hm : (KH.offDiag.image (fun p => uH p.1 + uH p.2)).max with
    | bot => change 0 ≤ U0 + U1; omega
    | coe m =>
      change m ≤ U0 + U1
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      rw [Finset.mem_offDiag] at hp
      have hnot_both0 : ¬(w p.1 = 0 ∧ w p.2 = 0) := by
        rintro ⟨hw1, hw2⟩
        have hcard0 : (KH.filter fun v => w v = 0).card = a0' + b0' := by
          rw [hKH_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_KH)]
        have hsub : ({p.1, p.2} : Finset _) ⊆ KH.filter (fun v => w v = 0) := by
          intro v hv; simp at hv; rcases hv with rfl | rfl; exact Finset.mem_filter.mpr ⟨hp.1, hw1⟩; exact Finset.mem_filter.mpr ⟨hp.2.1, hw2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hp.2.2, hcard0] at this; omega
      have hle_sum : uH p.1 + uH p.2 ≤ U0 + U1 := by
        dsimp only [uH]
        by_cases hw1 : w p.1 = 0
        · have hw2 : w p.2 ≠ 0 := fun h => hnot_both0 ⟨hw1, h⟩
          simp only [hw1, hw2, ↓reduceIte]; split_ifs <;> omega
        · simp only [hw1, ↓reduceIte]; split_ifs <;> omega
      omega
  have hphiKH_triv' : (KHA.card + KHB.card - 2) * 40001 < 10000 * bipEdgesIn R KH := lt_of_le_of_lt hphiKH_triv hKH_phi
  unfold phi2 at hKH_phi
  have hcase : KHA.card = 5 ∨ KHB.card = 5 ∨ KHA.card = 6 ∨ KHB.card = 6 := by omega
  rcases hcase with hA5 | hB5' | hA6 | hB6
  · rw [hA5] at heKH_le
    by_cases hB6' : 6 ≤ KHB.card
    · have hcomp : ∀ a ∈ KHA, ∀ y ∈ KHB, R.Adj a y := fun a ha y hy => by
        by_contra hna
        have hsub : KHA.filter (R.Adj y) ⊆ KHA.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun h => hna (h ▸ (Finset.mem_filter.mp hx).2.symm), (Finset.mem_filter.mp hx).1⟩
        have := (hKHB_degA y hy).trans (Finset.card_le_card hsub); rw [Finset.card_erase_of_mem ha, hA5] at this; omega
      have hP10_B : ∀ u ∈ KHB, ∀ v ∈ KHB, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j := fun u hu v hv hne j hj1 hj2 => by
        obtain ⟨P, hPp, hPl, _⟩ := complete_bip_paths_714 KHA KHB hdisj_KH hcomp j (by omega) (by omega) (by omega) u hu v hv hne
        exact ⟨P, hPp, hPl⟩
      have hzB := hzh5_side KHB hKHB_K1 hP10_B
      have hb_zh : b2' = 0 ∨ b1' + b2' ≤ 1 := by
        rcases hzB with h | h; exact Or.inl h
        right; have h1 : (KHB.filter fun v => w v = 1) ∪ (KHB.filter fun v => w v = 2) = KHB.filter (fun v => 1 ≤ w v) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
          · rintro ⟨hv, h1⟩; have := hK1_w2 v (hKHB_K1 hv)
            exact (by omega : w v = 1 ∨ w v = 2).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
        have d1 : Disjoint (KHB.filter fun v => w v = 1) (KHB.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d1] at this; omega
      exact arith_714_H2_t5 U0 U1 N0.card Arest.card BK1.card A0.card A1.card A2.card B0.card B1.card B2.card
        KHB.card (bipEdgesIn R KH) m2
        a0' a1' a2' b0' b1' b2'
        hmode hB6' hKHB_le17 hKHB_le hA_ge5 heKH_le hmaxKH_le hmaxKH_le2 hmaxKH_le1
        (hA5 ▸ ha'_sum) hb'_sum hb_zh ha0'_le ha1'_le ha2'_le hb0'_le hb1'_le hb2'_le
        (hA5 ▸ hphiKH_triv') (by rw [hsum_KH] at hKH_phi; exact hKH_phi)
    · omega
  · rw [hB5'] at heKH_le; omega
  · rw [hA6] at heKH_le
    by_cases hB9 : 9 ≤ KHB.card
    · have hP12_B_raw := paths_len12_6_big_714 hdisj_KH hA6 hB9 hKHB_degA hKHA_degB
      have hP12_B : ∀ u ∈ KHB, ∀ v ∈ KHB, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j := fun u hu v hv hne j hj1 hj2 => by
        by_cases hj6 : j = 6
        · subst hj6; exact hP12_B_raw u hu v hv hne
        · obtain ⟨P, hPp, hPl⟩ := paths_len10_6_big_714 KHA KHB hdisj_KH hA6 hB9 (by omega) hKHB_degA u v hu hv hne (j - 1) (by omega)
          exact ⟨P, hPp, by omega⟩
      have hzB := hzh6_side KHB hKHB_K1 hP12_B
      have hb_zh : b1' + b2' ≤ 1 := by
        have h1 : (KHB.filter fun v => w v = 1) ∪ (KHB.filter fun v => w v = 2) = KHB.filter (fun v => 1 ≤ w v) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
          · rintro ⟨hv, h1⟩; have := hK1_w2 v (hKHB_K1 hv)
            exact (by omega : w v = 1 ∨ w v = 2).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
        have d1 : Disjoint (KHB.filter fun v => w v = 1) (KHB.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d1] at this; omega
      have hP10_A := paths_4_10_S6_714 hdisj_KH hA6 hB9 hKHB_degA hKHA_degB
      have hzA := hzh5_side KHA hKHA_K1 hP10_A
      have ha_zh : a2' = 0 ∨ a1' + a2' ≤ 1 := by
        rcases hzA with h | h; exact Or.inl h
        right; have h1 : (KHA.filter fun v => w v = 1) ∪ (KHA.filter fun v => w v = 2) = KHA.filter (fun v => 1 ≤ w v) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
          · rintro ⟨hv, h1⟩; have := hK1_w2 v (hKHA_K1 hv)
            exact (by omega : w v = 1 ∨ w v = 2).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
        have d1 : Disjoint (KHA.filter fun v => w v = 1) (KHA.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d1] at this; omega
      exact arith_714_H2_t6A U0 U1 N0.card Arest.card BK1.card A0.card A1.card A2.card B0.card B1.card B2.card
        KHB.card (bipEdgesIn R KH) m2
        a0' a1' a2' b0' b1' b2'
        hmode hB9 hKHB_le17 hKHB_le (by omega) heKH_le hmaxKH_le
        (hA6 ▸ ha'_sum) hb'_sum hb_zh ha_zh ha0'_le ha1'_le ha2'_le hb0'_le hb1'_le hb2'_le
        (hA6 ▸ hphiKH_triv') (by rw [hsum_KH] at hKH_phi; exact hKH_phi)
    · omega
  · rw [hB6] at heKH_le
    by_cases hA9 : 9 ≤ KHA.card
    · have hP12_A_raw := paths_len12_6_big_714 hdisj_KH.symm hB6 hA9 hKHA_degB hKHB_degA
      have hP12_A : ∀ u ∈ KHA, ∀ v ∈ KHA, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j := fun u hu v hv hne j hj1 hj2 => by
        by_cases hj6 : j = 6
        · subst hj6; exact hP12_A_raw u hu v hv hne
        · obtain ⟨P, hPp, hPl⟩ := paths_len10_6_big_714 KHB KHA hdisj_KH.symm hB6 hA9 (by omega) hKHA_degB u v hu hv hne (j - 1) (by omega)
          exact ⟨P, hPp, by omega⟩
      have hzA := hzh6_side KHA hKHA_K1 hP12_A
      have ha_zh : a1' + a2' ≤ 1 := by
        have h1 : (KHA.filter fun v => w v = 1) ∪ (KHA.filter fun v => w v = 2) = KHA.filter (fun v => 1 ≤ w v) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
          · rintro ⟨hv, h1⟩; have := hK1_w2 v (hKHA_K1 hv)
            exact (by omega : w v = 1 ∨ w v = 2).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
        have d1 : Disjoint (KHA.filter fun v => w v = 1) (KHA.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d1] at this; omega
      have hP10_B := paths_4_10_S6_714 hdisj_KH.symm hB6 hA9 hKHA_degB hKHB_degA
      have hzB := hzh5_side KHB hKHB_K1 hP10_B
      have hb_zh : b2' = 0 ∨ b1' + b2' ≤ 1 := by
        rcases hzB with h | h; exact Or.inl h
        right; have h1 : (KHB.filter fun v => w v = 1) ∪ (KHB.filter fun v => w v = 2) = KHB.filter (fun v => 1 ≤ w v) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
          · rintro ⟨hv, h1⟩; have := hK1_w2 v (hKHB_K1 hv)
            exact (by omega : w v = 1 ∨ w v = 2).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
        have d1 : Disjoint (KHB.filter fun v => w v = 1) (KHB.filter fun v => w v = 2) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint d1] at this; omega
      exact arith_714_H2_t6B U0 U1 N0.card Arest.card BK1.card A0.card A1.card A2.card B0.card B1.card B2.card
        KHA.card (bipEdgesIn R KH) m2
        a0' a1' a2' b0' b1' b2'
        hmode hA9 hKHA_le12 (by omega) heKH_le hmaxKH_le
        ha'_sum (hB6 ▸ hb'_sum) ha_zh hb_zh ha0'_le ha1'_le ha2'_le hb0'_le hb1'_le hb2'_le
        (hB6 ▸ hphiKH_triv') (by rw [hsum_KH] at hKH_phi; exact hKH_phi)
    · omega
set_option maxHeartbeats 1600000 in
lemma close_714_H2 (ht2 : Top2CoreEngine) (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ} {u1 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0)
    (hzh6 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0)
    (cn ds4 ds3 bonus : ℕ) (no22 : Bool)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true))
    {K1 S24 N0 E4 : Finset (Fin 19 ⊕ Fin 18)}
    (hno22 : no22 = true → ∀ u v, R.Adj u v → u ∈ K1 → v ∈ K1 → w u = 2 → w v = 2 → False)
    (hS24_sub : S24 ⊆ K1) (hN0_sub : N0 ⊆ K1) (hdisj_SN : Disjoint S24 N0) (hdisj_EK : Disjoint E4 K1)
    (hS24_le3E : (S24.card ≤ 3 * E4.card ∧ bonus = 0) ∨
                 (cn = 59217 ∧ ((N0.card = 4 ∧ 11 ≤ S24.card ∧ 2 ≤ E4.card ∧ bonus = (S24.card - 8) * 3275) ∨
                                (N0.card = 5 ∧ 16 ≤ S24.card ∧ 4 ≤ E4.card ∧ bonus = (S24.card - 12) * 3275) ∨
                                (N0.card = 6 ∧ S24.card = 19 ∧ 6 ≤ E4.card ∧ bonus = 6550))))
    (hS24_side : ((∀ a ∈ S24, a.isLeft) ∧ (∀ y ∈ N0, y.isRight) ∧ (∀ x ∈ E4, x.isRight)) ∨
                 ((∀ a ∈ S24, a.isRight) ∧ (∀ y ∈ N0, y.isLeft) ∧ (∀ x ∈ E4, x.isLeft)))
    (hS24_nbrs : ∀ a ∈ S24, ∀ y ∈ K1, R.Adj a y → y ∈ N0)
    (hK1_deg : ∀ v ∈ K1, 4 ≤ (K1.filter (R.Adj v)).card)
    (hK1_w2 : ∀ v ∈ K1, w v ≤ 2) (hS24_w2 : ∀ v ∈ S24, w v = 2) (hN0_w0 : ∀ y ∈ N0, w y = 0)
    (hN0_u1 : ∀ y ∈ N0, cn ≤ u1 y) (hS24_sum : S24.card * (cn - 20000 - ds4) + bonus ≤ ∑ v ∈ S24, u1 v)
    (hH2_u1 : ∀ v ∈ K1 \ S24, (w v = 0 → cn - ds4 ≤ u1 v) ∧ (w v = 1 → cn - 10000 - ds4 ≤ u1 v) ∧ (w v = 2 → cn - 20000 - ds3 ≤ u1 v))
    (hH2_u1_no4 : ∀ v ∈ K1 \ S24, (∃ z ∈ K1, R.Adj v z ∧ w z = 2) → (w v = 0 → cn ≤ u1 v) ∧ (w v = 1 → cn - 10000 ≤ u1 v))
    (hu1_le : ∀ v ∈ K1, u1 v ≤ cn)
    (hphi_gt : phi2 K1 u1 < 10000 * bipEdgesIn R K1)
    (hjump_fail : (N0.card - 2) * (cn - 40001) < S24.card * (40001 - (cn - 20000 - ds4))) : False := by
  classical
  have hS24_pos : 1 ≤ S24.card := by by_contra h; simp at h; rw [h] at hjump_fail; simp at hjump_fail
  let isA : Fin 19 ⊕ Fin 18 → Bool := fun v => if (∀ a ∈ S24, a.isLeft) then v.isLeft else v.isRight
  let isB : Fin 19 ⊕ Fin 18 → Bool := fun v => !isA v
  have hisA_inl : (∀ a ∈ S24, a.isLeft) → ∀ v, isA v = v.isLeft := fun h v => by dsimp only [isA]; rw [if_pos h]
  have hisA_inr : (∀ a ∈ S24, a.isRight) → ∀ v, isA v = v.isRight := fun h v => by
    dsimp only [isA]
    have hnot : ¬(∀ a ∈ S24, a.isLeft) := by
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S24.card)
      intro hL; have h1 := hL a0 ha0; have h2 := h a0 ha0; cases a0 <;> simp at h1 h2
    rw [if_neg hnot]
  have hS24_A : ∀ v ∈ S24, isA v = true := by
    rcases hS24_side with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · intro v hv; rw [hisA_inl h]; exact h v hv
    · intro v hv; rw [hisA_inr h]; exact h v hv
  have hN0_B : ∀ v ∈ N0, isB v = true := by
    intro v hv; rcases hS24_side with ⟨hSL, h, _⟩ | ⟨hSR, h, _⟩
    · dsimp only [isB]; rw [hisA_inl hSL]; have := h v hv; cases v <;> simp at this ⊢
    · dsimp only [isB]; rw [hisA_inr hSR]; have := h v hv; cases v <;> simp at this ⊢
  have hE4_B : ∀ v ∈ E4, isB v = true := by
    intro v hv; rcases hS24_side with ⟨hSL, _, h⟩ | ⟨hSR, _, h⟩
    · dsimp only [isB]; rw [hisA_inl hSL]; have := h v hv; cases v <;> simp at this ⊢
    · dsimp only [isB]; rw [hisA_inr hSR]; have := h v hv; cases v <;> simp at this ⊢
  have hRb_AB : ∀ u v, R.Adj u v → (isA u = true ∧ isB v = true) ∨ (isB u = true ∧ isA v = true) := by
    intro u v hadj; rcases hS24_side with ⟨hSL, _, _⟩ | ⟨hSR, _, _⟩
    · dsimp only [isB]; simp only [hisA_inl hSL]; rcases hRb u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> cases u <;> cases v <;> simp at hu hv ⊢
    · dsimp only [isB]; simp only [hisA_inr hSR]; rcases hRb u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> cases u <;> cases v <;> simp at hu hv ⊢
  let H2 := K1 \ S24
  let Arest := H2.filter fun v => isA v
  let BK1 := H2.filter fun v => isB v
  let Brest := BK1 \ N0
  have hN0_BK1 : N0 ⊆ BK1 := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hN0_sub hy, Finset.disjoint_right.mp hdisj_SN hy⟩, hN0_B y hy⟩
  have hArest_disj_S24 : Disjoint S24 Arest := Finset.disjoint_left.mpr fun v hv h => (Finset.mem_sdiff.mp (Finset.filter_subset _ _ h)).2 hv
  have hsum_AB_le : (S24.card + Arest.card) + (BK1.card + E4.card) ≤ 37 := by
    have h1 : Disjoint (S24 ∪ Arest) (BK1 ∪ E4) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have hA : isA v = true := by rcases Finset.mem_union.mp hv1 with h | h; exact hS24_A v h; exact (Finset.mem_filter.mp h).2
      have hB : isB v = true := by rcases Finset.mem_union.mp hv2 with h | h; exact (Finset.mem_filter.mp h).2; exact hE4_B v h
      simp [isB, hA] at hB
    have h2 : Disjoint BK1 E4 := Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans Finset.sdiff_subset) hdisj_EK.symm
    have hc := (Finset.card_le_univ ((S24 ∪ Arest) ∪ (BK1 ∪ E4))).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hArest_disj_S24, Finset.card_union_of_disjoint h2] at hc
    exact hc
  have hSA_le19 : S24.card + Arest.card ≤ 19 := by
    have hsub : S24 ∪ Arest ⊆ Finset.univ.filter fun v => isA v := fun v hv => by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hv with h | h; exact hS24_A v h; exact (Finset.mem_filter.mp h).2
    have h19 : (Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => isA v).card ≤ 19 := by
      rcases hS24_side with ⟨hSL, _, _⟩ | ⟨hSR, _, _⟩
      · have : (Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => isA v) = Finset.univ.filter fun v => v.isLeft := by ext v; simp [hisA_inl hSL]
        rw [this, card_univ_isLeft]
      · have : (Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => isA v) = Finset.univ.filter fun v => v.isRight := by ext v; simp [hisA_inr hSR]
        rw [this, card_univ_isRight]; omega
    have := (Finset.card_le_card hsub).trans h19
    rwa [Finset.card_union_of_disjoint hArest_disj_S24] at this
  have hBE_le19 : BK1.card + E4.card ≤ 19 := by
    have hsub : BK1 ∪ E4 ⊆ Finset.univ.filter fun v => isB v := fun v hv => by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hv with h | h; exact (Finset.mem_filter.mp h).2; exact hE4_B v h
    have h19 : (Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => isB v).card ≤ 19 := by
      rcases hS24_side with ⟨hSL, _, _⟩ | ⟨hSR, _, _⟩
      · have : (Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => isB v) = Finset.univ.filter fun v => v.isRight := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isB, hisA_inl hSL]; cases v <;> simp
        rw [this, card_univ_isRight]; omega
      · have : (Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => isB v) = Finset.univ.filter fun v => v.isLeft := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isB, hisA_inr hSR]; cases v <;> simp
        rw [this, card_univ_isLeft]
    have h2 : Disjoint BK1 E4 := Finset.disjoint_of_subset_left ((Finset.filter_subset _ _).trans Finset.sdiff_subset) hdisj_EK.symm
    have := (Finset.card_le_card hsub).trans h19
    rwa [Finset.card_union_of_disjoint h2] at this
  have hN0_ge4 : 4 ≤ N0.card := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S24.card)
    have hsub : K1.filter (R.Adj a0) ⊆ N0 := fun y hy => hS24_nbrs a0 ha0 y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    exact (hK1_deg a0 (hS24_sub ha0)).trans (Finset.card_le_card hsub)
  have hN0_leB : N0.card ≤ BK1.card := Finset.card_le_card hN0_BK1
  have hN0_le6 : N0.card ≤ 6 := by rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  have hS24_ge7 : 7 ≤ S24.card := by rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  have hH2_sum : bipEdgesIn R H2 = ∑ a ∈ Arest, (BK1.filter (R.Adj a)).card := by
    unfold bipEdgesIn
    rcases hS24_side with ⟨hSL, _, _⟩ | ⟨hSR, _, _⟩
    · calc (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ H2 ∧ Sum.inr p.2 ∈ H2 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
          = (Arest.biUnion fun a => (BK1.filter (R.Adj a)).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
            refine Finset.card_bij (fun p _ => (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
            · intro p hp; rw [Finset.mem_filter] at hp
              refine Finset.mem_biUnion.mpr ⟨Sum.inl p.1, Finset.mem_filter.mpr ⟨hp.2.1, by rw [hisA_inl hSL]; rfl⟩, ?_⟩
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
              exact ⟨Sum.inr p.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.2.2.1, by dsimp only [isB]; rw [hisA_inl hSL]; rfl⟩, hp.2.2.2⟩, rfl⟩
            · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at heq; exact Prod.ext heq.1 heq.2
            · intro q hq; rw [Finset.mem_biUnion] at hq; rcases hq with ⟨a, ha, hq⟩
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter] at hq
              rcases hq with ⟨b, ⟨hbB, hab⟩, rfl⟩
              have haL : a.isLeft = true := by have := (Finset.mem_filter.mp ha).2; rwa [hisA_inl hSL] at this
              have hbR : b.isRight = true := by have := (Finset.mem_filter.mp hbB).2; dsimp only [isB] at this; rw [hisA_inl hSL] at this; cases b <;> simp at this ⊢
              cases a with | inr _ => simp at haL | inl x =>
              cases b with | inl _ => simp at hbR | inr y =>
              exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hbB).1, hab⟩, rfl⟩
        _ = ∑ a ∈ Arest, (BK1.filter (R.Adj a)).card := by
            rw [Finset.card_biUnion (by intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro q hq1 hq2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2; rcases hq1 with ⟨_, _, rfl⟩; rcases hq2 with ⟨_, _, h2⟩; exact hab (Prod.mk.inj h2).1.symm)]
            exact Finset.sum_congr rfl fun a _ => Finset.card_map _
    · calc (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ H2 ∧ Sum.inr p.2 ∈ H2 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
          = (Arest.biUnion fun a => (BK1.filter (R.Adj a)).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
            refine Finset.card_bij (fun p _ => (Sum.inr p.2, Sum.inl p.1)) ?_ ?_ ?_
            · intro p hp; rw [Finset.mem_filter] at hp
              refine Finset.mem_biUnion.mpr ⟨Sum.inr p.2, Finset.mem_filter.mpr ⟨hp.2.2.1, by rw [hisA_inr hSR]; rfl⟩, ?_⟩
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
              exact ⟨Sum.inl p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.2.1, by dsimp only [isB]; rw [hisA_inr hSR]; rfl⟩, hp.2.2.2.symm⟩, rfl⟩
            · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at heq; exact Prod.ext heq.2 heq.1
            · intro q hq; rw [Finset.mem_biUnion] at hq; rcases hq with ⟨a, ha, hq⟩
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter] at hq
              rcases hq with ⟨b, ⟨hbB, hab⟩, rfl⟩
              have haR : a.isRight = true := by have := (Finset.mem_filter.mp ha).2; rwa [hisA_inr hSR] at this
              have hbL : b.isLeft = true := by have := (Finset.mem_filter.mp hbB).2; dsimp only [isB] at this; rw [hisA_inr hSR] at this; cases b <;> simp at this ⊢
              cases a with | inl _ => simp at haR | inr y =>
              cases b with | inr _ => simp at hbL | inl x =>
              exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbB).1, (Finset.mem_filter.mp ha).1, hab.symm⟩, rfl⟩
        _ = ∑ a ∈ Arest, (BK1.filter (R.Adj a)).card := by
            rw [Finset.card_biUnion (by intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro q hq1 hq2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2; rcases hq1 with ⟨_, _, rfl⟩; rcases hq2 with ⟨_, _, h2⟩; exact hab (Prod.mk.inj h2).1.symm)]
            exact Finset.sum_congr rfl fun a _ => Finset.card_map _
  have hedge_split : bipEdgesIn R K1 = (∑ a ∈ S24, (N0.filter (R.Adj a)).card) + bipEdgesIn R H2 := by
    have hK1_eq : bipEdgesIn R K1 = ∑ a ∈ S24 ∪ Arest, ((BK1).filter (R.Adj a)).card := by
      unfold bipEdgesIn
      rcases hS24_side with ⟨hSL, hNR, _⟩ | ⟨hSR, hNL, _⟩
      · calc (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ K1 ∧ Sum.inr p.2 ∈ K1 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
            = ((S24 ∪ Arest).biUnion fun a => (BK1.filter (R.Adj a)).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
              refine Finset.card_bij (fun p _ => (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
              · intro p hp; rw [Finset.mem_filter] at hp
                refine Finset.mem_biUnion.mpr ⟨Sum.inl p.1, ?_, ?_⟩
                · by_cases h : Sum.inl p.1 ∈ S24
                  · exact Finset.mem_union_left _ h
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp.2.1, h⟩, by rw [hisA_inl hSL]; rfl⟩)
                · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
                  refine ⟨Sum.inr p.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp.2.2.1, fun h => by have := hSL _ h; simp at this⟩, by dsimp only [isB]; rw [hisA_inl hSL]; rfl⟩, hp.2.2.2⟩, rfl⟩
              · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at heq; exact Prod.ext heq.1 heq.2
              · intro q hq; rw [Finset.mem_biUnion] at hq; rcases hq with ⟨a, ha, hq⟩
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter] at hq
                rcases hq with ⟨b, ⟨hbB, hab⟩, rfl⟩
                have haL : a.isLeft = true := by rcases Finset.mem_union.mp ha with h | h; exact hSL a h; have := (Finset.mem_filter.mp h).2; rwa [hisA_inl hSL] at this
                have hbR : b.isRight = true := by have := (Finset.mem_filter.mp hbB).2; dsimp only [isB] at this; rw [hisA_inl hSL] at this; cases b <;> simp at this ⊢
                cases a with | inr _ => simp at haL | inl x =>
                cases b with | inl _ => simp at hbR | inr y =>
                have hxK : Sum.inl x ∈ K1 := by rcases Finset.mem_union.mp ha with h | h; exact hS24_sub h; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
                have hyK : Sum.inr y ∈ K1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbB).1).1
                exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK, hyK, hab⟩, rfl⟩
          _ = ∑ a ∈ S24 ∪ Arest, (BK1.filter (R.Adj a)).card := by
              rw [Finset.card_biUnion (by intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro q hq1 hq2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2; rcases hq1 with ⟨_, _, rfl⟩; rcases hq2 with ⟨_, _, h2⟩; exact hab (Prod.mk.inj h2).1.symm)]
              exact Finset.sum_congr rfl fun a _ => Finset.card_map _
      · calc (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ K1 ∧ Sum.inr p.2 ∈ K1 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
            = ((S24 ∪ Arest).biUnion fun a => (BK1.filter (R.Adj a)).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
              refine Finset.card_bij (fun p _ => (Sum.inr p.2, Sum.inl p.1)) ?_ ?_ ?_
              · intro p hp; rw [Finset.mem_filter] at hp
                refine Finset.mem_biUnion.mpr ⟨Sum.inr p.2, ?_, ?_⟩
                · by_cases h : Sum.inr p.2 ∈ S24
                  · exact Finset.mem_union_left _ h
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp.2.2.1, h⟩, by rw [hisA_inr hSR]; rfl⟩)
                · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
                  refine ⟨Sum.inl p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp.2.1, fun h => by have := hSR _ h; simp at this⟩, by dsimp only [isB]; rw [hisA_inr hSR]; rfl⟩, hp.2.2.2.symm⟩, rfl⟩
              · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at heq; exact Prod.ext heq.2 heq.1
              · intro q hq; rw [Finset.mem_biUnion] at hq; rcases hq with ⟨a, ha, hq⟩
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter] at hq
                rcases hq with ⟨b, ⟨hbB, hab⟩, rfl⟩
                have haR : a.isRight = true := by rcases Finset.mem_union.mp ha with h | h; exact hSR a h; have := (Finset.mem_filter.mp h).2; rwa [hisA_inr hSR] at this
                have hbL : b.isLeft = true := by have := (Finset.mem_filter.mp hbB).2; dsimp only [isB] at this; rw [hisA_inr hSR] at this; cases b <;> simp at this ⊢
                cases a with | inl _ => simp at haR | inr y =>
                cases b with | inr _ => simp at hbL | inl x =>
                have hyK : Sum.inr y ∈ K1 := by rcases Finset.mem_union.mp ha with h | h; exact hS24_sub h; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
                have hxK : Sum.inl x ∈ K1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbB).1).1
                exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK, hyK, hab.symm⟩, rfl⟩
          _ = ∑ a ∈ S24 ∪ Arest, (BK1.filter (R.Adj a)).card := by
              rw [Finset.card_biUnion (by intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro q hq1 hq2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2; rcases hq1 with ⟨_, _, rfl⟩; rcases hq2 with ⟨_, _, h2⟩; exact hab (Prod.mk.inj h2).1.symm)]
              exact Finset.sum_congr rfl fun a _ => Finset.card_map _
    rw [hK1_eq, Finset.sum_union hArest_disj_S24, hH2_sum]; congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1; ext y; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hyB, hadj⟩ => ⟨hS24_nbrs a ha y (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyB).1).1 hadj, hadj⟩,
           fun ⟨hyN, hadj⟩ => ⟨hN0_BK1 hyN, hadj⟩⟩
  have hnoP10_w2 : ∀ a1 ∈ K1, ∀ a2 ∈ K1, w a1 = 2 → w a2 = 2 → a1 ≠ a2 → ¬ (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk a1 a2, P.IsPath ∧ P.length = 2 * j) := by
    intro a1 _ a2 _ hw1 hw2 hne hP; have := hzh5 a1 a2 hne hP; rw [hw1, hw2] at this; simp at this
  have he_s24_ub : (∑ a ∈ S24, (N0.filter (R.Adj a)).card) ≤
      (if N0.card = 4 then 4 * S24.card else if N0.card = 5 then 4 * S24.card + 1 else 4 * S24.card + 10) := by
    by_cases h4 : N0.card = 4
    · simp only [h4, ↓reduceIte]
      exact (Finset.sum_le_sum fun a _ => (Finset.card_filter_le N0 (R.Adj a)).trans (le_of_eq h4)).trans (by simp [mul_comm])
    · by_cases h5 : N0.card = 5
      · simp only [h4, h5, ↓reduceIte]
        exact e_s24_bound_nb5 hdisj_SN h5 (by omega) (by rcases hS24_side with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩)
          (fun a ha => by
            have hsub : K1.filter (R.Adj a) ⊆ N0.filter (R.Adj a) := fun y hy => Finset.mem_filter.mpr ⟨hS24_nbrs a ha y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hy).2⟩
            exact (hK1_deg a (hS24_sub ha)).trans (Finset.card_le_card hsub))
          (fun a1 ha1 a2 ha2 hne => hnoP10_w2 a1 (hS24_sub ha1) a2 (hS24_sub ha2) (hS24_w2 a1 ha1) (hS24_w2 a2 ha2) hne)
      · simp only [h4, h5, ↓reduceIte]
        exact e_s24_bound_nb6 hdisj_SN (by omega)
          (fun a1 ha1 a2 ha2 hne => hnoP10_w2 a1 (hS24_sub ha1) a2 (hS24_sub ha2) (hS24_w2 a1 ha1) (hS24_w2 a2 ha2) hne)
  let A0 := Arest.filter fun v => w v = 0
  let A1 := Arest.filter fun v => w v = 1
  let A2 := Arest.filter fun v => w v = 2
  let B0 := Brest.filter fun v => w v = 0
  let B1 := Brest.filter fun v => w v = 1
  let B2 := Brest.filter fun v => w v = 2
  let Bhit := (B0 ∪ B1).filter fun y => ∃ x ∈ A2, R.Adj y x
  have hA_sum : A0.card + A1.card + A2.card = Arest.card := by
    have h1 : A0 ∪ A1 ∪ A2 = Arest := by
      ext v; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv; have := hK1_w2 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
        rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
    rw [← h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro v h1 h2; simp only [A0, A1, Finset.mem_filter] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro v h1 h2; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h | h <;> omega
  have hB_sum : B0.card + B1.card + B2.card = Brest.card := by
    have h1 : B0 ∪ B1 ∪ B2 = Brest := by
      ext v; simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv; have := hK1_w2 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1).1
        rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
    rw [← h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro v h1 h2; simp only [B0, B1, Finset.mem_filter] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro v h1 h2; simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h | h <;> omega
  have hBK1_sum : N0.card + Brest.card = BK1.card := by rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hN0_BK1
  have hBhit_le : Bhit.card ≤ B0.card + B1.card := by
    have hdisj : Disjoint B0 B1 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [B0, B1, Finset.mem_filter] at h1 h2; omega
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_union_of_disjoint hdisj])
  have hB2_no22 : no22 = true → 1 ≤ B2.card → 4 ≤ A0.card + A1.card := by
    intro hno hB2p
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hB2p
    have hy0_K1 : y0 ∈ K1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).1).1).1
    have hy0_w2 : w y0 = 2 := (Finset.mem_filter.mp hy0).2
    have hy0_notN0 : y0 ∉ N0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).2
    have hsub : K1.filter (R.Adj y0) ⊆ A0 ∪ A1 := by
      intro x hx; rw [Finset.mem_filter] at hx
      have hx_notS : x ∉ S24 := fun h => hy0_notN0 (hS24_nbrs x h y0 hy0_K1 hx.2.symm)
      have hx_A : isA x = true := by
        have hyB : isB y0 = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).1).2
        rcases hRb_AB y0 x hx.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp [isB, h1] at hyB
        · exact h2
      have hx_Arest : x ∈ Arest := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hx_notS⟩, hx_A⟩
      have hwx_ne2 : w x ≠ 2 := fun h2 => hno22 hno y0 x hx.2 hy0_K1 hx.1 hy0_w2 h2
      have hwx := hK1_w2 x hx.1
      rw [Finset.mem_union]
      exact (by omega : w x = 0 ∨ w x = 1).elim (fun h => Or.inl (Finset.mem_filter.mpr ⟨hx_Arest, h⟩)) (fun h => Or.inr (Finset.mem_filter.mpr ⟨hx_Arest, h⟩))
    have hdisj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [A0, A1, Finset.mem_filter] at h1 h2; omega
    have := (hK1_deg y0 hy0_K1).trans (Finset.card_le_card hsub)
    rwa [Finset.card_union_of_disjoint hdisj] at this
  have hsum_u1_lb :
      S24.card * (cn - 20000 - ds4) + bonus + N0.card * cn + (A0.card + B0.card) * (cn - ds4) +
      (A1.card + B1.card) * (cn - 10000 - ds4) + (A2.card + B2.card) * (cn - 20000 - ds3) +
      Bhit.card * ds4 + (if no22 = true ∧ 1 ≤ B2.card then 4 * ds4 else 0) ≤ ∑ v ∈ K1, u1 v := by
    have hK1_part : K1 = S24 ∪ (Arest ∪ (N0 ∪ Brest)) := by
      ext v; simp only [Arest, BK1, Brest, H2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · intro hv
        by_cases hS : v ∈ S24; · exact Or.inl hS
        by_cases hA : isA v = true; · exact Or.inr (Or.inl ⟨⟨hv, hS⟩, hA⟩)
        have hB : isB v = true := by simp [isB, hA]
        by_cases hN : v ∈ N0; · exact Or.inr (Or.inr (Or.inl hN))
        exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hv, hS⟩, hB⟩, hN⟩))
      · rintro (h | ⟨⟨h, _⟩, _⟩ | h | ⟨⟨⟨h, _⟩, _⟩, _⟩)
        · exact hS24_sub h
        · exact h
        · exact hN0_sub h
        · exact h
    have hd1 : Disjoint S24 (Arest ∪ (N0 ∪ Brest)) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨hArest_disj_S24, hdisj_SN, Finset.disjoint_left.mpr fun v hv h => (Finset.mem_sdiff.mp (Finset.filter_subset _ _ (Finset.sdiff_subset h))).2 hv⟩
    have hd2 : Disjoint Arest (N0 ∪ Brest) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hA : isA v = true := (Finset.mem_filter.mp h1).2
      have hB : isB v = true := by rcases Finset.mem_union.mp h2 with h | h; exact hN0_B v h; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      simp [isB, hA] at hB
    have hd3 : Disjoint N0 Brest := Finset.disjoint_sdiff
    rw [hK1_part, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
    have hS : S24.card * (cn - 20000 - ds4) + bonus ≤ ∑ v ∈ S24, u1 v := hS24_sum
    have hN : N0.card * cn ≤ ∑ y ∈ N0, u1 y :=
      (by simp : N0.card * cn = ∑ _y ∈ N0, cn).trans_le (Finset.sum_le_sum fun y hy => hN0_u1 y hy)
    have hA_lb : A0.card * (cn - ds4) + A1.card * (cn - 10000 - ds4) + A2.card * (cn - 20000 - ds3) +
        (if no22 = true ∧ 1 ≤ B2.card then 4 * ds4 else 0) ≤ ∑ v ∈ Arest, u1 v := by
      have hAu : Arest = A0 ∪ A1 ∪ A2 := by
        ext v; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv; have := hK1_w2 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
          rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inl (Or.inr ⟨hv, h⟩)
          · exact Or.inr ⟨hv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hdA01 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [A0, A1, Finset.mem_filter] at h1 h2; omega
      have hdA012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h | h <;> omega
      rw [hAu, Finset.sum_union hdA012]
      have hA2_lb : A2.card * (cn - 20000 - ds3) ≤ ∑ v ∈ A2, u1 v :=
        (by simp : A2.card * (cn - 20000 - ds3) = ∑ _v ∈ A2, (cn - 20000 - ds3)).trans_le (Finset.sum_le_sum fun v hv => (hH2_u1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2 (Finset.mem_filter.mp hv).2)
      split_ifs with hcond
      · obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hcond.2
        have hy0_K1 : y0 ∈ K1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).1).1).1
        have hy0_w2 : w y0 = 2 := (Finset.mem_filter.mp hy0).2
        have hy0_notN0 : y0 ∉ N0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).2
        let Ahit := (A0 ∪ A1).filter (R.Adj y0)
        have hAhit4 : 4 ≤ Ahit.card := by
          have hsub : K1.filter (R.Adj y0) ⊆ Ahit := by
            intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_filter]; refine ⟨?_, hx.2⟩
            have hx_notS : x ∉ S24 := fun h => hy0_notN0 (hS24_nbrs x h y0 hy0_K1 hx.2.symm)
            have hx_A : isA x = true := by
              have hyB : isB y0 = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy0).1).1).2
              rcases hRb_AB y0 x hx.2 with ⟨h1, _⟩ | ⟨_, h2⟩; · simp [isB, h1] at hyB
              · exact h2
            have hx_Arest : x ∈ Arest := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hx_notS⟩, hx_A⟩
            have hwx_ne2 : w x ≠ 2 := fun h2 => hno22 hcond.1 y0 x hx.2 hy0_K1 hx.1 hy0_w2 h2
            have hwx := hK1_w2 x hx.1
            rw [Finset.mem_union]
            exact (by omega : w x = 0 ∨ w x = 1).elim (fun h => Or.inl (Finset.mem_filter.mpr ⟨hx_Arest, h⟩)) (fun h => Or.inr (Finset.mem_filter.mpr ⟨hx_Arest, h⟩))
          exact (hK1_deg y0 hy0_K1).trans (Finset.card_le_card hsub)
        have hsum_01 : A0.card * (cn - ds4) + A1.card * (cn - 10000 - ds4) + Ahit.card * ds4 ≤ ∑ v ∈ A0 ∪ A1, u1 v := by
          have hbase : ∀ v ∈ A0 ∪ A1, (if w v = 0 then cn - ds4 else cn - 10000 - ds4) + (if v ∈ Ahit then ds4 else 0) ≤ u1 v := by
            intro v hv
            have hvH2 : v ∈ H2 := by rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
            have hreg_lt : 20000 + ds4 ≤ cn := by rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
            by_cases hhit : v ∈ Ahit
            · simp only [hhit, ↓reduceIte]
              have hex : ∃ z ∈ K1, R.Adj v z ∧ w z = 2 := ⟨y0, hy0_K1, (Finset.mem_filter.mp hhit).2.symm, hy0_w2⟩
              rcases Finset.mem_union.mp hv with h0 | h1
              · have hw0 := (Finset.mem_filter.mp h0).2; simp only [hw0, ↓reduceIte]; have := (hH2_u1_no4 v hvH2 hex).1 hw0; omega
              · have hw1 := (Finset.mem_filter.mp h1).2; simp only [hw1, one_ne_zero, ↓reduceIte]; have := (hH2_u1_no4 v hvH2 hex).2 hw1; omega
            · simp only [hhit, ↓reduceIte, add_zero]
              rcases Finset.mem_union.mp hv with h0 | h1
              · have hw0 := (Finset.mem_filter.mp h0).2; simp only [hw0, ↓reduceIte]; exact (hH2_u1 v hvH2).1 hw0
              · have hw1 := (Finset.mem_filter.mp h1).2; simp only [hw1, one_ne_zero, ↓reduceIte]; exact (hH2_u1 v hvH2).2.1 hw1
          have hs := Finset.sum_le_sum hbase
          rw [Finset.sum_add_distrib, Finset.sum_union hdA01] at hs
          have h1 : ∑ v ∈ A0, (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = A0.card * (cn - ds4) :=
            (Finset.sum_congr rfl fun v hv => show (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = cn - ds4 by simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]).trans (by simp)
          have h2 : ∑ v ∈ A1, (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = A1.card * (cn - 10000 - ds4) :=
            (Finset.sum_congr rfl fun v hv => show (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = cn - 10000 - ds4 by simp only [(Finset.mem_filter.mp hv).2, one_ne_zero, ↓reduceIte]).trans (by simp)
          have h3 : ∑ v ∈ A0 ∪ A1, (if v ∈ Ahit then ds4 else 0) = Ahit.card * ds4 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul]
          omega
        have : 4 * ds4 ≤ Ahit.card * ds4 := Nat.mul_le_mul_right ds4 hAhit4
        omega
      · rw [Finset.sum_union hdA01]
        have h0 : A0.card * (cn - ds4) ≤ ∑ v ∈ A0, u1 v :=
          (by simp : A0.card * (cn - ds4) = ∑ _v ∈ A0, (cn - ds4)).trans_le (Finset.sum_le_sum fun v hv => (hH2_u1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1 (Finset.mem_filter.mp hv).2)
        have h1 : A1.card * (cn - 10000 - ds4) ≤ ∑ v ∈ A1, u1 v :=
          (by simp : A1.card * (cn - 10000 - ds4) = ∑ _v ∈ A1, (cn - 10000 - ds4)).trans_le (Finset.sum_le_sum fun v hv => (hH2_u1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.1 (Finset.mem_filter.mp hv).2)
        omega
    have hB_lb : B0.card * (cn - ds4) + B1.card * (cn - 10000 - ds4) + B2.card * (cn - 20000 - ds3) + Bhit.card * ds4 ≤ ∑ v ∈ Brest, u1 v := by
      have hBu : Brest = B0 ∪ B1 ∪ B2 := by
        ext v; simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv; have := hK1_w2 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1).1
          rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inl (Or.inr ⟨hv, h⟩)
          · exact Or.inr ⟨hv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hdB01 : Disjoint B0 B1 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [B0, B1, Finset.mem_filter] at h1 h2; omega
      have hdB012 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h | h <;> omega
      rw [hBu, Finset.sum_union hdB012]
      have hB2_lb : B2.card * (cn - 20000 - ds3) ≤ ∑ v ∈ B2, u1 v :=
        (by simp : B2.card * (cn - 20000 - ds3) = ∑ _v ∈ B2, (cn - 20000 - ds3)).trans_le (Finset.sum_le_sum fun v hv => (hH2_u1 v (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1).2.2 (Finset.mem_filter.mp hv).2)
      have hbase : ∀ v ∈ B0 ∪ B1, (if w v = 0 then cn - ds4 else cn - 10000 - ds4) + (if v ∈ Bhit then ds4 else 0) ≤ u1 v := by
        intro v hv
        have hvH2 : v ∈ H2 := by rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1
        have hreg_lt : 20000 + ds4 ≤ cn := by rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
        by_cases hhit : v ∈ Bhit
        · simp only [hhit, ↓reduceIte]
          obtain ⟨x, hxA2, hxv⟩ := (Finset.mem_filter.mp hhit).2
          have hex : ∃ z ∈ K1, R.Adj v z ∧ w z = 2 := ⟨x, (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxA2).1).1).1, hxv, (Finset.mem_filter.mp hxA2).2⟩
          rcases Finset.mem_union.mp hv with h0 | h1
          · have hw0 := (Finset.mem_filter.mp h0).2; simp only [hw0, ↓reduceIte]; have := (hH2_u1_no4 v hvH2 hex).1 hw0; omega
          · have hw1 := (Finset.mem_filter.mp h1).2; simp only [hw1, one_ne_zero, ↓reduceIte]; have := (hH2_u1_no4 v hvH2 hex).2 hw1; omega
        · simp only [hhit, ↓reduceIte, add_zero]
          rcases Finset.mem_union.mp hv with h0 | h1
          · have hw0 := (Finset.mem_filter.mp h0).2; simp only [hw0, ↓reduceIte]; exact (hH2_u1 v hvH2).1 hw0
          · have hw1 := (Finset.mem_filter.mp h1).2; simp only [hw1, one_ne_zero, ↓reduceIte]; exact (hH2_u1 v hvH2).2.1 hw1
      have hs := Finset.sum_le_sum hbase
      rw [Finset.sum_add_distrib, Finset.sum_union hdB01] at hs
      have h1 : ∑ v ∈ B0, (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = B0.card * (cn - ds4) :=
        (Finset.sum_congr rfl fun v hv => show (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = cn - ds4 by simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]).trans (by simp)
      have h2 : ∑ v ∈ B1, (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = B1.card * (cn - 10000 - ds4) :=
        (Finset.sum_congr rfl fun v hv => show (if w v = 0 then cn - ds4 else cn - 10000 - ds4) = cn - 10000 - ds4 by simp only [(Finset.mem_filter.mp hv).2, one_ne_zero, ↓reduceIte]).trans (by simp)
      have h3 : ∑ v ∈ B0 ∪ B1, (if v ∈ Bhit then ds4 else 0) = Bhit.card * ds4 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul]
      omega
    linarith
  have hmax2_le : (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)).max.getD 0 ≤ 2 * cn := by
    cases hm : (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)).max with
    | bot => change 0 ≤ 2 * cn; omega
    | coe m =>
      change m ≤ 2 * cn
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      rw [Finset.mem_offDiag] at hp
      have := hu1_le p.1 hp.1; have := hu1_le p.2 hp.2.1; omega
  have hrhs_lt :
      S24.card * (cn - 20000 - ds4) + bonus + N0.card * cn + (A0.card + B0.card) * (cn - ds4) +
      (A1.card + B1.card) * (cn - 10000 - ds4) + (A2.card + B2.card) * (cn - 20000 - ds3) +
      Bhit.card * ds4 + (if no22 = true ∧ 1 ≤ B2.card then 4 * ds4 else 0) - 2 * cn <
      10000 * ((∑ a ∈ S24, (N0.filter (R.Adj a)).card) + bipEdgesIn R H2) := by
    unfold phi2 at hphi_gt; rw [hedge_split] at hphi_gt; omega
  have heH2_triv : bipEdgesIn R H2 ≤ Arest.card * BK1.card := by
    rw [hH2_sum]; exact (Finset.sum_le_sum fun a _ => Finset.card_filter_le BK1 (R.Adj a)).trans (by simp)
  have heH2_no22 : no22 = true → bipEdgesIn R H2 ≤ (A0.card + A1.card) * BK1.card + A2.card * (N0.card + Bhit.card) := by
    intro hno; rw [hH2_sum]
    have hAu : Arest = (A0 ∪ A1) ∪ A2 := by
      ext v; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv; have := hK1_w2 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
        rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hdA01 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [A0, A1, Finset.mem_filter] at h1 h2; omega
    have hdA012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun v h1 h2 => by simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h | h <;> omega
    rw [hAu, Finset.sum_union hdA012]
    have h1 : ∑ a ∈ A0 ∪ A1, (BK1.filter (R.Adj a)).card ≤ (A0.card + A1.card) * BK1.card := by
      calc ∑ a ∈ A0 ∪ A1, (BK1.filter (R.Adj a)).card ≤ (A0 ∪ A1).card * BK1.card :=
            (Finset.sum_le_sum fun a _ => Finset.card_filter_le BK1 (R.Adj a)).trans (by simp)
        _ = (A0.card + A1.card) * BK1.card := by rw [Finset.card_union_of_disjoint hdA01]
    have h2 : ∑ a ∈ A2, (BK1.filter (R.Adj a)).card ≤ A2.card * (N0.card + Bhit.card) := by
      calc ∑ a ∈ A2, (BK1.filter (R.Adj a)).card ≤ ∑ _a ∈ A2, (N0.card + Bhit.card) :=
            Finset.sum_le_sum fun a ha => by
              have hsub : BK1.filter (R.Adj a) ⊆ N0 ∪ Bhit := by
                intro y hy; rw [Finset.mem_filter] at hy
                by_cases hyN : y ∈ N0; · exact Finset.mem_union_left _ hyN
                have hyBr : y ∈ Brest := Finset.mem_sdiff.mpr ⟨hy.1, hyN⟩
                have hyK1 : y ∈ K1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy.1).1).1
                have haK1 : a ∈ K1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
                have hwa2 : w a = 2 := (Finset.mem_filter.mp ha).2
                have hwy := hK1_w2 y hyK1
                have hwy_ne2 : w y ≠ 2 := fun h2 => hno22 hno a y hy.2 haK1 hyK1 hwa2 h2
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by
                  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                  exact (by omega : w y = 0 ∨ w y = 1).elim (fun h => Or.inl ⟨hyBr, h⟩) (fun h => Or.inr ⟨hyBr, h⟩), ⟨a, ha, hy.2.symm⟩⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ = A2.card * (N0.card + Bhit.card) := by simp
    omega
  have heH2_nb5 : no22 = true → A0.card + A1.card = 0 → Bhit.card = 1 → N0.card = 4 → 6 ≤ Arest.card → bipEdgesIn R H2 ≤ 4 * Arest.card + 1 := by
    intro hno hA01 hbh1 hN4 hA6
    rw [hH2_sum]
    have hNB5 : (N0 ∪ Bhit).card = 5 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right ((Finset.filter_subset _ _).trans (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))) Finset.disjoint_sdiff), hN4, hbh1]
    have hAw2 : ∀ a ∈ Arest, w a = 2 := fun a ha => by
      have haK := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1; have hle := hK1_w2 a haK
      have hne0 : w a ≠ 0 := fun h0 => by have : 0 < A0.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h0⟩⟩; omega
      have hne1 : w a ≠ 1 := fun h1 => by have : 0 < A1.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h1⟩⟩; omega
      omega
    have hsub_NB : ∀ a ∈ Arest, BK1.filter (R.Adj a) ⊆ (N0 ∪ Bhit).filter (R.Adj a) := fun a ha y hy => by
      rw [Finset.mem_filter] at hy ⊢; refine ⟨?_, hy.2⟩
      by_cases hyN : y ∈ N0; · exact Finset.mem_union_left _ hyN
      have hyBr : y ∈ Brest := Finset.mem_sdiff.mpr ⟨hy.1, hyN⟩
      have hyK1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy.1).1).1
      have haK1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
      have hwy := hK1_w2 y hyK1
      have hwy_ne2 : w y ≠ 2 := fun h2 => hno22 hno a y hy.2 haK1 hyK1 (hAw2 a ha) h2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact (by omega : w y = 0 ∨ w y = 1).elim (fun h => Or.inl ⟨hyBr, h⟩) (fun h => Or.inr ⟨hyBr, h⟩), ⟨a, Finset.mem_filter.mpr ⟨ha, hAw2 a ha⟩, hy.2.symm⟩⟩)
    have hle_sum : ∑ a ∈ Arest, (BK1.filter (R.Adj a)).card ≤ ∑ a ∈ Arest, ((N0 ∪ Bhit).filter (R.Adj a)).card :=
      Finset.sum_le_sum fun a ha => Finset.card_le_card (hsub_NB a ha)
    have hdisj_ANB : Disjoint Arest (N0 ∪ Bhit) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hA := (Finset.mem_filter.mp h1).2
      have hB : isB v = true := by
        rcases Finset.mem_union.mp h2 with h | h; exact hN0_B v h
        have := (Finset.mem_filter.mp h).1; rcases Finset.mem_union.mp this with h0 | h0 <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1).2
      simp [isB, hA] at hB
    have hdeg4 : ∀ a ∈ Arest, 4 ≤ ((N0 ∪ Bhit).filter (R.Adj a)).card := fun a ha => by
      have h1 : K1.filter (R.Adj a) ⊆ BK1.filter (R.Adj a) := fun y hy => by
        rw [Finset.mem_filter] at hy ⊢; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, ?_⟩, hy.2⟩
        · intro hyS; have := hS24_A y hyS; have hA := (Finset.mem_filter.mp ha).2
          rcases hRb_AB a y hy.2 with ⟨_, hB⟩ | ⟨hB, _⟩ <;> simp [isB, hA, this] at hB
        · have hA := (Finset.mem_filter.mp ha).2; rcases hRb_AB a y hy.2 with ⟨_, hB⟩ | ⟨hB, _⟩; exact hB; simp [isB, hA] at hB
      exact (hK1_deg a (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).trans (Finset.card_le_card (h1.trans (hsub_NB a ha)))
    exact hle_sum.trans (e_s24_bound_nb5 hdisj_ANB hNB5 hA6 (by
      rcases hS24_side with ⟨hSL, _, _⟩ | ⟨hSR, _, _⟩
      · exact Or.inl ⟨fun a ha => by have := (Finset.mem_filter.mp ha).2; rwa [hisA_inl hSL] at this, fun y hy => by
          have hB : isB y = true := by rcases Finset.mem_union.mp hy with h | h; exact hN0_B y h; rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with h0 | h0 <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1).2
          dsimp only [isB] at hB; rw [hisA_inl hSL] at hB; cases y <;> simp at hB ⊢⟩
      · exact Or.inr ⟨fun a ha => by have := (Finset.mem_filter.mp ha).2; rwa [hisA_inr hSR] at this, fun y hy => by
          have hB : isB y = true := by rcases Finset.mem_union.mp hy with h | h; exact hN0_B y h; rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with h0 | h0 <;> exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1).2
          dsimp only [isB] at hB; rw [hisA_inr hSR] at hB; cases y <;> simp at hB ⊢⟩) hdeg4
      (fun a1 ha1 a2 ha2 hne => hnoP10_w2 a1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1).1).1 a2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).1 (hAw2 a1 ha1) (hAw2 a2 ha2) hne))
  have hB_tot_sum : N0.card + B0.card + B1.card + B2.card = BK1.card := by omega
  by_cases hA4 : Arest.card ≤ 4
  · exact arith_714_H2_smallA cn ds4 ds3 bonus no22 S24.card N0.card E4.card Arest.card BK1.card
      A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      hreg hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hjump_fail
      hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt heH2_triv hA4
  by_cases hB5 : BK1.card ≤ 5
  · exact arith_714_H2_smallB cn ds4 ds3 bonus no22 S24.card N0.card E4.card Arest.card BK1.card
      A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      hreg hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hjump_fail
      hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt heH2_triv heH2_no22 heH2_nb5 hB5
  have hA_ge5 : 5 ≤ Arest.card := by omega
  have hB_ge5 : 5 ≤ BK1.card := by omega
  have hH2_card : H2.card = Arest.card + BK1.card := by
    have hdisj : Disjoint Arest BK1 := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; simp [isB, h1'] at h2'
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext v; simp only [Arest, BK1, Finset.mem_union, Finset.mem_filter, isB]; cases isA v <;> simp
  have heH2_a2_b6 : A0.card + A1.card = 0 → 6 ≤ Arest.card → BK1.card = 6 → bipEdgesIn R H2 ≤ 4 * Arest.card + 10 := by
    intro h01 hA6 hB6; rw [hH2_sum]
    have hdisj_AB : Disjoint Arest BK1 := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; simp [isB, h1'] at h2'
    have hAw2 : ∀ a ∈ Arest, w a = 2 := fun a ha => by
      have haK := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1; have hle := hK1_w2 a haK
      have hne0 : w a ≠ 0 := fun h0 => by have : 0 < A0.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h0⟩⟩; omega
      have hne1 : w a ≠ 1 := fun h1 => by have : 0 < A1.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h1⟩⟩; omega
      omega
    exact e_s24_bound_nb6 hdisj_AB hB6 (fun a1 ha1 a2 ha2 hne => hnoP10_w2 a1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1).1).1 a2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).1 (hAw2 a1 ha1) (hAw2 a2 ha2) hne)
  have hB_le17 : BK1.card ≤ 17 := by
    rcases hS24_le3E with ⟨h3e, _⟩ | ⟨_, ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩⟩ <;> omega
  have hA_le12 : Arest.card ≤ 12 := by omega
  have hisA_side : (∀ v, isA v = v.isLeft) ∨ (∀ v, isA v = v.isRight) := by
    rcases hS24_side with ⟨hSL, _, _⟩ | ⟨hSR, _, _⟩
    · exact Or.inl (hisA_inl hSL)
    · exact Or.inr (hisA_inr hSR)
  have hH2_top2 := close_714_H2_top2 ht2 hjvz hRb hRf hzh5 hzh6 isA hisA_side hRb_AB hN0_sub hdisj_SN hN0_B hN0_w0 hN0_ge4 hK1_w2
    (fun _ => Finset.mem_sdiff) (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter) (fun _ => Finset.mem_sdiff)
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    hA_ge5 hA_le12 hB_ge5 hB_le17
  have hB6 : 6 ≤ BK1.card := by omega
  by_cases hb17 : BK1.card = 17
  · have h59 : cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true ∧ N0.card = 4 ∧ 11 ≤ S24.card ∧ 2 ≤ E4.card ∧ bonus = (S24.card - 8) * 3275 := by
      rcases hS24_le3E with ⟨h3e, _⟩ | ⟨h59, ⟨h4, hs11, he2, hbon⟩ | ⟨h5, hs16, he4, _⟩ | ⟨h6, hs19, he6, _⟩⟩
      · omega
      · rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · omega
        · omega
        · exact ⟨rfl, rfl, rfl, rfl, h4, hs11, he2, hbon⟩
      · omega
      · omega
    rcases h59 with ⟨rfl, rfl, rfl, rfl, hN4, hs11, he2, hbon⟩
    have hK6_dec := Classical.em ((6 ≤ Arest.card ∧ 9 ≤ N0.card + B0.card + (if 1 ≤ B1.card + B2.card then 1 else 0) ∧ (5 ≤ A0.card ∨ 6 ≤ A0.card + A1.card)) ∨
                                  (6 ≤ BK1.card ∧ 9 ≤ A0.card + (if 1 ≤ A1.card + A2.card then 1 else 0) ∧ (5 ≤ N0.card + B0.card ∨ 6 ≤ N0.card + B0.card + B1.card)))
    have hbound17 :
        (((6 ≤ Arest.card ∧ 9 ≤ 4 + B0.card + (if 1 ≤ B1.card + B2.card then 1 else 0) ∧ (5 ≤ A0.card ∨ 6 ≤ A0.card + A1.card)) ∨
          (6 ≤ 17 ∧ 9 ≤ A0.card + (if 1 ≤ A1.card + A2.card then 1 else 0) ∧ (5 ≤ 4 + B0.card ∨ 6 ≤ 4 + B0.card + B1.card))) ∧
         10000 * bipEdgesIn R H2 ≤ (4 + A0.card + B0.card) * 52000 + (A1.card + B1.card) * 43400 + (A2.card + B2.card) * 40001 - 2 * 52000) ∨
        (((5 ≤ Arest.card ∧ 13 ≤ max (4 + B0.card + B1.card) (if 1 ≤ B2.card then 4 + B0.card + 1 else 0)) ∨
          (5 ≤ 17 ∧ 13 ≤ max (A0.card + A1.card) (if 1 ≤ A2.card then A0.card + 1 else 0))) ∧
         10000 * bipEdgesIn R H2 ≤ (4 + A0.card + B0.card) * 43600 + (A1.card + B1.card) * 43600 + (A2.card + B2.card) * 40001 - 2 * 43600) ∨
        (10000 * bipEdgesIn R H2 ≤ (4 + A0.card + B0.card) * 40001 + (A1.card + B1.card) * 40001 + (A2.card + B2.card) * 40001 - 2 * 40001) := by
      rcases hK6_dec with hK6 | hK6
      · have hB := hH2_top2 52000 43400 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hb17⟩)))))
        rw [hN4] at hB hK6; rw [hb17] at hK6; exact Or.inl ⟨hK6, hB⟩
      · rw [not_or] at hK6
        by_cases hK5 : (5 ≤ Arest.card ∧ 13 ≤ max (N0.card + B0.card + B1.card) (if 1 ≤ B2.card then N0.card + B0.card + 1 else 0)) ∨
                       (5 ≤ BK1.card ∧ 13 ≤ max (A0.card + A1.card) (if 1 ≤ A2.card then A0.card + 1 else 0))
        · have hB := hH2_top2 43600 43600 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hb17, hK6.1, hK6.2⟩)))))
          rw [hN4] at hB hK5; rw [hb17] at hK5; exact Or.inr (Or.inl ⟨hK5, hB⟩)
        · rw [not_or] at hK5
          have hB := hH2_top2 40001 40001 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hK6.1, hK6.2, hK5.1, hK5.2⟩))))
          rw [hN4] at hB; exact Or.inr (Or.inr hB)
    rw [hN4] at hrhs_lt he_s24_ub hB_tot_sum
    rw [hb17] at hsum_AB_le hB_tot_sum
    simp only [↓reduceIte] at he_s24_ub
    exact arith_714_H2_b17 bonus S24.card E4.card Arest.card A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      hs11 he2 hbon hsum_AB_le hA_ge5 hA_sum hB_tot_sum (hB2_no22 rfl) he_s24_ub hrhs_lt hbound17
  have hb16 : BK1.card ≤ 16 := by omega
  have hB1 := hH2_top2 51000 43000 (by omega) (by omega) (Or.inl ⟨rfl, rfl, hb16⟩)
  by_cases hK6 : (6 ≤ Arest.card ∧ 9 ≤ N0.card + B0.card + (if 1 ≤ B1.card + B2.card then 1 else 0) ∧ (5 ≤ A0.card ∨ 6 ≤ A0.card + A1.card)) ∨
                 (6 ≤ BK1.card ∧ 9 ≤ A0.card + (if 1 ≤ A1.card + A2.card then 1 else 0) ∧ (5 ≤ N0.card + B0.card ∨ 6 ≤ N0.card + B0.card + B1.card))
  · by_cases hb13 : BK1.card ≤ 13
    · exact arith_714_H2_big_k6_le13 cn ds4 ds3 bonus no22 S24.card N0.card E4.card Arest.card BK1.card
        A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
        (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
        hreg hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hA_ge5 hB6 hb13 hjump_fail
        hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt
        (hH2_top2 50500 41500 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, hb13⟩))) hK6
    · exact arith_714_H2_big_k6_gt13 cn ds4 ds3 bonus no22 S24.card N0.card E4.card Arest.card BK1.card
        A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
        (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
        hreg hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hA_ge5 (by omega) hjump_fail
        hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt hB1 hK6
  rw [not_or] at hK6
  have hB2 := hH2_top2 43200 43200 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hb16, hK6.1, hK6.2⟩)))
  by_cases hK5 : (5 ≤ Arest.card ∧ 13 ≤ max (N0.card + B0.card + B1.card) (if 1 ≤ B2.card then N0.card + B0.card + 1 else 0)) ∨
                 (5 ≤ BK1.card ∧ 13 ≤ max (A0.card + A1.card) (if 1 ≤ A2.card then A0.card + 1 else 0))
  · exact arith_714_H2_big_k5 cn ds4 ds3 bonus no22 S24.card N0.card E4.card Arest.card BK1.card
      A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      hreg hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hA_ge5 hB6 hjump_fail
      hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt heH2_no22 hB2 hK5
  rw [not_or] at hK5
  have hB3 := hH2_top2 40001 40001 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hK6.1, hK6.2, hK5.1, hK5.2⟩))))
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact arith_714_H2_big_b3_12 60571 3334 0 bonus false S24.card N0.card E4.card Arest.card BK1.card
      A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hA_ge5 hB6 hjump_fail
      hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt heH2_no22 hB3
  · exact arith_714_H2_big_b3_12 60271 3250 0 bonus true S24.card N0.card E4.card Arest.card BK1.card
      A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hA_ge5 hB6 hjump_fail
      hA_sum hB_tot_sum hBhit_le hB2_no22 he_s24_ub hrhs_lt heH2_no22 hB3
  · exact arith_714_H2_big_b3_20 bonus S24.card N0.card E4.card Arest.card BK1.card
      A0.card A1.card A2.card B0.card B1.card B2.card Bhit.card
      (∑ a ∈ S24, (N0.filter (R.Adj a)).card) (bipEdgesIn R H2)
      hS24_le3E hsum_AB_le hSA_le19 hBE_le19 hN0_ge4 hN0_le6 hN0_leB hS24_ge7 hA_ge5 hB6 hjump_fail
      hA_sum hB_tot_sum hBhit_le (hB2_no22 rfl) he_s24_ub hrhs_lt (heH2_no22 rfl) (heH2_nb5 rfl) heH2_a2_b6 hB3
private lemma arith_714_5_big_n4 (cn ds4 ds3 B0 B1 Bc eK m2 su2 u10 u11 s0 s1 s2 b0 b1 b2 d0 d1 s34 s24 s2r e4 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ B0 = 67474 ∧ B1 = 0) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104))
    (hB13 : 13 ≤ Bc) (hB19 : Bc ≤ 19) (heK : eK ≤ 5 * Bc) (hm2 : m2 ≤ 2 * cn)
    (hs : s0 + s1 + s2 = 5) (hb : b0 + b1 + b2 = Bc) (hzb : b2 = 0 ∨ b1 + b2 ≤ 1)
    (hs0b0 : s0 = 5 ∨ (4 ≤ s0 ∧ b0 = Bc))
    (hphi : su2 - m2 < 10000 * eK)
    (hsu2 : (u10 - d0) + (u11 - d1) + (s2 + b2) * 40001 ≤ su2)
    (hu0 : (s0 + b0) * 40001 ≤ u10 - d0) (hu1 : (s1 + b1) * 40001 ≤ u11 - d1)
    (hu10 : (s0 + b0) * (cn - ds4) ≤ u10) (hu11 : (s1 + b1) * (cn - 10000 - ds4) ≤ u11)
    (hd01 : d0 + d1 ≤ B0 + B1) (hd1 : d1 ≤ B1)
    (hl1 : cn = 59217 → d0 + d1 ≤ 10000 * s34 + 4451 * s24 + 1176 * s2r)
    (hl2 : cn = 59217 → d1 ≤ 1176 * s2r) (hl3 : cn = 59217 → s24 ≤ 3 * e4)
    (hl4 : cn = 59217 → s0 + s1 + b0 + b1 + s34 + s24 + s2r + e4 ≤ 37)
    (hl5 : cn = 59217 → 4 * s34 + s34 + s24 + s2r + e4 + (s1 + b1) ≤ 37) : False := by
  have hphi' : su2 < 10000 * eK + m2 := lt_of_le_of_lt le_tsub_add (Nat.add_lt_add_right hphi m2)
  have hu10' : u10 ≤ (u10 - d0) + d0 := le_tsub_add
  have hu11' : u11 ≤ (u11 - d1) + d1 := le_tsub_add
  rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases hzb with hz | hz <;> rcases hs0b0 with hs0 | ⟨hs0, hb0⟩
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0, hb0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0, hb0]
  · rcases hzb with hz | hz <;> rcases hs0b0 with hs0 | ⟨hs0, hb0⟩
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0, hb0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz, hs0, hb0]
  · have h1 := hl1 rfl; have h2 := hl2 rfl; have h3 := hl3 rfl; have h4 := hl4 rfl; have h5 := hl5 rfl
    rcases hzb with hz | hz <;> rcases hs0b0 with hs0 | ⟨hs0, hb0⟩
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, h1, h2, h3, h4, h5, hz, hs0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, h1, h2, h3, h4, h5, hz, hs0, hb0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, h1, h2, h3, h4, h5, hz, hs0]
    · linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, h1, h2, h3, h4, h5, hz, hs0, hb0]
private lemma arith_714_5_big_no (cn ds4 ds3 B0 B1 Bc eK m2 su2 u10 u11 s0 s1 s2 b0 b1 b2 d0 d1 s34 s24 s2r e4 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ B0 = 67474 ∧ B1 = 0) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104))
    (hB13 : 13 ≤ Bc) (hB19 : Bc ≤ 19) (heK : eK ≤ 5 * Bc) (hm2 : m2 ≤ 2 * cn)
    (hs : s0 + s1 + s2 = 5) (hb : b0 + b1 + b2 = Bc) (hzb : b2 = 0 ∨ b1 + b2 ≤ 1)
    (hphi : su2 - m2 < 10000 * eK)
    (hsu2 : (u10 - d0) + (u11 - d1) + (s2 + b2) * 40001 ≤ su2)
    (hu0 : (s0 + b0) * 40001 ≤ u10 - d0) (hu1 : (s1 + b1) * 40001 ≤ u11 - d1)
    (hu10 : s0 * (cn - ds4) + b0 * (cn - ds3) ≤ u10) (hu11 : s1 * (cn - 10000 - ds4) + b1 * (cn - 10000 - ds3) ≤ u11)
    (hd01 : d0 + d1 ≤ B0 + B1) (hd1 : d1 ≤ B1)
    (hl1 : cn = 59217 → d0 + d1 ≤ 10000 * s34 + 4451 * s24 + 1176 * s2r)
    (hl2 : cn = 59217 → d1 ≤ 1176 * s2r) (hl3 : cn = 59217 → s24 ≤ 3 * e4)
    (hl4 : cn = 59217 → s0 + s1 + b0 + b1 + s34 + s24 + s2r + e4 ≤ 37)
    (hl5 : cn = 59217 → 4 * s34 + s34 + s24 + s2r + e4 + (s1 + b1) ≤ 37) : False := by
  have hphi' : su2 < 10000 * eK + m2 := lt_of_le_of_lt le_tsub_add (Nat.add_lt_add_right hphi m2)
  have hu10' : u10 ≤ (u10 - d0) + d0 := le_tsub_add
  have hu11' : u11 ≤ (u11 - d1) + d1 := le_tsub_add
  rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases hzb with hz | hz <;>
      linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz]
  · rcases hzb with hz | hz <;>
      linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, hz]
  · have h1 := hl1 rfl; have h2 := hl2 rfl; have h3 := hl3 rfl; have h4 := hl4 rfl; have h5 := hl5 rfl
    rcases hzb with hz | hz <;>
      linarith only [hphi', hsu2, hu0, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hB13, hB19, h1, h2, h3, h4, h5, hz]
set_option maxHeartbeats 800000 in
lemma close_714_5_big {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w u1 u2 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4)
    (hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0)
    (cn ds4 ds3 B0 B1 : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ B0 = 67474 ∧ B1 = 0) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104))
    {K2 S5 B N4 E4 S34 S24 S2r : Finset (Fin 19 ⊕ Fin 18)}
    (hK2_eq : K2 = S5 ∪ B) (hdisj_SB : Disjoint S5 B) (hS5 : S5.card = 5) (hB13 : 13 ≤ B.card) (hB19 : B.card ≤ 19)
    (hside : (∀ a ∈ S5, a.isLeft) ∧ (∀ y ∈ B, y.isRight) ∨ (∀ a ∈ S5, a.isRight) ∧ (∀ y ∈ B, y.isLeft))
    (hdegB : ∀ y ∈ B, 5 ≤ (S5.filter (R.Adj y)).card)
    (hoj4 : ∀ u ∈ K2, ∀ v ∈ K2, R.Adj u v → w u = 4 → w v = 0)
    (hN4_adj : ∀ y ∈ N4, ∃ x, R.Adj x y ∧ w x = 4)
    (hu1_lb : ∀ v ∈ K2, (w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                         (w v = 1 → (if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v))
    (hu2_ge : ∀ v ∈ K2, 40001 ≤ u2 v) (hu2_le_u1 : ∀ v ∈ K2, u2 v ≤ u1 v) (hu2_le_cn : ∀ v ∈ K2, u2 v ≤ cn)
    (hd01_le : (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ B0 + B1)
    (hd1_le : ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ B1)
    (hd01_loc : cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card)
    (hd1_loc : cn = 59217 → ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ 1176 * S2r.card)
    (hS24_3E : cn = 59217 → S24.card ≤ 3 * E4.card)
    (hdisj_K01 : cn = 59217 → (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4.card ≤ 37)
    (h4S34 : cn = 59217 → 4 * S34.card + S34.card + S24.card + S2r.card + E4.card + (K2.filter fun v => w v = 1).card ≤ 37)
    (hphi_gt : phi2 K2 u2 < 10000 * bipEdgesIn R K2) : False := by
  classical
  have hcomp : ∀ a ∈ S5, ∀ y ∈ B, R.Adj a y := fun a ha y hy => by
    by_contra hna
    have hsub : S5.filter (R.Adj y) ⊆ S5.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun h => hna (h ▸ (Finset.mem_filter.mp hx).2.symm), (Finset.mem_filter.mp hx).1⟩
    have := (hdegB y hy).trans (Finset.card_le_card hsub); rw [Finset.card_erase_of_mem ha, hS5] at this; omega
  have heK2 : bipEdgesIn R K2 ≤ 5 * B.card := by
    unfold bipEdgesIn
    have hsub : (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆
        (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K2) ×ˢ (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K2) := by
      intro p hp; rw [Finset.mem_filter] at hp; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]; exact ⟨⟨Finset.mem_univ _, hp.2.1⟩, ⟨Finset.mem_univ _, hp.2.2.1⟩⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_product] at hc
    have hL : (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K2).card = (K2.filter fun v => v.isLeft).card :=
      Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inr _ => simp at hv)
    have hR : (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K2).card = (K2.filter fun v => v.isRight).card :=
      Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inl _ => simp at hv)
    rcases hside with ⟨hSL, hBR⟩ | ⟨hSR, hBL⟩
    · have h1 : K2.filter (fun v => v.isLeft) = S5 := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hL⟩ => h.resolve_right fun hvB => by have := hBR v hvB; cases v <;> simp at hL this, fun h => ⟨Or.inl h, hSL v h⟩⟩
      have h2 : K2.filter (fun v => v.isRight) = B := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hR⟩ => h.resolve_left fun hvS => by have := hSL v hvS; cases v <;> simp at hR this, fun h => ⟨Or.inr h, hBR v h⟩⟩
      rw [h1, hS5] at hL; rw [h2] at hR; rw [hL, hR] at hc; exact hc
    · have h1 : K2.filter (fun v => v.isRight) = S5 := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hR⟩ => h.resolve_right fun hvB => by have := hBL v hvB; cases v <;> simp at hR this, fun h => ⟨Or.inl h, hSR v h⟩⟩
      have h2 : K2.filter (fun v => v.isLeft) = B := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hL⟩ => h.resolve_left fun hvS => by have := hSR v hvS; cases v <;> simp at hL this, fun h => ⟨Or.inr h, hBL v h⟩⟩
      rw [h1, hS5] at hR; rw [h2] at hL; rw [hL, hR, mul_comm] at hc; exact hc
  have hmax2_le : (K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0 ≤ 2 * cn := by
    cases hm : (K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max with
    | bot => change 0 ≤ 2 * cn; omega
    | coe m =>
      change m ≤ 2 * cn
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      rw [Finset.mem_offDiag] at hp
      have := hu2_le_cn p.1 hp.1; have := hu2_le_cn p.2 hp.2.1; omega
  have hzh5_side : ∀ (S : Finset (Fin 19 ⊕ Fin 18)),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j) →
      (S.filter fun v => 2 ≤ w v).card = 0 ∨ (S.filter fun v => 1 ≤ w v).card ≤ 1 := by
    intro S hP10
    by_cases h2 : (S.filter fun v => 2 ≤ w v).card = 0; · exact Or.inl h2
    right; obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun v => 2 ≤ w v).card)
    have hu0S := (Finset.mem_filter.mp hu0).1; have hu0w := (Finset.mem_filter.mp hu0).2
    have hsub : S.filter (fun v => 1 ≤ w v) ⊆ {u0} := by
      intro v hv; rw [Finset.mem_singleton]; by_contra hne
      have hvS := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
      have := hzh5 u0 v (Ne.symm hne) (hP10 u0 hu0S v hvS (Ne.symm hne))
      have h0 : [4, 1, 0, 0, 0].getD (w u0) 0 = 0 := by
        cases hwu : w u0 with | zero => omega | succ k => cases k with | zero => omega | succ k2 => cases k2 with | zero => rfl | succ k3 => cases k3 with | zero => rfl | succ k4 => cases k4 with | zero => rfl | succ _ => rfl
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hzB := hzh5_side B (fun u hu v hv hne j hj1 hj2 => by
    obtain ⟨P, hPp, hPl, _⟩ := complete_bip_paths_714 S5 B hdisj_SB hcomp j (by omega) (by omega) (by omega) u hu v hv hne
    exact ⟨P, hPp, hPl⟩)
  let s0 := (S5.filter fun v => w v = 0).card; let s1 := (S5.filter fun v => w v = 1).card; let s2 := (S5.filter fun v => 2 ≤ w v).card
  let b0 := (B.filter fun v => w v = 0).card; let b1 := (B.filter fun v => w v = 1).card; let b2 := (B.filter fun v => 2 ≤ w v).card
  have hs_sum : s0 + s1 + s2 = 5 := by
    have h1 : (S5.filter fun v => w v = 0) ∪ (S5.filter fun v => w v = 1) ∪ (S5.filter fun v => 2 ≤ w v) = S5 := by ext v; by_cases hv : v ∈ S5 <;> simp [hv]; omega
    have hd1 : Disjoint (S5.filter fun v => w v = 0) (S5.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hd2 : Disjoint ((S5.filter fun v => w v = 0) ∪ (S5.filter fun v => w v = 1)) (S5.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hS5] at this; exact this
  have hb_sum : b0 + b1 + b2 = B.card := by
    have h1 : (B.filter fun v => w v = 0) ∪ (B.filter fun v => w v = 1) ∪ (B.filter fun v => 2 ≤ w v) = B := by ext v; by_cases hv : v ∈ B <;> simp [hv]; omega
    have hd1 : Disjoint (B.filter fun v => w v = 0) (B.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hd2 : Disjoint ((B.filter fun v => w v = 0) ∪ (B.filter fun v => w v = 1)) (B.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at this; exact this
  have hb_zh : b2 = 0 ∨ b1 + b2 ≤ 1 := by
    rcases hzB with h | h; exact Or.inl h
    right; have h1 : (B.filter fun v => w v = 1) ∪ (B.filter fun v => 2 ≤ w v) = B.filter (fun v => 1 ≤ w v) := by ext v; by_cases hv : v ∈ B <;> simp [hv]; constructor <;> omega
    have hd : Disjoint (B.filter fun v => w v = 1) (B.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint hd] at this; omega
  have hK01_c : (K2.filter fun v => w v ≤ 1).card = s0 + s1 + b0 + b1 := by
    rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
    have h1 : (S5.filter fun v => w v ≤ 1).card = s0 + s1 := by
      have : S5.filter (fun v => w v ≤ 1) = (S5.filter fun v => w v = 0) ∪ (S5.filter fun v => w v = 1) := by ext v; by_cases hv : v ∈ S5 <;> simp [hv]; constructor <;> omega
      rw [this, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega)]
    have h2 : (B.filter fun v => w v ≤ 1).card = b0 + b1 := by
      have : B.filter (fun v => w v ≤ 1) = (B.filter fun v => w v = 0) ∪ (B.filter fun v => w v = 1) := by ext v; by_cases hv : v ∈ B <;> simp [hv]; constructor <;> omega
      rw [this, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega)]
    omega
  have hK1_c : (K2.filter fun v => w v = 1).card = s1 + b1 := by
    rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
  let d0 := ∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)
  let d1 := ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)
  have hsum_u2 :
      (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) - d0 +
      ((∑ v ∈ K2.filter (fun v => w v = 1), u1 v) - d1) +
      (s2 + b2) * 40001 ≤ ∑ v ∈ K2, u2 v := by
    have hK2p : K2 = (K2.filter fun v => w v = 0) ∪ (K2.filter fun v => w v = 1) ∪ (K2.filter fun v => 2 ≤ w v) := by ext v; by_cases hv : v ∈ K2 <;> simp [hv]; omega
    have hd1 : Disjoint (K2.filter fun v => w v = 0) (K2.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hd2 : Disjoint ((K2.filter fun v => w v = 0) ∪ (K2.filter fun v => w v = 1)) (K2.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    conv_rhs => rw [hK2p, Finset.sum_union hd2, Finset.sum_union hd1]
    have h0 : (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) - d0 = ∑ v ∈ K2.filter (fun v => w v = 0), u2 v := by
      have hadd : (∑ v ∈ K2.filter (fun v => w v = 0), u2 v) + d0 = ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
      exact Nat.sub_eq_of_eq_add hadd.symm
    have h1 : (∑ v ∈ K2.filter (fun v => w v = 1), u1 v) - d1 = ∑ v ∈ K2.filter (fun v => w v = 1), u2 v := by
      have hadd : (∑ v ∈ K2.filter (fun v => w v = 1), u2 v) + d1 = ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
      exact Nat.sub_eq_of_eq_add hadd.symm
    have h2 : (s2 + b2) * 40001 ≤ ∑ v ∈ K2.filter (fun v => 2 ≤ w v), u2 v := by
      have hc2 : (K2.filter fun v => 2 ≤ w v).card = s2 + b2 := by
        rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
      calc (s2 + b2) * 40001 = ∑ _v ∈ K2.filter (fun v => 2 ≤ w v), 40001 := by simp [hc2]
        _ ≤ ∑ v ∈ K2.filter (fun v => 2 ≤ w v), u2 v := Finset.sum_le_sum fun v hv => hu2_ge v (Finset.mem_filter.mp hv).1
    rw [h0, h1]; exact Nat.add_le_add_left h2 _
  have hsum_u2_0 : (s0 + b0) * 40001 ≤ (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) - d0 := by
    have hadd : (∑ v ∈ K2.filter (fun v => w v = 0), u2 v) + d0 = ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
    have hc0 : (K2.filter fun v => w v = 0).card = s0 + b0 := by
      rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
    have hge : (s0 + b0) * 40001 ≤ ∑ v ∈ K2.filter (fun v => w v = 0), u2 v :=
      (by simp [hc0] : (s0 + b0) * 40001 = ∑ _v ∈ K2.filter (fun v => w v = 0), 40001).trans_le (Finset.sum_le_sum fun v hv => hu2_ge v (Finset.mem_filter.mp hv).1)
    exact Nat.le_sub_of_add_le (by rw [← hadd]; exact Nat.add_le_add_right hge d0)
  have hsum_u2_1 : (s1 + b1) * 40001 ≤ (∑ v ∈ K2.filter (fun v => w v = 1), u1 v) - d1 := by
    have hadd : (∑ v ∈ K2.filter (fun v => w v = 1), u2 v) + d1 = ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
    have hge : (s1 + b1) * 40001 ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u2 v :=
      (by simp [hK1_c] : (s1 + b1) * 40001 = ∑ _v ∈ K2.filter (fun v => w v = 1), 40001).trans_le (Finset.sum_le_sum fun v hv => hu2_ge v (Finset.mem_filter.mp hv).1)
    exact Nat.le_sub_of_add_le (by rw [← hadd]; exact Nat.add_le_add_right hge d1)
  by_cases hn4B : ∃ y ∈ B, y ∈ N4
  · -- If some y0 in B is in N4 (adj to x0 in E4, w x0 = 4), then EITHER x0 notin S5 (so s0 = 5) OR x0 in S5 (so s0 >= 4 AND b0 = B.card)!
    obtain ⟨y0, hy0B, hy0N4⟩ := hn4B
    obtain ⟨x0, hx0y0, hx0w4⟩ := hN4_adj y0 hy0N4
    have hs0_or_b0 : s0 = 5 ∨ (4 ≤ s0 ∧ b0 = B.card) := by
      by_cases hx0S : x0 ∈ S5
      · right; refine ⟨?_, ?_⟩
        · have hsub : S5.erase x0 ⊆ S5.filter (fun v => w v = 0) := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, by
            have := h2p4 x0 y0 a hx0y0 (hcomp a (Finset.mem_of_mem_erase ha) y0 hy0B).symm (Finset.mem_erase.mp ha).1.symm
            omega⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx0S, hS5] at this; exact this
        · have hB0 : B.filter (fun v => w v = 0) = B := Finset.filter_true_of_mem fun y hy =>
            hoj4 x0 (by rw [hK2_eq]; exact Finset.mem_union_left _ hx0S) y (by rw [hK2_eq]; exact Finset.mem_union_right _ hy) (hcomp x0 hx0S y hy) hx0w4
          simp [b0, hB0]
      · left
        have hS5_w0 : ∀ a ∈ S5, w a = 0 := fun a ha => by
          have := h2p4 x0 y0 a hx0y0 (hcomp a ha y0 hy0B).symm (fun h => hx0S (h ▸ ha))
          omega
        have : S5.filter (fun v => w v = 0) = S5 := Finset.filter_true_of_mem hS5_w0
        simp [s0, this, hS5]
    have hsum1_0 : (s0 + b0) * (cn - ds4) ≤ ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
      have hc0 : (K2.filter fun v => w v = 0).card = s0 + b0 := by
        rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
      have hle : cn - ds4 ≤ cn - ds3 := by rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
      calc (s0 + b0) * (cn - ds4) = ∑ _v ∈ K2.filter (fun v => w v = 0), (cn - ds4) := by simp [hc0]
        _ ≤ ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := Finset.sum_le_sum fun v hv => by
            have := (hu1_lb v (Finset.mem_filter.mp hv).1).1 (Finset.mem_filter.mp hv).2; split_ifs at this <;> omega
    have hsum1_1 : (s1 + b1) * (cn - 10000 - ds4) ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
      have hle : cn - 10000 - ds4 ≤ cn - 10000 - ds3 := by rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
      calc (s1 + b1) * (cn - 10000 - ds4) = ∑ _v ∈ K2.filter (fun v => w v = 1), (cn - 10000 - ds4) := by simp [hK1_c]
        _ ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := Finset.sum_le_sum fun v hv => by
            have := (hu1_lb v (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2; split_ifs at this <;> omega
    unfold phi2 at hphi_gt
    exact arith_714_5_big_n4 cn ds4 ds3 B0 B1 B.card (bipEdgesIn R K2)
      ((K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) (∑ v ∈ K2, u2 v)
      (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) (∑ v ∈ K2.filter (fun v => w v = 1), u1 v)
      s0 s1 s2 b0 b1 b2 d0 d1 S34.card S24.card S2r.card E4.card
      hreg hB13 hB19 heK2 hmax2_le hs_sum hb_sum hb_zh hs0_or_b0 hphi_gt hsum_u2 hsum_u2_0 hsum_u2_1
      hsum1_0 hsum1_1 hd01_le hd1_le hd01_loc hd1_loc hS24_3E (fun h => hK01_c ▸ hdisj_K01 h) (fun h => hK1_c ▸ h4S34 h)
  · -- NO y in B is in N4! So every y in B gets cn - ds3 (for w=0) or cn - 10000 - ds3 (for w=1)!
    push_neg at hn4B
    have hsum1_0 : s0 * (cn - ds4) + b0 * (cn - ds3) ≤ ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
      rw [hK2_eq, Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
      have hle : cn - ds4 ≤ cn - ds3 := by rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
      have hS : s0 * (cn - ds4) ≤ ∑ v ∈ S5.filter (fun v => w v = 0), u1 v :=
        (by simp [s0] : s0 * (cn - ds4) = ∑ _v ∈ S5.filter (fun v => w v = 0), (cn - ds4)).trans_le (Finset.sum_le_sum fun v hv => by
          have := (hu1_lb v (by rw [hK2_eq]; exact Finset.mem_union_left _ (Finset.mem_filter.mp hv).1)).1 (Finset.mem_filter.mp hv).2; split_ifs at this <;> omega)
      have hB : b0 * (cn - ds3) ≤ ∑ v ∈ B.filter (fun v => w v = 0), u1 v :=
        (by simp [b0] : b0 * (cn - ds3) = ∑ _v ∈ B.filter (fun v => w v = 0), (cn - ds3)).trans_le (Finset.sum_le_sum fun v hv => by
          have hvB := (Finset.mem_filter.mp hv).1
          have := (hu1_lb v (by rw [hK2_eq]; exact Finset.mem_union_right _ hvB)).1 (Finset.mem_filter.mp hv).2
          simp [hn4B v hvB] at this; omega)
      omega
    have hsum1_1 : s1 * (cn - 10000 - ds4) + b1 * (cn - 10000 - ds3) ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
      rw [hK2_eq, Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
      have hle : cn - 10000 - ds4 ≤ cn - 10000 - ds3 := by rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
      have hS : s1 * (cn - 10000 - ds4) ≤ ∑ v ∈ S5.filter (fun v => w v = 1), u1 v :=
        (by simp [s1] : s1 * (cn - 10000 - ds4) = ∑ _v ∈ S5.filter (fun v => w v = 1), (cn - 10000 - ds4)).trans_le (Finset.sum_le_sum fun v hv => by
          have := (hu1_lb v (by rw [hK2_eq]; exact Finset.mem_union_left _ (Finset.mem_filter.mp hv).1)).2 (Finset.mem_filter.mp hv).2; split_ifs at this <;> omega)
      have hB : b1 * (cn - 10000 - ds3) ≤ ∑ v ∈ B.filter (fun v => w v = 1), u1 v :=
        (by simp [b1] : b1 * (cn - 10000 - ds3) = ∑ _v ∈ B.filter (fun v => w v = 1), (cn - 10000 - ds3)).trans_le (Finset.sum_le_sum fun v hv => by
          have hvB := (Finset.mem_filter.mp hv).1
          have := (hu1_lb v (by rw [hK2_eq]; exact Finset.mem_union_right _ hvB)).2 (Finset.mem_filter.mp hv).2
          simp [hn4B v hvB] at this; omega)
      omega
    unfold phi2 at hphi_gt
    exact arith_714_5_big_no cn ds4 ds3 B0 B1 B.card (bipEdgesIn R K2)
      ((K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) (∑ v ∈ K2, u2 v)
      (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) (∑ v ∈ K2.filter (fun v => w v = 1), u1 v)
      s0 s1 s2 b0 b1 b2 d0 d1 S34.card S24.card S2r.card E4.card
      hreg hB13 hB19 heK2 hmax2_le hs_sum hb_sum hb_zh hphi_gt hsum_u2 hsum_u2_0 hsum_u2_1
      hsum1_0 hsum1_1 hd01_le hd1_le hd01_loc hd1_loc hS24_3E (fun h => hK01_c ▸ hdisj_K01 h) (fun h => hK1_c ▸ h4S34 h)
private lemma arith_714_6_big_s5 (cn ds4 ds3 B0 B1 Bc eK m2 su2 u10 u11 s0 s1 s2 b0 b1 b2 d0 d1 k4 s34 s24 s2r e4 : ℕ)
    (hreg : (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) ∨
            (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ B0 = 69951 ∧ B1 = 0))
    (hB9 : 9 ≤ Bc) (hB19 : Bc ≤ 19) (heK : eK ≤ 6 * Bc) (hm2 : m2 ≤ 2 * cn)
    (hs : s0 + s1 + s2 = 6) (hb : b0 + b1 + b2 = Bc) (hb0 : Bc - 1 ≤ b0) (hzs : s2 = 0 ∨ s1 + s2 ≤ 1)
    (hs05 : 5 ≤ s0) (hk4 : k4 ≤ s0 + b0)
    (hphi : su2 - m2 < 10000 * eK)
    (hsu2 : (u10 - d0) + (u11 - d1) + (s2 + b2) * 40001 ≤ su2)
    (hu1 : (s1 + b1) * 40001 ≤ u11 - d1)
    (hu10 : (s0 + b0) * (cn - ds3) - k4 * (ds4 - ds3) ≤ u10)
    (hd01 : d0 + d1 ≤ B0 + B1) (hd1 : d1 ≤ B1)
    (h20a : cn = 59217 → d0 + d1 ≤ 10000 * s34 + 4451 * s24 + 1176 * s2r)
    (h20b : cn = 59217 → s0 + s1 + b0 + b1 + s34 + s24 + s2r + e4 ≤ 37 ∧ s24 ≤ 3 * e4 ∧ s34 ≤ 7)
    (hhia : cn = 58378 → d0 ≤ 9993 * s34 + 1623 * s24)
    (hhib : cn = 58378 → k4 ≤ 2 * (e4 + s34) ∧ 5 * s34 + 3 * e4 ≤ 37 ∧ s0 + b0 + e4 + s34 + s24 ≤ 37)
    (hu11_hi : cn = 58378 → (s1 + b1) * (cn - 10000 - ds3) ≤ u11)
    (heK_no22 : cn = 58378 → 1 ≤ s2 → 1 ≤ b2 → eK ≤ 6 * Bc - 1) : False := by
  have hphi' : su2 < 10000 * eK + m2 := lt_of_le_of_lt le_tsub_add (Nat.add_lt_add_right hphi m2)
  have hu10' : u10 ≤ (u10 - d0) + d0 := le_tsub_add
  have hu11' : u11 ≤ (u11 - d1) + d1 := le_tsub_add
  have hu10_lin : (s0 + b0) * (cn - ds3) ≤ u10 + k4 * (ds4 - ds3) := le_tsub_add.trans (Nat.add_le_add_right hu10 _)
  have hb0' : Bc ≤ b0 + 1 := le_tsub_add.trans (Nat.add_le_add_right hb0 1)
  rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases hzs with hz | hz <;>
      linarith only [hphi', hsu2, hu1, hu10', hu10_lin, hd01, hd1, heK, hm2, hs, hb, hb0', hs05, hk4, hB9, hB19, hz]
  · have h1 := h20a rfl; have ⟨h2a, h2b, h2c⟩ := h20b rfl
    rcases hzs with hz | hz <;>
      linarith only [hphi', hsu2, hu1, hu10', hu10_lin, hd01, hd1, heK, hm2, hs, hb, hb0', hs05, hk4, hB9, hB19, h1, h2a, h2b, h2c, hz]
  · have h1 := hhia rfl; have ⟨h2a, h2b, h2c⟩ := hhib rfl; have h3 := hu11_hi rfl
    have hs34_7 : s34 ≤ 7 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (by linarith only [h2b] : 5 * s34 < 5 * 8))
    by_cases h22 : 1 ≤ s2 ∧ 1 ≤ b2
    · have heK' : eK + 1 ≤ 6 * Bc := by
        have h := heK_no22 rfl h22.1 h22.2
        have hsub : 6 * Bc - 1 + 1 = 6 * Bc := Nat.sub_add_cancel (by linarith only [hB9])
        linarith only [h, hsub]
      rcases hzs with hz | hz <;>
        linarith only [hphi', hsu2, hu1, hu10', hu11', hu10_lin, h3, hd01, hd1, heK', hm2, hs, hb, hb0', hs05, hk4, hB9, hB19, h1, h2a, h2b, h2c, hs34_7, h22.1, h22.2, hz]
    · have h0 : s2 = 0 ∨ b2 = 0 := by clear hphi hphi' hsu2 hu1 hu10 hu10' hu11' hu10_lin hd01 hd1 hhia hhib hu11_hi heK_no22 h1 h2a h2b h2c h3; omega
      rcases h0 with h0 | h0 <;> rcases hzs with hz | hz <;>
        linarith only [hphi', hsu2, hu1, hu10', hu11', hu10_lin, h3, hd01, hd1, heK, hm2, hs, hb, hb0', hs05, hk4, hB9, hB19, h1, h2a, h2b, h2c, hs34_7, h0, hz]
private lemma arith_714_6_big_s1 (cn ds4 ds3 B0 B1 Bc eK m2 su2 u10 u11 s0 s1 s2 b0 b1 b2 d0 d1 s34 s24 s2r e4 : ℕ)
    (hreg : (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) ∨
            (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ B0 = 69951 ∧ B1 = 0))
    (hB9 : 9 ≤ Bc) (hB19 : Bc ≤ 19) (heK : eK ≤ 6 * Bc) (hm2 : m2 ≤ 2 * cn)
    (hs : s0 + s1 + s2 = 6) (hb : b0 + b1 + b2 = Bc) (hb0 : Bc - 1 ≤ b0) (hzs : s2 = 0 ∨ s1 + s2 ≤ 1)
    (hs12 : 2 ≤ s1)
    (hphi : su2 - m2 < 10000 * eK)
    (hsu2 : (u10 - d0) + (u11 - d1) + (s2 + b2) * 40001 ≤ su2)
    (hu1 : (s1 + b1) * 40001 ≤ u11 - d1)
    (hu10 : s0 * (cn - ds4) + b0 * (cn - ds3) ≤ u10)
    (hu11 : (s1 + b1) * (if cn = 58378 then cn - 10000 - ds3 else cn - 10000 - ds4) ≤ u11)
    (hd01 : d0 + d1 ≤ B0 + B1) (hd1 : d1 ≤ B1)
    (h20a : cn = 59217 → d0 + d1 ≤ 10000 * s34 + 4451 * s24 + 1176 * s2r)
    (h20b : cn = 59217 → d1 ≤ 1176 * s2r)
    (h20c : cn = 59217 → s0 + s1 + b0 + b1 + s34 + s24 + s2r + e4 ≤ 37 ∧ s24 ≤ 3 * e4 ∧ s34 ≤ 7) : False := by
  have hphi' : su2 < 10000 * eK + m2 := lt_of_le_of_lt le_tsub_add (Nat.add_lt_add_right hphi m2)
  have hu10' : u10 ≤ (u10 - d0) + d0 := le_tsub_add
  have hu11' : u11 ≤ (u11 - d1) + d1 := le_tsub_add
  have hb0' : Bc ≤ b0 + 1 := le_tsub_add.trans (Nat.add_le_add_right hb0 1)
  rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [show (60271 : ℕ) ≠ 58378 by decide, ↓reduceIte] at hu11
    rcases hzs with hz | hz <;>
      linarith only [hphi', hsu2, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hb0', hs12, hB9, hB19, hz]
  · simp only [show (59217 : ℕ) ≠ 58378 by decide, ↓reduceIte] at hu11
    have h1 := h20a rfl; have h2 := h20b rfl; have ⟨h3a, h3b, h3c⟩ := h20c rfl
    rcases hzs with hz | hz <;>
      linarith only [hphi', hsu2, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hb0', hs12, hB9, hB19, h1, h2, h3a, h3b, h3c, hz]
  · simp only [↓reduceIte] at hu11
    rcases hzs with hz | hz <;>
      linarith only [hphi', hsu2, hu1, hu10', hu11', hu10, hu11, hd01, hd1, heK, hm2, hs, hb, hb0', hs12, hB9, hB19, hz]
set_option maxHeartbeats 800000 in
lemma close_714_6_big {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w u1 u2 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4)
    (hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0)
    (hzh6 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0)
    (cn ds4 ds3 B0 B1 : ℕ)
    (hreg : (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) ∨
            (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ B0 = 69951 ∧ B1 = 0))
    {K2 S6 B N4 E4 S34 S24 S2r : Finset (Fin 19 ⊕ Fin 18)}
    (hK2_eq : K2 = S6 ∪ B) (hdisj_SB : Disjoint S6 B) (hS6 : S6.card = 6) (hB9 : 9 ≤ B.card) (hB19 : B.card ≤ 19)
    (hside : (∀ a ∈ S6, a.isLeft) ∧ (∀ y ∈ B, y.isRight) ∨ (∀ a ∈ S6, a.isRight) ∧ (∀ y ∈ B, y.isLeft))
    (hdegB : ∀ y ∈ B, 5 ≤ (S6.filter (R.Adj y)).card)
    (hdegA : ∀ a ∈ S6, 5 ≤ (B.filter (R.Adj a)).card)
    (hN4_adj : ∀ y ∈ N4, ∃ x, R.Adj x y ∧ w x = 4)
    (hu1_lb : ∀ v ∈ K2, (w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                         (w v = 1 → (if cn = 58378 then cn - 10000 - ds3 else if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v))
    (hu2_ge : ∀ v ∈ K2, 40001 ≤ u2 v) (hu2_le_u1 : ∀ v ∈ K2, u2 v ≤ u1 v) (hu2_le_cn : ∀ v ∈ K2, u2 v ≤ cn)
    (hd01_le : (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ B0 + B1)
    (hd1_le : ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ B1)
    (hd01_20 : cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card)
    (hd1_20 : cn = 59217 → ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ 1176 * S2r.card)
    (h20_disj : cn = 59217 → (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4.card ≤ 37 ∧ S24.card ≤ 3 * E4.card ∧ S34.card ≤ 7)
    (hd0_hi : cn = 58378 → ∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v) ≤ 9993 * S34.card + 1623 * S24.card)
    (hhi_disj : cn = 58378 → ((K2.filter fun v => w v = 0) ∩ N4).card ≤ 2 * (E4.card + S34.card) ∧ 5 * S34.card + 3 * E4.card ≤ 37 ∧ (K2.filter fun v => w v = 0).card + E4.card + S34.card + S24.card ≤ 37)
    (hno22_hi : cn = 58378 → ∀ u ∈ K2, ∀ v ∈ K2, R.Adj u v → 2 ≤ w u → 2 ≤ w v → False)
    (hphi_gt : phi2 K2 u2 < 10000 * bipEdgesIn R K2) : False := by
  classical
  have heK2 : bipEdgesIn R K2 ≤ 6 * B.card := by
    unfold bipEdgesIn
    have hsub : (Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆
        (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K2) ×ˢ (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K2) := by
      intro p hp; rw [Finset.mem_filter] at hp; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]; exact ⟨⟨Finset.mem_univ _, hp.2.1⟩, ⟨Finset.mem_univ _, hp.2.2.1⟩⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_product] at hc
    have hL : (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K2).card = (K2.filter fun v => v.isLeft).card :=
      Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inr _ => simp at hv)
    have hR : (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K2).card = (K2.filter fun v => v.isRight).card :=
      Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inl _ => simp at hv)
    rcases hside with ⟨hSL, hBR⟩ | ⟨hSR, hBL⟩
    · have h1 : K2.filter (fun v => v.isLeft) = S6 := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hL⟩ => h.resolve_right fun hvB => by have := hBR v hvB; cases v <;> simp at hL this, fun h => ⟨Or.inl h, hSL v h⟩⟩
      have h2 : K2.filter (fun v => v.isRight) = B := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hR⟩ => h.resolve_left fun hvS => by have := hSL v hvS; cases v <;> simp at hR this, fun h => ⟨Or.inr h, hBR v h⟩⟩
      rw [h1, hS6] at hL; rw [h2] at hR; rw [hL, hR] at hc; exact hc
    · have h1 : K2.filter (fun v => v.isRight) = S6 := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hR⟩ => h.resolve_right fun hvB => by have := hBL v hvB; cases v <;> simp at hR this, fun h => ⟨Or.inl h, hSR v h⟩⟩
      have h2 : K2.filter (fun v => v.isLeft) = B := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hL⟩ => h.resolve_left fun hvS => by have := hSR v hvS; cases v <;> simp at hL this, fun h => ⟨Or.inr h, hBL v h⟩⟩
      rw [h1, hS6] at hR; rw [h2] at hL; rw [hL, hR, mul_comm] at hc; exact hc
  have hmax2_le : (K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0 ≤ 2 * cn := by
    cases hm : (K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max with
    | bot => change 0 ≤ 2 * cn; omega
    | coe m =>
      change m ≤ 2 * cn
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      rw [Finset.mem_offDiag] at hp
      have := hu2_le_cn p.1 hp.1; have := hu2_le_cn p.2 hp.2.1; omega
  have hP12_B_raw := paths_len12_6_big_714 hdisj_SB hS6 hB9 hdegB hdegA
  have hP12_B : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j := fun u hu v hv hne j hj1 hj2 => by
    by_cases hj6 : j = 6
    · subst hj6; exact hP12_B_raw u hu v hv hne
    · obtain ⟨P, hPp, hPl⟩ := paths_len10_6_big_714 S6 B hdisj_SB hS6 hB9 hB19 hdegB u v hu hv hne (j - 1) (by omega)
      exact ⟨P, hPp, by omega⟩
  let s0 := (S6.filter fun v => w v = 0).card; let s1 := (S6.filter fun v => w v = 1).card; let s2 := (S6.filter fun v => 2 ≤ w v).card
  let b0 := (B.filter fun v => w v = 0).card; let b1 := (B.filter fun v => w v = 1).card; let b2 := (B.filter fun v => 2 ≤ w v).card
  have hs_sum : s0 + s1 + s2 = 6 := by
    have h1 : (S6.filter fun v => w v = 0) ∪ (S6.filter fun v => w v = 1) ∪ (S6.filter fun v => 2 ≤ w v) = S6 := by ext v; by_cases hv : v ∈ S6 <;> simp [hv]; omega
    have hd1 : Disjoint (S6.filter fun v => w v = 0) (S6.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hd2 : Disjoint ((S6.filter fun v => w v = 0) ∪ (S6.filter fun v => w v = 1)) (S6.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hS6] at this; exact this
  have hb_sum : b0 + b1 + b2 = B.card := by
    have h1 : (B.filter fun v => w v = 0) ∪ (B.filter fun v => w v = 1) ∪ (B.filter fun v => 2 ≤ w v) = B := by ext v; by_cases hv : v ∈ B <;> simp [hv]; omega
    have hd1 : Disjoint (B.filter fun v => w v = 0) (B.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hd2 : Disjoint ((B.filter fun v => w v = 0) ∪ (B.filter fun v => w v = 1)) (B.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    have := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at this; exact this
  have hb0_ge : B.card - 1 ≤ b0 := by
    have hle1 : (B.filter fun v => 1 ≤ w v).card ≤ 1 := by
      by_contra hgt; push_neg at hgt
      obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hgt
      have huB := (Finset.mem_filter.mp hu).1; have huw := (Finset.mem_filter.mp hu).2
      have hvB := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
      have := hzh6 u v hne (hP12_B u huB v hvB hne)
      have h0 : [4, 0, 0, 0, 0].getD (w u) 0 = 0 := by
        cases hwu : w u with | zero => omega | succ k => cases k with | zero => rfl | succ k2 => cases k2 with | zero => rfl | succ k3 => cases k3 with | zero => rfl | succ k4 => cases k4 with | zero => rfl | succ _ => rfl
      omega
    have hcomp : b0 + (B.filter fun v => 1 ≤ w v).card = B.card := by
      have : B.filter (fun v => 1 ≤ w v) = B.filter (fun v => ¬ w v = 0) := by ext v; by_cases hv : v ∈ B <;> simp [hv]; constructor <;> omega
      rw [this, Finset.card_filter_add_card_filter_not]
    omega
  have hP10_S6 := paths_4_10_S6_714 hdisj_SB hS6 hB9 hdegB hdegA
  have hs_zh : s2 = 0 ∨ s1 + s2 ≤ 1 := by
    by_cases h2 : s2 = 0; · exact Or.inl h2
    right; obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (S6.filter fun v => 2 ≤ w v).card)
    have hu0S := (Finset.mem_filter.mp hu0).1; have hu0w := (Finset.mem_filter.mp hu0).2
    have hsub : S6.filter (fun v => 1 ≤ w v) ⊆ {u0} := by
      intro v hv; rw [Finset.mem_singleton]; by_contra hne
      have hvS := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
      have := hzh5 u0 v (Ne.symm hne) (hP10_S6 u0 hu0S v hvS (Ne.symm hne))
      have h0 : [4, 1, 0, 0, 0].getD (w u0) 0 = 0 := by
        cases hwu : w u0 with | zero => omega | succ k => cases k with | zero => omega | succ k2 => cases k2 with | zero => rfl | succ k3 => cases k3 with | zero => rfl | succ k4 => cases k4 with | zero => rfl | succ _ => rfl
      omega
    have h1 : (S6.filter fun v => w v = 1) ∪ (S6.filter fun v => 2 ≤ w v) = S6.filter (fun v => 1 ≤ w v) := by ext v; by_cases hv : v ∈ S6 <;> simp [hv]; constructor <;> omega
    have hd : Disjoint (S6.filter fun v => w v = 1) (S6.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hc := congrArg Finset.card h1; rw [Finset.card_union_of_disjoint hd] at hc
    have := (Finset.card_le_card hsub).trans (by simp : ({u0} : Finset _).card ≤ 1); omega
  let d0 := ∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)
  let d1 := ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)
  have hK0_c : (K2.filter fun v => w v = 0).card = s0 + b0 := by
    rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
  have hK1_c : (K2.filter fun v => w v = 1).card = s1 + b1 := by
    rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
  have hK01_c : (K2.filter fun v => w v ≤ 1).card = s0 + s1 + b0 + b1 := by
    have : K2.filter (fun v => w v ≤ 1) = (K2.filter fun v => w v = 0) ∪ (K2.filter fun v => w v = 1) := by ext v; by_cases hv : v ∈ K2 <;> simp [hv]; constructor <;> omega
    rw [this, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega)]; omega
  have hsum_u2 :
      (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) - d0 +
      ((∑ v ∈ K2.filter (fun v => w v = 1), u1 v) - d1) +
      (s2 + b2) * 40001 ≤ ∑ v ∈ K2, u2 v := by
    have hK2p : K2 = (K2.filter fun v => w v = 0) ∪ (K2.filter fun v => w v = 1) ∪ (K2.filter fun v => 2 ≤ w v) := by ext v; by_cases hv : v ∈ K2 <;> simp [hv]; omega
    have hd1 : Disjoint (K2.filter fun v => w v = 0) (K2.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have hd2 : Disjoint ((K2.filter fun v => w v = 0) ∪ (K2.filter fun v => w v = 1)) (K2.filter fun v => 2 ≤ w v) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; rcases h1 with h | h <;> omega
    conv_rhs => rw [hK2p, Finset.sum_union hd2, Finset.sum_union hd1]
    have h0 : (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) - d0 = ∑ v ∈ K2.filter (fun v => w v = 0), u2 v := by
      have hadd : (∑ v ∈ K2.filter (fun v => w v = 0), u2 v) + d0 = ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
      exact Nat.sub_eq_of_eq_add hadd.symm
    have h1 : (∑ v ∈ K2.filter (fun v => w v = 1), u1 v) - d1 = ∑ v ∈ K2.filter (fun v => w v = 1), u2 v := by
      have hadd : (∑ v ∈ K2.filter (fun v => w v = 1), u2 v) + d1 = ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
      exact Nat.sub_eq_of_eq_add hadd.symm
    have h2 : (s2 + b2) * 40001 ≤ ∑ v ∈ K2.filter (fun v => 2 ≤ w v), u2 v := by
      have hc2 : (K2.filter fun v => 2 ≤ w v).card = s2 + b2 := by
        rw [hK2_eq, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
      calc (s2 + b2) * 40001 = ∑ _v ∈ K2.filter (fun v => 2 ≤ w v), 40001 := by simp [hc2]
        _ ≤ ∑ v ∈ K2.filter (fun v => 2 ≤ w v), u2 v := Finset.sum_le_sum fun v hv => hu2_ge v (Finset.mem_filter.mp hv).1
    rw [h0, h1]; exact Nat.add_le_add_left h2 _
  have hsum_u2_1 : (s1 + b1) * 40001 ≤ (∑ v ∈ K2.filter (fun v => w v = 1), u1 v) - d1 := by
    have hadd : (∑ v ∈ K2.filter (fun v => w v = 1), u2 v) + d1 = ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.add_sub_of_le (hu2_le_u1 v (Finset.mem_filter.mp hv).1)
    have hge : (s1 + b1) * 40001 ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u2 v :=
      (by simp [hK1_c] : (s1 + b1) * 40001 = ∑ _v ∈ K2.filter (fun v => w v = 1), 40001).trans_le (Finset.sum_le_sum fun v hv => hu2_ge v (Finset.mem_filter.mp hv).1)
    exact Nat.le_sub_of_add_le (by rw [← hadd]; exact Nat.add_le_add_right hge d1)
  by_cases hs0_5 : 5 ≤ s0
  · let k4 := ((K2.filter fun v => w v = 0) ∩ N4).card
    have hk4_le : k4 ≤ s0 + b0 := (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    have hsum1_0_exact : (s0 + b0) * (cn - ds3) - k4 * (ds4 - ds3) ≤ ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
      have hpart : K2.filter (fun v => w v = 0) = ((K2.filter fun v => w v = 0) ∩ N4) ∪ ((K2.filter fun v => w v = 0) \ N4) := by
        ext v; by_cases hv : v ∈ K2.filter (fun v => w v = 0) <;> by_cases h4 : v ∈ N4 <;> simp [hv, h4]
      have hdisj : Disjoint ((K2.filter fun v => w v = 0) ∩ N4) ((K2.filter fun v => w v = 0) \ N4) :=
        Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hc : k4 + ((K2.filter fun v => w v = 0) \ N4).card = s0 + b0 := by
        have := congrArg Finset.card hpart; rw [Finset.card_union_of_disjoint hdisj, hK0_c] at this; omega
      rw [hpart, Finset.sum_union hdisj]
      have h1 : k4 * (cn - ds4) ≤ ∑ v ∈ (K2.filter fun v => w v = 0) ∩ N4, u1 v :=
        (by simp [k4] : k4 * (cn - ds4) = ∑ _v ∈ (K2.filter fun v => w v = 0) ∩ N4, (cn - ds4)).trans_le (Finset.sum_le_sum fun v hv => by
          have := (hu1_lb v (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1).1 (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
          simp [(Finset.mem_inter.mp hv).2] at this; omega)
      have h2 : ((K2.filter fun v => w v = 0) \ N4).card * (cn - ds3) ≤ ∑ v ∈ (K2.filter fun v => w v = 0) \ N4, u1 v :=
        (by simp : ((K2.filter fun v => w v = 0) \ N4).card * (cn - ds3) = ∑ _v ∈ (K2.filter fun v => w v = 0) \ N4, (cn - ds3)).trans_le (Finset.sum_le_sum fun v hv => by
          have := (hu1_lb v (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1).1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
          simp [(Finset.mem_sdiff.mp hv).2] at this; omega)
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
    have hsum1_1_hi : cn = 58378 → (s1 + b1) * (cn - 10000 - ds3) ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := fun hhi =>
      (by simp [hK1_c] : (s1 + b1) * (cn - 10000 - ds3) = ∑ _v ∈ K2.filter (fun v => w v = 1), (cn - 10000 - ds3)).trans_le (Finset.sum_le_sum fun v hv => by
        have := (hu1_lb v (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2; simp [hhi] at this; omega)
    have heK2_no22 : cn = 58378 → 1 ≤ s2 → 1 ≤ b2 → bipEdgesIn R K2 ≤ 6 * B.card - 1 := fun hhi hs2 hb2 => by
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (S6.filter fun v => 2 ≤ w v).card)
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter fun v => 2 ≤ w v).card)
      have ha0S := (Finset.mem_filter.mp ha0).1; have ha0w := (Finset.mem_filter.mp ha0).2
      have hy0B := (Finset.mem_filter.mp hy0).1; have hy0w := (Finset.mem_filter.mp hy0).2
      have ha0K : a0 ∈ K2 := by rw [hK2_eq]; exact Finset.mem_union_left _ ha0S
      have hy0K : y0 ∈ K2 := by rw [hK2_eq]; exact Finset.mem_union_right _ hy0B
      have hna : ¬ R.Adj a0 y0 := fun h => hno22_hi hhi a0 ha0K y0 hy0K h ha0w hy0w
      unfold bipEdgesIn
      let Eset := Finset.univ.filter fun p : Fin 19 × Fin 18 => Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ R.Adj (Sum.inl p.1) (Sum.inr p.2)
      let Pset := (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K2) ×ˢ (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K2)
      have hsub : Eset ⊆ Pset := fun p hp => by rw [Finset.mem_filter] at hp; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]; exact ⟨⟨Finset.mem_univ _, hp.2.1⟩, ⟨Finset.mem_univ _, hp.2.2.1⟩⟩
      have hmiss : ∃ p ∈ Pset, p ∉ Eset := by
        rcases hside with ⟨hSL, hBR⟩ | ⟨hSR, hBL⟩
        · cases ha : a0 with
          | inr _ => have := hSL a0 ha0S; rw [ha] at this; simp at this
          | inl x => cases hy : y0 with
            | inl _ => have := hBR y0 hy0B; rw [hy] at this; simp at this
            | inr y => exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ ha0K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hy0K⟩⟩, fun hm => hna (by rw [ha, hy]; exact (Finset.mem_filter.mp hm).2.2.2)⟩
        · cases hy : y0 with
          | inr _ => have := hBL y0 hy0B; rw [hy] at this; simp at this
          | inl x => cases ha : a0 with
            | inl _ => have := hSR a0 ha0S; rw [ha] at this; simp at this
            | inr y => exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hy0K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ ha0K⟩⟩, fun hm => hna (by rw [ha, hy]; exact (Finset.mem_filter.mp hm).2.2.2.symm)⟩
      obtain ⟨p0, hp0P, hp0nE⟩ := hmiss
      have hlt : Eset.card < Pset.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hp0nE (h ▸ hp0P)⟩)
      have hPcard : Pset.card = 6 * B.card := by
        rw [Finset.card_product]
        have hL : (Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K2).card = (K2.filter fun v => v.isLeft).card :=
          Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inr _ => simp at hv)
        have hR : (Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K2).card = (K2.filter fun v => v.isRight).card :=
          Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩ | inl _ => simp at hv)
        rcases hside with ⟨hSL, hBR⟩ | ⟨hSR, hBL⟩
        · have h1 : K2.filter (fun v => v.isLeft) = S6 := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hL⟩ => h.resolve_right fun hvB => by have := hBR v hvB; cases v <;> simp at hL this, fun h => ⟨Or.inl h, hSL v h⟩⟩
          have h2 : K2.filter (fun v => v.isRight) = B := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hR⟩ => h.resolve_left fun hvS => by have := hSL v hvS; cases v <;> simp at hR this, fun h => ⟨Or.inr h, hBR v h⟩⟩
          rw [hL, hR, h1, h2, hS6]
        · have h1 : K2.filter (fun v => v.isRight) = S6 := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hR⟩ => h.resolve_right fun hvB => by have := hBL v hvB; cases v <;> simp at hR this, fun h => ⟨Or.inl h, hSR v h⟩⟩
          have h2 : K2.filter (fun v => v.isLeft) = B := by ext v; rw [hK2_eq]; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun ⟨h, hL⟩ => h.resolve_left fun hvS => by have := hSR v hvS; cases v <;> simp at hL this, fun h => ⟨Or.inr h, hBL v h⟩⟩
          rw [hL, hR, h1, h2, hS6, mul_comm]
      change Eset.card ≤ 6 * B.card - 1; omega
    unfold phi2 at hphi_gt
    exact arith_714_6_big_s5 cn ds4 ds3 B0 B1 B.card (bipEdgesIn R K2)
      ((K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) (∑ v ∈ K2, u2 v)
      (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) (∑ v ∈ K2.filter (fun v => w v = 1), u1 v)
      s0 s1 s2 b0 b1 b2 d0 d1 k4 S34.card S24.card S2r.card E4.card
      hreg hB9 hB19 heK2 hmax2_le hs_sum hb_sum hb0_ge hs_zh hs0_5 hk4_le hphi_gt hsum_u2 hsum_u2_1
      hsum1_0_exact hd01_le hd1_le hd01_20 (fun h => by have := h20_disj h; rw [hK01_c] at this; exact this)
      hd0_hi (fun h => by have := hhi_disj h; rw [hK0_c] at this; exact this) hsum1_1_hi heK2_no22
  · -- s1 >= 2 (since s0 < 5 and hs_zh => s2 = 0 and s0 + s1 = 6)!
    have hs1_2 : 2 ≤ s1 := by omega
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S6.filter fun v => w v = 1).card)
    have ha1S := (Finset.mem_filter.mp ha1).1; have ha1w := (Finset.mem_filter.mp ha1).2
    have ha2S := (Finset.mem_filter.mp ha2).1; have ha2w := (Finset.mem_filter.mp ha2).2
    have hB_noN4 : ∀ y ∈ B, y ∉ N4 := by
      intro y hy hyN4
      obtain ⟨x0, hx0y, hx0w⟩ := hN4_adj y hyN4
      have hhit : R.Adj y a1 ∨ R.Adj y a2 := by
        by_contra hno; push_neg at hno
        have hsub : S6.filter (R.Adj y) ⊆ (S6.erase a1).erase a2 := fun a ha =>
          Finset.mem_erase.mpr ⟨fun h => hno.2 (h ▸ (Finset.mem_filter.mp ha).2), Finset.mem_erase.mpr ⟨fun h => hno.1 (h ▸ (Finset.mem_filter.mp ha).2), (Finset.mem_filter.mp ha).1⟩⟩
        have := (hdegB y hy).trans (Finset.card_le_card hsub)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2S⟩), Finset.card_erase_of_mem ha1S, hS6] at this; omega
      rcases hhit with h1 | h2
      · have hne : x0 ≠ a1 := fun h => by rw [h, ha1w] at hx0w; omega
        have := h2p4 x0 y a1 hx0y h1 hne; omega
      · have hne : x0 ≠ a2 := fun h => by rw [h, ha2w] at hx0w; omega
        have := h2p4 x0 y a2 hx0y h2 hne; omega
    have hsum1_0 : s0 * (cn - ds4) + b0 * (cn - ds3) ≤ ∑ v ∈ K2.filter (fun v => w v = 0), u1 v := by
      rw [hK2_eq, Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SB)]
      have hle : cn - ds4 ≤ cn - ds3 := by rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
      have hS : s0 * (cn - ds4) ≤ ∑ v ∈ S6.filter (fun v => w v = 0), u1 v :=
        (by simp [s0] : s0 * (cn - ds4) = ∑ _v ∈ S6.filter (fun v => w v = 0), (cn - ds4)).trans_le (Finset.sum_le_sum fun v hv => by
          have := (hu1_lb v (by rw [hK2_eq]; exact Finset.mem_union_left _ (Finset.mem_filter.mp hv).1)).1 (Finset.mem_filter.mp hv).2; split_ifs at this <;> omega)
      have hB : b0 * (cn - ds3) ≤ ∑ v ∈ B.filter (fun v => w v = 0), u1 v :=
        (by simp [b0] : b0 * (cn - ds3) = ∑ _v ∈ B.filter (fun v => w v = 0), (cn - ds3)).trans_le (Finset.sum_le_sum fun v hv => by
          have hvB := (Finset.mem_filter.mp hv).1
          have := (hu1_lb v (by rw [hK2_eq]; exact Finset.mem_union_right _ hvB)).1 (Finset.mem_filter.mp hv).2
          simp [hB_noN4 v hvB] at this; omega)
      omega
    have hsum1_1 : (s1 + b1) * (if cn = 58378 then cn - 10000 - ds3 else cn - 10000 - ds4) ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := by
      have hle : cn - 10000 - ds4 ≤ cn - 10000 - ds3 := by rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega
      calc (s1 + b1) * (if cn = 58378 then cn - 10000 - ds3 else cn - 10000 - ds4) =
            ∑ _v ∈ K2.filter (fun v => w v = 1), (if cn = 58378 then cn - 10000 - ds3 else cn - 10000 - ds4) := by simp [hK1_c]
        _ ≤ ∑ v ∈ K2.filter (fun v => w v = 1), u1 v := Finset.sum_le_sum fun v hv => by
            have := (hu1_lb v (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2
            split_ifs at this ⊢ <;> omega
    unfold phi2 at hphi_gt
    exact arith_714_6_big_s1 cn ds4 ds3 B0 B1 B.card (bipEdgesIn R K2)
      ((K2.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) (∑ v ∈ K2, u2 v)
      (∑ v ∈ K2.filter (fun v => w v = 0), u1 v) (∑ v ∈ K2.filter (fun v => w v = 1), u1 v)
      s0 s1 s2 b0 b1 b2 d0 d1 S34.card S24.card S2r.card E4.card
      hreg hB9 hB19 heK2 hmax2_le hs_sum hb_sum hb0_ge hs_zh hs1_2 hphi_gt hsum_u2 hsum_u2_1
      hsum1_0 hsum1_1 hd01_le hd1_le hd01_20 hd1_20 (fun h => by have := h20_disj h; rw [hK01_c] at this; exact this)


private lemma close_714_helpers : Close714Helpers :=
  ⟨fun ht2 hjvz => close_714_H2 ht2 hjvz,
   fun hRb h2p4 hzh5 => close_714_5_big hRb h2p4 hzh5,
   fun hRb h2p4 hzh5 hzh6 => close_714_6_big hRb h2p4 hzh5 hzh6⟩

end Erdos556EvenH4R1H3R1H4Split

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  Erdos556EvenH4R1H3R1H4Split.close_714_helpers
