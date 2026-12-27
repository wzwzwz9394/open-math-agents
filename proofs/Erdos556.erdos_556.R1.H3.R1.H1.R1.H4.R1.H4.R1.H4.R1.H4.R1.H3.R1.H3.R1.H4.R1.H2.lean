import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H4.R1.H2` (`CloseR2R3_8_9`)

Closes all `r = 2` and `r = 3` residual configurations on `8 <= m <= 9` via:
* Exact `decide` elimination of all `R3Micro` tuples and all crude-dead `R2Micro` tuples;
* Unified `F1-Exact` + `Kneser` cliques + `BipGHLM` (`same_trade` / `opp_all` / `opp_adj` joint `b2JointCap`)
  core closure on all 30 surviving `R2Micro` boxes (plus `crossGhlmCKVal` edge split on the 5 `(8, 1, 1)` boxes).
-/

namespace Erdos556EvenH4R1H4R1H2

open SimpleGraph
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

private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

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

private def delsarteMicro (m d1 d2 : ℕ) : ℕ :=
  match m, d1, d2 with
  | 5, 1, 2 => 16
  | 5, 1, 3 => 20
  | 5, 2, 2 => 10
  | 6, 1, 2 => 22
  | 6, 1, 3 => 26
  | 6, 1, 4 => 34
  | 6, 1, 5 => 34
  | 6, 2, 2 => 16
  | 7, 1, 2 => 28
  | 7, 1, 3 => 20
  | 7, 1, 4 => 40
  | 7, 1, 5 => 48
  | 7, 1, 6 => 50
  | 7, 1, 7 => 46
  | 7, 2, 2 => 18
  | 7, 2, 3 => 18
  | 8, 1, 2 => 40
  | 8, 1, 3 => 42
  | 8, 1, 4 => 42
  | 8, 1, 5 => 54
  | 8, 1, 6 => 62
  | 8, 2, 2 => 40
  | 8, 2, 3 => 30
  | 8, 2, 4 => 28
  | 9, 1, 2 => 50
  | 9, 1, 3 => 44
  | 9, 1, 4 => 58
  | 9, 2, 2 => 40
  | 9, 2, 3 => 42
  | 9, 2, 4 => 36
  | 9, 3, 3 => 32
  | _, _, _ => 2 * (m + d2) * (m + d1)

private def e12Micro (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b_deg := if d1 = d2 then min (2 * L2 * W1) (2 * L1 * W2) else 2 * L2 * W1
  let b_cb := L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2)
  let b_d11 :=
    if d1 = 1 ∧ d2 = 1 then
      if m = 6 then 14 else if m = 7 then 16 else if m = 8 then 22 else if m = 9 then 32 else b_deg
    else b_deg
  min (min b_deg b_cb) (min b_d11 (delsarteMicro m d1 d2))

private def diffFullWinMask (L maxA sm tm : ℕ) : ℕ :=
  (List.range maxA).foldl (fun acc r =>
    if r < L then
      let hit := (List.range L).any fun s =>
        ((sm >>> s) &&& 1 == 1) &&
        (((tm >>> ((s + L - r) % L)) &&& 1 == 1) || ((tm >>> ((s + r) % L)) &&& 1 == 1))
      if hit then acc ||| (1 <<< r) else acc
    else acc) 0

private def exactKneserFullForb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  if p1 = 0 ∨ q1 = 0 ∨ p2 = 0 ∨ q2 = 0 then false
  else
    let L1 := m + d1
    let L2 := m + d2
    let maxA := m + d1 - 1
    let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
    let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
    let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (mk &&& 1 == 1)
    let t1s := df1.filter fun mk => popcntL L1 mk == q1
    let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (mk &&& 1 == 1)
    let t2s := df2.filter fun mk => popcntL L2 mk == q2
    let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffFullWinMask L1 maxA sm tm).eraseDups
    let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffFullWinMask L2 maxA sm tm).eraseDups
    w1s.all fun m1 =>
      w2s.all fun m2 =>
        (List.range d1).any fun dh =>
          let h := m + dh
          (List.range (h - 1)).any fun r1 =>
            let r2 := h - r1 - 2
            ((m1 >>> r1) &&& 1 == 1) && ((m2 >>> r2) &&& 1 == 1)

private def R2Micro (m : ℕ) : Prop :=
  ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d1 + d2 ≤ 2 * m - 2 ∧
  ∃ W1 W2 : ℕ, W1 ≤ exactDmax m d1 ∧ W2 ≤ exactDmax m d2 ∧ (d1 = d2 → W1 ≤ W2) ∧
  ∃ (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ)
    (eC1 eC2 e12 : ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) ∧
    eC1 ≤ svBoundMicro m d1 W1 ∧
    eC2 ≤ svBoundMicro m d2 W2 ∧
    e12 ≤ e12Micro m d1 d2 W1 W2 ∧
    (m = 5 → d1 = 1 → d2 = 1 → eC1 + eC2 + e12 ≤ 38) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)) ∧
    (d1 = 1 → m ≤ 8 → ∀ x y, R.Adj x y →
      (edgeCKVal m (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal m (w1 x) (w1 y)) ∧
    (d2 = 1 → m ≤ 8 → ∀ x y, R.Adj x y →
      (edgeCKVal m (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal m (w2 x) (w2 y)) ∧
    (d1 = 1 → 6 ≤ m → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        eC1 ≤ crossGhlmCKVal m delta (w1 x) (w1 y)) ∧
    (d2 = 1 → 6 ≤ m → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        eC2 ≤ crossGhlmCKVal m delta (w2 x) (w2 y)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d1 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d2 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x))) ∧
    (∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧
        w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧
        w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y))) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)

private def R3Micro (m : ℕ) : Prop :=
  ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d1 + d2 + d3 ≤ m - 2 ∧
  ∃ W1 W2 W3 : ℕ, W1 ≤ exactDmax m d1 ∧ W2 ≤ exactDmax m d2 ∧ W3 ≤ exactDmax m d3 ∧
  ∃ eC1 eC2 eC3 e12 e13 e23 : ℕ,
    eC1 ≤ svBoundMicro m d1 W1 ∧
    eC2 ≤ svBoundMicro m d2 W2 ∧
    eC3 ≤ svBoundMicro m d3 W3 ∧
    e12 ≤ e12Micro m d1 d2 W1 W2 ∧
    e13 ≤ e12Micro m d1 d3 W1 W3 ∧
    e23 ≤ e12Micro m d2 d3 W2 W3 ∧
    (m = 5 → d1 = 1 → d2 = 1 → d3 = 1 →
      eC1 + eC2 + e12 ≤ 38 ∧ eC1 + eC3 + e13 ≤ 38 ∧ eC2 + eC3 + e23 ≤ 38) ∧
    (4 * m - 1) * (4 * m - 2) ≤
      3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 +
        (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3) +
        ((m - 1 - d1 - d2 - d3) + (m - 2 - d1 - d2 - d3)) * (W1 + W2 + W3))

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
  -- Count L and R along any bipartite walk by induction on P!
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
private def cliqueExCap (Wkn : ℕ) (cls : List (List (ℕ × ℕ))) : ℕ :=
  (cls.map fun cl => cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0).sum

private def checkKneserCliques (m d1 d2 W1 W2 Wkn : ℕ) (cls : List (List (ℕ × ℕ))) : Bool :=
  (List.range (W1 + 1)).all (fun a =>
    (List.range (W2 + 1)).all fun b =>
      if a + b ≤ Wkn then true
      else cls.any fun cl => cl.contains (a, b)) &&
  cls.all (fun cl =>
    cl.all fun p => cl.all fun q => exactKneserFullForb m d1 d2 p.1 q.1 p.2 q.2)

private lemma sum_w_le_kneser_cliques {a b m d1 d2 W1 W2 Wkn : ℕ}
    {w1 w2 : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (cls : List (List (ℕ × ℕ)))
    (hchk : checkKneserCliques m d1 d2 W1 W2 Wkn cls = true)
    (S : Finset (Fin a ⊕ Fin b)) :
    (∑ v ∈ S, (w1 v + w2 v)) ≤ (∑ v ∈ S, min (w1 v + w2 v) Wkn) + 2 * cliqueExCap Wkn cls := by
  unfold checkKneserCliques at hchk; rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcov, hcl_ok⟩
  have hside : ∀ (T : Finset (Fin a ⊕ Fin b)), (∀ x ∈ T, ∀ y ∈ T, x.isLeft = y.isLeft) →
      (∑ v ∈ T, (w1 v + w2 v - Wkn)) ≤ cliqueExCap Wkn cls := by
    intro T hTside
    have hcl_card : ∀ cl ∈ cls, (T.filter fun v => cl.contains (w1 v, w2 v)).card ≤ 1 := by
      intro cl hclm
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      have hbad := hkn x y hne (hTside x hx.1 y hy.1)
      have hpx := List.contains_iff_mem.mp hx.2
      have hpy := List.contains_iff_mem.mp hy.2
      have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_ok cl hclm) _ hpx) _ hpy
      rw [hbad] at htr; cases htr
    have hcl_sum : ∀ cl ∈ cls,
        (∑ v ∈ T.filter (fun v => cl.contains (w1 v, w2 v)), (w1 v + w2 v - Wkn)) ≤
          cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 := by
      intro cl hclm
      have hle1 := hcl_card cl hclm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        rw [hv, Finset.sum_singleton]
        have hvm : v ∈ T.filter (fun v => cl.contains (w1 v, w2 v)) := by rw [hv]; exact Finset.mem_singleton_self v
        have hmem : (w1 v, w2 v) ∈ cl := List.contains_iff_mem.mp (Finset.mem_filter.mp hvm).2
        have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
            init ≤ l.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) init ∧
            ∀ p ∈ l, p.1 + p.2 - Wkn ≤ l.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) init := by
          intro l; induction l with
          | nil => intro init; simp
          | cons q qs ih =>
            intro init; simp only [List.foldl_cons]
            have hih := ih (max init (q.1 + q.2 - Wkn))
            refine ⟨(le_max_left _ _).trans hih.1, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hps
            · exact (le_max_right _ _).trans hih.1
            · exact hih.2 p hps
        exact (hfold cl 0).2 (w1 v, w2 v) hmem
    -- Every v ∈ T with w1 v + w2 v > Wkn lies in some cl ∈ cls!
    have haux : ∀ (l : List (List (ℕ × ℕ))) (U : Finset (Fin a ⊕ Fin b)),
        (∀ v ∈ U, w1 v + w2 v > Wkn → l.any (fun cl => cl.contains (w1 v, w2 v)) = true) →
        (∀ cl ∈ l, (∑ v ∈ U.filter (fun v => cl.contains (w1 v, w2 v)), (w1 v + w2 v - Wkn)) ≤
          cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0) →
        (∑ v ∈ U, (w1 v + w2 v - Wkn)) ≤ (l.map fun cl => cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0).sum := by
      intro l; induction l with
      | nil =>
        intro U hc _
        have hz : ∀ v ∈ U, w1 v + w2 v - Wkn = 0 := fun v hv => by
          by_contra hne; have hgt : w1 v + w2 v > Wkn := by omega
          have := hc v hv hgt; simp at this
        simp [Finset.sum_eq_zero hz]
      | cons cl rest ih =>
        intro U hc hsum
        rw [List.map_cons, List.sum_cons]
        let U1 := U.filter fun v => cl.contains (w1 v, w2 v)
        let U2 := U.filter fun v => !(cl.contains (w1 v, w2 v))
        have hsp : (∑ v ∈ U, (w1 v + w2 v - Wkn)) = (∑ v ∈ U1, (w1 v + w2 v - Wkn)) + (∑ v ∈ U2, (w1 v + w2 v - Wkn)) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
            rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2)]
          congr 1; ext v; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]; cases cl.contains (w1 v, w2 v) <;> simp
        rw [hsp]
        refine Nat.add_le_add (hsum cl List.mem_cons_self) (ih U2 ?_ ?_)
        · intro v hv hgt; rw [Finset.mem_filter] at hv
          have ha := hc v hv.1 hgt; rw [List.any_cons, Bool.or_eq_true] at ha
          rcases ha with h1 | h2
          · rw [h1] at hv; simp at hv
          · exact h2
        · intro c hc'; refine le_trans ?_ (hsum c (List.mem_cons_of_mem _ hc'))
          refine Finset.sum_le_sum_of_subset fun v hv => ?_
          rw [Finset.mem_filter] at hv ⊢; exact ⟨(Finset.mem_filter.mp hv.1).1, hv.2⟩
    refine haux cls T (fun v _ hgt => ?_) hcl_sum
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov (w1 v) (List.mem_range.mpr (by have := (hw v).1; omega)))
      (w2 v) (List.mem_range.mpr (by have := (hw v).2; omega))
    rw [if_neg (by omega)] at h1; exact h1
  let SL := S.filter fun v => v.isLeft
  let SR := S.filter fun v => v.isRight
  have hS_eq : (∑ v ∈ S, (w1 v + w2 v)) = (∑ v ∈ S, min (w1 v + w2 v) Wkn) + (∑ v ∈ S, (w1 v + w2 v - Wkn)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by omega
  have hS_sp : (∑ v ∈ S, (w1 v + w2 v - Wkn)) = (∑ v ∈ SL, (w1 v + w2 v - Wkn)) + (∑ v ∈ SR, (w1 v + w2 v - Wkn)) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2)]
    congr 1; ext v; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
  have hL := hside SL (fun x hx y hy => by
    rw [Finset.mem_filter] at hx hy; rw [hx.2, hy.2])
  have hR := hside SR (fun x hx y hy => by
    rw [Finset.mem_filter] at hx hy; cases x <;> cases y <;> simp_all)
  omega

/-- A path of odd length `2*k - 1` (`k >= 2`) between adjacent vertices closes to `C_{2k}`. -/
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
private lemma le_foldl_max_range (n : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    init ≤ (List.range n).foldl (fun acc x => max acc (f x)) init ∧
    ∀ x, x < n → f x ≤ (List.range n).foldl (fun acc x => max acc (f x)) init := by
  have hgen : ∀ (l : List ℕ) (a : ℕ),
      a ≤ l.foldl (fun acc x => max acc (f x)) a ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) a := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y ys ih =>
      intro a; simp only [List.foldl_cons]
      have h := ih (max a (f y))
      refine ⟨(le_max_left _ _).trans h.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hys
      · exact (le_max_right _ _).trans h.1
      · exact h.2 x hys
  have h := hgen (List.range n) init
  exact ⟨h.1, fun x hx => h.2 x (List.mem_range.mpr hx)⟩

/-- Constant-stack-depth Case-I single-cycle witness bound: returns `MA, MY ≤ W` satisfying `oa` with `sum_K w ≤ formula`. -/
private lemma exists_case1_weight_bound {aR bR W : ℕ}
    {K : Finset (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v ∈ K, w v ≤ W) (st oa : List ℕ)
    (hsame : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft → w y ≤ st.getD (w x) 0)
    (hopp : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → w y ≤ oa.getD (w x) 0 ∧ w x ≤ oa.getD (w y) 0)
    (hKA : (K.filter (·.isLeft)).Nonempty) (hKY : (K.filter (·.isRight)).Nonempty) :
    ∃ MA MY : ℕ, MA ≤ W ∧ MY ≤ W ∧ MY ≤ oa.getD MA 0 ∧ MA ≤ oa.getD MY 0 ∧
      (∑ v ∈ K, w v) ≤ MA + ((K.filter (·.isLeft)).card - 1) * min MA (st.getD MA 0) +
                        MY + ((K.filter (·.isRight)).card - 1) * min MY (st.getD MY 0) := by
  let KL := K.filter (·.isLeft)
  let KR := K.filter (·.isRight)
  obtain ⟨x0, hx0m, hx0max⟩ := Finset.exists_max_image KL w hKA
  obtain ⟨y0, hy0m, hy0max⟩ := Finset.exists_max_image KR w hKY
  have hx0K : x0 ∈ K := (Finset.mem_filter.mp hx0m).1
  have hx0L : x0.isLeft = true := (Finset.mem_filter.mp hx0m).2
  have hy0K : y0 ∈ K := (Finset.mem_filter.mp hy0m).1
  have hy0R : y0.isRight = true := (Finset.mem_filter.mp hy0m).2
  have hox := hopp x0 hx0K y0 hy0K hx0L hy0R
  have hsumL : (∑ x ∈ KL, w x) ≤ w x0 + (KL.card - 1) * min (w x0) (st.getD (w x0) 0) := by
    rw [← Finset.add_sum_erase KL w hx0m]
    have hrest : (∑ x ∈ KL.erase x0, w x) ≤ (KL.erase x0).card * min (w x0) (st.getD (w x0) 0) := by
      calc (∑ x ∈ KL.erase x0, w x)
          ≤ ∑ _ ∈ KL.erase x0, min (w x0) (st.getD (w x0) 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_filter.mp hx1.2
            exact le_min (hx0max x hx1.2) (hsame x0 hx0K x hx2.1 hx1.1.symm (by rw [hx0L, hx2.2]))
        _ = (KL.erase x0).card * min (w x0) (st.getD (w x0) 0) := by simp
    rw [Finset.card_erase_of_mem hx0m] at hrest; omega
  have hsumR : (∑ y ∈ KR, w y) ≤ w y0 + (KR.card - 1) * min (w y0) (st.getD (w y0) 0) := by
    rw [← Finset.add_sum_erase KR w hy0m]
    have hrest : (∑ y ∈ KR.erase y0, w y) ≤ (KR.erase y0).card * min (w y0) (st.getD (w y0) 0) := by
      calc (∑ y ∈ KR.erase y0, w y)
          ≤ ∑ _ ∈ KR.erase y0, min (w y0) (st.getD (w y0) 0) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hy1 := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_filter.mp hy1.2
            have hy0L : y0.isLeft = false := by cases y0 <;> simp at hy0R ⊢
            have hyL : y.isLeft = false := by have h := hy2.2; cases y <;> simp at h ⊢
            exact le_min (hy0max y hy1.2) (hsame y0 hy0K y hy2.1 hy1.1.symm (by rw [hy0L, hyL]))
        _ = (KR.erase y0).card * min (w y0) (st.getD (w y0) 0) := by simp
    rw [Finset.card_erase_of_mem hy0m] at hrest; omega
  have hsplit : (∑ v ∈ K, w v) = (∑ x ∈ KL, w x) + (∑ y ∈ KR, w y) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2)]
    congr 1; ext v; simp only [KL, KR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
  exact ⟨w x0, w y0, hw x0 hx0K, hw y0 hy0K, hox.1, hox.2, by
    rw [hsplit]; dsimp only [KL, KR] at hsumL hsumR ⊢
    have hadd := add_le_add hsumL hsumR; omega⟩

/-- Constant-stack-depth 2-cycle Case-I arithmetic checker (`den * (eK + sw1 + sw2) < rhs`). -/
private def checkCase1PairLt (aK bK W1 W2 den eK rhs : ℕ) (st1 oa1 st2 oa2 : List ℕ) : Bool :=
  (List.range (W1 + 1)).all fun MA1 =>
    (List.range (W1 + 1)).all fun MY1 =>
      if MY1 ≤ oa1.getD MA1 0 ∧ MA1 ≤ oa1.getD MY1 0 then
        let c1 := MA1 + (aK - 1) * min MA1 (st1.getD MA1 0) + MY1 + (bK - 1) * min MY1 (st1.getD MY1 0)
        (List.range (W2 + 1)).all fun MA2 =>
          (List.range (W2 + 1)).all fun MY2 =>
            if MY2 ≤ oa2.getD MA2 0 ∧ MA2 ≤ oa2.getD MY2 0 then
              let c2 := MA2 + (aK - 1) * min MA2 (st2.getD MA2 0) + MY2 + (bK - 1) * min MY2 (st2.getD MY2 0)
              decide (den * (eK + (c1 + c2)) < rhs)
            else true
      else true

/-- General foldl monotonicity, membership lower bound, and upper-bound invariants. -/
private lemma foldl_mono {α : Type*} (l : List α) (g : ℕ → α → ℕ)
    (hg : ∀ a x, a ≤ g a x) : ∀ a, a ≤ l.foldl g a := by
  induction l with
  | nil => intro a; exact le_refl a
  | cons x xs ih => intro a; simp only [List.foldl_cons]; exact (hg a x).trans (ih (g a x))

private lemma foldl_mem {α : Type*} (l : List α) (g : ℕ → α → ℕ) (h : α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (hh : ∀ a x, h x ≤ g a x) :
    ∀ a, ∀ x ∈ l, h x ≤ l.foldl g a := by
  induction l with
  | nil => intro a x hx; cases hx
  | cons y ys ih =>
    intro a x hx; simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (hh a x).trans (foldl_mono ys g hg _)
    · exact ih (g a y) x hys

/-- Constant-stack-depth joint `w_cap` Case-II checker (`den * (eK + sw) < rhs`, depth <= 20!). -/
private def checkB2JointLt (aK bK delta W1 W2 Wkn den eK rhs : ℕ) (oj1 oj2 : List ℕ) : Bool :=
  (List.range (W1 + 1)).all fun a1 =>
    (List.range (W2 + 1)).all fun a2 =>
      let wcA := min (a1 + a2) Wkn
      let capY := min (min W1 (oj1.getD a1 0) + min W2 (oj2.getD a2 0)) Wkn
      (List.range (W1 + 1)).all fun y1 =>
        (List.range (W2 + 1)).all fun y2 =>
          let wcY := min (y1 + y2) Wkn
          let capA := min (min W1 (oj1.getD y1 0) + min W2 (oj2.getD y2 0)) Wkn
          let sw := delta * min wcA capA + (aK - delta) * wcA +
                    delta * min wcY capY + (bK - delta) * wcY
          decide (den * (eK + sw) < rhs)

private lemma exists_b2_joint_bound {aR bR delta W1 W2 Wkn : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {K : Finset (Fin aR ⊕ Fin bR)} {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v ∈ K, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (_hdelta : 1 ≤ delta)
    (oj1 oj2 : List ℕ)
    (hopp1 : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
      w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0)
    (hopp2 : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
      w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0)
    (hKA : (K.filter (·.isLeft)).Nonempty) (hKY : (K.filter (·.isRight)).Nonempty) :
    ∃ a1 a2 y1 y2 : ℕ, a1 ≤ W1 ∧ a2 ≤ W2 ∧ y1 ≤ W1 ∧ y2 ≤ W2 ∧
      let wcA := min (a1 + a2) Wkn
      let capY := min (min W1 (oj1.getD a1 0) + min W2 (oj2.getD a2 0)) Wkn
      let wcY := min (y1 + y2) Wkn
      let capA := min (min W1 (oj1.getD y1 0) + min W2 (oj2.getD y2 0)) Wkn
      (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤
        delta * min wcA capA + ((K.filter (·.isLeft)).card - delta) * wcA +
        delta * min wcY capY + ((K.filter (·.isRight)).card - delta) * wcY := by
  let KL := K.filter (·.isLeft)
  let KR := K.filter (·.isRight)
  let wc : Fin aR ⊕ Fin bR → ℕ := fun v => min (w1 v + w2 v) Wkn
  obtain ⟨x0, hx0m, hx0max⟩ := Finset.exists_max_image KL wc hKA
  obtain ⟨y0, hy0m, hy0max⟩ := Finset.exists_max_image KR wc hKY
  have hx0K : x0 ∈ K := (Finset.mem_filter.mp hx0m).1
  have hx0L : x0.isLeft = true := (Finset.mem_filter.mp hx0m).2
  have hy0K : y0 ∈ K := (Finset.mem_filter.mp hy0m).1
  have hy0R : y0.isRight = true := (Finset.mem_filter.mp hy0m).2
  let NY := K.filter (R.Adj x0)
  let NA := K.filter (R.Adj y0)
  have hNY_sub : NY ⊆ KR := by
    intro z hz; rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hRb x0 z hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩
    · exact hr
    · cases x0 <;> simp at hx0L hr
  have hNA_sub : NA ⊆ KL := by
    intro z hz; rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hRb y0 z hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩
    · cases y0 <;> simp at hy0R hl
    · exact hl
  have hNY_card : delta ≤ NY.card := hdeg x0 hx0K
  have hNA_card : delta ≤ NA.card := hdeg y0 hy0K
  have hNY_le : NY.card ≤ KR.card := Finset.card_le_card hNY_sub
  have hNA_le : NA.card ≤ KL.card := Finset.card_le_card hNA_sub
  let capY := min (min W1 (oj1.getD (w1 x0) 0) + min W2 (oj2.getD (w2 x0) 0)) Wkn
  let capA := min (min W1 (oj1.getD (w1 y0) 0) + min W2 (oj2.getD (w2 y0) 0)) Wkn
  have hsumL : (∑ x ∈ KL, wc x) ≤ delta * min (wc x0) capA + (KL.card - delta) * wc x0 := by
    have hsp : (∑ x ∈ KL, wc x) = (∑ x ∈ NA, wc x) + (∑ x ∈ KL \ NA, wc x) :=
      (Finset.sum_sdiff hNA_sub).symm.trans (add_comm _ _)
    have h1 : (∑ x ∈ NA, wc x) ≤ NA.card * min (wc x0) capA := by
      calc (∑ x ∈ NA, wc x) ≤ ∑ _ ∈ NA, min (wc x0) capA := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxL := hNA_sub hx
            have hxK := (Finset.mem_filter.mp hx).1
            have hxadj : R.Adj x y0 := (Finset.mem_filter.mp hx).2.symm
            have h1x := (hopp1 x hxK y0 hy0K (Finset.mem_filter.mp hxL).2 hy0R hxadj).2
            have h2x := (hopp2 x hxK y0 hy0K (Finset.mem_filter.mp hxL).2 hy0R hxadj).2
            have hwx := hw x hxK
            exact le_min (hx0max x hxL) (by dsimp only [wc, capA]; omega)
        _ = NA.card * min (wc x0) capA := by simp
    have h2 : (∑ x ∈ KL \ NA, wc x) ≤ (KL.card - NA.card) * wc x0 := by
      calc (∑ x ∈ KL \ NA, wc x) ≤ ∑ _ ∈ KL \ NA, wc x0 :=
            Finset.sum_le_sum fun x hx => hx0max x (Finset.mem_sdiff.mp hx).1
        _ = (KL \ NA).card * wc x0 := by simp
        _ = (KL.card - NA.card) * wc x0 := by rw [Finset.card_sdiff_of_subset hNA_sub]
    have hmon : NA.card * min (wc x0) capA + (KL.card - NA.card) * wc x0 ≤
        delta * min (wc x0) capA + (KL.card - delta) * wc x0 := by
      have hm : min (wc x0) capA ≤ wc x0 := min_le_left _ _
      have ha1 : NA.card * min (wc x0) capA = delta * min (wc x0) capA + (NA.card - delta) * min (wc x0) capA := by
        rw [← Nat.add_mul]; congr 1; omega
      have ha2 : (KL.card - delta) * wc x0 = (NA.card - delta) * wc x0 + (KL.card - NA.card) * wc x0 := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul : (NA.card - delta) * min (wc x0) capA ≤ (NA.card - delta) * wc x0 := Nat.mul_le_mul_left _ hm
      omega
    omega
  have hsumR : (∑ y ∈ KR, wc y) ≤ delta * min (wc y0) capY + (KR.card - delta) * wc y0 := by
    have hsp : (∑ y ∈ KR, wc y) = (∑ y ∈ NY, wc y) + (∑ y ∈ KR \ NY, wc y) :=
      (Finset.sum_sdiff hNY_sub).symm.trans (add_comm _ _)
    have h1 : (∑ y ∈ NY, wc y) ≤ NY.card * min (wc y0) capY := by
      calc (∑ y ∈ NY, wc y) ≤ ∑ _ ∈ NY, min (wc y0) capY := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyR := hNY_sub hy
            have hyK := (Finset.mem_filter.mp hy).1
            have hyadj : R.Adj x0 y := (Finset.mem_filter.mp hy).2
            have h1y := (hopp1 x0 hx0K y hyK hx0L (Finset.mem_filter.mp hyR).2 hyadj).1
            have h2y := (hopp2 x0 hx0K y hyK hx0L (Finset.mem_filter.mp hyR).2 hyadj).1
            have hwy := hw y hyK
            exact le_min (hy0max y hyR) (by dsimp only [wc, capY]; omega)
        _ = NY.card * min (wc y0) capY := by simp
    have h2 : (∑ y ∈ KR \ NY, wc y) ≤ (KR.card - NY.card) * wc y0 := by
      calc (∑ y ∈ KR \ NY, wc y) ≤ ∑ _ ∈ KR \ NY, wc y0 :=
            Finset.sum_le_sum fun y hy => hy0max y (Finset.mem_sdiff.mp hy).1
        _ = (KR \ NY).card * wc y0 := by simp
        _ = (KR.card - NY.card) * wc y0 := by rw [Finset.card_sdiff_of_subset hNY_sub]
    have hmon : NY.card * min (wc y0) capY + (KR.card - NY.card) * wc y0 ≤
        delta * min (wc y0) capY + (KR.card - delta) * wc y0 := by
      have hm : min (wc y0) capY ≤ wc y0 := min_le_left _ _
      have ha1 : NY.card * min (wc y0) capY = delta * min (wc y0) capY + (NY.card - delta) * min (wc y0) capY := by
        rw [← Nat.add_mul]; congr 1; omega
      have ha2 : (KR.card - delta) * wc y0 = (NY.card - delta) * wc y0 + (KR.card - NY.card) * wc y0 := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul : (NY.card - delta) * min (wc y0) capY ≤ (NY.card - delta) * wc y0 := Nat.mul_le_mul_left _ hm
      omega
    omega
  have hsplit : (∑ v ∈ K, wc v) = (∑ x ∈ KL, wc x) + (∑ y ∈ KR, wc y) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2)]
    congr 1; ext v; simp only [KL, KR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
  exact ⟨w1 x0, w2 x0, w1 y0, w2 y0, (hw x0 hx0K).1, (hw x0 hx0K).2, (hw y0 hy0K).1, (hw y0 hy0K).2,
    by rw [hsplit]; dsimp only [KL, KR, wc, capA, capY] at hsumL hsumR ⊢; omega⟩

/- ### Fast `{2..d+1}`-Free Cover Tree & Fast Kernel-Safe `exactMaxT` / `exactKneserFullForb` -/

/-- Binary-tree verifier of recursion depth `<= L` checking that chunked `dfC` contains every `{2..d+1}`-free mask `< 2^L`. -/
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

/-- Constant-stack-depth verifier that `ws` covers all `diffFullWinMask L maxA sm tm` for `{2..d+1}`-free `sm, tm` of sizes `p, q`. -/
private def checkWsetCover (L maxA p q : ℕ) (dfC : List (List ℕ)) (ws : List ℕ) : Bool :=
  dfC.all fun cs => cs.all fun sm =>
    if popcntL L sm == p && (sm &&& 1 == 1) then
      dfC.all fun ct => ct.all fun tm =>
        if popcntL L tm == q then ws.contains (diffFullWinMask L maxA sm tm) else true
    else true

private def checkKneserWsets (m d1 : ℕ) (ws1 ws2 : List ℕ) : Bool :=
  ws1.all fun m1 =>
    ws2.all fun m2 =>
      (List.range d1).any fun dh =>
        let h := m + dh
        (List.range (h - 1)).any fun r1 =>
          let r2 := h - r1 - 2
          ((m1 >>> r1) &&& 1 == 1) && ((m2 >>> r2) &&& 1 == 1)

private lemma exactKneserFullForb_of_wsets (m d1 d2 p1 q1 p2 q2 : ℕ)
    (hp1 : p1 ≠ 0) (hq1 : q1 ≠ 0) (hp2 : p2 ≠ 0) (hq2 : q2 ≠ 0)
    (df1 df2 : List (List ℕ)) (ws1 ws2 : List ℕ)
    (hcov1 : ∀ mk : ℕ, mk < 1 <<< (m + d1) → isDfreeMask (m + d1) d1 mk = true → ∃ c ∈ df1, mk ∈ c)
    (hcov2 : ∀ mk : ℕ, mk < 1 <<< (m + d2) → isDfreeMask (m + d2) d2 mk = true → ∃ c ∈ df2, mk ∈ c)
    (hw1 : checkWsetCover (m + d1) (m + d1 - 1) p1 q1 df1 ws1 = true)
    (hw2 : checkWsetCover (m + d2) (m + d1 - 1) p2 q2 df2 ws2 = true)
    (hk : checkKneserWsets m d1 ws1 ws2 = true) :
    exactKneserFullForb m d1 d2 p1 q1 p2 q2 = true := by
  unfold exactKneserFullForb
  have hnz : ¬ (p1 = 0 ∨ q1 = 0 ∨ p2 = 0 ∨ q2 = 0) := by tauto
  rw [if_neg hnz]
  rw [List.all_eq_true]; intro m1 hm1
  rw [List.all_eq_true]; intro m2 hm2
  rw [List.mem_eraseDups, List.mem_flatMap] at hm1 hm2
  obtain ⟨sm1, hsm1, htm1⟩ := hm1
  rw [List.mem_map] at htm1; obtain ⟨tm1, htm1, rfl⟩ := htm1
  rw [List.mem_filter, List.mem_filter, List.mem_range] at hsm1 htm1
  have hm1_ws : diffFullWinMask (m + d1) (m + d1 - 1) sm1 tm1 ∈ ws1 := by
    obtain ⟨cs, hcs, hsmc⟩ := hcov1 sm1 hsm1.1.1 hsm1.1.2
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hw1 cs hcs) sm1 hsmc
    rw [if_pos hsm1.2] at h1
    obtain ⟨ct, hct, htmc⟩ := hcov1 tm1 htm1.1.1 htm1.1.2
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ct hct) tm1 htmc
    rw [if_pos htm1.2] at h2
    exact List.contains_iff_mem.mp h2
  obtain ⟨sm2, hsm2, htm2⟩ := hm2
  rw [List.mem_map] at htm2; obtain ⟨tm2, htm2, rfl⟩ := htm2
  rw [List.mem_filter, List.mem_filter, List.mem_range] at hsm2 htm2
  have hm2_ws : diffFullWinMask (m + d2) (m + d1 - 1) sm2 tm2 ∈ ws2 := by
    obtain ⟨cs, hcs, hsmc⟩ := hcov2 sm2 hsm2.1.1 hsm2.1.2
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hw2 cs hcs) sm2 hsmc
    rw [if_pos hsm2.2] at h1
    obtain ⟨ct, hct, htmc⟩ := hcov2 tm2 htm2.1.1 htm2.1.2
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ct hct) tm2 htmc
    rw [if_pos htm2.2] at h2
    exact List.contains_iff_mem.mp h2
  exact List.all_eq_true.mp (List.all_eq_true.mp hk _ hm1_ws) _ hm2_ws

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

private lemma checkKneserCliques_of_pairs (m d1 d2 W1 W2 Wkn : ℕ)
    (cls : List (List (ℕ × ℕ)))
    (hcov : ((List.range (W1 + 1)).all fun a =>
      (List.range (W2 + 1)).all fun b =>
        if a + b ≤ Wkn then true else cls.any fun cl => cl.contains (a, b)) = true)
    (hpairs : ∀ cl ∈ cls, ∀ p ∈ cl, ∀ q ∈ cl, exactKneserFullForb m d1 d2 p.1 q.1 p.2 q.2 = true) :
    checkKneserCliques m d1 d2 W1 W2 Wkn cls = true := by
  unfold checkKneserCliques; rw [Bool.and_eq_true]
  refine ⟨hcov, ?_⟩
  rw [List.all_eq_true]; intro cl hcl
  rw [List.all_eq_true]; intro p hp
  rw [List.all_eq_true]; intro q hq
  exact hpairs cl hcl p hp q hq

private lemma popcntL_eq_filter_length (L mk : ℕ) :
    popcntL L mk = ((List.range L).filter fun x => (mk >>> x) &&& 1 == 1).length := by
  unfold popcntL
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a x => a + ((mk >>> x) &&& 1)) acc =
        acc + (l.filter fun x => (mk >>> x) &&& 1 == 1).length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.filter_cons, ih]
      have hmod : (mk >>> x) &&& 1 = (mk >>> x) % 2 := Nat.and_one_is_mod (mk >>> x)
      rcases Nat.mod_two_eq_zero_or_one (mk >>> x) with h0 | h1
      · have hb : ((mk >>> x) &&& 1 == 1) = false := by rw [hmod, h0]; rfl
        rw [hb, hmod, h0]; simp
      · have hb : ((mk >>> x) &&& 1 == 1) = true := by rw [hmod, h1]; rfl
        rw [hb, hmod, h1]; simp; omega
  simpa using hgen (List.range L) 0

private lemma popcntL_le_two_of_dfree (L d mk : ℕ) (hd : 1 ≤ d) (hL : L ≤ 2 * d + 4)
    (hdf : isDfreeMask L d mk = true) : popcntL L mk ≤ 2 := by
  rw [popcntL_eq_filter_length]
  let S := (List.range L).filter fun x => (mk >>> x) &&& 1 == 1
  change S.length ≤ 2
  have hpw : S.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hforb : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → (x + t) % L ≠ y := by
    intro x hx y hy t ht1 ht2 heq
    rw [List.mem_filter, List.mem_range] at hx hy
    unfold isDfreeMask at hdf
    have h1 := List.all_eq_true.mp hdf x (List.mem_range.mpr hx.1)
    rw [if_pos hx.2] at h1
    have h2 := List.all_eq_true.mp h1 (t - 2) (List.mem_range.mpr (by omega))
    dsimp only at h2
    have ht_eq : t - 2 + 2 = t := by omega
    rw [ht_eq, heq] at h2
    have hy1 := beq_iff_eq.mp hy.2
    have h20 := beq_iff_eq.mp h2
    omega
  match hS : S with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: rest =>
    exfalso
    have hab : a < b := List.rel_of_pairwise_cons hpw List.mem_cons_self
    have hac : a < c := List.rel_of_pairwise_cons hpw (List.mem_cons_of_mem _ List.mem_cons_self)
    have hbc : b < c := List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 List.mem_cons_self
    have haS : a ∈ S := by rw [hS]; simp
    have hbS : b ∈ S := by rw [hS]; simp
    have hcS : c ∈ S := by rw [hS]; simp
    have haL : a < L := (List.mem_range.mp (List.mem_filter.mp haS).1)
    have hbL : b < L := (List.mem_range.mp (List.mem_filter.mp hbS).1)
    have hcL : c < L := (List.mem_range.mp (List.mem_filter.mp hcS).1)
    have hgap : ∀ x ∈ S, ∀ y ∈ S, x < y →
        (y - x = 1 ∨ d + 2 ≤ y - x) ∧ (L + x - y = 1 ∨ d + 2 ≤ L + x - y) := by
      intro x hx y hy hxy
      have hxL : x < L := List.mem_range.mp (List.mem_filter.mp hx).1
      have hyL : y < L := List.mem_range.mp (List.mem_filter.mp hy).1
      constructor
      · by_contra hc; push_neg at hc
        exact hforb x (hS ▸ hx) y (hS ▸ hy) (y - x) (by omega) (by omega)
          (by rw [show x + (y - x) = y by omega, Nat.mod_eq_of_lt hyL])
      · by_contra hc; push_neg at hc
        exact hforb y (hS ▸ hy) x (hS ▸ hx) (L + x - y) (by omega) (by omega)
          (by rw [show y + (L + x - y) = L + x by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hxL])
    have g1 := hgap a haS b hbS hab
    have g2 := hgap b hbS c hcS hbc
    have g3 := hgap a haS c hcS hac
    omega

private lemma exactDmax_le_two_of_large_d (m d : ℕ) (hd : 1 ≤ d) (hmd : m ≤ d + 4) :
    exactDmax m d ≤ 2 := by
  unfold exactDmax exactMaxT
  let allDfree := (List.range (1 <<< (m + d))).filter (fun mk => isDfreeMask (m + d) d mk)
  refine foldl_le_const _ _ 2 (fun acc sm _ hacc => ?_) 0 (by omega)
  refine max_le hacc ?_
  refine foldl_le_const allDfree _ 2 (fun b tm htm hb => ?_) 0 (by omega)
  have hdf : isDfreeMask (m + d) d tm = true := (List.mem_filter.mp htm).2
  have hpop := popcntL_le_two_of_dfree (m + d) d tm hd (by omega) hdf
  split_ifs <;> omega


/- ### `r = 3` and Crude `r = 2` Elimination on `8 <= m <= 9` -/

private def jacksonBound (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

private def exactDmaxFast (m d : ℕ) : ℕ :=
  match m, d with
  | 8, 1 => 4 | 8, 2 => 4 | 8, 3 => 3
  | 9, 1 => 4 | 9, 2 => 4 | 9, 3 => 4 | 9, 4 => 3
  | _, _ => 2
private def df_8_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36], [38, 48, 49, 50, 51, 64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102], [128, 130, 132, 134, 136, 140, 144, 146, 152, 192, 194, 196, 198, 200, 204, 256, 257, 260, 264, 265], [268, 272, 273, 280, 281, 288, 289, 292, 304, 305, 384, 388, 392, 396, 400, 408]]
private lemma cov_8_1 : ∀ mk : ℕ, mk < 1 <<< (8 + 1) → isDfreeMask (8 + 1) 1 mk = true → ∃ c ∈ df_8_1, mk ∈ c :=
  dfree_cover_of_tree (8 + 1) 1 df_8_1 (by decide)
private def df_8_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 33, 34, 35, 48, 49, 64, 65, 66], [67, 68, 70, 96, 97, 98, 99, 128, 130, 132, 134, 136, 140, 192, 194, 196, 198, 256, 260, 264], [268, 272, 280, 384, 388, 392, 396, 512, 513, 520, 528, 529, 536, 544, 545, 560, 561, 768, 776, 784], [792]]
private lemma cov_8_2 : ∀ mk : ℕ, mk < 1 <<< (8 + 2) → isDfreeMask (8 + 2) 2 mk = true → ∃ c ∈ df_8_2, mk ∈ c :=
  dfree_cover_of_tree (8 + 2) 2 df_8_2 (by decide)
private def df_8_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 33, 48, 64, 65, 66, 67, 96, 97, 128], [130, 132, 134, 192, 194, 256, 260, 264, 268, 384, 388, 512, 520, 528, 536, 768, 776, 1024, 1025, 1040], [1056, 1057, 1072, 1536, 1552]]
private lemma cov_8_3 : ∀ mk : ℕ, mk < 1 <<< (8 + 3) → isDfreeMask (8 + 3) 3 mk = true → ∃ c ∈ df_8_3, mk ∈ c :=
  dfree_cover_of_tree (8 + 3) 3 df_8_3 (by decide)
private def df_8_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 65, 96, 128, 130, 192, 256, 260], [384, 512, 520, 768, 1024, 1040, 1536, 2048, 2049, 2080, 3072]]
private lemma cov_8_4 : ∀ mk : ℕ, mk < 1 <<< (8 + 4) → isDfreeMask (8 + 4) 4 mk = true → ∃ c ∈ df_8_4, mk ∈ c :=
  dfree_cover_of_tree (8 + 4) 4 df_8_4 (by decide)
private def df_8_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 4097, 6144]]
private lemma cov_8_5 : ∀ mk : ℕ, mk < 1 <<< (8 + 5) → isDfreeMask (8 + 5) 5 mk = true → ∃ c ∈ df_8_5, mk ∈ c :=
  dfree_cover_of_tree (8 + 5) 5 df_8_5 (by decide)
private def df_8_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 6144, 8192, 8193, 12288]]
private lemma cov_8_6 : ∀ mk : ℕ, mk < 1 <<< (8 + 6) → isDfreeMask (8 + 6) 6 mk = true → ∃ c ∈ df_8_6, mk ∈ c :=
  dfree_cover_of_tree (8 + 6) 6 df_8_6 (by decide)
private def df_8_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384, 16385, 24576]]
private lemma cov_8_7 : ∀ mk : ℕ, mk < 1 <<< (8 + 7) → isDfreeMask (8 + 7) 7 mk = true → ∃ c ∈ df_8_7, mk ∈ c :=
  dfree_cover_of_tree (8 + 7) 7 df_8_7 (by decide)
private def df_9_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36], [38, 48, 49, 50, 51, 64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102], [128, 129, 130, 131, 132, 134, 136, 137, 140, 144, 145, 146, 147, 152, 153, 192, 193, 194, 195, 196], [198, 200, 201, 204, 256, 258, 260, 262, 264, 268, 272, 274, 280, 288, 290, 292, 294, 304, 306, 384], [386, 388, 390, 392, 396, 400, 402, 408, 512, 513, 516, 520, 521, 524, 528, 529, 536, 537, 544, 545], [548, 560, 561, 576, 577, 580, 584, 585, 588, 608, 609, 612, 768, 772, 776, 780, 784, 792, 800, 804], [816]]
private lemma cov_9_1 : ∀ mk : ℕ, mk < 1 <<< (9 + 1) → isDfreeMask (9 + 1) 1 mk = true → ∃ c ∈ df_9_1, mk ∈ c :=
  dfree_cover_of_tree (9 + 1) 1 df_9_1 (by decide)
private def df_9_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 33, 34, 35, 48, 49, 64, 65, 66], [67, 68, 70, 96, 97, 98, 99, 128, 129, 130, 131, 132, 134, 136, 140, 192, 193, 194, 195, 196], [198, 256, 258, 260, 262, 264, 268, 272, 280, 384, 386, 388, 390, 392, 396, 512, 516, 520, 524, 528], [536, 544, 560, 768, 772, 776, 780, 784, 792, 1024, 1025, 1032, 1040, 1041, 1048, 1056, 1057, 1072, 1073, 1088], [1089, 1120, 1121, 1536, 1544, 1552, 1560, 1568, 1584]]
private lemma cov_9_2 : ∀ mk : ℕ, mk < 1 <<< (9 + 2) → isDfreeMask (9 + 2) 2 mk = true → ∃ c ∈ df_9_2, mk ∈ c :=
  dfree_cover_of_tree (9 + 2) 2 df_9_2 (by decide)
private def df_9_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 33, 48, 64, 65, 66, 67, 96, 97, 128], [129, 130, 131, 132, 134, 192, 193, 194, 195, 256, 258, 260, 262, 264, 268, 384, 386, 388, 390, 512], [516, 520, 524, 528, 536, 768, 772, 776, 780, 1024, 1032, 1040, 1048, 1056, 1072, 1536, 1544, 1552, 1560, 2048], [2049, 2064, 2080, 2081, 2096, 2112, 2113, 2144, 2145, 3072, 3088, 3104, 3120]]
private lemma cov_9_3 : ∀ mk : ℕ, mk < 1 <<< (9 + 3) → isDfreeMask (9 + 3) 3 mk = true → ∃ c ∈ df_9_3, mk ∈ c :=
  dfree_cover_of_tree (9 + 3) 3 df_9_3 (by decide)
private def df_9_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 65, 96, 128, 129, 130, 131, 192], [193, 256, 258, 260, 262, 384, 386, 512, 516, 520, 524, 768, 772, 1024, 1032, 1040, 1048, 1536, 1544, 2048], [2064, 2080, 2096, 3072, 3088, 4096, 4097, 4128, 4160, 4161, 4192, 6144, 6176]]
private lemma cov_9_4 : ∀ mk : ℕ, mk < 1 <<< (9 + 4) → isDfreeMask (9 + 4) 4 mk = true → ∃ c ∈ df_9_4, mk ∈ c :=
  dfree_cover_of_tree (9 + 4) 4 df_9_4 (by decide)
private def df_9_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 129, 192, 256, 258, 384], [512, 516, 768, 1024, 1032, 1536, 2048, 2064, 3072, 4096, 4128, 6144, 8192, 8193, 8256, 12288]]
private lemma cov_9_5 : ∀ mk : ℕ, mk < 1 <<< (9 + 5) → isDfreeMask (9 + 5) 5 mk = true → ∃ c ∈ df_9_5, mk ∈ c :=
  dfree_cover_of_tree (9 + 5) 5 df_9_5 (by decide)
private def df_9_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384, 16385, 24576]]
private lemma cov_9_6 : ∀ mk : ℕ, mk < 1 <<< (9 + 6) → isDfreeMask (9 + 6) 6 mk = true → ∃ c ∈ df_9_6, mk ∈ c :=
  dfree_cover_of_tree (9 + 6) 6 df_9_6 (by decide)
private def df_9_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384, 24576, 32768, 32769, 49152]]
private lemma cov_9_7 : ∀ mk : ℕ, mk < 1 <<< (9 + 7) → isDfreeMask (9 + 7) 7 mk = true → ∃ c ∈ df_9_7, mk ∈ c :=
  dfree_cover_of_tree (9 + 7) 7 df_9_7 (by decide)

private lemma exactDmax_le_fast (m d : ℕ) (hm8 : 8 ≤ m) (hm9 : m ≤ 9) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    exactDmax m d ≤ exactDmaxFast m d := by
  have hm : m = 8 ∨ m = 9 := by omega
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hm with rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_8_7 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_9_7 (by decide)

private def checkAllR3_8_9 : Bool :=
  [8, 9].all fun m =>
    (List.range 7).all fun i1 =>
      let d1 := i1 + 1
      (List.range 7).all fun i2 =>
        let d2 := i2 + 1
        (List.range 7).all fun i3 =>
          let d3 := i3 + 1
          if d1 ≤ d2 ∧ d2 ≤ d3 ∧ d1 + d2 + d3 ≤ m - 2 then
            (List.range (exactDmaxFast m d1 + 1)).all fun W1 =>
              (List.range (exactDmaxFast m d2 + 1)).all fun W2 =>
                (List.range (exactDmaxFast m d3 + 1)).all fun W3 =>
                  let eC1 := svBoundMicro m d1 W1
                  let eC2 := svBoundMicro m d2 W2
                  let eC3 := svBoundMicro m d3 W3
                  let e12 := e12Micro m d1 d2 W1 W2
                  let e13 := e12Micro m d1 d3 W1 W3
                  let e23 := e12Micro m d2 d3 W2 W3
                  let aR := m - 1 - d1 - d2 - d3
                  let bR := m - 2 - d1 - d2 - d3
                  decide (3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + aR * bR + (aR + bR) * (W1 + W2 + W3)) <
                    (4 * m - 1) * (4 * m - 2))
          else true

private lemma ok_R3_8_9 : checkAllR3_8_9 = true := by decide

private lemma close_R3_8_9 (m : ℕ) (hm8 : 8 ≤ m) (hm9 : m ≤ 9) (hR3 : R3Micro m) : False := by
  rcases hR3 with ⟨d1, d2, d3, hd1, hd1_7, hd12, hd23, hsum, W1, W2, W3, hW1, hW2, hW3,
    eC1, eC2, eC3, e12, e13, e23, heC1, heC2, heC3, he12, he13, he23, _, htot⟩
  have hd2_7 : d2 ≤ 7 := by omega
  have hd3_7 : d3 ≤ 7 := by omega
  have hW1' : W1 ≤ exactDmaxFast m d1 := hW1.trans (exactDmax_le_fast m d1 hm8 hm9 hd1 hd1_7)
  have hW2' : W2 ≤ exactDmaxFast m d2 := hW2.trans (exactDmax_le_fast m d2 hm8 hm9 (by omega) hd2_7)
  have hW3' : W3 ≤ exactDmaxFast m d3 := hW3.trans (exactDmax_le_fast m d3 hm8 hm9 (by omega) hd3_7)
  have h1 := List.all_eq_true.mp ok_R3_8_9 m (by simp; omega)
  have h2 := List.all_eq_true.mp h1 (d1 - 1) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (d2 - 1) (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 (d3 - 1) (List.mem_range.mpr (by omega))
  have hd1e : d1 - 1 + 1 = d1 := by omega
  have hd2e : d2 - 1 + 1 = d2 := by omega
  have hd3e : d3 - 1 + 1 = d3 := by omega
  simp only [hd1e, hd2e, hd3e] at h4
  rw [if_pos ⟨hd12, hd23, hsum⟩] at h4
  have h5 := List.all_eq_true.mp h4 W1 (List.mem_range.mpr (by omega))
  have h6 := List.all_eq_true.mp h5 W2 (List.mem_range.mpr (by omega))
  have h7 := List.all_eq_true.mp h6 W3 (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at h7
  omega

/-- Unified constant-stack-depth arithmetic checker for a single `r = 2` box closed by `F1-Exact` + `Kneser` + `BipGHLM`. -/
private def checkR2ArithOk (m d1 d2 W1 W2 T0 Wkn ex delta : ℕ) (st1 st2 oa1 oa2 oj1 oj2 : List ℕ) : Bool :=
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  let nR := aR + bR
  let den := nR - 1
  let voss := (m + 3) / 2
  if ¬ (2 ≤ delta ∧ delta ≤ aR ∧ delta ≤ bR ∧
        nR * Wkn + 2 * ex + den < T0 ∧
        den * (delta - 1) < T0 - 2 * ex - nR * Wkn) then false
  else
    let Nu := T0 - 2 * ex - Wkn
    (List.range (aR + 1 - delta)).all fun ia =>
      let aK := delta + ia
      (List.range (bR + 1 - delta)).all fun ib =>
        let bK := delta + ib
        let eK := jacksonBound m aK bK
        let rhs := (aK + bK - 1) * Nu
        if min aK bK ≤ m - 1 then
          decide (den * (eK + (aK + bK) * Wkn) < rhs) ||
          checkCase1PairLt aK bK W1 W2 den eK rhs st1 oa1 st2 oa2 ||
          checkB2JointLt aK bK delta W1 W2 Wkn den eK rhs oj1 oj2
        else
          decide (voss ≤ delta) ||
          checkB2JointLt aK bK delta W1 W2 Wkn den eK rhs oj1 oj2

/-- Master parametric `R2Micro` core closure lemma (for fixed `(m, d1, d2, W1, W2)` and lower bound `T0` on
`e(R) + sum(w1 + w2)`, with arbitrary valid `opp_adj` tables `oj1, oj2` on edges of `K`). -/
private lemma close_r2_box_core
    (hghlm : BipGHLM) (hjvz : JacksonVZ) (htp : Top1PeelAndKonig)
    (m d1 d2 W1 W2 T0 Wkn delta : ℕ)
    (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2) (hdsum : d1 + d2 ≤ 2 * m - 2)
    (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d1 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d2 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧
        w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧
        w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y)))
    (cls : List (List (ℕ × ℕ)))
    (hkn_chk : checkKneserCliques m d1 d2 W1 W2 Wkn cls = true)
    (st1 st2 oa1 oa2 oj1 oj2 : List ℕ)
    (hst1_len : W1 < st1.length) (hst2_len : W2 < st2.length)
    (hoa1_len : W1 < oa1.length) (hoa2_len : W2 < oa2.length)
    (hst1_chk : checkSameTradeTable m d1 W1 (delta - 1) 1 (m - delta + 1) st1 = true)
    (hst2_chk : checkSameTradeTable m d2 W2 (delta - 1) 1 (m - delta + 1) st2 = true)
    (hoa1_chk : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) false oa1 = true)
    (hoa2_chk : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) false oa2 = true)
    (hoj_prop : ∀ K : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)),
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
          (∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1)) →
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        (w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0) ∧
        (w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0)))
    (harith : checkR2ArithOk m d1 d2 W1 W2 T0 Wkn (cliqueExCap Wkn cls) delta st1 st2 oa1 oa2 oj1 oj2 = true) :
    False := by
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  let nR := aR + bR
  let den := nR - 1
  let ex := cliqueExCap Wkn cls
  unfold checkR2ArithOk at harith
  dsimp only [] at harith
  by_cases hpre : 2 ≤ delta ∧ delta ≤ aR ∧ delta ≤ bR ∧
      nR * Wkn + 2 * ex + den < T0 ∧ den * (delta - 1) < T0 - 2 * ex - nR * Wkn
  · rw [if_neg (not_not.mpr hpre)] at harith
    rcases hpre with ⟨hdel2, hdelA, hdelB, hTbig, hdel_strict⟩
    let Nu := T0 - 2 * ex - Wkn
    let umin := Nu - den * Wkn
    let wc : Fin aR ⊕ Fin bR → ℕ := fun v => min (w1 v + w2 v) Wkn
    let u : Fin aR ⊕ Fin bR → ℕ := fun v => Nu - den * wc v
    have hcard_univ : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card = nR := by
      simp [nR, aR, bR]
    have hkn_sum := sum_w_le_kneser_cliques hw hkn cls hkn_chk Finset.univ
    have hsum_wc : T0 - 2 * ex ≤ bipEdgesIn R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, wc v := by
      have h1 : bipEdgesIn R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (w1 v + w2 v) ≥ T0 := hT0
      have h2 : (∑ v : Fin aR ⊕ Fin bR, (w1 v + w2 v)) ≤ (∑ v : Fin aR ⊕ Fin bR, wc v) + 2 * ex := hkn_sum
      omega
    have hden_Wkn : den * Wkn ≤ Nu := by
      have h1 : den * Wkn + Wkn = nR * Wkn := by
        have hpos : 1 ≤ nR := by omega
        calc den * Wkn + Wkn = (nR - 1 + 1) * Wkn := by dsimp only [den]; ring
          _ = nR * Wkn := by rw [Nat.sub_add_cancel hpos]
      dsimp only [Nu]; omega
    have hu_ge : ∀ v, umin ≤ u v := fun v => by
      have h1 : wc v ≤ Wkn := min_le_right _ _
      have h2 : den * wc v ≤ den * Wkn := Nat.mul_le_mul_left den h1
      dsimp only [u, umin]; omega
    have hphi1_univ : phi1 (Finset.univ : Finset (Fin aR ⊕ Fin bR)) u ≤ den * bipEdgesIn R Finset.univ := by
      unfold phi1
      have hne : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).Nonempty :=
        ⟨Sum.inl ⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image Finset.univ u hne
      have hmax_ge : umin ≤ ((Finset.univ.image u).max.getD 0) := by
        have hmem : u v0 ∈ Finset.univ.image u := Finset.mem_image_of_mem u (Finset.mem_univ v0)
        obtain ⟨M, hM⟩ := Finset.max_of_nonempty ⟨u v0, hmem⟩
        rw [hM]; exact (hu_ge v0).trans (Finset.le_max_of_eq hmem hM)
      have hsum_u : (∑ v : Fin aR ⊕ Fin bR, u v) + den * (∑ v : Fin aR ⊕ Fin bR, wc v) = nR * Nu := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have heq : ∀ v : Fin aR ⊕ Fin bR, u v + den * wc v = Nu := fun v => by
          have h1 : den * wc v ≤ den * Wkn := Nat.mul_le_mul_left den (min_le_right _ _)
          dsimp only [u]; omega
        simp only [heq, Finset.sum_const, hcard_univ, smul_eq_mul]
      have hNu_eq : den * Nu + den * Wkn = den * (T0 - 2 * ex) := by
        have hWle : Wkn ≤ T0 - 2 * ex := by
          have h1 : 1 * Wkn ≤ nR * Wkn := Nat.mul_le_mul_right Wkn (by omega)
          omega
        calc den * Nu + den * Wkn = den * (Nu + Wkn) := by ring
          _ = den * (T0 - 2 * ex) := by dsimp only [Nu]; rw [Nat.sub_add_cancel hWle]
      have hnR_Nu : nR * Nu = den * Nu + Nu := by
        have hpos : 1 ≤ nR := by omega
        calc nR * Nu = (nR - 1 + 1) * Nu := by rw [Nat.sub_add_cancel hpos]
          _ = den * Nu + Nu := by dsimp only [den]; ring
      have hsum_le : (∑ v : Fin aR ⊕ Fin bR, u v) - umin ≤ den * bipEdgesIn R Finset.univ := by
        have h2 : den * (T0 - 2 * ex) ≤ den * bipEdgesIn R Finset.univ + den * (∑ v, wc v) := by
          have h3 := Nat.mul_le_mul_left den hsum_wc
          rw [Nat.mul_add] at h3; exact h3
        dsimp only [umin]; omega
      omega
    have humin_gt : den < umin := by
      have h1 : den * Wkn + Wkn = nR * Wkn := by
        have hpos : 1 ≤ nR := by omega
        calc den * Wkn + Wkn = (nR - 1 + 1) * Wkn := by dsimp only [den]; ring
          _ = nR * Wkn := by rw [Nat.sub_add_cancel hpos]
      dsimp only [umin, Nu]; omega
    obtain ⟨K, hK3, hKc, hK2c, hKphi, hKdeg⟩ :=
      htp.1 den aR bR umin (by omega) humin_gt (by omega)
        R hRb u hu_ge hphi1_univ
    have hKdeg_del : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card := by
      intro v hv; have hd := hKdeg v hv
      have hlt : den * (delta - 1) < umin := by
        have h1 : den * Wkn + Wkn = nR * Wkn := by
          have hpos : 1 ≤ nR := by omega
          calc den * Wkn + Wkn = (nR - 1 + 1) * Wkn := by dsimp only [den]; ring
            _ = nR * Wkn := by rw [Nat.sub_add_cancel hpos]
        dsimp only [umin, Nu]; omega
      by_contra hlt2; push_neg at hlt2
      have : den * (K.filter (R.Adj v)).card ≤ den * (delta - 1) := Nat.mul_le_mul_left den (by omega)
      omega
    -- Extract typed bipartite subgraph `H : SimpleGraph (Fin aK ⊕ Fin bK)`
    obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, hdegH, hdegA, hdegY⟩ := extract_bip_sub R hRb K
    let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
    let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
    have hKcard' : K.card = KA.card + KY.card := hKcard
    have hKL_eq : (K.filter (·.isLeft)).card = KA.card := by
      refine Finset.card_bij (fun z _ => match z with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
      · intro z hz; rw [Finset.mem_filter] at hz; cases z with
        | inl x => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩
        | inr y => simp at hz
      · intro z1 h1 z2 h2 heq; rw [Finset.mem_filter] at h1 h2
        cases z1 with
        | inl x1 => cases z2 with
          | inl x2 => exact congrArg Sum.inl heq
          | inr _ => simp at h2
        | inr _ => simp at h1
      · intro x hx; rw [Finset.mem_filter] at hx
        exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨hx.2, rfl⟩, rfl⟩
    have hKR_eq : (K.filter (·.isRight)).card = KY.card := by
      refine Finset.card_bij (fun z _ => match z with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
      · intro z hz; rw [Finset.mem_filter] at hz; cases z with
        | inl x => simp at hz
        | inr y => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩
      · intro z1 h1 z2 h2 heq; rw [Finset.mem_filter] at h1 h2
        cases z1 with
        | inl _ => simp at h1
        | inr y1 => cases z2 with
          | inl _ => simp at h2
          | inr y2 => exact congrArg Sum.inr heq
      · intro y hy; rw [Finset.mem_filter] at hy
        exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨hy.2, rfl⟩, rfl⟩
    have hKA_le : KA.card ≤ aR := (Finset.card_le_univ KA).trans (by simp)
    have hKY_le : KY.card ≤ bR := (Finset.card_le_univ KY).trans (by simp)
    have hKA_pos : 0 < KA.card := by
      by_contra h0; push_neg at h0
      have hKY_ge : 3 ≤ KY.card := by omega
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < KY.card)
      have hyK : Sum.inr y0 ∈ K := (Finset.mem_filter.mp hy0).2
      have hdy := hKdeg_del (Sum.inr y0) hyK
      have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := by
        intro z hz; rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hl
        · exact hl
      have := (Finset.card_le_card hsub).trans_eq hKL_eq; omega
    have hKY_pos : 0 < KY.card := by
      by_contra h0; push_neg at h0
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hKA_pos
      have hxK : Sum.inl x0 ∈ K := (Finset.mem_filter.mp hx0).2
      have hdx := hKdeg_del (Sum.inl x0) hxK
      have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := by
        intro z hz; rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hr
      have := (Finset.card_le_card hsub).trans_eq hKR_eq; omega
    have hKA_ge : delta ≤ KA.card := by
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hKY_pos
      have hdy := hKdeg_del (Sum.inr y0) (Finset.mem_filter.mp hy0).2
      have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := by
        intro z hz; rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hl
        · exact hl
      exact hdy.trans ((Finset.card_le_card hsub).trans_eq hKL_eq)
    have hKY_ge : delta ≤ KY.card := by
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hKA_pos
      have hdx := hKdeg_del (Sum.inl x0) (Finset.mem_filter.mp hx0).2
      have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := by
        intro z hz; rw [Finset.mem_filter] at hz ⊢
        refine ⟨hz.1, ?_⟩
        rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hr
      exact hdx.trans ((Finset.card_le_card hsub).trans_eq hKR_eq)
    have hH2c := two_conn_of_iso emb hadj hKc hK2c
    have hHdeg : ∀ v : Fin KA.card ⊕ Fin KY.card, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card := by
      intro v; rw [hdegH v]; exact hKdeg_del (emb v).val (emb v).2
    have hHfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H) := by
      intro k hk ⟨embC⟩
      let hom : H →g R := { toFun := fun z => (emb z).val, map_rel' := fun h => (hadj _ _).mp h }
      have hinj : Function.Injective hom := fun x y h => emb.injective (Subtype.ext h)
      exact hRfree k hk ⟨⟨⟨hom ∘ embC.toHom, fun h => hom.map_rel (embC.toHom.map_rel h)⟩, hinj.comp embC.injective⟩⟩
    -- Jackson edge bound on `H`:
    have heK_le : bipEdgesIn R K ≤ jacksonBound m KA.card KY.card := by
      rw [hEeq]; exact hjvz.1 m KA.card KY.card hm H hHb hHfree
    -- Lower bound on `den * (eK + sum_K wc)` from `phi1 K u ≤ den * eK`:
    have hphi_lower : (KA.card + KY.card - 1) * Nu ≤ den * (bipEdgesIn R K + ∑ v ∈ K, wc v) := by
      unfold phi1 at hKphi
      have hmax_le : ((K.image u).max.getD 0) ≤ Nu := by
        have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨M, hM⟩ := Finset.max_of_nonempty (hKne.image u)
        rw [hM]
        have hmem := Finset.mem_of_max hM
        rw [Finset.mem_image] at hmem
        obtain ⟨v, _, rfl⟩ := hmem
        exact Nat.sub_le Nu _
      have hsum_K : (∑ v ∈ K, u v) + den * (∑ v ∈ K, wc v) = K.card * Nu := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have heq : ∀ v ∈ K, u v + den * wc v = Nu := fun v _ => by
          have h1 : den * wc v ≤ den * Wkn := Nat.mul_le_mul_left den (min_le_right _ _)
          dsimp only [u]; omega
        rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
      rw [hKcard'] at hsum_K
      have hsub_ge : (KA.card + KY.card - 1) * Nu ≤ (∑ v ∈ K, u v) - ((K.image u).max.getD 0) + den * (∑ v ∈ K, wc v) := by
        have hK2 : 1 ≤ KA.card + KY.card := by omega
        have hmul : (KA.card + KY.card - 1) * Nu + Nu = (KA.card + KY.card) * Nu := by
          calc (KA.card + KY.card - 1) * Nu + Nu = (KA.card + KY.card - 1 + 1) * Nu := by ring
            _ = (KA.card + KY.card) * Nu := by rw [Nat.sub_add_cancel hK2]
        omega
      rw [Nat.mul_add]; omega
    -- Opposite-side adjacent paths in `K` (valid in BOTH Case I and Case II via `cycle_of_path_and_adj`!):
    have hopp_paths : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
          (∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) := by
      intro x hx y hy hxL hyR hxy
      let x' := emb.symm ⟨x, hx⟩
      let y' := emb.symm ⟨y, hy⟩
      have hne' : x' ≠ y' := fun h => by
        have h1 : x = y := congrArg Subtype.val (emb.symm.injective h)
        subst h1; cases x <;> simp at hxL hyR
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by omega) x' y' hne'
      have hodd : ℓ % 2 = 1 := by
        obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
        have hpar := bip_walk_parity hHb P0
        have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
        have hy'L : y'.isLeft = false := by
          have hyL : y.isLeft = false := by cases y <;> simp at hyR ⊢
          cases hyc : y'.isLeft
          · rfl
          · exfalso; have := (hisL y').mpr hyc; simp [y', hyL] at this
        have hne_par : ℓ % 2 ≠ 0 := by
          intro h0; have := hpar.mpr (by rw [hP0l]; omega); rw [hx'L, hy'L] at this; cases this
        omega
      let l0 := (ℓ + 1) / 2
      have hl0_ge : 2 ≤ l0 := by omega
      have h2l0 : 2 * l0 - 1 = ℓ := by omega
      have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
        intro j hj
        obtain ⟨P, hPp, hPl⟩ := hPex j hj
        obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
        have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
        have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
        exact ⟨Q.copy he1 he2,
          by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup,
          by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
      have hl0_hi : l0 + delta - 2 ≤ m - 1 := by
        by_contra hbig; push_neg at hbig
        obtain ⟨P, hPp, hPl⟩ := hpaths (delta - 2) (by omega)
        have hk_ge : m ≤ l0 + (delta - 2) := by omega
        exact hRfree (l0 + (delta - 2)) hk_ge (cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) P hPp hPl)
      exact ⟨l0, hl0_ge, hl0_hi, hpaths⟩
    have hopp_K := hoj_prop K hopp_paths
    have hKA_ne : (K.filter (·.isLeft)).Nonempty := Finset.card_pos.mp (by rw [hKL_eq]; exact hKA_pos)
    have hKY_ne : (K.filter (·.isRight)).Nonempty := Finset.card_pos.mp (by rw [hKR_eq]; exact hKY_pos)
    have hb2_kill : checkB2JointLt KA.card KY.card delta W1 W2 Wkn den (jacksonBound m KA.card KY.card)
        ((KA.card + KY.card - 1) * Nu) oj1 oj2 = true → False := by
      intro hchk
      obtain ⟨a1, a2, y1, y2, ha1, ha2, hy1, hy2, hsw⟩ :=
        exists_b2_joint_bound hRb (fun v _ => hw v) hKdeg_del (by omega) oj1 oj2
          (fun x hx y hy hxL hyR hxy => (hopp_K x hx y hy hxL hyR hxy).1)
          (fun x hx y hy hxL hyR hxy => (hopp_K x hx y hy hxL hyR hxy).2)
          hKA_ne hKY_ne
      rw [hKL_eq, hKR_eq] at hsw
      unfold checkB2JointLt at hchk
      have h1 := List.all_eq_true.mp hchk a1 (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 a2 (List.mem_range.mpr (by omega))
      have h3 := List.all_eq_true.mp h2 y1 (List.mem_range.mpr (by omega))
      have h4 := List.all_eq_true.mp h3 y2 (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at h4
      have hmul := Nat.mul_le_mul_left den (Nat.add_le_add heK_le hsw)
      exact absurd (hphi_lower.trans hmul) (not_le.mpr h4)
    -- Extract the `(KA.card, KY.card)` arithmetic inequality from `harith`!
    have hbox := List.all_eq_true.mp (List.all_eq_true.mp harith (KA.card - delta) (List.mem_range.mpr (by omega)))
      (KY.card - delta) (List.mem_range.mpr (by omega))
    have hia : delta + (KA.card - delta) = KA.card := by omega
    have hib : delta + (KY.card - delta) = KY.card := by omega
    simp only [hia, hib] at hbox
    by_cases hC1 : min KA.card KY.card ≤ m - 1
    · rw [if_pos hC1, Bool.or_eq_true, Bool.or_eq_true] at hbox
      rcases hbox with (hWkn_win | hC1_win) | hB2_win
      · rw [decide_eq_true_eq] at hWkn_win
        have hsw1_a : (∑ v ∈ K, wc v) ≤ (KA.card + KY.card) * Wkn := by
          calc (∑ v ∈ K, wc v) ≤ ∑ _ ∈ K, Wkn := Finset.sum_le_sum fun v _ => min_le_right _ _
            _ = K.card * Wkn := by simp
            _ = (KA.card + KY.card) * Wkn := by rw [hKcard']
        have hmul := Nat.mul_le_mul_left den (Nat.add_le_add heK_le hsw1_a)
        exact absurd (hphi_lower.trans hmul) (not_le.mpr hWkn_win)
      · -- Derive Case-I trade bounds from `same_trade_of_table` + `opp_trade_of_table`!
        have hsame_K : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
            w1 y ≤ st1.getD (w1 x) 0 ∧ w2 y ≤ st2.getD (w2 x) 0 := by
          intro x hx y hy hxy hsame
          let x' := emb.symm ⟨x, hx⟩
          let y' := emb.symm ⟨y, hy⟩
          have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (emb.symm.injective h))
          obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by omega) x' y' hne'
          have hx'y' : x'.isLeft = y'.isLeft := by
            have h1 := hisL x'; have h2 := hisL y'
            have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
            have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
            rw [he1] at h1; rw [he2] at h2
            cases hxL : x'.isLeft <;> cases hyL : y'.isLeft <;> simp only [hxL, hyL] at h1 h2 ⊢
            · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
            · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
          have hev : ℓ % 2 = 0 := by
            obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
            have := (bip_walk_parity hHb P0).mp hx'y'; rw [hP0l] at this; omega
          let l0 := ℓ / 2
          have hl0_hi : l0 ≤ m - delta + 1 := by
            obtain ⟨Pmax, hPp, hPl⟩ := hPex (delta - 2) (by omega)
            have hwl := walk_len_le_two_sides hHb Pmax hPp
            cases hxL : x'.isLeft
            · have hxr : x'.isRight = true := by cases hx' : x' <;> simp [hx'] at hxL ⊢
              have hyL : y'.isLeft = false := by rw [← hx'y', hxL]
              have hyr : y'.isRight = true := by cases hy' : y' <;> simp [hy'] at hyL ⊢
              have hlen_le : Pmax.length ≤ 2 * min KA.card KY.card := by
                have ⟨h1, h2⟩ := hwl.2.1 hxr hyr
                by_cases hle : KA.card ≤ KY.card
                · rw [min_eq_left hle]; exact h1
                · rw [min_eq_right (by omega)]; exact h2.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
              omega
            · have hyL : y'.isLeft = true := by rw [← hx'y', hxL]
              have hlen_le : Pmax.length ≤ 2 * min KA.card KY.card := by
                have ⟨h1, h2⟩ := hwl.1 hxL hyL
                by_cases hle : KA.card ≤ KY.card
                · rw [min_eq_left hle]; exact h1.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
                · rw [min_eq_right (by omega)]; exact h2
              omega
          have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) := by
            intro j hj
            obtain ⟨P, hPp, hPl⟩ := hPex j hj
            obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
            have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
            have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
            exact ⟨Q.copy he1 he2,
              by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup,
              by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
          exact ⟨same_trade_of_table (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) st1 hst1_chk hxy hsame
                  (by have := (hw x).1; omega) l0 (by omega) hl0_hi (by omega) hpaths,
                 same_trade_of_table (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) st2 hst2_chk hxy hsame
                  (by have := (hw x).2; omega) l0 (by omega) hl0_hi (by omega) hpaths⟩
        have hopp_all_K : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight →
            (w1 y ≤ oa1.getD (w1 x) 0 ∧ w1 x ≤ oa1.getD (w1 y) 0) ∧
            (w2 y ≤ oa2.getD (w2 x) 0 ∧ w2 x ≤ oa2.getD (w2 y) 0) := by
          intro x hx y hy hxL hyR
          let x' := emb.symm ⟨x, hx⟩
          let y' := emb.symm ⟨y, hy⟩
          have hne' : x' ≠ y' := fun h => by
            have h1 : x = y := congrArg Subtype.val (emb.symm.injective h)
            subst h1; cases x <;> simp at hxL hyR
          obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by omega) x' y' hne'
          have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
          have hy'L : y'.isLeft = false := by
            have hyL : y.isLeft = false := by cases y <;> simp at hyR ⊢
            cases hyc : y'.isLeft
            · rfl
            · exfalso; have := (hisL y').mpr hyc; simp [y', hyL] at this
          have hodd : ℓ % 2 = 1 := by
            obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
            have hpar := bip_walk_parity hHb P0
            have hne0 : ℓ % 2 ≠ 0 := by
              intro h0; have := hpar.mpr (by rw [hP0l]; omega); rw [hx'L, hy'L] at this; cases this
            omega
          let l0 := (ℓ + 1) / 2
          have hl0_hi : l0 ≤ m - delta + 1 := by
            obtain ⟨Pmax, hPp, hPl⟩ := hPex (delta - 2) (by omega)
            have hlen_le : Pmax.length ≤ 2 * min KA.card KY.card - 1 := by
              have ⟨h1, h2⟩ := (walk_len_le_two_sides hHb Pmax hPp).2.2 (by rw [hx'L, hy'L]; decide); by_cases hle : KA.card ≤ KY.card <;> [rw [min_eq_left hle]; rw [min_eq_right (by omega)]] <;> omega
            omega
          have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
            intro j hj
            obtain ⟨P, hPp, hPl⟩ := hPex j hj
            obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
            have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
            have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
            exact ⟨Q.copy he1 he2,
              by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup,
              by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
          exact ⟨opp_trade_of_table (fun v => (hw v).1) (fun u v hu hv => (htrade_opp u v hu hv).1) oa1 hoa1_chk hxL hyR
                  (by have := (hw x).1; omega) (by have := (hw y).1; omega) (fun h => by cases h)
                  l0 (by omega) hl0_hi (by omega) hpaths,
                 opp_trade_of_table (fun v => (hw v).2) (fun u v hu hv => (htrade_opp u v hu hv).2) oa2 hoa2_chk hxL hyR
                  (by have := (hw x).2; omega) (by have := (hw y).2; omega) (fun h => by cases h)
                  l0 (by omega) hl0_hi (by omega) hpaths⟩
        obtain ⟨MA1, MY1, hMA1, hMY1, hoa1a, hoa1b, hs1⟩ := exists_case1_weight_bound (fun v _ => (hw v).1) st1 oa1
          (fun x hx y hy hxy hs => (hsame_K x hx y hy hxy hs).1)
          (fun x hx y hy hxL hyR => (hopp_all_K x hx y hy hxL hyR).1) hKA_ne hKY_ne
        obtain ⟨MA2, MY2, hMA2, hMY2, hoa2a, hoa2b, hs2⟩ := exists_case1_weight_bound (fun v _ => (hw v).2) st2 oa2
          (fun x hx y hy hxy hs => (hsame_K x hx y hy hxy hs).2)
          (fun x hx y hy hxL hyR => (hopp_all_K x hx y hy hxL hyR).2) hKA_ne hKY_ne
        rw [hKL_eq, hKR_eq] at hs1 hs2
        have hle_add : (∑ v ∈ K, wc v) ≤ (∑ v ∈ K, w1 v) + (∑ v ∈ K, w2 v) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun v _ => min_le_left _ _
        unfold checkCase1PairLt at hC1_win
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hC1_win MA1 (List.mem_range.mpr (by omega)))
          MY1 (List.mem_range.mpr (by omega))
        rw [if_pos ⟨hoa1a, hoa1b⟩] at h1
        have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 MA2 (List.mem_range.mpr (by omega)))
          MY2 (List.mem_range.mpr (by omega))
        rw [if_pos ⟨hoa2a, hoa2b⟩, decide_eq_true_eq] at h2
        have hsw : (∑ v ∈ K, wc v) ≤ _ := hle_add.trans (Nat.add_le_add hs1 hs2)
        have hmul := Nat.mul_le_mul_left den (Nat.add_le_add heK_le hsw)
        exact absurd (hphi_lower.trans hmul) (not_le.mpr h2)
      · exact hb2_kill hB2_win
    · rw [if_neg hC1, Bool.or_eq_true] at hbox
      rcases hbox with hvoss | hB2_win
      · rw [decide_eq_true_eq] at hvoss
        have hAm : m ≤ KA.card := by omega
        have hBm : m ≤ KY.card := by omega
        obtain ⟨k, hk, hC2k⟩ := hjvz.2 m KA.card KY.card hm hAm hBm H hHb hH2c
          (fun x => by rw [hdegA x]; exact hvoss.trans (hKdeg_del _ (emb (Sum.inl x)).2))
          (fun y => by rw [hdegY y]; exact hvoss.trans (hKdeg_del _ (emb (Sum.inr y)).2))
        exact hHfree k hk hC2k
      · exact hb2_kill hB2_win
  · rw [if_pos hpre] at harith; cases harith

/-- Helper: plain `opp_adj` table proof from `checkOppTradeTable` (for non-split boxes and Branch 1). -/
private lemma hoj_of_table {m d1 d2 W1 W2 delta : ℕ}
    {R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    {w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧
        w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧
        w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y)))
    (oj1 oj2 : List ℕ) (h1len : W1 < oj1.length) (h2len : W2 < oj2.length)
    (h1chk : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) true oj1 = true)
    (h2chk : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) true oj2 = true)
    (hdel : 2 ≤ delta) :
    ∀ K : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)),
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
          (∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1)) →
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        (w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0) ∧
        (w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0)) := by
  intro K hpaths x hx y hy hxL hyR hxy
  obtain ⟨l0, hl0_2, hl0_hi, hP⟩ := hpaths x hx y hy hxL hyR hxy
  exact ⟨opp_trade_of_table (fun v => (hw v).1) (fun u v hu hv => (htrade_opp u v hu hv).1) oj1 h1chk hxL hyR
          (by have := (hw x).1; omega) (by have := (hw y).1; omega) (fun _ => hxy)
          l0 hl0_2 (by omega) (by omega) hP,
         opp_trade_of_table (fun v => (hw v).2) (fun u v hu hv => (htrade_opp u v hu hv).2) oj2 h2chk hxL hyR
          (by have := (hw x).2; omega) (by have := (hw y).2; omega) (fun _ => hxy)
          l0 hl0_2 (by omega) (by omega) hP⟩

/-- Helper: tight `oj_tight = [4, 1, 0, 0, 0]` upgrade for `(8, 1, 1)` Branch 2 (`26 ≤ eC1 ∧ 26 ≤ eC2`). -/
private lemma hoj_tight_811 {W1 W2 : ℕ}
    {R : SimpleGraph (Fin (2 * 8 - 1 - 1 - 1) ⊕ Fin (2 * 8 - 2 - 1 - 1))}
    {w1 w2 : Fin (2 * 8 - 1 - 1 - 1) ⊕ Fin (2 * 8 - 2 - 1 - 1) → ℕ}
    {eC1 eC2 : ℕ} (he1 : 26 ≤ eC1) (he2 : 26 ≤ eC2)
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) (hW1 : W1 ≤ 4) (hW2 : W2 ≤ 4)
    (hcg1 : ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + 4 - 2 ≤ 8 - 1 →
      (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
      eC1 ≤ crossGhlmCKVal 8 4 (w1 x) (w1 y))
    (hcg2 : ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + 4 - 2 ≤ 8 - 1 →
      (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
      eC2 ≤ crossGhlmCKVal 8 4 (w2 x) (w2 y))
    (hplain : ∀ K : Finset (Fin (2 * 8 - 1 - 1 - 1) ⊕ Fin (2 * 8 - 2 - 1 - 1)),
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + 4 - 2 ≤ 8 - 1 ∧
          (∀ j : ℕ, j < 4 - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1)) →
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        (w1 y ≤ [4, 3, 2, 1, 0].getD (w1 x) 0 ∧ w1 x ≤ [4, 3, 2, 1, 0].getD (w1 y) 0) ∧
        (w2 y ≤ [4, 3, 2, 1, 0].getD (w2 x) 0 ∧ w2 x ≤ [4, 3, 2, 1, 0].getD (w2 y) 0))) :
    ∀ K : Finset (Fin (2 * 8 - 1 - 1 - 1) ⊕ Fin (2 * 8 - 2 - 1 - 1)),
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + 4 - 2 ≤ 8 - 1 ∧
          (∀ j : ℕ, j < 4 - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1)) →
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        (w1 y ≤ [4, 1, 0, 0, 0].getD (w1 x) 0 ∧ w1 x ≤ [4, 1, 0, 0, 0].getD (w1 y) 0) ∧
        (w2 y ≤ [4, 1, 0, 0, 0].getD (w2 x) 0 ∧ w2 x ≤ [4, 1, 0, 0, 0].getD (w2 y) 0)) := by
  have hstep : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 →
      b ≤ [4, 3, 2, 1, 0].getD a 0 → 26 ≤ crossGhlmCKVal 8 4 a b →
      b ≤ [4, 1, 0, 0, 0].getD a 0 ∧ a ≤ [4, 1, 0, 0, 0].getD b 0 := by
    intro a b ha hb hle hcg
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [crossGhlmCKVal] at hle hcg ⊢
  intro K hpaths x hx y hy hxL hyR hxy
  obtain ⟨l0, hl0_2, hl0_hi, hP⟩ := hpaths x hx y hy hxL hyR hxy
  have hP' : ∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1 := by
    intro ell h1 h2
    obtain ⟨P, hPp, hPl⟩ := hP (ell - l0) (by omega)
    exact ⟨P, hPp, by rw [hPl]; omega⟩
  have hc1 := le_trans he1 (hcg1 x y hxy l0 hl0_2 hl0_hi hP')
  have hc2 := le_trans he2 (hcg2 x y hxy l0 hl0_2 hl0_hi hP')
  have hp := hplain K hpaths x hx y hy hxL hyR hxy
  exact ⟨hstep (w1 x) (w1 y) (by have := (hw x).1; omega) (by have := (hw y).1; omega) hp.1.1 hc1,
         hstep (w2 x) (w2 y) (by have := (hw x).2; omega) (by have := (hw y).2; omega) hp.2.1 hc2⟩


/- ### Pre-verified `BipGHLM` Trade Tables and `Kneser` Cliques (`by decide` via `df`-covers) -/

private lemma ok_st_0 : checkSameTradeTable 8 1 2 3 1 5 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 8 1 2 3 1 5 df_8_1 [2, 2, 2] cov_8_1 (by decide)
private lemma ok_st_1 : checkSameTradeTable 8 1 3 3 1 5 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 8 1 3 3 1 5 df_8_1 [3, 3, 2, 1] cov_8_1 (by decide)
private lemma ok_st_2 : checkSameTradeTable 8 1 4 3 1 5 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 8 1 4 3 1 5 df_8_1 [4, 3, 2, 1, 0] cov_8_1 (by decide)
private lemma ok_st_3 : checkSameTradeTable 8 2 4 3 1 5 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 8 2 4 3 1 5 df_8_2 [4, 2, 2, 0, 0] cov_8_2 (by decide)
private lemma ok_st_4 : checkSameTradeTable 8 1 3 4 1 4 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 8 1 3 4 1 4 df_8_1 [3, 3, 2, 1] cov_8_1 (by decide)
private lemma ok_st_5 : checkSameTradeTable 8 2 3 4 1 4 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 8 2 3 4 1 4 df_8_2 [3, 2, 2, 0] cov_8_2 (by decide)
private lemma ok_st_6 : checkSameTradeTable 8 2 4 4 1 4 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 8 2 4 4 1 4 df_8_2 [4, 2, 2, 0, 0] cov_8_2 (by decide)
private lemma ok_st_7 : checkSameTradeTable 8 1 4 4 1 4 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 8 1 4 4 1 4 df_8_1 [4, 3, 2, 1, 0] cov_8_1 (by decide)
private lemma ok_st_8 : checkSameTradeTable 8 2 1 4 1 4 [1, 1] = true :=
  checkSameTradeTable_of_fast 8 2 1 4 1 4 df_8_2 [1, 1] cov_8_2 (by decide)
private lemma ok_st_9 : checkSameTradeTable 8 2 2 4 1 4 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 8 2 2 4 1 4 df_8_2 [2, 2, 2] cov_8_2 (by decide)
private lemma ok_st_10 : checkSameTradeTable 8 3 3 4 1 4 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 8 3 3 4 1 4 df_8_3 [3, 2, 2, 0] cov_8_3 (by decide)
private lemma ok_st_11 : checkSameTradeTable 8 2 3 6 1 2 [3, 1, 0, 0] = true :=
  checkSameTradeTable_of_fast 8 2 3 6 1 2 df_8_2 [3, 1, 0, 0] cov_8_2 (by decide)
private lemma ok_st_12 : checkSameTradeTable 8 2 4 6 1 2 [4, 1, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 8 2 4 6 1 2 df_8_2 [4, 1, 0, 0, 0] cov_8_2 (by decide)
private lemma ok_st_13 : checkSameTradeTable 9 1 2 4 1 5 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 9 1 2 4 1 5 df_9_1 [2, 2, 2] cov_9_1 (by decide)
private lemma ok_st_14 : checkSameTradeTable 9 1 4 4 1 5 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 9 1 4 4 1 5 df_9_1 [4, 3, 2, 1, 0] cov_9_1 (by decide)
private lemma ok_st_15 : checkSameTradeTable 9 1 3 4 1 5 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 9 1 3 4 1 5 df_9_1 [3, 3, 2, 1] cov_9_1 (by decide)
private lemma ok_st_16 : checkSameTradeTable 9 2 4 4 1 5 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 9 2 4 4 1 5 df_9_2 [4, 2, 2, 0, 0] cov_9_2 (by decide)
private lemma ok_st_17 : checkSameTradeTable 9 1 3 5 1 4 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 9 1 3 5 1 4 df_9_1 [3, 3, 2, 1] cov_9_1 (by decide)
private lemma ok_st_18 : checkSameTradeTable 9 2 3 5 1 4 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 9 2 3 5 1 4 df_9_2 [3, 2, 2, 0] cov_9_2 (by decide)
private lemma ok_st_19 : checkSameTradeTable 9 2 2 4 1 5 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 9 2 2 4 1 5 df_9_2 [2, 2, 2] cov_9_2 (by decide)
private lemma ok_st_20 : checkSameTradeTable 9 2 3 4 1 5 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 9 2 3 4 1 5 df_9_2 [3, 2, 2, 0] cov_9_2 (by decide)
private lemma ok_st_21 : checkSameTradeTable 9 3 4 5 1 4 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 9 3 4 5 1 4 df_9_3 [4, 2, 2, 0, 0] cov_9_3 (by decide)
private lemma ok_st_22 : checkSameTradeTable 9 1 4 6 1 3 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 9 1 4 6 1 3 df_9_1 [4, 2, 2, 0, 0] cov_9_1 (by decide)
private lemma ok_st_23 : checkSameTradeTable 9 3 3 6 1 3 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 9 3 3 6 1 3 df_9_3 [3, 2, 2, 0] cov_9_3 (by decide)
private lemma ok_st_24 : checkSameTradeTable 9 1 4 5 1 4 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 9 1 4 5 1 4 df_9_1 [4, 3, 2, 1, 0] cov_9_1 (by decide)
private lemma ok_st_25 : checkSameTradeTable 9 2 4 6 1 3 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 9 2 4 6 1 3 df_9_2 [4, 2, 2, 0, 0] cov_9_2 (by decide)
private lemma ok_st_26 : checkSameTradeTable 9 2 4 7 1 2 [4, 1, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 9 2 4 7 1 2 df_9_2 [4, 1, 0, 0, 0] cov_9_2 (by decide)
private lemma ok_st_27 : checkSameTradeTable 9 3 4 7 1 2 [4, 1, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 9 3 4 7 1 2 df_9_3 [4, 1, 0, 0, 0] cov_9_3 (by decide)
private lemma ok_op_0 : checkOppTradeTable 8 1 2 3 2 5 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 8 1 2 3 2 5 false df_8_1 [2, 2, 2] cov_8_1 (by decide)
private lemma ok_op_1 : checkOppTradeTable 8 1 3 3 2 5 false [3, 3, 3, 2] = true :=
  checkOppTradeTable_of_fast 8 1 3 3 2 5 false df_8_1 [3, 3, 3, 2] cov_8_1 (by decide)
private lemma ok_op_2 : checkOppTradeTable 8 1 2 3 2 5 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 8 1 2 3 2 5 true df_8_1 [2, 2, 2] cov_8_1 (by decide)
private lemma ok_op_3 : checkOppTradeTable 8 1 3 3 2 5 true [3, 3, 2, 1] = true :=
  checkOppTradeTable_of_fast 8 1 3 3 2 5 true df_8_1 [3, 3, 2, 1] cov_8_1 (by decide)
private lemma ok_op_4 : checkOppTradeTable 8 1 4 3 2 5 false [4, 4, 3, 2, 1] = true :=
  checkOppTradeTable_of_fast 8 1 4 3 2 5 false df_8_1 [4, 4, 3, 2, 1] cov_8_1 (by decide)
private lemma ok_op_5 : checkOppTradeTable 8 1 4 3 2 5 true [4, 3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 8 1 4 3 2 5 true df_8_1 [4, 3, 2, 1, 0] cov_8_1 (by decide)
private lemma ok_op_6 : checkOppTradeTable 8 2 4 3 2 5 false [4, 3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 8 2 4 3 2 5 false df_8_2 [4, 3, 2, 1, 0] cov_8_2 (by decide)
private lemma ok_op_7 : checkOppTradeTable 8 2 4 3 2 5 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 4 3 2 5 true df_8_2 [4, 2, 2, 0, 0] cov_8_2 (by decide)
private lemma ok_op_8 : checkOppTradeTable 8 1 3 4 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 8 1 3 4 2 4 false df_8_1 [3, 2, 2, 0] cov_8_1 (by decide)
private lemma ok_op_9 : checkOppTradeTable 8 2 3 4 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 8 2 3 4 2 4 false df_8_2 [3, 2, 2, 0] cov_8_2 (by decide)
private lemma ok_op_10 : checkOppTradeTable 8 1 3 4 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 8 1 3 4 2 4 true df_8_1 [3, 2, 2, 0] cov_8_1 (by decide)
private lemma ok_op_11 : checkOppTradeTable 8 2 3 4 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 8 2 3 4 2 4 true df_8_2 [3, 2, 2, 0] cov_8_2 (by decide)
private lemma ok_op_12 : checkOppTradeTable 8 2 4 4 2 4 false [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 4 4 2 4 false df_8_2 [4, 2, 2, 0, 0] cov_8_2 (by decide)
private lemma ok_op_13 : checkOppTradeTable 8 2 4 4 2 4 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 4 4 2 4 true df_8_2 [4, 2, 2, 0, 0] cov_8_2 (by decide)
private lemma ok_op_14 : checkOppTradeTable 8 1 4 4 2 4 false [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 1 4 4 2 4 false df_8_1 [4, 2, 2, 0, 0] cov_8_1 (by decide)
private lemma ok_op_15 : checkOppTradeTable 8 2 1 4 2 4 false [1, 1] = true :=
  checkOppTradeTable_of_fast 8 2 1 4 2 4 false df_8_2 [1, 1] cov_8_2 (by decide)
private lemma ok_op_16 : checkOppTradeTable 8 1 4 4 2 4 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 1 4 4 2 4 true df_8_1 [4, 2, 2, 0, 0] cov_8_1 (by decide)
private lemma ok_op_17 : checkOppTradeTable 8 2 1 4 2 4 true [1, 1] = true :=
  checkOppTradeTable_of_fast 8 2 1 4 2 4 true df_8_2 [1, 1] cov_8_2 (by decide)
private lemma ok_op_18 : checkOppTradeTable 8 2 2 4 2 4 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 8 2 2 4 2 4 false df_8_2 [2, 2, 2] cov_8_2 (by decide)
private lemma ok_op_19 : checkOppTradeTable 8 2 2 4 2 4 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 8 2 2 4 2 4 true df_8_2 [2, 2, 2] cov_8_2 (by decide)
private lemma ok_op_20 : checkOppTradeTable 8 3 3 4 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 8 3 3 4 2 4 false df_8_3 [3, 2, 2, 0] cov_8_3 (by decide)
private lemma ok_op_21 : checkOppTradeTable 8 3 3 4 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 8 3 3 4 2 4 true df_8_3 [3, 2, 2, 0] cov_8_3 (by decide)
private lemma ok_op_22 : checkOppTradeTable 8 2 3 6 2 2 false [3, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 3 6 2 2 false df_8_2 [3, 0, 0, 0] cov_8_2 (by decide)
private lemma ok_op_23 : checkOppTradeTable 8 2 4 6 2 2 false [4, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 4 6 2 2 false df_8_2 [4, 0, 0, 0, 0] cov_8_2 (by decide)
private lemma ok_op_24 : checkOppTradeTable 8 2 3 6 2 2 true [3, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 3 6 2 2 true df_8_2 [3, 0, 0, 0] cov_8_2 (by decide)
private lemma ok_op_25 : checkOppTradeTable 8 2 4 6 2 2 true [4, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 8 2 4 6 2 2 true df_8_2 [4, 0, 0, 0, 0] cov_8_2 (by decide)
private lemma ok_op_26 : checkOppTradeTable 9 1 2 4 2 5 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 9 1 2 4 2 5 false df_9_1 [2, 2, 2] cov_9_1 (by decide)
private lemma ok_op_27 : checkOppTradeTable 9 1 4 4 2 5 false [4, 4, 3, 2, 1] = true :=
  checkOppTradeTable_of_fast 9 1 4 4 2 5 false df_9_1 [4, 4, 3, 2, 1] cov_9_1 (by decide)
private lemma ok_op_28 : checkOppTradeTable 9 1 2 4 2 5 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 9 1 2 4 2 5 true df_9_1 [2, 2, 2] cov_9_1 (by decide)
private lemma ok_op_29 : checkOppTradeTable 9 1 4 4 2 5 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 1 4 4 2 5 true df_9_1 [4, 2, 2, 0, 0] cov_9_1 (by decide)
private lemma ok_op_30 : checkOppTradeTable 9 1 3 4 2 5 false [3, 3, 3, 2] = true :=
  checkOppTradeTable_of_fast 9 1 3 4 2 5 false df_9_1 [3, 3, 3, 2] cov_9_1 (by decide)
private lemma ok_op_31 : checkOppTradeTable 9 1 3 4 2 5 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 9 1 3 4 2 5 true df_9_1 [3, 2, 2, 0] cov_9_1 (by decide)
private lemma ok_op_32 : checkOppTradeTable 9 2 4 4 2 5 false [4, 3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 9 2 4 4 2 5 false df_9_2 [4, 3, 2, 1, 0] cov_9_2 (by decide)
private lemma ok_op_33 : checkOppTradeTable 9 2 4 4 2 5 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 2 4 4 2 5 true df_9_2 [4, 2, 2, 0, 0] cov_9_2 (by decide)
private lemma ok_op_34 : checkOppTradeTable 9 1 3 5 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 9 1 3 5 2 4 false df_9_1 [3, 2, 2, 0] cov_9_1 (by decide)
private lemma ok_op_35 : checkOppTradeTable 9 2 3 5 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 9 2 3 5 2 4 false df_9_2 [3, 2, 2, 0] cov_9_2 (by decide)
private lemma ok_op_36 : checkOppTradeTable 9 1 3 5 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 9 1 3 5 2 4 true df_9_1 [3, 2, 2, 0] cov_9_1 (by decide)
private lemma ok_op_37 : checkOppTradeTable 9 2 3 5 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 9 2 3 5 2 4 true df_9_2 [3, 2, 2, 0] cov_9_2 (by decide)
private lemma ok_op_38 : checkOppTradeTable 9 2 2 4 2 5 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 9 2 2 4 2 5 false df_9_2 [2, 2, 2] cov_9_2 (by decide)
private lemma ok_op_39 : checkOppTradeTable 9 2 2 4 2 5 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 9 2 2 4 2 5 true df_9_2 [2, 2, 2] cov_9_2 (by decide)
private lemma ok_op_40 : checkOppTradeTable 9 2 3 4 2 5 false [3, 3, 2, 1] = true :=
  checkOppTradeTable_of_fast 9 2 3 4 2 5 false df_9_2 [3, 3, 2, 1] cov_9_2 (by decide)
private lemma ok_op_41 : checkOppTradeTable 9 2 3 4 2 5 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 9 2 3 4 2 5 true df_9_2 [3, 2, 2, 0] cov_9_2 (by decide)
private lemma ok_op_42 : checkOppTradeTable 9 3 4 5 2 4 false [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 3 4 5 2 4 false df_9_3 [4, 2, 2, 0, 0] cov_9_3 (by decide)
private lemma ok_op_43 : checkOppTradeTable 9 3 4 5 2 4 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 3 4 5 2 4 true df_9_3 [4, 2, 2, 0, 0] cov_9_3 (by decide)
private lemma ok_op_44 : checkOppTradeTable 9 1 4 6 2 3 false [4, 2, 1, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 1 4 6 2 3 false df_9_1 [4, 2, 1, 0, 0] cov_9_1 (by decide)
private lemma ok_op_45 : checkOppTradeTable 9 3 3 6 2 3 false [3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 9 3 3 6 2 3 false df_9_3 [3, 2, 1, 0] cov_9_3 (by decide)
private lemma ok_op_46 : checkOppTradeTable 9 1 4 6 2 3 true [4, 2, 1, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 1 4 6 2 3 true df_9_1 [4, 2, 1, 0, 0] cov_9_1 (by decide)
private lemma ok_op_47 : checkOppTradeTable 9 3 3 6 2 3 true [3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 9 3 3 6 2 3 true df_9_3 [3, 2, 1, 0] cov_9_3 (by decide)
private lemma ok_op_48 : checkOppTradeTable 9 1 4 5 2 4 false [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 1 4 5 2 4 false df_9_1 [4, 2, 2, 0, 0] cov_9_1 (by decide)
private lemma ok_op_49 : checkOppTradeTable 9 1 4 5 2 4 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 1 4 5 2 4 true df_9_1 [4, 2, 2, 0, 0] cov_9_1 (by decide)
private lemma ok_op_50 : checkOppTradeTable 9 2 4 6 2 3 false [4, 2, 1, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 2 4 6 2 3 false df_9_2 [4, 2, 1, 0, 0] cov_9_2 (by decide)
private lemma ok_op_51 : checkOppTradeTable 9 2 4 6 2 3 true [4, 2, 1, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 2 4 6 2 3 true df_9_2 [4, 2, 1, 0, 0] cov_9_2 (by decide)
private lemma ok_op_52 : checkOppTradeTable 9 2 4 7 2 2 false [4, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 2 4 7 2 2 false df_9_2 [4, 0, 0, 0, 0] cov_9_2 (by decide)
private lemma ok_op_53 : checkOppTradeTable 9 3 4 7 2 2 false [4, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 3 4 7 2 2 false df_9_3 [4, 0, 0, 0, 0] cov_9_3 (by decide)
private lemma ok_op_54 : checkOppTradeTable 9 2 4 7 2 2 true [4, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 2 4 7 2 2 true df_9_2 [4, 0, 0, 0, 0] cov_9_2 (by decide)
private lemma ok_op_55 : checkOppTradeTable 9 3 4 7 2 2 true [4, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 9 3 4 7 2 2 true df_9_3 [4, 0, 0, 0, 0] cov_9_3 (by decide)
private def ws_0 : List ℕ := [3, 49, 50, 51, 73, 120, 122, 123, 134, 135, 182, 204, 206, 207, 252, 253, 254]
private lemma cov_ws_0 : checkWsetCover (8 + 1) 8 2 2 df_8_1 ws_0 = true := by decide
private def ws_1 : List ℕ := [123, 254, 255]
private lemma cov_ws_1 : checkWsetCover (8 + 1) 8 4 4 df_8_1 ws_1 = true := by decide
private def ws_2 : List ℕ := [51, 73, 123, 182, 183, 206, 207, 254, 255]
private lemma cov_ws_2 : checkWsetCover (8 + 1) 8 3 3 df_8_1 ws_2 = true := by decide
private def ws_3 : List ℕ := [123, 206, 254, 255]
private lemma cov_ws_3 : checkWsetCover (8 + 1) 8 4 3 df_8_1 ws_3 = true := by decide
private def ws_4 : List ℕ := [123, 206, 254, 255]
private lemma cov_ws_4 : checkWsetCover (8 + 1) 8 3 4 df_8_1 ws_4 = true := by decide
private def ws_5 : List ℕ := [115, 222, 255]
private lemma cov_ws_5 : checkWsetCover (8 + 2) 8 4 4 df_8_2 ws_5 = true := by decide
private def ws_6 : List ℕ := [115, 119, 142, 220, 222, 223, 251, 254, 255]
private lemma cov_ws_6 : checkWsetCover (8 + 2) 8 3 3 df_8_2 ws_6 = true := by decide
private def ws_7 : List ℕ := [51, 73, 123, 182, 183, 204, 206, 207, 252, 253, 254, 255]
private lemma cov_ws_7 : checkWsetCover (8 + 1) 8 3 2 df_8_1 ws_7 = true := by decide
private def ws_8 : List ℕ := [115, 222, 255]
private lemma cov_ws_8 : checkWsetCover (8 + 2) 8 4 3 df_8_2 ws_8 = true := by decide
private def ws_9 : List ℕ := [51, 73, 123, 182, 183, 204, 206, 207, 252, 253, 254, 255]
private lemma cov_ws_9 : checkWsetCover (8 + 1) 8 2 3 df_8_1 ws_9 = true := by decide
private def ws_10 : List ℕ := [115, 222, 255]
private lemma cov_ws_10 : checkWsetCover (8 + 2) 8 3 4 df_8_2 ws_10 = true := by decide
private def ws_11 : List ℕ := [1, 2, 4, 32, 80, 136]
private lemma cov_ws_11 : checkWsetCover (8 + 2) 8 1 1 df_8_2 ws_11 = true := by decide
private def ws_12 : List ℕ := [3, 7, 33, 34, 81, 82, 84, 85, 112, 115, 118, 138, 140, 142, 170, 219, 220, 222, 248]
private lemma cov_ws_12 : checkWsetCover (8 + 2) 8 2 2 df_8_2 ws_12 = true := by decide
private def ws_13 : List ℕ := [115, 119, 140, 142, 220, 222, 223, 251, 254]
private lemma cov_ws_13 : checkWsetCover (8 + 2) 8 3 2 df_8_2 ws_13 = true := by decide
private def ws_14 : List ℕ := [115, 119, 140, 142, 220, 222, 223, 251, 254]
private lemma cov_ws_14 : checkWsetCover (8 + 2) 8 2 3 df_8_2 ws_14 = true := by decide
private def ws_15 : List ℕ := [51, 123, 206, 254, 255]
private lemma cov_ws_15 : checkWsetCover (8 + 1) 8 4 2 df_8_1 ws_15 = true := by decide
private def ws_16 : List ℕ := [115, 140, 222, 255]
private lemma cov_ws_16 : checkWsetCover (8 + 2) 8 4 2 df_8_2 ws_16 = true := by decide
private def ws_17 : List ℕ := [51, 123, 206, 254, 255]
private lemma cov_ws_17 : checkWsetCover (8 + 1) 8 2 4 df_8_1 ws_17 = true := by decide
private def ws_18 : List ℕ := [115, 140, 222, 255]
private lemma cov_ws_18 : checkWsetCover (8 + 2) 8 2 4 df_8_2 ws_18 = true := by decide
private def ws_19 : List ℕ := [99, 156, 158, 243, 247, 254]
private lemma cov_ws_19 : checkWsetCover (8 + 3) 8 3 3 df_8_3 ws_19 = true := by decide
private def ws_20 : List ℕ := [12, 99, 156, 158, 243, 246, 247, 254]
private lemma cov_ws_20 : checkWsetCover (8 + 3) 8 3 2 df_8_3 ws_20 = true := by decide
private def ws_21 : List ℕ := [12, 99, 156, 158, 243, 246, 247, 254]
private lemma cov_ws_21 : checkWsetCover (8 + 3) 8 2 3 df_8_3 ws_21 = true := by decide
private def ws_22 : List ℕ := [3, 7, 12, 14, 97, 99, 150, 156, 158, 240, 242, 243, 246, 248]
private lemma cov_ws_22 : checkWsetCover (8 + 3) 8 2 2 df_8_3 ws_22 = true := by decide
private def ws_23 : List ℕ := [115, 251, 375, 398, 476, 478, 479, 510, 511]
private lemma cov_ws_23 : checkWsetCover (8 + 2) 9 3 3 df_8_2 ws_23 = true := by decide
private def ws_24 : List ℕ := [115, 478, 511]
private lemma cov_ws_24 : checkWsetCover (8 + 2) 9 4 4 df_8_2 ws_24 = true := by decide
private def ws_25 : List ℕ := [115, 251, 375, 396, 398, 476, 478, 479, 510]
private lemma cov_ws_25 : checkWsetCover (8 + 2) 9 3 2 df_8_2 ws_25 = true := by decide
private def ws_26 : List ℕ := [115, 478, 511]
private lemma cov_ws_26 : checkWsetCover (8 + 2) 9 4 3 df_8_2 ws_26 = true := by decide
private def ws_27 : List ℕ := [35, 83, 113, 114, 218, 342, 396, 398, 476]
private lemma cov_ws_27 : checkWsetCover (8 + 2) 9 3 1 df_8_2 ws_27 = true := by decide
private def ws_28 : List ℕ := [115, 396, 478, 511]
private lemma cov_ws_28 : checkWsetCover (8 + 2) 9 4 2 df_8_2 ws_28 = true := by decide
private def ws_29 : List ℕ := [115, 251, 375, 396, 398, 476, 478, 479, 510]
private lemma cov_ws_29 : checkWsetCover (8 + 2) 9 2 3 df_8_2 ws_29 = true := by decide
private def ws_30 : List ℕ := [3, 33, 34, 81, 82, 112, 115, 138, 170, 219, 248, 263, 340, 341, 374, 396, 398, 476, 478]
private lemma cov_ws_30 : checkWsetCover (8 + 2) 9 2 2 df_8_2 ws_30 = true := by decide
private def ws_31 : List ℕ := [3, 33, 34, 81, 82, 112, 136, 138, 216, 260, 262, 340, 396]
private lemma cov_ws_31 : checkWsetCover (8 + 2) 9 2 1 df_8_2 ws_31 = true := by decide
private def ws_32 : List ℕ := [115, 478, 511]
private lemma cov_ws_32 : checkWsetCover (8 + 2) 9 3 4 df_8_2 ws_32 = true := by decide
private def ws_33 : List ℕ := [35, 83, 113, 114, 218, 342, 396, 398, 476]
private lemma cov_ws_33 : checkWsetCover (8 + 2) 9 1 3 df_8_2 ws_33 = true := by decide
private def ws_34 : List ℕ := [3, 33, 34, 81, 82, 112, 136, 138, 216, 260, 262, 340, 396]
private lemma cov_ws_34 : checkWsetCover (8 + 2) 9 1 2 df_8_2 ws_34 = true := by decide
private def ws_35 : List ℕ := [1, 2, 32, 80, 136, 260]
private lemma cov_ws_35 : checkWsetCover (8 + 2) 9 1 1 df_8_2 ws_35 = true := by decide
private def ws_36 : List ℕ := [115, 396, 478, 511]
private lemma cov_ws_36 : checkWsetCover (8 + 2) 9 2 4 df_8_2 ws_36 = true := by decide
private def ws_37 : List ℕ := [115, 396, 478]
private lemma cov_ws_37 : checkWsetCover (8 + 2) 9 4 1 df_8_2 ws_37 = true := by decide
private def ws_38 : List ℕ := [115, 396, 478]
private lemma cov_ws_38 : checkWsetCover (8 + 2) 9 1 4 df_8_2 ws_38 = true := by decide
private def ws_39 : List ℕ := [115, 217, 219, 251, 294, 374, 375, 398, 430, 476, 477, 478, 479, 510, 511]
private lemma cov_ws_39 : checkWsetCover (9 + 1) 9 3 3 df_9_1 ws_39 = true := by decide
private def ws_40 : List ℕ := [115, 219, 251, 374, 375, 478, 479, 510, 511]
private lemma cov_ws_40 : checkWsetCover (9 + 1) 9 4 4 df_9_1 ws_40 = true := by decide
private def ws_41 : List ℕ := [115, 219, 251, 374, 375, 478, 479, 510, 511]
private lemma cov_ws_41 : checkWsetCover (9 + 1) 9 4 3 df_9_1 ws_41 = true := by decide
private def ws_42 : List ℕ := [115, 219, 251, 374, 375, 478, 479, 510, 511]
private lemma cov_ws_42 : checkWsetCover (9 + 1) 9 3 4 df_9_1 ws_42 = true := by decide
private def ws_43 : List ℕ := [99, 103, 243, 247, 412, 414, 415, 507, 508, 510, 511]
private lemma cov_ws_43 : checkWsetCover (9 + 2) 9 3 3 df_9_2 ws_43 = true := by decide
private def ws_44 : List ℕ := [243, 247, 414, 510, 511]
private lemma cov_ws_44 : checkWsetCover (9 + 2) 9 4 4 df_9_2 ws_44 = true := by decide
private def ws_45 : List ℕ := [243, 247, 412, 414, 510, 511]
private lemma cov_ws_45 : checkWsetCover (9 + 2) 9 4 3 df_9_2 ws_45 = true := by decide
private def ws_46 : List ℕ := [243, 247, 412, 414, 510, 511]
private lemma cov_ws_46 : checkWsetCover (9 + 2) 9 3 4 df_9_2 ws_46 = true := by decide
private def ws_47 : List ℕ := [227, 284, 446, 503]
private lemma cov_ws_47 : checkWsetCover (9 + 3) 9 4 4 df_9_3 ws_47 = true := by decide
private def ws_48 : List ℕ := [227, 231, 284, 286, 439, 444, 446, 499, 502, 503]
private lemma cov_ws_48 : checkWsetCover (9 + 3) 9 3 3 df_9_3 ws_48 = true := by decide
private def ws_49 : List ℕ := [227, 231, 284, 286, 438, 439, 444, 446, 499, 502]
private lemma cov_ws_49 : checkWsetCover (9 + 3) 9 3 2 df_9_3 ws_49 = true := by decide
private def ws_50 : List ℕ := [227, 231, 284, 286, 438, 439, 444, 446, 499, 502]
private lemma cov_ws_50 : checkWsetCover (9 + 3) 9 2 3 df_9_3 ws_50 = true := by decide
private def ws_51 : List ℕ := [3, 7, 8, 12, 14, 65, 66, 161, 162, 165, 172, 224, 227, 230, 276, 280, 282, 284, 286, 338, 435, 438, 440, 444, 496]
private lemma cov_ws_51 : checkWsetCover (9 + 3) 9 2 2 df_9_3 ws_51 = true := by decide
private def ws_52 : List ℕ := [227, 284, 446, 503]
private lemma cov_ws_52 : checkWsetCover (9 + 3) 9 4 3 df_9_3 ws_52 = true := by decide
private def ws_53 : List ℕ := [227, 284, 446, 503]
private lemma cov_ws_53 : checkWsetCover (9 + 3) 9 3 4 df_9_3 ws_53 = true := by decide
private def ws_54 : List ℕ := [243, 759, 926, 1022, 1023]
private lemma cov_ws_54 : checkWsetCover (9 + 2) 10 4 4 df_9_2 ws_54 = true := by decide
private def ws_55 : List ℕ := [243, 759, 924, 926, 1022, 1023]
private lemma cov_ws_55 : checkWsetCover (9 + 2) 10 4 3 df_9_2 ws_55 = true := by decide
private def ws_56 : List ℕ := [99, 243, 759, 924, 926, 1022, 1023]
private lemma cov_ws_56 : checkWsetCover (9 + 2) 10 4 2 df_9_2 ws_56 = true := by decide
private def ws_57 : List ℕ := [243, 759, 924, 926, 1022, 1023]
private lemma cov_ws_57 : checkWsetCover (9 + 2) 10 3 4 df_9_2 ws_57 = true := by decide
private def ws_58 : List ℕ := [99, 243, 507, 615, 759, 924, 926, 927, 1020, 1022, 1023]
private lemma cov_ws_58 : checkWsetCover (9 + 2) 10 3 3 df_9_2 ws_58 = true := by decide
private def ws_59 : List ℕ := [99, 243, 410, 411, 507, 614, 615, 758, 759, 780, 782, 878, 924, 926, 927, 1020, 1021, 1022, 1023]
private lemma cov_ws_59 : checkWsetCover (9 + 2) 10 3 2 df_9_2 ws_59 = true := by decide
private def ws_60 : List ℕ := [99, 243, 759, 924, 926, 1022, 1023]
private lemma cov_ws_60 : checkWsetCover (9 + 2) 10 2 4 df_9_2 ws_60 = true := by decide
private def ws_61 : List ℕ := [99, 243, 410, 411, 507, 614, 615, 758, 759, 780, 782, 878, 924, 926, 927, 1020, 1021, 1022, 1023]
private lemma cov_ws_61 : checkWsetCover (9 + 2) 10 2 3 df_9_2 ws_61 = true := by decide
private def ws_62 : List ℕ := [3, 97, 98, 99, 145, 240, 242, 243, 362, 408, 409, 410, 411, 504, 519, 612, 614, 662, 757, 758, 780, 782, 878, 924, 926, 1020]
private lemma cov_ws_62 : checkWsetCover (9 + 2) 10 2 2 df_9_2 ws_62 = true := by decide
private def ws_63 : List ℕ := [227, 503, 796, 958]
private lemma cov_ws_63 : checkWsetCover (9 + 3) 10 4 4 df_9_3 ws_63 = true := by decide
private def ws_64 : List ℕ := [227, 503, 796, 958]
private lemma cov_ws_64 : checkWsetCover (9 + 3) 10 4 3 df_9_3 ws_64 = true := by decide
private def ws_65 : List ℕ := [227, 438, 503, 796, 958]
private lemma cov_ws_65 : checkWsetCover (9 + 3) 10 4 2 df_9_3 ws_65 = true := by decide
private def ws_66 : List ℕ := [227, 503, 796, 958]
private lemma cov_ws_66 : checkWsetCover (9 + 3) 10 3 4 df_9_3 ws_66 = true := by decide
private def ws_67 : List ℕ := [227, 231, 439, 499, 502, 503, 796, 798, 956, 958]
private lemma cov_ws_67 : checkWsetCover (9 + 3) 10 3 3 df_9_3 ws_67 = true := by decide
private def ws_68 : List ℕ := [227, 231, 438, 439, 499, 502, 796, 798, 956, 958]
private lemma cov_ws_68 : checkWsetCover (9 + 3) 10 3 2 df_9_3 ws_68 = true := by decide
private def ws_69 : List ℕ := [227, 438, 503, 796, 958]
private lemma cov_ws_69 : checkWsetCover (9 + 3) 10 2 4 df_9_3 ws_69 = true := by decide
private def ws_70 : List ℕ := [227, 231, 438, 439, 499, 502, 796, 798, 956, 958]
private lemma cov_ws_70 : checkWsetCover (9 + 3) 10 2 3 df_9_3 ws_70 = true := by decide
private def ws_71 : List ℕ := [3, 7, 65, 66, 161, 162, 165, 224, 227, 230, 276, 338, 435, 438, 496, 520, 524, 526, 684, 792, 794, 796, 798, 952, 956]
private lemma cov_ws_71 : checkWsetCover (9 + 3) 10 2 2 df_9_3 ws_71 = true := by decide
private lemma ok_kp_0 : exactKneserFullForb 8 1 1 2 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 2 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_0 ws_1 cov_8_1 cov_8_1 cov_ws_0 cov_ws_1 (by decide)
private lemma ok_kp_1 : exactKneserFullForb 8 1 1 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_2 ws_1 cov_8_1 cov_8_1 cov_ws_2 cov_ws_1 (by decide)
private lemma ok_kp_2 : exactKneserFullForb 8 1 1 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_1 ws_1 cov_8_1 cov_8_1 cov_ws_1 cov_ws_1 (by decide)
private lemma ok_kp_3 : exactKneserFullForb 8 1 1 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_3 ws_1 cov_8_1 cov_8_1 cov_ws_3 cov_ws_1 (by decide)
private lemma ok_kp_4 : exactKneserFullForb 8 1 1 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 1 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_1 ws_3 cov_8_1 cov_8_1 cov_ws_1 cov_ws_3 (by decide)
private lemma ok_kp_5 : exactKneserFullForb 8 1 1 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_4 ws_1 cov_8_1 cov_8_1 cov_ws_4 cov_ws_1 (by decide)
private lemma ok_kp_6 : exactKneserFullForb 8 1 1 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 1 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_4 ws_3 cov_8_1 cov_8_1 cov_ws_4 cov_ws_3 (by decide)
private lemma ok_kp_7 : exactKneserFullForb 8 1 1 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_1 ws_4 cov_8_1 cov_8_1 cov_ws_1 cov_ws_4 (by decide)
private lemma ok_kp_8 : exactKneserFullForb 8 1 1 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 1 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_3 ws_4 cov_8_1 cov_8_1 cov_ws_3 cov_ws_4 (by decide)
private lemma ok_kp_9 : exactKneserFullForb 8 1 1 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 1 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_1 ws_1 ws_2 cov_8_1 cov_8_1 cov_ws_1 cov_ws_2 (by decide)
private lemma ok_kp_10 : exactKneserFullForb 8 1 2 2 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 2 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_0 ws_5 cov_8_1 cov_8_2 cov_ws_0 cov_ws_5 (by decide)
private lemma ok_kp_11 : exactKneserFullForb 8 1 2 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_2 ws_6 cov_8_1 cov_8_2 cov_ws_2 cov_ws_6 (by decide)
private lemma ok_kp_12 : exactKneserFullForb 8 1 2 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_2 ws_5 cov_8_1 cov_8_2 cov_ws_2 cov_ws_5 (by decide)
private lemma ok_kp_13 : exactKneserFullForb 8 1 2 3 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_7 ws_5 cov_8_1 cov_8_2 cov_ws_7 cov_ws_5 (by decide)
private lemma ok_kp_14 : exactKneserFullForb 8 1 2 3 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_2 ws_8 cov_8_1 cov_8_2 cov_ws_2 cov_ws_8 (by decide)
private lemma ok_kp_15 : exactKneserFullForb 8 1 2 2 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 2 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_9 ws_5 cov_8_1 cov_8_2 cov_ws_9 cov_ws_5 (by decide)
private lemma ok_kp_16 : exactKneserFullForb 8 1 2 2 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 2 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_9 ws_8 cov_8_1 cov_8_2 cov_ws_9 cov_ws_8 (by decide)
private lemma ok_kp_17 : exactKneserFullForb 8 1 2 3 3 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_2 ws_10 cov_8_1 cov_8_2 cov_ws_2 cov_ws_10 (by decide)
private lemma ok_kp_18 : exactKneserFullForb 8 1 2 3 2 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_7 ws_10 cov_8_1 cov_8_2 cov_ws_7 cov_ws_10 (by decide)
private lemma ok_kp_19 : exactKneserFullForb 8 1 2 4 4 1 1 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 1 1 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_11 cov_8_1 cov_8_2 cov_ws_1 cov_ws_11 (by decide)
private lemma ok_kp_20 : exactKneserFullForb 8 1 2 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_12 cov_8_1 cov_8_2 cov_ws_1 cov_ws_12 (by decide)
private lemma ok_kp_21 : exactKneserFullForb 8 1 2 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_6 cov_8_1 cov_8_2 cov_ws_1 cov_ws_6 (by decide)
private lemma ok_kp_22 : exactKneserFullForb 8 1 2 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_3 ws_6 cov_8_1 cov_8_2 cov_ws_3 cov_ws_6 (by decide)
private lemma ok_kp_23 : exactKneserFullForb 8 1 2 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_13 cov_8_1 cov_8_2 cov_ws_1 cov_ws_13 (by decide)
private lemma ok_kp_24 : exactKneserFullForb 8 1 2 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_4 ws_6 cov_8_1 cov_8_2 cov_ws_4 cov_ws_6 (by decide)
private lemma ok_kp_25 : exactKneserFullForb 8 1 2 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_4 ws_13 cov_8_1 cov_8_2 cov_ws_4 cov_ws_13 (by decide)
private lemma ok_kp_26 : exactKneserFullForb 8 1 2 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_14 cov_8_1 cov_8_2 cov_ws_1 cov_ws_14 (by decide)
private lemma ok_kp_27 : exactKneserFullForb 8 1 2 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_3 ws_14 cov_8_1 cov_8_2 cov_ws_3 cov_ws_14 (by decide)
private lemma ok_kp_28 : exactKneserFullForb 8 1 2 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_5 cov_8_1 cov_8_2 cov_ws_1 cov_ws_5 (by decide)
private lemma ok_kp_29 : exactKneserFullForb 8 1 2 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_3 ws_5 cov_8_1 cov_8_2 cov_ws_3 cov_ws_5 (by decide)
private lemma ok_kp_30 : exactKneserFullForb 8 1 2 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_8 cov_8_1 cov_8_2 cov_ws_1 cov_ws_8 (by decide)
private lemma ok_kp_31 : exactKneserFullForb 8 1 2 4 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_15 ws_5 cov_8_1 cov_8_2 cov_ws_15 cov_ws_5 (by decide)
private lemma ok_kp_32 : exactKneserFullForb 8 1 2 4 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_3 ws_8 cov_8_1 cov_8_2 cov_ws_3 cov_ws_8 (by decide)
private lemma ok_kp_33 : exactKneserFullForb 8 1 2 4 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_16 cov_8_1 cov_8_2 cov_ws_1 cov_ws_16 (by decide)
private lemma ok_kp_34 : exactKneserFullForb 8 1 2 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_4 ws_5 cov_8_1 cov_8_2 cov_ws_4 cov_ws_5 (by decide)
private lemma ok_kp_35 : exactKneserFullForb 8 1 2 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_4 ws_8 cov_8_1 cov_8_2 cov_ws_4 cov_ws_8 (by decide)
private lemma ok_kp_36 : exactKneserFullForb 8 1 2 3 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_4 ws_16 cov_8_1 cov_8_2 cov_ws_4 cov_ws_16 (by decide)
private lemma ok_kp_37 : exactKneserFullForb 8 1 2 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_10 cov_8_1 cov_8_2 cov_ws_1 cov_ws_10 (by decide)
private lemma ok_kp_38 : exactKneserFullForb 8 1 2 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_3 ws_10 cov_8_1 cov_8_2 cov_ws_3 cov_ws_10 (by decide)
private lemma ok_kp_39 : exactKneserFullForb 8 1 2 4 2 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_15 ws_10 cov_8_1 cov_8_2 cov_ws_15 cov_ws_10 (by decide)
private lemma ok_kp_40 : exactKneserFullForb 8 1 2 2 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 2 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_17 ws_5 cov_8_1 cov_8_2 cov_ws_17 cov_ws_5 (by decide)
private lemma ok_kp_41 : exactKneserFullForb 8 1 2 2 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 1 2 2 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_17 ws_8 cov_8_1 cov_8_2 cov_ws_17 cov_ws_8 (by decide)
private lemma ok_kp_42 : exactKneserFullForb 8 1 2 2 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 1 2 2 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_17 ws_16 cov_8_1 cov_8_2 cov_ws_17 cov_ws_16 (by decide)
private lemma ok_kp_43 : exactKneserFullForb 8 1 2 3 4 3 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 3 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_4 ws_10 cov_8_1 cov_8_2 cov_ws_4 cov_ws_10 (by decide)
private lemma ok_kp_44 : exactKneserFullForb 8 1 2 4 4 2 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 4 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_1 ws_18 cov_8_1 cov_8_2 cov_ws_1 cov_ws_18 (by decide)
private lemma ok_kp_45 : exactKneserFullForb 8 1 2 4 3 2 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 3 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_3 ws_18 cov_8_1 cov_8_2 cov_ws_3 cov_ws_18 (by decide)
private lemma ok_kp_46 : exactKneserFullForb 8 1 2 4 2 2 4 = true :=
  exactKneserFullForb_of_wsets 8 1 2 4 2 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_2 ws_15 ws_18 cov_8_1 cov_8_2 cov_ws_15 cov_ws_18 (by decide)
private lemma ok_kp_47 : exactKneserFullForb 8 1 3 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 3 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_1 ws_19 cov_8_1 cov_8_3 cov_ws_1 cov_ws_19 (by decide)
private lemma ok_kp_48 : exactKneserFullForb 8 1 3 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 3 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_3 ws_19 cov_8_1 cov_8_3 cov_ws_3 cov_ws_19 (by decide)
private lemma ok_kp_49 : exactKneserFullForb 8 1 3 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 1 3 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_1 ws_20 cov_8_1 cov_8_3 cov_ws_1 cov_ws_20 (by decide)
private lemma ok_kp_50 : exactKneserFullForb 8 1 3 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 3 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_4 ws_19 cov_8_1 cov_8_3 cov_ws_4 cov_ws_19 (by decide)
private lemma ok_kp_51 : exactKneserFullForb 8 1 3 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 1 3 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_2 ws_19 cov_8_1 cov_8_3 cov_ws_2 cov_ws_19 (by decide)
private lemma ok_kp_52 : exactKneserFullForb 8 1 3 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 1 3 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_4 ws_20 cov_8_1 cov_8_3 cov_ws_4 cov_ws_20 (by decide)
private lemma ok_kp_53 : exactKneserFullForb 8 1 3 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 8 1 3 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_1 ws_21 cov_8_1 cov_8_3 cov_ws_1 cov_ws_21 (by decide)
private lemma ok_kp_54 : exactKneserFullForb 8 1 3 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 8 1 3 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_3 ws_21 cov_8_1 cov_8_3 cov_ws_3 cov_ws_21 (by decide)
private lemma ok_kp_55 : exactKneserFullForb 8 1 3 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 8 1 3 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_8_1 df_8_3 ws_1 ws_22 cov_8_1 cov_8_3 cov_ws_1 cov_ws_22 (by decide)
private lemma ok_kp_56 : exactKneserFullForb 8 2 2 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_24 cov_8_2 cov_8_2 cov_ws_23 cov_ws_24 (by decide)
private lemma ok_kp_57 : exactKneserFullForb 8 2 2 3 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_25 ws_24 cov_8_2 cov_8_2 cov_ws_25 cov_ws_24 (by decide)
private lemma ok_kp_58 : exactKneserFullForb 8 2 2 3 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_26 cov_8_2 cov_8_2 cov_ws_23 cov_ws_26 (by decide)
private lemma ok_kp_59 : exactKneserFullForb 8 2 2 3 1 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 1 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_27 ws_24 cov_8_2 cov_8_2 cov_ws_27 cov_ws_24 (by decide)
private lemma ok_kp_60 : exactKneserFullForb 8 2 2 3 2 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 2 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_25 ws_26 cov_8_2 cov_8_2 cov_ws_25 cov_ws_26 (by decide)
private lemma ok_kp_61 : exactKneserFullForb 8 2 2 3 3 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_28 cov_8_2 cov_8_2 cov_ws_23 cov_ws_28 (by decide)
private lemma ok_kp_62 : exactKneserFullForb 8 2 2 2 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_29 ws_24 cov_8_2 cov_8_2 cov_ws_29 cov_ws_24 (by decide)
private lemma ok_kp_63 : exactKneserFullForb 8 2 2 2 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_30 ws_24 cov_8_2 cov_8_2 cov_ws_30 cov_ws_24 (by decide)
private lemma ok_kp_64 : exactKneserFullForb 8 2 2 2 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_29 ws_26 cov_8_2 cov_8_2 cov_ws_29 cov_ws_26 (by decide)
private lemma ok_kp_65 : exactKneserFullForb 8 2 2 2 1 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 1 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_31 ws_24 cov_8_2 cov_8_2 cov_ws_31 cov_ws_24 (by decide)
private lemma ok_kp_66 : exactKneserFullForb 8 2 2 2 2 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 2 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_30 ws_26 cov_8_2 cov_8_2 cov_ws_30 cov_ws_26 (by decide)
private lemma ok_kp_67 : exactKneserFullForb 8 2 2 2 3 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 3 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_29 ws_28 cov_8_2 cov_8_2 cov_ws_29 cov_ws_28 (by decide)
private lemma ok_kp_68 : exactKneserFullForb 8 2 2 3 3 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_32 cov_8_2 cov_8_2 cov_ws_23 cov_ws_32 (by decide)
private lemma ok_kp_69 : exactKneserFullForb 8 2 2 3 2 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_25 ws_32 cov_8_2 cov_8_2 cov_ws_25 cov_ws_32 (by decide)
private lemma ok_kp_70 : exactKneserFullForb 8 2 2 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_23 cov_8_2 cov_8_2 cov_ws_23 cov_ws_23 (by decide)
private lemma ok_kp_71 : exactKneserFullForb 8 2 2 3 1 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 1 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_27 ws_32 cov_8_2 cov_8_2 cov_ws_27 cov_ws_32 (by decide)
private lemma ok_kp_72 : exactKneserFullForb 8 2 2 3 2 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_25 ws_23 cov_8_2 cov_8_2 cov_ws_25 cov_ws_23 (by decide)
private lemma ok_kp_73 : exactKneserFullForb 8 2 2 3 3 3 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_25 cov_8_2 cov_8_2 cov_ws_23 cov_ws_25 (by decide)
private lemma ok_kp_74 : exactKneserFullForb 8 2 2 1 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_33 ws_24 cov_8_2 cov_8_2 cov_ws_33 cov_ws_24 (by decide)
private lemma ok_kp_75 : exactKneserFullForb 8 2 2 1 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_34 ws_24 cov_8_2 cov_8_2 cov_ws_34 cov_ws_24 (by decide)
private lemma ok_kp_76 : exactKneserFullForb 8 2 2 1 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_33 ws_26 cov_8_2 cov_8_2 cov_ws_33 cov_ws_26 (by decide)
private lemma ok_kp_77 : exactKneserFullForb 8 2 2 1 1 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 1 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_35 ws_24 cov_8_2 cov_8_2 cov_ws_35 cov_ws_24 (by decide)
private lemma ok_kp_78 : exactKneserFullForb 8 2 2 1 2 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 2 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_34 ws_26 cov_8_2 cov_8_2 cov_ws_34 cov_ws_26 (by decide)
private lemma ok_kp_79 : exactKneserFullForb 8 2 2 1 3 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 3 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_33 ws_28 cov_8_2 cov_8_2 cov_ws_33 cov_ws_28 (by decide)
private lemma ok_kp_80 : exactKneserFullForb 8 2 2 2 3 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_29 ws_32 cov_8_2 cov_8_2 cov_ws_29 cov_ws_32 (by decide)
private lemma ok_kp_81 : exactKneserFullForb 8 2 2 2 2 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_30 ws_32 cov_8_2 cov_8_2 cov_ws_30 cov_ws_32 (by decide)
private lemma ok_kp_82 : exactKneserFullForb 8 2 2 2 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_29 ws_23 cov_8_2 cov_8_2 cov_ws_29 cov_ws_23 (by decide)
private lemma ok_kp_83 : exactKneserFullForb 8 2 2 2 1 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 1 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_31 ws_32 cov_8_2 cov_8_2 cov_ws_31 cov_ws_32 (by decide)
private lemma ok_kp_84 : exactKneserFullForb 8 2 2 2 2 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_30 ws_23 cov_8_2 cov_8_2 cov_ws_30 cov_ws_23 (by decide)
private lemma ok_kp_85 : exactKneserFullForb 8 2 2 2 3 3 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_29 ws_25 cov_8_2 cov_8_2 cov_ws_29 cov_ws_25 (by decide)
private lemma ok_kp_86 : exactKneserFullForb 8 2 2 3 3 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_36 cov_8_2 cov_8_2 cov_ws_23 cov_ws_36 (by decide)
private lemma ok_kp_87 : exactKneserFullForb 8 2 2 3 2 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 2 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_25 ws_36 cov_8_2 cov_8_2 cov_ws_25 cov_ws_36 (by decide)
private lemma ok_kp_88 : exactKneserFullForb 8 2 2 3 3 2 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_29 cov_8_2 cov_8_2 cov_ws_23 cov_ws_29 (by decide)
private lemma ok_kp_89 : exactKneserFullForb 8 2 2 3 1 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 1 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_27 ws_36 cov_8_2 cov_8_2 cov_ws_27 cov_ws_36 (by decide)
private lemma ok_kp_90 : exactKneserFullForb 8 2 2 3 2 2 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 2 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_25 ws_29 cov_8_2 cov_8_2 cov_ws_25 cov_ws_29 (by decide)
private lemma ok_kp_91 : exactKneserFullForb 8 2 2 3 3 2 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 3 2 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_23 ws_30 cov_8_2 cov_8_2 cov_ws_23 cov_ws_30 (by decide)
private lemma ok_kp_92 : exactKneserFullForb 8 2 2 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_24 cov_8_2 cov_8_2 cov_ws_24 cov_ws_24 (by decide)
private lemma ok_kp_93 : exactKneserFullForb 8 2 2 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_24 cov_8_2 cov_8_2 cov_ws_26 cov_ws_24 (by decide)
private lemma ok_kp_94 : exactKneserFullForb 8 2 2 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_26 cov_8_2 cov_8_2 cov_ws_24 cov_ws_26 (by decide)
private lemma ok_kp_95 : exactKneserFullForb 8 2 2 4 2 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_24 cov_8_2 cov_8_2 cov_ws_28 cov_ws_24 (by decide)
private lemma ok_kp_96 : exactKneserFullForb 8 2 2 4 3 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_26 cov_8_2 cov_8_2 cov_ws_26 cov_ws_26 (by decide)
private lemma ok_kp_97 : exactKneserFullForb 8 2 2 4 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_28 cov_8_2 cov_8_2 cov_ws_24 cov_ws_28 (by decide)
private lemma ok_kp_98 : exactKneserFullForb 8 2 2 4 1 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 1 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_37 ws_24 cov_8_2 cov_8_2 cov_ws_37 cov_ws_24 (by decide)
private lemma ok_kp_99 : exactKneserFullForb 8 2 2 4 2 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_26 cov_8_2 cov_8_2 cov_ws_28 cov_ws_26 (by decide)
private lemma ok_kp_100 : exactKneserFullForb 8 2 2 4 3 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_28 cov_8_2 cov_8_2 cov_ws_26 cov_ws_28 (by decide)
private lemma ok_kp_101 : exactKneserFullForb 8 2 2 4 4 4 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 4 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_37 cov_8_2 cov_8_2 cov_ws_24 cov_ws_37 (by decide)
private lemma ok_kp_102 : exactKneserFullForb 8 2 2 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_24 cov_8_2 cov_8_2 cov_ws_32 cov_ws_24 (by decide)
private lemma ok_kp_103 : exactKneserFullForb 8 2 2 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_26 cov_8_2 cov_8_2 cov_ws_32 cov_ws_26 (by decide)
private lemma ok_kp_104 : exactKneserFullForb 8 2 2 3 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_28 cov_8_2 cov_8_2 cov_ws_32 cov_ws_28 (by decide)
private lemma ok_kp_105 : exactKneserFullForb 8 2 2 3 4 4 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 4 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_37 cov_8_2 cov_8_2 cov_ws_32 cov_ws_37 (by decide)
private lemma ok_kp_106 : exactKneserFullForb 8 2 2 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_32 cov_8_2 cov_8_2 cov_ws_24 cov_ws_32 (by decide)
private lemma ok_kp_107 : exactKneserFullForb 8 2 2 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_32 cov_8_2 cov_8_2 cov_ws_26 cov_ws_32 (by decide)
private lemma ok_kp_108 : exactKneserFullForb 8 2 2 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_23 cov_8_2 cov_8_2 cov_ws_24 cov_ws_23 (by decide)
private lemma ok_kp_109 : exactKneserFullForb 8 2 2 4 2 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_32 cov_8_2 cov_8_2 cov_ws_28 cov_ws_32 (by decide)
private lemma ok_kp_110 : exactKneserFullForb 8 2 2 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_23 cov_8_2 cov_8_2 cov_ws_26 cov_ws_23 (by decide)
private lemma ok_kp_111 : exactKneserFullForb 8 2 2 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_25 cov_8_2 cov_8_2 cov_ws_24 cov_ws_25 (by decide)
private lemma ok_kp_112 : exactKneserFullForb 8 2 2 4 1 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 1 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_37 ws_32 cov_8_2 cov_8_2 cov_ws_37 cov_ws_32 (by decide)
private lemma ok_kp_113 : exactKneserFullForb 8 2 2 4 2 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_23 cov_8_2 cov_8_2 cov_ws_28 cov_ws_23 (by decide)
private lemma ok_kp_114 : exactKneserFullForb 8 2 2 4 3 3 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_25 cov_8_2 cov_8_2 cov_ws_26 cov_ws_25 (by decide)
private lemma ok_kp_115 : exactKneserFullForb 8 2 2 4 4 3 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 3 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_27 cov_8_2 cov_8_2 cov_ws_24 cov_ws_27 (by decide)
private lemma ok_kp_116 : exactKneserFullForb 8 2 2 2 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_24 cov_8_2 cov_8_2 cov_ws_36 cov_ws_24 (by decide)
private lemma ok_kp_117 : exactKneserFullForb 8 2 2 2 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_26 cov_8_2 cov_8_2 cov_ws_36 cov_ws_26 (by decide)
private lemma ok_kp_118 : exactKneserFullForb 8 2 2 2 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_28 cov_8_2 cov_8_2 cov_ws_36 cov_ws_28 (by decide)
private lemma ok_kp_119 : exactKneserFullForb 8 2 2 2 4 4 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 4 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_37 cov_8_2 cov_8_2 cov_ws_36 cov_ws_37 (by decide)
private lemma ok_kp_120 : exactKneserFullForb 8 2 2 3 4 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_32 cov_8_2 cov_8_2 cov_ws_32 cov_ws_32 (by decide)
private lemma ok_kp_121 : exactKneserFullForb 8 2 2 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_23 cov_8_2 cov_8_2 cov_ws_32 cov_ws_23 (by decide)
private lemma ok_kp_122 : exactKneserFullForb 8 2 2 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_25 cov_8_2 cov_8_2 cov_ws_32 cov_ws_25 (by decide)
private lemma ok_kp_123 : exactKneserFullForb 8 2 2 3 4 3 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 3 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_27 cov_8_2 cov_8_2 cov_ws_32 cov_ws_27 (by decide)
private lemma ok_kp_124 : exactKneserFullForb 8 2 2 4 4 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_36 cov_8_2 cov_8_2 cov_ws_24 cov_ws_36 (by decide)
private lemma ok_kp_125 : exactKneserFullForb 8 2 2 4 3 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_36 cov_8_2 cov_8_2 cov_ws_26 cov_ws_36 (by decide)
private lemma ok_kp_126 : exactKneserFullForb 8 2 2 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_29 cov_8_2 cov_8_2 cov_ws_24 cov_ws_29 (by decide)
private lemma ok_kp_127 : exactKneserFullForb 8 2 2 4 2 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_36 cov_8_2 cov_8_2 cov_ws_28 cov_ws_36 (by decide)
private lemma ok_kp_128 : exactKneserFullForb 8 2 2 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_29 cov_8_2 cov_8_2 cov_ws_26 cov_ws_29 (by decide)
private lemma ok_kp_129 : exactKneserFullForb 8 2 2 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_30 cov_8_2 cov_8_2 cov_ws_24 cov_ws_30 (by decide)
private lemma ok_kp_130 : exactKneserFullForb 8 2 2 4 1 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 1 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_37 ws_36 cov_8_2 cov_8_2 cov_ws_37 cov_ws_36 (by decide)
private lemma ok_kp_131 : exactKneserFullForb 8 2 2 4 2 2 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_29 cov_8_2 cov_8_2 cov_ws_28 cov_ws_29 (by decide)
private lemma ok_kp_132 : exactKneserFullForb 8 2 2 4 3 2 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 2 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_30 cov_8_2 cov_8_2 cov_ws_26 cov_ws_30 (by decide)
private lemma ok_kp_133 : exactKneserFullForb 8 2 2 4 4 2 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 2 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_31 cov_8_2 cov_8_2 cov_ws_24 cov_ws_31 (by decide)
private lemma ok_kp_134 : exactKneserFullForb 8 2 2 1 4 4 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_38 ws_24 cov_8_2 cov_8_2 cov_ws_38 cov_ws_24 (by decide)
private lemma ok_kp_135 : exactKneserFullForb 8 2 2 1 4 4 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_38 ws_26 cov_8_2 cov_8_2 cov_ws_38 cov_ws_26 (by decide)
private lemma ok_kp_136 : exactKneserFullForb 8 2 2 1 4 4 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_38 ws_28 cov_8_2 cov_8_2 cov_ws_38 cov_ws_28 (by decide)
private lemma ok_kp_137 : exactKneserFullForb 8 2 2 1 4 4 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 1 4 4 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_38 ws_37 cov_8_2 cov_8_2 cov_ws_38 cov_ws_37 (by decide)
private lemma ok_kp_138 : exactKneserFullForb 8 2 2 2 4 3 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_32 cov_8_2 cov_8_2 cov_ws_36 cov_ws_32 (by decide)
private lemma ok_kp_139 : exactKneserFullForb 8 2 2 2 4 3 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_23 cov_8_2 cov_8_2 cov_ws_36 cov_ws_23 (by decide)
private lemma ok_kp_140 : exactKneserFullForb 8 2 2 2 4 3 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_25 cov_8_2 cov_8_2 cov_ws_36 cov_ws_25 (by decide)
private lemma ok_kp_141 : exactKneserFullForb 8 2 2 2 4 3 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 2 4 3 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_36 ws_27 cov_8_2 cov_8_2 cov_ws_36 cov_ws_27 (by decide)
private lemma ok_kp_142 : exactKneserFullForb 8 2 2 3 4 2 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 2 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_36 cov_8_2 cov_8_2 cov_ws_32 cov_ws_36 (by decide)
private lemma ok_kp_143 : exactKneserFullForb 8 2 2 3 4 2 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_29 cov_8_2 cov_8_2 cov_ws_32 cov_ws_29 (by decide)
private lemma ok_kp_144 : exactKneserFullForb 8 2 2 3 4 2 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_30 cov_8_2 cov_8_2 cov_ws_32 cov_ws_30 (by decide)
private lemma ok_kp_145 : exactKneserFullForb 8 2 2 3 4 2 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 3 4 2 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_32 ws_31 cov_8_2 cov_8_2 cov_ws_32 cov_ws_31 (by decide)
private lemma ok_kp_146 : exactKneserFullForb 8 2 2 4 4 1 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 1 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_38 cov_8_2 cov_8_2 cov_ws_24 cov_ws_38 (by decide)
private lemma ok_kp_147 : exactKneserFullForb 8 2 2 4 3 1 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 1 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_38 cov_8_2 cov_8_2 cov_ws_26 cov_ws_38 (by decide)
private lemma ok_kp_148 : exactKneserFullForb 8 2 2 4 4 1 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 1 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_33 cov_8_2 cov_8_2 cov_ws_24 cov_ws_33 (by decide)
private lemma ok_kp_149 : exactKneserFullForb 8 2 2 4 2 1 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 1 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_38 cov_8_2 cov_8_2 cov_ws_28 cov_ws_38 (by decide)
private lemma ok_kp_150 : exactKneserFullForb 8 2 2 4 3 1 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 1 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_33 cov_8_2 cov_8_2 cov_ws_26 cov_ws_33 (by decide)
private lemma ok_kp_151 : exactKneserFullForb 8 2 2 4 4 1 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 1 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_34 cov_8_2 cov_8_2 cov_ws_24 cov_ws_34 (by decide)
private lemma ok_kp_152 : exactKneserFullForb 8 2 2 4 1 1 4 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 1 1 4 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_37 ws_38 cov_8_2 cov_8_2 cov_ws_37 cov_ws_38 (by decide)
private lemma ok_kp_153 : exactKneserFullForb 8 2 2 4 2 1 3 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 2 1 3 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_28 ws_33 cov_8_2 cov_8_2 cov_ws_28 cov_ws_33 (by decide)
private lemma ok_kp_154 : exactKneserFullForb 8 2 2 4 3 1 2 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 3 1 2 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_26 ws_34 cov_8_2 cov_8_2 cov_ws_26 cov_ws_34 (by decide)
private lemma ok_kp_155 : exactKneserFullForb 8 2 2 4 4 1 1 = true :=
  exactKneserFullForb_of_wsets 8 2 2 4 4 1 1 (by omega) (by omega) (by omega) (by omega)
    df_8_2 df_8_2 ws_24 ws_35 cov_8_2 cov_8_2 cov_ws_24 cov_ws_35 (by decide)
private lemma ok_kp_156 : exactKneserFullForb 9 1 1 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 1 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_39 ws_40 cov_9_1 cov_9_1 cov_ws_39 cov_ws_40 (by decide)
private lemma ok_kp_157 : exactKneserFullForb 9 1 1 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 1 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_40 ws_40 cov_9_1 cov_9_1 cov_ws_40 cov_ws_40 (by decide)
private lemma ok_kp_158 : exactKneserFullForb 9 1 1 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 1 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_41 ws_40 cov_9_1 cov_9_1 cov_ws_41 cov_ws_40 (by decide)
private lemma ok_kp_159 : exactKneserFullForb 9 1 1 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 1 1 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_40 ws_41 cov_9_1 cov_9_1 cov_ws_40 cov_ws_41 (by decide)
private lemma ok_kp_160 : exactKneserFullForb 9 1 1 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 1 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_42 ws_40 cov_9_1 cov_9_1 cov_ws_42 cov_ws_40 (by decide)
private lemma ok_kp_161 : exactKneserFullForb 9 1 1 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 1 1 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_42 ws_41 cov_9_1 cov_9_1 cov_ws_42 cov_ws_41 (by decide)
private lemma ok_kp_162 : exactKneserFullForb 9 1 1 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 1 1 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_40 ws_42 cov_9_1 cov_9_1 cov_ws_40 cov_ws_42 (by decide)
private lemma ok_kp_163 : exactKneserFullForb 9 1 1 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 1 1 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_41 ws_42 cov_9_1 cov_9_1 cov_ws_41 cov_ws_42 (by decide)
private lemma ok_kp_164 : exactKneserFullForb 9 1 1 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 1 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_1 ws_40 ws_39 cov_9_1 cov_9_1 cov_ws_40 cov_ws_39 (by decide)
private lemma ok_kp_165 : exactKneserFullForb 9 1 2 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 2 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_39 ws_43 cov_9_1 cov_9_2 cov_ws_39 cov_ws_43 (by decide)
private lemma ok_kp_166 : exactKneserFullForb 9 1 2 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 2 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_39 ws_44 cov_9_1 cov_9_2 cov_ws_39 cov_ws_44 (by decide)
private lemma ok_kp_167 : exactKneserFullForb 9 1 2 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 2 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_40 ws_43 cov_9_1 cov_9_2 cov_ws_40 cov_ws_43 (by decide)
private lemma ok_kp_168 : exactKneserFullForb 9 1 2 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 2 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_40 ws_44 cov_9_1 cov_9_2 cov_ws_40 cov_ws_44 (by decide)
private lemma ok_kp_169 : exactKneserFullForb 9 1 2 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 2 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_41 ws_44 cov_9_1 cov_9_2 cov_ws_41 cov_ws_44 (by decide)
private lemma ok_kp_170 : exactKneserFullForb 9 1 2 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 1 2 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_40 ws_45 cov_9_1 cov_9_2 cov_ws_40 cov_ws_45 (by decide)
private lemma ok_kp_171 : exactKneserFullForb 9 1 2 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 2 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_42 ws_44 cov_9_1 cov_9_2 cov_ws_42 cov_ws_44 (by decide)
private lemma ok_kp_172 : exactKneserFullForb 9 1 2 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 1 2 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_42 ws_45 cov_9_1 cov_9_2 cov_ws_42 cov_ws_45 (by decide)
private lemma ok_kp_173 : exactKneserFullForb 9 1 2 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 1 2 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_40 ws_46 cov_9_1 cov_9_2 cov_ws_40 cov_ws_46 (by decide)
private lemma ok_kp_174 : exactKneserFullForb 9 1 2 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 1 2 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_2 ws_41 ws_46 cov_9_1 cov_9_2 cov_ws_41 cov_ws_46 (by decide)
private lemma ok_kp_175 : exactKneserFullForb 9 1 3 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 3 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_39 ws_47 cov_9_1 cov_9_3 cov_ws_39 cov_ws_47 (by decide)
private lemma ok_kp_176 : exactKneserFullForb 9 1 3 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_48 cov_9_1 cov_9_3 cov_ws_40 cov_ws_48 (by decide)
private lemma ok_kp_177 : exactKneserFullForb 9 1 3 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_41 ws_48 cov_9_1 cov_9_3 cov_ws_41 cov_ws_48 (by decide)
private lemma ok_kp_178 : exactKneserFullForb 9 1 3 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_49 cov_9_1 cov_9_3 cov_ws_40 cov_ws_49 (by decide)
private lemma ok_kp_179 : exactKneserFullForb 9 1 3 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_42 ws_48 cov_9_1 cov_9_3 cov_ws_42 cov_ws_48 (by decide)
private lemma ok_kp_180 : exactKneserFullForb 9 1 3 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_39 ws_48 cov_9_1 cov_9_3 cov_ws_39 cov_ws_48 (by decide)
private lemma ok_kp_181 : exactKneserFullForb 9 1 3 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 9 1 3 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_42 ws_49 cov_9_1 cov_9_3 cov_ws_42 cov_ws_49 (by decide)
private lemma ok_kp_182 : exactKneserFullForb 9 1 3 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_50 cov_9_1 cov_9_3 cov_ws_40 cov_ws_50 (by decide)
private lemma ok_kp_183 : exactKneserFullForb 9 1 3 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_41 ws_50 cov_9_1 cov_9_3 cov_ws_41 cov_ws_50 (by decide)
private lemma ok_kp_184 : exactKneserFullForb 9 1 3 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_51 cov_9_1 cov_9_3 cov_ws_40 cov_ws_51 (by decide)
private lemma ok_kp_185 : exactKneserFullForb 9 1 3 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_47 cov_9_1 cov_9_3 cov_ws_40 cov_ws_47 (by decide)
private lemma ok_kp_186 : exactKneserFullForb 9 1 3 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_41 ws_47 cov_9_1 cov_9_3 cov_ws_41 cov_ws_47 (by decide)
private lemma ok_kp_187 : exactKneserFullForb 9 1 3 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_52 cov_9_1 cov_9_3 cov_ws_40 cov_ws_52 (by decide)
private lemma ok_kp_188 : exactKneserFullForb 9 1 3 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 1 3 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_42 ws_47 cov_9_1 cov_9_3 cov_ws_42 cov_ws_47 (by decide)
private lemma ok_kp_189 : exactKneserFullForb 9 1 3 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 1 3 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_42 ws_52 cov_9_1 cov_9_3 cov_ws_42 cov_ws_52 (by decide)
private lemma ok_kp_190 : exactKneserFullForb 9 1 3 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_40 ws_53 cov_9_1 cov_9_3 cov_ws_40 cov_ws_53 (by decide)
private lemma ok_kp_191 : exactKneserFullForb 9 1 3 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 1 3 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_1 df_9_3 ws_41 ws_53 cov_9_1 cov_9_3 cov_ws_41 cov_ws_53 (by decide)
private lemma ok_kp_192 : exactKneserFullForb 9 2 2 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_54 cov_9_2 cov_9_2 cov_ws_54 cov_ws_54 (by decide)
private lemma ok_kp_193 : exactKneserFullForb 9 2 2 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_55 ws_54 cov_9_2 cov_9_2 cov_ws_55 cov_ws_54 (by decide)
private lemma ok_kp_194 : exactKneserFullForb 9 2 2 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_55 cov_9_2 cov_9_2 cov_ws_54 cov_ws_55 (by decide)
private lemma ok_kp_195 : exactKneserFullForb 9 2 2 4 2 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_56 ws_54 cov_9_2 cov_9_2 cov_ws_56 cov_ws_54 (by decide)
private lemma ok_kp_196 : exactKneserFullForb 9 2 2 4 3 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_55 ws_55 cov_9_2 cov_9_2 cov_ws_55 cov_ws_55 (by decide)
private lemma ok_kp_197 : exactKneserFullForb 9 2 2 4 4 4 2 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_56 cov_9_2 cov_9_2 cov_ws_54 cov_ws_56 (by decide)
private lemma ok_kp_198 : exactKneserFullForb 9 2 2 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_57 ws_54 cov_9_2 cov_9_2 cov_ws_57 cov_ws_54 (by decide)
private lemma ok_kp_199 : exactKneserFullForb 9 2 2 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_58 ws_54 cov_9_2 cov_9_2 cov_ws_58 cov_ws_54 (by decide)
private lemma ok_kp_200 : exactKneserFullForb 9 2 2 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_57 ws_55 cov_9_2 cov_9_2 cov_ws_57 cov_ws_55 (by decide)
private lemma ok_kp_201 : exactKneserFullForb 9 2 2 3 2 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_59 ws_54 cov_9_2 cov_9_2 cov_ws_59 cov_ws_54 (by decide)
private lemma ok_kp_202 : exactKneserFullForb 9 2 2 3 3 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_58 ws_55 cov_9_2 cov_9_2 cov_ws_58 cov_ws_55 (by decide)
private lemma ok_kp_203 : exactKneserFullForb 9 2 2 3 4 4 2 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_57 ws_56 cov_9_2 cov_9_2 cov_ws_57 cov_ws_56 (by decide)
private lemma ok_kp_204 : exactKneserFullForb 9 2 2 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_57 cov_9_2 cov_9_2 cov_ws_54 cov_ws_57 (by decide)
private lemma ok_kp_205 : exactKneserFullForb 9 2 2 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_55 ws_57 cov_9_2 cov_9_2 cov_ws_55 cov_ws_57 (by decide)
private lemma ok_kp_206 : exactKneserFullForb 9 2 2 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_58 cov_9_2 cov_9_2 cov_ws_54 cov_ws_58 (by decide)
private lemma ok_kp_207 : exactKneserFullForb 9 2 2 4 2 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_56 ws_57 cov_9_2 cov_9_2 cov_ws_56 cov_ws_57 (by decide)
private lemma ok_kp_208 : exactKneserFullForb 9 2 2 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_55 ws_58 cov_9_2 cov_9_2 cov_ws_55 cov_ws_58 (by decide)
private lemma ok_kp_209 : exactKneserFullForb 9 2 2 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_59 cov_9_2 cov_9_2 cov_ws_54 cov_ws_59 (by decide)
private lemma ok_kp_210 : exactKneserFullForb 9 2 2 2 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 2 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_60 ws_54 cov_9_2 cov_9_2 cov_ws_60 cov_ws_54 (by decide)
private lemma ok_kp_211 : exactKneserFullForb 9 2 2 2 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 2 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_61 ws_54 cov_9_2 cov_9_2 cov_ws_61 cov_ws_54 (by decide)
private lemma ok_kp_212 : exactKneserFullForb 9 2 2 2 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 2 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_60 ws_55 cov_9_2 cov_9_2 cov_ws_60 cov_ws_55 (by decide)
private lemma ok_kp_213 : exactKneserFullForb 9 2 2 2 2 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 2 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_62 ws_54 cov_9_2 cov_9_2 cov_ws_62 cov_ws_54 (by decide)
private lemma ok_kp_214 : exactKneserFullForb 9 2 2 2 3 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 2 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_61 ws_55 cov_9_2 cov_9_2 cov_ws_61 cov_ws_55 (by decide)
private lemma ok_kp_215 : exactKneserFullForb 9 2 2 2 4 4 2 = true :=
  exactKneserFullForb_of_wsets 9 2 2 2 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_60 ws_56 cov_9_2 cov_9_2 cov_ws_60 cov_ws_56 (by decide)
private lemma ok_kp_216 : exactKneserFullForb 9 2 2 3 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_57 ws_57 cov_9_2 cov_9_2 cov_ws_57 cov_ws_57 (by decide)
private lemma ok_kp_217 : exactKneserFullForb 9 2 2 3 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_58 ws_57 cov_9_2 cov_9_2 cov_ws_58 cov_ws_57 (by decide)
private lemma ok_kp_218 : exactKneserFullForb 9 2 2 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_57 ws_58 cov_9_2 cov_9_2 cov_ws_57 cov_ws_58 (by decide)
private lemma ok_kp_219 : exactKneserFullForb 9 2 2 3 2 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_59 ws_57 cov_9_2 cov_9_2 cov_ws_59 cov_ws_57 (by decide)
private lemma ok_kp_220 : exactKneserFullForb 9 2 2 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_58 ws_58 cov_9_2 cov_9_2 cov_ws_58 cov_ws_58 (by decide)
private lemma ok_kp_221 : exactKneserFullForb 9 2 2 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 9 2 2 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_57 ws_59 cov_9_2 cov_9_2 cov_ws_57 cov_ws_59 (by decide)
private lemma ok_kp_222 : exactKneserFullForb 9 2 2 4 4 2 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 2 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_60 cov_9_2 cov_9_2 cov_ws_54 cov_ws_60 (by decide)
private lemma ok_kp_223 : exactKneserFullForb 9 2 2 4 3 2 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 3 2 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_55 ws_60 cov_9_2 cov_9_2 cov_ws_55 cov_ws_60 (by decide)
private lemma ok_kp_224 : exactKneserFullForb 9 2 2 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_61 cov_9_2 cov_9_2 cov_ws_54 cov_ws_61 (by decide)
private lemma ok_kp_225 : exactKneserFullForb 9 2 2 4 2 2 4 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 2 2 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_56 ws_60 cov_9_2 cov_9_2 cov_ws_56 cov_ws_60 (by decide)
private lemma ok_kp_226 : exactKneserFullForb 9 2 2 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_55 ws_61 cov_9_2 cov_9_2 cov_ws_55 cov_ws_61 (by decide)
private lemma ok_kp_227 : exactKneserFullForb 9 2 2 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 9 2 2 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_2 ws_54 ws_62 cov_9_2 cov_9_2 cov_ws_54 cov_ws_62 (by decide)
private lemma ok_kp_228 : exactKneserFullForb 9 2 3 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_63 cov_9_2 cov_9_3 cov_ws_54 cov_ws_63 (by decide)
private lemma ok_kp_229 : exactKneserFullForb 9 2 3 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_55 ws_63 cov_9_2 cov_9_3 cov_ws_55 cov_ws_63 (by decide)
private lemma ok_kp_230 : exactKneserFullForb 9 2 3 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_64 cov_9_2 cov_9_3 cov_ws_54 cov_ws_64 (by decide)
private lemma ok_kp_231 : exactKneserFullForb 9 2 3 4 2 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_56 ws_63 cov_9_2 cov_9_3 cov_ws_56 cov_ws_63 (by decide)
private lemma ok_kp_232 : exactKneserFullForb 9 2 3 4 3 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_55 ws_64 cov_9_2 cov_9_3 cov_ws_55 cov_ws_64 (by decide)
private lemma ok_kp_233 : exactKneserFullForb 9 2 3 4 4 4 2 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_65 cov_9_2 cov_9_3 cov_ws_54 cov_ws_65 (by decide)
private lemma ok_kp_234 : exactKneserFullForb 9 2 3 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_57 ws_63 cov_9_2 cov_9_3 cov_ws_57 cov_ws_63 (by decide)
private lemma ok_kp_235 : exactKneserFullForb 9 2 3 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_58 ws_63 cov_9_2 cov_9_3 cov_ws_58 cov_ws_63 (by decide)
private lemma ok_kp_236 : exactKneserFullForb 9 2 3 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_57 ws_64 cov_9_2 cov_9_3 cov_ws_57 cov_ws_64 (by decide)
private lemma ok_kp_237 : exactKneserFullForb 9 2 3 3 2 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_59 ws_63 cov_9_2 cov_9_3 cov_ws_59 cov_ws_63 (by decide)
private lemma ok_kp_238 : exactKneserFullForb 9 2 3 3 3 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_58 ws_64 cov_9_2 cov_9_3 cov_ws_58 cov_ws_64 (by decide)
private lemma ok_kp_239 : exactKneserFullForb 9 2 3 3 4 4 2 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_57 ws_65 cov_9_2 cov_9_3 cov_ws_57 cov_ws_65 (by decide)
private lemma ok_kp_240 : exactKneserFullForb 9 2 3 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_66 cov_9_2 cov_9_3 cov_ws_54 cov_ws_66 (by decide)
private lemma ok_kp_241 : exactKneserFullForb 9 2 3 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_55 ws_66 cov_9_2 cov_9_3 cov_ws_55 cov_ws_66 (by decide)
private lemma ok_kp_242 : exactKneserFullForb 9 2 3 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_67 cov_9_2 cov_9_3 cov_ws_54 cov_ws_67 (by decide)
private lemma ok_kp_243 : exactKneserFullForb 9 2 3 4 2 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_56 ws_66 cov_9_2 cov_9_3 cov_ws_56 cov_ws_66 (by decide)
private lemma ok_kp_244 : exactKneserFullForb 9 2 3 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_55 ws_67 cov_9_2 cov_9_3 cov_ws_55 cov_ws_67 (by decide)
private lemma ok_kp_245 : exactKneserFullForb 9 2 3 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_68 cov_9_2 cov_9_3 cov_ws_54 cov_ws_68 (by decide)
private lemma ok_kp_246 : exactKneserFullForb 9 2 3 2 4 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 2 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_60 ws_63 cov_9_2 cov_9_3 cov_ws_60 cov_ws_63 (by decide)
private lemma ok_kp_247 : exactKneserFullForb 9 2 3 2 3 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 2 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_61 ws_63 cov_9_2 cov_9_3 cov_ws_61 cov_ws_63 (by decide)
private lemma ok_kp_248 : exactKneserFullForb 9 2 3 2 4 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 2 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_60 ws_64 cov_9_2 cov_9_3 cov_ws_60 cov_ws_64 (by decide)
private lemma ok_kp_249 : exactKneserFullForb 9 2 3 2 2 4 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 2 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_62 ws_63 cov_9_2 cov_9_3 cov_ws_62 cov_ws_63 (by decide)
private lemma ok_kp_250 : exactKneserFullForb 9 2 3 2 3 4 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 2 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_61 ws_64 cov_9_2 cov_9_3 cov_ws_61 cov_ws_64 (by decide)
private lemma ok_kp_251 : exactKneserFullForb 9 2 3 2 4 4 2 = true :=
  exactKneserFullForb_of_wsets 9 2 3 2 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_60 ws_65 cov_9_2 cov_9_3 cov_ws_60 cov_ws_65 (by decide)
private lemma ok_kp_252 : exactKneserFullForb 9 2 3 3 4 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_57 ws_66 cov_9_2 cov_9_3 cov_ws_57 cov_ws_66 (by decide)
private lemma ok_kp_253 : exactKneserFullForb 9 2 3 3 3 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_58 ws_66 cov_9_2 cov_9_3 cov_ws_58 cov_ws_66 (by decide)
private lemma ok_kp_254 : exactKneserFullForb 9 2 3 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_57 ws_67 cov_9_2 cov_9_3 cov_ws_57 cov_ws_67 (by decide)
private lemma ok_kp_255 : exactKneserFullForb 9 2 3 3 2 3 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_59 ws_66 cov_9_2 cov_9_3 cov_ws_59 cov_ws_66 (by decide)
private lemma ok_kp_256 : exactKneserFullForb 9 2 3 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_58 ws_67 cov_9_2 cov_9_3 cov_ws_58 cov_ws_67 (by decide)
private lemma ok_kp_257 : exactKneserFullForb 9 2 3 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 9 2 3 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_57 ws_68 cov_9_2 cov_9_3 cov_ws_57 cov_ws_68 (by decide)
private lemma ok_kp_258 : exactKneserFullForb 9 2 3 4 4 2 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 2 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_69 cov_9_2 cov_9_3 cov_ws_54 cov_ws_69 (by decide)
private lemma ok_kp_259 : exactKneserFullForb 9 2 3 4 3 2 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 3 2 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_55 ws_69 cov_9_2 cov_9_3 cov_ws_55 cov_ws_69 (by decide)
private lemma ok_kp_260 : exactKneserFullForb 9 2 3 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_70 cov_9_2 cov_9_3 cov_ws_54 cov_ws_70 (by decide)
private lemma ok_kp_261 : exactKneserFullForb 9 2 3 4 2 2 4 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 2 2 4 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_56 ws_69 cov_9_2 cov_9_3 cov_ws_56 cov_ws_69 (by decide)
private lemma ok_kp_262 : exactKneserFullForb 9 2 3 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_55 ws_70 cov_9_2 cov_9_3 cov_ws_55 cov_ws_70 (by decide)
private lemma ok_kp_263 : exactKneserFullForb 9 2 3 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 9 2 3 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_9_2 df_9_3 ws_54 ws_71 cov_9_2 cov_9_3 cov_ws_54 cov_ws_71 (by decide)
private lemma ok_kn_0 : checkKneserCliques 8 1 1 2 3 5 [] = true :=
  checkKneserCliques_of_pairs 8 1 1 2 3 5 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_1 : checkKneserCliques 8 1 1 2 4 5 [[(2, 4)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 1 2 4 5 [[(2, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_0
private lemma ok_kn_2 : checkKneserCliques 8 1 1 3 3 6 [] = true :=
  checkKneserCliques_of_pairs 8 1 1 3 3 6 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_3 : checkKneserCliques 8 1 1 3 4 6 [[(3, 4)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 1 3 4 6 [[(3, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_1
private lemma ok_kn_4 : checkKneserCliques 8 1 1 4 4 6 [[(4, 4), (3, 4), (4, 3)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 1 4 4 6 [[(4, 4), (3, 4), (4, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_2
  · exact ok_kp_3
  · exact ok_kp_4
  · exact ok_kp_5
  · exact ok_kp_1
  · exact ok_kp_6
  · exact ok_kp_7
  · exact ok_kp_8
  · exact ok_kp_9
private lemma ok_kn_5 : checkKneserCliques 8 1 2 2 4 5 [[(2, 4)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 2 4 5 [[(2, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_10
private lemma ok_kn_6 : checkKneserCliques 8 1 2 3 3 5 [[(3, 3)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 3 3 5 [[(3, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_11
private lemma ok_kn_7 : checkKneserCliques 8 1 2 3 4 5 [[(3, 4), (2, 4), (3, 3)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 3 4 5 [[(3, 4), (2, 4), (3, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_12
  · exact ok_kp_13
  · exact ok_kp_14
  · exact ok_kp_15
  · exact ok_kp_10
  · exact ok_kp_16
  · exact ok_kp_17
  · exact ok_kp_18
  · exact ok_kp_11
private lemma ok_kn_8 : checkKneserCliques 8 1 2 4 1 4 [[(4, 1)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 4 1 4 [[(4, 1)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_19
private lemma ok_kn_9 : checkKneserCliques 8 1 2 4 2 5 [[(4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 4 2 5 [[(4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_20
private lemma ok_kn_10 : checkKneserCliques 8 1 2 4 3 5 [[(4, 3), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 4 3 5 [[(4, 3), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_21
  · exact ok_kp_22
  · exact ok_kp_23
  · exact ok_kp_24
  · exact ok_kp_11
  · exact ok_kp_25
  · exact ok_kp_26
  · exact ok_kp_27
  · exact ok_kp_20
private lemma ok_kn_11 : checkKneserCliques 8 1 2 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 2 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_kp_28
  · exact ok_kp_29
  · exact ok_kp_30
  · exact ok_kp_31
  · exact ok_kp_32
  · exact ok_kp_33
  · exact ok_kp_34
  · exact ok_kp_12
  · exact ok_kp_35
  · exact ok_kp_13
  · exact ok_kp_14
  · exact ok_kp_36
  · exact ok_kp_37
  · exact ok_kp_38
  · exact ok_kp_21
  · exact ok_kp_39
  · exact ok_kp_22
  · exact ok_kp_23
  · exact ok_kp_40
  · exact ok_kp_15
  · exact ok_kp_41
  · exact ok_kp_10
  · exact ok_kp_16
  · exact ok_kp_42
  · exact ok_kp_43
  · exact ok_kp_17
  · exact ok_kp_24
  · exact ok_kp_18
  · exact ok_kp_11
  · exact ok_kp_25
  · exact ok_kp_44
  · exact ok_kp_45
  · exact ok_kp_26
  · exact ok_kp_46
  · exact ok_kp_27
  · exact ok_kp_20
private lemma ok_kn_12 : checkKneserCliques 8 1 3 4 3 5 [[(4, 3), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 8 1 3 4 3 5 [[(4, 3), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_47
  · exact ok_kp_48
  · exact ok_kp_49
  · exact ok_kp_50
  · exact ok_kp_51
  · exact ok_kp_52
  · exact ok_kp_53
  · exact ok_kp_54
  · exact ok_kp_55
private lemma ok_kn_13 : checkKneserCliques 8 2 2 3 4 4 [[(3, 4), (2, 4), (3, 3), (1, 4), (2, 3), (3, 2)]] = true := by
  refine checkKneserCliques_of_pairs 8 2 2 3 4 4 [[(3, 4), (2, 4), (3, 3), (1, 4), (2, 3), (3, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_kp_56
  · exact ok_kp_57
  · exact ok_kp_58
  · exact ok_kp_59
  · exact ok_kp_60
  · exact ok_kp_61
  · exact ok_kp_62
  · exact ok_kp_63
  · exact ok_kp_64
  · exact ok_kp_65
  · exact ok_kp_66
  · exact ok_kp_67
  · exact ok_kp_68
  · exact ok_kp_69
  · exact ok_kp_70
  · exact ok_kp_71
  · exact ok_kp_72
  · exact ok_kp_73
  · exact ok_kp_74
  · exact ok_kp_75
  · exact ok_kp_76
  · exact ok_kp_77
  · exact ok_kp_78
  · exact ok_kp_79
  · exact ok_kp_80
  · exact ok_kp_81
  · exact ok_kp_82
  · exact ok_kp_83
  · exact ok_kp_84
  · exact ok_kp_85
  · exact ok_kp_86
  · exact ok_kp_87
  · exact ok_kp_88
  · exact ok_kp_89
  · exact ok_kp_90
  · exact ok_kp_91
private lemma ok_kn_14 : checkKneserCliques 8 2 2 4 4 4 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2), (1, 4), (2, 3), (3, 2), (4, 1)]] = true := by
  refine checkKneserCliques_of_pairs 8 2 2 4 4 4 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2), (1, 4), (2, 3), (3, 2), (4, 1)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_kp_92
  · exact ok_kp_93
  · exact ok_kp_94
  · exact ok_kp_95
  · exact ok_kp_96
  · exact ok_kp_97
  · exact ok_kp_98
  · exact ok_kp_99
  · exact ok_kp_100
  · exact ok_kp_101
  · exact ok_kp_102
  · exact ok_kp_56
  · exact ok_kp_103
  · exact ok_kp_57
  · exact ok_kp_58
  · exact ok_kp_104
  · exact ok_kp_59
  · exact ok_kp_60
  · exact ok_kp_61
  · exact ok_kp_105
  · exact ok_kp_106
  · exact ok_kp_107
  · exact ok_kp_108
  · exact ok_kp_109
  · exact ok_kp_110
  · exact ok_kp_111
  · exact ok_kp_112
  · exact ok_kp_113
  · exact ok_kp_114
  · exact ok_kp_115
  · exact ok_kp_116
  · exact ok_kp_62
  · exact ok_kp_117
  · exact ok_kp_63
  · exact ok_kp_64
  · exact ok_kp_118
  · exact ok_kp_65
  · exact ok_kp_66
  · exact ok_kp_67
  · exact ok_kp_119
  · exact ok_kp_120
  · exact ok_kp_68
  · exact ok_kp_121
  · exact ok_kp_69
  · exact ok_kp_70
  · exact ok_kp_122
  · exact ok_kp_71
  · exact ok_kp_72
  · exact ok_kp_73
  · exact ok_kp_123
  · exact ok_kp_124
  · exact ok_kp_125
  · exact ok_kp_126
  · exact ok_kp_127
  · exact ok_kp_128
  · exact ok_kp_129
  · exact ok_kp_130
  · exact ok_kp_131
  · exact ok_kp_132
  · exact ok_kp_133
  · exact ok_kp_134
  · exact ok_kp_74
  · exact ok_kp_135
  · exact ok_kp_75
  · exact ok_kp_76
  · exact ok_kp_136
  · exact ok_kp_77
  · exact ok_kp_78
  · exact ok_kp_79
  · exact ok_kp_137
  · exact ok_kp_138
  · exact ok_kp_80
  · exact ok_kp_139
  · exact ok_kp_81
  · exact ok_kp_82
  · exact ok_kp_140
  · exact ok_kp_83
  · exact ok_kp_84
  · exact ok_kp_85
  · exact ok_kp_141
  · exact ok_kp_142
  · exact ok_kp_86
  · exact ok_kp_143
  · exact ok_kp_87
  · exact ok_kp_88
  · exact ok_kp_144
  · exact ok_kp_89
  · exact ok_kp_90
  · exact ok_kp_91
  · exact ok_kp_145
  · exact ok_kp_146
  · exact ok_kp_147
  · exact ok_kp_148
  · exact ok_kp_149
  · exact ok_kp_150
  · exact ok_kp_151
  · exact ok_kp_152
  · exact ok_kp_153
  · exact ok_kp_154
  · exact ok_kp_155
private lemma ok_kn_15 : checkKneserCliques 9 1 1 2 4 6 [] = true :=
  checkKneserCliques_of_pairs 9 1 1 2 4 6 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_16 : checkKneserCliques 9 1 1 3 3 6 [] = true :=
  checkKneserCliques_of_pairs 9 1 1 3 3 6 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_17 : checkKneserCliques 9 1 1 3 4 6 [[(3, 4)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 1 3 4 6 [[(3, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_156
private lemma ok_kn_18 : checkKneserCliques 9 1 1 4 4 6 [[(4, 4), (3, 4), (4, 3)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 1 4 4 6 [[(4, 4), (3, 4), (4, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_157
  · exact ok_kp_158
  · exact ok_kp_159
  · exact ok_kp_160
  · exact ok_kp_156
  · exact ok_kp_161
  · exact ok_kp_162
  · exact ok_kp_163
  · exact ok_kp_164
private lemma ok_kn_19 : checkKneserCliques 9 1 2 2 4 6 [] = true :=
  checkKneserCliques_of_pairs 9 1 2 2 4 6 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_20 : checkKneserCliques 9 1 2 3 3 5 [[(3, 3)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 2 3 3 5 [[(3, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_165
private lemma ok_kn_21 : checkKneserCliques 9 1 2 3 4 6 [[(3, 4)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 2 3 4 6 [[(3, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_166
private lemma ok_kn_22 : checkKneserCliques 9 1 2 4 2 6 [] = true :=
  checkKneserCliques_of_pairs 9 1 2 4 2 6 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_23 : checkKneserCliques 9 1 2 4 3 6 [[(4, 3)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 2 4 3 6 [[(4, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_167
private lemma ok_kn_24 : checkKneserCliques 9 1 2 4 4 6 [[(4, 4), (3, 4), (4, 3)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 2 4 4 6 [[(4, 4), (3, 4), (4, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_168
  · exact ok_kp_169
  · exact ok_kp_170
  · exact ok_kp_171
  · exact ok_kp_166
  · exact ok_kp_172
  · exact ok_kp_173
  · exact ok_kp_174
  · exact ok_kp_167
private lemma ok_kn_25 : checkKneserCliques 9 1 3 3 4 6 [[(3, 4)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 3 3 4 6 [[(3, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_175
private lemma ok_kn_26 : checkKneserCliques 9 1 3 4 3 5 [[(4, 3), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 3 4 3 5 [[(4, 3), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_176
  · exact ok_kp_177
  · exact ok_kp_178
  · exact ok_kp_179
  · exact ok_kp_180
  · exact ok_kp_181
  · exact ok_kp_182
  · exact ok_kp_183
  · exact ok_kp_184
private lemma ok_kn_27 : checkKneserCliques 9 1 3 4 4 6 [[(4, 4), (3, 4), (4, 3)]] = true := by
  refine checkKneserCliques_of_pairs 9 1 3 4 4 6 [[(4, 4), (3, 4), (4, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_185
  · exact ok_kp_186
  · exact ok_kp_187
  · exact ok_kp_188
  · exact ok_kp_175
  · exact ok_kp_189
  · exact ok_kp_190
  · exact ok_kp_191
  · exact ok_kp_176
private lemma ok_kn_28 : checkKneserCliques 9 2 2 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 9 2 2 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_kp_192
  · exact ok_kp_193
  · exact ok_kp_194
  · exact ok_kp_195
  · exact ok_kp_196
  · exact ok_kp_197
  · exact ok_kp_198
  · exact ok_kp_199
  · exact ok_kp_200
  · exact ok_kp_201
  · exact ok_kp_202
  · exact ok_kp_203
  · exact ok_kp_204
  · exact ok_kp_205
  · exact ok_kp_206
  · exact ok_kp_207
  · exact ok_kp_208
  · exact ok_kp_209
  · exact ok_kp_210
  · exact ok_kp_211
  · exact ok_kp_212
  · exact ok_kp_213
  · exact ok_kp_214
  · exact ok_kp_215
  · exact ok_kp_216
  · exact ok_kp_217
  · exact ok_kp_218
  · exact ok_kp_219
  · exact ok_kp_220
  · exact ok_kp_221
  · exact ok_kp_222
  · exact ok_kp_223
  · exact ok_kp_224
  · exact ok_kp_225
  · exact ok_kp_226
  · exact ok_kp_227
private lemma ok_kn_29 : checkKneserCliques 9 2 3 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 9 2 3 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_kp_228
  · exact ok_kp_229
  · exact ok_kp_230
  · exact ok_kp_231
  · exact ok_kp_232
  · exact ok_kp_233
  · exact ok_kp_234
  · exact ok_kp_235
  · exact ok_kp_236
  · exact ok_kp_237
  · exact ok_kp_238
  · exact ok_kp_239
  · exact ok_kp_240
  · exact ok_kp_241
  · exact ok_kp_242
  · exact ok_kp_243
  · exact ok_kp_244
  · exact ok_kp_245
  · exact ok_kp_246
  · exact ok_kp_247
  · exact ok_kp_248
  · exact ok_kp_249
  · exact ok_kp_250
  · exact ok_kp_251
  · exact ok_kp_252
  · exact ok_kp_253
  · exact ok_kp_254
  · exact ok_kp_255
  · exact ok_kp_256
  · exact ok_kp_257
  · exact ok_kp_258
  · exact ok_kp_259
  · exact ok_kp_260
  · exact ok_kp_261
  · exact ok_kp_262
  · exact ok_kp_263

private def survList89 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 1, 2, 3), (8, 1, 1, 2, 4), (8, 1, 1, 3, 3), (8, 1, 1, 3, 4), (8, 1, 1, 4, 4), (8, 1, 2, 2, 4), (8, 1, 2, 3, 3), (8, 1, 2, 3, 4), (8, 1, 2, 4, 1), (8, 1, 2, 4, 2), (8, 1, 2, 4, 3), (8, 1, 2, 4, 4), (8, 1, 3, 4, 3), (8, 2, 2, 3, 4), (8, 2, 2, 4, 4), (9, 1, 1, 2, 4), (9, 1, 1, 3, 3), (9, 1, 1, 3, 4), (9, 1, 1, 4, 4), (9, 1, 2, 2, 4), (9, 1, 2, 3, 3), (9, 1, 2, 3, 4), (9, 1, 2, 4, 2), (9, 1, 2, 4, 3), (9, 1, 2, 4, 4), (9, 1, 3, 3, 4), (9, 1, 3, 4, 3), (9, 1, 3, 4, 4), (9, 2, 2, 4, 4), (9, 2, 3, 4, 4)]

private def checkNonSurvDead89 : Bool :=
  [8, 9].all fun m =>
    (List.range 7).all fun i1 =>
      let d1 := i1 + 1
      (List.range (2 * m - 2)).all fun i2 =>
        let d2 := i2 + 1
        if d1 ≤ d2 ∧ d1 + d2 ≤ 2 * m - 2 then
          (List.range (exactDmaxFast m d1 + 1)).all fun W1 =>
            (List.range (exactDmaxFast m d2 + 1)).all fun W2 =>
              if d1 = d2 ∧ W2 < W1 then true
              else if survList89.contains (m, d1, d2, W1, W2) then true
              else
                let c := svBoundMicro m d1 W1 + svBoundMicro m d2 W2 + e12Micro m d1 d2 W1 W2
                let aR := 2 * m - 1 - d1 - d2
                let bR := 2 * m - 2 - d1 - d2
                decide (3 * (c + jacksonBound m aR bR + (aR + bR) * (W1 + W2)) < (4 * m - 1) * (4 * m - 2))
        else true

private lemma ok_nonSurvDead89 : checkNonSurvDead89 = true := by decide

private lemma ok_box_0_b1 : checkR2ArithOk 8 1 1 2 3 224 5 0 4 [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] = true := by decide
private lemma ok_box_0_b2 : checkR2ArithOk 8 1 1 2 3 221 5 0 4 [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 3, 3, 2] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] = true := by decide
private lemma ok_box_1_b1 : checkR2ArithOk 8 1 1 2 4 226 5 1 4 [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [2, 2, 2] [4, 3, 2, 1, 0] = true := by decide
private lemma ok_box_1_b2 : checkR2ArithOk 8 1 1 2 4 223 5 1 4 [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] = true := by decide
private lemma ok_box_2_b1 : checkR2ArithOk 8 1 1 3 3 231 6 0 4 [3, 3, 2, 1] [3, 3, 2, 1] [3, 3, 3, 2] [3, 3, 3, 2] [3, 3, 2, 1] [3, 3, 2, 1] = true := by decide
private lemma ok_box_2_b2 : checkR2ArithOk 8 1 1 3 3 228 6 0 4 [3, 3, 2, 1] [3, 3, 2, 1] [3, 3, 3, 2] [3, 3, 3, 2] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] = true := by decide
private lemma ok_box_3_b1 : checkR2ArithOk 8 1 1 3 4 233 6 1 4 [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 3, 3, 2] [4, 4, 3, 2, 1] [3, 3, 2, 1] [4, 3, 2, 1, 0] = true := by decide
private lemma ok_box_3_b2 : checkR2ArithOk 8 1 1 3 4 230 6 1 4 [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 3, 3, 2] [4, 4, 3, 2, 1] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] = true := by decide
private lemma ok_box_4_b1 : checkR2ArithOk 8 1 1 4 4 235 6 2 4 [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 4, 3, 2, 1] [4, 4, 3, 2, 1] [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] = true := by decide
private lemma ok_box_4_b2 : checkR2ArithOk 8 1 1 4 4 232 6 2 4 [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 4, 3, 2, 1] [4, 4, 3, 2, 1] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] = true := by decide
private lemma ok_box_5 : checkR2ArithOk 8 1 2 2 4 205 5 1 4 [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_6 : checkR2ArithOk 8 1 2 3 3 212 5 1 5 [3, 3, 2, 1] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] = true := by decide
private lemma ok_box_7 : checkR2ArithOk 8 1 2 3 4 212 5 2 5 [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_8 : checkR2ArithOk 8 1 2 4 1 202 4 1 5 [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] = true := by decide
private lemma ok_box_9 : checkR2ArithOk 8 1 2 4 2 207 5 1 5 [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] = true := by decide
private lemma ok_box_10 : checkR2ArithOk 8 1 2 4 3 214 5 2 5 [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] = true := by decide
private lemma ok_box_11 : checkR2ArithOk 8 1 2 4 4 214 5 3 5 [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_12 : checkR2ArithOk 8 1 3 4 3 209 5 2 5 [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] = true := by decide
private lemma ok_box_13 : checkR2ArithOk 8 2 2 3 4 214 4 3 7 [3, 1, 0, 0] [4, 1, 0, 0, 0] [3, 0, 0, 0] [4, 0, 0, 0, 0] [3, 0, 0, 0] [4, 0, 0, 0, 0] = true := by decide
private lemma ok_box_14 : checkR2ArithOk 8 2 2 4 4 214 4 4 7 [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] = true := by decide
private lemma ok_box_15 : checkR2ArithOk 9 1 1 2 4 287 6 0 5 [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [2, 2, 2] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_16 : checkR2ArithOk 9 1 1 3 3 293 6 0 5 [3, 3, 2, 1] [3, 3, 2, 1] [3, 3, 3, 2] [3, 3, 3, 2] [3, 2, 2, 0] [3, 2, 2, 0] = true := by decide
private lemma ok_box_17 : checkR2ArithOk 9 1 1 3 4 295 6 1 5 [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 3, 3, 2] [4, 4, 3, 2, 1] [3, 2, 2, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_18 : checkR2ArithOk 9 1 1 4 4 297 6 2 5 [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 4, 3, 2, 1] [4, 4, 3, 2, 1] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_19 : checkR2ArithOk 9 1 2 2 4 277 6 0 5 [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_20 : checkR2ArithOk 9 1 2 3 3 279 5 1 6 [3, 3, 2, 1] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] = true := by decide
private lemma ok_box_21 : checkR2ArithOk 9 1 2 3 4 279 6 1 5 [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 3, 3, 2] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_22 : checkR2ArithOk 9 1 2 4 2 272 6 0 5 [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] = true := by decide
private lemma ok_box_23 : checkR2ArithOk 9 1 2 4 3 281 6 1 5 [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 4, 3, 2, 1] [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 2, 2, 0] = true := by decide
private lemma ok_box_24 : checkR2ArithOk 9 1 2 4 4 281 6 2 5 [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 4, 3, 2, 1] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_25 : checkR2ArithOk 9 1 3 3 4 277 6 1 6 [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_26 : checkR2ArithOk 9 1 3 4 3 279 5 2 7 [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 1, 0, 0] [3, 2, 1, 0] [4, 2, 1, 0, 0] [3, 2, 1, 0] = true := by decide
private lemma ok_box_27 : checkR2ArithOk 9 1 3 4 4 279 6 2 6 [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] = true := by decide
private lemma ok_box_28 : checkR2ArithOk 9 2 2 4 4 293 5 3 7 [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 1, 0, 0] [4, 2, 1, 0, 0] [4, 2, 1, 0, 0] [4, 2, 1, 0, 0] = true := by decide
private lemma ok_box_29 : checkR2ArithOk 9 2 3 4 4 283 5 3 8 [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] = true := by decide
private lemma ok_oj_81_full : checkOppTradeTable 8 1 4 3 2 5 true [4, 3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 8 1 4 3 2 5 true df_8_1 [4, 3, 2, 1, 0] cov_8_1 (by decide)

private lemma close_R2_8_9 (hghlm : BipGHLM) (hjvz : JacksonVZ) (htp : Top1PeelAndKonig)
    (m : ℕ) (hm8 : 8 ≤ m) (hm9 : m ≤ 9) (hR2 : R2Micro m) : False := by
  rcases hR2 with ⟨d1, d2, hd1, hd1_7, hd12, hdsum, W1, W2, hW1, hW2, hWsym,
    R, w1, w2, eC1, eC2, e12, hRb, hRfree, hw, heC1, heC2, he12, _, htot,
    _, _, hcg1, hcg2, htrade_same, htrade_opp, hkn⟩
  have hW1' : W1 ≤ exactDmaxFast m d1 := hW1.trans (exactDmax_le_fast m d1 hm8 hm9 hd1 hd1_7)
  have hW2' : W2 ≤ exactDmaxFast m d2 := by
    by_cases hd2_7 : d2 ≤ 7
    · exact hW2.trans (exactDmax_le_fast m d2 hm8 hm9 (by omega) hd2_7)
    · have hle2 : exactDmax m d2 ≤ 2 := exactDmax_le_two_of_large_d m d2 (by omega) (by omega)
      have hfast2 : exactDmaxFast m d2 = 2 := by
        unfold exactDmaxFast
        have h89 : m = 8 ∨ m = 9 := by omega
        rcases h89 with rfl | rfl <;> (split <;> first | omega | rfl)
      omega
  by_cases hmem : survList89.contains (m, d1, d2, W1, W2) = true
  · have hmem' : (m, d1, d2, W1, W2) ∈ survList89 := List.contains_iff_mem.mp hmem
    unfold survList89 at hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · by_cases he : eC1 ≤ 25 ∨ eC2 ≤ 25
      · have hT0 : 224 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have hs1 : svBoundMicro 8 1 2 = 37 := by decide
          have hs2 : svBoundMicro 8 1 3 = 30 := by decide
          have hs12 : e12Micro 8 1 1 2 3 = 22 := by decide
          rcases he with h1 | h2 <;> omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 2 3 224 5 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_0
          [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1]
          (by decide) (by decide) (by decide) (by decide) ok_st_0 ok_st_1 ok_op_0 ok_op_1
          (hoj_of_table hw htrade_opp [2, 2, 2] [3, 3, 2, 1] (by decide) (by decide) ok_op_2 ok_op_3 (by omega))
          ok_box_0_b1
      · push_neg at he
        have hT0 : 221 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have h1 : svBoundMicro 8 1 2 + svBoundMicro 8 1 3 + e12Micro 8 1 1 2 3 = 89 := by decide
          omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 2 3 221 5 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_0
          [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 3, 3, 2] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_0 ok_st_1 ok_op_0 ok_op_1
          (hoj_tight_811 (by omega) (by omega) hw (by omega) (by omega)
            (hcg1 rfl (by omega) 4 (by omega) (by omega))
            (hcg2 rfl (by omega) 4 (by omega) (by omega))
            (hoj_of_table (W1 := 4) (W2 := 4) (fun v => ⟨by have := (hw v).1; omega, by have := (hw v).2; omega⟩)
              htrade_opp [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] (by decide) (by decide) ok_oj_81_full ok_oj_81_full (by omega)))
          ok_box_0_b2
    · by_cases he : eC1 ≤ 25 ∨ eC2 ≤ 25
      · have hT0 : 226 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have hs1 : svBoundMicro 8 1 2 = 37 := by decide
          have hs2 : svBoundMicro 8 1 4 = 28 := by decide
          have hs12 : e12Micro 8 1 1 2 4 = 22 := by decide
          rcases he with h1 | h2 <;> omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 2 4 226 5 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(2, 4)]] ok_kn_1
          [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [2, 2, 2] [4, 3, 2, 1, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_0 ok_st_2 ok_op_0 ok_op_4
          (hoj_of_table hw htrade_opp [2, 2, 2] [4, 3, 2, 1, 0] (by decide) (by decide) ok_op_2 ok_op_5 (by omega))
          ok_box_1_b1
      · push_neg at he
        have hT0 : 223 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have h1 : svBoundMicro 8 1 2 + svBoundMicro 8 1 4 + e12Micro 8 1 1 2 4 = 87 := by decide
          omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 2 4 223 5 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(2, 4)]] ok_kn_1
          [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_0 ok_st_2 ok_op_0 ok_op_4
          (hoj_tight_811 (by omega) (by omega) hw (by omega) (by omega)
            (hcg1 rfl (by omega) 4 (by omega) (by omega))
            (hcg2 rfl (by omega) 4 (by omega) (by omega))
            (hoj_of_table (W1 := 4) (W2 := 4) (fun v => ⟨by have := (hw v).1; omega, by have := (hw v).2; omega⟩)
              htrade_opp [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] (by decide) (by decide) ok_oj_81_full ok_oj_81_full (by omega)))
          ok_box_1_b2
    · by_cases he : eC1 ≤ 25 ∨ eC2 ≤ 25
      · have hT0 : 231 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have hs1 : svBoundMicro 8 1 3 = 30 := by decide
          have hs2 : svBoundMicro 8 1 3 = 30 := by decide
          have hs12 : e12Micro 8 1 1 3 3 = 22 := by decide
          rcases he with h1 | h2 <;> omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 3 3 231 6 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_2
          [3, 3, 2, 1] [3, 3, 2, 1] [3, 3, 3, 2] [3, 3, 3, 2] [3, 3, 2, 1] [3, 3, 2, 1]
          (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_1 ok_op_1 ok_op_1
          (hoj_of_table hw htrade_opp [3, 3, 2, 1] [3, 3, 2, 1] (by decide) (by decide) ok_op_3 ok_op_3 (by omega))
          ok_box_2_b1
      · push_neg at he
        have hT0 : 228 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have h1 : svBoundMicro 8 1 3 + svBoundMicro 8 1 3 + e12Micro 8 1 1 3 3 = 82 := by decide
          omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 3 3 228 6 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_2
          [3, 3, 2, 1] [3, 3, 2, 1] [3, 3, 3, 2] [3, 3, 3, 2] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_1 ok_op_1 ok_op_1
          (hoj_tight_811 (by omega) (by omega) hw (by omega) (by omega)
            (hcg1 rfl (by omega) 4 (by omega) (by omega))
            (hcg2 rfl (by omega) 4 (by omega) (by omega))
            (hoj_of_table (W1 := 4) (W2 := 4) (fun v => ⟨by have := (hw v).1; omega, by have := (hw v).2; omega⟩)
              htrade_opp [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] (by decide) (by decide) ok_oj_81_full ok_oj_81_full (by omega)))
          ok_box_2_b2
    · by_cases he : eC1 ≤ 25 ∨ eC2 ≤ 25
      · have hT0 : 233 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have hs1 : svBoundMicro 8 1 3 = 30 := by decide
          have hs2 : svBoundMicro 8 1 4 = 28 := by decide
          have hs12 : e12Micro 8 1 1 3 4 = 22 := by decide
          rcases he with h1 | h2 <;> omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 3 4 233 6 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4)]] ok_kn_3
          [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 3, 3, 2] [4, 4, 3, 2, 1] [3, 3, 2, 1] [4, 3, 2, 1, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_2 ok_op_1 ok_op_4
          (hoj_of_table hw htrade_opp [3, 3, 2, 1] [4, 3, 2, 1, 0] (by decide) (by decide) ok_op_3 ok_op_5 (by omega))
          ok_box_3_b1
      · push_neg at he
        have hT0 : 230 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have h1 : svBoundMicro 8 1 3 + svBoundMicro 8 1 4 + e12Micro 8 1 1 3 4 = 80 := by decide
          omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 3 4 230 6 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4)]] ok_kn_3
          [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 3, 3, 2] [4, 4, 3, 2, 1] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_2 ok_op_1 ok_op_4
          (hoj_tight_811 (by omega) (by omega) hw (by omega) (by omega)
            (hcg1 rfl (by omega) 4 (by omega) (by omega))
            (hcg2 rfl (by omega) 4 (by omega) (by omega))
            (hoj_of_table (W1 := 4) (W2 := 4) (fun v => ⟨by have := (hw v).1; omega, by have := (hw v).2; omega⟩)
              htrade_opp [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] (by decide) (by decide) ok_oj_81_full ok_oj_81_full (by omega)))
          ok_box_3_b2
    · by_cases he : eC1 ≤ 25 ∨ eC2 ≤ 25
      · have hT0 : 235 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have hs1 : svBoundMicro 8 1 4 = 28 := by decide
          have hs2 : svBoundMicro 8 1 4 = 28 := by decide
          have hs12 : e12Micro 8 1 1 4 4 = 22 := by decide
          rcases he with h1 | h2 <;> omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 4 4 235 6 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3)]] ok_kn_4
          [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 4, 3, 2, 1] [4, 4, 3, 2, 1] [4, 3, 2, 1, 0] [4, 3, 2, 1, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_2 ok_st_2 ok_op_4 ok_op_4
          (hoj_of_table hw htrade_opp [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] (by decide) (by decide) ok_op_5 ok_op_5 (by omega))
          ok_box_4_b1
      · push_neg at he
        have hT0 : 232 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
          have h1 : svBoundMicro 8 1 4 + svBoundMicro 8 1 4 + e12Micro 8 1 1 4 4 = 78 := by decide
          omega
        exact close_r2_box_core hghlm hjvz htp 8 1 1 4 4 232 6 4 (by omega) (by omega) (by omega) (by omega)
          R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3)]] ok_kn_4
          [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 4, 3, 2, 1] [4, 4, 3, 2, 1] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0]
          (by decide) (by decide) (by decide) (by decide) ok_st_2 ok_st_2 ok_op_4 ok_op_4
          (hoj_tight_811 (by omega) (by omega) hw (by omega) (by omega)
            (hcg1 rfl (by omega) 4 (by omega) (by omega))
            (hcg2 rfl (by omega) 4 (by omega) (by omega))
            (hoj_of_table (W1 := 4) (W2 := 4) (fun v => ⟨by have := (hw v).1; omega, by have := (hw v).2; omega⟩)
              htrade_opp [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] (by decide) (by decide) ok_oj_81_full ok_oj_81_full (by omega)))
          ok_box_4_b2
    · have hT0 : 205 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 2 + svBoundMicro 8 2 4 + e12Micro 8 1 2 2 4 = 105 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 2 4 205 5 4 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(2, 4)]] ok_kn_5
        [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_0 ok_st_3 ok_op_0 ok_op_6
        (hoj_of_table hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_2 ok_op_7 (by omega))
        ok_box_5
    · have hT0 : 212 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 3 + svBoundMicro 8 2 3 + e12Micro 8 1 2 3 3 = 98 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 3 3 212 5 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 3)]] ok_kn_6
        [3, 3, 2, 1] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_4 ok_st_5 ok_op_8 ok_op_9
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_10 ok_op_11 (by omega))
        ok_box_6
    · have hT0 : 212 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 3 + svBoundMicro 8 2 4 + e12Micro 8 1 2 3 4 = 98 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 3 4 212 5 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4), (2, 4), (3, 3)]] ok_kn_7
        [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_4 ok_st_6 ok_op_8 ok_op_12
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_10 ok_op_13 (by omega))
        ok_box_7
    · have hT0 : 202 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 4 + svBoundMicro 8 2 1 + e12Micro 8 1 2 4 1 = 108 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 4 1 202 4 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 1)]] ok_kn_8
        [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_8 ok_op_14 ok_op_15
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [1, 1] (by decide) (by decide) ok_op_16 ok_op_17 (by omega))
        ok_box_8
    · have hT0 : 207 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 4 + svBoundMicro 8 2 2 + e12Micro 8 1 2 4 2 = 103 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 4 2 207 5 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 2)]] ok_kn_9
        [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_9 ok_op_14 ok_op_18
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [2, 2, 2] (by decide) (by decide) ok_op_16 ok_op_19 (by omega))
        ok_box_9
    · have hT0 : 214 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 4 + svBoundMicro 8 2 3 + e12Micro 8 1 2 4 3 = 96 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 4 3 214 5 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 3), (3, 3), (4, 2)]] ok_kn_10
        [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_5 ok_op_14 ok_op_9
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_16 ok_op_11 (by omega))
        ok_box_10
    · have hT0 : 214 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 4 + svBoundMicro 8 2 4 + e12Micro 8 1 2 4 4 = 96 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 2 4 4 214 5 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] ok_kn_11
        [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_6 ok_op_14 ok_op_12
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_13 (by omega))
        ok_box_11
    · have hT0 : 209 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 1 4 + svBoundMicro 8 3 3 + e12Micro 8 1 3 4 3 = 101 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 1 3 4 3 209 5 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 3), (3, 3), (4, 2)]] ok_kn_12
        [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_10 ok_op_14 ok_op_20
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_16 ok_op_21 (by omega))
        ok_box_12
    · have hT0 : 214 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 2 3 + svBoundMicro 8 2 4 + e12Micro 8 2 2 3 4 = 96 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 2 2 3 4 214 4 7 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4), (2, 4), (3, 3), (1, 4), (2, 3), (3, 2)]] ok_kn_13
        [3, 1, 0, 0] [4, 1, 0, 0, 0] [3, 0, 0, 0] [4, 0, 0, 0, 0] [3, 0, 0, 0] [4, 0, 0, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_11 ok_st_12 ok_op_22 ok_op_23
        (hoj_of_table hw htrade_opp [3, 0, 0, 0] [4, 0, 0, 0, 0] (by decide) (by decide) ok_op_24 ok_op_25 (by omega))
        ok_box_13
    · have hT0 : 214 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 8 2 4 + svBoundMicro 8 2 4 + e12Micro 8 2 2 4 4 = 96 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 8 2 2 4 4 214 4 7 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2), (1, 4), (2, 3), (3, 2), (4, 1)]] ok_kn_14
        [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_12 ok_st_12 ok_op_23 ok_op_23
        (hoj_of_table hw htrade_opp [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] (by decide) (by decide) ok_op_25 ok_op_25 (by omega))
        ok_box_14
    · have hT0 : 287 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 2 + svBoundMicro 9 1 4 + e12Micro 9 1 1 2 4 = 110 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 1 2 4 287 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_15
        [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [2, 2, 2] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_13 ok_st_14 ok_op_26 ok_op_27
        (hoj_of_table hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_28 ok_op_29 (by omega))
        ok_box_15
    · have hT0 : 293 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 3 + svBoundMicro 9 1 3 + e12Micro 9 1 1 3 3 = 104 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 1 3 3 293 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_16
        [3, 3, 2, 1] [3, 3, 2, 1] [3, 3, 3, 2] [3, 3, 3, 2] [3, 2, 2, 0] [3, 2, 2, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_15 ok_st_15 ok_op_30 ok_op_30
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_31 ok_op_31 (by omega))
        ok_box_16
    · have hT0 : 295 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 3 + svBoundMicro 9 1 4 + e12Micro 9 1 1 3 4 = 102 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 1 3 4 295 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4)]] ok_kn_17
        [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 3, 3, 2] [4, 4, 3, 2, 1] [3, 2, 2, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_15 ok_st_14 ok_op_30 ok_op_27
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_31 ok_op_29 (by omega))
        ok_box_17
    · have hT0 : 297 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 4 + svBoundMicro 9 1 4 + e12Micro 9 1 1 4 4 = 100 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 1 4 4 297 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3)]] ok_kn_18
        [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 4, 3, 2, 1] [4, 4, 3, 2, 1] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_14 ok_st_14 ok_op_27 ok_op_27
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_29 ok_op_29 (by omega))
        ok_box_18
    · have hT0 : 277 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 2 + svBoundMicro 9 2 4 + e12Micro 9 1 2 2 4 = 120 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 2 2 4 277 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_19
        [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_13 ok_st_16 ok_op_26 ok_op_32
        (hoj_of_table hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_28 ok_op_33 (by omega))
        ok_box_19
    · have hT0 : 279 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 3 + svBoundMicro 9 2 3 + e12Micro 9 1 2 3 3 = 118 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 2 3 3 279 5 6 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 3)]] ok_kn_20
        [3, 3, 2, 1] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_17 ok_st_18 ok_op_34 ok_op_35
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_36 ok_op_37 (by omega))
        ok_box_20
    · have hT0 : 279 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 3 + svBoundMicro 9 2 4 + e12Micro 9 1 2 3 4 = 118 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 2 3 4 279 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4)]] ok_kn_21
        [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 3, 3, 2] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_15 ok_st_16 ok_op_30 ok_op_32
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_31 ok_op_33 (by omega))
        ok_box_21
    · have hT0 : 272 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 4 + svBoundMicro 9 2 2 + e12Micro 9 1 2 4 2 = 125 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 2 4 2 272 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [] ok_kn_22
        [4, 3, 2, 1, 0] [2, 2, 2] [4, 4, 3, 2, 1] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2]
        (by decide) (by decide) (by decide) (by decide) ok_st_14 ok_st_19 ok_op_27 ok_op_38
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [2, 2, 2] (by decide) (by decide) ok_op_29 ok_op_39 (by omega))
        ok_box_22
    · have hT0 : 281 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 4 + svBoundMicro 9 2 3 + e12Micro 9 1 2 4 3 = 116 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 2 4 3 281 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 3)]] ok_kn_23
        [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 4, 3, 2, 1] [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 2, 2, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_14 ok_st_20 ok_op_27 ok_op_40
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_29 ok_op_41 (by omega))
        ok_box_23
    · have hT0 : 281 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 4 + svBoundMicro 9 2 4 + e12Micro 9 1 2 4 4 = 116 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 2 4 4 281 6 5 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3)]] ok_kn_24
        [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 4, 3, 2, 1] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_14 ok_st_16 ok_op_27 ok_op_32
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_29 ok_op_33 (by omega))
        ok_box_24
    · have hT0 : 277 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 3 + svBoundMicro 9 3 4 + e12Micro 9 1 3 3 4 = 120 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 3 3 4 277 6 6 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(3, 4)]] ok_kn_25
        [3, 3, 2, 1] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_17 ok_st_21 ok_op_34 ok_op_42
        (hoj_of_table hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_36 ok_op_43 (by omega))
        ok_box_25
    · have hT0 : 279 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 4 + svBoundMicro 9 3 3 + e12Micro 9 1 3 4 3 = 118 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 3 4 3 279 5 7 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 3), (3, 3), (4, 2)]] ok_kn_26
        [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 1, 0, 0] [3, 2, 1, 0] [4, 2, 1, 0, 0] [3, 2, 1, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_22 ok_st_23 ok_op_44 ok_op_45
        (hoj_of_table hw htrade_opp [4, 2, 1, 0, 0] [3, 2, 1, 0] (by decide) (by decide) ok_op_46 ok_op_47 (by omega))
        ok_box_26
    · have hT0 : 279 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 1 4 + svBoundMicro 9 3 4 + e12Micro 9 1 3 4 4 = 118 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 1 3 4 4 279 6 6 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3)]] ok_kn_27
        [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_24 ok_st_21 ok_op_48 ok_op_42
        (hoj_of_table hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_49 ok_op_43 (by omega))
        ok_box_27
    · have hT0 : 293 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 2 4 + svBoundMicro 9 2 4 + e12Micro 9 2 2 4 4 = 104 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 2 2 4 4 293 5 7 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] ok_kn_28
        [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 1, 0, 0] [4, 2, 1, 0, 0] [4, 2, 1, 0, 0] [4, 2, 1, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_25 ok_st_25 ok_op_50 ok_op_50
        (hoj_of_table hw htrade_opp [4, 2, 1, 0, 0] [4, 2, 1, 0, 0] (by decide) (by decide) ok_op_51 ok_op_51 (by omega))
        ok_box_28
    · have hT0 : 283 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
        have h1 : svBoundMicro 9 2 4 + svBoundMicro 9 3 4 + e12Micro 9 2 3 4 4 = 114 := by decide
        omega
      exact close_r2_box_core hghlm hjvz htp 9 2 3 4 4 283 5 8 (by omega) (by omega) (by omega) (by omega)
        R w1 w2 hRb hRfree hw hT0 hkn htrade_same htrade_opp [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] ok_kn_29
        [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] [4, 0, 0, 0, 0]
        (by decide) (by decide) (by decide) (by decide) ok_st_26 ok_st_27 ok_op_52 ok_op_53
        (hoj_of_table hw htrade_opp [4, 0, 0, 0, 0] [4, 0, 0, 0, 0] (by decide) (by decide) ok_op_54 ok_op_55 (by omega))
        ok_box_29
  · -- Crude-dead box!
    have h1 := List.all_eq_true.mp ok_nonSurvDead89 m (by simp; omega)
    have h2 := List.all_eq_true.mp h1 (d1 - 1) (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (d2 - 1) (List.mem_range.mpr (by omega))
    have hd1e : d1 - 1 + 1 = d1 := by omega
    have hd2e : d2 - 1 + 1 = d2 := by omega
    simp only [hd1e, hd2e] at h3
    rw [if_pos ⟨hd12, hdsum⟩] at h3
    have h4 := List.all_eq_true.mp h3 W1 (List.mem_range.mpr (by omega))
    have h5 := List.all_eq_true.mp h4 W2 (List.mem_range.mpr (by omega))
    have hnot_sym : ¬ (d1 = d2 ∧ W2 < W1) := fun ⟨h, hlt⟩ => by have := hWsym h; omega
    rw [if_neg hnot_sym, if_neg hmem, decide_eq_true_eq] at h5
    have heR : bipEdgesIn R Finset.univ ≤ jacksonBound m (2 * m - 1 - d1 - d2) (2 * m - 2 - d1 - d2) := by
      rw [bipEdgesIn_univ_eq]; exact hjvz.1 m _ _ (by omega) R hRb hRfree
    have hsw : (∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), (w1 v + w2 v)) ≤
        ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * (W1 + W2) := by
      calc (∑ v, (w1 v + w2 v)) ≤ ∑ _ : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), (W1 + W2) :=
            Finset.sum_le_sum fun v _ => Nat.add_le_add (hw v).1 (hw v).2
        _ = ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * (W1 + W2) := by simp
    omega

end Erdos556EvenH4R1H4R1H2

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro _ht2 _hfe hghlm hjvz _htz htp _htm m hm8 hm9 hR
  rcases hR with hR2 | hR3
  · exact Erdos556EvenH4R1H4R1H2.close_R2_8_9 hghlm hjvz htp m hm8 hm9 hR2
  · exact Erdos556EvenH4R1H4R1H2.close_R3_8_9 m hm8 hm9 hR3

