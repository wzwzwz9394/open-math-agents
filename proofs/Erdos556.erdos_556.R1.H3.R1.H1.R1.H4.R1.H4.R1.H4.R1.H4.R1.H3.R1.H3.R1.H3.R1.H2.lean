import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
namespace Erdos556EvenH4R1H3R1H2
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
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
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
private def LemmaM5_3 : Prop :=
  ∀ (a b : ℕ), 5 ≤ a → a ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (∀ v : Fin a ⊕ Fin b, 3 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
      (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = 3 * b ∧
      3 * (a - 2) ≤ b ∧
      ∃ (a1 a3 : Fin a) (center : Fin (a - 2) → Fin a) (star : Fin b → Fin (a - 2)),
        a1 ≠ a3 ∧
        Function.Injective center ∧
        (∀ i : Fin (a - 2), center i ≠ a1 ∧ center i ≠ a3) ∧
        (∀ y : Fin b,
          G.Adj (Sum.inl a1) (Sum.inr y) ∧
          G.Adj (Sum.inl a3) (Sum.inr y) ∧
          G.Adj (Sum.inl (center (star y))) (Sum.inr y)) ∧
        (∀ y1 y2 : Fin b, y1 ≠ y2 → star y1 = star y2 →
          ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
            ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j)
private def Top1PeelAndKonig : Prop :=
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
  (∀ (a b W0 p T0 : ℕ), 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ w : Fin a ⊕ Fin b → ℕ, (∀ v, w v ≤ W0) →
      T0 ≤ bipEdgesIn G Finset.univ + ∑ v : Fin a ⊕ Fin b, w v →
      (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
      ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
        T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
        ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v) ∧
  (∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
      (∀ e ∈ M, G.Adj (Sum.inl e.1) (Sum.inr e.2)) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ x : Fin a, ∀ y : Fin b, G.Adj (Sum.inl x) (Sum.inr y) → x ∈ CA ∨ y ∈ CY) ∧
      CA.card + CY.card = M.card) ∧
  (∀ (a b t : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    1 ≤ t →
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      bipEdgesIn G Finset.univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card))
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
private def TradeoffsAndTwoCycleMicro : Prop :=
  (∀ (L d : ℕ) [NeZero L], 2 ≤ L → 1 ≤ d →
    ∀ (forb : ℕ → Bool) (S T : Finset (ZMod L)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∀ s ∈ S, ∀ t ∈ T, forb (s - t).val = false) →
      T.card ≤ exactMaxT L d forb S.card) ∧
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
private def df_5_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 33, 36, 48]]
private lemma cov_5_1 : ∀ mk : ℕ, mk < 1 <<< (5 + 1) → isDfreeMask (5 + 1) 1 mk = true → ∃ c ∈ df_5_1, mk ∈ c :=
  dfree_cover_of_tree (5 + 1) 1 df_5_1 (by decide)
private def df_5_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 65, 96]]
private lemma cov_5_2 : ∀ mk : ℕ, mk < 1 <<< (5 + 2) → isDfreeMask (5 + 2) 2 mk = true → ∃ c ∈ df_5_2, mk ∈ c :=
  dfree_cover_of_tree (5 + 2) 2 df_5_2 (by decide)
private def df_5_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 129, 192]]
private lemma cov_5_3 : ∀ mk : ℕ, mk < 1 <<< (5 + 3) → isDfreeMask (5 + 3) 3 mk = true → ∃ c ∈ df_5_3, mk ∈ c :=
  dfree_cover_of_tree (5 + 3) 3 df_5_3 (by decide)
private def df_5_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 257, 384]]
private lemma cov_5_4 : ∀ mk : ℕ, mk < 1 <<< (5 + 4) → isDfreeMask (5 + 4) 4 mk = true → ∃ c ∈ df_5_4, mk ∈ c :=
  dfree_cover_of_tree (5 + 4) 4 df_5_4 (by decide)
private def df_5_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 513], [768]]
private lemma cov_5_5 : ∀ mk : ℕ, mk < 1 <<< (5 + 5) → isDfreeMask (5 + 5) 5 mk = true → ∃ c ∈ df_5_5, mk ∈ c :=
  dfree_cover_of_tree (5 + 5) 5 df_5_5 (by decide)
private def df_5_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1025, 1536]]
private lemma cov_5_6 : ∀ mk : ℕ, mk < 1 <<< (5 + 6) → isDfreeMask (5 + 6) 6 mk = true → ∃ c ∈ df_5_6, mk ∈ c :=
  dfree_cover_of_tree (5 + 6) 6 df_5_6 (by decide)
private def df_5_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 2049, 3072]]
private lemma cov_5_7 : ∀ mk : ℕ, mk < 1 <<< (5 + 7) → isDfreeMask (5 + 7) 7 mk = true → ∃ c ∈ df_5_7, mk ∈ c :=
  dfree_cover_of_tree (5 + 7) 7 df_5_7 (by decide)
private def df_6_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 34, 36, 38, 48], [50, 64, 65, 68, 72, 73, 76, 96, 100]]
private lemma cov_6_1 : ∀ mk : ℕ, mk < 1 <<< (6 + 1) → isDfreeMask (6 + 1) 1 mk = true → ∃ c ∈ df_6_1, mk ∈ c :=
  dfree_cover_of_tree (6 + 1) 1 df_6_1 (by decide)
private def df_6_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 34, 48, 64, 68, 96, 128, 129, 136], [192]]
private lemma cov_6_2 : ∀ mk : ℕ, mk < 1 <<< (6 + 2) → isDfreeMask (6 + 2) 2 mk = true → ∃ c ∈ df_6_2, mk ∈ c :=
  dfree_cover_of_tree (6 + 2) 2 df_6_2 (by decide)
private def df_6_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 257, 384]]
private lemma cov_6_3 : ∀ mk : ℕ, mk < 1 <<< (6 + 3) → isDfreeMask (6 + 3) 3 mk = true → ∃ c ∈ df_6_3, mk ∈ c :=
  dfree_cover_of_tree (6 + 3) 3 df_6_3 (by decide)
private def df_6_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 513], [768]]
private lemma cov_6_4 : ∀ mk : ℕ, mk < 1 <<< (6 + 4) → isDfreeMask (6 + 4) 4 mk = true → ∃ c ∈ df_6_4, mk ∈ c :=
  dfree_cover_of_tree (6 + 4) 4 df_6_4 (by decide)
private def df_6_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1025, 1536]]
private lemma cov_6_5 : ∀ mk : ℕ, mk < 1 <<< (6 + 5) → isDfreeMask (6 + 5) 5 mk = true → ∃ c ∈ df_6_5, mk ∈ c :=
  dfree_cover_of_tree (6 + 5) 5 df_6_5 (by decide)
private def df_6_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 2049, 3072]]
private lemma cov_6_6 : ∀ mk : ℕ, mk < 1 <<< (6 + 6) → isDfreeMask (6 + 6) 6 mk = true → ∃ c ∈ df_6_6, mk ∈ c :=
  dfree_cover_of_tree (6 + 6) 6 df_6_6 (by decide)
private def df_6_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 4097, 6144]]
private lemma cov_6_7 : ∀ mk : ℕ, mk < 1 <<< (6 + 7) → isDfreeMask (6 + 7) 7 mk = true → ∃ c ∈ df_6_7, mk ∈ c :=
  dfree_cover_of_tree (6 + 7) 7 df_6_7 (by decide)
private def df_7_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36], [38, 48, 49, 50, 51, 64, 66, 68, 70, 72, 76, 96, 98, 100, 102, 128, 129, 132, 136, 137], [140, 144, 145, 152, 153, 192, 196, 200, 204]]
private lemma cov_7_1 : ∀ mk : ℕ, mk < 1 <<< (7 + 1) → isDfreeMask (7 + 1) 1 mk = true → ∃ c ∈ df_7_1, mk ∈ c :=
  dfree_cover_of_tree (7 + 1) 1 df_7_1 (by decide)
private def df_7_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 33, 34, 35, 48, 49, 64, 66, 68], [70, 96, 98, 128, 132, 136, 140, 192, 196, 256, 257, 264, 272, 273, 280, 384, 392]]
private lemma cov_7_2 : ∀ mk : ℕ, mk < 1 <<< (7 + 2) → isDfreeMask (7 + 2) 2 mk = true → ∃ c ∈ df_7_2, mk ∈ c :=
  dfree_cover_of_tree (7 + 2) 2 df_7_2 (by decide)
private def df_7_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 33, 48, 64, 66, 96, 128, 132, 192, 256], [264, 384, 512, 513, 528, 768]]
private lemma cov_7_3 : ∀ mk : ℕ, mk < 1 <<< (7 + 3) → isDfreeMask (7 + 3) 3 mk = true → ∃ c ∈ df_7_3, mk ∈ c :=
  dfree_cover_of_tree (7 + 3) 3 df_7_3 (by decide)
private def df_7_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1025, 1536]]
private lemma cov_7_4 : ∀ mk : ℕ, mk < 1 <<< (7 + 4) → isDfreeMask (7 + 4) 4 mk = true → ∃ c ∈ df_7_4, mk ∈ c :=
  dfree_cover_of_tree (7 + 4) 4 df_7_4 (by decide)
private def df_7_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 2049, 3072]]
private lemma cov_7_5 : ∀ mk : ℕ, mk < 1 <<< (7 + 5) → isDfreeMask (7 + 5) 5 mk = true → ∃ c ∈ df_7_5, mk ∈ c :=
  dfree_cover_of_tree (7 + 5) 5 df_7_5 (by decide)
private def df_7_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 4097, 6144]]
private lemma cov_7_6 : ∀ mk : ℕ, mk < 1 <<< (7 + 6) → isDfreeMask (7 + 6) 6 mk = true → ∃ c ∈ df_7_6, mk ∈ c :=
  dfree_cover_of_tree (7 + 6) 6 df_7_6 (by decide)
private def df_7_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 6144, 8192, 8193, 12288]]
private lemma cov_7_7 : ∀ mk : ℕ, mk < 1 <<< (7 + 7) → isDfreeMask (7 + 7) 7 mk = true → ∃ c ∈ df_7_7, mk ∈ c :=
  dfree_cover_of_tree (7 + 7) 7 df_7_7 (by decide)
private def jacksonBound (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))
private def exactDmaxFast57 (m d : ℕ) : ℕ :=
  match m, d with
  | 5, _ => 2
  | 6, 1 => 3 | 6, _ => 2
  | 7, 1 => 4 | 7, 2 => 3 | 7, _ => 2
  | _, _ => 2
private lemma exactDmax_le_fast57 (m d : ℕ) (hm5 : 5 ≤ m) (hm7 : m ≤ 7) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    exactDmax m d ≤ exactDmaxFast57 m d := by
  have hm : m = 5 ∨ m = 6 ∨ m = 7 := by omega
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hm with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_7 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_7 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_7_7 (by decide)
private lemma exactDmax_le_two_of_large_d57 (m d : ℕ) (hm5 : 5 ≤ m) (hm7 : m ≤ 7) (hd8 : 8 ≤ d) :
    exactDmax m d ≤ 2 :=
  exactDmax_le_two_of_large_d m d (by omega) (by omega)
private def checkR3Dead57 : Bool :=
  [5, 6, 7].all fun m =>
    (List.range 7).all fun i1 =>
      let d1 := i1 + 1
      (List.range (m - 1)).all fun i2 =>
        let d2 := i2 + 1
        (List.range (m - 1)).all fun i3 =>
          let d3 := i3 + 1
          if d1 ≤ d2 ∧ d2 ≤ d3 ∧ d1 + d2 + d3 ≤ m - 2 then
            let a := m - 1 - d1 - d2 - d3
            let b := m - 2 - d1 - d2 - d3
            (List.range (exactDmaxFast57 m d1 + 1)).all fun W1 =>
              (List.range (exactDmaxFast57 m d2 + 1)).all fun W2 =>
                (List.range (exactDmaxFast57 m d3 + 1)).all fun W3 =>
                  if m = 5 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1 then true
                  else
                    let tot := svBoundMicro m d1 W1 + svBoundMicro m d2 W2 + svBoundMicro m d3 W3 +
                      e12Micro m d1 d2 W1 W2 + e12Micro m d1 d3 W1 W3 + e12Micro m d2 d3 W2 W3 +
                      a * b + (a + b) * (W1 + W2 + W3)
                    decide (3 * tot < (4 * m - 1) * (4 * m - 2))
          else true
private lemma ok_r3Dead57 : checkR3Dead57 = true := by decide
private lemma close_R3_5_7 (m : ℕ) (hm5 : 5 ≤ m) (hm7 : m ≤ 7) (hR3 : R3Micro m) : False := by
  rcases hR3 with ⟨d1, d2, d3, hd1, hd1_7, hd12, hd23, hdsum, W1, W2, W3, hW1, hW2, hW3,
    eC1, eC2, eC3, e12, e13, e23, he1, he2, he3, h12, h13, h23, hm5_111, htot⟩
  have hd2_7 : d2 ≤ 7 := by omega
  have hd3_7 : d3 ≤ 7 := by omega
  have hW1' : W1 ≤ exactDmaxFast57 m d1 := hW1.trans (exactDmax_le_fast57 m d1 hm5 hm7 hd1 hd1_7)
  have hW2' : W2 ≤ exactDmaxFast57 m d2 := hW2.trans (exactDmax_le_fast57 m d2 hm5 hm7 (by omega) hd2_7)
  have hW3' : W3 ≤ exactDmaxFast57 m d3 := hW3.trans (exactDmax_le_fast57 m d3 hm5 hm7 (by omega) hd3_7)
  by_cases h5111 : m = 5 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1
  · rcases h5111 with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hb12, hb13, hb23⟩ := hm5_111 rfl rfl rfl rfl
    have h12' : e12 ≤ 24 := h12.trans (by
      have : W1 ≤ 2 := hW1'; have : W2 ≤ 2 := hW2'; interval_cases W1 <;> interval_cases W2 <;> decide)
    have h13' : e13 ≤ 24 := h13.trans (by
      have : W1 ≤ 2 := hW1'; have : W3 ≤ 2 := hW3'; interval_cases W1 <;> interval_cases W3 <;> decide)
    have h23' : e23 ≤ 24 := h23.trans (by
      have : W2 ≤ 2 := hW2'; have : W3 ≤ 2 := hW3'; interval_cases W2 <;> interval_cases W3 <;> decide)
    have hW123 : W1 + W2 + W3 ≤ 6 := by have : W1 ≤ 2 := hW1'; have : W2 ≤ 2 := hW2'; have : W3 ≤ 2 := hW3'; omega
    omega
  · have h1 := List.all_eq_true.mp ok_r3Dead57 m (by simp; omega)
    have h2 := List.all_eq_true.mp h1 (d1 - 1) (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (d2 - 1) (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp h3 (d3 - 1) (List.mem_range.mpr (by omega))
    have hd1e : d1 - 1 + 1 = d1 := by omega
    have hd2e : d2 - 1 + 1 = d2 := by omega
    have hd3e : d3 - 1 + 1 = d3 := by omega
    simp only [hd1e, hd2e, hd3e] at h4
    rw [if_pos ⟨hd12, hd23, hdsum⟩] at h4
    have h5 := List.all_eq_true.mp h4 W1 (List.mem_range.mpr (by omega))
    have h6 := List.all_eq_true.mp h5 W2 (List.mem_range.mpr (by omega))
    have h7 := List.all_eq_true.mp h6 W3 (List.mem_range.mpr (by omega))
    rw [if_neg h5111, decide_eq_true_eq] at h7
    omega
private def survList57 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(5, 1, 1, 2, 2), (5, 1, 2, 2, 2), (6, 1, 1, 1, 3), (6, 1, 1, 2, 2), (6, 1, 1, 2, 3), (6, 1, 1, 3, 3), (6, 1, 2, 3, 2), (7, 1, 1, 1, 4), (7, 1, 1, 2, 3), (7, 1, 1, 2, 4), (7, 1, 1, 3, 3), (7, 1, 1, 3, 4), (7, 1, 1, 4, 4), (7, 1, 2, 3, 2), (7, 1, 2, 3, 3), (7, 1, 2, 4, 1), (7, 1, 2, 4, 2), (7, 1, 2, 4, 3)]
private def checkNonSurvDead57 : Bool :=
  [5, 6, 7].all fun m =>
    (List.range 7).all fun i1 =>
      let d1 := i1 + 1
      (List.range (2 * m - 2)).all fun i2 =>
        let d2 := i2 + 1
        if d1 ≤ d2 ∧ d1 + d2 ≤ 2 * m - 2 then
          let aR := 2 * m - 1 - d1 - d2
          let bR := 2 * m - 2 - d1 - d2
          (List.range (exactDmaxFast57 m d1 + 1)).all fun W1 =>
            (List.range (exactDmaxFast57 m d2 + 1)).all fun W2 =>
              if d1 = d2 ∧ W2 < W1 then true
              else if survList57.contains (m, d1, d2, W1, W2) then true
              else
                let base := if m = 5 ∧ d1 = 1 ∧ d2 = 1 then 38
                            else svBoundMicro m d1 W1 + svBoundMicro m d2 W2 + e12Micro m d1 d2 W1 W2
                let tot := base + jacksonBound m aR bR + (aR + bR) * (W1 + W2)
                decide (3 * tot < (4 * m - 1) * (4 * m - 2))
        else true
private lemma ok_nonSurvDead57 : checkNonSurvDead57 = true := by decide
private lemma ok_st_0 : checkSameTradeTable 6 1 1 2 1 4 [1, 1] = true :=
  checkSameTradeTable_of_fast 6 1 1 2 1 4 df_6_1 [1, 1] cov_6_1 (by decide)
private lemma ok_st_1 : checkSameTradeTable 6 1 3 2 1 4 [3, 3, 3, 2] = true :=
  checkSameTradeTable_of_fast 6 1 3 2 1 4 df_6_1 [3, 3, 3, 2] cov_6_1 (by decide)
private lemma ok_st_2 : checkSameTradeTable 6 1 3 1 1 1 [3, 3, 3, 2] = true :=
  checkSameTradeTable_of_fast 6 1 3 1 1 1 df_6_1 [3, 3, 3, 2] cov_6_1 (by decide)
private lemma ok_st_3 : checkSameTradeTable 7 1 2 4 1 3 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 7 1 2 4 1 3 df_7_1 [2, 2, 2] cov_7_1 (by decide)
private lemma ok_st_4 : checkSameTradeTable 7 1 3 4 1 3 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 7 1 3 4 1 3 df_7_1 [3, 2, 2, 0] cov_7_1 (by decide)
private lemma ok_st_5 : checkSameTradeTable 7 1 3 1 1 1 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 7 1 3 1 1 1 df_7_1 [3, 3, 2, 1] cov_7_1 (by decide)
private lemma ok_st_6 : checkSameTradeTable 7 2 2 4 1 3 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 7 2 2 4 1 3 df_7_2 [2, 2, 2] cov_7_2 (by decide)
private lemma ok_st_7 : checkSameTradeTable 7 1 3 3 1 4 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 7 1 3 3 1 4 df_7_1 [3, 3, 2, 1] cov_7_1 (by decide)
private lemma ok_st_8 : checkSameTradeTable 7 2 3 3 1 4 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 7 2 3 3 1 4 df_7_2 [3, 2, 2, 0] cov_7_2 (by decide)
private lemma ok_st_9 : checkSameTradeTable 7 1 4 3 1 4 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 3 1 4 df_7_1 [4, 3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_st_10 : checkSameTradeTable 7 2 1 3 1 4 [1, 1] = true :=
  checkSameTradeTable_of_fast 7 2 1 3 1 4 df_7_2 [1, 1] cov_7_2 (by decide)
private lemma ok_st_11 : checkSameTradeTable 7 1 4 1 1 1 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 1 1 1 df_7_1 [4, 3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_st_12 : checkSameTradeTable 5 1 2 2 1 3 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 5 1 2 2 1 3 df_5_1 [2, 2, 2] cov_5_1 (by decide)
private lemma ok_st_13 : checkSameTradeTable 5 1 2 1 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 5 1 2 1 1 1 df_5_1 [2, 2, 2] cov_5_1 (by decide)
private lemma ok_st_14 : checkSameTradeTable 5 1 2 2 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 5 1 2 2 1 1 df_5_1 [2, 2, 2] cov_5_1 (by decide)
private lemma ok_st_15 : checkSameTradeTable 5 1 2 3 1 1 [2, 1, 0] = true :=
  checkSameTradeTable_of_fast 5 1 2 3 1 1 df_5_1 [2, 1, 0] cov_5_1 (by decide)
private lemma ok_st_16 : checkSameTradeTable 5 1 2 4 1 1 [2, 0, 0] = true :=
  checkSameTradeTable_of_fast 5 1 2 4 1 1 df_5_1 [2, 0, 0] cov_5_1 (by decide)
private lemma ok_st_17 : checkSameTradeTable 5 2 2 2 1 3 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 5 2 2 2 1 3 df_5_2 [2, 2, 2] cov_5_2 (by decide)
private lemma ok_st_18 : checkSameTradeTable 5 2 2 1 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 5 2 2 1 1 1 df_5_2 [2, 2, 2] cov_5_2 (by decide)
private lemma ok_st_19 : checkSameTradeTable 5 2 2 2 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 5 2 2 2 1 1 df_5_2 [2, 2, 2] cov_5_2 (by decide)
private lemma ok_st_20 : checkSameTradeTable 5 2 2 3 1 1 [2, 1, 0] = true :=
  checkSameTradeTable_of_fast 5 2 2 3 1 1 df_5_2 [2, 1, 0] cov_5_2 (by decide)
private lemma ok_st_21 : checkSameTradeTable 5 2 2 4 1 1 [2, 0, 0] = true :=
  checkSameTradeTable_of_fast 5 2 2 4 1 1 df_5_2 [2, 0, 0] cov_5_2 (by decide)
private lemma ok_st_22 : checkSameTradeTable 6 1 2 3 1 3 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 6 1 2 3 1 3 df_6_1 [2, 2, 2] cov_6_1 (by decide)
private lemma ok_st_23 : checkSameTradeTable 6 1 2 2 1 4 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 6 1 2 2 1 4 df_6_1 [2, 2, 2] cov_6_1 (by decide)
private lemma ok_st_24 : checkSameTradeTable 6 1 3 3 1 3 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 6 1 3 3 1 3 df_6_1 [3, 2, 2, 0] cov_6_1 (by decide)
private lemma ok_st_25 : checkSameTradeTable 6 1 3 2 1 1 [3, 3, 3, 2] = true :=
  checkSameTradeTable_of_fast 6 1 3 2 1 1 df_6_1 [3, 3, 3, 2] cov_6_1 (by decide)
private lemma ok_st_26 : checkSameTradeTable 6 1 3 3 1 1 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 6 1 3 3 1 1 df_6_1 [3, 2, 2, 0] cov_6_1 (by decide)
private lemma ok_st_27 : checkSameTradeTable 6 1 3 4 1 1 [3, 1, 0, 0] = true :=
  checkSameTradeTable_of_fast 6 1 3 4 1 1 df_6_1 [3, 1, 0, 0] cov_6_1 (by decide)
private lemma ok_st_28 : checkSameTradeTable 6 1 3 5 1 1 [3, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 6 1 3 5 1 1 df_6_1 [3, 0, 0, 0] cov_6_1 (by decide)
private lemma ok_st_29 : checkSameTradeTable 6 2 2 2 1 4 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 6 2 2 2 1 4 df_6_2 [2, 2, 2] cov_6_2 (by decide)
private lemma ok_st_30 : checkSameTradeTable 6 2 2 1 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 6 2 2 1 1 1 df_6_2 [2, 2, 2] cov_6_2 (by decide)
private lemma ok_st_31 : checkSameTradeTable 6 2 2 2 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 6 2 2 2 1 1 df_6_2 [2, 2, 2] cov_6_2 (by decide)
private lemma ok_st_32 : checkSameTradeTable 6 2 2 3 1 1 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 6 2 2 3 1 1 df_6_2 [2, 2, 2] cov_6_2 (by decide)
private lemma ok_st_33 : checkSameTradeTable 6 2 2 4 1 1 [2, 1, 0] = true :=
  checkSameTradeTable_of_fast 6 2 2 4 1 1 df_6_2 [2, 1, 0] cov_6_2 (by decide)
private lemma ok_st_34 : checkSameTradeTable 6 2 2 5 1 1 [2, 0, 0] = true :=
  checkSameTradeTable_of_fast 6 2 2 5 1 1 df_6_2 [2, 0, 0] cov_6_2 (by decide)
private lemma ok_st_35 : checkSameTradeTable 7 1 1 3 1 4 [1, 1] = true :=
  checkSameTradeTable_of_fast 7 1 1 3 1 4 df_7_1 [1, 1] cov_7_1 (by decide)
private lemma ok_st_36 : checkSameTradeTable 7 1 1 2 1 5 [1, 1] = true :=
  checkSameTradeTable_of_fast 7 1 1 2 1 5 df_7_1 [1, 1] cov_7_1 (by decide)
private lemma ok_st_37 : checkSameTradeTable 7 1 4 2 1 5 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 2 1 5 df_7_1 [4, 3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_st_38 : checkSameTradeTable 7 1 2 3 1 4 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 7 1 2 3 1 4 df_7_1 [2, 2, 2] cov_7_1 (by decide)
private lemma ok_st_39 : checkSameTradeTable 7 1 3 2 1 1 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 7 1 3 2 1 1 df_7_1 [3, 3, 2, 1] cov_7_1 (by decide)
private lemma ok_st_40 : checkSameTradeTable 7 1 3 3 1 1 [3, 3, 2, 1] = true :=
  checkSameTradeTable_of_fast 7 1 3 3 1 1 df_7_1 [3, 3, 2, 1] cov_7_1 (by decide)
private lemma ok_st_41 : checkSameTradeTable 7 1 3 4 1 1 [3, 2, 2, 0] = true :=
  checkSameTradeTable_of_fast 7 1 3 4 1 1 df_7_1 [3, 2, 2, 0] cov_7_1 (by decide)
private lemma ok_st_42 : checkSameTradeTable 7 1 3 5 1 1 [3, 1, 0, 0] = true :=
  checkSameTradeTable_of_fast 7 1 3 5 1 1 df_7_1 [3, 1, 0, 0] cov_7_1 (by decide)
private lemma ok_st_43 : checkSameTradeTable 7 1 3 6 1 1 [3, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 7 1 3 6 1 1 df_7_1 [3, 0, 0, 0] cov_7_1 (by decide)
private lemma ok_st_44 : checkSameTradeTable 7 1 4 2 1 1 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 2 1 1 df_7_1 [4, 3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_st_45 : checkSameTradeTable 7 1 4 3 1 1 [4, 3, 2, 1, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 3 1 1 df_7_1 [4, 3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_st_46 : checkSameTradeTable 7 1 4 4 1 1 [4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 4 1 1 df_7_1 [4, 2, 2, 0, 0] cov_7_1 (by decide)
private lemma ok_st_47 : checkSameTradeTable 7 1 4 5 1 1 [4, 1, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 5 1 1 df_7_1 [4, 1, 0, 0, 0] cov_7_1 (by decide)
private lemma ok_st_48 : checkSameTradeTable 7 1 4 6 1 1 [4, 0, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 7 1 4 6 1 1 df_7_1 [4, 0, 0, 0, 0] cov_7_1 (by decide)
private lemma ok_st_49 : checkSameTradeTable 7 2 2 3 1 4 [2, 2, 2] = true :=
  checkSameTradeTable_of_fast 7 2 2 3 1 4 df_7_2 [2, 2, 2] cov_7_2 (by decide)
private lemma ok_op_0 : checkOppTradeTable 6 1 1 2 2 4 false [1, 1] = true :=
  checkOppTradeTable_of_fast 6 1 1 2 2 4 false df_6_1 [1, 1] cov_6_1 (by decide)
private lemma ok_op_1 : checkOppTradeTable 6 1 3 2 2 4 false [3, 3, 2, 1] = true :=
  checkOppTradeTable_of_fast 6 1 3 2 2 4 false df_6_1 [3, 3, 2, 1] cov_6_1 (by decide)
private lemma ok_op_2 : checkOppTradeTable 6 1 1 2 2 4 true [1, 1] = true :=
  checkOppTradeTable_of_fast 6 1 1 2 2 4 true df_6_1 [1, 1] cov_6_1 (by decide)
private lemma ok_op_3 : checkOppTradeTable 6 1 3 2 2 4 true [3, 3, 2, 1] = true :=
  checkOppTradeTable_of_fast 6 1 3 2 2 4 true df_6_1 [3, 3, 2, 1] cov_6_1 (by decide)
private lemma ok_op_4 : checkOppTradeTable 7 1 2 4 2 3 false [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 7 1 2 4 2 3 false df_7_1 [2, 2, 1] cov_7_1 (by decide)
private lemma ok_op_5 : checkOppTradeTable 7 1 3 4 2 3 false [3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 7 1 3 4 2 3 false df_7_1 [3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_op_6 : checkOppTradeTable 7 1 2 4 2 3 true [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 7 1 2 4 2 3 true df_7_1 [2, 2, 1] cov_7_1 (by decide)
private lemma ok_op_7 : checkOppTradeTable 7 1 3 4 2 3 true [3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 7 1 3 4 2 3 true df_7_1 [3, 2, 1, 0] cov_7_1 (by decide)
private lemma ok_op_8 : checkOppTradeTable 7 2 2 4 2 3 false [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 7 2 2 4 2 3 false df_7_2 [2, 2, 1] cov_7_2 (by decide)
private lemma ok_op_9 : checkOppTradeTable 7 2 2 4 2 3 true [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 7 2 2 4 2 3 true df_7_2 [2, 2, 1] cov_7_2 (by decide)
private lemma ok_op_10 : checkOppTradeTable 7 1 3 3 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 7 1 3 3 2 4 false df_7_1 [3, 2, 2, 0] cov_7_1 (by decide)
private lemma ok_op_11 : checkOppTradeTable 7 2 3 3 2 4 false [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 7 2 3 3 2 4 false df_7_2 [3, 2, 2, 0] cov_7_2 (by decide)
private lemma ok_op_12 : checkOppTradeTable 7 1 3 3 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 7 1 3 3 2 4 true df_7_1 [3, 2, 2, 0] cov_7_1 (by decide)
private lemma ok_op_13 : checkOppTradeTable 7 2 3 3 2 4 true [3, 2, 2, 0] = true :=
  checkOppTradeTable_of_fast 7 2 3 3 2 4 true df_7_2 [3, 2, 2, 0] cov_7_2 (by decide)
private lemma ok_op_14 : checkOppTradeTable 7 1 4 3 2 4 false [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 7 1 4 3 2 4 false df_7_1 [4, 2, 2, 0, 0] cov_7_1 (by decide)
private lemma ok_op_15 : checkOppTradeTable 7 2 1 3 2 4 false [1, 1] = true :=
  checkOppTradeTable_of_fast 7 2 1 3 2 4 false df_7_2 [1, 1] cov_7_2 (by decide)
private lemma ok_op_16 : checkOppTradeTable 7 1 4 3 2 4 true [4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 7 1 4 3 2 4 true df_7_1 [4, 2, 2, 0, 0] cov_7_1 (by decide)
private lemma ok_op_17 : checkOppTradeTable 7 2 1 3 2 4 true [1, 1] = true :=
  checkOppTradeTable_of_fast 7 2 1 3 2 4 true df_7_2 [1, 1] cov_7_2 (by decide)
private lemma ok_op_18 : checkOppTradeTable 5 1 2 2 2 3 false [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 5 1 2 2 2 3 false df_5_1 [2, 2, 1] cov_5_1 (by decide)
private lemma ok_op_19 : checkOppTradeTable 5 1 2 2 2 3 true [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 5 1 2 2 2 3 true df_5_1 [2, 2, 1] cov_5_1 (by decide)
private lemma ok_op_20 : checkOppTradeTable 5 2 2 2 2 3 false [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 5 2 2 2 2 3 false df_5_2 [2, 2, 1] cov_5_2 (by decide)
private lemma ok_op_21 : checkOppTradeTable 5 2 2 2 2 3 true [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 5 2 2 2 2 3 true df_5_2 [2, 2, 1] cov_5_2 (by decide)
private lemma ok_op_22 : checkOppTradeTable 6 1 2 3 2 3 false [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 6 1 2 3 2 3 false df_6_1 [2, 2, 1] cov_6_1 (by decide)
private lemma ok_op_23 : checkOppTradeTable 6 1 2 3 2 3 true [2, 2, 1] = true :=
  checkOppTradeTable_of_fast 6 1 2 3 2 3 true df_6_1 [2, 2, 1] cov_6_1 (by decide)
private lemma ok_op_24 : checkOppTradeTable 6 1 2 2 2 4 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 6 1 2 2 2 4 false df_6_1 [2, 2, 2] cov_6_1 (by decide)
private lemma ok_op_25 : checkOppTradeTable 6 1 2 2 2 4 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 6 1 2 2 2 4 true df_6_1 [2, 2, 2] cov_6_1 (by decide)
private lemma ok_op_26 : checkOppTradeTable 6 1 3 3 2 3 false [3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 6 1 3 3 2 3 false df_6_1 [3, 2, 1, 0] cov_6_1 (by decide)
private lemma ok_op_27 : checkOppTradeTable 6 1 3 3 2 3 true [3, 2, 1, 0] = true :=
  checkOppTradeTable_of_fast 6 1 3 3 2 3 true df_6_1 [3, 2, 1, 0] cov_6_1 (by decide)
private lemma ok_op_28 : checkOppTradeTable 6 2 2 2 2 4 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 6 2 2 2 2 4 false df_6_2 [2, 2, 2] cov_6_2 (by decide)
private lemma ok_op_29 : checkOppTradeTable 6 2 2 2 2 4 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 6 2 2 2 2 4 true df_6_2 [2, 2, 2] cov_6_2 (by decide)
private lemma ok_op_30 : checkOppTradeTable 7 1 1 3 2 4 false [1, 1] = true :=
  checkOppTradeTable_of_fast 7 1 1 3 2 4 false df_7_1 [1, 1] cov_7_1 (by decide)
private lemma ok_op_31 : checkOppTradeTable 7 1 1 3 2 4 true [1, 1] = true :=
  checkOppTradeTable_of_fast 7 1 1 3 2 4 true df_7_1 [1, 1] cov_7_1 (by decide)
private lemma ok_op_32 : checkOppTradeTable 7 1 1 2 2 5 false [1, 1] = true :=
  checkOppTradeTable_of_fast 7 1 1 2 2 5 false df_7_1 [1, 1] cov_7_1 (by decide)
private lemma ok_op_33 : checkOppTradeTable 7 1 4 2 2 5 false [4, 4, 4, 3, 2] = true :=
  checkOppTradeTable_of_fast 7 1 4 2 2 5 false df_7_1 [4, 4, 4, 3, 2] cov_7_1 (by decide)
private lemma ok_op_34 : checkOppTradeTable 7 1 1 2 2 5 true [1, 1] = true :=
  checkOppTradeTable_of_fast 7 1 1 2 2 5 true df_7_1 [1, 1] cov_7_1 (by decide)
private lemma ok_op_35 : checkOppTradeTable 7 1 4 2 2 5 true [4, 4, 4, 2, 2] = true :=
  checkOppTradeTable_of_fast 7 1 4 2 2 5 true df_7_1 [4, 4, 4, 2, 2] cov_7_1 (by decide)
private lemma ok_op_36 : checkOppTradeTable 7 1 2 3 2 4 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 7 1 2 3 2 4 false df_7_1 [2, 2, 2] cov_7_1 (by decide)
private lemma ok_op_37 : checkOppTradeTable 7 1 2 3 2 4 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 7 1 2 3 2 4 true df_7_1 [2, 2, 2] cov_7_1 (by decide)
private lemma ok_op_38 : checkOppTradeTable 7 2 2 3 2 4 false [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 7 2 2 3 2 4 false df_7_2 [2, 2, 2] cov_7_2 (by decide)
private lemma ok_op_39 : checkOppTradeTable 7 2 2 3 2 4 true [2, 2, 2] = true :=
  checkOppTradeTable_of_fast 7 2 2 3 2 4 true df_7_2 [2, 2, 2] cov_7_2 (by decide)
private def ws_0 : List ℕ := [3, 25, 27, 38, 39, 60, 62, 63]
private lemma cov_ws_0 : checkWsetCover (6 + 1) 6 2 2 df_6_1 ws_0 = true := by decide
private def ws_1 : List ℕ := [27, 62, 63]
private lemma cov_ws_1 : checkWsetCover (6 + 1) 6 3 3 df_6_1 ws_1 = true := by decide
private def ws_2 : List ℕ := [27, 38, 62, 63]
private lemma cov_ws_2 : checkWsetCover (6 + 1) 6 3 2 df_6_1 ws_2 = true := by decide
private def ws_3 : List ℕ := [27, 38, 62, 63]
private lemma cov_ws_3 : checkWsetCover (6 + 1) 6 2 3 df_6_1 ws_3 = true := by decide
private def ws_4 : List ℕ := [3, 17, 18, 41, 42, 56, 59, 68, 70, 71, 86, 108, 109, 110, 111, 124, 126]
private lemma cov_ws_4 : checkWsetCover (7 + 1) 7 2 2 df_7_1 ws_4 = true := by decide
private def ws_5 : List ℕ := [59, 110, 111, 126, 127]
private lemma cov_ws_5 : checkWsetCover (7 + 1) 7 3 3 df_7_1 ws_5 = true := by decide
private def ws_6 : List ℕ := [59, 110, 127]
private lemma cov_ws_6 : checkWsetCover (7 + 1) 7 4 4 df_7_1 ws_6 = true := by decide
private def ws_7 : List ℕ := [59, 110, 111, 126, 127]
private lemma cov_ws_7 : checkWsetCover (7 + 1) 7 3 2 df_7_1 ws_7 = true := by decide
private def ws_8 : List ℕ := [59, 110, 111, 126, 127]
private lemma cov_ws_8 : checkWsetCover (7 + 1) 7 2 3 df_7_1 ws_8 = true := by decide
private def ws_9 : List ℕ := [59, 110, 127]
private lemma cov_ws_9 : checkWsetCover (7 + 1) 7 4 3 df_7_1 ws_9 = true := by decide
private def ws_10 : List ℕ := [59, 110, 127]
private lemma cov_ws_10 : checkWsetCover (7 + 1) 7 3 4 df_7_1 ws_10 = true := by decide
private def ws_11 : List ℕ := [59, 110, 127]
private lemma cov_ws_11 : checkWsetCover (7 + 1) 7 4 2 df_7_1 ws_11 = true := by decide
private def ws_12 : List ℕ := [59, 110, 127]
private lemma cov_ws_12 : checkWsetCover (7 + 1) 7 2 4 df_7_1 ws_12 = true := by decide
private def ws_13 : List ℕ := [3, 7, 49, 51, 76, 78, 120, 122, 123, 124, 126]
private lemma cov_ws_13 : checkWsetCover (7 + 2) 7 2 2 df_7_2 ws_13 = true := by decide
private def ws_14 : List ℕ := [51, 78, 123, 126, 127]
private lemma cov_ws_14 : checkWsetCover (7 + 2) 7 3 3 df_7_2 ws_14 = true := by decide
private def ws_15 : List ℕ := [51, 76, 78, 123, 126, 127]
private lemma cov_ws_15 : checkWsetCover (7 + 2) 7 3 2 df_7_2 ws_15 = true := by decide
private def ws_16 : List ℕ := [51, 76, 78, 123, 126, 127]
private lemma cov_ws_16 : checkWsetCover (7 + 2) 7 2 3 df_7_2 ws_16 = true := by decide
private lemma ok_kp_0 : exactKneserFullForb 6 1 1 2 2 3 3 = true :=
  exactKneserFullForb_of_wsets 6 1 1 2 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_0 ws_1 cov_6_1 cov_6_1 cov_ws_0 cov_ws_1 (by decide)
private lemma ok_kp_1 : exactKneserFullForb 6 1 1 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 6 1 1 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_1 ws_1 cov_6_1 cov_6_1 cov_ws_1 cov_ws_1 (by decide)
private lemma ok_kp_2 : exactKneserFullForb 6 1 1 3 2 3 3 = true :=
  exactKneserFullForb_of_wsets 6 1 1 3 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_2 ws_1 cov_6_1 cov_6_1 cov_ws_2 cov_ws_1 (by decide)
private lemma ok_kp_3 : exactKneserFullForb 6 1 1 3 3 3 2 = true :=
  exactKneserFullForb_of_wsets 6 1 1 3 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_1 ws_2 cov_6_1 cov_6_1 cov_ws_1 cov_ws_2 (by decide)
private lemma ok_kp_4 : exactKneserFullForb 6 1 1 2 3 3 3 = true :=
  exactKneserFullForb_of_wsets 6 1 1 2 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_3 ws_1 cov_6_1 cov_6_1 cov_ws_3 cov_ws_1 (by decide)
private lemma ok_kp_5 : exactKneserFullForb 6 1 1 2 3 3 2 = true :=
  exactKneserFullForb_of_wsets 6 1 1 2 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_3 ws_2 cov_6_1 cov_6_1 cov_ws_3 cov_ws_2 (by decide)
private lemma ok_kp_6 : exactKneserFullForb 6 1 1 3 3 2 3 = true :=
  exactKneserFullForb_of_wsets 6 1 1 3 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_1 ws_3 cov_6_1 cov_6_1 cov_ws_1 cov_ws_3 (by decide)
private lemma ok_kp_7 : exactKneserFullForb 6 1 1 3 2 2 3 = true :=
  exactKneserFullForb_of_wsets 6 1 1 3 2 2 3 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_2 ws_3 cov_6_1 cov_6_1 cov_ws_2 cov_ws_3 (by decide)
private lemma ok_kp_8 : exactKneserFullForb 6 1 1 3 3 2 2 = true :=
  exactKneserFullForb_of_wsets 6 1 1 3 3 2 2 (by omega) (by omega) (by omega) (by omega)
    df_6_1 df_6_1 ws_1 ws_0 cov_6_1 cov_6_1 cov_ws_1 cov_ws_0 (by decide)
private lemma ok_kp_9 : exactKneserFullForb 7 1 1 2 2 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_4 ws_5 cov_7_1 cov_7_1 cov_ws_4 cov_ws_5 (by decide)
private lemma ok_kp_10 : exactKneserFullForb 7 1 1 2 2 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_4 ws_6 cov_7_1 cov_7_1 cov_ws_4 cov_ws_6 (by decide)
private lemma ok_kp_11 : exactKneserFullForb 7 1 1 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_5 cov_7_1 cov_7_1 cov_ws_5 cov_ws_5 (by decide)
private lemma ok_kp_12 : exactKneserFullForb 7 1 1 3 2 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 2 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_7 ws_5 cov_7_1 cov_7_1 cov_ws_7 cov_ws_5 (by decide)
private lemma ok_kp_13 : exactKneserFullForb 7 1 1 3 3 3 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_7 cov_7_1 cov_7_1 cov_ws_5 cov_ws_7 (by decide)
private lemma ok_kp_14 : exactKneserFullForb 7 1 1 2 3 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_8 ws_5 cov_7_1 cov_7_1 cov_ws_8 cov_ws_5 (by decide)
private lemma ok_kp_15 : exactKneserFullForb 7 1 1 2 3 3 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 3 3 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_8 ws_7 cov_7_1 cov_7_1 cov_ws_8 cov_ws_7 (by decide)
private lemma ok_kp_16 : exactKneserFullForb 7 1 1 3 3 2 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_8 cov_7_1 cov_7_1 cov_ws_5 cov_ws_8 (by decide)
private lemma ok_kp_17 : exactKneserFullForb 7 1 1 3 2 2 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 2 2 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_7 ws_8 cov_7_1 cov_7_1 cov_ws_7 cov_ws_8 (by decide)
private lemma ok_kp_18 : exactKneserFullForb 7 1 1 3 3 2 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 2 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_4 cov_7_1 cov_7_1 cov_ws_5 cov_ws_4 (by decide)
private lemma ok_kp_19 : exactKneserFullForb 7 1 1 3 3 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_6 cov_7_1 cov_7_1 cov_ws_5 cov_ws_6 (by decide)
private lemma ok_kp_20 : exactKneserFullForb 7 1 1 3 2 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_7 ws_6 cov_7_1 cov_7_1 cov_ws_7 cov_ws_6 (by decide)
private lemma ok_kp_21 : exactKneserFullForb 7 1 1 3 3 4 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_9 cov_7_1 cov_7_1 cov_ws_5 cov_ws_9 (by decide)
private lemma ok_kp_22 : exactKneserFullForb 7 1 1 2 3 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_8 ws_6 cov_7_1 cov_7_1 cov_ws_8 cov_ws_6 (by decide)
private lemma ok_kp_23 : exactKneserFullForb 7 1 1 2 3 4 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_8 ws_9 cov_7_1 cov_7_1 cov_ws_8 cov_ws_9 (by decide)
private lemma ok_kp_24 : exactKneserFullForb 7 1 1 3 3 3 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_5 ws_10 cov_7_1 cov_7_1 cov_ws_5 cov_ws_10 (by decide)
private lemma ok_kp_25 : exactKneserFullForb 7 1 1 3 2 3 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_7 ws_10 cov_7_1 cov_7_1 cov_ws_7 cov_ws_10 (by decide)
private lemma ok_kp_26 : exactKneserFullForb 7 1 1 4 4 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_6 cov_7_1 cov_7_1 cov_ws_6 cov_ws_6 (by decide)
private lemma ok_kp_27 : exactKneserFullForb 7 1 1 4 3 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 3 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_9 ws_6 cov_7_1 cov_7_1 cov_ws_9 cov_ws_6 (by decide)
private lemma ok_kp_28 : exactKneserFullForb 7 1 1 4 4 4 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_9 cov_7_1 cov_7_1 cov_ws_6 cov_ws_9 (by decide)
private lemma ok_kp_29 : exactKneserFullForb 7 1 1 4 2 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 2 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_11 ws_6 cov_7_1 cov_7_1 cov_ws_11 cov_ws_6 (by decide)
private lemma ok_kp_30 : exactKneserFullForb 7 1 1 4 3 4 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 3 4 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_9 ws_9 cov_7_1 cov_7_1 cov_ws_9 cov_ws_9 (by decide)
private lemma ok_kp_31 : exactKneserFullForb 7 1 1 4 4 4 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_11 cov_7_1 cov_7_1 cov_ws_6 cov_ws_11 (by decide)
private lemma ok_kp_32 : exactKneserFullForb 7 1 1 3 4 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_10 ws_6 cov_7_1 cov_7_1 cov_ws_10 cov_ws_6 (by decide)
private lemma ok_kp_33 : exactKneserFullForb 7 1 1 3 4 4 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_10 ws_9 cov_7_1 cov_7_1 cov_ws_10 cov_ws_9 (by decide)
private lemma ok_kp_34 : exactKneserFullForb 7 1 1 3 4 4 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_10 ws_11 cov_7_1 cov_7_1 cov_ws_10 cov_ws_11 (by decide)
private lemma ok_kp_35 : exactKneserFullForb 7 1 1 4 4 3 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_10 cov_7_1 cov_7_1 cov_ws_6 cov_ws_10 (by decide)
private lemma ok_kp_36 : exactKneserFullForb 7 1 1 4 3 3 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 3 3 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_9 ws_10 cov_7_1 cov_7_1 cov_ws_9 cov_ws_10 (by decide)
private lemma ok_kp_37 : exactKneserFullForb 7 1 1 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_5 cov_7_1 cov_7_1 cov_ws_6 cov_ws_5 (by decide)
private lemma ok_kp_38 : exactKneserFullForb 7 1 1 4 2 3 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 2 3 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_11 ws_10 cov_7_1 cov_7_1 cov_ws_11 cov_ws_10 (by decide)
private lemma ok_kp_39 : exactKneserFullForb 7 1 1 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_9 ws_5 cov_7_1 cov_7_1 cov_ws_9 cov_ws_5 (by decide)
private lemma ok_kp_40 : exactKneserFullForb 7 1 1 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_7 cov_7_1 cov_7_1 cov_ws_6 cov_ws_7 (by decide)
private lemma ok_kp_41 : exactKneserFullForb 7 1 1 2 4 4 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 4 4 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_12 ws_6 cov_7_1 cov_7_1 cov_ws_12 cov_ws_6 (by decide)
private lemma ok_kp_42 : exactKneserFullForb 7 1 1 2 4 4 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 4 4 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_12 ws_9 cov_7_1 cov_7_1 cov_ws_12 cov_ws_9 (by decide)
private lemma ok_kp_43 : exactKneserFullForb 7 1 1 2 4 4 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 2 4 4 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_12 ws_11 cov_7_1 cov_7_1 cov_ws_12 cov_ws_11 (by decide)
private lemma ok_kp_44 : exactKneserFullForb 7 1 1 3 4 3 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 4 3 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_10 ws_10 cov_7_1 cov_7_1 cov_ws_10 cov_ws_10 (by decide)
private lemma ok_kp_45 : exactKneserFullForb 7 1 1 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_10 ws_5 cov_7_1 cov_7_1 cov_ws_10 cov_ws_5 (by decide)
private lemma ok_kp_46 : exactKneserFullForb 7 1 1 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_10 ws_7 cov_7_1 cov_7_1 cov_ws_10 cov_ws_7 (by decide)
private lemma ok_kp_47 : exactKneserFullForb 7 1 1 4 4 2 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 2 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_12 cov_7_1 cov_7_1 cov_ws_6 cov_ws_12 (by decide)
private lemma ok_kp_48 : exactKneserFullForb 7 1 1 4 3 2 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 3 2 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_9 ws_12 cov_7_1 cov_7_1 cov_ws_9 cov_ws_12 (by decide)
private lemma ok_kp_49 : exactKneserFullForb 7 1 1 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_8 cov_7_1 cov_7_1 cov_ws_6 cov_ws_8 (by decide)
private lemma ok_kp_50 : exactKneserFullForb 7 1 1 4 2 2 4 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 2 2 4 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_11 ws_12 cov_7_1 cov_7_1 cov_ws_11 cov_ws_12 (by decide)
private lemma ok_kp_51 : exactKneserFullForb 7 1 1 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_9 ws_8 cov_7_1 cov_7_1 cov_ws_9 cov_ws_8 (by decide)
private lemma ok_kp_52 : exactKneserFullForb 7 1 1 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 7 1 1 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_1 ws_6 ws_4 cov_7_1 cov_7_1 cov_ws_6 cov_ws_4 (by decide)
private lemma ok_kp_53 : exactKneserFullForb 7 1 2 3 3 2 2 = true :=
  exactKneserFullForb_of_wsets 7 1 2 3 3 2 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_5 ws_13 cov_7_1 cov_7_2 cov_ws_5 cov_ws_13 (by decide)
private lemma ok_kp_54 : exactKneserFullForb 7 1 2 3 3 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 2 3 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_5 ws_14 cov_7_1 cov_7_2 cov_ws_5 cov_ws_14 (by decide)
private lemma ok_kp_55 : exactKneserFullForb 7 1 2 4 4 2 2 = true :=
  exactKneserFullForb_of_wsets 7 1 2 4 4 2 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_6 ws_13 cov_7_1 cov_7_2 cov_ws_6 cov_ws_13 (by decide)
private lemma ok_kp_56 : exactKneserFullForb 7 1 2 4 4 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 2 4 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_6 ws_14 cov_7_1 cov_7_2 cov_ws_6 cov_ws_14 (by decide)
private lemma ok_kp_57 : exactKneserFullForb 7 1 2 4 3 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 2 4 3 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_9 ws_14 cov_7_1 cov_7_2 cov_ws_9 cov_ws_14 (by decide)
private lemma ok_kp_58 : exactKneserFullForb 7 1 2 4 4 3 2 = true :=
  exactKneserFullForb_of_wsets 7 1 2 4 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_6 ws_15 cov_7_1 cov_7_2 cov_ws_6 cov_ws_15 (by decide)
private lemma ok_kp_59 : exactKneserFullForb 7 1 2 3 4 3 3 = true :=
  exactKneserFullForb_of_wsets 7 1 2 3 4 3 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_10 ws_14 cov_7_1 cov_7_2 cov_ws_10 cov_ws_14 (by decide)
private lemma ok_kp_60 : exactKneserFullForb 7 1 2 3 4 3 2 = true :=
  exactKneserFullForb_of_wsets 7 1 2 3 4 3 2 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_10 ws_15 cov_7_1 cov_7_2 cov_ws_10 cov_ws_15 (by decide)
private lemma ok_kp_61 : exactKneserFullForb 7 1 2 4 4 2 3 = true :=
  exactKneserFullForb_of_wsets 7 1 2 4 4 2 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_6 ws_16 cov_7_1 cov_7_2 cov_ws_6 cov_ws_16 (by decide)
private lemma ok_kp_62 : exactKneserFullForb 7 1 2 4 3 2 3 = true :=
  exactKneserFullForb_of_wsets 7 1 2 4 3 2 3 (by omega) (by omega) (by omega) (by omega)
    df_7_1 df_7_2 ws_9 ws_16 cov_7_1 cov_7_2 cov_ws_9 cov_ws_16 (by decide)
private lemma ok_kn_0 : checkKneserCliques 5 1 1 2 2 4 [] = true :=
  checkKneserCliques_of_pairs 5 1 1 2 2 4 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_1 : checkKneserCliques 5 1 2 2 2 4 [] = true :=
  checkKneserCliques_of_pairs 5 1 2 2 2 4 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_2 : checkKneserCliques 6 1 1 1 3 4 [] = true :=
  checkKneserCliques_of_pairs 6 1 1 1 3 4 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_3 : checkKneserCliques 6 1 1 2 2 4 [] = true :=
  checkKneserCliques_of_pairs 6 1 1 2 2 4 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_4 : checkKneserCliques 6 1 1 2 3 4 [[(2, 3)]] = true := by
  refine checkKneserCliques_of_pairs 6 1 1 2 3 4 [[(2, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_0
private lemma ok_kn_5 : checkKneserCliques 6 1 1 3 3 4 [[(3, 3), (2, 3), (3, 2)]] = true := by
  refine checkKneserCliques_of_pairs 6 1 1 3 3 4 [[(3, 3), (2, 3), (3, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_1
  · exact ok_kp_2
  · exact ok_kp_3
  · exact ok_kp_4
  · exact ok_kp_0
  · exact ok_kp_5
  · exact ok_kp_6
  · exact ok_kp_7
  · exact ok_kp_8
private lemma ok_kn_6 : checkKneserCliques 6 1 2 3 2 5 [] = true :=
  checkKneserCliques_of_pairs 6 1 2 3 2 5 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_7 : checkKneserCliques 7 1 1 1 4 5 [] = true :=
  checkKneserCliques_of_pairs 7 1 1 1 4 5 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_8 : checkKneserCliques 7 1 1 2 3 4 [[(2, 3)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 1 2 3 4 [[(2, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_9
private lemma ok_kn_9 : checkKneserCliques 7 1 1 2 4 5 [[(2, 4)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 1 2 4 5 [[(2, 4)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_10
private lemma ok_kn_10 : checkKneserCliques 7 1 1 3 3 4 [[(3, 3), (2, 3), (3, 2)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 1 3 3 4 [[(3, 3), (2, 3), (3, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_11
  · exact ok_kp_12
  · exact ok_kp_13
  · exact ok_kp_14
  · exact ok_kp_9
  · exact ok_kp_15
  · exact ok_kp_16
  · exact ok_kp_17
  · exact ok_kp_18
private lemma ok_kn_11 : checkKneserCliques 7 1 1 3 4 5 [[(3, 4), (2, 4), (3, 3)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 1 3 4 5 [[(3, 4), (2, 4), (3, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_19
  · exact ok_kp_20
  · exact ok_kp_21
  · exact ok_kp_22
  · exact ok_kp_10
  · exact ok_kp_23
  · exact ok_kp_24
  · exact ok_kp_25
  · exact ok_kp_11
private lemma ok_kn_12 : checkKneserCliques 7 1 1 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 1 4 4 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_kp_26
  · exact ok_kp_27
  · exact ok_kp_28
  · exact ok_kp_29
  · exact ok_kp_30
  · exact ok_kp_31
  · exact ok_kp_32
  · exact ok_kp_19
  · exact ok_kp_33
  · exact ok_kp_20
  · exact ok_kp_21
  · exact ok_kp_34
  · exact ok_kp_35
  · exact ok_kp_36
  · exact ok_kp_37
  · exact ok_kp_38
  · exact ok_kp_39
  · exact ok_kp_40
  · exact ok_kp_41
  · exact ok_kp_22
  · exact ok_kp_42
  · exact ok_kp_10
  · exact ok_kp_23
  · exact ok_kp_43
  · exact ok_kp_44
  · exact ok_kp_24
  · exact ok_kp_45
  · exact ok_kp_25
  · exact ok_kp_11
  · exact ok_kp_46
  · exact ok_kp_47
  · exact ok_kp_48
  · exact ok_kp_49
  · exact ok_kp_50
  · exact ok_kp_51
  · exact ok_kp_52
private lemma ok_kn_13 : checkKneserCliques 7 1 2 3 2 4 [[(3, 2)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 2 3 2 4 [[(3, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_53
private lemma ok_kn_14 : checkKneserCliques 7 1 2 3 3 5 [[(3, 3)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 2 3 3 5 [[(3, 3)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_54
private lemma ok_kn_15 : checkKneserCliques 7 1 2 4 1 5 [] = true :=
  checkKneserCliques_of_pairs 7 1 2 4 1 5 [] (by decide) (fun _ h => by cases h)
private lemma ok_kn_16 : checkKneserCliques 7 1 2 4 2 5 [[(4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 2 4 2 5 [[(4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  subst hp; subst hq; exact ok_kp_55
private lemma ok_kn_17 : checkKneserCliques 7 1 2 4 3 5 [[(4, 3), (3, 3), (4, 2)]] = true := by
  refine checkKneserCliques_of_pairs 7 1 2 4 3 5 [[(4, 3), (3, 3), (4, 2)]] (by decide) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact ok_kp_56
  · exact ok_kp_57
  · exact ok_kp_58
  · exact ok_kp_59
  · exact ok_kp_54
  · exact ok_kp_60
  · exact ok_kp_61
  · exact ok_kp_62
  · exact ok_kp_55
private def listMin (a b : List ℕ) : List ℕ :=
  (List.range (max a.length b.length)).map fun i => min (a.getD i 0) (b.getD i 0)
private lemma listMin_getD (a b : List ℕ) (i : ℕ) (hi : i < a.length) (hi2 : i < b.length) :
    (listMin a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
  unfold listMin
  have hlt : i < max a.length b.length := lt_of_lt_of_le hi (le_max_left _ _)
  simp [List.getD, List.getElem?_map, hlt]
private def b2Pig1Val (W aK bK delta thr : ℕ) (oj : List ℕ) : ℕ :=
  (List.range (W + 1)).foldl (fun acc a =>
    let capY := min W (oj.getD a 0)
    (List.range (W + 1)).foldl (fun acc2 y =>
      let capA := min W (oj.getD y 0)
      let limA := bK / delta
      let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
        let k2 := min (aK - delta) (limA - k1)
        max mA (k1 * min a capA + (delta - k1) * min (min a capA) (thr - 1) +
                k2 * a + (aK - delta - k2) * min a (thr - 1))) 0
      let limY := aK / delta
      let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
        let k2 := min (bK - delta) (limY - k1)
        max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
                k2 * y + (bK - delta - k2) * min y (thr - 1))) 0
      max acc2 (sA + sY)) acc) 0
private lemma b2_pig_side_bound {V : Type*} [DecidableEq V]
    {S : Finset V} {w : V → ℕ} {N : Finset V}
    {W aK bK delta thr a capA : ℕ}
    (hSc : S.card = aK) (hNsub : N ⊆ S) (hNdel : delta ≤ N.card)
    (hwa : ∀ v ∈ S, w v ≤ a) (haW : a ≤ W)
    (hwN : ∀ v ∈ N, w v ≤ capA)
    (hpig : (S.filter fun v => thr ≤ w v).card ≤ bK / delta)
    (hthr1 : 1 ≤ thr) :
    ∃ k1 ≤ min delta (bK / delta),
      let k2 := min (aK - delta) (bK / delta - k1)
      (∑ v ∈ S, w v) ≤ k1 * min a capA + (delta - k1) * min (min a capA) (thr - 1) +
        k2 * a + (aK - delta - k2) * min a (thr - 1) := by
  obtain ⟨N0, hN0sub, hN0c⟩ := Finset.exists_subset_card_eq hNdel
  have hN0S : N0 ⊆ S := hN0sub.trans hNsub
  let Hi := S.filter fun v => thr ≤ w v
  let N0_hi := N0.filter fun v => thr ≤ w v
  let N0_lo := N0.filter fun v => ¬ (thr ≤ w v)
  let R0 := S \ N0
  let R0_hi := R0.filter fun v => thr ≤ w v
  let R0_lo := R0.filter fun v => ¬ (thr ≤ w v)
  have hdisj_NR : Disjoint N0_hi R0_hi := Finset.disjoint_left.mpr fun v h1 h2 => by
    rw [Finset.mem_filter] at h1 h2; exact (Finset.mem_sdiff.mp h2.1).2 h1.1
  have hsub_Hi : N0_hi ∪ R0_hi ⊆ Hi := fun v hv => by
    rw [Finset.mem_union] at hv; rw [Finset.mem_filter]
    rcases hv with h | h
    · rw [Finset.mem_filter] at h; exact ⟨hN0S h.1, h.2⟩
    · rw [Finset.mem_filter] at h; exact ⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩
  have hcard_hi : N0_hi.card + R0_hi.card ≤ bK / delta :=
    ((Finset.card_union_of_disjoint hdisj_NR).symm.trans_le (Finset.card_le_card hsub_Hi)).trans hpig
  have hk1_le : N0_hi.card ≤ min delta (bK / delta) :=
    le_min ((Finset.card_filter_le _ _).trans_eq hN0c) (by omega)
  have hR0c : R0.card = aK - delta := by rw [Finset.card_sdiff_of_subset hN0S, hSc, hN0c]
  have hN0_sp : N0_hi.card + N0_lo.card = delta := by
    rw [Finset.card_filter_add_card_filter_not, hN0c]
  have hR0_sp : R0_hi.card + R0_lo.card = aK - delta := by
    rw [Finset.card_filter_add_card_filter_not, hR0c]
  have hsumN0 : (∑ v ∈ N0, w v) ≤ N0_hi.card * min a capA + (delta - N0_hi.card) * min (min a capA) (thr - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not N0 (fun v => thr ≤ w v)]
    have h1 : (∑ v ∈ N0_hi, w v) ≤ N0_hi.card * min a capA := by
      calc (∑ v ∈ N0_hi, w v) ≤ ∑ _ ∈ N0_hi, min a capA := Finset.sum_le_sum fun v hv => by
            have hv0 := (Finset.mem_filter.mp hv).1
            exact le_min (hwa v (hN0S hv0)) (hwN v (hN0sub hv0))
        _ = N0_hi.card * min a capA := by simp
    have h2 : (∑ v ∈ N0_lo, w v) ≤ N0_lo.card * min (min a capA) (thr - 1) := by
      calc (∑ v ∈ N0_lo, w v) ≤ ∑ _ ∈ N0_lo, min (min a capA) (thr - 1) := Finset.sum_le_sum fun v hv => by
            have hv' := Finset.mem_filter.mp hv
            exact le_min (le_min (hwa v (hN0S hv'.1)) (hwN v (hN0sub hv'.1))) (by omega)
        _ = N0_lo.card * min (min a capA) (thr - 1) := by simp
    have : N0_lo.card = delta - N0_hi.card := by omega
    rw [this] at h2; dsimp only [N0_hi, N0_lo] at h1 h2 ⊢; omega
  have hsumR0 : (∑ v ∈ R0, w v) ≤ min (aK - delta) (bK / delta - N0_hi.card) * a +
      (aK - delta - min (aK - delta) (bK / delta - N0_hi.card)) * min a (thr - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not R0 (fun v => thr ≤ w v)]
    have h1 : (∑ v ∈ R0_hi, w v) ≤ R0_hi.card * a := by
      calc (∑ v ∈ R0_hi, w v) ≤ ∑ _ ∈ R0_hi, a := Finset.sum_le_sum fun v hv => hwa v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
        _ = R0_hi.card * a := by simp
    have h2 : (∑ v ∈ R0_lo, w v) ≤ R0_lo.card * min a (thr - 1) := by
      calc (∑ v ∈ R0_lo, w v) ≤ ∑ _ ∈ R0_lo, min a (thr - 1) := Finset.sum_le_sum fun v hv => by
            have hv' := Finset.mem_filter.mp hv
            exact le_min (hwa v (Finset.mem_sdiff.mp hv'.1).1) (by omega)
        _ = R0_lo.card * min a (thr - 1) := by simp
    have hr_le : R0_hi.card ≤ min (aK - delta) (bK / delta - N0_hi.card) :=
      le_min (by omega) (by omega)
    have hstep : R0_hi.card * a + R0_lo.card * min a (thr - 1) ≤
        min (aK - delta) (bK / delta - N0_hi.card) * a +
        (aK - delta - min (aK - delta) (bK / delta - N0_hi.card)) * min a (thr - 1) := by
      have hmn : min a (thr - 1) ≤ a := min_le_left _ _
      have hmle : min (aK - delta) (bK / delta - N0_hi.card) ≤ aK - delta := min_le_left _ _
      zify [hmn, hmle]
      have hR0_z : (R0_hi.card : ℤ) + R0_lo.card = (aK - delta : ℕ) := by exact_mod_cast hR0_sp
      have hrl_z : (R0_hi.card : ℤ) ≤ (min (aK - delta) (bK / delta - N0_hi.card) : ℕ) := by exact_mod_cast hr_le
      nlinarith
    dsimp only [R0_hi, R0_lo] at h1 h2 hstep ⊢; omega
  refine ⟨N0_hi.card, hk1_le, ?_⟩
  have hsplit : (∑ v ∈ S, w v) = (∑ v ∈ N0, w v) + (∑ v ∈ R0, w v) := by
    rw [← Finset.sum_sdiff hN0S, add_comm]
  omega
private lemma pig_disjoint_card {aR bR delta thr : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hno2p : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
      (∃ z ∈ K, R.Adj x z ∧ R.Adj y z) → thr ≤ w x → ¬ (thr ≤ w y))
    (sideL : Bool) :
    ((K.filter fun v => v.isLeft == sideL).filter fun v => thr ≤ w v).card * delta ≤
      (K.filter fun v => v.isLeft == !sideL).card := by
  let S := (K.filter fun v => v.isLeft == sideL).filter fun v => thr ≤ w v
  let T := K.filter fun v => v.isLeft == !sideL
  have hdisj : (S : Set _).PairwiseDisjoint (fun x => K.filter (R.Adj x)) := by
    intro x hx y hy hxy
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hzx hzy
    rw [Finset.mem_filter] at hzx hzy
    have hx' := Finset.mem_filter.mp hx; have hx1 := Finset.mem_filter.mp hx'.1
    have hy' := Finset.mem_filter.mp hy; have hy1 := Finset.mem_filter.mp hy'.1
    have hsame : x.isLeft = y.isLeft := by
      have h1 := beq_iff_eq.mp hx1.2; have h2 := beq_iff_eq.mp hy1.2; rw [h1, h2]
    exact hno2p x hx1.1 y hy1.1 hxy hsame ⟨z, hzx.1, hzx.2, hzy.2⟩ hx'.2 hy'.2
  have hsub : S.biUnion (fun x => K.filter (R.Adj x)) ⊆ T := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    rw [Finset.mem_filter] at hxz
    have hx1 := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    have hxL := beq_iff_eq.mp hx1.2
    rw [Finset.mem_filter]
    refine ⟨hxz.1, beq_iff_eq.mpr ?_⟩
    rcases hRb x z hxz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : sideL = true := by rw [← hxL, h1]
      subst this; cases z <;> simp at h2 ⊢
    · have : sideL = false := by cases x <;> simp at h1 hxL; exact hxL
      subst this; simp [h2]
  calc S.card * delta = ∑ _ ∈ S, delta := by simp
    _ ≤ ∑ x ∈ S, (K.filter (R.Adj x)).card := Finset.sum_le_sum fun x hx => hKdeg x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    _ = (S.biUnion (fun x => K.filter (R.Adj x))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub
private lemma b2_pig_bound_1 {aR bR W delta thr : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ W) (hdel1 : 1 ≤ delta) (hthr1 : 1 ≤ thr)
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hKA_ne : (K.filter (·.isLeft)).Nonempty) (hKY_ne : (K.filter (·.isRight)).Nonempty)
    (oj : List ℕ)
    (hoj : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w y ≤ oj.getD (w x) 0)
    (hpigA : ((K.filter (·.isLeft)).filter fun v => thr ≤ w v).card ≤ (K.filter (·.isRight)).card / delta)
    (hpigY : ((K.filter (·.isRight)).filter fun v => thr ≤ w v).card ≤ (K.filter (·.isLeft)).card / delta) :
    (∑ v ∈ K, w v) ≤ b2Pig1Val W (K.filter (·.isLeft)).card (K.filter (·.isRight)).card delta thr oj := by
  let KL := K.filter (·.isLeft); let KR := K.filter (·.isRight)
  obtain ⟨x0, hx0, hmaxA⟩ := Finset.exists_max_image KL w hKA_ne
  obtain ⟨y0, hy0, hmaxY⟩ := Finset.exists_max_image KR w hKY_ne
  have hx0K := (Finset.mem_filter.mp hx0).1; have hy0K := (Finset.mem_filter.mp hy0).1
  let NA := K.filter (R.Adj y0); let NY := K.filter (R.Adj x0)
  have hNA_sub : NA ⊆ KL := fun z hz => by
    rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
    rcases hRb y0 z hz.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := (Finset.mem_filter.mp hy0).2; cases y0 <;> simp at h1 this
    · exact h2
  have hNY_sub : NY ⊆ KR := fun z hz => by
    rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
    rcases hRb x0 z hz.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · have := (Finset.mem_filter.mp hx0).2; cases x0 <;> simp at h1 this
  obtain ⟨k1A, hk1A, hsA⟩ := b2_pig_side_bound rfl hNA_sub (hKdeg y0 hy0K)
    (fun v hv => hmaxA v hv) (hw x0) (fun v hv => le_min (hw v) (hoj y0 hy0K v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)) hpigA hthr1
  obtain ⟨k1Y, hk1Y, hsY⟩ := b2_pig_side_bound rfl hNY_sub (hKdeg x0 hx0K)
    (fun v hv => hmaxY v hv) (hw y0) (fun v hv => le_min (hw v) (hoj x0 hx0K v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)) hpigY hthr1
  have hsumK : (∑ v ∈ K, w v) = (∑ v ∈ KL, w v) + (∑ v ∈ KR, w v) := by
    have hd : Disjoint KL KR := Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2
    have hu : K = KL ∪ KR := by ext v; cases v <;> simp [KL, KR]
    rw [hu, Finset.sum_union hd]
  have hleA : (∑ v ∈ KL, w v) ≤ (List.range (min delta (KR.card / delta) + 1)).foldl (fun mA k1 =>
      let k2 := min (KL.card - delta) (KR.card / delta - k1)
      max mA (k1 * min (w x0) (min W (oj.getD (w y0) 0)) +
              (delta - k1) * min (min (w x0) (min W (oj.getD (w y0) 0))) (thr - 1) +
              k2 * w x0 + (KL.card - delta - k2) * min (w x0) (thr - 1))) 0 := by
    have h := (le_foldl_max_range (min delta (KR.card / delta) + 1) (fun k1 =>
      let k2 := min (KL.card - delta) (KR.card / delta - k1)
      k1 * min (w x0) (min W (oj.getD (w y0) 0)) +
      (delta - k1) * min (min (w x0) (min W (oj.getD (w y0) 0))) (thr - 1) +
      k2 * w x0 + (KL.card - delta - k2) * min (w x0) (thr - 1)) 0).2 k1A (Nat.lt_succ_of_le hk1A)
    exact hsA.trans h
  have hleY : (∑ v ∈ KR, w v) ≤ (List.range (min delta (KL.card / delta) + 1)).foldl (fun mY k1 =>
      let k2 := min (KR.card - delta) (KL.card / delta - k1)
      max mY (k1 * min (w y0) (min W (oj.getD (w x0) 0)) +
              (delta - k1) * min (min (w y0) (min W (oj.getD (w x0) 0))) (thr - 1) +
              k2 * w y0 + (KR.card - delta - k2) * min (w y0) (thr - 1))) 0 := by
    have h := (le_foldl_max_range (min delta (KL.card / delta) + 1) (fun k1 =>
      let k2 := min (KR.card - delta) (KL.card / delta - k1)
      k1 * min (w y0) (min W (oj.getD (w x0) 0)) +
      (delta - k1) * min (min (w y0) (min W (oj.getD (w x0) 0))) (thr - 1) +
      k2 * w y0 + (KR.card - delta - k2) * min (w y0) (thr - 1)) 0).2 k1Y (Nat.lt_succ_of_le hk1Y)
    exact hsY.trans h
  unfold b2Pig1Val
  have h1 := (le_foldl_max_range (W + 1) (fun y =>
    let capY := min W (oj.getD (w x0) 0); let capA := min W (oj.getD y 0)
    let limA := KR.card / delta
    let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
      let k2 := min (KL.card - delta) (limA - k1)
      max mA (k1 * min (w x0) capA + (delta - k1) * min (min (w x0) capA) (thr - 1) +
              k2 * w x0 + (KL.card - delta - k2) * min (w x0) (thr - 1))) 0
    let limY := KL.card / delta
    let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
      let k2 := min (KR.card - delta) (limY - k1)
      max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
              k2 * y + (KR.card - delta - k2) * min y (thr - 1))) 0
    sA + sY) 0).2 (w y0) (by have := hw y0; omega)
  have h2 : ∀ (init : ℕ) (a : ℕ), a < W + 1 →
      (List.range (W + 1)).foldl (fun acc2 y =>
        let capY := min W (oj.getD a 0); let capA := min W (oj.getD y 0)
        let limA := KR.card / delta
        let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
          let k2 := min (KL.card - delta) (limA - k1)
          max mA (k1 * min a capA + (delta - k1) * min (min a capA) (thr - 1) +
                  k2 * a + (KL.card - delta - k2) * min a (thr - 1))) 0
        let limY := KL.card / delta
        let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
          let k2 := min (KR.card - delta) (limY - k1)
          max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
                  k2 * y + (KR.card - delta - k2) * min y (thr - 1))) 0
        max acc2 (sA + sY)) 0 ≤
      (List.range (W + 1)).foldl (fun acc a' =>
        let capY := min W (oj.getD a' 0)
        (List.range (W + 1)).foldl (fun acc2 y =>
          let capA := min W (oj.getD y 0)
          let limA := KR.card / delta
          let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
            let k2 := min (KL.card - delta) (limA - k1)
            max mA (k1 * min a' capA + (delta - k1) * min (min a' capA) (thr - 1) +
                    k2 * a' + (KL.card - delta - k2) * min a' (thr - 1))) 0
          let limY := KL.card / delta
          let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
            let k2 := min (KR.card - delta) (limY - k1)
            max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
                    k2 * y + (KR.card - delta - k2) * min y (thr - 1))) 0
          max acc2 (sA + sY)) acc) init := by
    intro init a ha
    have hstep : ∀ (L : List ℕ) (acc : ℕ), a ∈ L →
        (List.range (W + 1)).foldl (fun acc2 y =>
          let capY := min W (oj.getD a 0); let capA := min W (oj.getD y 0)
          let limA := KR.card / delta
          let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
            let k2 := min (KL.card - delta) (limA - k1)
            max mA (k1 * min a capA + (delta - k1) * min (min a capA) (thr - 1) +
                    k2 * a + (KL.card - delta - k2) * min a (thr - 1))) 0
          let limY := KL.card / delta
          let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
            let k2 := min (KR.card - delta) (limY - k1)
            max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
                    k2 * y + (KR.card - delta - k2) * min y (thr - 1))) 0
          max acc2 (sA + sY)) 0 ≤
        L.foldl (fun acc' a' =>
          let capY := min W (oj.getD a' 0)
          (List.range (W + 1)).foldl (fun acc2 y =>
            let capA := min W (oj.getD y 0)
            let limA := KR.card / delta
            let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
              let k2 := min (KL.card - delta) (limA - k1)
              max mA (k1 * min a' capA + (delta - k1) * min (min a' capA) (thr - 1) +
                      k2 * a' + (KL.card - delta - k2) * min a' (thr - 1))) 0
            let limY := KL.card / delta
            let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
              let k2 := min (KR.card - delta) (limY - k1)
              max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
                      k2 * y + (KR.card - delta - k2) * min y (thr - 1))) 0
            max acc2 (sA + sY)) acc') acc := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro acc hmem
        simp only [List.foldl_cons]
        have hmono : ∀ (L2 : List ℕ) (f : ℕ → ℕ) (u v : ℕ), u ≤ v →
            L2.foldl (fun a b => max a (f b)) u ≤ L2.foldl (fun a b => max a (f b)) v := by
          intro L2 f; induction L2 with
          | nil => intro _ _ h; exact h
          | cons _ t2 ih2 => intro u v h; exact ih2 _ _ (max_le_max h (le_refl _))
        have hinc : ∀ (L2 : List ℕ) (f : ℕ → ℕ) (u : ℕ), u ≤ L2.foldl (fun a b => max a (f b)) u := by
          intro L2 f; induction L2 with
          | nil => intro u; exact le_refl _
          | cons _ t2 ih2 => intro u; exact (le_max_left _ _).trans (ih2 _)
        have hincL : ∀ (L3 : List ℕ) (u : ℕ), u ≤ L3.foldl (fun acc' a' =>
            let capY := min W (oj.getD a' 0)
            (List.range (W + 1)).foldl (fun acc2 y =>
              let capA := min W (oj.getD y 0)
              let limA := KR.card / delta
              let sA := (List.range (min delta limA + 1)).foldl (fun mA k1 =>
                let k2 := min (KL.card - delta) (limA - k1)
                max mA (k1 * min a' capA + (delta - k1) * min (min a' capA) (thr - 1) +
                        k2 * a' + (KL.card - delta - k2) * min a' (thr - 1))) 0
              let limY := KL.card / delta
              let sY := (List.range (min delta limY + 1)).foldl (fun mY k1 =>
                let k2 := min (KR.card - delta) (limY - k1)
                max mY (k1 * min y capY + (delta - k1) * min (min y capY) (thr - 1) +
                        k2 * y + (KR.card - delta - k2) * min y (thr - 1))) 0
              max acc2 (sA + sY)) acc') u := by
          intro L3; induction L3 with
          | nil => intro u; exact le_refl _
          | cons _ t3 ih3 => intro u; exact (hinc _ _ u).trans (ih3 _)
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact (hmono _ _ 0 acc (Nat.zero_le _)).trans (hincL tl _)
        · exact ih _ htl
    exact hstep (List.range (W + 1)) init (List.mem_range.mpr ha)
  have hsum_le : (∑ v ∈ KL, w v) + (∑ v ∈ KR, w v) ≤ _ := add_le_add hleA hleY
  exact (hsumK.le.trans hsum_le).trans (h1.trans (h2 0 (w x0) (by have := hw x0; omega)))
private def c1SidesVal (s big W1 W2 Wkn : ℕ) (st1s st1b oa1 st2s st2b oa2 : List ℕ) : ℕ :=
  let s1 := (List.range (W1 + 1)).foldl (fun acc MA =>
    (List.range (W1 + 1)).foldl (fun acc2 MY =>
      if MY ≤ oa1.getD MA 0 ∧ MA ≤ oa1.getD MY 0 then
        max acc2 (MA + (s - 1) * min MA (st1s.getD MA 0) + MY + (big - 1) * min MY (st1b.getD MY 0))
      else acc2) acc) 0
  let s2 := (List.range (W2 + 1)).foldl (fun acc MA =>
    (List.range (W2 + 1)).foldl (fun acc2 MY =>
      if MY ≤ oa2.getD MA 0 ∧ MA ≤ oa2.getD MY 0 then
        max acc2 (MA + (s - 1) * min MA (st2s.getD MA 0) + MY + (big - 1) * min MY (st2b.getD MY 0))
      else acc2) acc) 0
  min ((s + big) * Wkn) (s1 + s2)
private def bestZhKk (s delta big S_cur : ℕ) : ℕ :=
  (List.range s).foldl (fun best i =>
    let kk := i + 1
    if zhCheckOk s delta big S_cur (s - kk) then kk else best) 0
private def checkR2Arith57 (m W1 W2 T_eff Wkn delta addK aR bR thr1 thr2 : ℕ)
    (useZH useF1e : Bool)
    (st1 st2 oa1 oa2 oj1 oj2 : List ℕ) (zh1s zh2s : List (List ℕ)) : Bool :=
  let nR := aR + bR
  let den := nR - 1
  let Nu := T_eff - Wkn
  let peelOk :=
    if useF1e then decide (2 ≤ delta ∧ nR * Wkn + den < T_eff ∧ den * (delta - 1) ≤ T_eff - nR * Wkn)
    else decide (2 ≤ delta ∧ nR * Wkn + den < T_eff ∧ den * (delta - 1) < T_eff - nR * Wkn)
  peelOk &&
  (List.range (aR + 1 - delta)).all fun ia =>
    let aK := delta + ia
    (List.range (bR + 1 - delta)).all fun ib =>
      let bK := delta + ib
      let s := min aK bK
      let big := max aK bK
      let rhs := (aK + bK - 1) * Nu
      let bp := b2Pig1Val W1 aK bK delta thr1 oj1 + b2Pig1Val W2 aK bK delta thr2 oj2
      if s ≤ m - 1 then
        let sw0 := min (c1SidesVal s big W1 W2 Wkn st1 st1 oa1 st2 st2 oa2) bp + addK
        if decide (den * (aK * bK + sw0) < rhs) then true
        else if !useZH then checkB2JointLt aK bK delta W1 W2 Wkn den (aK * bK + addK) rhs oj1 oj2
        else
          let e_lo := if (rhs - 1) / den ≤ sw0 then 0 else min (s * big + 1) ((rhs - 1) / den - sw0 + 1)
          (if e_lo = 0 then true else decide (den * (e_lo - 1 + sw0) < rhs)) &&
          (List.range (s * big + 1 - e_lo)).all fun de =>
            let e := e_lo + de
            let kk := bestZhKk s delta big (s * big - e)
            let st1b := if kk == 0 then st1 else listMin st1 (zh1s.getD kk [])
            let st2b := if kk == 0 then st2 else listMin st2 (zh2s.getD kk [])
            let sw := min (c1SidesVal s big W1 W2 Wkn st1 st1b oa1 st2 st2b oa2) bp + addK
            decide (den * (e + sw) < rhs) || checkB2JointLt aK bK delta W1 W2 Wkn den (e + addK) rhs oj1 oj2
      else if m == 5 then decide (3 ≤ delta ∧ big ≤ 8)
      else if (m + 3) / 2 ≤ delta then true
      else
        let eK := jacksonBound m aK bK
        decide (den * (eK + bp + addK) < rhs) || checkB2JointLt aK bK delta W1 W2 Wkn den (eK + addK) rhs oj1 oj2
private lemma le_c1SidesVal {s big W1 W2 Wkn : ℕ} {st1s st1b oa1 st2s st2b oa2 : List ℕ}
    {MA1 MY1 MA2 MY2 : ℕ}
    (h1 : MA1 ≤ W1) (h2 : MY1 ≤ W1) (h3 : MY1 ≤ oa1.getD MA1 0) (h4 : MA1 ≤ oa1.getD MY1 0)
    (h5 : MA2 ≤ W2) (h6 : MY2 ≤ W2) (h7 : MY2 ≤ oa2.getD MA2 0) (h8 : MA2 ≤ oa2.getD MY2 0)
    {v : ℕ} (hv1 : v ≤ (s + big) * Wkn)
    (hv2 : v ≤ (MA1 + (s - 1) * min MA1 (st1s.getD MA1 0) + MY1 + (big - 1) * min MY1 (st1b.getD MY1 0)) +
               (MA2 + (s - 1) * min MA2 (st2s.getD MA2 0) + MY2 + (big - 1) * min MY2 (st2b.getD MY2 0))) :
    v ≤ c1SidesVal s big W1 W2 Wkn st1s st1b oa1 st2s st2b oa2 := by
  have h1d : ∀ (W : ℕ) (sts stb oa : List ℕ) (MA MY : ℕ), MA ≤ W → MY ≤ W →
      MY ≤ oa.getD MA 0 → MA ≤ oa.getD MY 0 →
      MA + (s - 1) * min MA (sts.getD MA 0) + MY + (big - 1) * min MY (stb.getD MY 0) ≤
      (List.range (W + 1)).foldl (fun acc a =>
        (List.range (W + 1)).foldl (fun acc2 y =>
          if y ≤ oa.getD a 0 ∧ a ≤ oa.getD y 0 then
            max acc2 (a + (s - 1) * min a (sts.getD a 0) + y + (big - 1) * min y (stb.getD y 0))
          else acc2) acc) 0 := by
    intro W sts stb oa MA MY hMA hMY ho1 ho2
    have hinner : ∀ (L : List ℕ) (init : ℕ) (a : ℕ),
        (∀ y ∈ L, y ≤ oa.getD a 0 ∧ a ≤ oa.getD y 0 →
          a + (s - 1) * min a (sts.getD a 0) + y + (big - 1) * min y (stb.getD y 0) ≤
          L.foldl (fun acc2 y => if y ≤ oa.getD a 0 ∧ a ≤ oa.getD y 0 then
            max acc2 (a + (s - 1) * min a (sts.getD a 0) + y + (big - 1) * min y (stb.getD y 0)) else acc2) init) ∧
        init ≤ L.foldl (fun acc2 y => if y ≤ oa.getD a 0 ∧ a ≤ oa.getD y 0 then
          max acc2 (a + (s - 1) * min a (sts.getD a 0) + y + (big - 1) * min y (stb.getD y 0)) else acc2) init := by
      intro L
      induction L with
      | nil => intro init _; exact ⟨(fun _ h => by cases h), le_refl _⟩
      | cons hd tl ih =>
        intro init a
        simp only [List.foldl_cons]
        have hstep : init ≤ (if hd ≤ oa.getD a 0 ∧ a ≤ oa.getD hd 0 then
            max init (a + (s - 1) * min a (sts.getD a 0) + hd + (big - 1) * min hd (stb.getD hd 0)) else init) := by
          split <;> [exact le_max_left _ _; exact le_refl _]
        refine ⟨fun y hy hcond => ?_, hstep.trans (ih _ a).2⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · rw [if_pos hcond]; exact (le_max_right _ _).trans (ih _ a).2
        · exact (ih _ a).1 y htl hcond
    have houter : ∀ (L : List ℕ) (init : ℕ), MA ∈ L →
        MA + (s - 1) * min MA (sts.getD MA 0) + MY + (big - 1) * min MY (stb.getD MY 0) ≤
        L.foldl (fun acc a =>
          (List.range (W + 1)).foldl (fun acc2 y =>
            if y ≤ oa.getD a 0 ∧ a ≤ oa.getD y 0 then
              max acc2 (a + (s - 1) * min a (sts.getD a 0) + y + (big - 1) * min y (stb.getD y 0))
            else acc2) acc) init := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro init hmem
        simp only [List.foldl_cons]
        have hinc : ∀ (L2 : List ℕ) (u : ℕ), u ≤ L2.foldl (fun acc a =>
            (List.range (W + 1)).foldl (fun acc2 y =>
              if y ≤ oa.getD a 0 ∧ a ≤ oa.getD y 0 then
                max acc2 (a + (s - 1) * min a (sts.getD a 0) + y + (big - 1) * min y (stb.getD y 0))
              else acc2) acc) u := by
          intro L2; induction L2 with
          | nil => intro u; exact le_refl _
          | cons _ t2 ih2 => intro u; exact (hinner _ u _).2.trans (ih2 _)
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact ((hinner _ init MA).1 MY (List.mem_range.mpr (by omega)) ⟨ho1, ho2⟩).trans (hinc tl _)
        · exact ih _ htl
    exact houter (List.range (W + 1)) 0 (List.mem_range.mpr (by omega))
  unfold c1SidesVal
  exact le_min hv1 (hv2.trans (add_le_add (h1d W1 st1s st1b oa1 MA1 MY1 h1 h2 h3 h4) (h1d W2 st2s st2b oa2 MA2 MY2 h5 h6 h7 h8)))
private lemma bestZhKk_ok (s delta big S_cur : ℕ) :
    bestZhKk s delta big S_cur = 0 ∨
    (1 ≤ bestZhKk s delta big S_cur ∧ bestZhKk s delta big S_cur ≤ s ∧
     zhCheckOk s delta big S_cur (s - bestZhKk s delta big S_cur) = true) := by
  have hinv : ∀ (L : List ℕ) (init : ℕ),
      (∀ i ∈ L, i < s) →
      (init = 0 ∨ (1 ≤ init ∧ init ≤ s ∧ zhCheckOk s delta big S_cur (s - init) = true)) →
      let r := L.foldl (fun best i => let kk := i + 1; if zhCheckOk s delta big S_cur (s - kk) then kk else best) init
      r = 0 ∨ (1 ≤ r ∧ r ≤ s ∧ zhCheckOk s delta big S_cur (s - r) = true) := by
    intro L
    induction L with
    | nil => intro init _ h; exact h
    | cons hd tl ih =>
      intro init hL hinit
      simp only [List.foldl_cons]
      refine ih _ (fun i hi => hL i (List.mem_cons_of_mem _ hi)) ?_
      split
      · next hok => exact Or.inr ⟨by omega, by have := hL hd List.mem_cons_self; omega, hok⟩
      · exact hinit
  exact hinv (List.range s) 0 (fun i hi => List.mem_range.mp hi) (Or.inl rfl)
private def ZhEngine : Prop :=
  ∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k
private lemma c1_sides_bound {aR bR W1 W2 Wkn : ℕ}
    {K : Finset (Fin aR ⊕ Fin bR)} {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    {nA nY : ℕ}
    (hKL_eq : nA = (K.filter (·.isLeft)).card)
    (hKR_eq : nY = (K.filter (·.isRight)).card)
    (hKcard : K.card = nA + nY)
    (hKA_ne : (K.filter (·.isLeft)).Nonempty)
    (hKY_ne : (K.filter (·.isRight)).Nonempty)
    (st1 st1b oa1 st2 st2b oa2 : List ℕ)
    (hsame_K : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
      w1 y ≤ st1.getD (w1 x) 0 ∧ w2 y ≤ st2.getD (w2 x) 0)
    (hopp_all_K : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight →
      (w1 y ≤ oa1.getD (w1 x) 0 ∧ w1 x ≤ oa1.getD (w1 y) 0) ∧
      (w2 y ≤ oa2.getD (w2 x) 0 ∧ w2 x ≤ oa2.getD (w2 y) 0))
    (hR_b : nA ≤ nY → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isRight → y.isRight → w1 y ≤ st1b.getD (w1 x) 0 ∧ w2 y ≤ st2b.getD (w2 x) 0)
    (hL_b : nY < nA → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft → y.isLeft → w1 y ≤ st1b.getD (w1 x) 0 ∧ w2 y ≤ st2b.getD (w2 x) 0) :
    (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤ c1SidesVal (min nA nY) (max nA nY) W1 W2 Wkn st1 st1b oa1 st2 st2b oa2 := by
  have htot_cap : (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤ (min nA nY + max nA nY) * Wkn := by
    calc (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤ ∑ _ ∈ K, Wkn := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = K.card * Wkn := by simp
      _ = (min nA nY + max nA nY) * Wkn := by rw [show K.card = min nA nY + max nA nY by omega]
  obtain ⟨x1, hx1, hmaxA1⟩ := Finset.exists_max_image (K.filter (·.isLeft)) w1 hKA_ne
  obtain ⟨y1, hy1, hmaxY1⟩ := Finset.exists_max_image (K.filter (·.isRight)) w1 hKY_ne
  obtain ⟨x2, hx2, hmaxA2⟩ := Finset.exists_max_image (K.filter (·.isLeft)) w2 hKA_ne
  obtain ⟨y2, hy2, hmaxY2⟩ := Finset.exists_max_image (K.filter (·.isRight)) w2 hKY_ne
  have hsum_sp : ∀ (f : Fin aR ⊕ Fin bR → ℕ), (∑ v ∈ K, f v) = (∑ v ∈ K.filter (·.isLeft), f v) + (∑ v ∈ K.filter (·.isRight), f v) := by
    intro f
    have hd : Disjoint (K.filter (·.isLeft)) (K.filter (·.isRight)) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2
    have hu : K = K.filter (·.isLeft) ∪ K.filter (·.isRight) := by ext v; cases v <;> simp
    rw [← Finset.sum_union hd, ← hu]
  have hside : ∀ (S : Finset (Fin aR ⊕ Fin bR)) (f : Fin aR ⊕ Fin bR → ℕ) (z0 : Fin aR ⊕ Fin bR) (cap : ℕ),
      z0 ∈ S → (∀ z ∈ S, f z ≤ f z0) → (∀ z ∈ S, z ≠ z0 → f z ≤ cap) →
      (∑ z ∈ S, f z) ≤ f z0 + (S.card - 1) * min (f z0) cap := by
    intro S f z0 cap hz0 hmx hcap
    rw [← Finset.add_sum_erase S f hz0]
    have h1 : (∑ z ∈ S.erase z0, f z) ≤ (S.erase z0).card * min (f z0) cap := by
      calc (∑ z ∈ S.erase z0, f z) ≤ ∑ _ ∈ S.erase z0, min (f z0) cap :=
            Finset.sum_le_sum fun z hz => le_min (hmx z (Finset.mem_of_mem_erase hz)) (hcap z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))
        _ = (S.erase z0).card * min (f z0) cap := by simp
    rw [Finset.card_erase_of_mem hz0] at h1; omega
  have h12 : (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤ (∑ v ∈ K, w1 v) + (∑ v ∈ K, w2 v) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun v _ => min_le_left _ _
  by_cases hle : nA ≤ nY
  · have hs_eq : min nA nY = nA := min_eq_left hle
    have hb_eq : max nA nY = nY := max_eq_right hle
    rw [hs_eq, hb_eq] at htot_cap ⊢
    have ho1 := (hopp_all_K x1 (Finset.mem_filter.mp hx1).1 y1 (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hy1).2).1
    have ho2 := (hopp_all_K x2 (Finset.mem_filter.mp hx2).1 y2 (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hy2).2).2
    have hA1 := hside _ w1 x1 (st1.getD (w1 x1) 0) hx1 hmaxA1 fun z hz hne =>
      (hsame_K x1 (Finset.mem_filter.mp hx1).1 z (Finset.mem_filter.mp hz).1 hne.symm (by rw [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hz).2])).1
    have hY1 := hside _ w1 y1 (st1b.getD (w1 y1) 0) hy1 hmaxY1 fun z hz hne =>
      (hR_b hle y1 (Finset.mem_filter.mp hy1).1 z (Finset.mem_filter.mp hz).1 hne.symm (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hz).2).1
    have hA2 := hside _ w2 x2 (st2.getD (w2 x2) 0) hx2 hmaxA2 fun z hz hne =>
      (hsame_K x2 (Finset.mem_filter.mp hx2).1 z (Finset.mem_filter.mp hz).1 hne.symm (by rw [(Finset.mem_filter.mp hx2).2, (Finset.mem_filter.mp hz).2])).2
    have hY2 := hside _ w2 y2 (st2b.getD (w2 y2) 0) hy2 hmaxY2 fun z hz hne =>
      (hR_b hle y2 (Finset.mem_filter.mp hy2).1 z (Finset.mem_filter.mp hz).1 hne.symm (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hz).2).2
    rw [← hKL_eq] at hA1 hA2; rw [← hKR_eq] at hY1 hY2
    exact le_c1SidesVal (hw x1).1 (hw y1).1 ho1.1 ho1.2 (hw x2).2 (hw y2).2 ho2.1 ho2.2 htot_cap
      (by rw [hsum_sp w1, hsum_sp w2] at h12; omega)
  · have hs_eq : min nA nY = nY := min_eq_right (by omega)
    have hb_eq : max nA nY = nA := max_eq_left (by omega)
    rw [hs_eq, hb_eq] at htot_cap ⊢
    have ho1 := (hopp_all_K x1 (Finset.mem_filter.mp hx1).1 y1 (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hy1).2).1
    have ho2 := (hopp_all_K x2 (Finset.mem_filter.mp hx2).1 y2 (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hy2).2).2
    have hY1 := hside _ w1 y1 (st1.getD (w1 y1) 0) hy1 hmaxY1 fun z hz hne =>
      (hsame_K y1 (Finset.mem_filter.mp hy1).1 z (Finset.mem_filter.mp hz).1 hne.symm (by
        have h1 := (Finset.mem_filter.mp hy1).2; have h2 := (Finset.mem_filter.mp hz).2
        cases y1 <;> cases z <;> simp at h1 h2 ⊢)).1
    have hA1 := hside _ w1 x1 (st1b.getD (w1 x1) 0) hx1 hmaxA1 fun z hz hne =>
      (hL_b (by omega) x1 (Finset.mem_filter.mp hx1).1 z (Finset.mem_filter.mp hz).1 hne.symm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hz).2).1
    have hY2 := hside _ w2 y2 (st2.getD (w2 y2) 0) hy2 hmaxY2 fun z hz hne =>
      (hsame_K y2 (Finset.mem_filter.mp hy2).1 z (Finset.mem_filter.mp hz).1 hne.symm (by
        have h1 := (Finset.mem_filter.mp hy2).2; have h2 := (Finset.mem_filter.mp hz).2
        cases y2 <;> cases z <;> simp at h1 h2 ⊢)).2
    have hA2 := hside _ w2 x2 (st2b.getD (w2 x2) 0) hx2 hmaxA2 fun z hz hne =>
      (hL_b (by omega) x2 (Finset.mem_filter.mp hx2).1 z (Finset.mem_filter.mp hz).1 hne.symm (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hz).2).2
    rw [← hKL_eq] at hA1 hA2; rw [← hKR_eq] at hY1 hY2
    exact le_c1SidesVal (hw y1).1 (hw x1).1 ho1.2 ho1.1 (hw y2).2 (hw x2).2 ho2.2 ho2.1 htot_cap
      (by rw [hsum_sp w1, hsum_sp w2] at h12; omega)
private lemma close_r2_57_case2 {m nA nY W1 W2 Wkn delta addK den Nu : ℕ}
    (hjvz : JacksonVZ) (hm5 : LemmaM5_3)
    {H : SimpleGraph (Fin nA ⊕ Fin nY)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hH2c : H.Connected ∧ ∀ v, (H.induce {w | w ≠ v}).Connected)
    (hHfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H))
    (hHdeg : ∀ v, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card)
    (hKA_pos : 0 < nA) (hKY_pos : 0 < nY) (hKA_ge : delta ≤ nA) (hKY_ge : delta ≤ nY)
    (hmin : ¬ (min nA nY < m)) (hm5_le : 5 ≤ m)
    {eK swc swmin : ℕ}
    (heK_le : eK ≤ jacksonBound m nA nY)
    (hphi_lower : (nA + nY - 1) * Nu ≤ den * (eK + swc))
    (hwc_le : swc ≤ swmin + addK)
    (oj1 oj2 : List ℕ) (thr1 thr2 : ℕ)
    (hsw_bp : swmin ≤ b2Pig1Val W1 nA nY delta thr1 oj1 + b2Pig1Val W2 nA nY delta thr2 oj2)
    (hclose_b2 : checkB2JointLt nA nY delta W1 W2 Wkn den (jacksonBound m nA nY + addK) ((nA + nY - 1) * Nu) oj1 oj2 = true → False)
    (hbox : (if m == 5 then decide (3 ≤ delta ∧ max nA nY ≤ 8)
      else if (m + 3) / 2 ≤ delta then true
      else decide (den * (jacksonBound m nA nY + (b2Pig1Val W1 nA nY delta thr1 oj1 + b2Pig1Val W2 nA nY delta thr2 oj2) + addK) < (nA + nY - 1) * Nu) ||
           checkB2JointLt nA nY delta W1 W2 Wkn den (jacksonBound m nA nY + addK) ((nA + nY - 1) * Nu) oj1 oj2) = true) :
    False := by
  by_cases hm5_eq : m = 5
  · subst hm5_eq; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbox
    by_cases hle : nA ≤ nY
    · have h5 := hm5 nA nY (by omega) hle H hHb hH2c hHfree (fun v => (by omega : 3 ≤ delta).trans (hHdeg v))
      omega
    · let H' : SimpleGraph (Fin nY ⊕ Fin nA) := H.comap Sum.swap
      have hH'b : ∀ u v, H'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
        rcases hHb _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp at h1 h2 ⊢
      let hsw_iso : H ≃g H' :=
        { toEquiv := Equiv.sumComm _ _,
          map_rel_iff' := fun {u v} => by show H.Adj u.swap.swap v.swap.swap ↔ H.Adj u v; simp }
      have hH'2c : H'.Connected ∧ ∀ v, (H'.induce {w | w ≠ v}).Connected := by
        haveI : Nonempty (Fin nY ⊕ Fin nA) := ⟨Sum.inl ⟨0, hKY_pos⟩⟩
        refine ⟨⟨fun u v => by obtain ⟨P⟩ := hH2c.1 (hsw_iso.symm u) (hsw_iso.symm v); exact ⟨(P.map hsw_iso.toHom).copy (by simp [hsw_iso]) (by simp [hsw_iso])⟩⟩,
          fun v => by
            haveI : Nonempty {w : Fin nY ⊕ Fin nA | w ≠ v} :=
              ⟨⟨hsw_iso (Classical.choice (hH2c.2 (hsw_iso.symm v)).nonempty).1,
                fun h => (Classical.choice (hH2c.2 (hsw_iso.symm v)).nonempty).2 ((hsw_iso.symm_apply_apply _).symm.trans (congrArg hsw_iso.symm h))⟩⟩
            exact ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => by
              obtain ⟨P⟩ := hH2c.2 (hsw_iso.symm v) ⟨hsw_iso.symm u1, fun h => hu1 (hsw_iso.symm.injective h)⟩ ⟨hsw_iso.symm u2, fun h => hu2 (hsw_iso.symm.injective h)⟩
              let hm' : (H.induce {w | w ≠ hsw_iso.symm v}) →g (H'.induce {w | w ≠ v}) :=
                { toFun := fun ⟨z, hz⟩ => ⟨hsw_iso z, fun h => hz ((hsw_iso.symm_apply_apply z).symm.trans (congrArg hsw_iso.symm h))⟩,
                  map_rel' := fun h => hsw_iso.map_rel_iff.mpr h }
              exact ⟨(P.map hm').copy (Subtype.ext (hsw_iso.apply_symm_apply u1)) (Subtype.ext (hsw_iso.apply_symm_apply u2))⟩⟩⟩
      have hH'free : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ H') := fun k hk ⟨e⟩ =>
        hHfree k hk ⟨⟨hsw_iso.symm.toHom.comp e.toHom, hsw_iso.symm.injective.comp e.injective⟩⟩
      have hH'deg : ∀ v, 3 ≤ (Finset.univ.filter fun w => H'.Adj v w).card := fun v => by
        have h1 := hHdeg (Sum.swap v)
        have heq : (Finset.univ.filter fun w => H.Adj (Sum.swap v) w).card = (Finset.univ.filter fun w => H'.Adj v w).card :=
          Finset.card_bij (fun w _ => Sum.swap w) (fun w hw => by rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, by show H.Adj v.swap w.swap.swap; simpa using hw.2⟩)
            (fun u _ v _ h => by cases u <;> cases v <;> simp at h ⊢ <;> exact h) (fun w hw => by rw [Finset.mem_filter] at hw; exact ⟨w.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩, Sum.swap_swap w⟩)
        omega
      have h5 := hm5 nY nA (by omega) (by omega) H' hH'b hH'2c hH'free hH'deg
      omega
  · have hm5_ne : (m == 5) = false := beq_false_of_ne hm5_eq
    simp only [hm5_ne, Bool.false_eq_true, ↓reduceIte] at hbox
    by_cases hvoss : (m + 3) / 2 ≤ delta
    · obtain ⟨k, hkm, hcyc⟩ := hjvz.2 m nA nY (by omega) (by omega) (by omega) H hHb hH2c
        (fun x => by
          have h1 := (by omega : (m + 3) / 2 ≤ delta).trans (hHdeg (Sum.inl x))
          have hle : (Finset.univ.filter fun w => H.Adj (Sum.inl x) w).card ≤ (Finset.univ.filter fun y : Fin nY => H.Adj (Sum.inl x) (Sum.inr y)).card :=
            Finset.card_le_card_of_injOn (fun w => match w with | Sum.inr y => y | Sum.inl _ => ⟨0, hKY_pos⟩)
              (fun w hw => by rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢; cases w with | inl _ => exfalso; rcases hHb _ _ hw.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h | inr y => exact ⟨Finset.mem_univ _, hw.2⟩)
              (fun w1 h1 w2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases w1 with | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => cases w2 with | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => exact congrArg Sum.inr h)
          omega)
        (fun y => by
          have h1 := (by omega : (m + 3) / 2 ≤ delta).trans (hHdeg (Sum.inr y))
          have hle : (Finset.univ.filter fun w => H.Adj (Sum.inr y) w).card ≤ (Finset.univ.filter fun x : Fin nA => H.Adj (Sum.inl x) (Sum.inr y)).card :=
            Finset.card_le_card_of_injOn (fun w => match w with | Sum.inl x => x | Sum.inr _ => ⟨0, hKA_pos⟩)
              (fun w hw => by rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢; cases w with | inr _ => exfalso; rcases hHb _ _ hw.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h | inl x => exact ⟨Finset.mem_univ _, hw.2.symm⟩)
              (fun w1 h1 w2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases w1 with | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => cases w2 with | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => exact congrArg Sum.inl h)
          omega)
      exact hHfree k hkm hcyc
    · rw [if_neg hvoss, Bool.or_eq_true] at hbox
      rcases hbox with hmain | hb2
      · rw [decide_eq_true_eq] at hmain
        have hmul : den * (eK + swc) ≤ den * (jacksonBound m nA nY + (b2Pig1Val W1 nA nY delta thr1 oj1 + b2Pig1Val W2 nA nY delta thr2 oj2) + addK) :=
          Nat.mul_le_mul_left den (by omega)
        exact Nat.not_le_of_lt hmain (hphi_lower.trans hmul)
      · exact hclose_b2 hb2
private lemma close_r2_57_core (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (m d1 d2 W1 W2 T_eff Wkn delta addK aR bR thr1 thr2 : ℕ) (useZH useF1e : Bool)
    (hm5_le : 5 ≤ m) (hm7_le : m ≤ 7) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (h1_aR : 2 ≤ aR + bR) (hthr1 : 1 ≤ thr1) (hthr2 : 1 ≤ thr2)
    (R : SimpleGraph (Fin aR ⊕ Fin bR)) (w1 w2 wc : Fin aR ⊕ Fin bR → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hwc_le : ∀ v, wc v ≤ Wkn)
    (hT_eff : T_eff ≤ bipEdgesIn R Finset.univ + ∑ v, wc v)
    (hwc_K : ∀ K : Finset (Fin aR ⊕ Fin bR), (∑ v ∈ K, wc v) ≤ (∑ v ∈ K, min (w1 v + w2 v) Wkn) + addK)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d1 - r) + 1 = h) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d2 - r) + 1 = h) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧ w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧ w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y)))
    (st1 st2 oa1 oa2 oj1 oj2 : List ℕ) (zh1s zh2s : List (List ℕ))
    (hst1_len : W1 < st1.length) (hst2_len : W2 < st2.length)
    (hoa1_len : W1 < oa1.length) (hoa2_len : W2 < oa2.length)
    (hst1_chk : checkSameTradeTable m d1 W1 (delta - 1) 1 (m - delta + 1) st1 = true)
    (hst2_chk : checkSameTradeTable m d2 W2 (delta - 1) 1 (m - delta + 1) st2 = true)
    (hoa1_chk : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) false oa1 = true)
    (hoa2_chk : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) false oa2 = true)
    (hoj_prop : ∀ K : Finset (Fin aR ⊕ Fin bR),
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
          ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) →
      ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        (w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0) ∧
        (w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0))
    (hpig1 : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∃ z, R.Adj x z ∧ R.Adj y z) → thr1 ≤ w1 x → ¬ (thr1 ≤ w1 y))
    (hpig2 : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∃ z, R.Adj x z ∧ R.Adj y z) → thr2 ≤ w2 x → ¬ (thr2 ≤ w2 y))
    (hzh_ok : useZH = true → ∀ kk, 1 ≤ kk → kk < m →
      W1 < (zh1s.getD kk []).length ∧ W2 < (zh2s.getD kk []).length ∧
      checkSameTradeTable m d1 W1 kk 1 1 (zh1s.getD kk []) = true ∧
      checkSameTradeTable m d2 W2 kk 1 1 (zh2s.getD kk []) = true)
    (harith_ok : checkR2Arith57 m W1 W2 T_eff Wkn delta addK aR bR thr1 thr2 useZH useF1e st1 st2 oa1 oa2 oj1 oj2 zh1s zh2s = true) :
    False := by
  have hsplit_ok := Bool.and_eq_true_iff.mp harith_ok
  have hpeel := hsplit_ok.1; have harith := hsplit_ok.2
  let nR := aR + bR; let den := nR - 1; let Nu := T_eff - Wkn
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => Nu - den * wc v
  have hpeel_p : 2 ≤ delta ∧ (if useF1e then nR * Wkn + den < T_eff ∧ den * (delta - 1) ≤ T_eff - nR * Wkn
                              else nR * Wkn + den < T_eff ∧ den * (delta - 1) < T_eff - nR * Wkn) := by
    cases useF1e <;> simp at hpeel ⊢ <;> omega
  have hdel2 : 2 ≤ delta := hpeel_p.1
  have hden_pos : 1 ≤ den := by omega
  have hu_ge : ∀ v : Fin aR ⊕ Fin bR, Nu - den * Wkn ≤ u v := fun v => by
    dsimp only [u]; have := hwc_le v; have : den * wc v ≤ den * Wkn := Nat.mul_le_mul_left den this; omega
  have hphi_univ : phi1 Finset.univ u ≤ den * bipEdgesIn R Finset.univ := by
    unfold phi1
    have hsum : (∑ v : Fin aR ⊕ Fin bR, u v) + den * (∑ v, wc v) = nR * Nu := by
      have h1 : ∀ v : Fin aR ⊕ Fin bR, u v + den * wc v = Nu := fun v => by
        dsimp only [u]; have := hwc_le v
        have h1' : den * wc v ≤ den * Wkn := Nat.mul_le_mul_left den this
        have h2' : den * Wkn + Wkn = nR * Wkn := by
          have : den + 1 = nR := by omega
          calc den * Wkn + Wkn = (den + 1) * Wkn := by ring
            _ = nR * Wkn := by rw [this]
        have h3' : nR * Wkn ≤ T_eff := by cases useF1e <;> simp at hpeel_p <;> omega
        dsimp only [Nu]; omega
      calc (∑ v, u v) + den * (∑ v, wc v) = ∑ v, (u v + den * wc v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ _v : Fin aR ⊕ Fin bR, Nu := Finset.sum_congr rfl fun v _ => h1 v
        _ = nR * Nu := by simp [nR]
    have hne : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).Nonempty := by
      have : 0 < (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card := by simp; omega
      exact Finset.card_pos.mp this
    obtain ⟨v0, hv0⟩ := hne
    have hmax_ge : Nu - den * Wkn ≤ (Finset.univ.image u).max.getD 0 := by
      obtain ⟨M, hM⟩ := Finset.max_of_nonempty ⟨u v0, Finset.mem_image_of_mem u hv0⟩
      rw [hM]; dsimp only [Option.getD]
      exact (hu_ge v0).trans (WithBot.coe_le_coe.mp (hM ▸ Finset.le_max (Finset.mem_image_of_mem u hv0)))
    have hmul : den * Nu + Nu = nR * Nu := by
      have : den + 1 = nR := by omega
      calc den * Nu + Nu = (den + 1) * Nu := by ring
        _ = nR * Nu := by rw [this]
    have hmulW : den * Wkn + Wkn = nR * Wkn := by
      have : den + 1 = nR := by omega
      calc den * Wkn + Wkn = (den + 1) * Wkn := by ring
        _ = nR * Wkn := by rw [this]
    have hTmul : den * T_eff ≤ den * bipEdgesIn R Finset.univ + den * (∑ v, wc v) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left den hT_eff
    have hNu_add : den * Nu + den * Wkn = den * T_eff := by
      have h3' : Wkn ≤ T_eff := by
        have : nR * Wkn ≤ T_eff := by cases useF1e <;> simp at hpeel_p <;> omega
        nlinarith
      rw [← Nat.mul_add]; dsimp only [Nu]; rw [Nat.sub_add_cancel h3']
    have : nR * Wkn ≤ T_eff := by cases useF1e <;> simp at hpeel_p <;> omega
    dsimp only [Nu] at hmax_ge ⊢; omega
  have hden_lt_umin : den < Nu - den * Wkn := by
    have hWmul : den * Wkn + Wkn = nR * Wkn := by
      have : den + 1 = nR := by omega
      calc den * Wkn + Wkn = (den + 1) * Wkn := by ring
        _ = nR * Wkn := by rw [this]
    have hlt_T : nR * Wkn + den < T_eff := by cases useF1e <;> simp at hpeel_p <;> omega
    dsimp only [Nu]; omega
  have hcore : ∃ K : Finset (Fin aR ⊕ Fin bR), 3 ≤ K.card ∧
      (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      phi1 K u ≤ den * bipEdgesIn R K ∧
      ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card := by
    obtain ⟨K, hK3, hKc, hK2c, hKphi, hKdeg⟩ :=
      htp.1 den aR bR (Nu - den * Wkn) hden_pos hden_lt_umin h1_aR R hRb u hu_ge hphi_univ
    have hWmul : den * Wkn + Wkn = nR * Wkn := by
      have : den + 1 = nR := by omega
      calc den * Wkn + Wkn = (den + 1) * Wkn := by ring
        _ = nR * Wkn := by rw [this]
    exact ⟨K, hK3, hKc, hK2c, hKphi, fun v hv => by
      have h1 := hKdeg v hv
      have h2 : den * (delta - 1) ≤ Nu - den * Wkn := by
        have h3 : den * (delta - 1) ≤ T_eff - nR * Wkn := by cases useF1e <;> simp at hpeel_p <;> omega
        dsimp only [Nu]; omega
      have h3 : den * (delta - 1) < den * (K.filter (R.Adj v)).card := lt_of_le_of_lt h2 h1
      have h4 : delta - 1 < (K.filter (R.Adj v)).card := (Nat.mul_lt_mul_left (by omega)).mp h3
      omega⟩
  obtain ⟨K, hK3, hKc, hK2c, hKphi, hKdeg⟩ := hcore
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, hdegH, _, _⟩ := extract_bip_sub R hRb K
  let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  change K.card = KA.card + KY.card at hKcard
  have hKL_eq : KA.card = (K.filter (·.isLeft)).card :=
    Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.2, rfl⟩)
      (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by rw [Finset.mem_filter] at hv; cases v with | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩ | inr _ => cases hv.2)
  have hKR_eq : KY.card = (K.filter (·.isRight)).card :=
    Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => by rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.2, rfl⟩)
      (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by rw [Finset.mem_filter] at hv; cases v with | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩ | inl _ => cases hv.2)
  have hKA_le : KA.card ≤ aR := (Finset.card_le_univ _).trans (by simp)
  have hKY_le : KY.card ≤ bR := (Finset.card_le_univ _).trans (by simp)
  have hKA_pos : 0 < KA.card := by
    by_contra h0; have h0' : KA.card = 0 := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    obtain ⟨w, hw_adj⟩ := Finset.card_pos.mp (by have := hKdeg v hv; omega : 0 < (K.filter (R.Adj v)).card)
    rw [Finset.mem_filter] at hw_adj
    rcases hRb v w hw_adj.2 with ⟨hl, _⟩ | ⟨_, hl⟩
    · cases v with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩) (by omega) | inr _ => cases hl
    · cases w with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj.1⟩⟩) (by omega) | inr _ => cases hl
  have hKY_pos : 0 < KY.card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hKA_pos
    have hx0K := (Finset.mem_filter.mp hx0).2
    obtain ⟨w, hw_adj⟩ := Finset.card_pos.mp (by have := hKdeg (Sum.inl x0) hx0K; omega : 0 < (K.filter (R.Adj (Sum.inl x0))).card)
    rw [Finset.mem_filter] at hw_adj
    rcases hRb _ _ hw_adj.2 with ⟨_, hr⟩ | ⟨hr, _⟩
    · cases w with | inl _ => cases hr | inr y => exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj.1⟩⟩
    · cases hr
  have hKA_ge : delta ≤ KA.card := by
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hKY_pos
    have hdy := hKdeg (Sum.inr y0) (Finset.mem_filter.mp hy0).2
    have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
      rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩; cases hl; exact hl
    exact hdy.trans ((Finset.card_le_card hsub).trans_eq hKL_eq.symm)
  have hKY_ge : delta ≤ KY.card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hKA_pos
    have hdx := hKdeg (Sum.inl x0) (Finset.mem_filter.mp hx0).2
    have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
      rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩; exact hr; cases hr
    exact hdx.trans ((Finset.card_le_card hsub).trans_eq hKR_eq.symm)
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  have hHdeg : ∀ v : Fin KA.card ⊕ Fin KY.card, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card := by
    intro v; rw [hdegH v]; exact hKdeg (emb v).val (emb v).2
  have hHfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H) := by
    intro k hk ⟨embC⟩
    let hom : H →g R := { toFun := fun z => (emb z).val, map_rel' := fun h => (hadj _ _).mp h }
    have hinj : Function.Injective hom := fun x y h => emb.injective (Subtype.ext h)
    exact hRfree k hk ⟨⟨⟨hom ∘ embC.toHom, fun h => hom.map_rel (embC.toHom.map_rel h)⟩, hinj.comp embC.injective⟩⟩
  have heK_le : bipEdgesIn R K ≤ jacksonBound m KA.card KY.card := by
    rw [hEeq]; exact hjvz.1 m KA.card KY.card (by omega) H hHb hHfree
  have hphi_lower : (KA.card + KY.card - 1) * Nu ≤ den * (bipEdgesIn R K + ∑ v ∈ K, wc v) := by
    unfold phi1 at hKphi
    have hsumK : (∑ v ∈ K, u v) + den * (∑ v ∈ K, wc v) = K.card * Nu := by
      have hWmul : den * Wkn + Wkn = nR * Wkn := by
        have : den + 1 = nR := by omega
        calc den * Wkn + Wkn = (den + 1) * Wkn := by ring
          _ = nR * Wkn := by rw [this]
      have hlt_T : nR * Wkn ≤ T_eff := by cases useF1e <;> simp at hpeel_p <;> omega
      have h1 : ∀ v ∈ K, u v + den * wc v = Nu := fun v _ => by
        dsimp only [u]; have := hwc_le v; have : den * wc v ≤ den * Wkn := Nat.mul_le_mul_left den this
        dsimp only [Nu]; omega
      calc (∑ v ∈ K, u v) + den * (∑ v ∈ K, wc v) = ∑ v ∈ K, (u v + den * wc v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ _v ∈ K, Nu := Finset.sum_congr rfl h1
        _ = K.card * Nu := by simp
    have hmax_le : (K.image u).max.getD 0 ≤ Nu := by
      cases hM : (K.image u).max with
      | bot => exact Nat.zero_le _
      | coe M =>
        dsimp only [Option.getD]
        have hm' := Finset.mem_of_max hM; rw [Finset.mem_image] at hm'
        obtain ⟨v, _, rfl⟩ := hm'; dsimp only [u]; omega
    have hmul : (KA.card + KY.card - 1) * Nu + Nu = K.card * Nu := by
      have : KA.card + KY.card - 1 + 1 = K.card := by omega
      calc (KA.card + KY.card - 1) * Nu + Nu = (KA.card + KY.card - 1 + 1) * Nu := by ring
        _ = K.card * Nu := by rw [this]
    rw [Nat.mul_add]; omega
  have hopp_paths : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
      ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
        ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
    intro x hx y hy hxL hyR hxy
    let x' := emb.symm ⟨x, hx⟩; let y' := emb.symm ⟨y, hy⟩
    have hne : x' ≠ y' := fun h => hxy.ne (congrArg Subtype.val (emb.symm.injective h))
    obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by dsimp only [KA, KY] at *; omega) x' y' hne
    have hodd : ℓ % 2 = 1 := by
      obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
      have hpar := bip_walk_parity hHb P0
      have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
      have hy'L : y'.isLeft = false := by
        have hyL : y.isLeft = false := by cases y <;> simp at hyR ⊢
        cases hyc : y'.isLeft
        · rfl
        · exfalso; have := (hisL y').mpr hyc; simp [y', hyL] at this
      have hne0 : ℓ % 2 ≠ 0 := by intro h0; have := hpar.mpr (by rw [hP0l]; omega); rw [hx'L, hy'L] at this; cases this
      omega
    let l0 := (ℓ + 1) / 2
    have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
      intro j hj; obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
      have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
      have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
      exact ⟨Q.copy he1 he2, by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
    have hl0_hi : l0 + delta - 2 ≤ m - 1 := by
      by_contra hbig; obtain ⟨P, hPp, hPl⟩ := hpaths (delta - 2) (by omega)
      exact hRfree (l0 + (delta - 2)) (by omega) (cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) P hPp hPl)
    exact ⟨l0, by omega, hl0_hi, hpaths⟩
  have hopp_K := hoj_prop K hopp_paths
  have hKA_ne : (K.filter (·.isLeft)).Nonempty := Finset.card_pos.mp (by rw [← hKL_eq]; exact hKA_pos)
  have hKY_ne : (K.filter (·.isRight)).Nonempty := Finset.card_pos.mp (by rw [← hKR_eq]; exact hKY_pos)
  have hclose_b2 : ∀ (eK : ℕ), bipEdgesIn R K ≤ eK →
      checkB2JointLt KA.card KY.card delta W1 W2 Wkn den (eK + addK) ((KA.card + KY.card - 1) * Nu) oj1 oj2 = true → False := by
    intro eK heK hchk
    obtain ⟨a1, a2, y1, y2, ha1, ha2, hy1, hy2, hsw⟩ :=
      exists_b2_joint_bound (Wkn := Wkn) hRb (fun v _ => hw v) hKdeg (by omega) oj1 oj2
        (fun x hx y hy hxL hyR hxy => (hopp_K x hx y hy hxL hyR hxy).1)
        (fun x hx y hy hxL hyR hxy => (hopp_K x hx y hy hxL hyR hxy).2)
        hKA_ne hKY_ne
    rw [← hKL_eq, ← hKR_eq] at hsw
    unfold checkB2JointLt at hchk
    have h1 := List.all_eq_true.mp hchk a1 (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 a2 (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 y1 (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp h3 y2 (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at h4
    have hwc_leK := hwc_K K
    have hmul : den * (bipEdgesIn R K + ∑ v ∈ K, wc v) ≤ den * ((eK + addK) +
        (delta * min (min (a1 + a2) Wkn) (min (min W1 (oj1.getD y1 0) + min W2 (oj2.getD y2 0)) Wkn) +
         (KA.card - delta) * min (a1 + a2) Wkn +
         delta * min (min (y1 + y2) Wkn) (min (min W1 (oj1.getD a1 0) + min W2 (oj2.getD a2 0)) Wkn) +
         (KY.card - delta) * min (y1 + y2) Wkn)) :=
      Nat.mul_le_mul_left den (by omega)
    exact not_le_of_gt (by exact h4) (hphi_lower.trans hmul)
  have hsw_bp : (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤
      b2Pig1Val W1 KA.card KY.card delta thr1 oj1 + b2Pig1Val W2 KA.card KY.card delta thr2 oj2 := by
    have hsum_split : (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤ (∑ v ∈ K, w1 v) + (∑ v ∈ K, w2 v) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun v _ => min_le_left _ _
    have hoj1_sym : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w1 y ≤ oj1.getD (w1 x) 0 := fun x hx y hy hxy => by
      rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
      · exact (hopp_K x hx y hy hxl hyr hxy).1.1
      · exact (hopp_K y hy x hx hyl hxr hxy.symm).1.2
    have hoj2_sym : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w2 y ≤ oj2.getD (w2 x) 0 := fun x hx y hy hxy => by
      rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
      · exact (hopp_K x hx y hy hxl hyr hxy).2.1
      · exact (hopp_K y hy x hx hyl hxr hxy.symm).2.2
    have hp1A : ((K.filter (·.isLeft)).filter fun v => thr1 ≤ w1 v).card ≤ (K.filter (·.isRight)).card / delta := by
      have h := pig_disjoint_card hRb hKdeg (fun x _ y _ hxy hs ⟨z, _, h1, h2⟩ => hpig1 x y hxy hs ⟨z, h1, h2⟩) true
      have heq1 : (K.filter fun v => v.isLeft == true) = K.filter (·.isLeft) := by ext v; simp
      have heq2 : (K.filter fun v => v.isLeft == !true) = K.filter (·.isRight) := by ext v; cases v <;> simp
      rw [heq1, heq2] at h; exact (Nat.le_div_iff_mul_le (by omega)).mpr h
    have hp1Y : ((K.filter (·.isRight)).filter fun v => thr1 ≤ w1 v).card ≤ (K.filter (·.isLeft)).card / delta := by
      have h := pig_disjoint_card hRb hKdeg (fun x _ y _ hxy hs ⟨z, _, h1, h2⟩ => hpig1 x y hxy hs ⟨z, h1, h2⟩) false
      have heq1 : (K.filter fun v => v.isLeft == false) = K.filter (·.isRight) := by ext v; cases v <;> simp
      have heq2 : (K.filter fun v => v.isLeft == !false) = K.filter (·.isLeft) := by ext v; simp
      rw [heq1, heq2] at h; exact (Nat.le_div_iff_mul_le (by omega)).mpr h
    have hp2A : ((K.filter (·.isLeft)).filter fun v => thr2 ≤ w2 v).card ≤ (K.filter (·.isRight)).card / delta := by
      have h := pig_disjoint_card hRb hKdeg (fun x _ y _ hxy hs ⟨z, _, h1, h2⟩ => hpig2 x y hxy hs ⟨z, h1, h2⟩) true
      have heq1 : (K.filter fun v => v.isLeft == true) = K.filter (·.isLeft) := by ext v; simp
      have heq2 : (K.filter fun v => v.isLeft == !true) = K.filter (·.isRight) := by ext v; cases v <;> simp
      rw [heq1, heq2] at h; exact (Nat.le_div_iff_mul_le (by omega)).mpr h
    have hp2Y : ((K.filter (·.isRight)).filter fun v => thr2 ≤ w2 v).card ≤ (K.filter (·.isLeft)).card / delta := by
      have h := pig_disjoint_card hRb hKdeg (fun x _ y _ hxy hs ⟨z, _, h1, h2⟩ => hpig2 x y hxy hs ⟨z, h1, h2⟩) false
      have heq1 : (K.filter fun v => v.isLeft == false) = K.filter (·.isRight) := by ext v; cases v <;> simp
      have heq2 : (K.filter fun v => v.isLeft == !false) = K.filter (·.isLeft) := by ext v; simp
      rw [heq1, heq2] at h; exact (Nat.le_div_iff_mul_le (by omega)).mpr h
    have hb1 := b2_pig_bound_1 hRb (fun v => (hw v).1) (by omega) hthr1 hKdeg hKA_ne hKY_ne oj1 hoj1_sym hp1A hp1Y
    have hb2 := b2_pig_bound_1 hRb (fun v => (hw v).2) (by omega) hthr2 hKdeg hKA_ne hKY_ne oj2 hoj2_sym hp2A hp2Y
    rw [← hKL_eq, ← hKR_eq] at hb1 hb2
    exact hsum_split.trans (add_le_add hb1 hb2)
  have hbox := List.all_eq_true.mp (List.all_eq_true.mp harith (KA.card - delta) (List.mem_range.mpr (by omega)))
    (KY.card - delta) (List.mem_range.mpr (by omega))
  have hka_eq : delta + (KA.card - delta) = KA.card := by omega
  have hky_eq : delta + (KY.card - delta) = KY.card := by omega
  simp only [hka_eq, hky_eq] at hbox
  by_cases hmin : min KA.card KY.card ≤ m - 1
  · rw [if_pos hmin] at hbox
    have hsame_K : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
        w1 y ≤ st1.getD (w1 x) 0 ∧ w2 y ≤ st2.getD (w2 x) 0 := by
      intro x hx y hy hxy hsame
      let x' := emb.symm ⟨x, hx⟩; let y' := emb.symm ⟨y, hy⟩
      have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (emb.symm.injective h))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by dsimp only [KA, KY] at *; omega) x' y' hne'
      have hx'y' : x'.isLeft = y'.isLeft := by
        cases h1 : x'.isLeft <;> cases h2 : y'.isLeft <;> simp
        · exfalso; have h2' := (hisL y').mpr h2; simp [y'] at h2'
          have h1' : x.isLeft = true := by rw [hsame]; exact h2'
          have := (hisL x').mp (by simp [x', h1']); rw [h1] at this; cases this
        · exfalso; have h1' := (hisL x').mpr h1; simp [x'] at h1'
          have h2' : y.isLeft = true := by rw [← hsame]; exact h1'
          have := (hisL y').mp (by simp [y', h2']); rw [h2] at this; cases this
      have heven : ℓ % 2 = 0 := by
        obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
        have hpar := (bip_walk_parity hHb P0).mp hx'y'; rw [hP0l] at hpar; omega
      let l0 := ℓ / 2
      have hl0_hi : l0 ≤ m - delta + 1 := by
        obtain ⟨Pmax, hPp, hPl⟩ := hPex (delta - 2) (by omega)
        have hwl := walk_len_le_two_sides hHb Pmax hPp
        cases hxL : x'.isLeft
        · have hxr : x'.isRight = true := by cases hx' : x' <;> simp [hx'] at hxL ⊢
          have hyL : y'.isLeft = false := by rw [← hx'y', hxL]
          have hyr : y'.isRight = true := by cases hy' : y' <;> simp [hy'] at hyL ⊢
          have ⟨h1, h2⟩ := hwl.2.1 hxr hyr; dsimp only [KA, KY] at *; omega
        · have hyL : y'.isLeft = true := by rw [← hx'y', hxL]
          have ⟨h1, h2⟩ := hwl.1 hxL hyL; dsimp only [KA, KY] at *; omega
      have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) := by
        intro j hj; obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
        have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
        have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
        exact ⟨Q.copy he1 he2, by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
      exact ⟨same_trade_of_table (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) st1 hst1_chk hxy hsame (by have := (hw x).1; omega) l0 (by omega) hl0_hi (by omega) hpaths,
             same_trade_of_table (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) st2 hst2_chk hxy hsame (by have := (hw x).2; omega) l0 (by omega) hl0_hi (by omega) hpaths⟩
    have hopp_all_K : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight →
        (w1 y ≤ oa1.getD (w1 x) 0 ∧ w1 x ≤ oa1.getD (w1 y) 0) ∧
        (w2 y ≤ oa2.getD (w2 x) 0 ∧ w2 x ≤ oa2.getD (w2 y) 0) := by
      intro x hx y hy hxL hyR
      let x' := emb.symm ⟨x, hx⟩; let y' := emb.symm ⟨y, hy⟩
      have hne' : x' ≠ y' := fun h => by have h1 : x = y := congrArg Subtype.val (emb.symm.injective h); subst h1; cases x <;> simp at hxL hyR
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by dsimp only [KA, KY] at *; omega) x' y' hne'
      have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
      have hy'L : y'.isLeft = false := by
        have hyL : y.isLeft = false := by cases y <;> simp at hyR ⊢
        cases hyc : y'.isLeft
        · rfl
        · exfalso; have := (hisL y').mpr hyc; simp [y', hyL] at this
      have hodd : ℓ % 2 = 1 := by
        obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
        have hpar := bip_walk_parity hHb P0
        have hne0 : ℓ % 2 ≠ 0 := by intro h0; have := hpar.mpr (by rw [hP0l]; omega); rw [hx'L, hy'L] at this; cases this
        omega
      let l0 := (ℓ + 1) / 2
      have hl0_hi : l0 ≤ m - delta + 1 := by
        obtain ⟨Pmax, hPp, hPl⟩ := hPex (delta - 2) (by omega)
        have ⟨h1, h2⟩ := (walk_len_le_two_sides hHb Pmax hPp).2.2 (by rw [hx'L, hy'L]; decide); dsimp only [KA, KY] at *; omega
      have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
        intro j hj; obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
        have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
        have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
        exact ⟨Q.copy he1 he2, by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
      exact ⟨opp_trade_of_table (fun v => (hw v).1) (fun u v h1 h2 => (htrade_opp u v h1 h2).1) oa1 hoa1_chk hxL hyR
              (by have := (hw x).1; omega) (by have := (hw y).1; omega) (fun h => by cases h) l0 (by omega) hl0_hi (by omega) hpaths,
             opp_trade_of_table (fun v => (hw v).2) (fun u v h1 h2 => (htrade_opp u v h1 h2).2) oa2 hoa2_chk hxL hyR
              (by have := (hw x).2; omega) (by have := (hw y).2; omega) (fun h => by cases h) l0 (by omega) hl0_hi (by omega) hpaths⟩
    have hc1_eval : ∀ (st1b st2b : List ℕ),
        (KA.card ≤ KY.card → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isRight → y.isRight → w1 y ≤ st1b.getD (w1 x) 0 ∧ w2 y ≤ st2b.getD (w2 x) 0) →
        (KY.card < KA.card → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft → y.isLeft → w1 y ≤ st1b.getD (w1 x) 0 ∧ w2 y ≤ st2b.getD (w2 x) 0) →
        (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤ c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn st1 st1b oa1 st2 st2b oa2 :=
      fun st1b st2b hR_b hL_b => c1_sides_bound hw hKL_eq hKR_eq hKcard hKA_ne hKY_ne st1 st1b oa1 st2 st2b oa2 hsame_K hopp_all_K hR_b hL_b
    by_cases hfast : decide (den * (KA.card * KY.card + (min (c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn st1 st1 oa1 st2 st2 oa2)
        (b2Pig1Val W1 KA.card KY.card delta thr1 oj1 + b2Pig1Val W2 KA.card KY.card delta thr2 oj2) + addK)) < (KA.card + KY.card - 1) * Nu) = true
    · have heK' : bipEdgesIn R K ≤ KA.card * KY.card := by unfold jacksonBound at heK_le; rw [if_pos hmin] at heK_le; exact heK_le
      rw [decide_eq_true_eq] at hfast
      have hsw_c1 := hc1_eval st1 st2
        (fun _ x hx y hy hne hxR hyR => hsame_K x hx y hy hne (by cases x <;> cases y <;> simp at hxR hyR ⊢))
        (fun _ x hx y hy hne hxL hyL => hsame_K x hx y hy hne (by rw [hxL, hyL]))
      have hwc_leK := hwc_K K
      have hmul := Nat.mul_le_mul_left den (Nat.add_le_add heK' (hwc_leK.trans (Nat.add_le_add_right (le_min hsw_c1 hsw_bp) addK)))
      omega
    · rw [if_neg hfast] at hbox
      by_cases hzh : useZH = true
      · subst hzh; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbox
        have he_le : bipEdgesIn R K ≤ min KA.card KY.card * max KA.card KY.card := by
          have : min KA.card KY.card * max KA.card KY.card = KA.card * KY.card := by
            by_cases h : KA.card ≤ KY.card
            · rw [min_eq_left h, max_eq_right h]
            · rw [min_eq_right (by omega), max_eq_left (by omega), mul_comm]
          rw [this]; unfold jacksonBound at heK_le; rw [if_pos hmin] at heK_le; exact heK_le
        rw [Bool.and_eq_true] at hbox
        let sw0 := min (c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn st1 st1 oa1 st2 st2 oa2)
            (b2Pig1Val W1 KA.card KY.card delta thr1 oj1 + b2Pig1Val W2 KA.card KY.card delta thr2 oj2) + addK
        let e_lo := if ((KA.card + KY.card - 1) * Nu - 1) / den ≤ sw0 then 0 else min (min KA.card KY.card * max KA.card KY.card + 1) (((KA.card + KY.card - 1) * Nu - 1) / den - sw0 + 1)
        by_cases hlt_elo : bipEdgesIn R K < e_lo
        · have h1 : (if e_lo = 0 then true else decide (den * ((e_lo - 1) + sw0) < (KA.card + KY.card - 1) * Nu)) = true := hbox.1
          rw [if_neg (by omega), decide_eq_true_eq] at h1
          have hsw_c1 := hc1_eval st1 st2
            (fun _ x hx y hy hne hxR hyR => hsame_K x hx y hy hne (by cases x <;> cases y <;> simp at hxR hyR ⊢))
            (fun _ x hx y hy hne hxL hyL => hsame_K x hx y hy hne (by rw [hxL, hyL]))
          have hwc_leK := hwc_K K
          have hle_e : bipEdgesIn R K ≤ e_lo - 1 := by omega
          have hmul := Nat.mul_le_mul_left den (Nat.add_le_add hle_e (hwc_leK.trans (Nat.add_le_add_right (le_min hsw_c1 hsw_bp) addK)))
          dsimp only [sw0] at h1; omega
        · have helo_le : e_lo ≤ min KA.card KY.card * max KA.card KY.card + 1 := by dsimp only [e_lo]; split_ifs <;> omega
          have hbox2 : (List.range (min KA.card KY.card * max KA.card KY.card + 1 - e_lo)).all (fun de =>
              let e := e_lo + de;
              let kk := bestZhKk (min KA.card KY.card) delta (max KA.card KY.card) (min KA.card KY.card * max KA.card KY.card - e);
              let s1b := if kk == 0 then st1 else listMin st1 (zh1s.getD kk []);
              let s2b := if kk == 0 then st2 else listMin st2 (zh2s.getD kk []);
              let sw_e := min (c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn st1 s1b oa1 st2 s2b oa2)
                  (b2Pig1Val W1 KA.card KY.card delta thr1 oj1 + b2Pig1Val W2 KA.card KY.card delta thr2 oj2) + addK;
              decide (den * (e + sw_e) < (KA.card + KY.card - 1) * Nu) ||
              checkB2JointLt KA.card KY.card delta W1 W2 Wkn den (e + addK) ((KA.card + KY.card - 1) * Nu) oj1 oj2) = true := hbox.2
          have he_chk := List.all_eq_true.mp hbox2 (bipEdgesIn R K - e_lo) (List.mem_range.mpr (by omega))
          have hadd_e : e_lo + (bipEdgesIn R K - e_lo) = bipEdgesIn R K := by omega
          rw [hadd_e] at he_chk
          let kk := bestZhKk (min KA.card KY.card) delta (max KA.card KY.card) (min KA.card KY.card * max KA.card KY.card - bipEdgesIn R K)
          have hsw_c1 : (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤
              c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn
                st1 (if kk == 0 then st1 else listMin st1 (zh1s.getD kk [])) oa1
                st2 (if kk == 0 then st2 else listMin st2 (zh2s.getD kk [])) oa2 := by
            rcases bestZhKk_ok (min KA.card KY.card) delta (max KA.card KY.card) (min KA.card KY.card * max KA.card KY.card - bipEdgesIn R K) with hk0 | ⟨hk1, hks, hzhc⟩
            · change kk = 0 at hk0; simp only [hk0, beq_self_eq_true, ↓reduceIte]
              exact hc1_eval st1 st2
                (fun _ x hx y hy hne hxR hyR => hsame_K x hx y hy hne (by cases x <;> cases y <;> simp at hxR hyR ⊢))
                (fun _ x hx y hy hne hxL hyL => hsame_K x hx y hy hne (by rw [hxL, hyL]))
            · change 1 ≤ kk at hk1; change kk ≤ min KA.card KY.card at hks
              change zhCheckOk (min KA.card KY.card) delta (max KA.card KY.card) (min KA.card KY.card * max KA.card KY.card - bipEdgesIn R K) (min KA.card KY.card - kk) = true at hzhc
              have hk_ne : (kk == 0) = false := beq_false_of_ne (by omega)
              simp only [hk_ne, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hz1l, hz2l, hz1c, hz2c⟩ := hzh_ok rfl kk hk1 (by omega)
              refine hc1_eval _ _ (fun hle x hx y hy hne hxR hyR => ?_) (fun hlt x hx y hy hne hxL hyL => ?_)
              · have hbase := hsame_K x hx y hy hne (by cases x <;> cases y <;> simp at hxR hyR ⊢)
                have hs_eq : min KA.card KY.card = KA.card := min_eq_left hle
                have hb_eq : max KA.card KY.card = KY.card := max_eq_right hle
                rw [hs_eq, hb_eq] at hzhc
                rw [hs_eq] at hks
                have hdegA : ∀ a : Fin KA.card, delta ≤ (Finset.univ.filter fun b : Fin KY.card => H.Adj (Sum.inl a) (Sum.inr b)).card := fun a => by
                  have h1 := hHdeg (Sum.inl a)
                  have heq : (Finset.univ.filter fun q => H.Adj (Sum.inl a) q).card = (Finset.univ.filter fun b : Fin KY.card => H.Adj (Sum.inl a) (Sum.inr b)).card := by
                    refine Finset.card_bij (fun q _ => match q with | Sum.inr b => b | Sum.inl _ => ⟨0, hKY_pos⟩) ?_ ?_ ?_
                    · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
                      | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
                      | inr b => exact ⟨Finset.mem_univ _, hq.2⟩
                    · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
                      | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr b1 => cases q2 with
                        | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                        | inr b2 => exact congrArg Sum.inr h
                    · intro b hb; rw [Finset.mem_filter] at hb; exact ⟨Sum.inr b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
                  omega
                have hdegB : ∀ b : Fin KY.card, delta ≤ (Finset.univ.filter fun a : Fin KA.card => H.Adj (Sum.inl a) (Sum.inr b)).card := fun b => by
                  have h1 := hHdeg (Sum.inr b)
                  have heq : (Finset.univ.filter fun q => H.Adj (Sum.inr b) q).card = (Finset.univ.filter fun a : Fin KA.card => H.Adj (Sum.inl a) (Sum.inr b)).card := by
                    refine Finset.card_bij (fun q _ => match q with | Sum.inl a => a | Sum.inr _ => ⟨0, hKA_pos⟩) ?_ ?_ ?_
                    · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
                      | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
                      | inl a => exact ⟨Finset.mem_univ _, hq.2.symm⟩
                    · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
                      | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hr, _⟩ | ⟨_, hr⟩ <;> cases hr
                      | inl a1 => cases q2 with
                        | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hr, _⟩ | ⟨_, hr⟩ <;> cases hr
                        | inl a2 => exact congrArg Sum.inl h
                    · intro a ha; rw [Finset.mem_filter] at ha; exact ⟨Sum.inl a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2.symm⟩, rfl⟩
                  omega
                have hpaths : ∀ j : ℕ, j < kk → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (1 + j) := by
                  intro j hj
                  let x' := emb.symm ⟨x, hx⟩; let y' := emb.symm ⟨y, hy⟩
                  have hx'R : x'.isRight = true := by
                    cases hc : x' with
                    | inl a => exfalso; have := (hisL (Sum.inl a)).mpr rfl; rw [← hc, emb.apply_symm_apply] at this; cases x <;> simp at this hxR
                    | inr b => rfl
                  have hy'R : y'.isRight = true := by
                    cases hc : y' with
                    | inl a => exfalso; have := (hisL (Sum.inl a)).mpr rfl; rw [← hc, emb.apply_symm_apply] at this; cases y <;> simp at this hyR
                    | inr b => rfl
                  cases hcx : x' with
                  | inl _ => simp [hcx] at hx'R
                  | inr b1 => cases hcy : y' with
                    | inl _ => simp [hcy] at hy'R
                    | inr b2 =>
                      have hbne : b1 ≠ b2 := fun h => hne (congrArg Subtype.val (emb.symm.injective (hcx.trans ((congrArg Sum.inr h).trans hcy.symm))))
                      obtain ⟨P, hPp, hPl⟩ := hzh KA.card KY.card delta (KA.card * KY.card - bipEdgesIn R K) (KA.card - kk)
                        hzhc H hHb hdegA hdegB (by rw [← hEeq]; omega) b1 b2 hbne (1 + j) (by omega) (by omega)
                      obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
                      have he1 : (emb (Sum.inr b1)).val = x := (congrArg (fun z => (emb z).val) hcx.symm).trans (congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩))
                      have he2 : (emb (Sum.inr b2)).val = y := (congrArg (fun z => (emb z).val) hcy.symm).trans (congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩))
                      exact ⟨Q.copy he1 he2, by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
                rw [listMin_getD _ _ _ (by have := (hw x).1; omega) (by have := (hw x).1; omega),
                    listMin_getD _ _ _ (by have := (hw x).2; omega) (by have := (hw x).2; omega)]
                exact ⟨le_min hbase.1 (same_trade_of_table (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) _ hz1c hne (by cases x <;> cases y <;> simp at hxR hyR ⊢) (by have := (hw x).1; omega) 1 (le_refl _) (le_refl _) (by omega) hpaths),
                       le_min hbase.2 (same_trade_of_table (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) _ hz2c hne (by cases x <;> cases y <;> simp at hxR hyR ⊢) (by have := (hw x).2; omega) 1 (le_refl _) (le_refl _) (by omega) hpaths)⟩
              · have hbase := hsame_K x hx y hy hne (by rw [hxL, hyL])
                have hs_eq : min KA.card KY.card = KY.card := min_eq_right (by omega)
                have hb_eq : max KA.card KY.card = KA.card := max_eq_left (by omega)
                rw [hs_eq, hb_eq] at hzhc
                rw [hs_eq] at hks
                let H' : SimpleGraph (Fin KY.card ⊕ Fin KA.card) := H.comap Sum.swap
                have hH'b : ∀ u v, H'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
                  rcases hHb _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp at h1 h2 ⊢
                have hE' : (Finset.univ.filter fun p : Fin KY.card × Fin KA.card => H'.Adj (Sum.inl p.1) (Sum.inr p.2)).card = bipEdgesIn R K := by
                  rw [hEeq]
                  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
                  · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.symm⟩
                  · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
                  · intro p hp; rw [Finset.mem_filter] at hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.symm⟩, rfl⟩
                have hdegA' : ∀ b : Fin KY.card, delta ≤ (Finset.univ.filter fun a : Fin KA.card => H'.Adj (Sum.inl b) (Sum.inr a)).card := fun b => by
                  have h1 := hHdeg (Sum.inr b)
                  have heq : (Finset.univ.filter fun q => H.Adj (Sum.inr b) q).card = (Finset.univ.filter fun a : Fin KA.card => H'.Adj (Sum.inl b) (Sum.inr a)).card := by
                    refine Finset.card_bij (fun q _ => match q with | Sum.inl a => a | Sum.inr _ => ⟨0, hKA_pos⟩) ?_ ?_ ?_
                    · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
                      | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
                      | inl a => exact ⟨Finset.mem_univ _, hq.2⟩
                    · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
                      | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hr, _⟩ | ⟨_, hr⟩ <;> cases hr
                      | inl a1 => cases q2 with
                        | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hr, _⟩ | ⟨_, hr⟩ <;> cases hr
                        | inl a2 => exact congrArg Sum.inl h
                    · intro a ha; rw [Finset.mem_filter] at ha; exact ⟨Sum.inl a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
                  omega
                have hdegB' : ∀ a : Fin KA.card, delta ≤ (Finset.univ.filter fun b : Fin KY.card => H'.Adj (Sum.inl b) (Sum.inr a)).card := fun a => by
                  have h1 := hHdeg (Sum.inl a)
                  have heq : (Finset.univ.filter fun q => H.Adj (Sum.inl a) q).card = (Finset.univ.filter fun b : Fin KY.card => H'.Adj (Sum.inl b) (Sum.inr a)).card := by
                    refine Finset.card_bij (fun q _ => match q with | Sum.inr b => b | Sum.inl _ => ⟨0, hKY_pos⟩) ?_ ?_ ?_
                    · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
                      | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
                      | inr b => exact ⟨Finset.mem_univ _, hq.2.symm⟩
                    · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
                      | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr b1 => cases q2 with
                        | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                        | inr b2 => exact congrArg Sum.inr h
                    · intro b hb; rw [Finset.mem_filter] at hb; exact ⟨Sum.inr b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2.symm⟩, rfl⟩
                  omega
                have hpaths : ∀ j : ℕ, j < kk → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (1 + j) := by
                  intro j hj
                  let x' := emb.symm ⟨x, hx⟩; let y' := emb.symm ⟨y, hy⟩
                  have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
                  have hy'L : y'.isLeft = true := (hisL y').mp (by simp [y', hyL])
                  cases hcx : x' with
                  | inr _ => simp [hcx] at hx'L
                  | inl a1 => cases hcy : y' with
                    | inr _ => simp [hcy] at hy'L
                    | inl a2 =>
                      have hane : a1 ≠ a2 := fun h => hne (congrArg Subtype.val (emb.symm.injective (hcx.trans ((congrArg Sum.inl h).trans hcy.symm))))
                      obtain ⟨P, hPp, hPl⟩ := hzh KY.card KA.card delta (KY.card * KA.card - bipEdgesIn R K) (KY.card - kk)
                        hzhc H' hH'b hdegA' hdegB' (by change KY.card * KA.card ≤ (Finset.univ.filter fun p : Fin KY.card × Fin KA.card => H'.Adj (Sum.inl p.1) (Sum.inr p.2)).card + (KY.card * KA.card - bipEdgesIn R K); rw [hE']; omega) a1 a2 hane (1 + j) (by omega) (by omega)
                      let swHom : H' →g H := { toFun := Sum.swap, map_rel' := fun h => h }
                      have hswInj : Function.Injective swHom := fun u v h => by change Sum.swap u = Sum.swap v at h; cases u <;> cases v <;> simp at h ⊢ <;> exact h
                      let P0 : H.Walk (Sum.inl a1) (Sum.inl a2) := P.map swHom
                      have hP0p : P0.IsPath := hPp.map hswInj
                      obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P0 hP0p
                      have he1 : (emb (Sum.inl a1)).val = x := (congrArg (fun z => (emb z).val) hcx.symm).trans (congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩))
                      have he2 : (emb (Sum.inl a2)).val = y := (congrArg (fun z => (emb z).val) hcy.symm).trans (congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩))
                      exact ⟨Q.copy he1 he2, by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, show P0.length = P.length from Walk.length_map swHom P, hPl]⟩
                rw [listMin_getD _ _ _ (by have := (hw x).1; omega) (by have := (hw x).1; omega),
                    listMin_getD _ _ _ (by have := (hw x).2; omega) (by have := (hw x).2; omega)]
                exact ⟨le_min hbase.1 (same_trade_of_table (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) _ hz1c hne (by rw [hxL, hyL]) (by have := (hw x).1; omega) 1 (le_refl _) (le_refl _) (by omega) hpaths),
                       le_min hbase.2 (same_trade_of_table (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) _ hz2c hne (by rw [hxL, hyL]) (by have := (hw x).2; omega) 1 (le_refl _) (le_refl _) (by omega) hpaths)⟩
          have hwc_leK := hwc_K K
          rw [Bool.or_eq_true] at he_chk
          rcases he_chk with hmain | hb2
          · rw [decide_eq_true_eq] at hmain
            have hsw_tot : (∑ v ∈ K, wc v) ≤ min (c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn
                  st1 (if kk == 0 then st1 else listMin st1 (zh1s.getD kk [])) oa1
                  st2 (if kk == 0 then st2 else listMin st2 (zh2s.getD kk [])) oa2)
                  (b2Pig1Val W1 KA.card KY.card delta thr1 oj1 + b2Pig1Val W2 KA.card KY.card delta thr2 oj2) + addK :=
              hwc_leK.trans (Nat.add_le_add_right (le_min hsw_c1 hsw_bp) addK)
            have hmul : den * (bipEdgesIn R K + ∑ v ∈ K, wc v) ≤ den * (bipEdgesIn R K +
                (min (c1SidesVal (min KA.card KY.card) (max KA.card KY.card) W1 W2 Wkn
                  st1 (if kk == 0 then st1 else listMin st1 (zh1s.getD kk [])) oa1
                  st2 (if kk == 0 then st2 else listMin st2 (zh2s.getD kk [])) oa2)
                  (b2Pig1Val W1 KA.card KY.card delta thr1 oj1 + b2Pig1Val W2 KA.card KY.card delta thr2 oj2) + addK)) :=
              Nat.mul_le_mul_left den (Nat.add_le_add_left hsw_tot (bipEdgesIn R K))
            exact not_le_of_gt (by exact hmain) (hphi_lower.trans hmul)
          · exact hclose_b2 (bipEdgesIn R K) (le_refl _) hb2
      · have hzh0 : useZH = false := by cases useZH <;> simp at hzh ⊢
        subst hzh0; simp only [Bool.not_false, ↓reduceIte] at hbox
        have heK' : bipEdgesIn R K ≤ KA.card * KY.card := by unfold jacksonBound at heK_le; rw [if_pos hmin] at heK_le; exact heK_le
        exact hclose_b2 (KA.card * KY.card) heK' hbox
  · rw [if_neg hmin] at hbox
    exact close_r2_57_case2 hjvz hm5 hHb hH2c hHfree hHdeg hKA_pos hKY_pos hKA_ge hKY_ge (by intro hlt; exact hmin (Nat.le_sub_one_of_lt hlt)) (by omega)
      heK_le hphi_lower (hwc_K K) oj1 oj2 thr1 thr2 hsw_bp (hclose_b2 (jacksonBound m KA.card KY.card) heK_le) hbox
private lemma hoj_of_table57 {m d1 d2 aR bR W1 W2 delta : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧ w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧ w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y)))
    (oj1 oj2 : List ℕ) (h1 : W1 < oj1.length) (h2 : W2 < oj2.length)
    (hc1 : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) true oj1 = true)
    (hc2 : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) true oj2 = true) (hdel2 : 2 ≤ delta) :
    ∀ K : Finset (Fin aR ⊕ Fin bR),
      (∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
          ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) →
      ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
        (w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0) ∧
        (w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0) := by
  intro K hpaths x hx y hy hxL hyR hxy
  obtain ⟨l0, hl02, hl0hi, hP⟩ := hpaths x hx y hy hxL hyR hxy
  exact ⟨opp_trade_of_table (fun v => (hw v).1) (fun u v h1' h2' => (htrade_opp u v h1' h2').1) oj1 hc1 hxL hyR
          (by have := (hw x).1; omega) (by have := (hw y).1; omega) (fun _ => hxy) l0 hl02 (by omega) (by omega) hP,
         opp_trade_of_table (fun v => (hw v).2) (fun u v h1' h2' => (htrade_opp u v h1' h2').2) oj2 hc2 hxL hyR
          (by have := (hw x).2; omega) (by have := (hw y).2; omega) (fun _ => hxy) l0 hl02 (by omega) (by omega) hP⟩
private lemma hpig_of_2path {m d aR bR W thr : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT (m + d) d forb (w x))
    (st : List ℕ) (hst_len : W < st.length) (hst : checkSameTradeTable m d W 1 1 1 st = true)
    (hlt : ∀ a, thr ≤ a → a ≤ W → st.getD a 0 < thr) :
    ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∃ z, R.Adj x z ∧ R.Adj y z) → thr ≤ w x → ¬ (thr ≤ w y) := by
  intro x y hxy hs ⟨z, hxz, hyz⟩ hwx hwy
  have hP : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 := by
    refine ⟨Walk.cons hxz (Walk.cons hyz.symm Walk.nil), ?_, rfl⟩
    rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hxz.ne, hxy⟩, ⟨hyz.ne.symm, by simp⟩⟩
  have hle := same_trade_of_table hw hsame st hst hxy hs (by have := hw x; omega) 1 (le_refl _) (le_refl _) (le_refl _) (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact hP)
  have := hlt (w x) hwx (hw x); omega
private lemma hpig_triv {aR bR W : ℕ} {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W) :
    ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∃ z, R.Adj x z ∧ R.Adj y z) → W + 1 ≤ w x → ¬ (W + 1 ≤ w y) :=
  fun x _ _ _ _ h _ => by have := hw x; omega
private lemma hoj_ck_refine {m aR bR W delta : ℕ} (eC_gt : ℕ)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W) (hdel3 : 3 ≤ delta) (hdel4 : delta ≤ 4) (hm6 : 6 ≤ m) (hm8 : m ≤ 8)
    {eC : ℕ} (heC_gt : eC_gt < eC)
    (hedge : ∀ x y, R.Adj x y → (edgeCKVal m (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal m (w x) (w y))
    (hcross : ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
      (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
      eC ≤ crossGhlmCKVal m delta (w x) (w y))
    (oj_raw oj_new : List ℕ)
    (hchk : (List.range (W + 1)).all (fun a => (List.range (W + 1)).all (fun b =>
      if b ≤ oj_raw.getD a 0 ∧ edgeCKVal m a b ≠ 0 ∧ eC_gt < edgeCKVal m a b ∧ eC_gt < crossGhlmCKVal m delta a b
      then decide (b ≤ oj_new.getD a 0) else true)) = true)
    {x y : Fin aR ⊕ Fin bR} (hxy : R.Adj x y)
    (hraw : w y ≤ oj_raw.getD (w x) 0)
    (hl0 : ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ m - 1 ∧
      ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) :
    w y ≤ oj_new.getD (w x) 0 := by
  have he1 := hedge x y hxy
  obtain ⟨l0, hl02, hl0hi, hP⟩ := hl0
  have hc1 := hcross x y hxy l0 hl02 hl0hi fun ell h1 h2 => by
    obtain ⟨P, hPp, hPl⟩ := hP (ell - l0) (by omega); exact ⟨P, hPp, by omega⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr (by have := hw x; omega))) (w y) (List.mem_range.mpr (by have := hw y; omega))
  rw [if_pos ⟨hraw, he1.1, by omega, by omega⟩, decide_eq_true_eq] at h1
  exact h1
private lemma ok_br_b61113 : checkR2Arith57 6 1 3 113 4 3 0 9 8 2 3 false false [1, 1] [3, 3, 3, 2] [1, 1] [3, 3, 2, 1] [1, 1] [3, 3, 2, 1] [] [] = true := by decide
private lemma ok_br_b71123 : checkR2Arith57 7 2 3 168 4 5 0 11 10 3 3 false false [2, 2, 2] [3, 2, 2, 0] [2, 2, 1] [3, 2, 1, 0] [2, 2, 1] [3, 2, 1, 0] [] [] = true := by decide
private lemma ok_br_b71133 : checkR2Arith57 7 3 3 166 4 5 0 11 10 3 3 false false [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [] [] = true := by decide
private lemma ok_br_b71232 : checkR2Arith57 7 3 2 153 4 5 0 10 9 3 3 false false [3, 2, 2, 0] [2, 2, 2] [3, 2, 1, 0] [2, 2, 1] [3, 2, 1, 0] [2, 2, 1] [] [] = true := by decide
private lemma ok_br_b71233 : checkR2Arith57 7 3 3 157 5 4 0 10 9 3 4 false false [3, 3, 2, 1] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [] [] = true := by decide
private lemma ok_br_b71241 : checkR2Arith57 7 4 1 152 5 4 0 10 9 3 2 false false [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [] [] = true := by decide
private lemma ok_br_b71243 : checkR2Arith57 7 4 3 155 5 4 0 10 9 3 4 false false [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [] [] = true := by decide
private lemma ok_br_b51122 : checkR2Arith57 5 2 2 76 4 3 0 7 6 3 3 true true [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] = true := by decide
private lemma ok_br_b51222 : checkR2Arith57 5 2 2 65 4 3 0 6 5 3 3 true false [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] = true := by decide
private lemma ok_br_b61122_ll : checkR2Arith57 6 2 2 121 4 4 0 9 8 3 3 false false [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [] [] = true := by decide
private lemma ok_br_b61122_hl : checkR2Arith57 6 2 2 118 4 4 0 9 8 3 3 false false [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [] [] = true := by decide
private lemma ok_br_b61122_lh : checkR2Arith57 6 2 2 118 4 4 0 9 8 3 3 false false [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [] [] = true := by decide
private lemma ok_br_b61122_hh : checkR2Arith57 6 2 2 115 4 3 0 9 8 3 3 false false [2, 2, 2] [2, 2, 2] [2, 2, 2] [2, 2, 2] [2, 1, 0] [2, 1, 0] [] [] = true := by decide
private lemma ok_br_b61123_hh : checkR2Arith57 6 2 3 114 4 3 0 9 8 3 3 false false [2, 2, 2] [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] [2, 1, 0] [3, 2, 1, 0] [] [] = true := by decide
private lemma ok_br_b61133_lo : checkR2Arith57 6 3 3 116 4 4 0 9 8 3 3 true true [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] = true := by decide
private lemma ok_br_b61133_hh : checkR2Arith57 6 3 3 113 4 3 0 9 8 3 3 true false [3, 3, 3, 2] [3, 3, 3, 2] [3, 3, 2, 1] [3, 3, 2, 1] [3, 2, 1, 0] [3, 2, 1, 0] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] = true := by decide
private lemma ok_br_b61232_lo : checkR2Arith57 6 3 2 111 5 3 0 8 7 3 3 true false [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] = true := by decide
private lemma ok_br_b61232_hi : checkR2Arith57 6 3 2 108 5 3 0 8 7 3 3 true false [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 2, 1, 0] [2, 2, 2] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] = true := by decide
private lemma ok_br_b71114_ll : checkR2Arith57 7 1 4 178 5 4 0 11 10 2 3 false false [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [] [] = true := by decide
private lemma ok_br_b71114_hl : checkR2Arith57 7 1 4 166 5 4 0 11 10 2 3 false false [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [] [] = true := by decide
private lemma ok_br_b71114_lh : checkR2Arith57 7 1 4 174 5 4 0 11 10 2 3 false false [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 1, 0, 0, 0] [] [] = true := by decide
private lemma ok_br_b71114_hh : checkR2Arith57 7 1 4 162 5 3 0 11 10 2 3 false false [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 4, 4, 3, 2] [1, 1] [4, 3, 2, 1, 0] [] [] = true := by decide
private lemma ok_br_b71124_ll : checkR2Arith57 7 2 4 176 5 4 0 11 10 3 3 false false [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 2, 0, 0] [] [] = true := by decide
private lemma ok_br_b71124_hl : checkR2Arith57 7 2 4 172 5 4 0 11 10 3 3 false false [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 1, 0] [4, 2, 2, 0, 0] [] [] = true := by decide
private lemma ok_br_b71124_lh : checkR2Arith57 7 2 4 172 5 4 0 11 10 3 3 false false [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 1, 0, 0, 0] [] [] = true := by decide
private lemma ok_br_b71124_hh : checkR2Arith57 7 2 4 168 5 4 0 11 10 3 3 false false [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 1, 0] [4, 1, 0, 0, 0] [] [] = true := by decide
private lemma ok_br_b71134_ll : checkR2Arith57 7 3 4 174 5 4 0 11 10 3 3 true false [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71134_hl : checkR2Arith57 7 3 4 170 5 4 0 11 10 3 3 true false [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 1, 0, 0] [4, 2, 2, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71134_lh : checkR2Arith57 7 3 4 170 5 4 0 11 10 3 3 true false [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 1, 0, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71134_hh : checkR2Arith57 7 3 4 166 5 4 0 11 10 3 3 true false [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 1, 0, 0] [4, 1, 0, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71242_lo : checkR2Arith57 7 4 2 161 5 4 0 10 9 3 3 false false [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [] [] = true := by decide
private lemma ok_br_b71242_hi : checkR2Arith57 7 4 2 153 5 4 0 10 9 3 3 false false [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 1, 0, 0] [2, 2, 2] [] [] = true := by decide
private lemma ok_br_b71144_ll : checkR2Arith57 7 4 4 170 5 4 0 11 10 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by
  unfold checkR2Arith57; rw [Bool.and_eq_true]; refine ⟨by decide, List.all_eq_true.mpr fun ia hia => ?_⟩
  rw [List.mem_range] at hia; interval_cases ia <;> decide
private lemma ok_br_b71144_hl : checkR2Arith57 7 4 4 167 5 4 0 11 10 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 2, 2, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71144_lh : checkR2Arith57 7 4 4 167 5 4 0 11 10 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71144_hh_no44 : checkR2Arith57 7 4 4 166 5 4 0 11 10 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71144_hh_adj : checkR2Arith57 7 4 4 167 5 4 3 11 10 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71144_hh_isoA : checkR2Arith57 7 4 4 159 5 4 0 10 10 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma ok_br_b71144_hh_isoY : checkR2Arith57 7 4 4 159 5 4 0 11 9 3 3 true false [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] = true := by decide
private lemma kneser_sum_excess_side {m d1 d2 aR bR W1 W2 Wkn : ℕ}
    {w1 w2 : Fin aR ⊕ Fin bR → ℕ} {sideL : Bool}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (cls : List (List (ℕ × ℕ)))
    (hchk : checkKneserCliques m d1 d2 W1 W2 Wkn cls = true) :
    (∑ v ∈ Finset.univ.filter fun v : Fin aR ⊕ Fin bR => v.isLeft == sideL, (w1 v + w2 v)) ≤
    (∑ v ∈ Finset.univ.filter fun v : Fin aR ⊕ Fin bR => v.isLeft == sideL, min (w1 v + w2 v) Wkn) + cliqueExCap Wkn cls := by
  let T := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => v.isLeft == sideL
  unfold checkKneserCliques at hchk; rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcov, hcl_ok⟩
  have hcl_card : ∀ cl ∈ cls, (T.filter fun v => cl.contains (w1 v, w2 v)).card ≤ 1 := fun cl hclm =>
    Finset.card_le_one.mpr fun x hx y hy => by
      rw [Finset.mem_filter] at hx hy; by_contra hne
      have hsame : x.isLeft = y.isLeft := by
        have hx' := beq_iff_eq.mp (Finset.mem_filter.mp hx.1).2
        have hy' := beq_iff_eq.mp (Finset.mem_filter.mp hy.1).2; rw [hx', hy']
      have h1 := List.all_eq_true.mp hcl_ok cl hclm
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 (w1 x, w2 x) (List.contains_iff_mem.mp hx.2))
        (w1 y, w2 y) (List.contains_iff_mem.mp hy.2)
      rw [hkn x y hne hsame] at h2; cases h2
  have h1 : ∀ v ∈ T, (w1 v + w2 v - Wkn) ≤ (cls.map fun cl => if cl.contains (w1 v, w2 v) then cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0).sum := by
    intro v _
    by_cases hle : w1 v + w2 v ≤ Wkn
    · omega
    · have hcov_v := List.all_eq_true.mp (List.all_eq_true.mp hcov (w1 v) (List.mem_range.mpr (by have := (hw v).1; omega)))
        (w2 v) (List.mem_range.mpr (by have := (hw v).2; omega))
      rw [if_neg hle, List.any_eq_true] at hcov_v
      obtain ⟨cl, hclm, hclv⟩ := hcov_v
      have hle_fl : ∀ (L : List (ℕ × ℕ)) (init : ℕ) (p : ℕ × ℕ), p ∈ L → p.1 + p.2 - Wkn ≤ L.foldl (fun acc q => max acc (q.1 + q.2 - Wkn)) init := by
        intro L; induction L with
        | nil => intro _ _ hp; cases hp
        | cons hd tl ih =>
          intro init p hp; rcases List.mem_cons.mp hp with rfl | htl
          · have hinc : ∀ (L2 : List (ℕ × ℕ)) (u : ℕ), u ≤ L2.foldl (fun acc q => max acc (q.1 + q.2 - Wkn)) u := by
              intro L2; induction L2 with | nil => intro u; exact le_refl _ | cons _ t2 ih2 => intro u; exact (le_max_left _ _).trans (ih2 _)
            exact (le_max_right _ _).trans (hinc tl _)
          · exact ih _ p htl
      have hmem_m : (if cl.contains (w1 v, w2 v) then cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0) ∈
          (cls.map fun cl => if cl.contains (w1 v, w2 v) then cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0) :=
        List.mem_map.mpr ⟨cl, hclm, rfl⟩
      have hge := List.le_sum_of_mem hmem_m
      rw [if_pos hclv] at hge
      exact (hle_fl cl 0 (w1 v, w2 v) (List.contains_iff_mem.mp hclv)).trans hge
  have h2 : (∑ v ∈ T, (w1 v + w2 v - Wkn)) ≤ cliqueExCap Wkn cls := by
    calc (∑ v ∈ T, (w1 v + w2 v - Wkn))
        ≤ ∑ v ∈ T, (cls.map fun cl => if cl.contains (w1 v, w2 v) then cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0).sum :=
          Finset.sum_le_sum h1
      _ = (cls.map fun cl => ∑ v ∈ T, if cl.contains (w1 v, w2 v) then cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0).sum := by
          clear h1 hcl_card hcov hcl_ok
          induction cls with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; rw [Finset.sum_add_distrib, ih]
      _ ≤ (cls.map fun cl => cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0).sum := by
          have hstep : ∀ (L : List (List (ℕ × ℕ))), (∀ cl ∈ L, (T.filter fun v => cl.contains (w1 v, w2 v)).card ≤ 1) →
              (L.map fun cl => ∑ v ∈ T, if cl.contains (w1 v, w2 v) then cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0).sum ≤
              (L.map fun cl => cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons hd tl ih =>
              intro hc; simp only [List.map_cons, List.sum_cons]
              have hhd : (∑ v ∈ T, if hd.contains (w1 v, w2 v) then hd.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 else 0) ≤
                  hd.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
                have hhd_le := hc hd List.mem_cons_self
                calc _ ≤ 1 * hd.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 := Nat.mul_le_mul_right _ hhd_le
                  _ = _ := Nat.one_mul _
              exact Nat.add_le_add hhd (ih fun cl hcl => hc cl (List.mem_cons_of_mem _ hcl))
          exact hstep cls hcl_card
  have hadd : (∑ v ∈ T, (w1 v + w2 v)) = (∑ v ∈ T, min (w1 v + w2 v) Wkn) + (∑ v ∈ T, (w1 v + w2 v - Wkn)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by omega
  dsimp only [T] at h2 hadd; omega
private lemma sum_wc_of_kneser {m d1 d2 aR bR W1 W2 Wkn : ℕ}
    {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (cls : List (List (ℕ × ℕ)))
    (hcls : checkKneserCliques m d1 d2 W1 W2 Wkn cls = true) :
    (∑ v : Fin aR ⊕ Fin bR, (w1 v + w2 v)) ≤ (∑ v : Fin aR ⊕ Fin bR, min (w1 v + w2 v) Wkn) + 2 * cliqueExCap Wkn cls :=
  sum_w_le_kneser_cliques hw hkn cls hcls Finset.univ
private lemma close_R2_box_5_1_1_2_2 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 7 ⊕ Fin 6))
    (w1 w2 : Fin 7 ⊕ Fin 6 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 2 ∧ w2 v ≤ 2)
    (heC1 : eC1 ≤ svBoundMicro 5 1 2)
    (heC2 : eC2 ≤ svBoundMicro 5 1 2)
    (he12 : e12 ≤ e12Micro 5 1 1 2 2)
    (hm5_11 : 5 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 5 - 1) * (4 * 5 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 5 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 5 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 5 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 5 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 5 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 5 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 5 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 5 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 5 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 5 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 5 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 5 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 1 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (5 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (5 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 1 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (5 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (5 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 1 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (5 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (5 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (5 + 1) 1 (fun r => forb ((5 + 1 - r) % (5 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 1 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (5 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (5 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (5 + 1) 1 (fun r => forb ((5 + 1 - r) % (5 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 5 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 4 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hbase := hm5_11 rfl rfl rfl
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 5 1 1 2 2 76 4 3 0 7 6 3 3 true true
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 76 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
    (by decide) (by decide) (by decide) (by decide) ok_st_12 ok_st_12 ok_op_18 ok_op_18
    (hoj_of_table57 (W1 := 2) (W2 := 2) (delta := 3) hw htrade_opp [2, 2, 1] [2, 2, 1] (by decide) (by decide) ok_op_19 ok_op_19 (by omega))
    (hpig_triv (fun v => (hw v).1))
    (hpig_triv (fun v => (hw v).2))
    (fun _ kk hk1 hkm => by
      have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, ok_st_13, ok_st_13⟩
      · exact ⟨by decide, by decide, ok_st_14, ok_st_14⟩
      · exact ⟨by decide, by decide, ok_st_15, ok_st_15⟩
      · exact ⟨by decide, by decide, ok_st_16, ok_st_16⟩)
    ok_br_b51122
private lemma close_R2_box_5_1_2_2_2 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 6 ⊕ Fin 5))
    (w1 w2 : Fin 6 ⊕ Fin 5 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 2 ∧ w2 v ≤ 2)
    (heC1 : eC1 ≤ svBoundMicro 5 1 2)
    (heC2 : eC2 ≤ svBoundMicro 5 2 2)
    (he12 : e12 ≤ e12Micro 5 1 2 2 2)
    (hm5_11 : 5 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 5 - 1) * (4 * 5 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 5 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 5 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 5 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 5 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 5 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 5 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 5 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 5 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 5 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 5 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 5 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 5 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 1 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (5 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (5 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 2 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (5 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (5 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 1 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (5 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (5 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (5 + 1) 1 (fun r => forb ((5 + 1 - r) % (5 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 5 + 2 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (5 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (5 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (5 + 2) 2 (fun r => forb ((5 + 2 - r) % (5 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 5 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 4 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hbase : svBoundMicro 5 1 2 + svBoundMicro 5 2 2 + e12Micro 5 1 2 2 2 = 49 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 5 1 2 2 2 65 4 3 0 6 5 3 3 true false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 65 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
    (by decide) (by decide) (by decide) (by decide) ok_st_12 ok_st_17 ok_op_18 ok_op_20
    (hoj_of_table57 (W1 := 2) (W2 := 2) (delta := 3) hw htrade_opp [2, 2, 1] [2, 2, 1] (by decide) (by decide) ok_op_19 ok_op_21 (by omega))
    (hpig_triv (fun v => (hw v).1))
    (hpig_triv (fun v => (hw v).2))
    (fun _ kk hk1 hkm => by
      have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, ok_st_13, ok_st_18⟩
      · exact ⟨by decide, by decide, ok_st_14, ok_st_19⟩
      · exact ⟨by decide, by decide, ok_st_15, ok_st_20⟩
      · exact ⟨by decide, by decide, ok_st_16, ok_st_21⟩)
    ok_br_b51222
private lemma close_R2_box_6_1_1_1_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 9 ⊕ Fin 8))
    (w1 w2 : Fin 9 ⊕ Fin 8 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 1 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 6 1 1)
    (heC2 : eC2 ≤ svBoundMicro 6 1 3)
    (he12 : e12 ≤ e12Micro 6 1 1 1 3)
    (hm5_11 : 6 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 6 - 1) * (4 * 6 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 6 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 6 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 6 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 6 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 6 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 4 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hbase : svBoundMicro 6 1 1 + svBoundMicro 6 1 3 + e12Micro 6 1 1 1 3 = 56 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 1 3 113 4 3 0 9 8 2 3 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 113 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [1, 1] [3, 3, 3, 2] [1, 1] [3, 3, 2, 1] [1, 1] [3, 3, 2, 1] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_0 ok_st_1 ok_op_0 ok_op_1
    (hoj_of_table57 (W1 := 1) (W2 := 3) (delta := 3) hw htrade_opp [1, 1] [3, 3, 2, 1] (by decide) (by decide) ok_op_2 ok_op_3 (by omega))
    (hpig_triv (fun v => (hw v).1))
    (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
    (fun h => by cases h)
    ok_br_b61113
private lemma close_R2_box_6_1_1_2_2 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 9 ⊕ Fin 8))
    (w1 w2 : Fin 9 ⊕ Fin 8 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 2 ∧ w2 v ≤ 2)
    (heC1 : eC1 ≤ svBoundMicro 6 1 2)
    (heC2 : eC2 ≤ svBoundMicro 6 1 2)
    (he12 : e12 ≤ e12Micro 6 1 1 2 2)
    (hm5_11 : 6 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 6 - 1) * (4 * 6 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 6 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 6 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 6 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 6 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 6 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 4 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hs1 : svBoundMicro 6 1 2 = 20 := by decide
  have hs2 : svBoundMicro 6 1 2 = 20 := by decide
  have hs12 : e12Micro 6 1 1 2 2 = 14 := by decide
  by_cases h1 : eC1 ≤ 17
  · by_cases h2 : eC2 ≤ 17
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 2 2 121 4 4 0 9 8 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 121 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_22 ok_st_22 ok_op_22 ok_op_22
        (hoj_of_table57 (W1 := 2) (W2 := 2) (delta := 4) hw htrade_opp [2, 2, 1] [2, 2, 1] (by decide) (by decide) ok_op_23 ok_op_23 (by omega))
        (hpig_triv (fun v => (hw v).1))
        (hpig_triv (fun v => (hw v).2))
        (fun h => by cases h)
        ok_br_b61122_ll
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 2 2 118 4 4 0 9 8 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 118 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_22 ok_st_22 ok_op_22 ok_op_22
        (hoj_of_table57 (W1 := 2) (W2 := 2) (delta := 4) hw htrade_opp [2, 2, 1] [2, 2, 1] (by decide) (by decide) ok_op_23 ok_op_23 (by omega))
        (hpig_triv (fun v => (hw v).1))
        (hpig_triv (fun v => (hw v).2))
        (fun h => by cases h)
        ok_br_b61122_lh
  · by_cases h2 : eC2 ≤ 17
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 2 2 118 4 4 0 9 8 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 118 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [2, 2, 2] [2, 2, 1] [2, 2, 1] [2, 2, 1] [2, 2, 1] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_22 ok_st_22 ok_op_22 ok_op_22
        (hoj_of_table57 (W1 := 2) (W2 := 2) (delta := 4) hw htrade_opp [2, 2, 1] [2, 2, 1] (by decide) (by decide) ok_op_23 ok_op_23 (by omega))
        (hpig_triv (fun v => (hw v).1))
        (hpig_triv (fun v => (hw v).2))
        (fun h => by cases h)
        ok_br_b61122_hl
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 2 2 115 4 3 0 9 8 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 115 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [2, 2, 2] [2, 2, 2] [2, 2, 2] [2, 1, 0] [2, 1, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_23 ok_st_23 ok_op_24 ok_op_24
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 2) (W2 := 2) (delta := 3) hw htrade_opp [2, 2, 2] [2, 2, 2] (by decide) (by decide) ok_op_25 ok_op_25 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 17 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 17 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 17 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 17 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_triv (fun v => (hw v).1))
        (hpig_triv (fun v => (hw v).2))
        (fun h => by cases h)
        ok_br_b61122_hh
private lemma close_R2_box_6_1_1_2_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 9 ⊕ Fin 8))
    (w1 w2 : Fin 9 ⊕ Fin 8 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 2 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 6 1 2)
    (heC2 : eC2 ≤ svBoundMicro 6 1 3)
    (he12 : e12 ≤ e12Micro 6 1 1 2 3)
    (hm5_11 : 6 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 6 - 1) * (4 * 6 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 6 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 6 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 6 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 6 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 6 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 4) + 2 := by
    have h := sum_wc_of_kneser hw hkn [[(2, 3)]] ok_kn_4
    have hex : cliqueExCap 4 [[(2, 3)]] = 1 := by decide
    omega
  have hs1 : svBoundMicro 6 1 2 = 20 := by decide
  have hs2 : svBoundMicro 6 1 3 = 19 := by decide
  have hs12 : e12Micro 6 1 1 2 3 = 14 := by decide
  by_cases hcr : eC1 ≤ 17 ∨ eC2 ≤ 16
  · have heR : bipEdgesIn R Finset.univ ≤ 48 := by
      rw [bipEdgesIn_univ_eq]; exact (hjvz.1 6 9 8 (by omega) R hRb hRfree).trans (by decide)
    have hsw : (∑ v, min (w1 v + w2 v) 4) ≤ 17 * 4 := by
      calc (∑ v, min (w1 v + w2 v) 4) ≤ ∑ _ : Fin 9 ⊕ Fin 8, 4 := Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = 17 * 4 := by simp
    rcases hcr with h1 | h2 <;> omega
  ·
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 2 3 114 4 3 0 9 8 3 3 false false
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 114 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [2, 2, 2] [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] [2, 1, 0] [3, 2, 1, 0] [] []
      (by decide) (by decide) (by decide) (by decide) ok_st_23 ok_st_1 ok_op_24 ok_op_1
      (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 2) (W2 := 3) (delta := 3) hw htrade_opp [2, 2, 2] [3, 3, 2, 1] (by decide) (by decide) ok_op_25 ok_op_3 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 17 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 17 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 16 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 16 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
      (hpig_triv (fun v => (hw v).1))
      (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (fun h => by cases h)
      ok_br_b61123_hh
private lemma close_R2_box_6_1_1_3_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 9 ⊕ Fin 8))
    (w1 w2 : Fin 9 ⊕ Fin 8 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 3 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 6 1 3)
    (heC2 : eC2 ≤ svBoundMicro 6 1 3)
    (he12 : e12 ≤ e12Micro 6 1 1 3 3)
    (hm5_11 : 6 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 6 - 1) * (4 * 6 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 6 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 6 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 6 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 6 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (6 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 6 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 4) + 4 := by
    have h := sum_wc_of_kneser hw hkn [[(3, 3), (2, 3), (3, 2)]] ok_kn_5
    have hex : cliqueExCap 4 [[(3, 3), (2, 3), (3, 2)]] = 2 := by decide
    omega
  have hs1 : svBoundMicro 6 1 3 = 19 := by decide
  have hs12 : e12Micro 6 1 1 3 3 = 14 := by decide
  by_cases hlo : eC1 ≤ 16 ∨ eC2 ≤ 16
  · have hT : 116 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := by rcases hlo with h1 | h2 <;> omega
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 3 3 116 4 4 0 9 8 3 3 true true
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 116 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (hT); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]]
      (by decide) (by decide) (by decide) (by decide) ok_st_24 ok_st_24 ok_op_26 ok_op_26
      (hoj_of_table57 (W1 := 3) (W2 := 3) (delta := 4) hw htrade_opp [3, 2, 1, 0] [3, 2, 1, 0] (by decide) (by decide) ok_op_27 ok_op_27 (by omega))
      (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (fun _ kk hk1 hkm => by
        have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, ok_st_2, ok_st_2⟩
        · exact ⟨by decide, by decide, ok_st_25, ok_st_25⟩
        · exact ⟨by decide, by decide, ok_st_26, ok_st_26⟩
        · exact ⟨by decide, by decide, ok_st_27, ok_st_27⟩
        · exact ⟨by decide, by decide, ok_st_28, ok_st_28⟩)
      ok_br_b61133_lo
  ·
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 1 3 3 113 4 3 0 9 8 3 3 true false
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 113 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [3, 3, 3, 2] [3, 3, 3, 2] [3, 3, 2, 1] [3, 3, 2, 1] [3, 2, 1, 0] [3, 2, 1, 0] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]]
      (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_1 ok_op_1 ok_op_1
      (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 3) (W2 := 3) (delta := 3) hw htrade_opp [3, 3, 2, 1] [3, 3, 2, 1] (by decide) (by decide) ok_op_3 ok_op_3 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 16 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 16 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 16 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 16 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
      (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (fun _ kk hk1 hkm => by
        have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, ok_st_2, ok_st_2⟩
        · exact ⟨by decide, by decide, ok_st_25, ok_st_25⟩
        · exact ⟨by decide, by decide, ok_st_26, ok_st_26⟩
        · exact ⟨by decide, by decide, ok_st_27, ok_st_27⟩
        · exact ⟨by decide, by decide, ok_st_28, ok_st_28⟩)
      ok_br_b61133_hh
private lemma close_R2_box_6_1_2_3_2 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 8 ⊕ Fin 7))
    (w1 w2 : Fin 8 ⊕ Fin 7 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 3 ∧ w2 v ≤ 2)
    (heC1 : eC1 ≤ svBoundMicro 6 1 3)
    (heC2 : eC2 ≤ svBoundMicro 6 2 2)
    (he12 : e12 ≤ e12Micro 6 1 2 3 2)
    (hm5_11 : 6 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 6 - 1) * (4 * 6 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 6 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 6 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 6 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 6 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 6 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 6 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 6 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 2 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (6 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 1 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (6 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (6 + 1) 1 (fun r => forb ((6 + 1 - r) % (6 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 6 + 2 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 6 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (6 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (6 + 2) 2 (fun r => forb ((6 + 2 - r) % (6 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 6 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 5 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hs1 : svBoundMicro 6 1 3 = 19 := by decide
  have hs2 : svBoundMicro 6 2 2 = 20 := by decide
  have hs12 : e12Micro 6 1 2 3 2 = 22 := by decide
  by_cases hlo : eC1 ≤ 16
  ·
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 2 3 2 111 5 3 0 8 7 3 3 true false
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 111 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
      (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_29 ok_op_1 ok_op_28
      (hoj_of_table57 (W1 := 3) (W2 := 2) (delta := 3) hw htrade_opp [3, 3, 2, 1] [2, 2, 2] (by decide) (by decide) ok_op_3 ok_op_29 (by omega))
      (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (hpig_triv (fun v => (hw v).2))
      (fun _ kk hk1 hkm => by
        have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, ok_st_2, ok_st_30⟩
        · exact ⟨by decide, by decide, ok_st_25, ok_st_31⟩
        · exact ⟨by decide, by decide, ok_st_26, ok_st_32⟩
        · exact ⟨by decide, by decide, ok_st_27, ok_st_33⟩
        · exact ⟨by decide, by decide, ok_st_28, ok_st_34⟩)
      ok_br_b61232_lo
  ·
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 6 1 2 3 2 108 5 3 0 8 7 3 3 true false
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 108 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [3, 3, 3, 2] [2, 2, 2] [3, 3, 2, 1] [2, 2, 2] [3, 2, 1, 0] [2, 2, 2] [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
      (by decide) (by decide) (by decide) (by decide) ok_st_1 ok_st_29 ok_op_1 ok_op_28
      (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 3) (W2 := 2) (delta := 3) hw htrade_opp [3, 3, 2, 1] [2, 2, 2] (by decide) (by decide) ok_op_3 ok_op_29 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 16 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 16 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 3 (by omega) (by omega)) [3, 3, 2, 1] [3, 2, 1, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, (hraw.2)⟩)
      (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 3, 2] (by decide) ok_st_2 (fun a h1 h2 => by interval_cases a <;> decide))
      (hpig_triv (fun v => (hw v).2))
      (fun _ kk hk1 hkm => by
        have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, ok_st_2, ok_st_30⟩
        · exact ⟨by decide, by decide, ok_st_25, ok_st_31⟩
        · exact ⟨by decide, by decide, ok_st_26, ok_st_32⟩
        · exact ⟨by decide, by decide, ok_st_27, ok_st_33⟩
        · exact ⟨by decide, by decide, ok_st_28, ok_st_34⟩)
      ok_br_b61232_hi
private lemma close_R2_box_7_1_1_1_4 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 11 ⊕ Fin 10))
    (w1 w2 : Fin 11 ⊕ Fin 10 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 1 ∧ w2 v ≤ 4)
    (heC1 : eC1 ≤ svBoundMicro 7 1 1)
    (heC2 : eC2 ≤ svBoundMicro 7 1 4)
    (he12 : e12 ≤ e12Micro 7 1 1 1 4)
    (hm5_11 : 7 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 5 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hs1 : svBoundMicro 7 1 1 = 32 := by decide
  have hs2 : svBoundMicro 7 1 4 = 24 := by decide
  have hs12 : e12Micro 7 1 1 1 4 = 16 := by decide
  by_cases h1 : eC1 ≤ 20
  · by_cases h2 : eC2 ≤ 20
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 1 4 178 5 4 0 11 10 2 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 178 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_35 ok_st_9 ok_op_30 ok_op_14
        (hoj_of_table57 (W1 := 1) (W2 := 4) (delta := 4) hw htrade_opp [1, 1] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_31 ok_op_16 (by omega))
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71114_ll
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 1 4 174 5 4 0 11 10 2 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 174 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 1, 0, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_35 ok_st_9 ok_op_30 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 1) (W2 := 4) (delta := 4) hw htrade_opp [1, 1] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_31 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨(hraw.1), ⟨hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71114_lh
  · by_cases h2 : eC2 ≤ 20
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 1 4 166 5 4 0 11 10 2 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 166 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_35 ok_st_9 ok_op_30 ok_op_14
        (hoj_of_table57 (W1 := 1) (W2 := 4) (delta := 4) hw htrade_opp [1, 1] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_31 ok_op_16 (by omega))
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71114_hl
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 1 4 162 5 3 0 11 10 2 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 162 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [1, 1] [4, 3, 2, 1, 0] [1, 1] [4, 4, 4, 3, 2] [1, 1] [4, 3, 2, 1, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_36 ok_st_37 ok_op_32 ok_op_33
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 1) (W2 := 4) (delta := 3) hw htrade_opp [1, 1] [4, 4, 4, 2, 2] (by decide) (by decide) ok_op_34 ok_op_35 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨(hraw.1), ⟨hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [4, 4, 4, 2, 2] [4, 3, 2, 1, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 3 (by omega) (by omega)) [4, 4, 4, 2, 2] [4, 3, 2, 1, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71114_hh
private lemma close_R2_box_7_1_1_2_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 11 ⊕ Fin 10))
    (w1 w2 : Fin 11 ⊕ Fin 10 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 2 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 7 1 2)
    (heC2 : eC2 ≤ svBoundMicro 7 1 3)
    (he12 : e12 ≤ e12Micro 7 1 1 2 3)
    (hm5_11 : 7 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 4) + 2 := by
    have h := sum_wc_of_kneser hw hkn [[(2, 3)]] ok_kn_8
    have hex : cliqueExCap 4 [[(2, 3)]] = 1 := by decide
    omega
  have hbase : svBoundMicro 7 1 2 + svBoundMicro 7 1 3 + e12Micro 7 1 1 2 3 = 64 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 2 3 168 4 5 0 11 10 3 3 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 168 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [2, 2, 2] [3, 2, 2, 0] [2, 2, 1] [3, 2, 1, 0] [2, 2, 1] [3, 2, 1, 0] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_3 ok_st_4 ok_op_4 ok_op_5
    (hoj_of_table57 (W1 := 2) (W2 := 3) (delta := 5) hw htrade_opp [2, 2, 1] [3, 2, 1, 0] (by decide) (by decide) ok_op_6 ok_op_7 (by omega))
    (hpig_triv (fun v => (hw v).1))
    (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
    (fun h => by cases h)
    ok_br_b71123
private lemma close_R2_box_7_1_1_2_4 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 11 ⊕ Fin 10))
    (w1 w2 : Fin 11 ⊕ Fin 10 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 2 ∧ w2 v ≤ 4)
    (heC1 : eC1 ≤ svBoundMicro 7 1 2)
    (heC2 : eC2 ≤ svBoundMicro 7 1 4)
    (he12 : e12 ≤ e12Micro 7 1 1 2 4)
    (hm5_11 : 7 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 5) + 2 := by
    have h := sum_wc_of_kneser hw hkn [[(2, 4)]] ok_kn_9
    have hex : cliqueExCap 5 [[(2, 4)]] = 1 := by decide
    omega
  have hs1 : svBoundMicro 7 1 2 = 24 := by decide
  have hs2 : svBoundMicro 7 1 4 = 24 := by decide
  have hs12 : e12Micro 7 1 1 2 4 = 16 := by decide
  by_cases h1 : eC1 ≤ 20
  · by_cases h2 : eC2 ≤ 20
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 2 4 176 5 4 0 11 10 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 176 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 2, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_38 ok_st_9 ok_op_36 ok_op_14
        (hoj_of_table57 (W1 := 2) (W2 := 4) (delta := 4) hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_37 ok_op_16 (by omega))
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71124_ll
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 2 4 172 5 4 0 11 10 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 172 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 1, 0, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_38 ok_st_9 ok_op_36 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 2) (W2 := 4) (delta := 4) hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_37 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨(hraw.1), ⟨hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71124_lh
  · by_cases h2 : eC2 ≤ 20
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 2 4 172 5 4 0 11 10 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 172 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 1, 0] [4, 2, 2, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_38 ok_st_9 ok_op_36 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 2) (W2 := 4) (delta := 4) hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_37 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, (hraw.2)⟩)
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71124_hl
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 2 4 168 5 4 0 11 10 3 3 false false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 168 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [2, 2, 2] [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 1, 0] [4, 1, 0, 0, 0] [] []
        (by decide) (by decide) (by decide) (by decide) ok_st_38 ok_st_9 ok_op_36 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 2) (W2 := 4) (delta := 4) hw htrade_opp [2, 2, 2] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_37 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [2, 2, 2] [2, 1, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_triv (fun v => (hw v).1))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun h => by cases h)
        ok_br_b71124_hh
private lemma close_R2_box_7_1_1_3_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 11 ⊕ Fin 10))
    (w1 w2 : Fin 11 ⊕ Fin 10 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 3 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 7 1 3)
    (heC2 : eC2 ≤ svBoundMicro 7 1 3)
    (he12 : e12 ≤ e12Micro 7 1 1 3 3)
    (hm5_11 : 7 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 4) + 4 := by
    have h := sum_wc_of_kneser hw hkn [[(3, 3), (2, 3), (3, 2)]] ok_kn_10
    have hex : cliqueExCap 4 [[(3, 3), (2, 3), (3, 2)]] = 2 := by decide
    omega
  have hbase : svBoundMicro 7 1 3 + svBoundMicro 7 1 3 + e12Micro 7 1 1 3 3 = 64 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 3 3 166 4 5 0 11 10 3 3 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 166 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [3, 2, 1, 0] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_4 ok_st_4 ok_op_5 ok_op_5
    (hoj_of_table57 (W1 := 3) (W2 := 3) (delta := 5) hw htrade_opp [3, 2, 1, 0] [3, 2, 1, 0] (by decide) (by decide) ok_op_7 ok_op_7 (by omega))
    (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
    (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
    (fun h => by cases h)
    ok_br_b71133
private lemma close_R2_box_7_1_1_3_4 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 11 ⊕ Fin 10))
    (w1 w2 : Fin 11 ⊕ Fin 10 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 3 ∧ w2 v ≤ 4)
    (heC1 : eC1 ≤ svBoundMicro 7 1 3)
    (heC2 : eC2 ≤ svBoundMicro 7 1 4)
    (he12 : e12 ≤ e12Micro 7 1 1 3 4)
    (hm5_11 : 7 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 5) + 4 := by
    have h := sum_wc_of_kneser hw hkn [[(3, 4), (2, 4), (3, 3)]] ok_kn_11
    have hex : cliqueExCap 5 [[(3, 4), (2, 4), (3, 3)]] = 2 := by decide
    omega
  have hs1 : svBoundMicro 7 1 3 = 24 := by decide
  have hs2 : svBoundMicro 7 1 4 = 24 := by decide
  have hs12 : e12Micro 7 1 1 3 4 = 16 := by decide
  by_cases h1 : eC1 ≤ 20
  · by_cases h2 : eC2 ≤ 20
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 3 4 174 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 174 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_9 ok_op_10 ok_op_14
        (hoj_of_table57 (W1 := 3) (W2 := 4) (delta := 4) hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_12 ok_op_16 (by omega))
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_5, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_39, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_40, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_41, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_42, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_43, ok_st_48⟩)
        ok_br_b71134_ll
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 3 4 170 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 170 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 1, 0, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_9 ok_op_10 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 3) (W2 := 4) (delta := 4) hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_12 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨(hraw.1), ⟨hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_5, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_39, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_40, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_41, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_42, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_43, ok_st_48⟩)
        ok_br_b71134_lh
  · by_cases h2 : eC2 ≤ 20
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 3 4 170 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 170 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 1, 0, 0] [4, 2, 2, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_9 ok_op_10 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 3) (W2 := 4) (delta := 4) hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_12 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [3, 2, 2, 0] [3, 1, 0, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [3, 2, 2, 0] [3, 1, 0, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, (hraw.2)⟩)
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_5, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_39, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_40, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_41, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_42, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_43, ok_st_48⟩)
        ok_br_b71134_hl
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 3 4 166 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 166 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [3, 3, 2, 1] [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 1, 0, 0] [4, 1, 0, 0, 0] [[3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_9 ok_op_10 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 3) (W2 := 4) (delta := 4) hw htrade_opp [3, 2, 2, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_12 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [3, 2, 2, 0] [3, 1, 0, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [3, 2, 2, 0] [3, 1, 0, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 20 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_5, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_39, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_40, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_41, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_42, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_43, ok_st_48⟩)
        ok_br_b71134_hh
private lemma close_R2_box_7_1_1_4_4 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 11 ⊕ Fin 10))
    (w1 w2 : Fin 11 ⊕ Fin 10 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 4 ∧ w2 v ≤ 4)
    (heC1 : eC1 ≤ svBoundMicro 7 1 4)
    (heC2 : eC2 ≤ svBoundMicro 7 1 4)
    (he12 : e12 ≤ e12Micro 7 1 1 4 4)
    (hm5_11 : 7 = 5 → 1 = 1 → 1 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 1) 1 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 5) + 6 := by
    have h := sum_wc_of_kneser hw hkn [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] ok_kn_12
    have hex : cliqueExCap 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] = 3 := by decide
    omega
  have hs1 : svBoundMicro 7 1 4 = 24 := by decide
  have hs12 : e12Micro 7 1 1 4 4 = 16 := by decide
  by_cases h1 : eC1 ≤ 21
  · by_cases h2 : eC2 ≤ 21
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 170 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 170 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
        (hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega))
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
        ok_br_b71144_ll
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 167 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 167 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨(hraw.1), ⟨hoj_ck_refine 21 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 21 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
        ok_br_b71144_lh
  · by_cases h2 : eC2 ≤ 21
    ·
      exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 167 5 4 0 11 10 3 3 true false
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 167 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
        [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 2, 2, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
        (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
        (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 21 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 21 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, (hraw.2)⟩)
        (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
        (fun _ kk hk1 hkm => by
          have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
          · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
          · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
          · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
          · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
          · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
        ok_br_b71144_hl
    ·
      by_cases h44 : ∃ v : Fin 11 ⊕ Fin 10, w1 v = 4 ∧ w2 v = 4
      · obtain ⟨v0, hv01, hv02⟩ := h44
        by_cases hadj0 : ∃ u0 : Fin 11 ⊕ Fin 10, R.Adj v0 u0
        · obtain ⟨u0, hu0⟩ := hadj0
          have hu0_1 : w1 u0 = 0 := by
            have he := hed1 rfl (by omega) v0 u0 hu0; rw [hv01] at he
            have := (hw u0).1; interval_cases w1 u0 <;> first | rfl | (simp [edgeCKVal] at he; try omega)
          have hu0_2 : w2 u0 = 0 := by
            have he := hed2 rfl (by omega) v0 u0 hu0; rw [hv02] at he
            have := (hw u0).2; interval_cases w2 u0 <;> first | rfl | (simp [edgeCKVal] at he; try omega)
          let wc' : Fin 11 ⊕ Fin 10 → ℕ := fun v => if v = u0 then 3 else min (w1 v + w2 v) 5
          have hsum_wc' : (∑ v : Fin 11 ⊕ Fin 10, min (w1 v + w2 v) 5) + 3 = ∑ v, wc' v := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0), ← Finset.add_sum_erase _ wc' (Finset.mem_univ u0)]
            have heq : (∑ v ∈ Finset.univ.erase u0, wc' v) = ∑ v ∈ Finset.univ.erase u0, min (w1 v + w2 v) 5 :=
              Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
            dsimp only [wc']; rw [if_pos rfl, heq, hu0_1, hu0_2]; omega
          have hwc'_K : ∀ K : Finset (Fin 11 ⊕ Fin 10), (∑ v ∈ K, wc' v) ≤ (∑ v ∈ K, min (w1 v + w2 v) 5) + 3 := fun K => by
            by_cases huK : u0 ∈ K
            · rw [← Finset.add_sum_erase K wc' huK, ← Finset.add_sum_erase K (fun v => min (w1 v + w2 v) 5) huK]
              have heq : (∑ v ∈ K.erase u0, wc' v) = ∑ v ∈ K.erase u0, min (w1 v + w2 v) 5 :=
                Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
              dsimp only [wc']; rw [if_pos rfl, heq]; omega
            · have heq : (∑ v ∈ K, wc' v) = ∑ v ∈ K, min (w1 v + w2 v) 5 :=
                Finset.sum_congr rfl fun v hv => if_neg (fun h => huK (by subst h; exact hv))
              rw [heq]; omega
          exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 167 5 4 3 11 10 3 3 true false
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            R w1 w2 (wc') hRb hRfree hw (fun v => by dsimp only [wc']; split <;> [omega; exact min_le_right _ _]) (by have hres : 167 ≤ bipEdgesIn R Finset.univ + ∑ v, wc' v := (by omega); exact hres) (hwc'_K) htrade_same htrade_opp
            [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
            (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
            (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 21 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 21 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 21 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 21 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
            (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
            (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
            (fun _ kk hk1 hkm => by
              have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
              · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
              · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
              · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
              · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
              · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
            ok_br_b71144_hh_adj
        ·
          have hiso : ∀ u, ¬ R.Adj v0 u := fun u hu => hadj0 ⟨u, hu⟩
          let K0 : Finset (Fin 11 ⊕ Fin 10) := Finset.univ.erase v0
          have hEK0 : bipEdgesIn R K0 = bipEdgesIn R Finset.univ := by
            unfold bipEdgesIn; congr 1; ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, K0, Finset.mem_erase]
            exact ⟨fun h => h.2.2, fun h => ⟨fun he => hiso (Sum.inr b) (by rw [← he]; exact h), fun he => hiso (Sum.inl a) (by rw [← he]; exact h.symm), h⟩⟩
          have hSide : ∀ sideL : Bool, (v0.isLeft == sideL) = false →
              (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sideL, (w1 v + w2 v)) ≤
              (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sideL, min (w1 v + w2 v) 5) + 3 := fun sL _ => by
            have h := kneser_sum_excess_side (sideL := sL) hw hkn [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] ok_kn_12
            have hex : cliqueExCap 5 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]] = 3 := by decide
            omega
          have hSameSide : ∀ sideL : Bool, (v0.isLeft == sideL) = true →
              ∀ v : Fin 11 ⊕ Fin 10, v ≠ v0 → (v.isLeft == sideL) = true → w1 v + w2 v ≤ 5 := by
            intro sL hsL v hne hvL
            have hsameL : v0.isLeft = v.isLeft := by
              have h1' := beq_iff_eq.mp hsL; have h2' := beq_iff_eq.mp hvL; rw [h1', h2']
            have hfk := hkn v0 v hne.symm hsameL
            rw [hv01, hv02] at hfk
            have h1' := (hw v).1; have h2' := (hw v).2
            by_contra hgt
            have hbad : exactKneserFullForb 7 1 1 4 (w1 v) 4 (w2 v) = true := by
              have hkn_all := ok_kn_12
              have hcl : ((4, 4) ∈ [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]].head! ∧ (w1 v, w2 v) ∈ [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]].head!) := by
                interval_cases w1 v <;> interval_cases w2 v <;> first | omega | decide
              have hmem_cl := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hkn_all).2 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]].head! (by decide)
              exact List.all_eq_true.mp (List.all_eq_true.mp hmem_cl (4, 4) hcl.1) (w1 v, w2 v) hcl.2
            rw [hbad] at hfk; cases hfk
          have hsum_K0 : (∑ v ∈ K0, (w1 v + w2 v)) ≤ (∑ v ∈ K0, min (w1 v + w2 v) 5) + 3 := by
            have hsp : ∀ (f : Fin 11 ⊕ Fin 10 → ℕ), (∑ v ∈ K0, f v) =
                (∑ v ∈ K0.filter fun v => v.isLeft == v0.isLeft, f v) + (∑ v ∈ K0.filter fun v => v.isLeft == !v0.isLeft, f v) := by
              intro f; have hd : Disjoint (K0.filter fun v => v.isLeft == v0.isLeft) (K0.filter fun v => v.isLeft == !v0.isLeft) :=
                Finset.disjoint_left.mpr fun v h1 h2 => by rw [Finset.mem_filter] at h1 h2; cases v <;> cases v0 <;> simp at h1 h2
              have hu : K0 = (K0.filter fun v => v.isLeft == v0.isLeft) ∪ (K0.filter fun v => v.isLeft == !v0.isLeft) := by
                ext v; cases v <;> cases v0 <;> simp
              rw [← Finset.sum_union hd, ← hu]
            have hA : (∑ v ∈ K0.filter fun v => v.isLeft == v0.isLeft, (w1 v + w2 v)) ≤
                ∑ v ∈ K0.filter fun v => v.isLeft == v0.isLeft, min (w1 v + w2 v) 5 :=
              Finset.sum_le_sum fun v hv => by
                rw [Finset.mem_filter] at hv; have hne := Finset.ne_of_mem_erase hv.1
                have := hSameSide v0.isLeft (by simp) v hne hv.2; omega
            have hB_eq : K0.filter (fun v => v.isLeft == !v0.isLeft) = Finset.univ.filter (fun v => v.isLeft == !v0.isLeft) := by
              ext v; simp only [K0, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
              exact ⟨fun h => h.2, fun h => ⟨fun he => by subst he; cases v <;> simp at h, h⟩⟩
            have hB := hSide (!v0.isLeft) (by cases v0 <;> simp)
            rw [hsp (fun v => w1 v + w2 v), hsp (fun v => min (w1 v + w2 v) 5), hB_eq]; omega
          have hT_K0 : 159 ≤ bipEdgesIn R K0 + ∑ v ∈ K0, min (w1 v + w2 v) 5 := by
            have h1' : (∑ v : Fin 11 ⊕ Fin 10, (w1 v + w2 v)) = (w1 v0 + w2 v0) + ∑ v ∈ K0, (w1 v + w2 v) :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ v0)).symm
            rw [hEK0]; omega
          obtain ⟨H0, emb0, hadj0', hisL0, hH0b, _, hE0eq, _, _, _⟩ := extract_bip_sub R hRb K0
          have hHR0 : H0 ⊑ R := ⟨⟨⟨fun z => (emb0 z).1, fun h => (hadj0' _ _).mp h⟩, fun _ _ h => emb0.injective (Subtype.ext h)⟩⟩
          have hR0free : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ H0) := fun k hk hc => hRfree k hk (hc.trans hHR0)
          have hsum_emb : (∑ z, min (w1 (emb0 z).1 + w2 (emb0 z).1) 5) = ∑ v ∈ K0, min (w1 v + w2 v) 5 :=
            Finset.sum_bij (fun z _ => (emb0 z).1) (fun z _ => (emb0 z).2)
              (fun _ _ _ _ h => emb0.injective (Subtype.ext h))
              (fun v hv => ⟨emb0.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (emb0.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
          have hT_H0 : 159 ≤ bipEdgesIn H0 Finset.univ + ∑ z, min (w1 (emb0 z).1 + w2 (emb0 z).1) 5 := by
            rw [bipEdgesIn_univ_eq, ← hE0eq, hsum_emb]; exact hT_K0
          have hsame0 : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
              (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : H0.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 (emb0 y).1 ≤ exactMaxT (7 + 1) 1 forb (w1 (emb0 x).1)) ∧
              (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : H0.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 (emb0 y).1 ≤ exactMaxT (7 + 1) 1 forb (w2 (emb0 x).1)) := by
            intro x y hxy hs
            have hs' : (emb0 x).1.isLeft = (emb0 y).1.isLeft := by
              cases hx : x.isLeft <;> cases hy : y.isLeft <;> simp [hx, hy] at hs
              · have h1 := Bool.eq_false_iff.mpr fun h => by have := (hisL0 x).mp h; rw [hx] at this; cases this
                have h2 := Bool.eq_false_iff.mpr fun h => by have := (hisL0 y).mp h; rw [hy] at this; cases this
                rw [h1, h2]
              · rw [(hisL0 x).mpr hx, (hisL0 y).mpr hy]
            have ht := htrade_same (emb0 x).1 (emb0 y).1 (fun h => hxy (emb0.injective (Subtype.ext h))) hs'
            exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb0 hadj0' P hPp; exact ⟨h, h1, h2, j, hj, hjr, Q, hQp, by omega⟩,
                   fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb0 hadj0' P hPp; exact ⟨h, h1, h2, j, hj, hjr, Q, hQp, by omega⟩⟩
          have hopp0 : ∀ x y, x.isLeft → y.isRight →
              (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : H0.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 (emb0 y).1 ≤ exactMaxT (7 + 1) 1 forb (w1 (emb0 x).1) ∧ w1 (emb0 x).1 ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 (emb0 y).1)) ∧
              (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : H0.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 (emb0 y).1 ≤ exactMaxT (7 + 1) 1 forb (w2 (emb0 x).1) ∧ w2 (emb0 x).1 ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w2 (emb0 y).1)) := by
            intro x y hxl hyr
            have hyr' : (emb0 y).1.isRight = true := by cases h : (emb0 y).1; exfalso; have := (hisL0 y).mp (by rw [h]; rfl); cases y <;> simp at this hyr; rfl
            have ht := htrade_opp (emb0 x).1 (emb0 y).1 ((hisL0 x).mpr hxl) hyr'
            exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb0 hadj0' P hPp; exact ⟨h, h1, h2, j, hj, hjr, Q, hQp, by omega⟩,
                   fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb0 hadj0' P hPp; exact ⟨h, h1, h2, j, hj, hjr, Q, hQp, by omega⟩⟩
          have hed1_0 : ∀ x y, H0.Adj x y → (edgeCKVal 7 (w1 (emb0 x).1) (w1 (emb0 y).1) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 (emb0 x).1) (w1 (emb0 y).1) :=
            fun x y hxy => hed1 rfl (by omega) _ _ ((hadj0' x y).mp hxy)
          have hed2_0 : ∀ x y, H0.Adj x y → (edgeCKVal 7 (w2 (emb0 x).1) (w2 (emb0 y).1) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 (emb0 x).1) (w2 (emb0 y).1) :=
            fun x y hxy => hed2 rfl (by omega) _ _ ((hadj0' x y).mp hxy)
          have hcg1_0 : ∀ x y, H0.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + 4 - 2 ≤ 6 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : H0.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 4 (w1 (emb0 x).1) (w1 (emb0 y).1) :=
            fun x y hxy l0 h1' h2' hP => hcg1 rfl (by omega) 4 (by omega) (by omega) _ _ ((hadj0' x y).mp hxy) l0 h1' h2' fun ell ha hb => by obtain ⟨P, hPp, hPl⟩ := hP ell ha hb; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb0 hadj0' P hPp; exact ⟨Q, hQp, by omega⟩
          have hcg2_0 : ∀ x y, H0.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + 4 - 2 ≤ 6 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : H0.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 4 (w2 (emb0 x).1) (w2 (emb0 y).1) :=
            fun x y hxy l0 h1' h2' hP => hcg2 rfl (by omega) 4 (by omega) (by omega) _ _ ((hadj0' x y).mp hxy) l0 h1' h2' fun ell ha hb => by obtain ⟨P, hPp, hPl⟩ := hP ell ha hb; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb0 hadj0' P hPp; exact ⟨Q, hQp, by omega⟩
          cases hv0 : v0 with
          | inl a0 =>
            have hA0 : (Finset.univ.filter fun x : Fin 11 => Sum.inl x ∈ K0).card = 10 := by
              have : (Finset.univ.filter fun x : Fin 11 => Sum.inl x ∈ K0) = Finset.univ.erase a0 := by ext x; simp [K0, hv0]
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ a0)]; simp
            have hY0 : (Finset.univ.filter fun y : Fin 10 => Sum.inr y ∈ K0).card = 10 := by
              have : (Finset.univ.filter fun y : Fin 10 => Sum.inr y ∈ K0) = Finset.univ := by ext y; simp [K0, hv0]
              rw [this]; simp
            let e0 : (Fin 10 ⊕ Fin 10) ≃ (Fin (Finset.univ.filter fun x : Fin 11 => Sum.inl x ∈ K0).card ⊕ Fin (Finset.univ.filter fun y : Fin 10 => Sum.inr y ∈ K0).card) :=
              Equiv.sumCongr (finCongr hA0.symm) (finCongr hY0.symm)
            let R0 : SimpleGraph (Fin 10 ⊕ Fin 10) := H0.comap e0
            have hR0b : ∀ u v, R0.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
              rcases hH0b _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp [e0] at h1 h2 ⊢
            have hT_R0 : 159 ≤ bipEdgesIn R0 Finset.univ + ∑ z, min (w1 (emb0 (e0 z)).1 + w2 (emb0 (e0 z)).1) 5 := by
              have hE_eq : bipEdgesIn R0 Finset.univ = bipEdgesIn H0 Finset.univ := by
                unfold bipEdgesIn
                refine Finset.card_bij (fun p _ => (finCongr hA0.symm p.1, finCongr hY0.symm p.2))
                  (fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, hp.2.2.2⟩)
                  (fun _ _ _ _ h => Prod.ext ((finCongr hA0.symm).injective (congrArg Prod.fst h)) ((finCongr hY0.symm).injective (congrArg Prod.snd h)))
                  (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨((finCongr hA0.symm).symm p.1, (finCongr hY0.symm).symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, by simpa [R0, e0] using hp.2.2.2⟩, by simp⟩)
              have hS_eq : (∑ z, min (w1 (emb0 (e0 z)).1 + w2 (emb0 (e0 z)).1) 5) = ∑ z, min (w1 (emb0 z).1 + w2 (emb0 z).1) 5 :=
                Equiv.sum_comp e0 (fun z => min (w1 (emb0 z).1 + w2 (emb0 z).1) 5)
              rw [hE_eq, hS_eq]; exact hT_H0
            let hR0_iso : R0 ≃g H0 := { toEquiv := e0, map_rel_iff' := Iff.rfl }
            exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 159 5 4 0 10 10 3 3 true false
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              R0 (fun z => w1 (emb0 (e0 z)).1) (fun z => w2 (emb0 (e0 z)).1) (fun z => min (w1 (emb0 (e0 z)).1 + w2 (emb0 (e0 z)).1) 5)
              hR0b (fun k hk ⟨c⟩ => hR0free k hk ⟨⟨hR0_iso.toHom.comp c.toHom, hR0_iso.injective.comp c.injective⟩⟩)
              (fun z => hw _) (fun _ => min_le_right _ _) hT_R0 (fun _ => by simp)
              (fun x y hxy hs => by
                have hs' : (e0 x).isLeft = (e0 y).isLeft := by cases x <;> cases y <;> simp [e0] at hs ⊢
                have ht := hsame0 (e0 x) (e0 y) (fun h => hxy (e0.injective h)) hs'
                exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩,
                       fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩⟩)
              (fun x y hxl hyr => by
                have hxl' : (e0 x).isLeft = true := by cases x <;> simp [e0] at hxl ⊢
                have hyr' : (e0 y).isRight = true := by cases y <;> simp [e0] at hyr ⊢
                have ht := hopp0 (e0 x) (e0 y) hxl' hyr'
                exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩,
                       fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩⟩)
              [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
              (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
              (fun K hpaths x hx y hy hxL hyR hxy => by
                have hraw := hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) (fun z => hw (emb0 (e0 z)).1)
                  (fun u v h1' h2' => by
                    have h1'' : (e0 u).isLeft = true := by cases u <;> simp [e0] at h1' ⊢
                    have h2'' : (e0 v).isRight = true := by cases v <;> simp [e0] at h2' ⊢
                    have ht := hopp0 (e0 u) (e0 v) h1'' h2''
                    exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩,
                           fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩⟩)
                  [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega) K hpaths x hx y hy hxL hyR hxy
                have hP_fwd := hpaths x hx y hy hxL hyR hxy
                have hP_rev : ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + 4 - 2 ≤ 6 ∧ ∀ j < 3, ∃ P : R0.Walk y x, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
                  obtain ⟨l0, ha, hb, hP⟩ := hP_fwd; exact ⟨l0, ha, hb, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩
                have hcg1_r : ∀ u v, R0.Adj u v → ∀ l0, 2 ≤ l0 → l0 + 4 - 2 ≤ 6 → (∀ ell, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R0.Walk u v, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 4 (w1 (emb0 (e0 u)).1) (w1 (emb0 (e0 v)).1) :=
                  fun u v huv l0 ha hb hP => hcg1_0 (e0 u) (e0 v) huv l0 ha hb fun ell h1' h2' => by obtain ⟨P, hPp, hPl⟩ := hP ell h1' h2'; exact ⟨P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩
                have hcg2_r : ∀ u v, R0.Adj u v → ∀ l0, 2 ≤ l0 → l0 + 4 - 2 ≤ 6 → (∀ ell, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R0.Walk u v, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 4 (w2 (emb0 (e0 u)).1) (w2 (emb0 (e0 v)).1) :=
                  fun u v huv l0 ha hb hP => hcg2_0 (e0 u) (e0 v) huv l0 ha hb fun ell h1' h2' => by obtain ⟨P, hPp, hPl⟩ := hP ell h1' h2'; exact ⟨P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩
                exact ⟨⟨hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).1) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed1_0 (e0 u) (e0 v) huv) hcg1_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.1.1 hP_fwd,
                        hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).1) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed1_0 (e0 u) (e0 v) huv) hcg1_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.1.2 hP_rev⟩,
                       ⟨hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).2) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed2_0 (e0 u) (e0 v) huv) hcg2_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 hP_fwd,
                        hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).2) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed2_0 (e0 u) (e0 v) huv) hcg2_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 hP_rev⟩⟩)
              (hpig_of_2path (fun z => (hw (emb0 (e0 z)).1).1) (fun u v huv hs => by
                have hs' : (e0 u).isLeft = (e0 v).isLeft := by cases u <;> cases v <;> simp [e0] at hs ⊢
                exact fun forb hf => (hsame0 (e0 u) (e0 v) (fun h => huv (e0.injective h)) hs').1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩)
                [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
              (hpig_of_2path (fun z => (hw (emb0 (e0 z)).1).2) (fun u v huv hs => by
                have hs' : (e0 u).isLeft = (e0 v).isLeft := by cases u <;> cases v <;> simp [e0] at hs ⊢
                exact fun forb hf => (hsame0 (e0 u) (e0 v) (fun h => huv (e0.injective h)) hs').2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩)
                [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
              (fun _ kk hk1 hkm => by
                have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
                rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
                · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
                · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
                · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
                · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
                · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
              ok_br_b71144_hh_isoA
          | inr b0 =>
            have hA0 : (Finset.univ.filter fun x : Fin 11 => Sum.inl x ∈ K0).card = 11 := by
              have : (Finset.univ.filter fun x : Fin 11 => Sum.inl x ∈ K0) = Finset.univ := by ext x; simp [K0, hv0]
              rw [this]; simp
            have hY0 : (Finset.univ.filter fun y : Fin 10 => Sum.inr y ∈ K0).card = 9 := by
              have : (Finset.univ.filter fun y : Fin 10 => Sum.inr y ∈ K0) = Finset.univ.erase b0 := by ext y; simp [K0, hv0]
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ b0)]; simp
            let e0 : (Fin 11 ⊕ Fin 9) ≃ (Fin (Finset.univ.filter fun x : Fin 11 => Sum.inl x ∈ K0).card ⊕ Fin (Finset.univ.filter fun y : Fin 10 => Sum.inr y ∈ K0).card) :=
              Equiv.sumCongr (finCongr hA0.symm) (finCongr hY0.symm)
            let R0 : SimpleGraph (Fin 11 ⊕ Fin 9) := H0.comap e0
            have hR0b : ∀ u v, R0.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
              rcases hH0b _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp [e0] at h1 h2 ⊢
            have hT_R0 : 159 ≤ bipEdgesIn R0 Finset.univ + ∑ z, min (w1 (emb0 (e0 z)).1 + w2 (emb0 (e0 z)).1) 5 := by
              have hE_eq : bipEdgesIn R0 Finset.univ = bipEdgesIn H0 Finset.univ := by
                unfold bipEdgesIn
                refine Finset.card_bij (fun p _ => (finCongr hA0.symm p.1, finCongr hY0.symm p.2))
                  (fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, hp.2.2.2⟩)
                  (fun _ _ _ _ h => Prod.ext ((finCongr hA0.symm).injective (congrArg Prod.fst h)) ((finCongr hY0.symm).injective (congrArg Prod.snd h)))
                  (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨((finCongr hA0.symm).symm p.1, (finCongr hY0.symm).symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, by simpa [R0, e0] using hp.2.2.2⟩, by simp⟩)
              have hS_eq : (∑ z, min (w1 (emb0 (e0 z)).1 + w2 (emb0 (e0 z)).1) 5) = ∑ z, min (w1 (emb0 z).1 + w2 (emb0 z).1) 5 :=
                Equiv.sum_comp e0 (fun z => min (w1 (emb0 z).1 + w2 (emb0 z).1) 5)
              rw [hE_eq, hS_eq]; exact hT_H0
            let hR0_iso : R0 ≃g H0 := { toEquiv := e0, map_rel_iff' := Iff.rfl }
            exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 159 5 4 0 11 9 3 3 true false
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              R0 (fun z => w1 (emb0 (e0 z)).1) (fun z => w2 (emb0 (e0 z)).1) (fun z => min (w1 (emb0 (e0 z)).1 + w2 (emb0 (e0 z)).1) 5)
              hR0b (fun k hk ⟨c⟩ => hR0free k hk ⟨⟨hR0_iso.toHom.comp c.toHom, hR0_iso.injective.comp c.injective⟩⟩)
              (fun z => hw _) (fun _ => min_le_right _ _) hT_R0 (fun _ => by simp)
              (fun x y hxy hs => by
                have hs' : (e0 x).isLeft = (e0 y).isLeft := by cases x <;> cases y <;> simp [e0] at hs ⊢
                have ht := hsame0 (e0 x) (e0 y) (fun h => hxy (e0.injective h)) hs'
                exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩,
                       fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩⟩)
              (fun x y hxl hyr => by
                have hxl' : (e0 x).isLeft = true := by cases x <;> simp [e0] at hxl ⊢
                have hyr' : (e0 y).isRight = true := by cases y <;> simp [e0] at hyr ⊢
                have ht := hopp0 (e0 x) (e0 y) hxl' hyr'
                exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩,
                       fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩⟩)
              [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
              (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
              (fun K hpaths x hx y hy hxL hyR hxy => by
                have hraw := hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) (fun z => hw (emb0 (e0 z)).1)
                  (fun u v h1' h2' => by
                    have h1'' : (e0 u).isLeft = true := by cases u <;> simp [e0] at h1' ⊢
                    have h2'' : (e0 v).isRight = true := by cases v <;> simp [e0] at h2' ⊢
                    have ht := hopp0 (e0 u) (e0 v) h1'' h2''
                    exact ⟨fun forb hf => ht.1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩,
                           fun forb hf => ht.2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩⟩)
                  [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega) K hpaths x hx y hy hxL hyR hxy
                have hP_fwd := hpaths x hx y hy hxL hyR hxy
                have hP_rev : ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + 4 - 2 ≤ 6 ∧ ∀ j < 3, ∃ P : R0.Walk y x, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
                  obtain ⟨l0, ha, hb, hP⟩ := hP_fwd; exact ⟨l0, ha, hb, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩
                have hcg1_r : ∀ u v, R0.Adj u v → ∀ l0, 2 ≤ l0 → l0 + 4 - 2 ≤ 6 → (∀ ell, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R0.Walk u v, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 4 (w1 (emb0 (e0 u)).1) (w1 (emb0 (e0 v)).1) :=
                  fun u v huv l0 ha hb hP => hcg1_0 (e0 u) (e0 v) huv l0 ha hb fun ell h1' h2' => by obtain ⟨P, hPp, hPl⟩ := hP ell h1' h2'; exact ⟨P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩
                have hcg2_r : ∀ u v, R0.Adj u v → ∀ l0, 2 ≤ l0 → l0 + 4 - 2 ≤ 6 → (∀ ell, l0 ≤ ell → ell ≤ l0 + 4 - 2 → ∃ P : R0.Walk u v, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 4 (w2 (emb0 (e0 u)).1) (w2 (emb0 (e0 v)).1) :=
                  fun u v huv l0 ha hb hP => hcg2_0 (e0 u) (e0 v) huv l0 ha hb fun ell h1' h2' => by obtain ⟨P, hPp, hPl⟩ := hP ell h1' h2'; exact ⟨P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩
                exact ⟨⟨hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).1) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed1_0 (e0 u) (e0 v) huv) hcg1_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.1.1 hP_fwd,
                        hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).1) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed1_0 (e0 u) (e0 v) huv) hcg1_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.1.2 hP_rev⟩,
                       ⟨hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).2) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed2_0 (e0 u) (e0 v) huv) hcg2_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 hP_fwd,
                        hoj_ck_refine 21 (fun z => (hw (emb0 (e0 z)).1).2) (by omega) (by omega) (by omega) (by omega) (by omega) (fun u v huv => hed2_0 (e0 u) (e0 v) huv) hcg2_r [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 hP_rev⟩⟩)
              (hpig_of_2path (fun z => (hw (emb0 (e0 z)).1).1) (fun u v huv hs => by
                have hs' : (e0 u).isLeft = (e0 v).isLeft := by cases u <;> cases v <;> simp [e0] at hs ⊢
                exact fun forb hf => (hsame0 (e0 u) (e0 v) (fun h => huv (e0.injective h)) hs').1 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩)
                [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
              (hpig_of_2path (fun z => (hw (emb0 (e0 z)).1).2) (fun u v huv hs => by
                have hs' : (e0 u).isLeft = (e0 v).isLeft := by cases u <;> cases v <;> simp [e0] at hs ⊢
                exact fun forb hf => (hsame0 (e0 u) (e0 v) (fun h => huv (e0.injective h)) hs').2 forb fun r hr hfr => by obtain ⟨h, h1, h2, j, hj, hjr, P, hPp, hPl⟩ := hf r hr hfr; exact ⟨h, h1, h2, j, hj, hjr, P.map hR0_iso.toHom, by rw [Walk.isPath_def, Walk.support_map]; exact hPp.support_nodup.map hR0_iso.injective, by simp [hPl]⟩)
                [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
              (fun _ kk hk1 hkm => by
                have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
                rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
                · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
                · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
                · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
                · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
                · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
              ok_br_b71144_hh_isoY
      ·
        have hno44 : ∀ v : Fin 11 ⊕ Fin 10, w1 v + w2 v ≤ 7 := fun v => by
          have h1' := (hw v).1; have h2' := (hw v).2; by_contra hgt; exact h44 ⟨v, by omega, by omega⟩
        have hside_ex2 : ∀ sideL : Bool,
            (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sideL, (w1 v + w2 v)) ≤
            (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sideL, min (w1 v + w2 v) 5) + 2 := by
          intro sL
          let S := (Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL).filter fun v => 5 < w1 v + w2 v
          have hScard : S.card ≤ 1 := by
            by_contra hgt
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            have hx' := Finset.mem_filter.mp hx; have hx1 := Finset.mem_filter.mp hx'.1
            have hy' := Finset.mem_filter.mp hy; have hy1 := Finset.mem_filter.mp hy'.1
            have hs : x.isLeft = y.isLeft := by have h1' := beq_iff_eq.mp hx1.2; have h2' := beq_iff_eq.mp hy1.2; rw [h1', h2']
            have hfk := hkn x y hxy hs
            have hbad : exactKneserFullForb 7 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = true := by
              have hkn_all := ok_kn_12
              have hmx : (w1 x, w2 x) ∈ [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]].head! := by have hx1' := (hw x).1; have hx2' := (hw x).2; interval_cases w1 x <;> interval_cases w2 x <;> first | omega | decide
              have hmy : (w1 y, w2 y) ∈ [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]].head! := by have hy1' := (hw y).1; have hy2' := (hw y).2; interval_cases w1 y <;> interval_cases w2 y <;> first | omega | decide
              have hmem_cl := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hkn_all).2 [[(4, 4), (3, 4), (4, 3), (2, 4), (3, 3), (4, 2)]].head! (by decide)
              exact List.all_eq_true.mp (List.all_eq_true.mp hmem_cl (w1 x, w2 x) hmx) (w1 y, w2 y) hmy
            rw [hbad] at hfk; cases hfk
          have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL) (fun v => 5 < w1 v + w2 v) (fun v => (w1 v + w2 v) - min (w1 v + w2 v) 5)).symm
          have hdiff : (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL, ((w1 v + w2 v) - min (w1 v + w2 v) 5)) ≤ 2 := by
            rw [hsplit]
            have hzero : (∑ v ∈ (Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL).filter fun v => ¬ (5 < w1 v + w2 v), ((w1 v + w2 v) - min (w1 v + w2 v) 5)) = 0 :=
              Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
            have hhi : (∑ v ∈ S, ((w1 v + w2 v) - min (w1 v + w2 v) 5)) ≤ S.card * 2 := by
              calc (∑ v ∈ S, ((w1 v + w2 v) - min (w1 v + w2 v) 5)) ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum fun v _ => by have := hno44 v; omega
                _ = S.card * 2 := by simp
            rw [hzero, add_zero]; dsimp only [S] at hhi hScard ⊢; omega
          have hadd : (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL, (w1 v + w2 v)) =
              (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL, min (w1 v + w2 v) 5) +
              (∑ v ∈ Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == sL, ((w1 v + w2 v) - min (w1 v + w2 v) 5)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by omega
          omega
        have hsum_wc4 : (∑ v : Fin 11 ⊕ Fin 10, (w1 v + w2 v)) ≤ (∑ v : Fin 11 ⊕ Fin 10, min (w1 v + w2 v) 5) + 4 := by
          have h1' := hside_ex2 true; have h2' := hside_ex2 false
          have hdisj : Disjoint (Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == true) (Finset.univ.filter fun v : Fin 11 ⊕ Fin 10 => v.isLeft == false) :=
            Finset.disjoint_left.mpr fun v ha hb => by rw [Finset.mem_filter] at ha hb; cases v <;> simp at ha hb
          have hun : (Finset.univ : Finset (Fin 11 ⊕ Fin 10)) = (Finset.univ.filter fun v => v.isLeft == true) ∪ (Finset.univ.filter fun v => v.isLeft == false) := by ext v; cases v <;> simp
          have hsp1 : (∑ v : Fin 11 ⊕ Fin 10, (w1 v + w2 v)) = (∑ v ∈ Finset.univ.filter fun v => v.isLeft == true, (w1 v + w2 v)) + (∑ v ∈ Finset.univ.filter fun v => v.isLeft == false, (w1 v + w2 v)) := by rw [hun, Finset.sum_union hdisj]; rfl
          have hsp2 : (∑ v : Fin 11 ⊕ Fin 10, min (w1 v + w2 v) 5) = (∑ v ∈ Finset.univ.filter fun v => v.isLeft == true, min (w1 v + w2 v) 5) + (∑ v ∈ Finset.univ.filter fun v => v.isLeft == false, min (w1 v + w2 v) 5) := by rw [hun, Finset.sum_union hdisj]; rfl
          omega
        exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 1 4 4 166 5 4 0 11 10 3 3 true false
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 166 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
          [4, 3, 2, 1, 0] [4, 3, 2, 1, 0] [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] [4, 1, 0, 0, 0] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]] [[4, 4, 4, 4, 4], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
          (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_9 ok_op_14 ok_op_14
          (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 4) (W2 := 4) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [4, 2, 2, 0, 0] (by decide) (by decide) ok_op_16 ok_op_16 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 21 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 21 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, ⟨hoj_ck_refine 21 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy hraw.2.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 21 (fun v => (hw v).2) (by omega) (by omega) (by omega) (by omega) (by omega) (hed2 rfl (by omega)) (hcg2 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 1, 0, 0, 0] (by decide) hxy.symm hraw.2.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩⟩)
          (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
          (hpig_of_2path (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
          (fun _ kk hk1 hkm => by
            have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, by decide, ok_st_11, ok_st_11⟩
            · exact ⟨by decide, by decide, ok_st_44, ok_st_44⟩
            · exact ⟨by decide, by decide, ok_st_45, ok_st_45⟩
            · exact ⟨by decide, by decide, ok_st_46, ok_st_46⟩
            · exact ⟨by decide, by decide, ok_st_47, ok_st_47⟩
            · exact ⟨by decide, by decide, ok_st_48, ok_st_48⟩)
          ok_br_b71144_hh_no44
private lemma close_R2_box_7_1_2_3_2 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 10 ⊕ Fin 9))
    (w1 w2 : Fin 10 ⊕ Fin 9 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 3 ∧ w2 v ≤ 2)
    (heC1 : eC1 ≤ svBoundMicro 7 1 3)
    (heC2 : eC2 ≤ svBoundMicro 7 2 2)
    (he12 : e12 ≤ e12Micro 7 1 2 3 2)
    (hm5_11 : 7 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 2) 2 (fun r => forb ((7 + 2 - r) % (7 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 4) + 2 := by
    have h := sum_wc_of_kneser hw hkn [[(3, 2)]] ok_kn_13
    have hex : cliqueExCap 4 [[(3, 2)]] = 1 := by decide
    omega
  have hbase : svBoundMicro 7 1 3 + svBoundMicro 7 2 2 + e12Micro 7 1 2 3 2 = 79 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 2 3 2 153 4 5 0 10 9 3 3 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 4) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 153 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 4 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [3, 2, 2, 0] [2, 2, 2] [3, 2, 1, 0] [2, 2, 1] [3, 2, 1, 0] [2, 2, 1] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_4 ok_st_6 ok_op_5 ok_op_8
    (hoj_of_table57 (W1 := 3) (W2 := 2) (delta := 5) hw htrade_opp [3, 2, 1, 0] [2, 2, 1] (by decide) (by decide) ok_op_7 ok_op_9 (by omega))
    (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
    (hpig_triv (fun v => (hw v).2))
    (fun h => by cases h)
    ok_br_b71232
private lemma close_R2_box_7_1_2_3_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 10 ⊕ Fin 9))
    (w1 w2 : Fin 10 ⊕ Fin 9 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 3 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 7 1 3)
    (heC2 : eC2 ≤ svBoundMicro 7 2 3)
    (he12 : e12 ≤ e12Micro 7 1 2 3 3)
    (hm5_11 : 7 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 2) 2 (fun r => forb ((7 + 2 - r) % (7 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 5) + 2 := by
    have h := sum_wc_of_kneser hw hkn [[(3, 3)]] ok_kn_14
    have hex : cliqueExCap 5 [[(3, 3)]] = 1 := by decide
    omega
  have hbase : svBoundMicro 7 1 3 + svBoundMicro 7 2 3 + e12Micro 7 1 2 3 3 = 75 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 2 3 3 157 5 4 0 10 9 3 4 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 157 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [3, 3, 2, 1] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [3, 2, 2, 0] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_7 ok_st_8 ok_op_10 ok_op_11
    (hoj_of_table57 (W1 := 3) (W2 := 3) (delta := 4) hw htrade_opp [3, 2, 2, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_12 ok_op_13 (by omega))
    (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [3, 3, 2, 1] (by decide) ok_st_5 (fun a h1 h2 => by interval_cases a <;> decide))
    (hpig_triv (fun v => (hw v).2))
    (fun h => by cases h)
    ok_br_b71233
private lemma close_R2_box_7_1_2_4_1 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 10 ⊕ Fin 9))
    (w1 w2 : Fin 10 ⊕ Fin 9 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 4 ∧ w2 v ≤ 1)
    (heC1 : eC1 ≤ svBoundMicro 7 1 4)
    (heC2 : eC2 ≤ svBoundMicro 7 2 1)
    (he12 : e12 ≤ e12Micro 7 1 2 4 1)
    (hm5_11 : 7 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 2) 2 (fun r => forb ((7 + 2 - r) % (7 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ ∑ v, min (w1 v + w2 v) 5 := Finset.sum_le_sum fun v _ => by have := hw v; omega
  have hbase : svBoundMicro 7 1 4 + svBoundMicro 7 2 1 + e12Micro 7 1 2 4 1 = 82 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 2 4 1 152 5 4 0 10 9 3 2 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 152 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [4, 3, 2, 1, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [4, 2, 2, 0, 0] [1, 1] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_10 ok_op_14 ok_op_15
    (hoj_of_table57 (W1 := 4) (W2 := 1) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [1, 1] (by decide) (by decide) ok_op_16 ok_op_17 (by omega))
    (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
    (hpig_triv (fun v => (hw v).2))
    (fun h => by cases h)
    ok_br_b71241
private lemma close_R2_box_7_1_2_4_2 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 10 ⊕ Fin 9))
    (w1 w2 : Fin 10 ⊕ Fin 9 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 4 ∧ w2 v ≤ 2)
    (heC1 : eC1 ≤ svBoundMicro 7 1 4)
    (heC2 : eC2 ≤ svBoundMicro 7 2 2)
    (he12 : e12 ≤ e12Micro 7 1 2 4 2)
    (hm5_11 : 7 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 2) 2 (fun r => forb ((7 + 2 - r) % (7 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 5) + 2 := by
    have h := sum_wc_of_kneser hw hkn [[(4, 2)]] ok_kn_16
    have hex : cliqueExCap 5 [[(4, 2)]] = 1 := by decide
    omega
  have hs1 : svBoundMicro 7 1 4 = 24 := by decide
  have hs2 : svBoundMicro 7 2 2 = 27 := by decide
  have hs12 : e12Micro 7 1 2 4 2 = 28 := by decide
  by_cases hlo : eC1 ≤ 16
  ·
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 2 4 2 161 5 4 0 10 9 3 3 false false
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 161 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [] []
      (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_49 ok_op_14 ok_op_38
      (hoj_of_table57 (W1 := 4) (W2 := 2) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [2, 2, 2] (by decide) (by decide) ok_op_16 ok_op_39 (by omega))
      (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
      (hpig_triv (fun v => (hw v).2))
      (fun h => by cases h)
      ok_br_b71242_lo
  ·
    exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 2 4 2 153 5 4 0 10 9 3 3 false false
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 153 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
      [4, 3, 2, 1, 0] [2, 2, 2] [4, 2, 2, 0, 0] [2, 2, 2] [4, 2, 1, 0, 0] [2, 2, 2] [] []
      (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_49 ok_op_14 ok_op_38
      (fun K hpaths x hx y hy hxL hyR hxy => let hraw := (hoj_of_table57 (W1 := 4) (W2 := 2) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [2, 2, 2] (by decide) (by decide) ok_op_16 ok_op_39 (by omega)) K hpaths x hx y hy hxL hyR hxy; ⟨⟨hoj_ck_refine 16 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 2, 1, 0, 0] (by decide) hxy hraw.1.1 (hpaths x hx y hy hxL hyR hxy), hoj_ck_refine 16 (fun v => (hw v).1) (by omega) (by omega) (by omega) (by omega) (by omega) (hed1 rfl (by omega)) (hcg1 rfl (by omega) 4 (by omega) (by omega)) [4, 2, 2, 0, 0] [4, 2, 1, 0, 0] (by decide) hxy.symm hraw.1.2 (by obtain ⟨l0, h1, h2, hP⟩ := hpaths x hx y hy hxL hyR hxy; exact ⟨l0, h1, h2, fun j hj => by obtain ⟨P, hPp, hPl⟩ := hP j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩⟩)⟩, (hraw.2)⟩)
      (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
      (hpig_triv (fun v => (hw v).2))
      (fun h => by cases h)
      ok_br_b71242_hi
private lemma close_R2_box_7_1_2_4_3 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (R : SimpleGraph (Fin 10 ⊕ Fin 9))
    (w1 w2 : Fin 10 ⊕ Fin 9 → ℕ)
    (eC1 eC2 e12 : ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 4 ∧ w2 v ≤ 3)
    (heC1 : eC1 ≤ svBoundMicro 7 1 4)
    (heC2 : eC2 ≤ svBoundMicro 7 2 3)
    (he12 : e12 ≤ e12Micro 7 1 2 4 3)
    (hm5_11 : 7 = 5 → 1 = 1 → 2 = 1 → eC1 + eC2 + e12 ≤ 38)
    (htot : (4 * 7 - 1) * (4 * 7 - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hed1 : 1 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w1 x) (w1 y) = 0 → False) ∧ eC1 ≤ edgeCKVal 7 (w1 x) (w1 y))
    (hed2 : 2 = 1 → 7 ≤ 8 → ∀ x y, R.Adj x y → (edgeCKVal 7 (w2 x) (w2 y) = 0 → False) ∧ eC2 ≤ edgeCKVal 7 (w2 x) (w2 y))
    (hcg1 : 1 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC1 ≤ crossGhlmCKVal 7 delta (w1 x) (w1 y))
    (hcg2 : 2 = 1 → 6 ≤ 7 → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 - 1 → (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) → eC2 ≤ crossGhlmCKVal 7 delta (w2 x) (w2 y))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 + 2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 1 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w1 y ≤ exactMaxT (7 + 1) 1 forb (w1 x) ∧ w1 x ≤ exactMaxT (7 + 1) 1 (fun r => forb ((7 + 1 - r) % (7 + 1))) (w1 y)) ∧ (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 7 + 2 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 7 + 2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 + 2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) → w2 y ≤ exactMaxT (7 + 2) 2 forb (w2 x) ∧ w2 x ≤ exactMaxT (7 + 2) 2 (fun r => forb ((7 + 2 - r) % (7 + 2))) (w2 y)))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 7 1 2 (w1 x) (w1 y) (w2 x) (w2 y) = false) : False := by
  have hsum_wc : (∑ v, (w1 v + w2 v)) ≤ (∑ v, min (w1 v + w2 v) 5) + 4 := by
    have h := sum_wc_of_kneser hw hkn [[(4, 3), (3, 3), (4, 2)]] ok_kn_17
    have hex : cliqueExCap 5 [[(4, 3), (3, 3), (4, 2)]] = 2 := by decide
    omega
  have hbase : svBoundMicro 7 1 4 + svBoundMicro 7 2 3 + e12Micro 7 1 2 4 3 = 75 := by decide
  exact close_r2_57_core hghlm hjvz hzh hm5 htp 7 1 2 4 3 155 5 4 0 10 9 3 4 false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    R w1 w2 (fun v => min (w1 v + w2 v) 5) hRb hRfree hw (fun _ => min_le_right _ _) (by have hres : 155 ≤ bipEdgesIn R Finset.univ + ∑ v, min (w1 v + w2 v) 5 := (by omega); exact hres) (fun _ => by simp) htrade_same htrade_opp
    [4, 3, 2, 1, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [4, 2, 2, 0, 0] [3, 2, 2, 0] [] []
    (by decide) (by decide) (by decide) (by decide) ok_st_9 ok_st_8 ok_op_14 ok_op_11
    (hoj_of_table57 (W1 := 4) (W2 := 3) (delta := 4) hw htrade_opp [4, 2, 2, 0, 0] [3, 2, 2, 0] (by decide) (by decide) ok_op_16 ok_op_13 (by omega))
    (hpig_of_2path (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) [4, 3, 2, 1, 0] (by decide) ok_st_11 (fun a h1 h2 => by interval_cases a <;> decide))
    (hpig_triv (fun v => (hw v).2))
    (fun h => by cases h)
    ok_br_b71243
private lemma close_R2_5_7 (hghlm : BipGHLM) (hjvz : JacksonVZ) (hzh : ZhEngine)
    (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    (m : ℕ) (hm5_le : 5 ≤ m) (hm7_le : m ≤ 7) (hR2 : R2Micro m) : False := by
  rcases hR2 with ⟨d1, d2, hd1, hd1_7, hd12, hdsum, W1, W2, hW1, hW2, hWsym,
    R, w1, w2, eC1, eC2, e12, hRb, hRfree, hw, heC1, heC2, he12, hm5_11, htot,
    hed1, hed2, hcg1, hcg2, htrade_same, htrade_opp, hkn⟩
  have hW1' : W1 ≤ exactDmaxFast57 m d1 := hW1.trans (exactDmax_le_fast57 m d1 hm5_le hm7_le hd1 hd1_7)
  have hW2' : W2 ≤ exactDmaxFast57 m d2 := by
    by_cases hd2_7 : d2 ≤ 7
    · exact hW2.trans (exactDmax_le_fast57 m d2 hm5_le hm7_le (by omega) hd2_7)
    · have hle2 := exactDmax_le_two_of_large_d57 m d2 hm5_le hm7_le (by omega)
      have hfast2 : exactDmaxFast57 m d2 = 2 := by
        unfold exactDmaxFast57; have h57 : m = 5 ∨ m = 6 ∨ m = 7 := by omega
        rcases h57 with rfl | rfl | rfl <;> (split <;> first | omega | rfl)
      omega
  by_cases hmem : survList57.contains (m, d1, d2, W1, W2) = true
  · have hmem' : (m, d1, d2, W1, W2) ∈ survList57 := List.contains_iff_mem.mp hmem
    unfold survList57 at hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact close_R2_box_5_1_1_2_2 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_5_1_2_2_2 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_6_1_1_1_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_6_1_1_2_2 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_6_1_1_2_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_6_1_1_3_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_6_1_2_3_2 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_1_1_4 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_1_2_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_1_2_4 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_1_3_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_1_3_4 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_1_4_4 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_2_3_2 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_2_3_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_2_4_1 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_2_4_2 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
    · exact close_R2_box_7_1_2_4_3 hghlm hjvz hzh hm5 htp R w1 w2 eC1 eC2 e12 hRb hRfree hw heC1 heC2 he12 hm5_11 htot hed1 hed2 hcg1 hcg2 htrade_same htrade_opp hkn
  ·
    have h1 := List.all_eq_true.mp ok_nonSurvDead57 m (by simp; omega)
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
    by_cases h511 : m = 5 ∧ d1 = 1 ∧ d2 = 1
    · rw [if_pos h511] at h5
      rcases h511 with ⟨rfl, rfl, rfl⟩
      have hb := hm5_11 rfl rfl rfl
      omega
    · rw [if_neg h511] at h5
      omega
end Erdos556EvenH4R1H3R1H2
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro _ht2 _hfe hghlm hjvz htz hm5 htp _htm m hm5_le hm7_le hR
  rcases hR with hR2 | hR3
  · exact Erdos556EvenH4R1H3R1H2.close_R2_5_7 hghlm hjvz htz.2.2 hm5 htp m hm5_le hm7_le hR2
  · exact Erdos556EvenH4R1H3R1H2.close_R3_5_7 m hm5_le hm7_le hR3
