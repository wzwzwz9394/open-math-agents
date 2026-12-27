import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
namespace Erdos556EvenH4R1H4R1H3
open SimpleGraph Finset
open Sum (inl inr)
open scoped Classical
private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)
private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (univ.filter fun p : Fin a × Fin b =>
    inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ G.Adj (inl p.1) (inr p.2)).card
private def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G univ →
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
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (inl ⟨L + i.val, by omega⟩) (inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨L + i.val, by omega⟩)
        (inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G univ →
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
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j
private def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin a × Fin b =>
        G.Adj (inl p.1) (inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (univ.filter fun y : Fin b => G.Adj (inl x) (inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (univ.filter fun x : Fin a => G.Adj (inl x) (inr y)).card) →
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
      (∀ x : Fin a, t ≤ (univ.filter fun y : Fin y0 => G.Adj (inl x) (inr y)).card) →
      (∀ y : Fin y0, t ≤ (univ.filter fun x : Fin a => G.Adj (inl x) (inr y)).card) →
      a * y0 ≤ (univ.filter fun p : Fin a × Fin y0 => G.Adj (inl p.1) (inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * k)
private def Top1PeelAndKonig : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → D < u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (univ : Finset (Fin a ⊕ Fin b)) u ≤ D * bipEdgesIn G univ →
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
      T0 ≤ bipEdgesIn G univ + ∑ v : Fin a ⊕ Fin b, w v →
      (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
      ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
        T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
        ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v) ∧
  (∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
      (∀ e ∈ M, G.Adj (inl e.1) (inr e.2)) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ x : Fin a, ∀ y : Fin b, G.Adj (inl x) (inr y) → x ∈ CA ∨ y ∈ CY) ∧
      CA.card + CY.card = M.card) ∧
  (∀ (a b t : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    1 ≤ t →
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      bipEdgesIn G univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card))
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
    (∀ i : Fin 6, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    (∀ i : Fin 6, G.Adj (inl ⟨6 + i.val, by omega⟩) (inr ⟨6 + i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (inr ⟨6 + i.val, by omega⟩)
      (inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    ¬ (cycleGraph 10 ⊑ G) →
    (univ.filter fun p : Fin 12 × Fin 12 => G.Adj (inl p.1) (inr p.2)).card ≤ 38) ∧
  (∀ (m : ℕ) (_hm : m = 6 ∨ m = 7 ∨ m = 8),
    let L := m + 1
    let cap := if m = 6 then 14 else if m = 7 then 16 else 22
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (inl ⟨L + i.val, by omega⟩) (inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨L + i.val, by omega⟩)
        (inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤ cap)
private def exactDmax (m d : ℕ) : ℕ :=
  exactMaxT (m + d) d (fun _ => false) 0
private def svBoundMicro (m d W0 : ℕ) : ℕ :=
  if m = 5 ∧ d = 1 then 16
  else if d = 1 ∨ d = 2 then singleVertexCKVal m d W0
  else eCSharp m d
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
private def R1Micro (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ exactDmax m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ) (eC : ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    eC ≤ svBoundMicro m d W0 ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC + bipEdgesIn R univ + ∑ v, w v) ∧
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
lemma bipEdgesIn_univ_eq {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    bipEdgesIn G univ =
      (univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)).card := by
  unfold bipEdgesIn; simp only [mem_univ, true_and]
lemma bip_walk_parity {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) :
    (u.isLeft = v.isLeft ↔ P.length % 2 = 0) := by
  induction P with
  | nil => simp
  | @cons x y z hxy Q ih =>
    have hneq : x.isLeft ≠ y.isLeft := by
      rcases hbip x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> cases x <;> cases y <;> simp_all
    simp only [Walk.length_cons]
    cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;> simp_all <;> omega
lemma walk_len_le_two_sides {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) (hP : P.IsPath) :
    (u.isLeft → v.isLeft → P.length ≤ 2 * (a - 1) ∧ P.length ≤ 2 * b) ∧
    (u.isRight → v.isRight → P.length ≤ 2 * a ∧ P.length ≤ 2 * (b - 1)) ∧
    (u.isLeft ≠ v.isLeft → P.length ≤ 2 * a - 1 ∧ P.length ≤ 2 * b - 1) := by
  have hnodup : P.support.Nodup := hP.support_nodup
  have hlen_s : P.support.length = P.length + 1 := Walk.length_support P
  let L_list := P.support.filter fun z => z.isLeft
  let R_list := P.support.filter fun z => z.isRight
  have hL_le : L_list.length ≤ a := by
    have hnd : L_list.Nodup := hnodup.filter _
    let f : Fin a ⊕ Fin b → Finset (Fin a) := fun z => match z with | inl x => {x} | inr _ => ∅
    have hsub : L_list.toFinset ⊆ univ.image inl := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => exact mem_image_of_mem inl (mem_univ x)
      | inr y => simp at hz
    calc L_list.length = L_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (univ.image inl : Finset (Fin a ⊕ Fin b)).card := card_le_card hsub
      _ ≤ a := card_image_le.trans (by simp)
  have hR_le : R_list.length ≤ b := by
    have hnd : R_list.Nodup := hnodup.filter _
    have hsub : R_list.toFinset ⊆ univ.image inr := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => simp at hz
      | inr y => exact mem_image_of_mem inr (mem_univ y)
    calc R_list.length = R_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (univ.image inr : Finset (Fin a ⊕ Fin b)).card := card_le_card hsub
      _ ≤ b := card_image_le.trans (by simp)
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
        · intro _; simp only [Walk.support_cons, List.filter_cons, hx, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, Walk.length_cons]
          omega
        · intro h; rw [hxr] at h; cases h
      · have hyl : y0.isLeft = true := hy
        have hxr : x0.isRight = true := hx
        have hxl : x0.isLeft = false := by cases x0 <;> simp_all
        have hih := ih.1 hyl
        constructor
        · intro h; rw [hxl] at h; cases h
        · intro _; simp only [Walk.support_cons, List.filter_cons, hxl, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, Walk.length_cons]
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
lemma extract_bip_sub {aR bR : ℕ} (R : SimpleGraph (Fin aR ⊕ Fin bR))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin aR ⊕ Fin bR)) :
    let KA : Finset (Fin aR) := univ.filter fun x => inl x ∈ K
    let KY : Finset (Fin bR) := univ.filter fun y => inr y ∈ K
    ∃ (H : SimpleGraph (Fin KA.card ⊕ Fin KY.card))
      (emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR))),
      (∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val) ∧
      (∀ u, (emb u).val.isLeft ↔ u.isLeft) ∧
      (∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      K.card = KA.card + KY.card ∧
      bipEdgesIn R K = (univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (inl p.1) (inr p.2)).card ∧
      (∀ u : Fin KA.card ⊕ Fin KY.card,
        (univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card) ∧
      (∀ x : Fin KA.card,
        (univ.filter fun y : Fin KY.card => H.Adj (inl x) (inr y)).card =
        (K.filter (R.Adj (emb (inl x)).val)).card) ∧
      (∀ y : Fin KY.card,
        (univ.filter fun x : Fin KA.card => H.Adj (inl x) (inr y)).card =
        (K.filter (R.Adj (emb (inr y)).val)).card) := by
  intro KA KY
  let eA : Fin KA.card ≃ {x : Fin aR // x ∈ KA} := KA.equivFin.symm
  let eY : Fin KY.card ≃ {y : Fin bR // y ∈ KY} := KY.equivFin.symm
  let emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR)) :=
    { toFun := fun v => match v with
        | inl x => ⟨inl (eA x).1, (mem_filter.mp (eA x).2).2⟩
        | inr y => ⟨inr (eY y).1, (mem_filter.mp (eY y).2).2⟩
      invFun := fun ⟨z, hz⟩ => match z, hz with
        | inl x, hx => inl (eA.symm ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
        | inr y, hy => inr (eY.symm ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩)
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
  have hE : bipEdgesIn R K = (univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEdgesIn; symm
    refine card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨(mem_filter.mp (eA p.1).2).2, (mem_filter.mp (eY p.2).2).2, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eY.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨(eA.symm ⟨q.1, mem_filter.mpr ⟨mem_univ _, hq.1⟩⟩,
               eY.symm ⟨q.2, mem_filter.mpr ⟨mem_univ _, hq.2.1⟩⟩), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        change R.Adj (inl (eA (eA.symm _)).1) (inr (eY (eY.symm _)).1)
        rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
  have hdeg : ∀ u : Fin KA.card ⊕ Fin KY.card,
      (univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card := by
    intro u
    refine card_bij (fun w _ => (emb w).val) ?_ ?_ ?_
    · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨(emb w).2, hw⟩
    · intro w1 _ w2 _ h; exact emb.injective (Subtype.ext h)
    · intro z hz; rw [mem_filter] at hz
      refine ⟨emb.symm ⟨z, hz.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val (emb.apply_symm_apply _)⟩
      change R.Adj (emb u).val (emb (emb.symm ⟨z, hz.1⟩)).val
      rw [emb.apply_symm_apply]; exact hz.2
  refine ⟨H, emb, fun _ _ => Iff.rfl, fun u => by cases u <;> rfl, hHb, hKcard, hE, hdeg, ?_, ?_⟩
  · intro x; rw [← hdeg (inl x)]
    refine card_bij (fun y _ => inr y) (fun y hy => by simpa using hy) (fun _ _ _ _ h => Sum.inr.inj h) ?_
    intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
    cases w with
    | inl x' => exfalso; rcases hHb _ _ hw with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
    | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
  · intro y; rw [← hdeg (inr y)]
    refine card_bij (fun x _ => inl x) (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.symm)
      (fun _ _ _ _ h => Sum.inl.inj h) ?_
    intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
    cases w with
    | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, hw.symm⟩, rfl⟩
    | inr y' => exfalso; rcases hHb _ _ hw with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
lemma two_conn_of_iso {a b aR bR : ℕ}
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
lemma bipghlm_in_2conn {a b delta : ℕ} (hghlm : BipGHLM)
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h2c : H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected)
    (hd : 2 ≤ delta)
    (hdeg : ∀ v : Fin a ⊕ Fin b, delta ≤ (univ.filter fun w => H.Adj v w).card)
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
  have hsup_eq : H' ⊔ fromEdgeSet {s(x, y)} = H ⊔ fromEdgeSet {s(x, y)} := by
    ext u v; simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, H']
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have hne : u ≠ v := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      simp [h, hne]
    · simp [h]
  have h2c_sup : (H' ⊔ fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : Fin a ⊕ Fin b, ((H' ⊔ fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected := by
    rw [hsup_eq]
    have hle : H ≤ H ⊔ fromEdgeSet {s(x, y)} := le_sup_left
    constructor
    · haveI : Nonempty (Fin a ⊕ Fin b) := h2c.1.nonempty
      refine ⟨fun u v => ?_⟩
      obtain ⟨P⟩ := h2c.1 u v
      exact ⟨P.map (Hom.ofLE hle)⟩
    · intro v
      haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := (h2c.2 v).nonempty
      refine ⟨fun u w => ?_⟩
      obtain ⟨P⟩ := h2c.2 v u w
      let hom : H.induce {w | w ≠ v} →g (H ⊔ fromEdgeSet {s(x, y)}).induce {w | w ≠ v} :=
        { toFun := id, map_rel' := fun h => hle h }
      exact ⟨P.map hom⟩
  have hdeg' : ∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
      (delta - 1) + 1 ≤ (univ.filter fun w => H'.Adj v w).card := by
    intro v hvx hvy
    have heq : (univ.filter fun w => H'.Adj v w) = (univ.filter fun w => H.Adj v w) := by
      ext w; simp only [mem_filter, mem_univ, true_and, H']
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction⟩⟩
    rw [heq]; have := hdeg v; omega
  obtain ⟨ℓ, hℓ2, hpaths⟩ := hghlm a b h3 H' hH'b x y hxy hnotadj h2c_sup (delta - 1) (by omega)
    (fun v hvx hvy => by convert hdeg' v hvx hvy)
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hpaths j hj
  let hom : H' →g H := { toFun := id, map_rel' := fun h => h.1 }
  exact ⟨P.map hom, hPp.map Function.injective_id, by rw [Walk.length_map, hPl]⟩
def checkSameTradeTable (m d W k l0_min l0_max : ℕ) (tbl : List ℕ) : Bool :=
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
lemma same_trade_of_table {a b m d W k l0_min l0_max : ℕ}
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
def checkOppTradeTable (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (tbl : List ℕ) : Bool :=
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
lemma opp_trade_of_table {a b m d W k l0_min l0_max : ℕ} {hasEdge : Bool}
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
          Walk.cons (hadj hhe) Walk.nil,
          by simp [Walk.isPath_def, (hadj hhe).ne], rfl⟩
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
lemma cycle_of_path_and_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (k : ℕ) (hk : 2 ≤ k)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * k - 1) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hsup_len : P.support.length = 2 * k := by rw [Walk.length_support, hlen]; omega
  let f : Fin (2 * k) → V := fun i => P.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnd := hP.support_nodup
    have h1 : P.support[i.val]'(by omega) = P.support[j.val]'(by omega) := by
      rw [← Walk.getVert_eq_support_getElem P (by omega : i.val ≤ P.length),
          ← Walk.getVert_eq_support_getElem P (by omega : j.val ≤ P.length)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hf0 : f ⟨0, by omega⟩ = x := Walk.getVert_zero P
  have hflast : f ⟨2 * k - 1, by omega⟩ = y := by
    simp only [f, ← hlen]; exact Walk.getVert_length P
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
      have h := Walk.adj_getVert_succ P (by omega : t.val < P.length)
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
  rcases cycleGraph_adj'.mp huv with h | h
  · rw [hsub_add v u h]; exact (hstep v).symm
  · rw [hsub_add u v h]; exact hstep u
lemma lift_walk_emb {aK bK aR bR : ℕ}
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
  exact ⟨P.map hom, hP.map hinj, Walk.length_map hom P⟩
def checkDfreeTree (L d : ℕ) (dfC : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, hi => if isDfreeMask L d hi then dfC.any (fun c => c.contains hi) else true
  | k + 1, hi =>
    checkDfreeTree L d dfC k (2 * hi) &&
    (if (List.range d).all (fun j => if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true)
     then checkDfreeTree L d dfC k (2 * hi + 1)
     else true)
lemma shiftRight_succ_eq_div2 (mk k : ℕ) : mk >>> (k + 1) = (mk >>> k) / 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
lemma shiftRight_add_eq (mk k t : ℕ) : (mk >>> k) >>> t = mk >>> (k + t) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
lemma checkDfreeTree_sound (L d : ℕ) (dfC : List (List ℕ)) :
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
lemma dfree_cover_of_tree (L d : ℕ) (dfC : List (List ℕ))
    (hchk : checkDfreeTree L d dfC L 0 = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro mk hlt hdf
  have hsh : mk >>> L = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    exact Nat.div_eq_of_lt hlt
  exact checkDfreeTree_sound L d dfC L 0 (le_refl L) hchk mk hsh hdf
def checkExactMaxTLe (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ)) : Bool :=
  dfC.all fun cs => cs.all fun sm =>
    if popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1)) then
      let allowedT := (List.range L).foldl (fun acc t =>
        let ok := (List.range L).all fun s =>
          if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
        if ok then acc ||| (1 <<< t) else acc) 0
      dfC.all fun ct => ct.all fun tm =>
        if (tm &&& allowedT) == tm then decide (popcntL L tm ≤ bound) else true
    else true
lemma foldl_le_const {α : Type*} (l : List α) (f : ℕ → α → ℕ) (C : ℕ)
    (hf : ∀ acc x, x ∈ l → acc ≤ C → f acc x ≤ C) :
    ∀ init, init ≤ C → l.foldl f init ≤ C := by
  induction l with
  | nil => intro init h; exact h
  | cons hd tl ih =>
    intro init h
    exact ih (fun acc x hx => hf acc x (List.mem_cons_of_mem hd hx)) (f init hd) (hf init hd (List.mem_cons_self ..) h)
lemma exactMaxT_le_of_check (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ))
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
def checkSameTradeTableFast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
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
lemma checkSameTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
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
def checkOppTradeTableFast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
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
lemma checkOppTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ)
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
lemma cycle_of_path_and_cherry {V : Type*} {G : SimpleGraph V}
    {x y z : V} (hxz : G.Adj x z) (hzy : G.Adj z y) (j : ℕ) (hj : 1 ≤ j)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * j) (hz_not : z ∉ P.support) :
    cycleGraph (2 * (j + 1)) ⊑ G := by
  have hsup_len : P.support.length = 2 * j + 1 := by rw [Walk.length_support, hlen]
  let Q : G.Walk z y := Walk.cons hxz.symm P
  have hQ_path : Q.IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨hP, hz_not⟩
  have hQ_len : Q.length = 2 * (j + 1) - 1 := by
    simp only [Q, Walk.length_cons, hlen]; omega
  exact cycle_of_path_and_adj hzy (j + 1) (by omega) Q hQ_path hQ_len
def checkK23Forb (m d w0 : ℕ) : Bool :=
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
  decide (exactMaxT L d forb w0 < w0)
def checkK23ForbFast (m d w0 : ℕ) (dfC : List (List ℕ)) : Bool :=
  if w0 = 0 then false
  else
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    checkExactMaxTLe L forb w0 (w0 - 1) dfC
lemma checkK23Forb_of_fast (m d w0 : ℕ) (dfC : List (List ℕ))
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
lemma zarankiewicz_k23_bound {a b m d w0 delta : ℕ}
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
    rw [mem_filter] at hx1 hx2 hx3
    have hneq_z : ∀ x ∈ S, x ≠ z1 ∧ x ≠ z2 := fun x hx => by
      have hsame := hSside x hx x1 hx1.1
      constructor
      · intro h; subst h; rcases hRb x1 x hx1.2.1 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
      · intro h; subst h; rcases hRb x1 x hx1.2.2 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
    have hP1 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 1 := by
      refine ⟨Walk.cons hx1.2.1 (Walk.cons hx2.2.1.symm Walk.nil), ?_, rfl⟩
      simp [Walk.isPath_def, hx1.2.1.ne, hx2.2.1.ne.symm, h12]
    have hP2 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 2 := by
      refine ⟨Walk.cons hx1.2.1 (Walk.cons hx3.2.1.symm
        (Walk.cons hx3.2.2 (Walk.cons hx2.2.2.symm Walk.nil))), ?_, rfl⟩
      have h1z1 := (hneq_z x1 hx1.1).1; have h1z2 := (hneq_z x1 hx1.1).2
      have h2z1 := (hneq_z x2 hx2.1).1; have h2z2 := (hneq_z x2 hx2.1).2
      have h3z1 := (hneq_z x3 hx3.1).1; have h3z2 := (hneq_z x3 hx3.1).2
      simp [Walk.isPath_def, h12, h13, h23, h12.symm, h13.symm, h23.symm, hz12, h1z1, h1z2, h2z1, h2z2, h3z1, h3z2,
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
      refine sum_congr rfl fun x _ => ?_
      rw [card_eq_sum_ones, ← sum_filter]
      congr 1; ext p; simp only [mem_filter, mem_offDiag]; tauto
    rw [h1]
    calc delta * (delta - 1) * S.card = ∑ _ ∈ S, delta * (delta - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
        refine sum_le_sum fun x hx => ?_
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
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    calc (∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card)
        ≤ ∑ _ ∈ N.offDiag, 2 := sum_le_sum fun p hp =>
          hno3 p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2
      _ = N.offDiag.card * 2 := by simp
      _ = 2 * (N.card * (N.card - 1)) := by
        rw [Finset.offDiag_card, mul_comm]
        have : N.card * N.card - N.card = N.card * (N.card - 1) := by
          cases hn : N.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        rw [this]
  exact (hlower.trans hupper).trans_eq (mul_assoc 2 N.card (N.card - 1)).symm
def checkCherry3ConnTable (m d delta : ℕ) (tbl : List ℕ) : Bool :=
  let k := delta - 2
  let lmax := m - 2 - (k - 1)
  (List.range tbl.length).all fun wS =>
    (List.range lmax).all fun di =>
      let l0 := 1 + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (exactMaxT L d forb wS ≤ tbl.getD wS 0)
def checkCherry3ConnTableFast (m d delta : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  let k := delta - 2
  let lmax := m - 2 - (k - 1)
  (List.range tbl.length).all fun wS =>
    (List.range lmax).all fun di =>
      let l0 := 1 + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
lemma checkCherry3ConnTable_of_fast (m d delta : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkCherry3ConnTableFast m d delta dfC tbl = true) :
    checkCherry3ConnTable m d delta tbl = true := by
  unfold checkCherry3ConnTable; rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi; rw [decide_eq_true_eq]
  exact exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov
    (List.all_eq_true.mp (List.all_eq_true.mp hfast wS hwS) di hdi)
lemma cherry_3conn_of_table {a b m d delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    {K : Finset (Fin a ⊕ Fin b)} (hK4 : 4 ≤ K.card)
    (hK2c : ∀ z : (K : Set (Fin a ⊕ Fin b)), ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ z}).Connected)
    (hK3c : ∀ z1 z2 : (K : Set (Fin a ⊕ Fin b)), z1 ≠ z2 →
      ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ z1 ∧ q ≠ z2}).Connected)
    (hdel3 : 3 ≤ delta) (hdelm : delta ≤ m)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (tbl : List ℕ) (hchk : checkCherry3ConnTable m d delta tbl = true)
    {x y z : Fin a ⊕ Fin b} (hxK : x ∈ K) (hyK : y ∈ K) (hzK : z ∈ K)
    (hxy : x ≠ y) (hxz : R.Adj x z) (hzy : R.Adj z y)
    (hwx : w x < tbl.length) :
    w y ≤ tbl.getD (w x) 0 := by
  let Kz := K.erase z
  have hKz3 : 3 ≤ Kz.card := by rw [card_erase_of_mem hzK]; omega
  obtain ⟨Hz, emb, hadj, hisL, hHzb, hKzcard, _, hdegHz, _, _⟩ := extract_bip_sub R hRb Kz
  have hxKz : x ∈ Kz := mem_erase.mpr ⟨hxz.ne, hxK⟩
  have hyKz : y ∈ Kz := mem_erase.mpr ⟨hzy.ne.symm, hyK⟩
  have hHz2c : Hz.Connected ∧ ∀ v, (Hz.induce {q | q ≠ v}).Connected := by
    let iso1 : Hz ≃g (R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ ⟨z, hzK⟩} :=
      { toFun := fun v => ⟨⟨(emb v).val, (mem_erase.mp (emb v).2).2⟩,
          fun h => (mem_erase.mp (emb v).2).1 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨u, hu⟩, hne⟩ => emb.symm ⟨u, mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hu⟩⟩
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨u, hu⟩, hne⟩ => by
          apply Subtype.ext; apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (emb.apply_symm_apply ⟨u, mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hu⟩⟩)
        map_rel_iff' := fun {u v} => (hadj u v).symm }
    constructor
    · haveI : Nonempty (Fin (univ.filter fun x : Fin a => inl x ∈ Kz).card ⊕
          Fin (univ.filter fun y : Fin b => inr y ∈ Kz).card) := by
        obtain ⟨w0⟩ := (hK2c ⟨z, hzK⟩).nonempty; exact ⟨iso1.symm w0⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨P⟩ := hK2c ⟨z, hzK⟩ (iso1 u) (iso1 v)
      exact ⟨(P.map iso1.symm.toHom).copy (iso1.symm_apply_apply u) (iso1.symm_apply_apply v)⟩
    · intro v
      let vK : (K : Set (Fin a ⊕ Fin b)) := ⟨(emb v).val, (mem_erase.mp (emb v).2).2⟩
      have hvz : vK ≠ ⟨z, hzK⟩ := fun h => (mem_erase.mp (emb v).2).1 (congrArg Subtype.val h)
      haveI : Nonempty ({q | q ≠ v} : Set _) := by
        obtain ⟨⟨⟨r, hr⟩, hr1, hr2⟩⟩ := (hK3c ⟨z, hzK⟩ vK hvz.symm).nonempty
        exact ⟨⟨emb.symm ⟨r, mem_erase.mpr ⟨fun h => hr1 (Subtype.ext h), hr⟩⟩,
          fun h => hr2 (Subtype.ext (by have h1 := congrArg (fun t => (emb t).val) h; simpa using h1))⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨q, hq⟩ => ?_⟩
      let uK : (K : Set (Fin a ⊕ Fin b)) := ⟨(emb u).val, (mem_erase.mp (emb u).2).2⟩
      let qK : (K : Set (Fin a ⊕ Fin b)) := ⟨(emb q).val, (mem_erase.mp (emb q).2).2⟩
      have hu' : uK ≠ ⟨z, hzK⟩ ∧ uK ≠ vK :=
        ⟨fun h => (mem_erase.mp (emb u).2).1 (congrArg Subtype.val h),
         fun h => hu (emb.injective (Subtype.ext (by simpa [uK, vK] using congrArg Subtype.val h)))⟩
      have hq' : qK ≠ ⟨z, hzK⟩ ∧ qK ≠ vK :=
        ⟨fun h => (mem_erase.mp (emb q).2).1 (congrArg Subtype.val h),
         fun h => hq (emb.injective (Subtype.ext (by simpa [qK, vK] using congrArg Subtype.val h)))⟩
      obtain ⟨P⟩ := hK3c ⟨z, hzK⟩ vK hvz.symm ⟨uK, hu'⟩ ⟨qK, hq'⟩
      let hom : ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {r | r ≠ ⟨z, hzK⟩ ∧ r ≠ vK}) →g Hz.induce {r | r ≠ v} :=
        { toFun := fun r =>
            ⟨emb.symm ⟨r.1.1, mem_erase.mpr ⟨fun h => r.2.1 (Subtype.ext h), r.1.2⟩⟩,
             fun h => r.2.2 (Subtype.ext (by
               have h1 := congrArg (fun t => (emb t).val) h
               simpa [vK] using h1))⟩
          map_rel' := fun {r1 r2} h => (hadj _ _).mpr (by
            change R.Adj (emb (emb.symm _)).val (emb (emb.symm _)).val
            rw [emb.apply_symm_apply, emb.apply_symm_apply]; exact h) }
      exact ⟨(P.map hom).copy
        (Subtype.ext (emb.injective (by change emb (emb.symm _) = emb u; rw [emb.apply_symm_apply])))
        (Subtype.ext (emb.injective (by change emb (emb.symm _) = emb q; rw [emb.apply_symm_apply])))⟩
  have hHz_deg : ∀ v, delta - 1 ≤ (univ.filter fun q => Hz.Adj v q).card := by
    intro v; rw [hdegHz v]
    have h1 := hKdeg (emb v).val (mem_erase.mp (emb v).2).2
    have hsub : K.filter (R.Adj (emb v).val) ⊆ insert z (Kz.filter (R.Adj (emb v).val)) := by
      intro q hq; rw [mem_filter] at hq
      by_cases hqz : q = z
      · subst hqz; exact mem_insert_self q _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hqz, hq.1⟩, hq.2⟩)
    have hcard := (card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  let x' := emb.symm ⟨x, hxKz⟩
  let y' := emb.symm ⟨y, hyKz⟩
  have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (emb.symm.injective h))
  obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm Hz hHzb hHz2c (by omega) hHz_deg (by omega) x' y' hne'
  have hsame : x.isLeft = y.isLeft := by
    rcases hRb x z hxz with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;>
    rcases hRb z y hzy with ⟨hz2, hy⟩ | ⟨hz2, hy⟩ <;>
    cases x <;> cases y <;> cases z <;> simp at hx hz hz2 hy ⊢
  have hx'y' : x'.isLeft = y'.isLeft := by
    have h1 := hisL x'; have h2 := hisL y'
    have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hxKz⟩)
    have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hyKz⟩)
    rw [he1] at h1; rw [he2] at h2
    cases hxL : x'.isLeft <;> cases hyL : y'.isLeft <;> simp only [hxL, hyL] at h1 h2 ⊢
    · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
    · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
  have hev : ℓ % 2 = 0 := by
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have := (bip_walk_parity hHzb P0).mp hx'y'; rw [hP0l] at this; omega
  let l0 := ℓ / 2
  have hpaths : ∀ j : ℕ, j < delta - 2 →
      ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) ∧ z ∉ P.support := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hPex j hj
    let hom : Hz →g R := { toFun := fun v => (emb v).val, map_rel' := fun h => (hadj _ _).mp h }
    have hinj : Function.Injective hom := fun u v h => emb.injective (Subtype.ext h)
    have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hxKz⟩)
    have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hyKz⟩)
    refine ⟨(P.map hom).copy he1 he2,
      by rw [Walk.isPath_def, Walk.support_copy]; exact (hPp.map hinj).support_nodup,
      by rw [Walk.length_copy, Walk.length_map, hPl]; omega, ?_⟩
    intro hzmem
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hzmem
    obtain ⟨v, _, hvz⟩ := hzmem
    exact (mem_erase.mp (emb v).2).1 hvz
  have hl0_hi : l0 + (delta - 2) - 1 ≤ m - 2 := by
    by_contra hbig; push_neg at hbig
    obtain ⟨P, hPp, hPl, hznot⟩ := hpaths (delta - 3) (by omega)
    have hk_ge : m ≤ (l0 + (delta - 3)) + 1 := by omega
    exact hRfree ((l0 + (delta - 3)) + 1) hk_ge
      (cycle_of_path_and_cherry hxz hzy (l0 + (delta - 3)) (by omega) P hPp hPl hznot)
  have hP1 : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * 1 := by
    refine ⟨Walk.cons hxz (Walk.cons hzy Walk.nil), ?_, rfl⟩
    simp [Walk.isPath_def, hxz.ne, hzy.ne, hxy]
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
      (List.range (delta - 2)).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [Bool.or_eq_true] at hfr2
    rcases hfr2 with hch | hp
    · rw [decide_eq_true_eq] at hch
      exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hch, hP1⟩
    · rw [List.any_eq_true] at hp; obtain ⟨j, hj, hdec⟩ := hp; rw [List.mem_range] at hj
      rw [decide_eq_true_eq] at hdec
      obtain ⟨P, hPp, hPl, _⟩ := hpaths j hj
      exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, P, hPp, hPl⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - 1) (List.mem_range.mpr (by omega))
  have hdi : 1 + (l0 - 1) = l0 := by omega
  simp only [hdi, decide_eq_true_eq] at h2
  exact h1.trans h2
lemma top2_cherry_discharge_step {a b : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)}
    {K E : Finset (Fin a ⊕ Fin b)} (hEK : E ⊆ K)
    {u : Fin a ⊕ Fin b → ℕ} {D delta ds shift m : ℕ}
    (hKm : 2 * m ≤ K.card) (hm2 : 2 ≤ m)
    (hphi : phi2 K u < D * bipEdgesIn R K)
    (hE_ind : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y)
    (hE_deg : ∀ x ∈ E, delta ≤ (K.filter (R.Adj x)).card)
    (hN_le1 : ∀ z ∈ K, (E.filter (R.Adj z)).card ≤ 1)
    (hshift : 2 * ds ≤ (2 * m - 2) * shift)
    (hu_ge : ∀ z ∈ K, z ∉ E → ds + shift ≤ u z)
    (hu_E : ∀ x ∈ E, shift ≤ u x + delta * ds) :
    let u_new : Fin a ⊕ Fin b → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - shift
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - shift
      else u v - shift
    phi2 K u_new < D * bipEdgesIn R K := by
  intro u_new
  let NE := (K \ E).filter fun z => (E.filter (R.Adj z)).Nonempty
  have hNE_ge : delta * E.card ≤ NE.card := by
    have h1 : delta * E.card ≤ ∑ x ∈ E, (K.filter (R.Adj x)).card := by
      calc delta * E.card = ∑ _ ∈ E, delta := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ E, (K.filter (R.Adj x)).card := sum_le_sum hE_deg
    have h2 : (∑ x ∈ E, (K.filter (R.Adj x)).card) = ∑ z ∈ K \ E, (E.filter (R.Adj z)).card := by
      trans (∑ x ∈ E, ∑ z ∈ K \ E, if R.Adj x z then 1 else 0)
      · refine sum_congr rfl fun x hx => ?_
        rw [card_eq_sum_ones, ← sum_filter]
        congr 1; ext z; simp only [mem_filter, mem_sdiff]
        exact ⟨fun ⟨hzK, hadj⟩ => ⟨⟨hzK, fun hzE => hE_ind x hx z hzE hadj⟩, hadj⟩, fun ⟨⟨hzK, _⟩, hadj⟩ => ⟨hzK, hadj⟩⟩
      · rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [card_eq_sum_ones, ← sum_filter]
        congr 1; ext x; simp only [mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    have h3 : (∑ z ∈ K \ E, (E.filter (R.Adj z)).card) ≤ NE.card := by
      calc (∑ z ∈ K \ E, (E.filter (R.Adj z)).card)
          = ∑ z ∈ NE, (E.filter (R.Adj z)).card := by
            symm; refine sum_subset (filter_subset _ _) fun z hz hzn => ?_
            simp only [NE, mem_filter, not_and] at hzn
            exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (hzn hz))
        _ ≤ ∑ _ ∈ NE, 1 := sum_le_sum fun z hz => hN_le1 z (mem_sdiff.mp (mem_filter.mp hz).1).1
        _ = NE.card := by simp
    omega
  have hsum_new : (∑ v ∈ K, u_new v) + K.card * shift + NE.card * ds = (∑ v ∈ K, u v) + E.card * (delta * ds) := by
    have hsplit : (∑ v ∈ K, u_new v) = (∑ v ∈ E, u_new v) + (∑ v ∈ NE, u_new v) + (∑ v ∈ (K \ E) \ NE, u_new v) := by
      have h1 := (sum_sdiff hEK (f := u_new)).symm
      have hNE_sub : NE ⊆ K \ E := filter_subset _ _
      have h2 := (sum_sdiff hNE_sub (f := u_new)).symm
      omega
    have hsplit_u : (∑ v ∈ K, u v) = (∑ v ∈ E, u v) + (∑ v ∈ NE, u v) + (∑ v ∈ (K \ E) \ NE, u v) := by
      have h1 := (sum_sdiff hEK (f := u)).symm
      have hNE_sub : NE ⊆ K \ E := filter_subset _ _
      have h2 := (sum_sdiff hNE_sub (f := u)).symm
      omega
    have hcK : K.card = E.card + NE.card + ((K \ E) \ NE).card := by
      have hNE_sub : NE ⊆ K \ E := filter_subset _ _
      have h1 := card_sdiff_of_subset hEK
      have h2 := card_sdiff_of_subset hNE_sub
      have h3 : E.card ≤ K.card := card_le_card hEK
      have h4 : NE.card ≤ (K \ E).card := card_le_card hNE_sub
      omega
    have hE_eq : (∑ v ∈ E, u_new v) + E.card * shift = (∑ v ∈ E, u v) + E.card * (delta * ds) := by
      have : ∀ v ∈ E, u_new v + shift = u v + delta * ds := fun v hv => by
        simp only [u_new, if_pos hv]; have := hu_E v hv; omega
      calc (∑ v ∈ E, u_new v) + E.card * shift = ∑ v ∈ E, (u_new v + shift) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
        _ = ∑ v ∈ E, (u v + delta * ds) := sum_congr rfl this
        _ = (∑ v ∈ E, u v) + E.card * (delta * ds) := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    have hNE_eq : (∑ v ∈ NE, u_new v) + NE.card * shift + NE.card * ds = ∑ v ∈ NE, u v := by
      have : ∀ v ∈ NE, u_new v + shift + ds = u v := fun v hv => by
        have hv1 := mem_filter.mp hv
        have hv2 := mem_sdiff.mp hv1.1
        simp only [u_new, if_neg hv2.2, if_pos hv1.2]
        have := hu_ge v hv2.1 hv2.2; omega
      calc (∑ v ∈ NE, u_new v) + NE.card * shift + NE.card * ds = ∑ v ∈ NE, (u_new v + shift + ds) := by
            simp only [sum_add_distrib, sum_const, smul_eq_mul]
        _ = ∑ v ∈ NE, u v := sum_congr rfl this
    have hO_eq : (∑ v ∈ (K \ E) \ NE, u_new v) + ((K \ E) \ NE).card * shift = ∑ v ∈ (K \ E) \ NE, u v := by
      have : ∀ v ∈ (K \ E) \ NE, u_new v + shift = u v := fun v hv => by
        have hv1 := mem_sdiff.mp hv
        have hv2 := mem_sdiff.mp hv1.1
        have hnotNE : ¬ (E.filter (R.Adj v)).Nonempty := fun hne => hv1.2 (mem_filter.mpr ⟨hv1.1, hne⟩)
        simp only [u_new, if_neg hv2.2, if_neg hnotNE]
        have := hu_ge v hv2.1 hv2.2; omega
      calc (∑ v ∈ (K \ E) \ NE, u_new v) + ((K \ E) \ NE).card * shift = ∑ v ∈ (K \ E) \ NE, (u_new v + shift) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
        _ = ∑ v ∈ (K \ E) \ NE, u v := sum_congr rfl this
    rw [hsplit, hsplit_u, hcK]; nlinarith
  have hsum_le : (∑ v ∈ K, u_new v) + K.card * shift ≤ ∑ v ∈ K, u v := by
    have hmul : E.card * (delta * ds) ≤ NE.card * ds := by
      have : E.card * (delta * ds) = (delta * E.card) * ds := by ring
      rw [this]; exact Nat.mul_le_mul_right ds hNE_ge
    omega
  have hv_drop : ∀ v ∈ K, u v ≤ u_new v + ds + shift := by
    intro v hv; dsimp only [u_new]
    by_cases hvE : v ∈ E
    · rw [if_pos hvE]; have := hu_E v hvE; omega
    · rw [if_neg hvE]; by_cases hne : (E.filter (R.Adj v)).Nonempty
      · rw [if_pos hne]; have := hu_ge v hv hvE; omega
      · rw [if_neg hne]; have := hu_ge v hv hvE; omega
  have hmax_le : ((K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) ≤
      ((K.offDiag.image (fun p => u_new p.1 + u_new p.2)).max.getD 0) + 2 * ds + 2 * shift := by
    have hne : K.offDiag.Nonempty := by
      have h2 : 1 < K.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
      exact ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    obtain ⟨M1, hM1⟩ := max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
    obtain ⟨M2, hM2⟩ := max_of_nonempty (hne.image (fun p => u_new p.1 + u_new p.2))
    rw [hM1, hM2]
    have hmem1 := mem_of_max hM1
    rw [mem_image] at hmem1
    obtain ⟨p, hp, hpeq⟩ := hmem1
    have hp' := mem_offDiag.mp hp
    have hle2 : u_new p.1 + u_new p.2 ≤ M2 := WithBot.coe_le_coe.mp (hM2 ▸ Finset.le_max (mem_image_of_mem _ hp))
    have h1 := hv_drop p.1 hp'.1; have h2 := hv_drop p.2 hp'.2.1
    dsimp only [Option.getD]; omega
  have hKshift : 2 * ds + 2 * shift ≤ K.card * shift := by
    have : 2 * ds ≤ (K.card - 2) * shift := hshift.trans (Nat.mul_le_mul_right shift (by omega))
    have hmul : (K.card - 2) * shift + 2 * shift = K.card * shift := by
      have hK2 : 2 ≤ K.card := by omega
      calc (K.card - 2) * shift + 2 * shift = (K.card - 2 + 2) * shift := by ring
        _ = K.card * shift := by rw [Nat.sub_add_cancel hK2]
    omega
  unfold phi2 at hphi ⊢
  omega
lemma exists_u2_budget_jump_top2 {a b : ℕ}
    (K S_hi N : Finset (Fin a ⊕ Fin b)) (hSK : S_hi ⊆ K) (hNK : N ⊆ K) (hdisj : Disjoint S_hi N)
    (u : Fin a ⊕ Fin b → ℕ) (u2_min floor_N def_v sur_N : ℕ)
    (huf : u2_min ≤ floor_N)
    (hS_def : ∀ v ∈ S_hi, u2_min - u v ≤ def_v)
    (hN_sur : ∀ v ∈ N, floor_N + sur_N ≤ u v)
    (hO_ge : ∀ v ∈ K, v ∉ S_hi → u2_min ≤ u v)
    (hbud : S_hi.card * def_v ≤ (N.card - 2) * sur_N)
    (hK2 : 2 ≤ K.card) :
    ∃ u2 : Fin a ⊕ Fin b → ℕ,
      (∀ v ∈ K, u2_min ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → u2 v ≤ u v) ∧
      (∀ v ∈ K, v ∈ N → u v - sur_N ≤ u2 v ∧ floor_N ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → v ∉ N → u2 v = u v) ∧
      (∑ v ∈ K, (u v - u2 v)) ≤ S_hi.card * def_v ∧
      phi2 K u2 ≤ phi2 K u := by
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M1, hM1⟩ := max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
  have hmem1 := mem_of_max hM1
  rw [mem_image] at hmem1
  obtain ⟨⟨x1, x2⟩, hp, hpeq⟩ := hmem1
  have hp' := mem_offDiag.mp hp
  let Nfree := (N.erase x1).erase x2
  have hNfree_card : N.card - 2 ≤ Nfree.card := by
    have h1 := card_erase_le (s := N) (a := x1)
    have h2 : N.card - 1 ≤ (N.erase x1).card := Finset.pred_card_le_card_erase
    have h3 : (N.erase x1).card - 1 ≤ ((N.erase x1).erase x2).card := Finset.pred_card_le_card_erase
    dsimp only [Nfree]; omega
  let need := ∑ v ∈ S_hi, (u2_min - u v)
  have hneed_le : need ≤ Nfree.card * sur_N := by
    have h1 : need ≤ S_hi.card * def_v := by
      calc need ≤ ∑ _ ∈ S_hi, def_v := sum_le_sum hS_def
        _ = S_hi.card * def_v := by simp
    exact h1.trans (hbud.trans (Nat.mul_le_mul_right sur_N hNfree_card))
  have hex_drop : ∀ (T : Finset (Fin a ⊕ Fin b)) (B : ℕ), B ≤ T.card * sur_N →
      ∃ d : Fin a ⊕ Fin b → ℕ, (∀ v, v ∉ T → d v = 0) ∧ (∀ v ∈ T, d v ≤ sur_N) ∧ (∑ v ∈ T, d v) = B := by
    intro T; induction T using Finset.induction with
    | empty =>
      intro B hB; simp at hB; subst hB
      exact ⟨fun _ => 0, fun _ _ => rfl, (fun _ h => by cases h), by simp⟩
    | @insert a s ha ih =>
      intro B hB
      rw [Finset.card_insert_of_notMem ha] at hB
      let da := min B sur_N
      have hrem : B - da ≤ s.card * sur_N := by
        dsimp only [da]; by_cases h : B ≤ sur_N
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; have : sur_N ≤ B := by omega
          have hadd : (B - sur_N) + sur_N = B := Nat.sub_add_cancel this
          nlinarith
      obtain ⟨d0, h0out, h0le, h0sum⟩ := ih (B - da) hrem
      refine ⟨fun v => if v = a then da else d0 v, ?_, ?_, ?_⟩
      · intro v hv; rw [mem_insert, not_or] at hv
        dsimp only; rw [if_neg hv.1]; exact h0out v hv.2
      · intro v hv; rw [mem_insert] at hv
        dsimp only; rcases hv with rfl | hvs
        · rw [if_pos rfl]; exact min_le_right _ _
        · rw [if_neg (fun h => ha (by rwa [← h]))]; exact h0le v hvs
      · rw [Finset.sum_insert ha, if_pos rfl]
        have hseq : (∑ v ∈ s, if v = a then da else d0 v) = ∑ v ∈ s, d0 v :=
          sum_congr rfl fun v hv => if_neg (fun h => ha (by rwa [← h]))
        rw [hseq, h0sum]; dsimp only [da]; omega
  obtain ⟨drop, hdrop_out, hdrop_le, hdrop_sum⟩ := hex_drop Nfree need hneed_le
  let u2 : Fin a ⊕ Fin b → ℕ := fun v => if v ∈ S_hi then max (u v) u2_min else u v - drop v
  have hNfree_sub : Nfree ⊆ N := (erase_subset _ _).trans (erase_subset _ _)
  have hNfree_K : Nfree ⊆ K := hNfree_sub.trans hNK
  have hdisj_SNf : Disjoint S_hi Nfree := Disjoint.mono_right hNfree_sub hdisj
  refine ⟨u2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u2]
    by_cases hvS : v ∈ S_hi
    · rw [if_pos hvS]; exact le_max_right _ _
    · rw [if_neg hvS]
      by_cases hvNf : v ∈ Nfree
      · have h1 := hN_sur v (hNfree_sub hvNf); have h2 := hdrop_le v hvNf; omega
      · rw [hdrop_out v hvNf]; simp; exact hO_ge v hv hvS
  · intro v _ hvS; dsimp only [u2]; rw [if_neg hvS]; exact Nat.sub_le _ _
  · intro v _ hvN; dsimp only [u2]
    have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj hvN
    rw [if_neg hvS]
    by_cases hvNf : v ∈ Nfree
    · have h1 := hN_sur v hvN; have h2 := hdrop_le v hvNf; exact ⟨by omega, by omega⟩
    · rw [hdrop_out v hvNf]; simp; have := hN_sur v hvN; omega
  · intro v _ hvS hvN; dsimp only [u2]; rw [if_neg hvS, hdrop_out v (fun h => hvN (hNfree_sub h))]; simp
  · calc (∑ v ∈ K, (u v - u2 v))
        = (∑ v ∈ Nfree, (u v - u2 v)) + (∑ v ∈ K \ Nfree, (u v - u2 v)) := (sum_sdiff hNfree_K).symm.trans (add_comm _ _)
      _ ≤ (∑ v ∈ Nfree, drop v) + 0 := by
          refine Nat.add_le_add (sum_le_sum fun v hv => ?_) ?_
          · have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj_SNf hv
            dsimp only [u2]; rw [if_neg hvS]; omega
          · rw [Finset.sum_eq_zero]; intro v hv
            have hv1 := mem_sdiff.mp hv; dsimp only [u2]
            by_cases hvS : v ∈ S_hi
            · rw [if_pos hvS]; omega
            · rw [if_neg hvS, hdrop_out v hv1.2]; omega
      _ = need := by rw [add_zero, hdrop_sum]
      _ ≤ S_hi.card * def_v := by
          calc need ≤ ∑ _ ∈ S_hi, def_v := sum_le_sum hS_def
            _ = S_hi.card * def_v := by simp
  ·
    have hsum_eq : (∑ v ∈ K, u2 v) = ∑ v ∈ K, u v := by
      have hSN_sub : S_hi ∪ Nfree ⊆ K := Finset.union_subset hSK hNfree_K
      have hsp2 : (∑ v ∈ K, u2 v) = (∑ v ∈ S_hi, u2 v) + (∑ v ∈ Nfree, u2 v) + (∑ v ∈ K \ (S_hi ∪ Nfree), u2 v) := by
        rw [← sum_sdiff hSN_sub, sum_union hdisj_SNf]; ring
      have hsp1 : (∑ v ∈ K, u v) = (∑ v ∈ S_hi, u v) + (∑ v ∈ Nfree, u v) + (∑ v ∈ K \ (S_hi ∪ Nfree), u v) := by
        rw [← sum_sdiff hSN_sub, sum_union hdisj_SNf]; ring
      have hS_eq : (∑ v ∈ S_hi, u2 v) = (∑ v ∈ S_hi, u v) + need := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v hv => by dsimp only [u2]; rw [if_pos hv]; omega
      have hN_eq : (∑ v ∈ Nfree, u2 v) + need = ∑ v ∈ Nfree, u v := by
        rw [← hdrop_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => by
          have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj_SNf hv
          dsimp only [u2]; rw [if_neg hvS]
          have h1 := hN_sur v (hNfree_sub hv); have h2 := hdrop_le v hv; omega
      have hO_eq : (∑ v ∈ K \ (S_hi ∪ Nfree), u2 v) = ∑ v ∈ K \ (S_hi ∪ Nfree), u v := by
        refine sum_congr rfl fun v hv => by
          rw [mem_sdiff, mem_union, not_or] at hv
          dsimp only [u2]; rw [if_neg hv.2.1, hdrop_out v hv.2.2]; simp
      omega
    have hx1_ge : u x1 ≤ u2 x1 := by
      dsimp only [u2]; by_cases h : x1 ∈ S_hi
      · rw [if_pos h]; exact le_max_left _ _
      · rw [if_neg h, hdrop_out x1 (fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl)]; simp
    have hx2_ge : u x2 ≤ u2 x2 := by
      dsimp only [u2]; by_cases h : x2 ∈ S_hi
      · rw [if_pos h]; exact le_max_left _ _
      · rw [if_neg h, hdrop_out x2 (fun hm => (mem_erase.mp hm).1 rfl)]; simp
    have hmax_ge : ((K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) ≤
        ((K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) := by
      obtain ⟨M2, hM2⟩ := max_of_nonempty (hne.image (fun p => u2 p.1 + u2 p.2))
      rw [hM1, hM2]
      have hle2 : u2 x1 + u2 x2 ≤ M2 := WithBot.coe_le_coe.mp (hM2 ▸ Finset.le_max (mem_image_of_mem _ hp))
      dsimp only at hpeq; dsimp only [Option.getD]; omega
    unfold phi2; omega
def eDegen (a b t : ℕ) : ℕ :=
  let n := a + b
  let d0 := t - 1
  if n ≤ 2 * d0 then (n / 2) * ((n + 1) / 2) else d0 * (n - d0)
lemma peel_degen_bip {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
      (S.Nonempty → bipEdgesIn H univ ≤ bipEdgesIn H S + (t - 1) * (a + b - S.card)) ∧
      (S = ∅ → bipEdgesIn H univ ≤ eDegen a b t) := by
  have hrec : ∀ n : ℕ, ∀ U : Finset (Fin a ⊕ Fin b), U.card = n →
      ∃ S : Finset (Fin a ⊕ Fin b), S ⊆ U ∧
        (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
        (S.Nonempty → bipEdgesIn H U ≤ bipEdgesIn H S + (t - 1) * (U.card - S.card)) ∧
        (S = ∅ → bipEdgesIn H U ≤
          let d0 := t - 1
          if U.card ≤ 2 * d0 then (U.card / 2) * ((U.card + 1) / 2) else d0 * (U.card - d0)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUc
      have hcard_bip : bipEdgesIn H U ≤ (U.card / 2) * ((U.card + 1) / 2) := by
        let UA := univ.filter fun x : Fin a => inl x ∈ U
        let UB := univ.filter fun y : Fin b => inr y ∈ U
        have hsumU : UA.card + UB.card = U.card := by
          have h1 : (U.filter (fun v => v.isLeft = true)).card = UA.card := by
            symm
            refine card_bij (fun x _ => inl x) ?_ ?_ ?_
            · intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
            · intro x1 _ x2 _ heq; exact Sum.inl.inj heq
            · intro v hv; cases v with
              | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩, rfl⟩
              | inr _ => simp at hv
          have h2 : (U.filter (fun v => !v.isLeft)).card = UB.card := by
            symm
            refine card_bij (fun y _ => inr y) ?_ ?_ ?_
            · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
            · intro y1 _ y2 _ heq; exact Sum.inr.inj heq
            · intro v hv; cases v with
              | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩, rfl⟩
              | inl _ => simp at hv
          have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => v.isLeft = true)
          have heq2 : U.filter (fun v => ¬ (v.isLeft = true)) = U.filter (fun v => !v.isLeft) := by
            ext v; cases v <;> simp
          rw [heq2] at hpart; omega
        have he_le : bipEdgesIn H U ≤ UA.card * UB.card := by
          unfold bipEdgesIn
          calc (univ.filter fun p : Fin a × Fin b =>
                inl p.1 ∈ U ∧ inr p.2 ∈ U ∧ H.Adj (inl p.1) (inr p.2)).card
              ≤ (UA ×ˢ UB).card := card_le_card (fun p hp => by
                rw [mem_filter] at hp; rw [Finset.mem_product, mem_filter, mem_filter]
                exact ⟨⟨mem_univ _, hp.2.1⟩, ⟨mem_univ _, hp.2.2.1⟩⟩)
            _ = UA.card * UB.card := Finset.card_product UA UB
        have ham : 4 * (UA.card * UB.card) ≤ U.card * U.card := by
          zify; nlinarith [show (UA.card : ℤ) + UB.card = U.card by exact_mod_cast hsumU, sq_nonneg ((UA.card : ℤ) - UB.card)]
        have hq : U.card = (U.card / 2) + ((U.card + 1) / 2) := by omega
        have hdiff : (U.card + 1) / 2 - U.card / 2 ≤ 1 := by omega
        have hmul_eq : 4 * ((U.card / 2) * ((U.card + 1) / 2)) + ((U.card + 1) / 2 - U.card / 2) * ((U.card + 1) / 2 - U.card / 2) = U.card * U.card := by
          have h1 : (U.card / 2) ≤ (U.card + 1) / 2 := by omega
          zify [h1]; nlinarith
        have : 4 * (UA.card * UB.card) ≤ 4 * ((U.card / 2) * ((U.card + 1) / 2)) + 1 := by nlinarith
        omega
      by_cases hall : ∀ v ∈ U, t ≤ (U.filter (H.Adj v)).card
      · refine ⟨U, Finset.Subset.refl U, hall, fun _ => by simp, fun hU0 => ?_⟩
        subst hU0; unfold bipEdgesIn; simp
      · push_neg at hall
        obtain ⟨v0, hv0, hdeg0⟩ := hall
        let U' := U.erase v0
        have hU'c : U'.card = n - 1 := by rw [card_erase_of_mem hv0, hUc]
        have hn_pos : 0 < n := by rw [← hUc]; exact card_pos.mpr ⟨v0, hv0⟩
        have hstep : bipEdgesIn H U ≤ bipEdgesIn H U' + (U.filter (H.Adj v0)).card := by
          unfold bipEdgesIn
          let E1 := univ.filter fun p : Fin a × Fin b =>
            inl p.1 ∈ U ∧ inr p.2 ∈ U ∧ H.Adj (inl p.1) (inr p.2)
          let E2 := univ.filter fun p : Fin a × Fin b =>
            inl p.1 ∈ U' ∧ inr p.2 ∈ U' ∧ H.Adj (inl p.1) (inr p.2)
          let E0 := E1 \ E2
          have hE2_sub : E2 ⊆ E1 := fun p hp => by
            rw [mem_filter] at hp ⊢
            exact ⟨hp.1, (erase_subset _ _ hp.2.1), (erase_subset _ _ hp.2.2.1), hp.2.2.2⟩
          have hE0_le : E0.card ≤ (U.filter (H.Adj v0)).card := by
            cases v0 with
            | inl x0 =>
              refine card_le_card_of_injOn (fun p => inr p.2) ?_ ?_
              · intro p hp; simp only [E0, E1, E2, Finset.mem_coe, mem_sdiff, mem_filter] at hp
                have hx0 : p.1 = x0 := by
                  by_contra hne
                  apply hp.2; refine ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), hp.1.2.1⟩, ?_, hp.1.2.2.2⟩
                  exact mem_erase.mpr ⟨(by intro h; cases h), hp.1.2.2.1⟩
                rw [hx0] at hp
                exact Finset.mem_coe.mpr (mem_filter.mpr ⟨hp.1.2.2.1, hp.1.2.2.2⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0, E1, E2, Finset.mem_coe, mem_sdiff, mem_filter] at h1 h2
                have hx1 : p1.1 = x0 := by
                  by_contra hne; apply h1.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), h1.1.2.1⟩,
                    mem_erase.mpr ⟨(by intro h; cases h), h1.1.2.2.1⟩, h1.1.2.2.2⟩
                have hx2 : p2.1 = x0 := by
                  by_contra hne; apply h2.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), h2.1.2.1⟩,
                    mem_erase.mpr ⟨(by intro h; cases h), h2.1.2.2.1⟩, h2.1.2.2.2⟩
                exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj heq)
            | inr y0 =>
              refine card_le_card_of_injOn (fun p => inl p.1) ?_ ?_
              · intro p hp; simp only [E0, E1, E2, Finset.mem_coe, mem_sdiff, mem_filter] at hp
                have hy0 : p.2 = y0 := by
                  by_contra hne; apply hp.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨(by intro h; cases h), hp.1.2.1⟩,
                    mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), hp.1.2.2.1⟩, hp.1.2.2.2⟩
                rw [hy0] at hp
                exact Finset.mem_coe.mpr (mem_filter.mpr ⟨hp.1.2.1, hp.1.2.2.2.symm⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0, E1, E2, Finset.mem_coe, mem_sdiff, mem_filter] at h1 h2
                have hy1 : p1.2 = y0 := by
                  by_contra hne; apply h1.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨(by intro h; cases h), h1.1.2.1⟩,
                    mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), h1.1.2.2.1⟩, h1.1.2.2.2⟩
                have hy2 : p2.2 = y0 := by
                  by_contra hne; apply h2.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨(by intro h; cases h), h2.1.2.1⟩,
                    mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), h2.1.2.2.1⟩, h2.1.2.2.2⟩
                exact Prod.ext (Sum.inl.inj heq) (hy1.trans hy2.symm)
          have hc := Finset.card_sdiff_add_card_eq_card hE2_sub
          change E1.card ≤ E2.card + (U.filter (H.Adj v0)).card
          change E0.card + E2.card = E1.card at hc; omega
        obtain ⟨S, hSU', hSdeg, hSne, hS0⟩ := ih (n - 1) (by omega) U' hU'c
        refine ⟨S, hSU'.trans (erase_subset _ _), hSdeg, ?_, ?_⟩
        · intro hne
          have h1 := hSne hne
          have hSU_c : S.card ≤ U'.card := card_le_card hSU'
          have : (t - 1) * (U.card - S.card) = (t - 1) * (U'.card - S.card) + (t - 1) := by
            have : U.card - S.card = (U'.card - S.card) + 1 := by omega
            rw [this, Nat.mul_add, mul_one]
          omega
        · intro hSe
          have h1 := hS0 hSe
          dsimp only [] at h1 ⊢
          by_cases hle : U.card ≤ 2 * (t - 1)
          · rw [if_pos hle]; exact hcard_bip
          · rw [if_neg hle]
            by_cases hle' : U'.card ≤ 2 * (t - 1)
            · rw [if_pos hle'] at h1
              have hUeq : U'.card = 2 * (t - 1) := by omega
              rw [hUeq] at h1
              have hd1 : (2 * (t - 1)) / 2 = t - 1 := by omega
              have hd2 : (2 * (t - 1) + 1) / 2 = t - 1 := by omega
              rw [hd1, hd2] at h1
              have : (t - 1) * (U.card - (t - 1)) = (t - 1) * (t - 1) + (t - 1) := by
                have : U.card - (t - 1) = (t - 1) + 1 := by omega
                rw [this, Nat.mul_add, mul_one]
              omega
            · rw [if_neg hle'] at h1
              have : (t - 1) * (U.card - (t - 1)) = (t - 1) * (U'.card - (t - 1)) + (t - 1) := by
                have : U.card - (t - 1) = (U'.card - (t - 1)) + 1 := by omega
                rw [this, Nat.mul_add, mul_one]
              omega
  obtain ⟨S, _, hSdeg, hSne, hS0⟩ := hrec (a + b) univ (by simp)
  refine ⟨S, hSdeg, fun hne => by simpa using hSne hne, fun h0 => by unfold eDegen; simpa using hS0 h0⟩
lemma two_conn_of_deg_gt_half {a b t : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ht2 : 2 ≤ t) (htb : t ≤ b) (h2t : a + 2 ≤ 2 * t)
    (hdegA : ∀ x : Fin a, t ≤ (univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin b, t ≤ (univ.filter fun x : Fin a => H.Adj (inl x) (inr y)).card) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  have ha_pos : 0 < a := by
    have := hdegB ⟨0, by omega⟩
    have : (univ.filter fun x : Fin a => H.Adj (inl x) (inr ⟨0, by omega⟩)).card ≤ a :=
      (card_le_univ _).trans (by simp)
    omega
  have hcn_avoid : ∀ (y1 y2 : Fin b) (A0 : Finset (Fin a)), a - 1 ≤ A0.card →
      ∃ x ∈ A0, H.Adj (inl x) (inr y1) ∧ H.Adj (inl x) (inr y2) := by
    intro y1 y2 A0 hA0
    let N1 := A0.filter fun x => H.Adj (inl x) (inr y1)
    let N2 := A0.filter fun x => H.Adj (inl x) (inr y2)
    have hN1 : t - 1 ≤ N1.card := by
      have h1 := hdegB y1
      have hsub : (univ.filter fun x : Fin a => H.Adj (inl x) (inr y1)) ⊆ N1 ∪ (univ \ A0) := by
        intro x hx; rw [mem_union, mem_filter, mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (mem_filter.mp hx).2⟩
        · exact Or.inr ⟨mem_univ _, hxA⟩
      have hc := (card_le_card hsub).trans (Finset.card_union_le _ _)
      have hca : (univ \ A0).card ≤ 1 := by
        rw [card_sdiff_of_subset (subset_univ A0), Finset.card_univ, Fintype.card_fin]; omega
      omega
    have hN2 : t - 1 ≤ N2.card := by
      have h1 := hdegB y2
      have hsub : (univ.filter fun x : Fin a => H.Adj (inl x) (inr y2)) ⊆ N2 ∪ (univ \ A0) := by
        intro x hx; rw [mem_union, mem_filter, mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (mem_filter.mp hx).2⟩
        · exact Or.inr ⟨mem_univ _, hxA⟩
      have hc := (card_le_card hsub).trans (Finset.card_union_le _ _)
      have hca : (univ \ A0).card ≤ 1 := by
        rw [card_sdiff_of_subset (subset_univ A0), Finset.card_univ, Fintype.card_fin]; omega
      omega
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hsub : N1 ∪ N2 ⊆ A0 := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
      have hleA0 : (N1 ∪ N2).card ≤ A0.card := card_le_card hsub
      by_cases hA0a : A0.card = a
      · have hA0u : A0 = univ := Finset.eq_univ_of_card A0 (by simp [hA0a])
        have hN1' : t ≤ N1.card := by simpa [N1, hA0u] using hdegB y1
        have hN2' : t ≤ N2.card := by simpa [N2, hA0u] using hdegB y2
        omega
      · have : A0.card ≤ a - 1 := by
          have : A0.card ≤ a := (card_le_univ A0).trans (by simp); omega
        omega
    obtain ⟨x, hx⟩ := card_pos.mp hinter
    rw [Finset.mem_inter, mem_filter, mem_filter] at hx
    exact ⟨x, hx.1.1, hx.1.2, hx.2.2⟩
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := ⟨inl ⟨0, ha_pos⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreachB : ∀ y1 y2 : Fin b, H.Reachable (inr y1) (inr y2) := fun y1 y2 => by
      obtain ⟨x, _, h1, h2⟩ := hcn_avoid y1 y2 univ (by simp)
      exact ⟨Walk.cons h1.symm (Walk.cons h2 Walk.nil)⟩
    have htoB : ∀ w : Fin a ⊕ Fin b, ∃ y : Fin b, H.Reachable w (inr y) := fun w => by
      cases w with
      | inr y => exact ⟨y, Reachable.refl _⟩
      | inl x =>
        obtain ⟨y, hy⟩ := card_pos.mp (by have := hdegA x; omega : 0 < (univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).card)
        exact ⟨y, ⟨Walk.cons (mem_filter.mp hy).2 Walk.nil⟩⟩
    obtain ⟨y1, hy1⟩ := htoB u; obtain ⟨y2, hy2⟩ := htoB v
    exact hy1.trans ((hreachB y1 y2).trans hy2.symm)
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      cases v with
      | inl _ => exact ⟨⟨inr ⟨0, by omega⟩, by simp⟩⟩
      | inr _ => exact ⟨⟨inl ⟨0, ha_pos⟩, by simp⟩⟩
    refine ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ?_⟩
    let A0 : Finset (Fin a) := univ.filter fun x => inl x ≠ v
    have hA0 : a - 1 ≤ A0.card := by
      cases v with
      | inr _ => simp [A0]
      | inl x0 =>
        have : A0 = univ.erase x0 := by ext x; simp [A0]
        rw [this, card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hreachB : ∀ (y1 y2 : Fin b) (hy1 : inr y1 ≠ v) (hy2 : inr y2 ≠ v),
        (H.induce {w | w ≠ v}).Reachable ⟨inr y1, hy1⟩ ⟨inr y2, hy2⟩ := fun y1 y2 hy1 hy2 => by
      obtain ⟨x, hxA, h1, h2⟩ := hcn_avoid y1 y2 A0 hA0
      have hxne : inl x ≠ v := (mem_filter.mp hxA).2
      exact ⟨Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨inr y1, hy1⟩) (v := ⟨inl x, hxne⟩) h1.symm
        (Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨inl x, hxne⟩) (v := ⟨inr y2, hy2⟩) h2 Walk.nil)⟩
    have htoB : ∀ (w : Fin a ⊕ Fin b) (hw : w ≠ v),
        ∃ (y : Fin b) (hy : inr y ≠ v), (H.induce {q | q ≠ v}).Reachable ⟨w, hw⟩ ⟨inr y, hy⟩ := by
      intro w hw; cases w with
      | inr y => exact ⟨y, hw, Reachable.refl _⟩
      | inl x =>
        let Ny := (univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).filter fun y => inr y ≠ v
        have hNy : 0 < Ny.card := by
          have h1 := hdegA x
          cases v with
          | inl _ =>
            have : Ny = univ.filter fun y : Fin b => H.Adj (inl x) (inr y) := by ext y; simp [Ny]
            rw [this]; omega
          | inr y0 =>
            have : Ny = (univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).erase y0 := by
              ext y; simp [Ny, and_comm]
            rw [this]
            by_cases hm : y0 ∈ univ.filter fun y : Fin b => H.Adj (inl x) (inr y)
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨y, hy⟩ := card_pos.mp hNy
        rw [mem_filter, mem_filter] at hy
        exact ⟨y, hy.2, ⟨Walk.cons (G := H.induce {q | q ≠ v}) (u := ⟨inl x, hw⟩) (v := ⟨inr y, hy.2⟩) hy.1.2 Walk.nil⟩⟩
    obtain ⟨y1, hy1, hr1⟩ := htoB u1 hu1
    obtain ⟨y2, hy2, hr2⟩ := htoB u2 hu2
    exact hr1.trans ((hreachB y1 y2 hy1 hy2).trans hr2.symm)
lemma even_path_of_lists {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (y1 y2 : Fin b) (xs : List (Fin a)) (zs : List (Fin b))
    (hxs_ne : xs ≠ []) (hxs_nd : xs.Nodup) (hzs_nd : zs.Nodup)
    (hlen : zs.length + 1 = xs.length)
    (hy12 : y1 ≠ y2) (hy1z : y1 ∉ zs) (hy2z : y2 ∉ zs)
    (hfirst : H.Adj (inr y1) (inl (xs.head hxs_ne)))
    (hlast : H.Adj (inl (xs.getLast hxs_ne)) (inr y2))
    (hstep : ∀ i : ℕ, (hi : i < zs.length) →
      H.Adj (inl (xs[i]'(by omega))) (inr zs[i]) ∧
      H.Adj (inr zs[i]) (inl (xs[i + 1]'(by omega)))) :
    ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * xs.length := by
  have hgen : ∀ (ys : List (Fin a)) (ws : List (Fin b)) (u : Fin b),
      (hys : ys ≠ []) → ys.Nodup → ws.Nodup → (hlen' : ws.length + 1 = ys.length) →
      u ≠ y2 → u ∉ ws → y2 ∉ ws →
      H.Adj (inr u) (inl (ys.head hys)) →
      H.Adj (inl (ys.getLast hys)) (inr y2) →
      (∀ i : ℕ, (hi : i < ws.length) →
        H.Adj (inl (ys[i]'(by omega))) (inr ws[i]) ∧
        H.Adj (inr ws[i]) (inl (ys[i + 1]'(by omega)))) →
      ∃ P : H.Walk (inr u) (inr y2), P.IsPath ∧ P.length = 2 * ys.length ∧
        (∀ x, inl x ∈ P.support → x ∈ ys) ∧
        (∀ y, inr y ∈ P.support → y = u ∨ y = y2 ∨ y ∈ ws) := by
    intro ys
    induction ys with
    | nil => intro _ _ h; exact False.elim (h rfl)
    | cons x rest ih =>
      intro ws u _ hys_nd hws_nd hlen' hu2 huw hy2w hf hl hst
      cases rest with
      | nil =>
        have hws0 : ws = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil, List.length_cons] at hlen'; omega)
        subst hws0
        simp only [List.head_cons, List.getLast_singleton] at hf hl
        refine ⟨Walk.cons hf (Walk.cons hl Walk.nil), ?_, rfl, ?_, ?_⟩
        · simp [Walk.isPath_def, hu2]
        · intro x' hx'; simp at hx'; simp [hx']
        · intro y' hy'; simp at hy'; rcases hy' with rfl | rfl <;> tauto
      | cons x2 rest2 =>
        cases ws with
        | nil => simp at hlen'
        | cons z ws2 =>
          simp only [List.head_cons] at hf
          have h0 := hst 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
          rw [List.nodup_cons] at hys_nd hws_nd
          simp only [List.mem_cons, not_or] at huw hy2w
          have hz_ne_y2 : z ≠ y2 := Ne.symm hy2w.1
          obtain ⟨P2, hP2p, hP2l, hP2A, hP2B⟩ := ih ws2 z (by simp) hys_nd.2 hws_nd.2
            (by simp only [List.length_cons] at hlen' ⊢; omega) hz_ne_y2 hws_nd.1 hy2w.2 h0.2
            (by simpa [List.getLast_cons] using hl)
            (fun i hi => by
              have hi' := hst (i + 1) (by simp; omega)
              simpa [List.getElem_cons_succ] using hi')
          let P1 : H.Walk (inl x) (inr y2) := Walk.cons h0.1 P2
          have hP1p : P1.IsPath := by
            dsimp only [P1]; rw [Walk.cons_isPath_iff]
            exact ⟨hP2p, fun hxmem => hys_nd.1 (hP2A x hxmem)⟩
          let P : H.Walk (inr u) (inr y2) := Walk.cons hf P1
          have hPp : P.IsPath := by
            dsimp only [P]; rw [Walk.cons_isPath_iff]
            refine ⟨hP1p, fun humem => ?_⟩
            simp only [P1, Walk.support_cons, List.mem_cons] at humem
            rcases humem with hbad | humem2
            · cases hbad
            · rcases hP2B u humem2 with h1 | h2 | h3
              · exact huw.1 h1
              · exact hu2 h2
              · exact huw.2 h3
          refine ⟨P, hPp, by simp only [P, P1, Walk.length_cons, hP2l, List.length_cons]; omega, ?_, ?_⟩
          · intro x' hx'; simp only [P, P1, Walk.support_cons, List.mem_cons] at hx'
            rcases hx' with h | h | h
            · cases h
            · rw [Sum.inl.inj h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hP2A x' h)
          · intro y' hy'; simp only [P, P1, Walk.support_cons, List.mem_cons] at hy'
            rcases hy' with h | h | h
            · exact Or.inl (Sum.inr.inj h)
            · cases h
            · rcases hP2B y' h with rfl | rfl | hm
              · exact Or.inr (Or.inr List.mem_cons_self)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_cons_of_mem z hm))
  obtain ⟨P, hPp, hPl, _, _⟩ := hgen xs zs y1 hxs_ne hxs_nd hzs_nd hlen hy12 hy1z hy2z hfirst hlast hstep
  exact ⟨P, hPp, hPl⟩
lemma complete_bip_paths_right {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (inl x) (inr y))
    {y1 y2 : Fin b} (hy1 : y1 ∈ SB) (hy2 : y2 ∈ SB) (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card) (hkB : k ≤ SB.card - 1) :
    ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * k := by
  let xs := SA.toList.take k
  let zs := ((SB.erase y1).erase y2).toList.take (k - 1)
  have hxs_len : xs.length = k := by simp [xs, hkA]
  have hSB_er : k - 1 ≤ ((SB.erase y1).erase y2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1]; omega
  have hzs_len : zs.length = k - 1 := by simp [zs, hSB_er]
  have hxs_ne : xs ≠ [] := fun h => by rw [h] at hxs_len; simp at hxs_len; omega
  have hxs_mem : ∀ x ∈ xs, x ∈ SA := fun x hx => Finset.mem_toList.mp (List.mem_of_mem_take hx)
  have hzs_mem : ∀ z ∈ zs, z ∈ SB ∧ z ≠ y1 ∧ z ≠ y2 := fun z hz => by
    have h1 := Finset.mem_toList.mp (List.mem_of_mem_take hz)
    rw [mem_erase, mem_erase] at h1
    exact ⟨h1.2.2, h1.2.1, h1.1⟩
  obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne
    (SA.nodup_toList.sublist (List.take_sublist _ _))
    (((SB.erase y1).erase y2).nodup_toList.sublist (List.take_sublist _ _))
    (by omega) hy12
    (fun h => (hzs_mem y1 h).2.1 rfl)
    (fun h => (hzs_mem y2 h).2.2 rfl)
    (hcomp _ (hxs_mem _ (List.head_mem hxs_ne)) y1 hy1).symm
    (hcomp _ (hxs_mem _ (List.getLast_mem hxs_ne)) y2 hy2)
    (fun i hi =>
      ⟨hcomp _ (hxs_mem _ (List.getElem_mem _)) _ (hzs_mem _ (List.getElem_mem _)).1,
       (hcomp _ (hxs_mem _ (List.getElem_mem _)) _ (hzs_mem _ (List.getElem_mem _)).1).symm⟩)
  exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
lemma complete_bip_paths_left {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (inl x) (inr y))
    {x1 x2 : Fin a} (hx1 : x1 ∈ SA) (hx2 : x2 ∈ SA) (hx12 : x1 ≠ x2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card - 1) (hkB : k ≤ SB.card) :
    ∃ P : H.Walk (inl x1) (inl x2), P.IsPath ∧ P.length = 2 * k := by
  let H' : SimpleGraph (Fin b ⊕ Fin a) := H.comap Sum.swap
  obtain ⟨P, hPp, hPl⟩ := complete_bip_paths_right (H := H') SB SA (fun y hy x hx => (hcomp x hx y hy).symm)
    hx1 hx2 hx12 hk1 hkB hkA
  let hom : H' →g H := { toFun := Sum.swap, map_rel' := fun h => h }
  exact ⟨P.map hom, hPp.map (fun u v h => by change Sum.swap u = Sum.swap v at h; cases u <;> cases v <;> simp at h ⊢ <;> exact h),
    (Walk.length_map hom P).trans hPl⟩
lemma zipper_q1 {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ha6 : 6 ≤ a) (hb : 2 * a - 1 ≤ b)
    (hdegA : ∀ x : Fin a, a - 1 ≤ (univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin b, a - 1 ≤ (univ.filter fun x : Fin a => H.Adj (inl x) (inr y)).card)
    {y1 y2 : Fin b} (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a - 1) :
    ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * k := by
  let Y' : Finset (Fin b) := (univ.erase y1).erase y2
  have hY'c : Y'.card = b - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hmiss_le1 : ∀ y : Fin b, (univ.filter fun x : Fin a => ¬ H.Adj (inl x) (inr y)).card ≤ 1 := by
    intro y
    have h1 := hdegB y
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin a)))
      (p := fun x => H.Adj (inl x) (inr y))
    simp only [Finset.card_univ, Fintype.card_fin] at h2; omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    let N1 := univ.filter fun x : Fin a => H.Adj (inl x) (inr y1)
    let N2 := univ.filter fun x : Fin a => H.Adj (inl x) (inr y2)
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hle : (N1 ∪ N2).card ≤ a := (card_le_univ _).trans (by simp)
      have h1 := hdegB y1; have h2 := hdegB y2; dsimp only [N1, N2] at hu hle ⊢; omega
    obtain ⟨x0, hx0⟩ := card_pos.mp hinter
    rw [Finset.mem_inter, mem_filter, mem_filter] at hx0
    exact ⟨Walk.cons hx0.1.2.symm (Walk.cons hx0.2.2 Walk.nil),
      by simp [Walk.isPath_def, hy12], rfl⟩
  have hk2 : 2 ≤ k := by omega
  let B : Fin a → Finset (Fin b) := fun x => Y'.filter fun z => ¬ H.Adj (inl x) (inr z)
  let bad : Fin a → ℕ := fun x => (B x).card
  have hB_disj : ∀ x1 x2 : Fin a, x1 ≠ x2 → Disjoint (B x1) (B x2) := by
    intro x1 x2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [mem_filter] at hz1 hz2
    have hsub : ({x1, x2} : Finset (Fin a)) ⊆ univ.filter fun x => ¬ H.Adj (inl x) (inr z) := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hz1.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hz2.2⟩
    have hc := card_le_card hsub
    rw [card_pair hne] at hc
    have := hmiss_le1 z; omega
  have hsum_bad : (∑ x : Fin a, bad x) ≤ b - 2 := by
    have h1 : (univ.biUnion B).card = ∑ x : Fin a, bad x :=
      Finset.card_biUnion fun x1 _ x2 _ hne => hB_disj x1 x2 hne
    have h2 : univ.biUnion B ⊆ Y' := Finset.biUnion_subset.mpr fun x _ => filter_subset _ _
    have h3 := card_le_card h2
    omega
  have hbad_cap : ∀ x : Fin a, bad x ≤ (b - 2) - (a - 3) := by
    intro x
    have h1 := hdegA x
    let Good := Y'.filter fun z => H.Adj (inl x) (inr z)
    have hG_ge : a - 3 ≤ Good.card := by
      have hsub : (univ.filter fun z : Fin b => H.Adj (inl x) (inr z)) ⊆ Good ∪ {y1, y2} := by
        intro z hz; rw [mem_union, mem_filter, mem_insert, mem_singleton]
        by_cases h1z : z = y1
        · exact Or.inr (Or.inl h1z)
        · by_cases h2z : z = y2
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl ⟨mem_erase.mpr ⟨h2z, mem_erase.mpr ⟨h1z, mem_univ _⟩⟩, (mem_filter.mp hz).2⟩
      have hc := (card_le_card hsub).trans (Finset.card_union_le _ _)
      have hp : ({y1, y2} : Finset (Fin b)).card = 2 := card_pair hy12
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := Y') (p := fun z => H.Adj (inl x) (inr z))
    change Good.card + bad x = Y'.card at hpart
    omega
  have hneA : (univ : Finset (Fin a)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨xm1, _, hxm1⟩ := exists_max_image univ bad hneA
  have hneA2 : (univ.erase xm1).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨xm2, hxm2_mem, hxm2⟩ := exists_max_image (univ.erase xm1) bad hneA2
  have hxm12 : xm2 ≠ xm1 := (mem_erase.mp hxm2_mem).1
  have hpair_no1 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → 3 * (bad u + bad v) ≤ 2 * (b - 2) := by
    intro u v huv hu1 hv1
    have hsub : ({xm1, u, v} : Finset (Fin a)) ⊆ univ := subset_univ _
    have hsum3 : bad xm1 + bad u + bad v ≤ b - 2 := by
      have hs := sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hu1.symm, hv1.symm]), sum_pair huv] at hs
      omega
    have h1 := hxm1 u (mem_univ u); have h2 := hxm1 v (mem_univ v)
    omega
  have hpair_no12 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → u ≠ xm2 → v ≠ xm2 → 2 * (bad u + bad v) ≤ b - 2 := by
    intro u v huv hu1 hv1 hu2 hv2
    have hsub : ({xm1, xm2, u, v} : Finset (Fin a)) ⊆ univ := subset_univ _
    have hsum4 : bad xm1 + bad xm2 + bad u + bad v ≤ b - 2 := by
      have hs := sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hxm12.symm, hu1.symm, hv1.symm]),
          Finset.sum_insert (by simp [hu2.symm, hv2.symm]), sum_pair huv] at hs
      omega
    have h1 := hxm1 u (mem_univ u)
    have h2 := hxm2 v (mem_erase.mpr ⟨hv1, mem_univ v⟩)
    omega
  have hgreedy : ∀ (xs : List (Fin a)) (hxs_len : xs.length = k) (hxs_nd : xs.Nodup),
      (∀ i : ℕ, (hi : i + 1 < k) →
        (i = 0 ∧ (xs[0]'(by omega) = xm1) ∧ bad (xs[0]'(by omega)) + bad (xs[1]'(by omega)) < b - 2) ∨
        (xs[i]'(by omega) ≠ xm1 ∧ xs[i + 1]'(by omega) ≠ xm1)) →
      ∃ (zs : List (Fin b)) (hzs_len : zs.length = k - 1), zs.Nodup ∧
        (∀ z ∈ zs, z ∈ Y') ∧
        ∀ i : ℕ, (hi : i < zs.length) →
          H.Adj (inl (xs[i]'(by omega))) (inr zs[i]) ∧
          H.Adj (inr zs[i]) (inl (xs[i + 1]'(by omega))) := by
    intro xs hxs_len hxs_nd hcond
    let cap : Fin (k - 1) → Finset (Fin b) := fun i =>
      Y'.filter fun z => H.Adj (inl (xs[i.val]'(by omega))) (inr z) ∧
                         H.Adj (inl (xs[i.val + 1]'(by omega))) (inr z)
    have hcap_eq : ∀ i : Fin (k - 1), (b - 2) - bad (xs[i.val]'(by omega)) - bad (xs[i.val + 1]'(by omega)) ≤ (cap i).card := by
      intro i
      have hsub : Y' ⊆ cap i ∪ (B (xs[i.val]'(by omega)) ∪ B (xs[i.val + 1]'(by omega))) := by
        intro z hz; rw [mem_union, mem_union]
        by_cases h1 : H.Adj (inl (xs[i.val]'(by omega))) (inr z)
        · by_cases h2 : H.Adj (inl (xs[i.val + 1]'(by omega))) (inr z)
          · exact Or.inl (mem_filter.mpr ⟨hz, h1, h2⟩)
          · exact Or.inr (Or.inr (mem_filter.mpr ⟨hz, h2⟩))
        · exact Or.inr (Or.inl (mem_filter.mpr ⟨hz, h1⟩))
      have hc := (card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      change Y'.card ≤ (cap i).card + (bad _ + bad _) at hc; omega
    let tier : Fin (k - 1) → ℕ := fun i =>
      if xs[i.val]'(by omega) = xm1 then 0
      else if xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2 then 1
      else 2
    let S0 := univ.filter fun i : Fin (k - 1) => tier i = 0
    let S1 := univ.filter fun i : Fin (k - 1) => tier i = 1
    have hS0_le : S0.card ≤ 1 := by
      have hsub : S0 ⊆ {⟨0, by omega⟩} := fun i hi => by
        rw [mem_filter] at hi; rw [mem_singleton]
        rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0, _, _⟩ | ⟨hne1, _⟩
          · exact Fin.ext h0
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at hi; split_ifs at hi <;> omega
      exact (card_le_card hsub).trans (by simp)
    have hS1_le : S1.card ≤ 2 := by
      by_cases hex : ∃ j : Fin k, xs[j.val]'(by omega) = xm2
      · obtain ⟨j, hj⟩ := hex
        have hsub : S1 ⊆ (univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val) := by
          intro i hi; rw [mem_filter] at hi ⊢; refine ⟨mem_univ _, ?_⟩
          rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact Or.inl ((List.Nodup.getElem_inj_iff hxs_nd).mp (h2a.trans hj.symm))
              · exact Or.inr ((List.Nodup.getElem_inj_iff hxs_nd).mp (h2b.trans hj.symm))
            · rw [if_neg h2] at hi; omega
        have hcard2 : (univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val).card ≤ 2 := by
          have hsub2 : (univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val).image Fin.val ⊆ {j.val, j.val - 1} := by
            intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
            rw [mem_filter] at hi; rw [mem_insert, mem_singleton]
            rcases hi.2 with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          rw [← card_image_of_injective _ Fin.val_injective]
          exact (card_le_card hsub2).trans Finset.card_le_two
        exact (card_le_card hsub).trans hcard2
      · push_neg at hex
        have h0 : S1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          rw [mem_filter] at hi; rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact hex ⟨i.val, by omega⟩ h2a
              · exact hex ⟨i.val + 1, by omega⟩ h2b
            · rw [if_neg h2] at hi; omega
        rw [h0]; simp
    have hcap_tier : ∀ i : Fin (k - 1),
        (tier i = 0 → 1 ≤ (cap i).card) ∧
        (tier i = 1 → 3 ≤ (cap i).card) ∧
        (tier i = 2 → k - 1 ≤ (cap i).card) := by
      intro i
      have hne_pair : xs[i.val]'(by omega) ≠ xs[i.val + 1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hc := hcap_eq i
      refine ⟨fun ht0 => ?_, fun ht1 => ?_, fun ht2 => ?_⟩
      · dsimp only [tier] at ht0
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0, _, hlt⟩ | ⟨hne1, _⟩
          · have he0 : xs[i.val]'(by omega) = xs[0]'(by omega) := by congr 1
            have he1 : xs[i.val + 1]'(by omega) = xs[1]'(by omega) := by congr 1; omega
            rw [he0, he1] at hc; omega
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at ht0; split_ifs at ht0 <;> omega
      · dsimp only [tier] at ht1
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht1; omega
        · rw [if_neg h1] at ht1
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rcases hcond i.val (by omega) with ⟨h0, h1eq, _⟩ | ⟨hne1, hne2⟩
            · exfalso; apply h1; simpa [h0] using h1eq
            · have hp := hpair_no1 _ _ hne_pair hne1 hne2; omega
          · rw [if_neg h2] at ht1; omega
      · dsimp only [tier] at ht2
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht2; omega
        · rw [if_neg h1] at ht2
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rw [if_pos h2] at ht2; omega
          · push_neg at h2
            rcases hcond i.val (by omega) with ⟨h0, h1eq, _⟩ | ⟨hne1, hne2⟩
            · exfalso; apply h1; simpa [h0] using h1eq
            · have hp := hpair_no12 _ _ hne_pair hne1 hne2 h2.1 h2.2; omega
    let S2 := univ.filter fun i : Fin (k - 1) => tier i = 2
    let ord : List (Fin (k - 1)) := S0.toList ++ S1.toList ++ S2.toList
    have hord_nd : ord.Nodup := by
      have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hd02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega
      have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨S0.nodup_toList, S1.nodup_toList, fun x hx y hy h =>
        Finset.disjoint_left.mp hd01 (Finset.mem_toList.mp hx) (h ▸ Finset.mem_toList.mp hy)⟩,
        S2.nodup_toList, fun x hx y hy h => ?_⟩
      rw [List.mem_append] at hx
      rcases hx with hx0 | hx1
      · exact Finset.disjoint_left.mp hd02 (Finset.mem_toList.mp hx0) (h ▸ Finset.mem_toList.mp hy)
      · exact Finset.disjoint_left.mp hd12 (Finset.mem_toList.mp hx1) (h ▸ Finset.mem_toList.mp hy)
    have hord_all : ∀ i : Fin (k - 1), i ∈ ord := by
      intro i; dsimp only [ord]; rw [List.mem_append, List.mem_append]
      have ht : tier i = 0 ∨ tier i = 1 ∨ tier i = 2 := by dsimp only [tier]; split_ifs <;> omega
      rcases ht with h | h | h
      · exact Or.inl (Or.inl (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩)))
      · exact Or.inl (Or.inr (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩)))
      · exact Or.inr (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hord_len : ord.length = k - 1 := by
      have h1 : ord.toFinset = univ := Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (hord_all i)
      have h2 := List.toFinset_card_of_nodup hord_nd
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2; exact h2.symm
    have hord_cap : ∀ p : ℕ, (hp : p < ord.length) → p < (cap ord[p]).card := by
      intro p hp
      have hlen_ord : (S0.toList ++ S1.toList ++ S2.toList).length = k - 1 := hord_len
      dsimp only [ord] at hp ⊢
      by_cases h0 : p < S0.toList.length
      · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S0 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left h0]
          exact Finset.mem_toList.mp (List.getElem_mem _)
        have ht0 := (mem_filter.mp hm).2
        have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
        have := (hcap_tier _).1 ht0; omega
      · by_cases h1 : p < S0.toList.length + S1.toList.length
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S1 := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
            exact Finset.mem_toList.mp (List.getElem_mem _)
          have ht1 := (mem_filter.mp hm).2
          have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
          have hlen1 : S1.toList.length = S1.card := Finset.length_toList S1
          have := (hcap_tier _).2.1 ht1; omega
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S2 := by
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            exact Finset.mem_toList.mp (List.getElem_mem _)
          have ht2 := (mem_filter.mp hm).2
          have := (hcap_tier _).2.2 ht2; omega
    have hsdr : ∀ m : ℕ, (hm : m ≤ ord.length) →
        ∃ f : Fin m → Fin b, Function.Injective f ∧ ∀ p : Fin m, f p ∈ cap (ord[p.val]'(by omega)) := by
      intro m; induction m with
      | zero => intro _; exact ⟨fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      | succ m ih =>
        intro hm
        obtain ⟨f0, hf0_inj, hf0_mem⟩ := ih (by omega)
        let used : Finset (Fin b) := univ.image f0
        have hused_le : used.card ≤ m := card_image_le.trans (by simp)
        have hpos : 0 < (cap (ord[m]'(by omega)) \ used).card := by
          have h1 := hord_cap m (by omega)
          have h2 := Finset.card_sdiff_add_card_inter (cap (ord[m]'(by omega))) used
          have h3 : (cap (ord[m]'(by omega)) ∩ used).card ≤ used.card := card_le_card Finset.inter_subset_right
          omega
        obtain ⟨z_new, hz_new⟩ := card_pos.mp hpos
        rw [mem_sdiff] at hz_new
        refine ⟨fun p => if h : p.val < m then f0 ⟨p.val, h⟩ else z_new, ?_, ?_⟩
        · intro p1 p2 heq
          by_cases h1 : p1.val < m <;> by_cases h2 : p2.val < m
          · simp only [dif_pos h1, dif_pos h2] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (hf0_inj heq))
          · simp only [dif_pos h1, dif_neg h2] at heq
            exact False.elim (hz_new.2 (mem_image.mpr ⟨⟨p1.val, h1⟩, mem_univ _, heq⟩))
          · simp only [dif_neg h1, dif_pos h2] at heq
            exact False.elim (hz_new.2 (mem_image.mpr ⟨⟨p2.val, h2⟩, mem_univ _, heq.symm⟩))
          · exact Fin.ext (by omega)
        · intro p; by_cases h : p.val < m
          · simp only [dif_pos h]; exact hf0_mem ⟨p.val, h⟩
          · have hpm : p.val = m := by omega
            have hord_eq : ord[p.val]'(by omega) = ord[m]'(by omega) := by congr 1
            simp only [dif_neg h, hord_eq]; exact hz_new.1
    obtain ⟨f, hf_inj, hf_mem⟩ := hsdr ord.length (le_refl _)
    let posOf : Fin (k - 1) → Fin ord.length := fun i =>
      ⟨ord.idxOf i, List.idxOf_lt_length_iff.mpr (hord_all i)⟩
    have hpos_eq : ∀ i : Fin (k - 1), ord[(posOf i).val] = i := fun i => List.getElem_idxOf _
    have hpos_inj : Function.Injective posOf := fun i1 i2 h => by
      have := congrArg (fun p : Fin ord.length => ord[p.val]) h
      simpa only [hpos_eq] using this
    let zs : List (Fin b) := List.ofFn (fun i : Fin (k - 1) => f (posOf i))
    refine ⟨zs, by simp [zs], ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]; exact hf_inj.comp hpos_inj
    · intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨i, rfl⟩ := hz
      exact (mem_filter.mp (hf_mem (posOf i))).1
    · intro i hi
      have hik : i < k - 1 := by simp [zs] at hi; exact hi
      have hget : zs[i] = f (posOf ⟨i, hik⟩) := by simp [zs]
      rw [hget]
      have hm := hf_mem (posOf ⟨i, hik⟩)
      rw [hpos_eq] at hm
      have hmf := (mem_filter.mp hm).2
      exact ⟨hmf.1, hmf.2.symm⟩
  let A_no1 : Finset (Fin a) := univ.erase xm1
  have hAno1_c : A_no1.card = a - 1 := by
    rw [card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
  by_cases hboth_miss : ∃ u ∈ A_no1, ¬ H.Adj (inl u) (inr y1) ∧ ¬ H.Adj (inl u) (inr y2)
  · obtain ⟨u, huA, hu1, hu2⟩ := hboth_miss
    have hxm1_y1 : H.Adj (inl xm1) (inr y1) := by
      by_contra hno
      have hsub : ({u, xm1} : Finset (Fin a)) ⊆ univ.filter fun x => ¬ H.Adj (inl x) (inr y1) := by
        intro x hx; rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub; rw [card_pair (mem_erase.mp huA).1] at this
      have := hmiss_le1 y1; omega
    have hS_adj : ∀ x ∈ A_no1.erase u, H.Adj (inl x) (inr y1) ∧ H.Adj (inl x) (inr y2) := by
      intro x hx; rw [mem_erase] at hx
      constructor
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ univ.filter fun q => ¬ H.Adj (inl q) (inr y1) := by
          intro q hq; rw [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have := card_le_card hsub; rw [card_pair hx.1.symm] at this; have := hmiss_le1 y1; omega
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ univ.filter fun q => ¬ H.Adj (inl q) (inr y2) := by
          intro q hq; rw [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have := card_le_card hsub; rw [card_pair hx.1.symm] at this; have := hmiss_le1 y2; omega
    let S := A_no1.erase u
    have hSc : S.card = a - 2 := by rw [card_erase_of_mem huA, hAno1_c]; omega
    have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := Finset.exists_min_image S bad hSne
    have hx_min_ne1 : x_min ≠ xm1 := (mem_erase.mp (mem_erase.mp hx_min_mem).2).1
    have hbad_pair0 : bad xm1 + bad x_min < b - 2 := by
      have h1 : S.card * bad x_min ≤ ∑ x ∈ S, bad x := by
        calc S.card * bad x_min = ∑ _ ∈ S, bad x_min := by simp
          _ ≤ ∑ x ∈ S, bad x := sum_le_sum hx_min
      have h2 : bad xm1 + ∑ x ∈ S, bad x ≤ b - 2 := by
        have hnot : xm1 ∉ S := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
        have hs := sum_le_sum_of_subset (f := bad) (subset_univ (insert xm1 S))
        rw [Finset.sum_insert hnot] at hs; omega
      have h3 := hbad_cap xm1
      have hSc4 : 4 ≤ S.card := by omega
      have h4x : 4 * bad x_min ≤ S.card * bad x_min := Nat.mul_le_mul_right _ hSc4
      omega
    let rest := (S.erase x_min).toList.take (k - 2)
    have hrest_len : rest.length = k - 2 := by
      have : k - 2 ≤ (S.erase x_min).card := by rw [card_erase_of_mem hx_min_mem, hSc]; omega
      simp [rest, this]
    let xs : List (Fin a) := xm1 :: x_min :: rest
    have hxs_len : xs.length = k := by simp [xs, hrest_len]; omega
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => ?_, (S.erase x_min).nodup_toList.sublist (List.take_sublist _ _)⟩
      · rw [List.mem_cons] at h
        rcases h with heq | hmem
        · exact hx_min_ne1 heq.symm
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take hmem))).2).2).1 rfl
      · exact (mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take h))).1 rfl
    have hxs_memS : ∀ i : ℕ, (hi : 1 ≤ i) → (hi2 : i < k) → xs[i]'(by omega) ∈ S := by
      intro i hi hi2
      cases i with
      | zero => omega
      | succ j =>
        cases j with
        | zero => simp [xs, hx_min_mem]
        | succ j2 =>
          simp only [xs, List.getElem_cons_succ]
          exact (mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _)))).2
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl ⟨rfl, by simp [xs], by simpa [xs] using hbad_pair0⟩
      · exact Or.inr ⟨fun h => (mem_erase.mp (mem_erase.mp (hxs_memS i (by omega) (by omega))).2).1 h,
                      fun h => (mem_erase.mp (mem_erase.mp (hxs_memS (i + 1) (by omega) (by omega))).2).1 h⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_in_S : xs.getLast hxs_ne ∈ S := by
      rw [List.getLast_eq_getElem]
      exact hxs_memS (xs.length - 1) (by omega) (by omega)
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (mem_erase.mp (mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hxm1_y1.symm)
      (hS_adj _ hlast_in_S).2
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
  · push_neg at hboth_miss
    have hex_pair : ∃ x0 xlast : Fin a, x0 ∈ A_no1 ∧ xlast ∈ A_no1 ∧ x0 ≠ xlast ∧
        H.Adj (inl x0) (inr y1) ∧ H.Adj (inl xlast) (inr y2) := by
      let G1 := A_no1.filter fun x => H.Adj (inl x) (inr y1)
      let G2 := A_no1.filter fun x => H.Adj (inl x) (inr y2)
      have hG1 : a - 2 ≤ G1.card := by
        have hsub : A_no1 \ G1 ⊆ univ.filter fun x => ¬ H.Adj (inl x) (inr y1) := by
          intro x hx; rw [mem_sdiff, mem_filter] at hx
          exact mem_filter.mpr ⟨mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
        have hc := (card_le_card hsub).trans (hmiss_le1 y1)
        have hcs := Finset.card_sdiff_add_card_eq_card (filter_subset _ A_no1 : G1 ⊆ A_no1)
        dsimp only [G1] at hc hcs ⊢; omega
      have hG2 : a - 2 ≤ G2.card := by
        have hsub : A_no1 \ G2 ⊆ univ.filter fun x => ¬ H.Adj (inl x) (inr y2) := by
          intro x hx; rw [mem_sdiff, mem_filter] at hx
          exact mem_filter.mpr ⟨mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
        have hc := (card_le_card hsub).trans (hmiss_le1 y2)
        have hcs := Finset.card_sdiff_add_card_eq_card (filter_subset _ A_no1 : G2 ⊆ A_no1)
        dsimp only [G2] at hc hcs ⊢; omega
      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < G1.card)
      have hG2e : 0 < (G2.erase x0).card := by
        by_cases hm : x0 ∈ G2
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨xl, hxl⟩ := card_pos.mp hG2e
      rw [mem_erase, mem_filter] at hxl
      rw [mem_filter] at hx0
      exact ⟨x0, xl, hx0.1, hxl.2.1, hxl.1.symm, hx0.2, hxl.2.2⟩
    obtain ⟨x0, xl, hx0A, hxlA, hx0l, hx0_y1, hxl_y2⟩ := hex_pair
    let mid := ((A_no1.erase x0).erase xl).toList.take (k - 2)
    have hmid_len : mid.length = k - 2 := by
      have : k - 2 ≤ ((A_no1.erase x0).erase xl).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hx0l.symm, hxlA⟩), card_erase_of_mem hx0A, hAno1_c]; omega
      simp [mid, this]
    let xs : List (Fin a) := x0 :: (mid ++ [xl])
    have hxs_len : xs.length = k := by simp [xs, hmid_len]; omega
    have hmid_mem : ∀ x ∈ mid, x ∈ A_no1 ∧ x ≠ x0 ∧ x ≠ xl := fun x hx => by
      have h := Finset.mem_toList.mp (List.mem_of_mem_take hx)
      rw [mem_erase, mem_erase] at h
      exact ⟨h.2.2, h.2.1, h.1⟩
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h => ?_, ((A_no1.erase x0).erase xl).nodup_toList.sublist (List.take_sublist _ _),
        List.nodup_singleton _, fun x hx y hy h => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at h
        rcases h with hm | heq
        · exact (hmid_mem x0 hm).2.1 rfl
        · exact hx0l heq
      · rw [List.mem_singleton] at hy; subst hy; exact (hmid_mem x hx).2.2 h
    have hxs_no1 : ∀ x ∈ xs, x ≠ xm1 := fun x hx => by
      simp only [xs, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | hm
      · rw [h]; exact (mem_erase.mp hx0A).1
      · rcases hm with hm | h
        · exact (mem_erase.mp (hmid_mem x hm).1).1
        · simp at h; rw [h]; exact (mem_erase.mp hxlA).1
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi =>
      Or.inr ⟨hxs_no1 _ (List.getElem_mem _), hxs_no1 _ (List.getElem_mem _)⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_eq : xs.getLast hxs_ne = xl := by
      simp [xs, List.getLast_cons, List.getLast_append_singleton]
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (mem_erase.mp (mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hx0_y1.symm)
      (by rw [hlast_eq]; exact hxl_y2)
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
lemma foldMaxMono {α : Type*} (l : List α) (g : ℕ → α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (a : ℕ) : a ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih => simp only [List.foldl_cons]; exact (hg a x).trans (ih (g a x))
lemma foldMaxMem {α : Type*} (l : List α) (g : ℕ → α → ℕ) (h : α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (hh : ∀ a x, h x ≤ g a x) (a : ℕ) {x : α} (hx : x ∈ l) :
    h x ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (hh a x).trans (foldMaxMono ys g hg _)
    · exact ih (g a y) hys
def sideABound (s aS delta da MA MSA : ℕ) (env stA stA_in : List ℕ) (ojMY : ℕ) : ℕ :=
  let remA := s - aS
  let v_norm := (List.range (min da aS + 1)).foldl (fun acc da1 =>
    let da2 := da - da1
    if da2 ≤ remA then
      let aS2 := aS - da1
      let remA2 := remA - da2
      let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
      let v_out :=
        if (MSA = MA ∧ aS > 0) ∨ remA2 = 0 then remA2 * env.getD (min MA (stA.getD MA 0)) 0
        else env.getD MA 0 + (remA2 - 1) * env.getD (min MA (stA.getD MA 0)) 0
      max acc (v_in + v_out)
    else acc) 0
  let c_oj := env.getD (min MA ojMY) 0
  let n_hi := min (s - da) (s - delta)
  let n_lo := (s - da) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MA 0 + (n_hi - 1) * env.getD (min MA (stA.getD MA 0)) 0 + n_lo * c_oj
  min v_norm v_oj
def sideYBoundTernary (big b1 b2 delta dy MY M1 M2 : ℕ)
    (env stY st1 st2 : List ℕ) (ojMA : ℕ) : ℕ :=
  let p1 := b1 - b2
  let p0 := big - b1
  let v_norm := (List.range (min dy b2 + 1)).foldl (fun acc1 dy2 =>
    let rem_d := dy - dy2
    (List.range (min rem_d p1 + 1)).foldl (fun acc2 dy1 =>
      let dy0 := rem_d - dy1
      if dy0 ≤ p0 then
        let n2 := b2 - dy2
        let n1 := p1 - dy1
        let n0 := p0 - dy0
        let v2 := if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0
        let v1 :=
          if (M2 = M1 ∧ b2 > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
          else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0
        let v0 :=
          if (M1 = MY ∧ b1 > 0) ∨ n0 = 0 then n0 * env.getD (min MY (stY.getD MY 0)) 0
          else env.getD MY 0 + (n0 - 1) * env.getD (min MY (stY.getD MY 0)) 0
        max acc2 (v2 + v1 + v0)
      else acc2) acc1) 0
  let c_oj := env.getD (min MY ojMA) 0
  let n_hi := min (big - dy) (big - delta)
  let n_lo := (big - dy) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MY 0 + (n_hi - 1) * env.getD (min MY (stY.getD MY 0)) 0 + n_lo * c_oj
  min v_norm v_oj
def checkSwSplitTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (cap : ℕ) : Bool :=
  (List.range (W0 + 1)).all fun MA =>
    (List.range (W0 + 1)).all fun MY =>
      if req_max ≤ max MA MY ∧ MY ≤ oa.getD MA 0 ∧ MA ≤ oa.getD MY 0 then
        (List.range (min 2 s + 1)).all fun da =>
          let dy := 2 - da
          if dy ≤ big then
            let ojMY := oj_cap.getD MY W0
            let ojMA := oj_cap.getD MA W0
            (if aS = 0 then [0] else if aS = s then [MA] else List.range (MA + 1)).all fun MSA =>
              let vA := sideABound s aS delta da MA MSA env stA stA_in ojMY
              (if b1 = 0 then [0] else if b1 = big then [MY] else List.range (MY + 1)).all fun M1 =>
                (if b2 = 0 then [0] else if b2 = b1 then [M1] else List.range (M1 + 1)).all fun M2 =>
                  if !fullS || aS = 0 || b2 = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0) then
                    decide (vA + sideYBoundTernary big b1 b2 delta dy MY M1 M2 env stY st1 st2 ojMA ≤ cap)
                  else true
          else true
      else true
def checkSwDualTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 st2 : List ℕ) (eD rhs : ℕ) : Bool :=
  if rhs < eD then false
  else
    let rem := rhs - eD
    (decide (B1 ≤ rem) && checkSwSplitTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 stA stY oa oj_cap stA_in st1 st2 (rem - B1)) ||
    (!(B1 == B2 && env1 == env2) && decide (B2 ≤ rem) &&
      checkSwSplitTernaryLe s big aS b1 b2 delta W0 req_max fullS env2 stA stY oa oj_cap stA_in st1 st2 (rem - B2))
def listMin (a b : List ℕ) : List ℕ :=
  (List.range (min a.length b.length)).map fun i => min (a.getD i 0) (b.getD i 0)
lemma sum_subset_diff_le {ι : Type*} [DecidableEq ι] {W0 : ℕ}
    {w : ι → ℕ} {cost : ι → ℕ} {env st : List ℕ}
    (hcost : ∀ x, cost x ≤ env.getD (w x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hw : ∀ x, w x ≤ W0)
    (T P : Finset ι) (hPT : P ⊆ T)
    (hsame : ∀ x1 ∈ T, ∀ x2 ∈ T, x1 ≠ x2 → w x2 ≤ st.getD (w x1) 0)
    (M : ℕ) (hM_le : M ≤ W0)
    (hTmax : ∀ x ∈ T, w x ≤ M)
    (hMex : T.Nonempty → ∃ x0 ∈ T, w x0 = M) :
    (∑ x ∈ P, cost x) ≤ if P.card > 0 then env.getD M 0 + (P.card - 1) * env.getD (min M (st.getD M 0)) 0 else 0 := by
  by_cases hne : P.Nonempty
  · have hPpos : P.card > 0 := card_pos.mpr hne
    rw [if_pos hPpos]
    obtain ⟨x0, hx0T, hx0M⟩ := hMex (hne.mono hPT)
    have hrest_bnd : ∀ x ∈ P, x ≠ x0 → cost x ≤ env.getD (min M (st.getD M 0)) 0 := fun x hx hne0 =>
      (hcost x).trans (hmono _ _ (le_min (hTmax x (hPT hx)) (hx0M ▸ hsame x0 hx0T x (hPT hx) hne0.symm)) (le_trans (min_le_left _ _) hM_le))
    by_cases hm : x0 ∈ P
    · rw [← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ env.getD M 0 := hx0M ▸ hcost x0
      have h2 : (∑ x ∈ P.erase x0, cost x) ≤ (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P.erase x0, cost x) ≤ ∑ _ ∈ P.erase x0, env.getD (min M (st.getD M 0)) 0 :=
              sum_le_sum fun x hx => hrest_bnd x (mem_erase.mp hx).2 (mem_erase.mp hx).1
          _ = (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by simp
      rw [card_erase_of_mem hm] at h2; omega
    · have hall : (∑ x ∈ P, cost x) ≤ P.card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P, cost x) ≤ ∑ _ ∈ P, env.getD (min M (st.getD M 0)) 0 :=
              sum_le_sum fun x hx => hrest_bnd x hx (fun h => hm (h ▸ hx))
          _ = P.card * env.getD (min M (st.getD M 0)) 0 := by simp
      have htop : env.getD (min M (st.getD M 0)) 0 ≤ env.getD M 0 := hmono _ _ (min_le_left _ _) hM_le
      have hmul : P.card * env.getD (min M (st.getD M 0)) 0 =
          env.getD (min M (st.getD M 0)) 0 + (P.card - 1) * env.getD (min M (st.getD M 0)) 0 := by
        cases hc : P.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul, add_comm]
      omega
  · have h0 : P = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst h0; simp
lemma sum_oj_cap_le {ι : Type*} [Fintype ι] [DecidableEq ι] {delta W0 : ℕ}
    {w : ι → ℕ} {cost : ι → ℕ} {env st : List ℕ}
    (hcost : ∀ x, cost x ≤ env.getD (w x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hw : ∀ x, w x ≤ W0)
    (hsame : ∀ x1 x2 : ι, x1 ≠ x2 → w x2 ≤ st.getD (w x1) 0)
    (x0 : ι) (hx0 : ∀ x, w x ≤ w x0)
    (Nlo : Finset ι) (hNlo_ge : delta ≤ Nlo.card) (ojC : ℕ) (hNlo_w : ∀ x ∈ Nlo, w x ≤ ojC)
    (D : Finset ι) :
    let n := Fintype.card ι
    let c_oj := env.getD (min (w x0) ojC) 0
    let n_hi := min (n - D.card) (n - delta)
    let n_lo := (n - D.card) - n_hi
    (∑ x ∈ univ \ D, cost x) ≤
      if n_hi = 0 then n_lo * c_oj
      else env.getD (w x0) 0 + (n_hi - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 + n_lo * c_oj := by
  intro n c_oj n_hi n_lo
  have hPcard : (univ \ D).card = n - D.card := by
    rw [card_sdiff_of_subset (subset_univ D), Finset.card_univ]
  let Plo := (univ \ D) ∩ Nlo
  let Phi := (univ \ D) \ Nlo
  have hdisj : Disjoint Phi Plo := Finset.disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hunion : Phi ∪ Plo = univ \ D := by ext x; simp [Phi, Plo]; tauto
  have hsum_sp : (∑ x ∈ univ \ D, cost x) = (∑ x ∈ Phi, cost x) + (∑ x ∈ Plo, cost x) := by
    rw [← hunion, sum_union hdisj]
  have hcard_sp : Phi.card + Plo.card = n - D.card := by
    rw [← hPcard, ← hunion, card_union_of_disjoint hdisj]
  have hPhi_le : Phi.card ≤ n_hi := by
    refine le_min (by omega) ?_
    have h1 : Phi ⊆ univ \ Nlo := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset (subset_univ Nlo), Finset.card_univ] at h2; omega
  have hPlo_bnd : (∑ x ∈ Plo, cost x) ≤ Plo.card * c_oj := by
    calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, c_oj := sum_le_sum fun x hx =>
          (hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0)))
      _ = Plo.card * c_oj := by simp
  have hPhi_bnd : (∑ x ∈ Phi, cost x) ≤
      if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 else 0 :=
    sum_subset_diff_le hcost hmono hw univ Phi (subset_univ _) (fun x1 _ x2 _ h => hsame x1 x2 h)
      (w x0) (hw x0) (fun x _ => hx0 x) (fun _ => ⟨x0, mem_univ _, rfl⟩)
  have hcoj_le_top : c_oj ≤ env.getD (w x0) 0 := hmono _ _ (min_le_left _ _) (hw x0)
  let c_st := env.getD (min (w x0) (st.getD (w x0) 0)) 0
  have hPlo_sharp : (∑ x ∈ Plo, cost x) ≤
      (if x0 ∈ Plo then c_oj + (Plo.card - 1) * min c_oj c_st else Plo.card * min c_oj c_st) := by
    have hother : ∀ x ∈ Plo, x ≠ x0 → cost x ≤ min c_oj c_st := fun x hx hne =>
      le_min ((hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0))))
             ((hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x hne.symm)) (le_trans (min_le_left _ _) (hw x0))))
    by_cases hm : x0 ∈ Plo
    · rw [if_pos hm, ← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ c_oj := (hcost x0).trans (hmono _ _ (le_min (le_refl _) (hNlo_w x0 (Finset.mem_inter.mp hm).2)) (le_trans (min_le_left _ _) (hw x0)))
      have h2 : (∑ x ∈ Plo.erase x0, cost x) ≤ (Plo.erase x0).card * min c_oj c_st := by
        calc (∑ x ∈ Plo.erase x0, cost x) ≤ ∑ _ ∈ Plo.erase x0, min c_oj c_st :=
              sum_le_sum fun x hx => hother x (mem_erase.mp hx).2 (mem_erase.mp hx).1
          _ = (Plo.erase x0).card * min c_oj c_st := by simp
      rw [card_erase_of_mem hm] at h2; omega
    · rw [if_neg hm]
      calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, min c_oj c_st :=
            sum_le_sum fun x hx => hother x hx (fun h => hm (h ▸ hx))
        _ = Plo.card * min c_oj c_st := by simp
  have hcst_le_top : c_st ≤ env.getD (w x0) 0 := hmono _ _ (min_le_left _ _) (hw x0)
  have hm_le_oj : min c_oj c_st ≤ c_oj := min_le_left _ _
  have hm_le_st : min c_oj c_st ≤ c_st := min_le_right _ _
  change (∑ x ∈ Phi, cost x) ≤ if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * c_st else 0 at hPhi_bnd
  change (∑ x ∈ univ \ D, cost x) ≤ if n_hi = 0 then n_lo * c_oj else env.getD (w x0) 0 + (n_hi - 1) * c_st + n_lo * c_oj
  by_cases hnhi0 : n_hi = 0
  · rw [if_pos hnhi0]
    have hPhi0 : Phi.card = 0 := by omega
    have hPlo_eq : Plo.card = n_lo := by omega
    rw [if_neg (by omega)] at hPhi_bnd
    rw [hsum_sp]; rw [hPlo_eq] at hPlo_bnd; omega
  · rw [if_neg hnhi0]
    by_cases hPhipos : Phi.card > 0
    · rw [if_pos hPhipos] at hPhi_bnd
      have hmul_st : (n_hi - 1) * c_st = (Phi.card - 1) * c_st + (n_hi - Phi.card) * c_st := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul_lo : Plo.card * min c_oj c_st = (n_hi - Phi.card) * min c_oj c_st + n_lo * min c_oj c_st := by
        rw [← Nat.add_mul]; congr 1; omega
      by_cases hm : x0 ∈ Plo
      ·
        have hPhi_all_st : (∑ x ∈ Phi, cost x) ≤ Phi.card * c_st := by
          calc (∑ x ∈ Phi, cost x) ≤ ∑ _ ∈ Phi, c_st := sum_le_sum fun x hx =>
                (hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hm)))) (le_trans (min_le_left _ _) (hw x0)))
            _ = Phi.card * c_st := by simp
        rw [if_pos hm] at hPlo_sharp
        have hPlo_pos : 1 ≤ Plo.card := card_pos.mpr ⟨x0, hm⟩
        by_cases hPhieq : Phi.card = n_hi
        · have hPlo_eq : Plo.card = n_lo := by omega
          have h1 : Phi.card * c_st ≤ env.getD (w x0) 0 + (n_hi - 1) * c_st := by
            have : n_hi * c_st = c_st + (n_hi - 1) * c_st := by
              cases hn : n_hi with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
            rw [hPhieq, this]; omega
          have h2 : c_oj + (Plo.card - 1) * min c_oj c_st ≤ n_lo * c_oj := by
            have : (Plo.card - 1) * min c_oj c_st ≤ (Plo.card - 1) * c_oj := Nat.mul_le_mul_left _ hm_le_oj
            have h3 : c_oj + (Plo.card - 1) * c_oj = Plo.card * c_oj := by
              cases hp : Plo.card with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
            rw [hPlo_eq] at this h3 ⊢; omega
          omega
        · have hmul_lo2 : (Plo.card - 1) * min c_oj c_st = (n_hi - 1 - Phi.card) * min c_oj c_st + n_lo * min c_oj c_st := by
            rw [← Nat.add_mul]; congr 1; omega
          have hstep1 : Phi.card * c_st + (n_hi - 1 - Phi.card) * min c_oj c_st ≤ (n_hi - 1) * c_st := by
            have : (n_hi - 1 - Phi.card) * min c_oj c_st ≤ (n_hi - 1 - Phi.card) * c_st := Nat.mul_le_mul_left _ hm_le_st
            have hadd : Phi.card * c_st + (n_hi - 1 - Phi.card) * c_st = (n_hi - 1) * c_st := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hstep2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
          omega
      · rw [if_neg hm] at hPlo_sharp
        have h1 : (n_hi - Phi.card) * min c_oj c_st ≤ (n_hi - Phi.card) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        omega
    ·
      rw [if_neg hPhipos] at hPhi_bnd
      have hPhi0 : Phi.card = 0 := by omega
      have hPlo_eq : Plo.card = n_hi + n_lo := by omega
      by_cases hm : x0 ∈ Plo
      · rw [if_pos hm] at hPlo_sharp
        have hmul : (Plo.card - 1) * min c_oj c_st = (n_hi - 1) * min c_oj c_st + n_lo * min c_oj c_st := by
          rw [← Nat.add_mul]; congr 1; omega
        have h1 : (n_hi - 1) * min c_oj c_st ≤ (n_hi - 1) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        omega
      · rw [if_neg hm] at hPlo_sharp
        have hmul : Plo.card * min c_oj c_st = min c_oj c_st + (n_hi - 1) * min c_oj c_st + n_lo * min c_oj c_st := by
          have : Plo.card = 1 + (n_hi - 1) + n_lo := by omega
          rw [this, Nat.add_mul, Nat.add_mul, one_mul]
        have h1 : (n_hi - 1) * min c_oj c_st ≤ (n_hi - 1) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        have h0 : min c_oj c_st ≤ env.getD (w x0) 0 := le_trans hm_le_oj hcoj_le_top
        omega
lemma sum_sideA_le_sideABound {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {costA : Fin s → ℕ}
    (hdegB : ∀ y : Fin big, delta ≤ (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env stA stA_in : List ℕ)
    (hcost : ∀ x : Fin s, costA x ≤ env.getD (wA x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0)
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (SA : Finset (Fin s))
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (x0 : Fin s) (hx0 : ∀ x, wA x ≤ wA x0)
    (y0 : Fin big) (ojMY : ℕ)
    (hoj : ∀ x : Fin s, H.Adj (inl x) (inr y0) → wA x ≤ ojMY)
    (DA : Finset (Fin s)) :
    let MSA := if hne : SA.Nonempty then wA (Classical.choose (exists_max_image SA wA hne)) else 0
    (∑ x ∈ univ \ DA, costA x) ≤
      sideABound s SA.card delta DA.card (wA x0) MSA env stA stA_in ojMY := by
  intro MSA
  unfold sideABound; dsimp only []
  refine le_min ?_ ?_
  · let DA1 := SA ∩ DA
    let DA2 := (univ \ SA) ∩ DA
    have hDA_sum : DA1.card + DA2.card = DA.card := by
      have h1 : DA1 ∪ DA2 = DA := by ext x; simp [DA1, DA2]; tauto
      have h2 : Disjoint DA1 DA2 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rw [← card_union_of_disjoint h2, h1]
    have hDA1_le : DA1.card ≤ min DA.card SA.card := le_min (card_le_card Finset.inter_subset_right) (card_le_card Finset.inter_subset_left)
    have hDA2_le : DA2.card ≤ s - SA.card := by
      have h2 := card_le_card (Finset.inter_subset_left : DA2 ⊆ univ \ SA)
      rw [card_sdiff_of_subset (subset_univ SA), Finset.card_univ, Fintype.card_fin] at h2; exact h2
    have hsplit : (∑ x ∈ univ \ DA, costA x) =
        (∑ x ∈ SA \ DA, costA x) + (∑ x ∈ (univ \ SA) \ DA, costA x) := by
      have hdisj : Disjoint (SA \ DA) ((univ \ SA) \ DA) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp h1).1
      rw [← sum_union hdisj]; congr 1; ext x; simp; tauto
    have hcard_in : (SA \ DA).card = SA.card - DA1.card := by
      have : SA \ DA = SA \ DA1 := by ext x; simp [DA1]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left]
    have hcard_out : ((univ \ SA) \ DA).card = (s - SA.card) - DA2.card := by
      have : (univ \ SA) \ DA = (univ \ SA) \ DA2 := by ext x; simp [DA2]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left, card_sdiff_of_subset (subset_univ SA), Finset.card_univ, Fintype.card_fin]
    have hMSA_le : MSA ≤ wA x0 := by
      dsimp only [MSA]; split_ifs with hne
      · exact hx0 _
      · omega
    have hin : (∑ x ∈ SA \ DA, costA x) ≤
        if SA.card - DA1.card > 0 then env.getD MSA 0 + (SA.card - DA1.card - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0 := by
      rw [← hcard_in]
      refine sum_subset_diff_le hcost hmono hwA SA (SA \ DA) sdiff_subset hsameSA MSA (hMSA_le.trans (hwA x0)) ?_ ?_
      · intro x hx; have hne : SA.Nonempty := ⟨x, hx⟩
        simp only [MSA, dif_pos hne]; exact (Classical.choose_spec (exists_max_image SA wA hne)).2 x hx
      · intro hne; exact ⟨Classical.choose (exists_max_image SA wA hne),
          (Classical.choose_spec (exists_max_image SA wA hne)).1, by simp [MSA, dif_pos hne]⟩
    have hout : (∑ x ∈ (univ \ SA) \ DA, costA x) ≤
        if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0 then
          ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
        else env.getD (wA x0) 0 + ((s - SA.card) - DA2.card - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by
      by_cases hc : (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hSApos⟩ | hrem0
        · have hSAne : SA.Nonempty := card_pos.mp hSApos
          let xs0 := Classical.choose (exists_max_image SA wA hSAne)
          have hxs0 := Classical.choose_spec (exists_max_image SA wA hSAne)
          have hxs0M : wA xs0 = wA x0 := by simpa [MSA, dif_pos hSAne, xs0] using hMeq
          calc (∑ x ∈ (univ \ SA) \ DA, costA x)
              ≤ ∑ _ ∈ (univ \ SA) \ DA, env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 :=
                sum_le_sum fun x hx => (hcost x).trans (hmono _ _
                  (le_min (hx0 x) (hxs0M ▸ hsameA xs0 x (fun h => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (h ▸ hxs0.1))))
                  (le_trans (min_le_left _ _) (hwA x0)))
            _ = ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by simp [hcard_out]
        · have h0 : (univ \ SA) \ DA = ∅ := card_eq_zero.mp (by omega)
          rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hpos : ((univ \ SA) \ DA).card > 0 := by omega
        have h1 := sum_subset_diff_le hcost hmono hwA univ ((univ \ SA) \ DA) (subset_univ _)
          (fun x1 _ x2 _ h => hsameA x1 x2 h) (wA x0) (hwA x0) (fun x _ => hx0 x) (fun _ => ⟨x0, mem_univ _, rfl⟩)
        rw [if_pos hpos, hcard_out] at h1; exact h1
    have hmem := foldMaxMem (List.range (min DA.card SA.card + 1))
      (fun acc da1 =>
        let da2 := DA.card - da1
        if da2 ≤ s - SA.card then
          let aS2 := SA.card - da1
          let remA2 := (s - SA.card) - da2
          let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
          let v_out :=
            if (MSA = wA x0 ∧ SA.card > 0) ∨ remA2 = 0 then remA2 * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
            else env.getD (wA x0) 0 + (remA2 - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
          max acc (v_in + v_out)
        else acc)
      (fun da1 => if DA.card - da1 ≤ s - SA.card then
        (if SA.card - da1 > 0 then env.getD MSA 0 + (SA.card - da1 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0) +
        (if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - (DA.card - da1) = 0 then
          ((s - SA.card) - (DA.card - da1)) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
         else env.getD (wA x0) 0 + ((s - SA.card) - (DA.card - da1) - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0)
        else 0)
      (fun a x => by
        dsimp only []
        by_cases h : DA.card - x ≤ s - SA.card
        · simp only [if_pos h]; exact le_max_left _ _
        · simp only [if_neg h]; exact le_refl a)
      (fun a x => by
        dsimp only []
        by_cases h : DA.card - x ≤ s - SA.card
        · simp only [if_pos h]; exact le_max_right _ _
        · simp only [if_neg h]; exact Nat.zero_le a)
      0 (List.mem_range.mpr (by omega : DA1.card < min DA.card SA.card + 1))
    have hda2_eq : DA.card - DA1.card = DA2.card := by omega
    simp only [hda2_eq, if_pos hDA2_le] at hmem
    omega
  ·
    have h := sum_oj_cap_le hcost hmono hwA hsameA x0 hx0
      (univ.filter fun x : Fin s => H.Adj (inl x) (inr y0)) (hdegB y0) ojMY
      (fun x hx => hoj x (mem_filter.mp hx).2) DA
    simpa [Fintype.card_fin] using h
lemma sum_sideY_le_sideYBoundTernary {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wY : Fin big → ℕ} {costY : Fin big → ℕ}
    (hdegA : ∀ x : Fin s, delta ≤ (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (env stY st1 st2 : List ℕ)
    (hcost : ∀ y : Fin big, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwY : ∀ y, wY y ≤ W0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (y0 : Fin big) (hy0 : ∀ y, wY y ≤ wY y0)
    (x0 : Fin s) (ojMA : ℕ)
    (hoj : ∀ y : Fin big, H.Adj (inl x0) (inr y) → wY y ≤ ojMA)
    (DY : Finset (Fin big)) :
    let M1 := if hne : S1.Nonempty then wY (Classical.choose (exists_max_image S1 wY hne)) else 0
    let M2 := if hne : S2.Nonempty then wY (Classical.choose (exists_max_image S2 wY hne)) else 0
    (∑ y ∈ univ \ DY, costY y) ≤
      sideYBoundTernary big S1.card S2.card delta DY.card (wY y0) M1 M2 env stY st1 st2 ojMA := by
  intro M1 M2
  unfold sideYBoundTernary; dsimp only []
  refine le_min ?_ ?_
  · let P2 := S2 \ DY
    let P1 := (S1 \ S2) \ DY
    let P0 := (univ \ S1) \ DY
    let DY2 := S2 ∩ DY
    let DY1 := (S1 \ S2) ∩ DY
    let DY0 := (univ \ S1) ∩ DY
    have hd21 : Disjoint P2 P1 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp h1).1
    have hd20 : Disjoint P2 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (hS21 (mem_sdiff.mp h1).1)
    have hd10 : Disjoint P1 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp (mem_sdiff.mp h1).1).1
    have hsplit : (∑ y ∈ univ \ DY, costY y) = (∑ y ∈ P2, costY y) + (∑ y ∈ P1, costY y) + (∑ y ∈ P0, costY y) := by
      have hu : (P2 ∪ P1) ∪ P0 = univ \ DY := by
        ext y; simp only [P2, P1, P0, mem_union, mem_sdiff, mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1, h2, hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, sum_union (Finset.disjoint_union_left.mpr ⟨hd20, hd10⟩), sum_union hd21]
    have hDY_sum : DY2.card + DY1.card + DY0.card = DY.card := by
      have hdA : Disjoint DY2 DY1 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hdB : Disjoint (DY2 ∪ DY1) DY0 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (hS21 (Finset.mem_inter.mp h1).1),
         Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (mem_sdiff.mp (Finset.mem_inter.mp h1).1).1⟩
      have hu : (DY2 ∪ DY1) ∪ DY0 = DY := by
        ext y; simp only [DY2, DY1, DY0, mem_union, Finset.mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1, h2, hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, card_union_of_disjoint hdB, card_union_of_disjoint hdA]
    have hc2 : P2.card = S2.card - DY2.card := by
      have : P2 = S2 \ DY2 := by ext y; simp [P2, DY2]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left]
    have hc1 : P1.card = (S1.card - S2.card) - DY1.card := by
      have : P1 = (S1 \ S2) \ DY1 := by ext y; simp [P1, DY1]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left, card_sdiff_of_subset hS21]
    have hc0 : P0.card = (big - S1.card) - DY0.card := by
      have : P0 = (univ \ S1) \ DY0 := by ext y; simp [P0, DY0]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left, card_sdiff_of_subset (subset_univ S1), Finset.card_univ, Fintype.card_fin]
    have hM1_le : M1 ≤ wY y0 := by
      dsimp only [M1]; split_ifs with hne
      · exact hy0 _
      · omega
    have hM2_le : M2 ≤ M1 := by
      dsimp only [M2, M1]; split_ifs with h2 h1
      · exact (Classical.choose_spec (exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (exists_max_image S2 wY h2)).1)
      · exact False.elim (h1 (h2.mono hS21))
      · omega
      · omega
    have hb2 : (∑ y ∈ P2, costY y) ≤ if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0 := by
      rw [← hc2]
      refine sum_subset_diff_le hcost hmono hwY S2 P2 sdiff_subset hsame2 M2 (hM2_le.trans (hM1_le.trans (hwY y0))) ?_ ?_
      · intro y hy; have hne : S2.Nonempty := ⟨y, hy⟩
        simp only [M2, dif_pos hne]; exact (Classical.choose_spec (exists_max_image S2 wY hne)).2 y hy
      · intro hne; exact ⟨Classical.choose (exists_max_image S2 wY hne),
          (Classical.choose_spec (exists_max_image S2 wY hne)).1, by simp [M2, dif_pos hne]⟩
    have hb1 : (∑ y ∈ P1, costY y) ≤
        if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then
          ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
        else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0 := by
      by_cases hc : (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS2pos⟩ | hrem0
        · have hS2ne : S2.Nonempty := card_pos.mp hS2pos
          have hS1ne : S1.Nonempty := hS2ne.mono hS21
          let ys2 := Classical.choose (exists_max_image S2 wY hS2ne)
          have hys2 := Classical.choose_spec (exists_max_image S2 wY hS2ne)
          have hys2M : wY ys2 = M1 := by simpa [M2, dif_pos hS2ne, ys2] using hMeq
          calc (∑ y ∈ P1, costY y)
              ≤ ∑ _ ∈ P1, env.getD (min M1 (st1.getD M1 0)) 0 :=
                sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (by simp only [M1, dif_pos hS1ne]; exact (Classical.choose_spec (exists_max_image S1 wY hS1ne)).2 y (mem_sdiff.mp (mem_sdiff.mp hy).1).1)
                          (hys2M ▸ hsame1 ys2 (hS21 hys2.1) y (mem_sdiff.mp (mem_sdiff.mp hy).1).1
                            (fun h => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (h ▸ hys2.1))))
                  (le_trans (min_le_left _ _) (hM1_le.trans (hwY y0))))
            _ = ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0 := by simp [hc1]
        · have h0 : P1 = ∅ := card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP1pos : P1.card > 0 := by omega
        have hP1sub : P1 ⊆ S1 := sdiff_subset.trans sdiff_subset
        have h := sum_subset_diff_le hcost hmono hwY S1 P1 hP1sub hsame1 M1 (hM1_le.trans (hwY y0))
          (fun y hy => by have hne : S1.Nonempty := ⟨y, hy⟩; simp only [M1, dif_pos hne]; exact (Classical.choose_spec (exists_max_image S1 wY hne)).2 y hy)
          (fun hne => ⟨Classical.choose (exists_max_image S1 wY hne), (Classical.choose_spec (exists_max_image S1 wY hne)).1, by simp [M1, dif_pos hne]⟩)
        rw [if_pos hP1pos, hc1] at h; exact h
    have hb0 : (∑ y ∈ P0, costY y) ≤
        if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then
          ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
        else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by
      by_cases hc : (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS1pos⟩ | hrem0
        · have hS1ne : S1.Nonempty := card_pos.mp hS1pos
          let ys1 := Classical.choose (exists_max_image S1 wY hS1ne)
          have hys1 := Classical.choose_spec (exists_max_image S1 wY hS1ne)
          have hys1M : wY ys1 = wY y0 := by simpa [M1, dif_pos hS1ne, ys1] using hMeq
          calc (∑ y ∈ P0, costY y)
              ≤ ∑ _ ∈ P0, env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 :=
                sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (hy0 y) (hys1M ▸ hsameY ys1 y (fun h => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (h ▸ hys1.1))))
                  (le_trans (min_le_left _ _) (hwY y0)))
            _ = ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by simp [hc0]
        · have h0 : P0 = ∅ := card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP0pos : P0.card > 0 := by omega
        have h := sum_subset_diff_le hcost hmono hwY univ P0 (subset_univ _)
          (fun y1 _ y2 _ h => hsameY y1 y2 h) (wY y0) (hwY y0) (fun y _ => hy0 y) (fun _ => ⟨y0, mem_univ _, rfl⟩)
        rw [if_pos hP0pos, hc0] at h; exact h
    have hDY2_le : DY2.card ≤ min DY.card S2.card := le_min (card_le_card Finset.inter_subset_right) (card_le_card Finset.inter_subset_left)
    have hDY1_le : DY1.card ≤ min (DY.card - DY2.card) (S1.card - S2.card) := by
      refine le_min (by omega) ?_
      have h1 := card_le_card (Finset.inter_subset_left : DY1 ⊆ S1 \ S2)
      rw [card_sdiff_of_subset hS21] at h1; exact h1
    have hDY0_le : DY0.card ≤ big - S1.card := by
      have h1 := card_le_card (Finset.inter_subset_left : DY0 ⊆ univ \ S1)
      rw [card_sdiff_of_subset (subset_univ S1), Finset.card_univ, Fintype.card_fin] at h1; exact h1
    let body : ℕ → ℕ → ℕ := fun dy2 dy1 =>
      let dy0 := (DY.card - dy2) - dy1
      let n2 := S2.card - dy2
      let n1 := (S1.card - S2.card) - dy1
      let n0 := (big - S1.card) - dy0
      (if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0) +
      (if (M2 = M1 ∧ S2.card > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
       else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0) +
      (if (M1 = wY y0 ∧ S1.card > 0) ∨ n0 = 0 then n0 * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
       else env.getD (wY y0) 0 + (n0 - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0)
    have hinner_mono : ∀ dy2 acc dy1, acc ≤ if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc (body dy2 dy1) else acc := by
      intro dy2 acc dy1; dsimp only [body]
      by_cases h : (DY.card - dy2) - dy1 ≤ big - S1.card
      · simp only [if_pos h]; exact le_max_left _ _
      · simp only [if_neg h]; exact le_refl acc
    have houter_mono : ∀ acc dy2, acc ≤ (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc2 (body dy2 dy1) else acc2) acc :=
      fun acc dy2 => foldMaxMono _ _ (hinner_mono dy2) acc
    have h2 : ∀ acc, body DY2.card DY1.card ≤ (List.range (min (DY.card - DY2.card) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - DY2.card) - dy1 ≤ big - S1.card then max acc2 (body DY2.card dy1) else acc2) acc := by
      intro acc
      have := foldMaxMem (List.range (min (DY.card - DY2.card) (S1.card - S2.card) + 1))
        (fun acc2 dy1 => if (DY.card - DY2.card) - dy1 ≤ big - S1.card then max acc2 (body DY2.card dy1) else acc2)
        (fun dy1 => if dy1 = DY1.card then body DY2.card DY1.card else 0)
        (hinner_mono DY2.card)
        (fun a dy1 => by
          by_cases h : dy1 = DY1.card
          · subst h; have hd0 : (DY.card - DY2.card) - DY1.card = DY0.card := by omega
            simp only [hd0, if_pos hDY0_le, if_pos rfl]; exact le_max_right _ _
          · simp [h])
        acc (List.mem_range.mpr (by omega : DY1.card < min (DY.card - DY2.card) (S1.card - S2.card) + 1))
      simpa using this
    have h1 := foldMaxMem (List.range (min DY.card S2.card + 1))
      (fun acc1 dy2 => (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc2 (body dy2 dy1) else acc2) acc1)
      (fun dy2 => if dy2 = DY2.card then body DY2.card DY1.card else 0)
      houter_mono
      (fun a dy2 => by
        by_cases h : dy2 = DY2.card
        · subst h; simp only [if_pos rfl]; exact h2 a
        · simp [h])
      0 (List.mem_range.mpr (by omega : DY2.card < min DY.card S2.card + 1))
    have hd0 : (DY.card - DY2.card) - DY1.card = DY0.card := by omega
    have hbody_eq : body DY2.card DY1.card =
        (if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0) +
        (if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
         else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0) +
        (if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
         else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0) := by
      dsimp only [body]; simp only [hd0]
    rw [if_pos rfl] at h1
    have hsum_le : (∑ y ∈ univ \ DY, costY y) ≤ body DY2.card DY1.card := by rw [hbody_eq]; omega
    exact hsum_le.trans h1
  · have h := sum_oj_cap_le hcost hmono hwY hsameY y0 hy0
      (univ.filter fun y : Fin big => H.Adj (inl x0) (inr y)) (hdegA x0) ojMA
      (fun y hy => hoj y (mem_filter.mp hy).2) DY
    simpa [Fintype.card_fin] using h
lemma sum_cost_le_of_checkSwSplitTernary {s big delta W0 req_max cap : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ} {costA : Fin s → ℕ} {costY : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hcostA : ∀ x, costA x ≤ env.getD (wA x) 0)
    (hcostY : ∀ y, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (inl x) (inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (hchk : checkSwSplitTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env stA stY oa oj_cap stA_in st1 st2 cap = true) :
    (∑ x ∈ univ \ DA, costA x) + (∑ y ∈ univ \ DY, costY y) ≤ cap := by
  have hneA : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, mem_univ _⟩
  have hneY : (univ : Finset (Fin big)).Nonempty := ⟨⟨0, hbig_pos⟩, mem_univ _⟩
  obtain ⟨x0, _, hx0⟩ := exists_max_image univ wA hneA
  obtain ⟨y0, _, hy0⟩ := exists_max_image univ wY hneY
  have hreqM : req_max ≤ max (wA x0) (wY y0) := by
    rcases hreq with rfl | ⟨x, hx⟩ | ⟨y, hy⟩
    · omega
    · exact le_trans hx (le_trans (hx0 x (mem_univ _)) (le_max_left _ _))
    · exact le_trans hy (le_trans (hy0 y (mem_univ _)) (le_max_right _ _))
  have hopp0 := hopp x0 y0
  let MSA := if hne : SA.Nonempty then wA (Classical.choose (exists_max_image SA wA hne)) else 0
  let M1 := if hne : S1.Nonempty then wY (Classical.choose (exists_max_image S1 wY hne)) else 0
  let M2 := if hne : S2.Nonempty then wY (Classical.choose (exists_max_image S2 wY hne)) else 0
  have hMSA_le : MSA ≤ wA x0 := by
    dsimp only [MSA]; split_ifs
    · exact hx0 _ (mem_univ _)
    · omega
  have hM1_le : M1 ≤ wY y0 := by
    dsimp only [M1]; split_ifs
    · exact hy0 _ (mem_univ _)
    · omega
  have hM2_le : M2 ≤ M1 := by
    dsimp only [M2, M1]; split_ifs with h2 h1
    · exact (Classical.choose_spec (exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (exists_max_image S2 wY h2)).1)
    · exact False.elim (h1 (h2.mono hS21))
    · omega
    · omega
  have hsumA := sum_sideA_le_sideABound hdegB env stA stA_in hcostA hmono hwA hsameA SA hsameSA x0 (fun x => hx0 x (mem_univ _))
    y0 (oj_cap.getD (wY y0) W0) (fun x hadj => (hoj x y0 hadj).2) DA
  have hsumY := sum_sideY_le_sideYBoundTernary hdegA env stY st1 st2 hcostY hmono hwY hsameY S1 S2 hS21 hsame1 hsame2
    y0 (fun y => hy0 y (mem_univ _)) x0 (oj_cap.getD (wA x0) W0) (fun y hadj => (hoj x0 y hadj).1) DY
  have hDA_le : DA.card ≤ min 2 s := le_min (by omega) ((card_le_univ DA).trans (by simp))
  have hDY_le : DY.card ≤ big := (card_le_univ DY).trans (by simp)
  have hDY_eq : 2 - DA.card = DY.card := by omega
  unfold checkSwSplitTernaryLe at hchk
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (wA x0) (List.mem_range.mpr (by have := hwA x0; omega)))
    (wY y0) (List.mem_range.mpr (by have := hwY y0; omega))
  rw [if_pos ⟨hreqM, hopp0.1, hopp0.2⟩] at h1
  have h2 := List.all_eq_true.mp h1 DA.card (List.mem_range.mpr (by omega))
  rw [if_pos (by omega)] at h2
  have hMSA_mem : MSA ∈ (if SA.card = 0 then [0] else if SA.card = s then [wA x0] else List.range (wA x0 + 1)) := by
    by_cases h0 : SA.card = 0
    · rw [if_pos h0]; simp [MSA, card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases hu : SA.card = s
      · rw [if_pos hu]; simp only [List.mem_singleton]
        have hSAu : SA = univ := Finset.eq_univ_of_card SA (by simp; omega)
        have hSAne : SA.Nonempty := card_pos.mp (by omega)
        have hge : wA x0 ≤ MSA := by
          dsimp only [MSA]; rw [dif_pos hSAne]
          exact (Classical.choose_spec (exists_max_image SA wA hSAne)).2 x0 (hSAu ▸ mem_univ x0)
        omega
      · rw [if_neg hu]; exact List.mem_range.mpr (by omega)
  have hM1_mem : M1 ∈ (if S1.card = 0 then [0] else if S1.card = big then [wY y0] else List.range (wY y0 + 1)) := by
    by_cases h0 : S1.card = 0
    · rw [if_pos h0]; simp [M1, card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases hu : S1.card = big
      · rw [if_pos hu]; simp only [List.mem_singleton]
        have hS1u : S1 = univ := Finset.eq_univ_of_card S1 (by simp; omega)
        have hS1ne : S1.Nonempty := card_pos.mp (by omega)
        have hge : wY y0 ≤ M1 := by
          dsimp only [M1]; rw [dif_pos hS1ne]
          exact (Classical.choose_spec (exists_max_image S1 wY hS1ne)).2 y0 (hS1u ▸ mem_univ y0)
        omega
      · rw [if_neg hu]; exact List.mem_range.mpr (by omega)
  have hM2_mem : M2 ∈ (if S2.card = 0 then [0] else if S2.card = S1.card then [M1] else List.range (M1 + 1)) := by
    by_cases h0 : S2.card = 0
    · rw [if_pos h0]; simp [M2, card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases heq : S2.card = S1.card
      · rw [if_pos heq]; simp only [List.mem_singleton]
        have hS2eq : S2 = S1 := Finset.eq_of_subset_of_card_le hS21 (by omega)
        subst hS2eq; rfl
      · rw [if_neg heq]; exact List.mem_range.mpr (by omega)
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 MSA hMSA_mem) M1 hM1_mem) M2 hM2_mem
  have hcond : (!fullS || SA.card = 0 || S2.card = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0)) = true := by
    by_cases hnf : (!fullS || SA.card = 0 || S2.card = 0) = true
    · rw [hnf]; rfl
    · have hfull_t : fullS = true := by cases fullS <;> simp at hnf ⊢
      simp only [hfull_t, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnf
      have hSA_pos : 0 < SA.card := by omega
      have hS2_pos : 0 < S2.card := by omega
      have hSAne : SA.Nonempty := card_pos.mp hSA_pos
      have hS2ne : S2.Nonempty := card_pos.mp hS2_pos
      have hfull_oj : M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0 := by
        let xs0 := Classical.choose (exists_max_image SA wA hSAne)
        let ys2 := Classical.choose (exists_max_image S2 wY hS2ne)
        have hxs0 := (Classical.choose_spec (exists_max_image SA wA hSAne)).1
        have hys2 := (Classical.choose_spec (exists_max_image S2 wY hS2ne)).1
        have hadj := hfullS hfull_t xs0 hxs0 ys2 hys2
        simpa [MSA, M2, dif_pos hSAne, dif_pos hS2ne, xs0, ys2] using hoj xs0 ys2 hadj
      rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true hfull_oj)
  rw [if_pos hcond, decide_eq_true_eq, hDY_eq] at h3
  exact (Nat.add_le_add hsumA hsumY).trans h3
def zhMaxSGo (aS t b2 r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if zhCheckOk aS t b2 mid r then zhMaxSGo aS t b2 r fuel mid hi
      else zhMaxSGo aS t b2 r fuel lo (mid - 1)
def zhMaxS (aS t b2 s1 r : ℕ) : ℕ :=
  if zhCheckOk aS t b2 s1 r then s1
  else zhMaxSGo aS t b2 r 7 0 s1
def checkSBlockFast (s big aS t b1 b2 ep e_up delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 stY_base : List ℕ) (zh_tbls : List (List ℕ)) : Bool :=
  let n_eff := s + big - 2
  let rhs := n_eff * c_num
  let e_min := max (aS * t) (b2 * t)
  let e_max := min (aS * b2) e_up
  if e_max < e_min || D * (e_max + ep) ≤ n_eff * u_min then true
  else
    let fullS := (t == aS)
    let stA_u := if fullS && aS ≥ 2 then listMin stA_in (zh_tbls.getD (aS - 1) stA_in) else stA_in
    let k_q1 :=
      if fullS && b2 ≥ aS + 1 then aS
      else if aS ≥ 6 && t + 1 ≥ aS && b2 ≥ 2 * aS - 1 then aS - 1
      else 0
    let okInterval (lo_e hi_e kk : ℕ) : Bool :=
      if hi_e < lo_e || D * (hi_e + ep) ≤ n_eff * u_min then true
      else
        let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
        if checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) rhs then true
        else
          let s_hi := aS * b2 - lo_e
          if s_hi < b2 && b2 - s_hi ≥ 2 then
            let bf := b2 - s_hi
            let kf := min aS (bf - 1)
            let stf := listMin stY_base (zh_tbls.getD kf stY_base)
            let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
            checkSwDualTernaryLe s big aS b1 bf delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) rhs
          else false
    let go (r : ℕ) (cur_hi : ℕ) : ℕ × Bool :=
      if cur_hi < e_min || D * (cur_hi + ep) ≤ n_eff * u_min then (0, true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - e_min
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max e_min (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1, true)
          else (cur_hi, false)
        else (cur_hi, true)
    let (h1, ok0) := go 0 e_max
    if !ok0 then false
    else
      let (h2, ok1) := go 1 h1
      if !ok1 then false
      else
        let (h3, ok2) := go 2 h2
        if !ok2 then false
        else
          if okInterval e_min h3 k_q1 then true
          else
            let s_cut := b2 / 3
            if s_cut < b2 && aS * b2 ≥ s_cut then
              let lo_fd := max e_min (aS * b2 - s_cut)
              okInterval lo_fd h3 k_q1 && okInterval e_min (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
            else false
def checkCase1PairCell (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) (a1 b1 : ℕ) : Bool :=
  let ep1 := (t1 - 1) * (s + big - a1 - b1)
  let stA1 := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stA (st2cA a1 t1) else stA
  let stY1_2c := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stY (st2cY a1 t1) else stY
  let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with
    | some p => p.2.2
    | none => 0
  if t2 = 0 then
    checkSBlockFast s big a1 t1 b1 b1 ep1 (a1 * b1) delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA1 stY1_2c stY1_2c zh_tbls
  else if t2 ≤ t1 || a1 < t2 then false
  else
    let k1_q1 :=
      if t1 == a1 && b1 ≥ a1 + 1 then a1
      else if a1 ≥ 6 && t1 + 1 ≥ a1 && b1 ≥ 2 * a1 - 1 then a1 - 1
      else 0
    let stY1 := if k1_q1 ≥ 1 then listMin stY1_2c (zh_tbls.getD k1_q1 stY1_2c) else stY1_2c
    let ed2 := eDegen a1 b1 t2
    let emp2_ok := checkSBlockFast s big a1 t1 b1 b1 ep1 ed2 delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA1 stY1 stY1 zh_tbls
    emp2_ok &&
    (List.range (a1 + 1 - t2)).all fun ia2 =>
      let a2 := t2 + ia2
      (List.range (b1 + 1 - t2)).all fun ib2 =>
        let b2 := t2 + ib2
        let ep2 := ep1 + (t2 - 1) * (a1 + b1 - a2 - b2)
        let stA2 := if 2 * t2 ≥ a2 + 2 && t2 ≥ 2 then listMin stA1 (st2cA a2 t2) else stA1
        let stY2 := if 2 * t2 ≥ a2 + 2 && t2 ≥ 2 then listMin stY1 (st2cY a2 t2) else stY1
        checkSBlockFast s big a2 t2 b1 b2 ep2 (a2 * b2) delta W0 D c_num u_min req_max
          env1 B1 env2 B2 stA stY oa oj_cap stA2 stY1 stY2 zh_tbls
def checkCase1PairWit (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) : Bool :=
  let n_eff := s + big - 2
  let rhs := n_eff * c_num
  if D * (s * big) ≤ n_eff * u_min then true
  else if checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) rhs then true
  else if t1 < delta || s < t1 then false
  else
    let emp1_ok := (t1 == delta) ||
      (let ed1 := eDegen s big t1
       decide (D * ed1 ≤ n_eff * u_min) ||
       checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * ed1) rhs)
      if !emp1_ok then false
      else
        let aLo1 := if t1 = delta then s else t1
        let bLo1 := if t1 = delta then big else t1
        (List.range (s + 1 - aLo1)).all fun ia1 =>
          let a1 := aLo1 + ia1
          (List.range (big + 1 - bLo1)).all fun ib1 =>
            checkCase1PairCell s big delta W0 D c_num u_min req_max
              env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub a1 (bLo1 + ib1)
lemma checkCase1PairWit_of_cells (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (ht1 : ¬ (t1 < delta ∨ s < t1))
    (hemp : ((t1 == delta) ||
      (let ed1 := eDegen s big t1
       decide (D * ed1 ≤ (s + big - 2) * u_min) ||
       checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * ed1) ((s + big - 2) * c_num))) = true)
    (hcells : ∀ a1 b1, (if t1 = delta then s else t1) ≤ a1 → a1 ≤ s →
      (if t1 = delta then big else t1) ≤ b1 → b1 ≤ big →
      checkCase1PairCell s big delta W0 D c_num u_min req_max
        env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub a1 b1 = true) :
    checkCase1PairWit s big delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true := by
  unfold checkCase1PairWit
  dsimp only
  by_cases h1 : D * (s * big) ≤ (s + big - 2) * u_min
  · simp [h1]
  · rw [if_neg h1]
    by_cases h2 : checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) ((s + big - 2) * c_num) = true
    · simp [h2]
    · rw [if_neg h2]
      have h3 : ¬ ((t1 < delta || s < t1) = true) := by
        intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact ht1 h
      rw [if_neg h3]
      have h4 : ¬ ((!((t1 == delta) || (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
          checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num)))) = true) := by
        simp [hemp]
      rw [if_neg h4, List.all_eq_true]
      intro ia1 hia1
      rw [List.all_eq_true]
      intro ib1 hib1
      rw [List.mem_range] at hia1 hib1
      exact hcells _ _ (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega)
lemma listMin_getD_le (a b : List ℕ) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (listMin a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
  unfold listMin
  have hlt : i < min a.length b.length := lt_min ha hb
  have hlen : i < ((List.range (min a.length b.length)).map fun j => min (a.getD j 0) (b.getD j 0)).length := by
    simp [hlt]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]
lemma listMin_length (a b : List ℕ) : (listMin a b).length = min a.length b.length := by
  unfold listMin; simp
lemma extract_pair_sub {s big : ℕ} (H : SimpleGraph (Fin s ⊕ Fin big))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (SA : Finset (Fin s)) (SB : Finset (Fin big)) :
    ∃ (HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card))
      (eA : Fin SA.card ≃ {x : Fin s // x ∈ SA})
      (eB : Fin SB.card ≃ {y : Fin big // y ∈ SB}),
      (∀ u v, HS.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ (x : Fin SA.card) (y : Fin SB.card), HS.Adj (inl x) (inr y) ↔ H.Adj (inl (eA x).1) (inr (eB y).1)) ∧
      ((univ.filter fun p : Fin SA.card × Fin SB.card => HS.Adj (inl p.1) (inr p.2)).card =
        ((SA ×ˢ SB).filter fun p => H.Adj (inl p.1) (inr p.2)).card) ∧
      (∀ x : Fin SA.card, (univ.filter fun y : Fin SB.card => HS.Adj (inl x) (inr y)).card =
        (SB.filter fun y => H.Adj (inl (eA x).1) (inr y)).card) ∧
      (∀ y : Fin SB.card, (univ.filter fun x : Fin SA.card => HS.Adj (inl x) (inr y)).card =
        (SA.filter fun x => H.Adj (inl x) (inr (eB y).1)).card) ∧
      (∀ (x1 x2 : Fin SA.card) (P : HS.Walk (inl x1) (inl x2)), P.IsPath →
        ∃ Q : H.Walk (inl (eA x1).1) (inl (eA x2).1), Q.IsPath ∧ Q.length = P.length) ∧
      (∀ (y1 y2 : Fin SB.card) (P : HS.Walk (inr y1) (inr y2)), P.IsPath →
        ∃ Q : H.Walk (inr (eB y1).1) (inr (eB y2).1), Q.IsPath ∧ Q.length = P.length) := by
  let eA : Fin SA.card ≃ {x : Fin s // x ∈ SA} := SA.equivFin.symm
  let eB : Fin SB.card ≃ {y : Fin big // y ∈ SB} := SB.equivFin.symm
  let liftV : Fin SA.card ⊕ Fin SB.card → Fin s ⊕ Fin big := fun v => match v with
    | inl x => inl (eA x).1
    | inr y => inr (eB y).1
  have hlift_inj : Function.Injective liftV := by
    intro u v h; cases u <;> cases v <;> simp [liftV] at h
    · exact congrArg inl h
    · exact congrArg inr h
  let HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card) :=
    { Adj := fun u v => H.Adj (liftV u) (liftV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let hom : HS →g H := { toFun := liftV, map_rel' := fun h => h }
  refine ⟨HS, eA, eB, ?_, fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; have := hHb (liftV u) (liftV v) h; cases u <;> cases v <;> exact this
  · refine card_bij (fun p _ => ((eA p.1).1, (eB p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact ⟨⟨(eA p.1).2, (eB p.2).2⟩, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eB.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; rw [mem_filter, Finset.mem_product] at hq
      refine ⟨(eA.symm ⟨q.1, hq.1.1⟩, eB.symm ⟨q.2, hq.1.2⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · change H.Adj (inl (eA (eA.symm _)).1) (inr (eB (eB.symm _)).1)
        rw [eA.apply_symm_apply, eB.apply_symm_apply]; exact hq.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eB.apply_symm_apply _))
  · intro x
    refine card_bij (fun y _ => (eB y).1) ?_ ?_ ?_
    · intro y hy; rw [mem_filter] at hy ⊢; exact ⟨(eB y).2, hy.2⟩
    · intro y1 _ y2 _ h; exact eB.injective (Subtype.ext h)
    · intro y hy; rw [mem_filter] at hy
      refine ⟨eB.symm ⟨y, hy.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val (eB.apply_symm_apply _)⟩
      change H.Adj (inl (eA x).1) (inr (eB (eB.symm _)).1); rw [eB.apply_symm_apply]; exact hy.2
  · intro y
    refine card_bij (fun x _ => (eA x).1) ?_ ?_ ?_
    · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨(eA x).2, hx.2⟩
    · intro x1 _ x2 _ h; exact eA.injective (Subtype.ext h)
    · intro x hx; rw [mem_filter] at hx
      refine ⟨eA.symm ⟨x, hx.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val (eA.apply_symm_apply _)⟩
      change H.Adj (inl (eA (eA.symm _)).1) (inr (eB y).1); rw [eA.apply_symm_apply]; exact hx.2
  · intro x1 x2 P hP; exact ⟨P.map hom, hP.map hlift_inj, Walk.length_map hom P⟩
  · intro y1 y2 P hP; exact ⟨P.map hom, hP.map hlift_inj, Walk.length_map hom P⟩
lemma dual_kill {s big delta W0 D c_num req_max : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (inl x) (inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (e_up : ℕ) (he_le : bipEdgesIn H univ ≤ e_up)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H univ + (∑ x ∈ univ \ DA, cost1A x) + (∑ y ∈ univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H univ + (∑ x ∈ univ \ DA, cost2A x) + (∑ y ∈ univ \ DY, cost2Y y) + B2)
    (hkill : checkSwDualTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_in st1 st2 (D * e_up) ((s + big - 2) * c_num) = true) :
    False := by
  have heD : D * bipEdgesIn H univ ≤ D * e_up := Nat.mul_le_mul_left D he_le
  unfold checkSwDualTernaryLe at hkill
  by_cases hlt : (s + big - 2) * c_num < D * e_up
  · rw [if_pos hlt] at hkill; cases hkill
  · rw [if_neg hlt, Bool.or_eq_true] at hkill
    rcases hkill with h1 | h2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hs := sum_cost_le_of_checkSwSplitTernary hs_pos hbig_pos hdegA hdegB env1 stA stY oa oj_cap stA_in st1 st2 fullS
        hc1A hc1Y hmono1 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA hsame1 hsame2 hfullS DA DY hdrop2 h1.2
      omega
    · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
      have hs := sum_cost_le_of_checkSwSplitTernary hs_pos hbig_pos hdegA hdegB env2 stA stY oa oj_cap stA_in st1 st2 fullS
        hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA hsame1 hsame2 hfullS DA DY hdrop2 h2.2
      omega
lemma close_sblock_fast {s big t ep e_up delta W0 D c_num u_min req_max : ℕ}
    (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 stY_base : List ℕ) (zh_tbls : List (List ℕ))
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2_base : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ stY_base.getD (wY y1) 0)
    (hstAin_len : W0 < stA_in.length) (hstYb_len : W0 < stY_base.length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inl x1) (inl x2), P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (ht1 : 1 ≤ t)
    (ht_degA : ∀ x ∈ SA, t ≤ (S2.filter fun y => H.Adj (inl x) (inr y)).card)
    (ht_degB : ∀ y ∈ S2, t ≤ (SA.filter fun x => H.Adj (inl x) (inr y)).card)
    (he_bound : bipEdgesIn H univ ≤ ((SA ×ˢ S2).filter fun p => H.Adj (inl p.1) (inr p.2)).card + ep)
    (he_up : ((SA ×ˢ S2).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ e_up)
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H univ)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H univ + (∑ x ∈ univ \ DA, cost1A x) + (∑ y ∈ univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H univ + (∑ x ∈ univ \ DA, cost2A x) + (∑ y ∈ univ \ DY, cost2Y y) + B2)
    (hchk : checkSBlockFast s big SA.card t S1.card S2.card ep e_up delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA_in st1 stY_base zh_tbls = true) :
    False := by
  let aS := SA.card
  let b1 := S1.card
  let b2 := S2.card
  let eS := ((SA ×ˢ S2).filter fun p => H.Adj (inl p.1) (inr p.2)).card
  have haS_le_s : aS ≤ s := (card_le_univ SA).trans (by simp)
  have heS_geA : aS * t ≤ eS := by
    have h1 : eS = ∑ x ∈ SA, (S2.filter fun y => H.Adj (inl x) (inr y)).card := by
      dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product]
      refine sum_congr rfl fun x _ => (Finset.card_filter _ S2).symm
    rw [h1]; calc aS * t = ∑ _ ∈ SA, t := by simp [aS]
      _ ≤ ∑ x ∈ SA, (S2.filter fun y => H.Adj (inl x) (inr y)).card := sum_le_sum ht_degA
  have heS_geB : b2 * t ≤ eS := by
    have h1 : eS = ∑ y ∈ S2, (SA.filter fun x => H.Adj (inl x) (inr y)).card := by
      dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product_right]
      refine sum_congr rfl fun y _ => (Finset.card_filter _ SA).symm
    rw [h1]; calc b2 * t = ∑ _ ∈ S2, t := by simp [b2]
      _ ≤ ∑ y ∈ S2, (SA.filter fun x => H.Adj (inl x) (inr y)).card := sum_le_sum ht_degB
  have heS_le_ab : eS ≤ aS * b2 := by
    calc eS ≤ (SA ×ˢ S2).card := card_le_card (filter_subset _ _)
      _ = aS * b2 := Finset.card_product SA S2
  have he_min_le : max (aS * t) (b2 * t) ≤ eS := max_le heS_geA heS_geB
  have he_le_max : eS ≤ min (aS * b2) e_up := le_min heS_le_ab he_up
  have hfull_adj : (t == aS) = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (inl x) (inr y) := by
    intro hf x hx y hy
    have hteq : t = aS := beq_iff_eq.mp hf
    have hd := ht_degB y hy; rw [hteq] at hd
    have hsub := filter_subset (fun x => H.Adj (inl x) (inr y)) SA
    have heq : SA.filter (fun x => H.Adj (inl x) (inr y)) = SA :=
      Finset.eq_of_subset_of_card_le hsub hd
    have hx' : x ∈ SA.filter (fun x => H.Adj (inl x) (inr y)) := heq.symm ▸ hx
    exact (mem_filter.mp hx').2
  have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ), 1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := by
    intro kk fb hk1 hks
    have hlt := (hzh_tbl_len kk hk1 hks).2
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
  let fullS := (t == aS)
  let stA_u := if fullS && aS ≥ 2 then listMin stA_in (zh_tbls.getD (aS - 1) stA_in) else stA_in
  have hstAu_len : W0 < stA_u.length := by
    dsimp only [stA_u]; split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [listMin_length, hzh_getD (aS - 1) stA_in (by omega) (by omega)]
      exact lt_min hstAin_len (hzh_tbl_len (aS - 1) (by omega) (by omega)).1
    · exact hstAin_len
  have hsameSA_u : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_u.getD (wA x1) 0 := by
    intro x1 hx1 x2 hx2 hne; dsimp only [stA_u]; split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hcomp := hfull_adj hc.1
      have hteq : t = aS := beq_iff_eq.mp hc.1
      have hb2_ge : aS ≤ b2 := by
        have := ht_degA x1 hx1; have hle := card_le_card (filter_subset (fun y => H.Adj (inl x1) (inr y)) S2); omega
      rw [hzh_getD (aS - 1) stA_in (by omega) (by omega),
          listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
            (by have := hwA x1; have := (hzh_tbl_len (aS - 1) (by omega) (by omega)).1; omega)]
      refine le_min (hsameSA x1 hx1 x2 hx2 hne) (hzh_A (aS - 1) x1 x2 hne (by omega) (by omega) fun j hj1 hj2 => ?_)
      exact complete_bip_paths_left SA S2 hcomp hx1 hx2 hne hj1 (by omega) (by omega)
    · exact hsameSA x1 hx1 x2 hx2 hne
  let k_q1 :=
    if fullS && b2 ≥ aS + 1 then aS
    else if aS ≥ 6 && t + 1 ≥ aS && b2 ≥ 2 * aS - 1 then aS - 1
    else 0
  have hk_q1_le : k_q1 ≤ s := by dsimp only [k_q1]; split_ifs <;> omega
  have hk_q1_paths : k_q1 = 0 ∨ (1 ≤ k_q1 ∧ ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 →
      ∀ j, 1 ≤ j → j ≤ k_q1 → ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * j) := by
    dsimp only [k_q1]; split_ifs with hc1 hc2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
      by_cases ha0 : aS = 0
      · exact Or.inl ha0
      · right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
        exact complete_bip_paths_right SA S2 (hfull_adj hc1.1) hy1 hy2 hne hj1 hj2 (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
      obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
      let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
      have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
      obtain ⟨P, hPp, hPl⟩ := zipper_q1 HS hc2.1.1 (by omega)
        (fun x => by rw [hdegHS_A x]; have := ht_degA (eA x).1 (eA x).2; omega)
        (fun y => by rw [hdegHS_B y]; have := ht_degB (eB y).1 (eB y).2; omega)
        hne' hj1 hj2
      obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
      exact ⟨Q.copy (congrArg inr h1) (congrArg inr h2), by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
    · exact Or.inl rfl
  let okInterval (lo_e hi_e kk : ℕ) : Bool :=
    if hi_e < lo_e || D * (hi_e + ep) ≤ (s + big - 2) * u_min then true
    else
      let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
      if checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) ((s + big - 2) * c_num) then true
      else
        let s_hi := aS * b2 - lo_e
        if s_hi < b2 && b2 - s_hi ≥ 2 then
          let bf := b2 - s_hi
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          checkSwDualTernaryLe s big aS b1 bf delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) ((s + big - 2) * c_num)
        else false
  have hok_sound : ∀ lo_e hi_e kk : ℕ, lo_e ≤ eS → eS ≤ hi_e → kk ≤ s →
      (kk = 0 ∨ (1 ≤ kk ∧ ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 →
        ∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * j)) →
      okInterval lo_e hi_e kk = true → False := by
    intro lo_e hi_e kk hlo hhi hk_le hk_p hok
    dsimp only [okInterval] at hok
    by_cases htriv : (hi_e < lo_e || D * (hi_e + ep) ≤ (s + big - 2) * u_min) = true
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htriv
      rcases htriv with h1 | h2
      · omega
      · have hle : D * bipEdgesIn H univ ≤ D * (hi_e + ep) := Nat.mul_le_mul_left D (by omega)
        omega
    · rw [if_neg (by simp [htriv])] at hok
      let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
      have hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0 := by
        intro y1 hy1 y2 hy2 hne; dsimp only [st2]; split_ifs with hk1
        · rcases hk_p with h0 | ⟨_, hp⟩
          · omega
          · rw [hzh_getD kk stY_base hk1 hk_le,
                listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                  (by have := hwY y1; have := (hzh_tbl_len kk hk1 hk_le).1; omega)]
            exact le_min (hsame2_base y1 hy1 y2 hy2 hne) (hzh_Y kk y1 y2 hne hk1 hk_le (hp y1 hy1 y2 hy2 hne))
        · exact hsame2_base y1 hy1 y2 hy2 hne
      by_cases hsw : checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) ((s + big - 2) * c_num) = true
      · exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 fullS
          hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA_u hsame1 hsame2
          hfull_adj DA DY hdrop2 (hi_e + ep) (by omega) hrhs1 hrhs2 hsw
      · rw [if_neg hsw] at hok
        by_cases hfd : (aS * b2 - lo_e < b2 && b2 - (aS * b2 - lo_e) ≥ 2) = true
        · rw [if_pos hfd] at hok
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfd
          let B_full := S2.filter fun y => ∀ x ∈ SA, H.Adj (inl x) (inr y)
          have hBf_card : b2 - (aS * b2 - lo_e) ≤ B_full.card := by
            have hmiss_sum : (S2 \ B_full).card ≤ aS * b2 - eS := by
              have heq_e : eS + ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card = aS * b2 := by
                have h1 : eS = ∑ y ∈ S2, (SA.filter fun x => H.Adj (inl x) (inr y)).card := by
                  dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product_right]
                  refine sum_congr rfl fun y _ => (Finset.card_filter _ SA).symm
                rw [h1, ← sum_add_distrib]
                have h2 : ∀ y ∈ S2, (SA.filter fun x => H.Adj (inl x) (inr y)).card +
                    (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card = aS := fun y _ =>
                  Finset.card_filter_add_card_filter_not (s := SA) _
                rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
              have hle : (S2 \ B_full).card ≤ ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card := by
                calc (S2 \ B_full).card = ∑ _ ∈ S2 \ B_full, 1 := by simp
                  _ ≤ ∑ y ∈ S2 \ B_full, (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card := by
                        refine sum_le_sum fun y hy => ?_
                        rw [mem_sdiff, mem_filter] at hy
                        have hnot : ¬ ∀ x ∈ SA, H.Adj (inl x) (inr y) := fun hall => hy.2 ⟨hy.1, hall⟩
                        push_neg at hnot; obtain ⟨x, hx, hna⟩ := hnot
                        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hna⟩⟩
                  _ ≤ ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card :=
                        sum_le_sum_of_subset sdiff_subset
              omega
            have hcs := card_sdiff_of_subset (filter_subset _ S2 : B_full ⊆ S2)
            have hBf_le : B_full.card ≤ S2.card := card_le_card (filter_subset _ S2)
            dsimp only [b2, B_full] at hmiss_sum hcs hBf_le ⊢; omega
          obtain ⟨B_sub, hBsub_f, hBsub_c⟩ := Finset.exists_subset_card_eq hBf_card
          have hBsub_S2 : B_sub ⊆ S2 := hBsub_f.trans (filter_subset _ S2)
          have hBsub_S1 : B_sub ⊆ S1 := hBsub_S2.trans hS21
          have hcomp_f : ∀ x ∈ SA, ∀ y ∈ B_sub, H.Adj (inl x) (inr y) := fun x hx y hy =>
            (mem_filter.mp (hBsub_f hy)).2 x hx
          let bf := b2 - (aS * b2 - lo_e)
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          have hsame_Bsub : ∀ y1 ∈ B_sub, ∀ y2 ∈ B_sub, y1 ≠ y2 → wY y2 ≤ stf.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stf]
            by_cases ha0 : aS = 0
            · have hkf0 : kf = 0 := by dsimp only [kf]; omega
              exfalso
              obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < B_sub.card)
              have h1 := ht_degB y0 (hBsub_S2 hy0)
              have h2 : (SA.filter fun x => H.Adj (inl x) (inr y0)).card ≤ aS := card_le_card (filter_subset _ _)
              have hS_e : aS * b2 = 0 := by rw [ha0, zero_mul]
              omega
            · have hkf1 : 1 ≤ kf := by dsimp only [kf, bf]; omega
              have hkf_le : kf ≤ s := by dsimp only [kf]; omega
              rw [hzh_getD kf stY_base hkf1 hkf_le,
                  listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hzh_tbl_len kf hkf1 hkf_le).1; omega)]
              refine le_min (hsame2_base y1 (hBsub_S2 hy1) y2 (hBsub_S2 hy2) hne)
                (hzh_Y kf y1 y2 hne hkf1 hkf_le fun j hj1 hj2 => ?_)
              exact complete_bip_paths_right SA B_sub hcomp_f hy1 hy2 hne hj1 (by dsimp only [kf] at hj2; omega) (by dsimp only [kf, bf] at hj2; omega)
          have hsame_SAf : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stAf.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stAf]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [hzh_getD (aS - 1) stA_u (by omega) (by omega),
                  listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hzh_tbl_len (aS - 1) (by omega) (by omega)).1; omega)]
              refine le_min (hsameSA_u x1 hx1 x2 hx2 hne) (hzh_A (aS - 1) x1 x2 hne (by omega) (by omega) fun j hj1 hj2 => ?_)
              exact complete_bip_paths_left SA B_sub hcomp_f hx1 hx2 hne hj1 hj2 (by omega)
            · exact hsameSA_u x1 hx1 x2 hx2 hne
          have hok' : checkSwDualTernaryLe s big SA.card S1.card B_sub.card delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) ((s + big - 2) * c_num) = true := by
            rw [hBsub_c]; exact hok
          exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf true
            hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 B_sub hBsub_S1 hsame_SAf hsame1 hsame_Bsub
            (fun _ => hcomp_f) DA DY hdrop2 (hi_e + ep) (by omega) hrhs1 hrhs2 hok'
        · rw [if_neg (by simp [hfd])] at hok; cases hok
  unfold checkSBlockFast at hchk
  change (if min (aS * b2) e_up < max (aS * t) (b2 * t) || D * (min (aS * b2) e_up + ep) ≤ (s + big - 2) * u_min then true else _) = true at hchk
  by_cases htriv0 : (min (aS * b2) e_up < max (aS * t) (b2 * t) || D * (min (aS * b2) e_up + ep) ≤ (s + big - 2) * u_min) = true
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htriv0
    rcases htriv0 with h1 | h2
    · omega
    · have hle : D * bipEdgesIn H univ ≤ D * (min (aS * b2) e_up + ep) := Nat.mul_le_mul_left D (by omega)
      omega
  · rw [if_neg htriv0] at hchk
    let go (r : ℕ) (cur_hi : ℕ) : ℕ × Bool :=
      if cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min then (0, true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - max (aS * t) (b2 * t)
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1, true)
          else (cur_hi, false)
        else (cur_hi, true)
    have hgo_sound : ∀ r cur_hi : ℕ, eS ≤ cur_hi → (go r cur_hi).2 = true → eS ≤ (go r cur_hi).1 := by
      intro r cur_hi hhi hok_g
      dsimp only [go] at hok_g ⊢
      by_cases ht1 : (cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min) = true
      · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht1
        rcases ht1 with h1 | h2
        · omega
        · exfalso; have hle : D * bipEdgesIn H univ ≤ D * (cur_hi + ep) := Nat.mul_le_mul_left D (by omega); omega
      · rw [if_neg ht1] at hok_g ⊢
        by_cases hkq : aS - r ≤ k_q1
        · rw [if_pos hkq]; exact hhi
        · rw [if_neg hkq] at hok_g ⊢
          let s1 := aS * b2 - max (aS * t) (b2 * t)
          let S_max := zhMaxS aS t b2 s1 r
          by_cases hzh : (b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r) = true
          · rw [if_pos hzh] at hok_g ⊢
            let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
            by_cases hlt : cur_hi < lo_e
            · rw [if_pos hlt]; exact hhi
            · rw [if_neg hlt] at hok_g ⊢
              by_cases hoki : okInterval lo_e cur_hi (aS - r) = true
              · rw [if_pos hoki]; dsimp only
                by_cases hge_lo : lo_e ≤ eS
                · exfalso
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hzh
                  refine hok_sound lo_e cur_hi (aS - r) hge_lo hhi (by omega) ?_ hoki
                  right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
                  obtain ⟨HS, eA, eB, hHSb, _, hHSe, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
                  let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
                  have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                  have hS_bound : aS * b2 ≤ (univ.filter fun p : Fin aS × Fin b2 => HS.Adj (inl p.1) (inr p.2)).card + S_max := by
                    rw [hHSe]; change aS * b2 ≤ eS + S_max; omega
                  obtain ⟨P, hPp, hPl⟩ := htz.2.2 aS b2 t S_max r hzh.2 HS hHSb
                    (fun x => by rw [hdegHS_A x]; exact ht_degA (eA x).1 (eA x).2)
                    (fun y => by rw [hdegHS_B y]; exact ht_degB (eB y).1 (eB y).2)
                    hS_bound y1' y2' hne' j hj1 hj2
                  obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                  have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
                  have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
                  exact ⟨Q.copy (congrArg inr h1) (congrArg inr h2), by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
                · dsimp only [lo_e, S_max, s1] at hge_lo ⊢; split_ifs <;> omega
              · rw [if_neg hoki] at hok_g; cases hok_g
          · rw [if_neg hzh]; exact hhi
    change (let p1 := go 0 (min (aS * b2) e_up); if !p1.2 then false else
            let p2 := go 1 p1.1; if !p2.2 then false else
            let p3 := go 2 p2.1; if !p3.2 then false else
            if okInterval (max (aS * t) (b2 * t)) p3.1 k_q1 then true
            else let s_cut := b2 / 3;
              if s_cut < b2 && aS * b2 ≥ s_cut then
                let lo_fd := max (max (aS * t) (b2 * t)) (aS * b2 - s_cut)
                okInterval lo_fd p3.1 k_q1 && okInterval (max (aS * t) (b2 * t)) (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
              else false) = true at hchk
    dsimp only at hchk
    have hok0 : (go 0 (min (aS * b2) e_up)).2 = true := by cases h : (go 0 (min (aS * b2) e_up)).2 <;> simp [h] at hchk ⊢
    have he1 : eS ≤ (go 0 (min (aS * b2) e_up)).1 := hgo_sound 0 _ he_le_max hok0
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok1 : (go 1 (go 0 (min (aS * b2) e_up)).1).2 = true := by cases h : (go 1 _).2 <;> simp [h] at hchk ⊢
    have he2 : eS ≤ (go 1 (go 0 (min (aS * b2) e_up)).1).1 := hgo_sound 1 _ he1 hok1
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok2 : (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).2 = true := by cases h : (go 2 _).2 <;> simp [h] at hchk ⊢
    have he3 : eS ≤ (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1 := hgo_sound 2 _ he2 hok2
    simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    let h3 := (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1
    by_cases hrem : okInterval (max (aS * t) (b2 * t)) h3 k_q1 = true
    · exact hok_sound _ h3 k_q1 he_min_le he3 hk_q1_le hk_q1_paths hrem
    · rw [if_neg hrem] at hchk
      by_cases hcut : (b2 / 3 < b2 && aS * b2 ≥ b2 / 3) = true
      · rw [if_pos hcut, Bool.and_eq_true] at hchk
        let lo_fd := max (max (aS * t) (b2 * t)) (aS * b2 - b2 / 3)
        by_cases hge_fd : lo_fd ≤ eS
        · exact hok_sound lo_fd h3 k_q1 hge_fd he3 hk_q1_le hk_q1_paths hchk.1
        · exact hok_sound _ (if lo_fd = 0 then 0 else lo_fd - 1) k_q1 he_min_le (by split_ifs <;> omega) hk_q1_le hk_q1_paths hchk.2
      · rw [if_neg (by simp [hcut])] at hchk; cases hchk
lemma close_case1_pair_wit {s big delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hdel2 : 2 ≤ delta) (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inl x1) (inl x2), P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (hst2c_A : ∀ (a0 t0 : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 - 1 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (inl x1) (inl x2), P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wA x2 ≤ (st2cA a0 t0).getD (wA x1) 0)
    (hst2c_Y : ∀ (a0 t0 : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wY y2 ≤ (st2cY a0 t0).getD (wY y1) 0)
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H univ)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H univ + (∑ x ∈ univ \ DA, cost1A x) + (∑ y ∈ univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H univ + (∑ x ∈ univ \ DA, cost2A x) + (∑ y ∈ univ \ DY, cost2Y y) + B2)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  have heH_le_sb : bipEdgesIn H univ ≤ s * big := by
    rw [bipEdgesIn_univ_eq]
    calc (univ.filter fun p : Fin s × Fin big => H.Adj (inl p.1) (inr p.2)).card
        ≤ (univ : Finset (Fin s × Fin big)).card := card_le_univ _
      _ = s * big := by simp
  have h2c_upgrade : ∀ (SA : Finset (Fin s)) (SB : Finset (Fin big)) (t0 : ℕ),
      2 ≤ t0 → t0 ≤ SA.card → t0 ≤ SB.card → SA.card + 2 ≤ 2 * t0 →
      (∀ x ∈ SA, t0 ≤ (SB.filter fun y => H.Adj (inl x) (inr y)).card) →
      (∀ y ∈ SB, t0 ≤ (SA.filter fun x => H.Adj (inl x) (inr y)).card) →
      (∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ (st2cA SA.card t0).getD (wA x1) 0) ∧
      (∀ y1 ∈ SB, ∀ y2 ∈ SB, y1 ≠ y2 → wY y2 ≤ (st2cY SA.card t0).getD (wY y1) 0) := by
    intro SA SB t0 ht2 hta htb h2t hdA hdB
    have haS_le : SA.card ≤ s := (card_le_univ SA).trans (by simp)
    obtain ⟨HS, eA, eB, hHSb, _, _, hdegHS_A, hdegHS_B, hliftA, hliftB⟩ := extract_pair_sub H hHb SA SB
    have hHS2c := two_conn_of_deg_gt_half HS ht2 htb h2t
      (fun x => by rw [hdegHS_A x]; exact hdA (eA x).1 (eA x).2)
      (fun y => by rw [hdegHS_B y]; exact hdB (eB y).1 (eB y).2)
    have hHSdeg : ∀ v : Fin SA.card ⊕ Fin SB.card, t0 ≤ (univ.filter fun w => HS.Adj v w).card := by
      intro v; cases v with
      | inl x =>
        have heq : (univ.filter fun w => HS.Adj (inl x) w).card =
            (univ.filter fun y : Fin SB.card => HS.Adj (inl x) (inr y)).card := by
          refine card_bij (fun w _ => match w with | inr y => y | inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [mem_filter] at hw ⊢; cases w with
            | inl _ => exfalso; rcases hHSb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y => exact ⟨mem_univ _, hw.2⟩
          · intro w1 h1 w2 h2 h; rw [mem_filter] at h1 h2; cases w1 with
            | inl _ => exfalso; rcases hHSb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y1 => cases w2 with
              | inl _ => exfalso; rcases hHSb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
              | inr y2 => exact congrArg inr h
          · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨mem_univ _, hy.2⟩, rfl⟩
        rw [heq, hdegHS_A x]; exact hdA (eA x).1 (eA x).2
      | inr y =>
        have heq : (univ.filter fun w => HS.Adj (inr y) w).card =
            (univ.filter fun x : Fin SA.card => HS.Adj (inl x) (inr y)).card := by
          refine card_bij (fun w _ => match w with | inl x => x | inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [mem_filter] at hw ⊢; cases w with
            | inr _ => exfalso; rcases hHSb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x => exact ⟨mem_univ _, hw.2.symm⟩
          · intro w1 h1 w2 h2 h; rw [mem_filter] at h1 h2; cases w1 with
            | inr _ => exfalso; rcases hHSb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x1 => cases w2 with
              | inr _ => exfalso; rcases hHSb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
              | inl x2 => exact congrArg inl h
          · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨mem_univ _, hx.2.symm⟩, rfl⟩
        rw [heq, hdegHS_B y]; exact hdB (eB y).1 (eB y).2
    constructor
    · intro x1 hx1 x2 hx2 hne
      let x1' := eA.symm ⟨x1, hx1⟩; let x2' := eA.symm ⟨x2, hx2⟩
      have hne' : (inl x1' : Fin SA.card ⊕ Fin SB.card) ≠ inl x2' := fun h =>
        hne (congrArg Subtype.val (eA.symm.injective (Sum.inl.inj h)))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (inl x1') (inl x2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card - 1 := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).1 rfl rfl; omega
      refine hst2c_A SA.card t0 x1 x2 hne hta haS_le ht2 h2t ⟨ℓ / 2, by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftA x1' x2' P hPp
      have h1 : (eA x1').1 = x1 := congrArg Subtype.val (eA.apply_symm_apply ⟨x1, hx1⟩)
      have h2 : (eA x2').1 = x2 := congrArg Subtype.val (eA.apply_symm_apply ⟨x2, hx2⟩)
      exact ⟨Q.copy (congrArg inl h1) (congrArg inl h2), by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
    · intro y1 hy1 y2 hy2 hne
      let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
      have hne' : (inr y1' : Fin SA.card ⊕ Fin SB.card) ≠ inr y2' := fun h =>
        hne (congrArg Subtype.val (eB.symm.injective (Sum.inr.inj h)))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (inr y1') (inr y2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).2.1 rfl rfl; omega
      refine hst2c_Y SA.card t0 y1 y2 hne hta haS_le ht2 h2t ⟨ℓ / 2, by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftB y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
      exact ⟨Q.copy (congrArg inr h1) (congrArg inr h2), by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
  unfold checkCase1PairWit checkCase1PairCell at hchk
  by_cases htriv1 : D * (s * big) ≤ (s + big - 2) * u_min
  · have hle : D * bipEdgesIn H univ ≤ D * (s * big) := Nat.mul_le_mul_left D heH_le_sb; omega
  · rw [if_neg htriv1] at hchk
    by_cases hdir : checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) ((s + big - 2) * c_num) = true
    · exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA stY stY false
        hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj ∅ ∅ ∅ (Finset.Subset.refl ∅)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
        DA DY hdrop2 (s * big) heH_le_sb hrhs1 hrhs2 hdir
    · rw [if_neg hdir] at hchk
      by_cases ht1_bad : (t1 < delta || s < t1) = true
      · rw [if_pos ht1_bad] at hchk; cases hchk
      · rw [if_neg ht1_bad] at hchk
        have ht1_lo : delta ≤ t1 := by simp [Bool.or_eq_true] at ht1_bad; omega
        have ht1_hi : t1 ≤ s := by simp [Bool.or_eq_true] at ht1_bad; omega
        have hex_L1 : (t1 ≠ delta ∧ bipEdgesIn H univ ≤ eDegen s big t1) ∨
            ∃ (SA1 : Finset (Fin s)) (SB1 : Finset (Fin big)),
              (t1 = delta → SA1.card = s ∧ SB1.card = big) ∧
              t1 ≤ SA1.card ∧ t1 ≤ SB1.card ∧
              (∀ x ∈ SA1, t1 ≤ (SB1.filter fun y => H.Adj (inl x) (inr y)).card) ∧
              (∀ y ∈ SB1, t1 ≤ (SA1.filter fun x => H.Adj (inl x) (inr y)).card) ∧
              bipEdgesIn H univ ≤ ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card +
                (t1 - 1) * (s + big - SA1.card - SB1.card) := by
          by_cases hteq : t1 = delta
          · subst hteq; right
            refine ⟨univ, univ, fun _ => by simp, ?_, ?_, ?_, ?_, ?_⟩
            · have := hdegB ⟨0, hbig_pos⟩; have hle : (univ.filter fun x : Fin s => H.Adj (inl x) (inr ⟨0, hbig_pos⟩)).card ≤ s := (card_le_univ _).trans (by simp); simp; omega
            · have := hdegA ⟨0, hs_pos⟩; have hle : (univ.filter fun y : Fin big => H.Adj (inl ⟨0, hs_pos⟩) (inr y)).card ≤ big := (card_le_univ _).trans (by simp); simp; omega
            · intro x _; exact hdegA x
            · intro y _; exact hdegB y
            · rw [bipEdgesIn_univ_eq]; simp [univ_product_univ]
          · obtain ⟨S, hSdeg, hSne, hS0⟩ := peel_degen_bip H hHb t1 (by omega)
            by_cases hSe : S = ∅
            · exact Or.inl ⟨hteq, hS0 hSe⟩
            · right
              have hSpos : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
              let SA1 := univ.filter fun x : Fin s => inl x ∈ S
              let SB1 := univ.filter fun y : Fin big => inr y ∈ S
              have hScard : S.card = SA1.card + SB1.card := by
                have h1 := (extract_bip_sub H hHb S)
                obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := h1; exact hc
              have hSe_eq : bipEdgesIn H S = ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card := by
                unfold bipEdgesIn; congr 1; ext ⟨x, y⟩; simp [SA1, SB1, and_assoc]
              have hdA1 : ∀ x ∈ SA1, t1 ≤ (SB1.filter fun y => H.Adj (inl x) (inr y)).card := by
                intro x hx; have hxS : inl x ∈ S := (mem_filter.mp hx).2
                have hd := hSdeg (inl x) hxS
                have heq : (S.filter (H.Adj (inl x))).card = (SB1.filter fun y => H.Adj (inl x) (inr y)).card := by
                  refine card_bij (fun z _ => match z with | inr y => y | inl _ => ⟨0, hbig_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                    | inl _ => exfalso; rcases hHb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y => exact ⟨mem_filter.mpr ⟨mem_univ _, hz.1⟩, hz.2⟩
                  · intro z1 h1 z2 h2 h; rw [mem_filter] at h1 h2; cases z1 with
                    | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y1 => cases z2 with
                      | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr y2 => exact congrArg inr h
                  · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨(mem_filter.mp hy.1).2, hy.2⟩, rfl⟩
                omega
              have hdB1 : ∀ y ∈ SB1, t1 ≤ (SA1.filter fun x => H.Adj (inl x) (inr y)).card := by
                intro y hy; have hyS : inr y ∈ S := (mem_filter.mp hy).2
                have hd := hSdeg (inr y) hyS
                have heq : (S.filter (H.Adj (inr y))).card = (SA1.filter fun x => H.Adj (inl x) (inr y)).card := by
                  refine card_bij (fun z _ => match z with | inl x => x | inr _ => ⟨0, hs_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                    | inr _ => exfalso; rcases hHb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x => exact ⟨mem_filter.mpr ⟨mem_univ _, hz.1⟩, hz.2.symm⟩
                  · intro z1 h1 z2 h2 h; rw [mem_filter] at h1 h2; cases z1 with
                    | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x1 => cases z2 with
                      | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl x2 => exact congrArg inl h
                  · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨(mem_filter.mp hx.1).2, hx.2.symm⟩, rfl⟩
                omega
              have hA1_ge : t1 ≤ SA1.card ∧ t1 ≤ SB1.card := by
                obtain ⟨v0, hv0⟩ := hSpos
                cases v0 with
                | inl x0 =>
                  have hx0 : x0 ∈ SA1 := mem_filter.mpr ⟨mem_univ _, hv0⟩
                  have hB : t1 ≤ SB1.card := (hdA1 x0 hx0).trans (card_le_card (filter_subset _ _))
                  obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < SB1.card)
                  exact ⟨(hdB1 y0 hy0).trans (card_le_card (filter_subset _ _)), hB⟩
                | inr y0 =>
                  have hy0 : y0 ∈ SB1 := mem_filter.mpr ⟨mem_univ _, hv0⟩
                  have hA : t1 ≤ SA1.card := (hdB1 y0 hy0).trans (card_le_card (filter_subset _ _))
                  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < SA1.card)
                  exact ⟨hA, (hdA1 x0 hx0).trans (card_le_card (filter_subset _ _))⟩
              have he1 := hSne hSpos; rw [hSe_eq, hScard, Nat.sub_add_eq] at he1
              exact ⟨SA1, SB1, fun h => False.elim (hteq h), hA1_ge.1, hA1_ge.2, hdA1, hdB1, he1⟩
        let emp1_ok := (t1 == delta) ||
          (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
           checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num))
        have hemp1 : emp1_ok = true := by cases h : emp1_ok <;> simp [emp1_ok, h] at hchk ⊢
        rcases hex_L1 with ⟨htne, hed1⟩ | ⟨SA1, SB1, hfull_sz, hA1_ge, hB1_ge, hdA1, hdB1, he1_bnd⟩
        · dsimp only [emp1_ok] at hemp1
          have hbf : (t1 == delta) = false := beq_false_of_ne htne
          rw [hbf, Bool.false_or, Bool.or_eq_true] at hemp1
          rcases hemp1 with hu | hsw
          · rw [decide_eq_true_eq] at hu
            have hle : D * bipEdgesIn H univ ≤ D * eDegen s big t1 := Nat.mul_le_mul_left D hed1; omega
          · exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA stY stY false
              hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj ∅ ∅ ∅ (Finset.Subset.refl ∅)
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
              DA DY hdrop2 (eDegen s big t1) hed1 hrhs1 hrhs2 hsw
        · dsimp only [emp1_ok] at hemp1
          simp only [hemp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          let a1 := SA1.card; let b1 := SB1.card
          have ha1_le : a1 ≤ s := (card_le_univ SA1).trans (by simp)
          have hb1_le : b1 ≤ big := (card_le_univ SB1).trans (by simp)
          let aLo1 := if t1 = delta then s else t1
          let bLo1 := if t1 = delta then big else t1
          have haLo1 : aLo1 ≤ a1 := by
            dsimp only [aLo1]; split_ifs with h
            · exact (hfull_sz h).1.ge
            · exact hA1_ge
          have hbLo1 : bLo1 ≤ b1 := by
            dsimp only [bLo1]; split_ifs with h
            · exact (hfull_sz h).2.ge
            · exact hB1_ge
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (a1 - aLo1) (List.mem_range.mpr (by omega)))
            (b1 - bLo1) (List.mem_range.mpr (by omega))
          have ha1e : aLo1 + (a1 - aLo1) = a1 := by omega
          have hb1e : bLo1 + (b1 - bLo1) = b1 := by omega
          dsimp only [aLo1, bLo1] at ha1e hb1e h1
          simp only [ha1e, hb1e] at h1
          let ep1 := (t1 - 1) * (s + big - a1 - b1)
          let stA1 := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stA (st2cA a1 t1) else stA
          let stY1_2c := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stY (st2cY a1 t1) else stY
          have hstA1_len : W0 < stA1.length := by
            dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_length]; exact lt_min hstA_len (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1
            · exact hstA_len
          have hstY1_2c_len : W0 < stY1_2c.length := by
            dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_length]; exact lt_min hstY_len (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2
            · exact hstY_len
          have hsameA1 : ∀ x1 ∈ SA1, ∀ x2 ∈ SA1, x1 ≠ x2 → wA x2 ≤ stA1.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1; omega)]
              exact le_min (hsameA x1 x2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).1 x1 hx1 x2 hx2 hne)
            · exact hsameA x1 x2 hne
          have hsameY1_2c : ∀ y1 ∈ SB1, ∀ y2 ∈ SB1, y1 ≠ y2 → wY y2 ≤ stY1_2c.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2; omega)]
              exact le_min (hsameY y1 y2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).2 y1 hy1 y2 hy2 hne)
            · exact hsameY y1 y2 hne
          let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with | some p => p.2.2 | none => 0
          by_cases ht2_0 : t2 = 0
          · rw [if_pos ht2_0] at h1
            have he1_up : ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ a1 * b1 :=
              (card_le_card (filter_subset _ _)).trans_eq (Finset.card_product SA1 SB1)
            exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
              stA1 stY1_2c stY1_2c zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
              SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1_2c hsameY1_2c hstA1_len hstY1_2c_len hzh_tbl_len hzh_A hzh_Y
              (by omega) hdA1 hdB1 he1_bnd he1_up DA DY hdrop2 humin_lt hrhs1 hrhs2 h1
          · rw [if_neg ht2_0] at h1
            by_cases ht2_bad : (t2 ≤ t1 || a1 < t2) = true
            · rw [if_pos ht2_bad] at h1; cases h1
            · rw [if_neg ht2_bad] at h1
              have ht2_gt : t1 < t2 := by simp [Bool.or_eq_true] at ht2_bad; omega
              have ht2_le : t2 ≤ a1 := by simp [Bool.or_eq_true] at ht2_bad; omega
              let k1_q1 :=
                if (t1 == a1) && b1 ≥ a1 + 1 then a1
                else if a1 ≥ 6 && t1 + 1 ≥ a1 && b1 ≥ 2 * a1 - 1 then a1 - 1
                else 0
              let stY1 := if k1_q1 ≥ 1 then listMin stY1_2c (zh_tbls.getD k1_q1 stY1_2c) else stY1_2c
              have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ), 1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := fun kk fb h1' h2' => by
                have hlt := (hzh_tbl_len kk h1' h2').2; rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
              have hstY1_len : W0 < stY1.length := by
                dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [listMin_length, hzh_getD k1_q1 stY1_2c hk hkle]
                  exact lt_min hstY1_2c_len (hzh_tbl_len k1_q1 hk hkle).1
                · exact hstY1_2c_len
              have hsameY1 : ∀ y1 ∈ SB1, ∀ y2 ∈ SB1, y1 ≠ y2 → wY y2 ≤ stY1.getD (wY y1) 0 := by
                intro y1 hy1 y2 hy2 hne; dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [hzh_getD k1_q1 stY1_2c hk hkle,
                      listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                        (by have := hwY y1; have := (hzh_tbl_len k1_q1 hk hkle).1; omega)]
                  refine le_min (hsameY1_2c y1 hy1 y2 hy2 hne) (hzh_Y k1_q1 y1 y2 hne hk hkle fun j hj1 hj2 => ?_)
                  dsimp only [k1_q1] at hk hj2; split_ifs at hk hj2 with hc1 hc2
                  · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
                    have hcomp : ∀ x ∈ SA1, ∀ y ∈ SB1, H.Adj (inl x) (inr y) := fun x hx y hy => by
                      have hteq : t1 = a1 := beq_iff_eq.mp hc1.1
                      have hd := hdB1 y hy; rw [hteq] at hd
                      have heq := Finset.eq_of_subset_of_card_le (filter_subset _ SA1) hd
                      have hx' : x ∈ SA1.filter (fun x => H.Adj (inl x) (inr y)) := heq.symm ▸ hx
                      exact (mem_filter.mp hx').2
                    exact complete_bip_paths_right SA1 SB1 hcomp hy1 hy2 hne hj1 hj2 (by omega)
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                    obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA1 SB1
                    let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
                    have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                    obtain ⟨P, hPp, hPl⟩ := zipper_q1 HS hc2.1.1 (by omega)
                      (fun x => by rw [hdegHS_A x]; have := hdA1 (eA x).1 (eA x).2; omega)
                      (fun y => by rw [hdegHS_B y]; have := hdB1 (eB y).1 (eB y).2; omega)
                      hne' hj1 hj2
                    obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                    have ha' : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
                    have hb' : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
                    exact ⟨Q.copy (congrArg inr ha') (congrArg inr hb'), by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
                  · omega
                · exact hsameY1_2c y1 hy1 y2 hy2 hne
              rw [Bool.and_eq_true] at h1
              rcases h1 with ⟨hemp2_chk, hall2⟩
              obtain ⟨HS1, eA1, eB1, hHS1b, hHS1adj, hHS1e, _, _, _, _⟩ := extract_pair_sub H hHb SA1 SB1
              obtain ⟨S2_raw, hS2deg, hS2ne, hS20⟩ := peel_degen_bip HS1 hHS1b t2 (by omega)
              by_cases hS2e : S2_raw = ∅
              · have hed2 : ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ eDegen a1 b1 t2 := by
                  rw [← hHS1e, ← bipEdgesIn_univ_eq]; exact hS20 hS2e
                exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA1 stY1 stY1 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1 hsameY1 hstA1_len hstY1_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA1 hdB1 he1_bnd hed2 DA DY hdrop2 humin_lt hrhs1 hrhs2 hemp2_chk
              · have hS2pos : S2_raw.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2e
                let SA2_raw := univ.filter fun x : Fin a1 => inl x ∈ S2_raw
                let SB2_raw := univ.filter fun y : Fin b1 => inr y ∈ S2_raw
                let SA2 : Finset (Fin s) := SA2_raw.image fun x => (eA1 x).1
                let SB2 : Finset (Fin big) := SB2_raw.image fun y => (eB1 y).1
                have hSA2_sub : SA2 ⊆ SA1 := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact (eA1 u).2
                have hSB2_sub : SB2 ⊆ SB1 := fun y hy => by obtain ⟨v, _, rfl⟩ := mem_image.mp hy; exact (eB1 v).2
                have hSA2_c : SA2.card = SA2_raw.card := card_image_of_injective _ (fun u1 u2 h => eA1.injective (Subtype.ext h))
                have hSB2_c : SB2.card = SB2_raw.card := card_image_of_injective _ (fun v1 v2 h => eB1.injective (Subtype.ext h))
                have hS2_card : S2_raw.card = SA2.card + SB2.card := by
                  obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := extract_bip_sub HS1 hHS1b S2_raw
                  rw [hSA2_c, hSB2_c]; exact hc
                have hdA2 : ∀ x ∈ SA2, t2 ≤ (SB2.filter fun y => H.Adj (inl x) (inr y)).card := by
                  intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
                  have huS : inl u ∈ S2_raw := (mem_filter.mp hu).2
                  have hd := hS2deg (inl u) huS
                  have heq : (S2_raw.filter (HS1.Adj (inl u))).card = (SB2.filter fun y => H.Adj (inl (eA1 u).1) (inr y)).card := by
                    refine card_bij (fun z _ => match z with | inr v => (eB1 v).1 | inl _ => ⟨0, hbig_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                      | inl _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v => exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz.1⟩), (hHS1adj u v).mp hz.2⟩
                    · intro z1 h1' z2 h2' h; rw [mem_filter] at h1' h2'; cases z1 with
                      | inl _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v1 => cases z2 with
                        | inl _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                        | inr v2 => exact congrArg inr (eB1.injective (Subtype.ext h))
                    · intro y hy; rw [mem_filter] at hy; obtain ⟨v, hv, rfl⟩ := mem_image.mp hy.1
                      exact ⟨inr v, mem_filter.mpr ⟨(mem_filter.mp hv).2, (hHS1adj u v).mpr hy.2⟩, rfl⟩
                  omega
                have hdB2 : ∀ y ∈ SB2, t2 ≤ (SA2.filter fun x => H.Adj (inl x) (inr y)).card := by
                  intro y hy; obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
                  have hvS : inr v ∈ S2_raw := (mem_filter.mp hv).2
                  have hd := hS2deg (inr v) hvS
                  have heq : (S2_raw.filter (HS1.Adj (inr v))).card = (SA2.filter fun x => H.Adj (inl x) (inr (eB1 v).1)).card := by
                    refine card_bij (fun z _ => match z with | inl u => (eA1 u).1 | inr _ => ⟨0, hs_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                      | inr _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u => exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz.1⟩), (hHS1adj u v).mp hz.2.symm⟩
                    · intro z1 h1' z2 h2' h; rw [mem_filter] at h1' h2'; cases z1 with
                      | inr _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u1 => cases z2 with
                        | inr _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                        | inl u2 => exact congrArg inl (eA1.injective (Subtype.ext h))
                    · intro x hx; rw [mem_filter] at hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx.1
                      exact ⟨inl u, mem_filter.mpr ⟨(mem_filter.mp hu).2, ((hHS1adj u v).mpr hx.2).symm⟩, rfl⟩
                  omega
                have hA2_ge : t2 ≤ SA2.card ∧ t2 ≤ SB2.card := by
                  obtain ⟨v0, hv0⟩ := hS2pos; cases v0 with
                  | inl u0 =>
                    have hx0 : (eA1 u0).1 ∈ SA2 := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hv0⟩)
                    have hB : t2 ≤ SB2.card := (hdA2 _ hx0).trans (card_le_card (filter_subset _ _))
                    obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < SB2.card)
                    exact ⟨(hdB2 y0 hy0).trans (card_le_card (filter_subset _ _)), hB⟩
                  | inr v0 =>
                    have hy0 : (eB1 v0).1 ∈ SB2 := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hv0⟩)
                    have hA : t2 ≤ SA2.card := (hdB2 _ hy0).trans (card_le_card (filter_subset _ _))
                    obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < SA2.card)
                    exact ⟨hA, (hdA2 x0 hx0).trans (card_le_card (filter_subset _ _))⟩
                have hA2_le : SA2.card ≤ a1 := card_le_card hSA2_sub
                have hB2_le : SB2.card ≤ b1 := card_le_card hSB2_sub
                have hS2_edges : bipEdgesIn HS1 S2_raw = ((SA2 ×ˢ SB2).filter fun p => H.Adj (inl p.1) (inr p.2)).card := by
                  unfold bipEdgesIn
                  refine card_bij (fun p _ => ((eA1 p.1).1, (eB1 p.2).1)) ?_ ?_ ?_
                  · intro p hp; rw [mem_filter] at hp ⊢; rw [Finset.mem_product]
                    exact ⟨⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp.2.1⟩),
                            mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp.2.2.1⟩)⟩,
                           (hHS1adj p.1 p.2).mp hp.2.2.2⟩
                  · intro p1 _ p2 _ h
                    exact Prod.ext (eA1.injective (Subtype.ext (congrArg Prod.fst h))) (eB1.injective (Subtype.ext (congrArg Prod.snd h)))
                  · intro q hq; rw [mem_filter, Finset.mem_product] at hq
                    obtain ⟨u, hu, hqu⟩ := mem_image.mp hq.1.1
                    obtain ⟨v, hv, hqv⟩ := mem_image.mp hq.1.2
                    refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2, (mem_filter.mp hv).2,
                      (hHS1adj u v).mpr (by rw [hqu, hqv]; exact hq.2)⟩, Prod.ext hqu hqv⟩
                have he2_bnd : bipEdgesIn H univ ≤ ((SA2 ×ˢ SB2).filter fun p => H.Adj (inl p.1) (inr p.2)).card +
                    (ep1 + (t2 - 1) * (a1 + b1 - SA2.card - SB2.card)) := by
                  have hpeel := hS2ne hS2pos
                  rw [bipEdgesIn_univ_eq, hHS1e, hS2_edges, hS2_card] at hpeel
                  have hsub : a1 + b1 - (SA2.card + SB2.card) = a1 + b1 - SA2.card - SB2.card := by omega
                  rw [hsub] at hpeel
                  have h1 := Nat.add_le_add_right hpeel ep1
                  have := he1_bnd.trans h1
                  omega
                have he2_up : ((SA2 ×ˢ SB2).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ SA2.card * SB2.card :=
                  (card_le_card (filter_subset _ _)).trans_eq (Finset.card_product SA2 SB2)
                have h2_chk := List.all_eq_true.mp (List.all_eq_true.mp hall2 (SA2.card - t2) (List.mem_range.mpr (by omega)))
                  (SB2.card - t2) (List.mem_range.mpr (by omega))
                have ha2e : t2 + (SA2.card - t2) = SA2.card := by omega
                have hb2e : t2 + (SB2.card - t2) = SB2.card := by omega
                rw [ha2e, hb2e] at h2_chk
                let stA2 := if 2 * t2 ≥ SA2.card + 2 && t2 ≥ 2 then listMin stA1 (st2cA SA2.card t2) else stA1
                let stY2 := if 2 * t2 ≥ SA2.card + 2 && t2 ≥ 2 then listMin stY1 (st2cY SA2.card t2) else stY1
                have hstA2_len : W0 < stA2.length := by
                  dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_length]; exact lt_min hstA1_len (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1
                  · exact hstA1_len
                have hstY2_len : W0 < stY2.length := by
                  dsimp only [stY2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_length]; exact lt_min hstY1_len (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).2
                  · exact hstY1_len
                have hsameA2 : ∀ x1 ∈ SA2, ∀ x2 ∈ SA2, x1 ≠ x2 → wA x2 ≤ stA2.getD (wA x1) 0 := by
                  intro x1 hx1 x2 hx2 hne; dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                          (by have := hwA x1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1; omega)]
                    exact le_min (hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).1 x1 hx1 x2 hx2 hne)
                  · exact hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne
                have hsameY2 : ∀ y1 ∈ SB2, ∀ y2 ∈ SB2, y1 ≠ y2 → wY y2 ≤ stY2.getD (wY y1) 0 := by
                  intro y1 hy1 y2 hy2 hne; dsimp only [stY2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                          (by have := hwY y1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).2; omega)]
                    exact le_min (hsameY1 y1 (hSB2_sub hy1) y2 (hSB2_sub hy2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).2 y1 hy1 y2 hy2 hne)
                  · exact hsameY1 y1 (hSB2_sub hy1) y2 (hSB2_sub hy2) hne
                exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA2 stY1 stY2 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA2 SB1 SB2 hSB2_sub hsameA2 hsameY1 hsameY2 hstA2_len hstY2_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA2 hdB2 he2_bnd he2_up DA DY hdrop2 humin_lt hrhs1 hrhs2 h2_chk
def jacksonBound (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))
def exactDmaxFast8 (d : ℕ) : ℕ :=
  match d with
  | 1 => 4 | 2 => 4 | 3 => 3 | _ => 2
def df_8_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36], [38, 48, 49, 50, 51, 64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102], [128, 130, 132, 134, 136, 140, 144, 146, 152, 192, 194, 196, 198, 200, 204, 256, 257, 260, 264, 265], [268, 272, 273, 280, 281, 288, 289, 292, 304, 305, 384, 388, 392, 396, 400, 408]]
lemma cov_8_1 : ∀ mk : ℕ, mk < 1 <<< (8 + 1) → isDfreeMask (8 + 1) 1 mk = true → ∃ c ∈ df_8_1, mk ∈ c :=
  dfree_cover_of_tree (8 + 1) 1 df_8_1 (by decide)
abbrev sTT := checkSameTradeTable
abbrev oTT := checkOppTradeTable
abbrev cST := @checkSameTradeTable_of_fast
abbrev cOT := @checkOppTradeTable_of_fast
lemma s0 : sTT 8 1 3 1 1 1 [3, 3, 3, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s1 : sTT 8 1 3 2 1 1 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s2 : sTT 8 1 3 3 1 1 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s3 : sTT 8 1 3 4 1 1 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s4 : sTT 8 1 3 5 1 1 [3, 2, 2, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s5 : sTT 8 1 3 6 1 1 [3, 1, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s6 : sTT 8 1 3 7 1 1 [3, 0, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s7 : sTT 8 1 3 1 1 2 [3, 3, 3, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s8 : sTT 8 1 3 2 1 2 [3, 3, 3, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s9 : sTT 8 1 3 2 1 3 [3, 3, 3, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s10 : sTT 8 1 3 3 1 2 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s11 : sTT 8 1 3 3 1 3 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s12 : sTT 8 1 3 4 1 2 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s13 : sTT 8 1 3 3 1 4 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s14 : sTT 8 1 3 4 1 3 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s15 : sTT 8 1 3 5 1 2 [3, 2, 2, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s16 : sTT 8 1 3 4 1 4 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s17 : sTT 8 1 3 5 1 3 [3, 2, 2, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s18 : sTT 8 1 3 6 1 2 [3, 1, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s19 : sTT 8 1 3 3 1 5 [3, 3, 2, 1] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s20 : sTT 8 1 4 1 1 1 [4, 4, 4, 3, 2] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s21 : sTT 8 1 4 2 1 1 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s22 : sTT 8 1 4 3 1 1 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s23 : sTT 8 1 4 4 1 1 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s24 : sTT 8 1 4 5 1 1 [4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s25 : sTT 8 1 4 6 1 1 [4, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s26 : sTT 8 1 4 7 1 1 [4, 0, 0, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s27 : sTT 8 1 4 1 1 2 [4, 4, 4, 4, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s28 : sTT 8 1 4 2 1 2 [4, 4, 4, 4, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s29 : sTT 8 1 4 2 1 3 [4, 4, 4, 4, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s30 : sTT 8 1 4 3 1 2 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s31 : sTT 8 1 4 3 1 3 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s32 : sTT 8 1 4 4 1 2 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s33 : sTT 8 1 4 3 1 4 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s34 : sTT 8 1 4 4 1 3 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s35 : sTT 8 1 4 5 1 2 [4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s36 : sTT 8 1 4 4 1 4 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s37 : sTT 8 1 4 5 1 3 [4, 2, 2, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s38 : sTT 8 1 4 6 1 2 [4, 1, 0, 0, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s39 : sTT 8 1 4 2 1 4 [4, 4, 4, 4, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s40 : sTT 8 1 4 2 1 5 [4, 4, 4, 4, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s41 : sTT 8 1 4 2 1 6 [4, 4, 4, 4, 3] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma s42 : sTT 8 1 4 3 1 5 [4, 3, 2, 1, 0] = true := cST _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o0 : oTT 8 1 3 3 2 2 false [3, 3, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o1 : oTT 8 1 3 3 2 2 true [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o2 : oTT 8 1 3 3 2 3 false [3, 3, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o3 : oTT 8 1 3 3 2 3 true [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o4 : oTT 8 1 3 3 2 4 false [3, 3, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o5 : oTT 8 1 3 3 2 4 true [3, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o6 : oTT 8 1 3 3 2 5 false [3, 3, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o7 : oTT 8 1 3 3 2 5 true [3, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o8 : oTT 8 1 3 4 2 2 false [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o9 : oTT 8 1 3 4 2 2 true [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o10 : oTT 8 1 3 4 2 3 false [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o11 : oTT 8 1 3 4 2 3 true [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o12 : oTT 8 1 3 4 2 4 false [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o13 : oTT 8 1 3 4 2 4 true [3, 2, 2, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o14 : oTT 8 1 4 2 2 2 false [4, 4, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o15 : oTT 8 1 4 2 2 2 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o16 : oTT 8 1 4 2 2 3 false [4, 4, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o17 : oTT 8 1 4 2 2 3 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o18 : oTT 8 1 4 2 2 4 false [4, 4, 3, 3, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o19 : oTT 8 1 4 2 2 4 true [4, 3, 3, 3, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o20 : oTT 8 1 4 2 2 5 false [4, 4, 4, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o21 : oTT 8 1 4 2 2 5 true [4, 4, 4, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o22 : oTT 8 1 4 2 2 6 false [4, 4, 4, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o23 : oTT 8 1 4 2 2 6 true [4, 4, 4, 3, 2] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o24 : oTT 8 1 4 3 2 2 false [4, 4, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o25 : oTT 8 1 4 3 2 2 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o26 : oTT 8 1 4 3 2 3 false [4, 4, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o27 : oTT 8 1 4 3 2 3 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o28 : oTT 8 1 4 3 2 4 false [4, 4, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o29 : oTT 8 1 4 3 2 4 true [4, 3, 2, 1, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o30 : oTT 8 1 4 3 2 5 false [4, 4, 3, 2, 1] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o31 : oTT 8 1 4 3 2 5 true [4, 3, 2, 1, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o32 : oTT 8 1 4 4 2 2 false [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o33 : oTT 8 1 4 4 2 2 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o34 : oTT 8 1 4 4 2 3 false [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o35 : oTT 8 1 4 4 2 3 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o36 : oTT 8 1 4 4 2 4 false [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma o37 : oTT 8 1 4 4 2 4 true [4, 2, 2, 0, 0] = true := cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma ok_ch3_0 : checkCherry3ConnTable 8 1 3 [4, 4, 4, 3, 2] = true :=
  checkCherry3ConnTable_of_fast 8 1 3 df_8_1 [4, 4, 4, 3, 2] cov_8_1 (by decide)
lemma ok_ch3_1 : checkCherry3ConnTable 8 1 4 [4, 4, 4, 3, 2] = true :=
  checkCherry3ConnTable_of_fast 8 1 4 df_8_1 [4, 4, 4, 3, 2] cov_8_1 (by decide)
lemma ok_k23_8_1_3 : checkK23Forb 8 1 3 = true :=
  checkK23Forb_of_fast 8 1 3 df_8_1 cov_8_1 (by decide)
def zhTbls_1_3 : List (List ℕ) := [[3, 3, 3, 3], [3, 3, 3, 3], [3, 3, 2, 1], [3, 3, 2, 1], [3, 3, 2, 1], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]]
def st2cA_1_3 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [3, 3, 3, 3]
  | 3, 3 => [3, 3, 2, 1]
  | 4, 3 => [3, 3, 3, 3]
  | 4, 4 => [3, 3, 2, 1]
  | 5, 4 => [3, 3, 2, 1]
  | 5, 5 => [3, 3, 2, 1]
  | 6, 4 => [3, 3, 2, 1]
  | 6, 5 => [3, 3, 2, 1]
  | 6, 6 => [3, 2, 2, 0]
  | 7, 5 => [3, 3, 2, 1]
  | 7, 6 => [3, 2, 2, 0]
  | 7, 7 => [3, 1, 0, 0]
  | _, _ => [3, 3, 3, 3]
def st2cY_1_3 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [3, 3, 3, 3]
  | 3, 3 => [3, 3, 3, 3]
  | 4, 3 => [3, 3, 3, 3]
  | 4, 4 => [3, 3, 2, 1]
  | 5, 4 => [3, 3, 2, 1]
  | 5, 5 => [3, 3, 2, 1]
  | 6, 4 => [3, 3, 2, 1]
  | 6, 5 => [3, 3, 2, 1]
  | 6, 6 => [3, 2, 2, 0]
  | 7, 5 => [3, 3, 2, 1]
  | 7, 6 => [3, 2, 2, 0]
  | 7, 7 => [3, 1, 0, 0]
  | _, _ => [3, 3, 3, 3]
def zhTbls_1_4 : List (List ℕ) := [[4, 4, 4, 4, 4], [4, 4, 4, 3, 2], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 3, 2, 1, 0], [4, 2, 2, 0, 0], [4, 1, 0, 0, 0], [4, 0, 0, 0, 0]]
def st2cA_1_4 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [4, 4, 4, 3, 2]
  | 3, 3 => [4, 3, 2, 1, 0]
  | 4, 3 => [4, 4, 4, 4, 3]
  | 4, 4 => [4, 3, 2, 1, 0]
  | 5, 4 => [4, 3, 2, 1, 0]
  | 5, 5 => [4, 3, 2, 1, 0]
  | 6, 4 => [4, 3, 2, 1, 0]
  | 6, 5 => [4, 3, 2, 1, 0]
  | 6, 6 => [4, 2, 2, 0, 0]
  | 7, 5 => [4, 3, 2, 1, 0]
  | 7, 6 => [4, 2, 2, 0, 0]
  | 7, 7 => [4, 1, 0, 0, 0]
  | _, _ => [4, 4, 4, 4, 4]
def st2cY_1_4 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [4, 4, 4, 4, 3]
  | 3, 3 => [4, 4, 4, 4, 3]
  | 4, 3 => [4, 4, 4, 4, 3]
  | 4, 4 => [4, 3, 2, 1, 0]
  | 5, 4 => [4, 3, 2, 1, 0]
  | 5, 5 => [4, 3, 2, 1, 0]
  | 6, 4 => [4, 3, 2, 1, 0]
  | 6, 5 => [4, 3, 2, 1, 0]
  | 6, 6 => [4, 2, 2, 0, 0]
  | 7, 5 => [4, 3, 2, 1, 0]
  | 7, 6 => [4, 2, 2, 0, 0]
  | 7, 7 => [4, 1, 0, 0, 0]
  | _, _ => [4, 4, 4, 4, 4]
lemma top2_subcore_on_K {aR bR D u_min : ℕ}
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
  let uH : Fin (univ.filter fun x : Fin aR => inl x ∈ K).card ⊕
           Fin (univ.filter fun y : Fin bR => inr y ∈ K).card → ℕ :=
    fun z => u (emb z).1
  have hphiH : phi2 univ uH = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin _ ⊕ Fin _, uH z) = ∑ v ∈ K, u v := by
      refine sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
        (fun _ _ _ _ h => emb.injective (Subtype.ext h))
        (fun v hv => ⟨emb.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩)
        (fun _ _ => rfl)
    have himg : (univ.offDiag.image fun p => uH p.1 + uH p.2) =
        K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [mem_image, mem_offDiag, mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩
        simp only [uH, emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 univ uH < D * bipEdgesIn H univ := by
    rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphi
  obtain ⟨S, hS4, hSc, hS2c, hS3c, hSphi, hSdeg⟩ :=
    ht2.1 D _ _ u_min hD hu_2D (by omega) H hHb uH (fun z => hu_ge (emb z).1 (emb z).2) hphiH_lt
  let K' : Finset (Fin aR ⊕ Fin bR) := S.image fun z => (emb z).1
  have hK'sub : K' ⊆ K := fun v hv => by obtain ⟨z, _, rfl⟩ := mem_image.mp hv; exact (emb z).2
  have hinj_e : Function.Injective (fun z => (emb z).1) := fun _ _ h => emb.injective (Subtype.ext h)
  have hK'card : K'.card = S.card := card_image_of_injective S hinj_e
  let iso : H.induce (S : Set _) ≃g R.induce (K' : Set _) :=
    { toFun := fun z => ⟨(emb z.1).1, mem_image_of_mem _ z.2⟩
      invFun := fun v => ⟨emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩, by
        obtain ⟨z, hz, hzv⟩ := mem_image.mp (Finset.mem_coe.mp v.2)
        have hz_eq : emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩ = z := emb.injective (by rw [emb.apply_symm_apply]; exact Subtype.ext hzv.symm)
        rwa [hz_eq]⟩
      left_inv := fun z => Subtype.ext (emb.symm_apply_apply z.1)
      right_inv := fun v => by apply Subtype.ext; change (emb (emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩)).1 = v.1; rw [emb.apply_symm_apply]
      map_rel_iff' := fun {z1 z2} => (hadj z1.1 z2.1).symm }
  have hphiK' : phi2 K' u = phi2 S uH := by
    unfold phi2
    have hsum : (∑ v ∈ K', u v) = ∑ z ∈ S, uH z := by rw [sum_image (fun _ _ _ _ h => hinj_e h)]
    have himg : (K'.offDiag.image fun p => u p.1 + u p.2) = S.offDiag.image (fun p => uH p.1 + uH p.2) := by
      ext val; simp only [mem_image, mem_offDiag]
      constructor
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        obtain ⟨z1, hz1, rfl⟩ := mem_image.mp hv1; obtain ⟨z2, hz2, rfl⟩ := mem_image.mp hv2
        exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun t => (emb t).1) h)⟩, rfl⟩
      · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨mem_image_of_mem _ hz1, mem_image_of_mem _ hz2, fun h => hne (hinj_e h)⟩, rfl⟩
    rw [hsum, himg]
  have hEK' : bipEdgesIn R K' = bipEdgesIn H S := by
    symm; unfold bipEdgesIn
    let fA : Fin (univ.filter fun x : Fin aR => inl x ∈ K).card → Fin aR := fun x =>
      match h : (emb (inl x)).1 with
      | inl a => a
      | inr _ => False.elim (by have := (hisL (inl x)).mpr rfl; rw [h] at this; cases this)
    let fY : Fin (univ.filter fun y : Fin bR => inr y ∈ K).card → Fin bR := fun y =>
      match h : (emb (inr y)).1 with
      | inr b => b
      | inl _ => False.elim (by have := (hisL (inr y)).mp (by rw [h]; rfl); cases this)
    have hfA_eq : ∀ x, (emb (inl x)).1 = inl (fA x) := fun x => by
      dsimp only [fA]; split
      · next h => exact h
      · next h => exact False.elim (by have := (hisL (inl x)).mpr rfl; rw [h] at this; cases this)
    have hfY_eq : ∀ y, (emb (inr y)).1 = inr (fY y) := fun y => by
      dsimp only [fY]; split
      · next h => exact h
      · next h => exact False.elim (by have := (hisL (inr y)).mp (by rw [h]; rfl); cases this)
    refine card_bij (fun q _ => (fA q.1, fY q.2)) ?_ ?_ ?_
    · intro q hq; rw [mem_filter] at hq ⊢
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · rw [← hfA_eq q.1]; exact mem_image_of_mem _ hq.2.1
      · rw [← hfY_eq q.2]; exact mem_image_of_mem _ hq.2.2.1
      · rw [← hfA_eq q.1, ← hfY_eq q.2]; exact (hadj _ _).mp hq.2.2.2
    · intro q1 _ q2 _ h
      have h1 : inl (fA q1.1) = (inl (fA q2.1) : Fin aR ⊕ Fin bR) := congrArg inl (congrArg Prod.fst h)
      have h2 : inr (fY q1.2) = (inr (fY q2.2) : Fin aR ⊕ Fin bR) := congrArg inr (congrArg Prod.snd h)
      rw [← hfA_eq, ← hfA_eq] at h1; rw [← hfY_eq, ← hfY_eq] at h2
      exact Prod.ext (Sum.inl.inj (hinj_e h1)) (Sum.inr.inj (hinj_e h2))
    · intro p hp; rw [mem_filter] at hp
      obtain ⟨z1, hz1, hz1v⟩ := mem_image.mp hp.2.1; obtain ⟨z2, hz2, hz2v⟩ := mem_image.mp hp.2.2.1
      cases z1 with
      | inr y => exfalso; have := (hisL (inr y)).mp (by rw [hz1v]; rfl); cases this
      | inl x1 => cases z2 with
        | inl x => exfalso; have := (hisL (inl x)).mpr rfl; rw [hz2v] at this; cases this
        | inr y2 =>
          refine ⟨(x1, y2), mem_filter.mpr ⟨mem_univ _, hz1, hz2, (hadj _ _).mpr (by rw [hz1v, hz2v]; exact hp.2.2.2)⟩, ?_⟩
          exact Prod.ext (Sum.inl.inj ((hfA_eq x1).symm.trans hz1v)) (Sum.inr.inj ((hfY_eq y2).symm.trans hz2v))
  refine ⟨K', hK'sub, by omega, ?_, ?_, ?_, by rw [hphiK', hEK']; exact hSphi, ?_⟩
  · haveI : Nonempty (K' : Set (Fin aR ⊕ Fin bR)) := ⟨iso (Classical.choice hSc.nonempty)⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨P⟩ := hSc (iso.symm u) (iso.symm v)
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
      exact ⟨⟨iso z, fun h => hz1 ((iso.symm_apply_apply z).symm.trans (congrArg iso.symm h)),
                     fun h => hz2 ((iso.symm_apply_apply z).symm.trans (congrArg iso.symm h))⟩⟩
    refine ⟨fun ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ => ?_⟩
    obtain ⟨P⟩ := hS3c (iso.symm x) (iso.symm y) hxy'
      ⟨iso.symm u, fun h => hu1 (iso.symm.injective h), fun h => hu2 (iso.symm.injective h)⟩
      ⟨iso.symm v, fun h => hv1 (iso.symm.injective h), fun h => hv2 (iso.symm.injective h)⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x ∧ z ≠ iso.symm y} →g
        (R.induce (K' : Set _)).induce {z | z ≠ x ∧ z ≠ y} :=
      { toFun := fun z => ⟨iso z.1, fun h => z.2.1 ((iso.symm_apply_apply z.1).symm.trans (congrArg iso.symm h)),
                                    fun h => z.2.2 ((iso.symm_apply_apply z.1).symm.trans (congrArg iso.symm h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have hdeg := hSdeg z hz
    have heq : (K'.filter (R.Adj (emb z).1)).card = (S.filter (H.Adj z)).card := by
      refine card_bij (fun w hw => emb.symm ⟨w, hK'sub (mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw; rw [mem_filter] at hw ⊢
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hw.1
        rw [emb.symm_apply_apply]; exact ⟨hq, (hadj z q).mpr hw.2⟩
      · intro w1 h1 w2 h2 h; exact congrArg Subtype.val (emb.symm.injective h)
      · intro q hq; rw [mem_filter] at hq
        exact ⟨(emb q).1, mem_filter.mpr ⟨mem_image_of_mem _ hq.1, (hadj z q).mp hq.2⟩, emb.symm_apply_apply q⟩
    rw [heq]; exact hdeg
lemma phi2_init_lt {aR bR W0 D c1 T0 : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W0) (hc1 : W0 * D ≤ c1) (hn2 : 2 ≤ aR + bR)
    (hT : T0 ≤ bipEdgesIn R univ + ∑ v, w v)
    (harith : (aR + bR - 2) * c1 + 2 * W0 * D < T0 * D) :
    phi2 univ (fun v => c1 - D * w v) < D * bipEdgesIn R univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => c1 - D * w v
  have hsum : (∑ v : Fin aR ⊕ Fin bR, u v) + D * (∑ v, w v) = (aR + bR) * c1 := by
    have h1 : ∀ v : Fin aR ⊕ Fin bR, u v + D * w v = c1 := fun v => by
      dsimp only [u]; have := hw v; have : D * w v ≤ W0 * D := by nlinarith
      omega
    calc (∑ v, u v) + D * (∑ v, w v) = ∑ v, (u v + D * w v) := by rw [mul_sum, ← sum_add_distrib]
      _ = ∑ _v : Fin aR ⊕ Fin bR, c1 := sum_congr rfl (fun v _ => h1 v)
      _ = (aR + bR) * c1 := by simp
  have hne : (univ : Finset (Fin aR ⊕ Fin bR)).offDiag.Nonempty := by
    have hcard : 1 < (univ : Finset (Fin aR ⊕ Fin bR)).card := by simp; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcard
    exact ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨p, hp⟩ := hne
  have hmax_ge : 2 * (c1 - W0 * D) ≤ ((univ.offDiag.image fun q => u q.1 + u q.2).max.getD 0) := by
    obtain ⟨M, hM⟩ := max_of_nonempty (Finset.Nonempty.image ⟨p, hp⟩ (fun q => u q.1 + u q.2))
    rw [hM]; dsimp only [Option.getD]
    have hle : u p.1 + u p.2 ≤ M := by have h1 := Finset.le_max (mem_image_of_mem (fun q => u q.1 + u q.2) hp); rw [hM] at h1; exact WithBot.coe_le_coe.mp h1
    have hu1 : c1 - W0 * D ≤ u p.1 := by dsimp only [u]; have h1 : D * w p.1 ≤ W0 * D := (by have := hw p.1; nlinarith); omega
    have hu2 : c1 - W0 * D ≤ u p.2 := by dsimp only [u]; have h1 : D * w p.2 ≤ W0 * D := (by have := hw p.2; nlinarith); omega
    omega
  unfold phi2; dsimp only
  have hmul : (aR + bR - 2) * c1 + 2 * c1 = (aR + bR) * c1 := by
    have : aR + bR - 2 + 2 = aR + bR := by omega
    calc (aR + bR - 2) * c1 + 2 * c1 = (aR + bR - 2 + 2) * c1 := by ring
      _ = (aR + bR) * c1 := by rw [this]
  have hT' : T0 * D ≤ D * bipEdgesIn R univ + D * (∑ v, w v) := by
    have := Nat.mul_le_mul_right D hT; linarith
  dsimp only [u] at hsum hmax_ge
  have hw_sum : D * (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR - 2) * c1 + 2 * W0 * D := by
    have hsw : (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR) * W0 :=
      (sum_le_sum fun v _ => hw v).trans (by simp)
    have h1 : D * (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR) * (W0 * D) := by nlinarith
    have h2 : (aR + bR - 2) * (W0 * D) ≤ (aR + bR - 2) * c1 := Nat.mul_le_mul_left _ hc1
    have h3 : (aR + bR) * (W0 * D) = (aR + bR - 2) * (W0 * D) + 2 * W0 * D := by
      have : aR + bR = aR + bR - 2 + 2 := by omega
      calc (aR + bR) * (W0 * D) = (aR + bR - 2 + 2) * (W0 * D) := by rw [← this]
        _ = (aR + bR - 2) * (W0 * D) + 2 * W0 * D := by ring
    omega
  have h2a : 2 * W0 * D = 2 * (W0 * D) := by ring
  omega
lemma phi2_shift_le {aR bR : ℕ} {K : Finset (Fin aR ⊕ Fin bR)} {u : Fin aR ⊕ Fin bR → ℕ} {s : ℕ}
    (hK2 : 2 ≤ K.card) (hs : ∀ v ∈ K, s ≤ u v) :
    phi2 K (fun v => u v - s) ≤ phi2 K u := by
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M1, hM1⟩ := max_of_nonempty (hne.image fun p => u p.1 + u p.2)
  obtain ⟨M2, hM2⟩ := max_of_nonempty (hne.image fun p => (u p.1 - s) + (u p.2 - s))
  have hm1 := mem_of_max hM1; rw [mem_image] at hm1
  obtain ⟨p, hp, hpeq⟩ := hm1; have hp' := mem_offDiag.mp hp
  have hle2 : (u p.1 - s) + (u p.2 - s) ≤ M2 := le_max_of_eq (mem_image_of_mem (fun q => (u q.1 - s) + (u q.2 - s)) hp) hM2
  have hsum : (∑ v ∈ K, (u v - s)) + K.card * s = ∑ v ∈ K, u v := by
    calc (∑ v ∈ K, (u v - s)) + K.card * s = ∑ v ∈ K, ((u v - s) + s) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ = ∑ v ∈ K, u v := sum_congr rfl fun v hv => Nat.sub_add_cancel (hs v hv)
  have h1 := hs p.1 hp'.1; have h2 := hs p.2 hp'.2.1
  have hKs : 2 * s ≤ K.card * s := Nat.mul_le_mul_right s hK2
  unfold phi2; rw [hM1, hM2]; dsimp only [Option.getD]; omega
lemma bud_of_pointwise_pen {V : Type*} [DecidableEq V]
    {K : Finset V} {u w pen : V → ℕ} {c B : ℕ} {env : List ℕ}
    (hpw : ∀ v ∈ K, c ≤ u v + env.getD (w v) 0 + pen v)
    (hpen : (∑ v ∈ K, pen v) ≤ B)
    (D2 : Finset V) (hsub : D2 ⊆ K) (hc : D2.card = 2) :
    (K.card - 2) * c ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + B := by
  have hcard : (K \ D2).card = K.card - 2 := by rw [card_sdiff_of_subset hsub, hc]
  have hsum : (K.card - 2) * c ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + (∑ v ∈ K \ D2, pen v) := by
    calc (K.card - 2) * c = ∑ _ ∈ K \ D2, c := by rw [sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ v ∈ K \ D2, (u v + env.getD (w v) 0 + pen v) := sum_le_sum fun v hv => hpw v (mem_sdiff.mp hv).1
      _ = (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + (∑ v ∈ K \ D2, pen v) := by rw [sum_add_distrib, sum_add_distrib]
  have hpen_le : (∑ v ∈ K \ D2, pen v) ≤ B := (sum_le_sum_of_subset (sdiff_subset)).trans hpen
  omega
def checkLoMin (W0 u_min : ℕ) (Lo : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun a => decide (u_min ≤ Lo.getD a 0)
lemma u_min_of_checkLoMin {W0 u_min : ℕ} {Lo : List ℕ}
    (hchk : checkLoMin W0 u_min Lo = true) {a : ℕ} (ha : a ≤ W0) : u_min ≤ Lo.getD a 0 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp hchk a (List.mem_range.mpr (by omega)))
def checkMonoEnv (W0 : ℕ) (env : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun j =>
    (List.range (j + 1)).all fun i => decide (env.getD i 0 ≤ env.getD j 0)
lemma mono_of_checkMonoEnv {W0 : ℕ} {env : List ℕ}
    (hchk : checkMonoEnv W0 env = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W0) :
    env.getD i 0 ≤ env.getD j 0 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk j (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega)))
def checkCherryTrans (W0 thr ojmax delta ds sh : ℕ) (Lo env Lo2 env2 : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun a =>
    let L := Lo.getD a 0; let E := env.getD a 0
    let L2 := Lo2.getD a 0; let E2 := env2.getD a 0
    if thr ≤ a then decide (sh ≤ L + delta * ds ∧ L2 + sh ≤ L + delta * ds ∧ E ≤ E2 + delta * ds)
    else if a ≤ ojmax then decide (L2 + ds + sh ≤ L ∧ E + ds ≤ E2)
    else decide (ds + sh ≤ L ∧ L2 + sh ≤ L ∧ E ≤ E2)
lemma cherry_inv_transfer {V : Type*} [DecidableEq V]
    {R : SimpleGraph V} {K : Finset V} {u w pen : V → ℕ}
    {W0 thr ojmax delta ds sh c : ℕ} {Lo env Lo2 env2 : List ℕ}
    (hw : ∀ v ∈ K, w v ≤ W0)
    (hLo : ∀ v ∈ K, Lo.getD (w v) 0 ≤ u v)
    (hpw : ∀ v ∈ K, c ≤ u v + env.getD (w v) 0 + pen v)
    (hoj : ∀ x ∈ K, thr ≤ w x → ∀ y ∈ K, R.Adj x y → w y ≤ ojmax)
    (hchk : checkCherryTrans W0 thr ojmax delta ds sh Lo env Lo2 env2 = true) :
    let E := K.filter fun v => thr ≤ w v
    let u_new : V → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - sh
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - sh
      else u v - sh
    (∀ v ∈ K, Lo2.getD (w v) 0 ≤ u_new v) ∧
    (∀ v ∈ K, c - sh ≤ u_new v + env2.getD (w v) 0 + pen v) ∧
    (∀ z ∈ K, w z < thr → ds + sh ≤ u z) ∧
    (∀ x ∈ K, thr ≤ w x → sh ≤ u x + delta * ds) := by
  intro E u_new
  have hcell : ∀ a ≤ W0,
      (thr ≤ a → sh ≤ Lo.getD a 0 + delta * ds ∧ Lo2.getD a 0 + sh ≤ Lo.getD a 0 + delta * ds ∧ env.getD a 0 ≤ env2.getD a 0 + delta * ds) ∧
      (a < thr → a ≤ ojmax → Lo2.getD a 0 + ds + sh ≤ Lo.getD a 0 ∧ env.getD a 0 + ds ≤ env2.getD a 0) ∧
      (a < thr → ojmax < a → ds + sh ≤ Lo.getD a 0 ∧ Lo2.getD a 0 + sh ≤ Lo.getD a 0 ∧ env.getD a 0 ≤ env2.getD a 0) := by
    intro a ha
    have h := List.all_eq_true.mp hchk a (List.mem_range.mpr (by omega))
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [if_pos h1, decide_eq_true_eq] at h; exact h
    · rw [if_neg (by omega), if_pos h2, decide_eq_true_eq] at h; exact h
    · rw [if_neg (by omega), if_neg (by omega), decide_eq_true_eq] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u_new]
    have hL := hLo v hv; have hc := hcell (w v) (hw v hv)
    by_cases hvE : v ∈ E
    · rw [if_pos hvE]; have := hc.1 (mem_filter.mp hvE).2; omega
    · rw [if_neg hvE]
      have hlt : w v < thr := by by_contra hge; exact hvE (mem_filter.mpr ⟨hv, by omega⟩)
      by_cases hne : (E.filter (R.Adj v)).Nonempty
      · rw [if_pos hne]; obtain ⟨x, hx⟩ := hne; rw [mem_filter] at hx
        have hx1 := mem_filter.mp hx.1; have hle := hoj x hx1.1 hx1.2 v hv hx.2.symm
        have := hc.2.1 hlt hle; omega
      · rw [if_neg hne]
        by_cases hle : w v ≤ ojmax
        · have := hc.2.1 hlt hle; omega
        · have := hc.2.2 hlt (by omega); omega
  · intro v hv; dsimp only [u_new]
    have hL := hLo v hv; have hp := hpw v hv; have hc := hcell (w v) (hw v hv)
    by_cases hvE : v ∈ E
    · rw [if_pos hvE]; have := hc.1 (mem_filter.mp hvE).2; omega
    · rw [if_neg hvE]
      have hlt : w v < thr := by by_contra hge; exact hvE (mem_filter.mpr ⟨hv, by omega⟩)
      by_cases hne : (E.filter (R.Adj v)).Nonempty
      · rw [if_pos hne]; obtain ⟨x, hx⟩ := hne; rw [mem_filter] at hx
        have hx1 := mem_filter.mp hx.1; have hle := hoj x hx1.1 hx1.2 v hv hx.2.symm
        have := hc.2.1 hlt hle; omega
      · rw [if_neg hne]
        by_cases hle : w v ≤ ojmax
        · have := hc.2.1 hlt hle; omega
        · have := hc.2.2 hlt (by omega); omega
  · intro z hz hlt; have hL := hLo z hz; have hc := hcell (w z) (hw z hz)
    by_cases hle : w z ≤ ojmax
    · have := hc.2.1 hlt hle; omega
    · have := hc.2.2 hlt (by omega); omega
  · intro x hx hge; have hL := hLo x hx; have := (hcell (w x) (hw x hx)).1 hge; omega
lemma edge_bipghlm_l0_le8 {aR bR delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ 7 ∧
      ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  let ux := emb.symm ⟨x, hx⟩; let uy := emb.symm ⟨y, hy⟩
  have hne : ux ≠ uy := fun h => hxy.ne (congrArg Subtype.val (emb.symm.injective h))
  obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c (delta := delta) (by omega)
    (fun v => by rw [hdegH v]; exact hKdeg (emb v).1 (emb v).2) (by omega) ux uy hne
  have hdiff : ux.isLeft ≠ uy.isLeft := by
    have h1 := hisL ux; have h2 := hisL uy; rw [emb.apply_symm_apply] at h1 h2
    rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · intro h; have hxL : ux.isLeft = true := h1.mp hxl; have hyL : uy.isLeft = true := h ▸ hxL
      have := h2.mpr hyL; cases y <;> simp at this hyr
    · intro h; have hyL : uy.isLeft = true := h2.mp hyl; have hxL : ux.isLeft = true := h.symm ▸ hyL
      have := h1.mpr hxL; cases x <;> simp at this hxr
  obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
  have hodd : ℓ % 2 = 1 := by
    have hpar := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at hpar
    cases hux : ux.isLeft <;> cases huy : uy.isLeft <;> simp [hux, huy] at hdiff hpar <;> omega
  let l0 := (ℓ + 1) / 2
  have hlift : ∀ j, j < delta - 1 → ∃ Q : R.Walk x y, Q.IsPath ∧ Q.length = 2 * (l0 + j) - 1 := by
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q0, hQ0p, hQ0l⟩ := lift_walk_emb emb hadj P hPp
    have hx_eq : (emb ux).1 = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
    have hy_eq : (emb uy).1 = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
    let Q := Q0.copy hx_eq hy_eq
    refine ⟨Q, by rw [Walk.isPath_def, Walk.support_copy]; exact hQ0p.support_nodup, ?_⟩
    rw [Walk.length_copy, hQ0l, hPl]; omega
  have hl0_hi : l0 + delta - 2 ≤ 7 := by
    by_contra hgt; obtain ⟨Q, hQp, hQl⟩ := hlift (delta - 2) (by omega)
    exact hRf (l0 + (delta - 2)) (by omega) (cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) Q hQp hQl)
  exact ⟨l0, by omega, hl0_hi, hlift⟩
lemma edge_oj_of_2conn8 {aR bR d W0 delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ W0)
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (8 + d) d forb (w x) ∧
        w x ≤ exactMaxT (8 + d) d (fun r => forb ((8 + d - r) % (8 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (tbl : List ℕ) (htbl_len : W0 < tbl.length)
    (hchk : checkOppTradeTable 8 d W0 (delta - 1) 2 (9 - delta) true tbl = true)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    w y ≤ tbl.getD (w x) 0 := by
  obtain ⟨l0, hl02, hl0hi, hpaths⟩ := edge_bipghlm_l0_le8 hghlm hRb hRf hK4 hKc hK2c hdel3 hKdeg hx hy hxy
  rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
  · exact (opp_trade_of_table hw htrade_opp tbl hchk hxl hyr (by have := hw x; omega) (by have := hw y; omega)
      (fun _ => hxy) l0 hl02 (by omega) (by omega) hpaths).1
  · have hpaths' : ∀ j, j < delta - 1 → ∃ P : R.Walk y x, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
      intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
    exact (opp_trade_of_table hw htrade_opp tbl hchk hyl hxr (by have := hw y; omega) (by have := hw x; omega)
      (fun _ => hxy.symm) l0 hl02 (by omega) (by omega) hpaths').2
lemma close_case1_oriented8 {aR bR s big d delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (8 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (8 + d) d forb (w x) ∧
        w x ≤ exactMaxT (8 + d) d (fun r => forb ((8 + d - r) % (8 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (eo : (Fin s ⊕ Fin big) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (eo u).1 (eo v).1)
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hsideA : ∀ x1 x2 : Fin s, (eo (inl x1)).1.isLeft = (eo (inl x2)).1.isLeft)
    (hsideY : ∀ y1 y2 : Fin big, (eo (inr y1)).1.isLeft = (eo (inr y2)).1.isLeft)
    (hsideOpp : ∀ (x : Fin s) (y : Fin big),
      ((eo (inl x)).1.isLeft ∧ (eo (inr y)).1.isRight) ∨
      ((eo (inl x)).1.isRight ∧ (eo (inr y)).1.isLeft))
    (hdel2 : 2 ≤ delta) (hs_del : delta ≤ s) (hs_le7 : s ≤ 7) (hs_big : s ≤ big)
    (hH2c : H.Connected ∧ ∀ v : Fin s ⊕ Fin big, (H.induce {z | z ≠ v}).Connected)
    (hdegA : ∀ x : Fin s, delta ≤ (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    {u cost1 cost2 : Fin aR ⊕ Fin bR → ℕ}
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hphiH : phi2 univ (fun z => u (eo z).1) < D * bipEdgesIn H univ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (hc1 : ∀ v ∈ K, cost1 v ≤ env1.getD (w v) 0)
    (hc2 : ∀ v ∈ K, cost2 v ≤ env2.getD (w v) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hbud1 : ∀ D2 : Finset (Fin aR ⊕ Fin bR), D2 ⊆ K → D2.card = 2 →
      (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, cost1 v) + B1)
    (hbud2 : ∀ D2 : Finset (Fin aR ⊕ Fin bR), D2 ⊆ K → D2.card = 2 →
      (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, cost2 v) + B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (stA stY oa oj_raw oj_cap : List ℕ) (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length)
    (hoa_len : W0 < oa.length) (hoj_raw_len : W0 < oj_raw.length)
    (hstA_chk : checkSameTradeTable 8 d W0 (delta - 1) 1 (s - (delta - 1)) stA = true)
    (hstY_chk : checkSameTradeTable 8 d W0 (delta - 1) 1 (s - (delta - 1) + 1) stY = true)
    (hoa_chk : checkOppTradeTable 8 d W0 (delta - 1) 2 (s - (delta - 1) + 1) false oa = true)
    (hoj_raw_chk : checkOppTradeTable 8 d W0 (delta - 1) 2 (s - (delta - 1) + 1) true oj_raw = true)
    (hoj_cap_ok : ∀ (x : Fin s) (y : Fin big), H.Adj (inl x) (inr y) →
      w (eo (inr y)).1 ≤ oj_raw.getD (w (eo (inl x)).1) 0 →
      w (eo (inl x)).1 ≤ oj_raw.getD (w (eo (inr y)).1) 0 →
      w (eo (inr y)).1 ≤ oj_cap.getD (w (eo (inl x)).1) W0 ∧
      w (eo (inl x)).1 ≤ oj_cap.getD (w (eo (inr y)).1) W0)
    (hzh_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk ≤ s → checkSameTradeTable 8 d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable 8 d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable 8 d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  have hKcard : K.card = s + big := by have := Fintype.card_congr eo; simp at this; omega
  have hdegH : ∀ v : Fin s ⊕ Fin big, delta ≤ (univ.filter fun q => H.Adj v q).card := by
    intro v; cases v with
    | inl x =>
      have heq : (univ.filter fun q => H.Adj (inl x) q).card =
          (univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inr y => y | inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y => exact ⟨mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y1 => cases q2 with
            | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y2 => exact congrArg inr h
        · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨mem_univ _, hy.2⟩, rfl⟩
      rw [heq]; exact hdegA x
    | inr y =>
      have heq : (univ.filter fun q => H.Adj (inr y) q).card =
          (univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inl x => x | inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x => exact ⟨mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x1 => cases q2 with
            | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x2 => exact congrArg inl h
        · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨mem_univ _, hx.2.symm⟩, rfl⟩
      rw [heq]; exact hdegB y
  let uH : Fin s ⊕ Fin big → ℕ := fun z => u (eo z).1
  have hne_od : (univ : Finset (Fin s ⊕ Fin big)).offDiag.Nonempty := by
    have h1 : 1 < (univ : Finset (Fin s ⊕ Fin big)).card := by simp; omega
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := one_lt_card.mp h1
    exact ⟨(z1, z2), mem_offDiag.mpr ⟨hz1, hz2, hne⟩⟩
  obtain ⟨M, hM⟩ := max_of_nonempty (hne_od.image fun p => uH p.1 + uH p.2)
  have hmem := mem_of_max hM; rw [mem_image] at hmem
  obtain ⟨⟨z1, z2⟩, hp, hpeq⟩ := hmem; have hp' := mem_offDiag.mp hp; have hz12 : z1 ≠ z2 := hp'.2.2
  let D_H : Finset (Fin s ⊕ Fin big) := {z1, z2}
  let DA : Finset (Fin s) := univ.filter fun x => inl x ∈ D_H
  let DY : Finset (Fin big) := univ.filter fun y => inr y ∈ D_H
  let D2 : Finset (Fin aR ⊕ Fin bR) := {(eo z1).1, (eo z2).1}
  have hD_H_card : D_H.card = 2 := card_pair hz12
  have hdrop2 : DA.card + DY.card = 2 := by
    have heq : D_H.card = DA.card + DY.card := by
      have hdisj : Disjoint (DA.image inl) (DY.image inr) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp h1; obtain ⟨y, _, h⟩ := mem_image.mp h2; cases h
      have hun : D_H = DA.image inl ∪ DY.image inr := by ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [hun, card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective]
    omega
  have hD2_sub : D2 ⊆ K := by intro v hv; simp only [D2, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl; exact (eo z1).2; exact (eo z2).2
  have hD2_card : D2.card = 2 := card_pair (fun h => hz12 (eo.injective (Subtype.ext h)))
  have hsum_sdiff_eq : ∀ f : Fin aR ⊕ Fin bR → ℕ,
      (∑ v ∈ K \ D2, f v) = (∑ x ∈ univ \ DA, f (eo (inl x)).1) + (∑ y ∈ univ \ DY, f (eo (inr y)).1) := by
    intro f
    have h1 : (∑ v ∈ K \ D2, f v) = ∑ z ∈ univ \ D_H, f (eo z).1 := by
      symm; refine sum_bij (fun z _ => (eo z).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz; rw [mem_sdiff] at hz ⊢; refine ⟨(eo z).2, fun h => hz.2 ?_⟩
        simp only [D2, D_H, mem_insert, mem_singleton] at h ⊢
        rcases h with h | h; exact Or.inl (eo.injective (Subtype.ext h)); exact Or.inr (eo.injective (Subtype.ext h))
      · intro a _ b _ h; exact eo.injective (Subtype.ext h)
      · intro v hv; rw [mem_sdiff] at hv
        refine ⟨eo.symm ⟨v, hv.1⟩, mem_sdiff.mpr ⟨mem_univ _, fun h => hv.2 ?_⟩, congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv.1⟩)⟩
        simp only [D2, D_H, mem_insert, mem_singleton] at h ⊢
        rcases h with h | h
        · left; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
        · right; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
    rw [h1]
    have hdisj : Disjoint ((univ \ DA).image inl) ((univ \ DY).image inr) :=
      Finset.disjoint_left.mpr fun z ha hb => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; obtain ⟨y, _, h⟩ := mem_image.mp hb; cases h
    have hun : univ \ D_H = (univ \ DA).image inl ∪ (univ \ DY).image inr := by
      ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
    rw [hun, sum_union hdisj, sum_image (fun _ _ _ _ h => Sum.inl.inj h), sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hphi_eq_sdiff : phi2 univ uH = ∑ v ∈ K \ D2, u v := by
    have hsum_split : (∑ z : Fin s ⊕ Fin big, uH z) = (∑ z ∈ univ \ D_H, uH z) + (uH z1 + uH z2) := by
      rw [← sum_pair hz12, sum_sdiff (subset_univ D_H)]
    have hphi_val : phi2 univ uH = (∑ z : Fin s ⊕ Fin big, uH z) - (uH z1 + uH z2) := by unfold phi2; rw [hM, ← hpeq]; rfl
    have hsum_sdiff_u : (∑ z ∈ univ \ D_H, uH z) = ∑ v ∈ K \ D2, u v := by
      have h2 := hsum_sdiff_eq u
      have hdisj : Disjoint ((univ \ DA).image inl) ((univ \ DY).image inr) :=
        Finset.disjoint_left.mpr fun z ha hb => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; obtain ⟨y, _, h⟩ := mem_image.mp hb; cases h
      have hun : univ \ D_H = (univ \ DA).image inl ∪ (univ \ DY).image inr := by
        ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [h2, hun, sum_union hdisj, sum_image (fun _ _ _ _ h => Sum.inl.inj h), sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    omega
  have humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H univ := by
    have h1 : (K.card - 2) * u_min ≤ ∑ v ∈ K \ D2, u v := by
      have hc : (K \ D2).card = K.card - 2 := by rw [card_sdiff_of_subset hD2_sub, hD2_card]
      calc (K.card - 2) * u_min = ∑ _ ∈ K \ D2, u_min := by rw [sum_const, smul_eq_mul, hc]
        _ ≤ ∑ v ∈ K \ D2, u v := sum_le_sum fun v hv => hu_min v (mem_sdiff.mp hv).1
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard] at h1; omega
  have hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H univ +
      (∑ x ∈ univ \ DA, cost1 (eo (inl x)).1) + (∑ y ∈ univ \ DY, cost1 (eo (inr y)).1) + B1 := by
    have h1 := hbud1 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost1] at h1; omega
  have hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H univ +
      (∑ x ∈ univ \ DA, cost2 (eo (inl x)).1) + (∑ y ∈ univ \ DY, cost2 (eo (inr y)).1) + B2 := by
    have h1 := hbud2 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost2] at h1; omega
  refine close_case1_pair_wit hghlm htz hHb hdel2 (by omega) (by omega) hdegA hdegB
    env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY
    (fun x => hc1 _ (eo (inl x)).2) (fun y => hc1 _ (eo (inr y)).2) hmono1
    (fun x => hc2 _ (eo (inl x)).2) (fun y => hc2 _ (eo (inr y)).2) hmono2
    (fun x => hw _) (fun y => hw _)
    (by rcases hreq with rfl | ⟨v, hv, hvw⟩
        · exact Or.inl rfl
        · right; cases hz : eo.symm ⟨v, hv⟩ with
          | inl x => left; refine ⟨x, ?_⟩; have h1 : (eo (inl x)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1]
          | inr y => right; refine ⟨y, ?_⟩; have h1 : (eo (inr y)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1])
    ?_ ?_ ?_ ?_ hstA_len hstY_len hst2c_len hzh_len ?_ ?_ ?_ ?_ DA DY hdrop2 humin_lt hrhs1 hrhs2 t1 sub hchk
  · intro x1 x2 hne
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inl x1) (inl x2) (fun h => hne (Sum.inl.inj h))
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).1 rfl rfl).1
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stA hstA_chk (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h))))
      (hsideA x1 x2) (by have := hw (eo (inl x1)).1; omega) l0 (by omega) (by omega) (by omega) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro y1 y2 hne
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inr y1) (inr y2) (fun h => hne (Sum.inr.inj h))
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).2.1 rfl rfl).1
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stY hstY_chk (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h))))
      (hsideY y1 y2) (by have := hw (eo (inr y1)).1; omega) l0 (by omega) (by omega) (by omega) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro x y
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inl x) (inr y) (by simp)
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).2.2 (by simp)).1
    let l0 := (ℓ + 1) / 2
    rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · exact opp_trade_of_table hw htrade_opp oa hoa_chk hxl hyr (by have := hw (eo (inl x)).1; omega) (by have := hw (eo (inr y)).1; omega)
        (fun h => by cases h) l0 (by omega) (by omega) (by omega) (fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩)
    · have hres := opp_trade_of_table hw htrade_opp oa hoa_chk hyl hxr (by have := hw (eo (inr y)).1; omega) (by have := hw (eo (inl x)).1; omega)
        (fun h => by cases h) l0 (by omega) (by omega) (by omega) (fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
          exact ⟨Q.reverse, hQp.reverse, by simp [hQl]; omega⟩)
      exact ⟨hres.2, hres.1⟩
  · intro x y hxy
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inl x) (inr y) (by simp)
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).2.2 (by simp)).1
    let l0 := (ℓ + 1) / 2
    have hraw : w (eo (inr y)).1 ≤ oj_raw.getD (w (eo (inl x)).1) 0 ∧
        w (eo (inl x)).1 ≤ oj_raw.getD (w (eo (inr y)).1) 0 := by
      rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
      · exact opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hxl hyr (by have := hw (eo (inl x)).1; omega) (by have := hw (eo (inr y)).1; omega)
          (fun _ => (hadj _ _).mp hxy) l0 (by omega) (by omega) (by omega) (fun j hj => by
            obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩)
      · have hres := opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hyl hxr (by have := hw (eo (inr y)).1; omega) (by have := hw (eo (inl x)).1; omega)
          (fun _ => ((hadj _ _).mp hxy).symm) l0 (by omega) (by omega) (by omega) (fun j hj => by
            obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
            exact ⟨Q.reverse, hQp.reverse, by simp [hQl]; omega⟩)
        exact ⟨hres.2, hres.1⟩
    exact hoj_cap_ok x y hxy hraw.1 hraw.2
  · intro kk x1 x2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (inl x1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro kk y1 y2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (inr y1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 x1 x2 hne hta has ht2 h2t hpaths
    obtain ⟨l0, hl01, hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cA a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).1
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (inl x1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).1; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 y1 y2 hne hta has ht2 h2t hpaths
    obtain ⟨l0, hl01, hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cY a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).2
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (inr y1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).2; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
lemma close_case1_top2_box8 {aR bR aCap d delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (8 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (8 + d) d forb (w x) ∧
        w x ≤ exactMaxT (8 + d) d (fun r => forb ((8 + d - r) % (8 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel2 : 2 ≤ delta) (ha_le : aR ≤ aCap) (hb_le : bR ≤ aCap)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    {u : Fin aR ⊕ Fin bR → ℕ}
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hphiK : phi2 K u < D * bipEdgesIn R K)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (pen1 pen2 : Fin aR ⊕ Fin bR → ℕ)
    (hmono1 : checkMonoEnv W0 env1 = true) (hmono2 : checkMonoEnv W0 env2 = true)
    (hpw1 : ∀ v ∈ K, c_num ≤ u v + env1.getD (w v) 0 + pen1 v)
    (hpen1 : (∑ v ∈ K, pen1 v) ≤ B1)
    (hpw2 : ∀ v ∈ K, c_num ≤ u v + env2.getD (w v) 0 + pen2 v)
    (hpen2 : (∑ v ∈ K, pen2 v) ≤ B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (oj_ov : List ℕ) (hoj_ov_len : W0 < oj_ov.length)
    (hoj_extra : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w y ≤ oj_ov.getD (w x) W0)
    (hs_le7 : min (univ.filter fun x : Fin aR => inl x ∈ K).card
                  (univ.filter fun y : Fin bR => inr y ∈ K).card ≤ 7)
    (stA_fn stY_fn oa_fn oj_raw_fn : ℕ → List ℕ)
    (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hzh_len : ∀ kk, 1 ≤ kk → kk ≤ 7 → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk ≤ 7 → checkSameTradeTable 8 d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ 7 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 ≤ 7 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable 8 d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable 8 d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (hdwd_ok : ∀ s : ℕ, delta ≤ s → s ≤ 7 →
      W0 < (stA_fn s).length ∧ W0 < (stY_fn s).length ∧ W0 < (oa_fn s).length ∧ W0 < (oj_raw_fn s).length ∧
      checkSameTradeTable 8 d W0 (delta - 1) 1 (s - (delta - 1)) (stA_fn s) = true ∧
      checkSameTradeTable 8 d W0 (delta - 1) 1 (s - (delta - 1) + 1) (stY_fn s) = true ∧
      checkOppTradeTable 8 d W0 (delta - 1) 2 (s - (delta - 1) + 1) false (oa_fn s) = true ∧
      checkOppTradeTable 8 d W0 (delta - 1) 2 (s - (delta - 1) + 1) true (oj_raw_fn s) = true)
    (hstage_ok : ∀ s big : ℕ, delta ≤ s → s ≤ 7 → s ≤ big → big ≤ aCap →
      ∃ t1 sub, checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2
        (stA_fn s) (stY_fn s) (oa_fn s) (listMin (oj_raw_fn s) oj_ov) zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, hdegA, hdegB⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  let KA := univ.filter fun x : Fin aR => inl x ∈ K
  let KY := univ.filter fun y : Fin bR => inr y ∈ K
  change K.card = KA.card + KY.card at hKcard
  change min KA.card KY.card ≤ 7 at hs_le7
  have hKA_le : KA.card ≤ aR := (card_le_univ _).trans (by simp)
  have hKY_le : KY.card ≤ bR := (card_le_univ _).trans (by simp)
  have hphiH : phi2 univ (fun z => u (emb z).1) = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin KA.card ⊕ Fin KY.card, u (emb z).1) = ∑ v ∈ K, u v :=
      sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
        (fun _ _ _ _ h => emb.injective (Subtype.ext h))
        (fun v hv => ⟨emb.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩)
        (fun _ _ => rfl)
    have himg : (univ.offDiag.image fun p : (Fin KA.card ⊕ Fin KY.card) × _ => u (emb p.1).1 + u (emb p.2).1) =
        K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [mem_image, mem_offDiag, mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩
        simp only [emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 univ (fun z => u (emb z).1) < D * bipEdgesIn H univ := by
    rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphiK
  have hKA_ge : delta ≤ KA.card := by
    have hKY_pos : 0 < KY.card := by
      by_contra h0; have hKY0 : KY.card = 0 := by omega
      have hKA_pos : 0 < KA.card := by omega
      have h1 := hKdeg (emb (inl ⟨0, hKA_pos⟩)).1 (emb (inl ⟨0, hKA_pos⟩)).2
      rw [← hdegA ⟨0, hKA_pos⟩] at h1
      have hle : (univ.filter fun y : Fin (univ.filter fun y : Fin bR => inr y ∈ K).card => H.Adj (inl ⟨0, hKA_pos⟩) (inr y)).card ≤ KY.card := (card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    have h1 := hKdeg (emb (inr ⟨0, hKY_pos⟩)).1 (emb (inr ⟨0, hKY_pos⟩)).2
    rw [← hdegB ⟨0, hKY_pos⟩] at h1
    have hle : (univ.filter fun x : Fin (univ.filter fun x : Fin aR => inl x ∈ K).card => H.Adj (inl x) (inr ⟨0, hKY_pos⟩)).card ≤ KA.card := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hKY_ge : delta ≤ KY.card := by
    have hKA_pos : 0 < KA.card := by omega
    have h1 := hKdeg (emb (inl ⟨0, hKA_pos⟩)).1 (emb (inl ⟨0, hKA_pos⟩)).2
    rw [← hdegA ⟨0, hKA_pos⟩] at h1
    have hle : (univ.filter fun y : Fin (univ.filter fun y : Fin bR => inr y ∈ K).card => H.Adj (inl ⟨0, hKA_pos⟩) (inr y)).card ≤ KY.card := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hbud1 := fun D2 hsub hc => bud_of_pointwise_pen hpw1 hpen1 D2 hsub hc
  have hbud2 := fun D2 hsub hc => bud_of_pointwise_pen hpw2 hpen2 D2 hsub hc
  by_cases hle : KA.card ≤ KY.card
  · have hs7 : KA.card ≤ 7 := by omega
    obtain ⟨hl1, hl2, hl3, hl4, hc1', hc2', hc3', hc4'⟩ := hdwd_ok KA.card hKA_ge hs7
    obtain ⟨t1, sub, hchk⟩ := hstage_ok KA.card KY.card hKA_ge hs7 hle (by omega)
    refine close_case1_oriented8 hghlm htz hw htrade_same htrade_opp emb hadj hHb
      (fun x1 x2 => by have h1 := (hisL (inl x1)).mpr rfl; have h2 := (hisL (inl x2)).mpr rfl; rw [h1, h2])
      (fun y1 y2 => by
        have h1 : (emb (inr y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (inr y1)).mp h; cases this
        have h2 : (emb (inr y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (inr y2)).mp h; cases this
        rw [h1, h2])
      (fun x y => Or.inl ⟨(hisL (inl x)).mpr rfl, by cases h : (emb (inr y)).1 with | inl _ => exfalso; have := (hisL (inr y)).mp (by rw [h]; rfl); cases this | inr _ => rfl⟩)
      hdel2 hKA_ge hs7 hle hH2c
      (fun x => by rw [hdegA x]; exact hKdeg (emb (inl x)).1 (emb (inl x)).2)
      (fun y => by rw [hdegB y]; exact hKdeg (emb (inr y)).1 (emb (inr y)).2)
      hu_min hphiH_lt env1 B1 env2 B2
      (cost1 := fun v => env1.getD (w v) 0) (cost2 := fun v => env2.getD (w v) 0)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono1 h1 h2) (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono2 h1 h2)
      hbud1 hbud2 hreq
      (stA_fn KA.card) (stY_fn KA.card) (oa_fn KA.card) (oj_raw_fn KA.card) (listMin (oj_raw_fn KA.card) oj_ov)
      zh_tbls st2cA st2cY hl1 hl2 hl3 hl4 hc1' hc2' hc3' hc4'
      (fun x y hxy h1 h2 => by
        have hradj := (hadj (inl x) (inr y)).mp hxy
        have he1 := hoj_extra _ (emb (inl x)).2 _ (emb (inr y)).2 hradj
        have he2 := hoj_extra _ (emb (inr y)).2 _ (emb (inl x)).2 hradj.symm
        have hwx := hw (emb (inl x)).1; have hwy := hw (emb (inr y)).1
        have hlm1 := listMin_getD_le (oj_raw_fn KA.card) oj_ov (w (emb (inl x)).1) (by omega) (by omega)
        have hlm2 := listMin_getD_le (oj_raw_fn KA.card) oj_ov (w (emb (inr y)).1) (by omega) (by omega)
        have hlt1 : w (emb (inl x)).1 < (listMin (oj_raw_fn KA.card) oj_ov).length := by rw [listMin_length]; omega
        have hlt2 : w (emb (inr y)).1 < (listMin (oj_raw_fn KA.card) oj_ov).length := by rw [listMin_length]; omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2]
        rw [List.getD_eq_getElem _ _ hlt1] at hlm1; rw [List.getD_eq_getElem _ _ hlt2] at hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (inl x)).1 < (oj_raw_fn KA.card).length)] at h1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (inr y)).1 < (oj_raw_fn KA.card).length)] at h2 hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (inl x)).1 < oj_ov.length)] at he1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (inr y)).1 < oj_ov.length)] at he2 hlm2
        omega)
      (fun kk hk1 hks => hzh_len kk hk1 (by dsimp only [KA, KY] at hs7; omega)) (fun kk hk1 hks => hzh_chk kk hk1 (by dsimp only [KA, KY] at hs7; omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by dsimp only [KA, KY] at hs7; omega) h3 h4) (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by dsimp only [KA, KY] at hs7; omega) h3 h4)
      t1 sub hchk
  · have hs7 : KY.card ≤ 7 := by omega
    obtain ⟨hl1, hl2, hl3, hl4, hc1', hc2', hc3', hc4'⟩ := hdwd_ok KY.card hKY_ge hs7
    obtain ⟨t1, sub, hchk⟩ := hstage_ok KY.card KA.card hKY_ge hs7 (by omega) (by omega)
    let sw : (Fin KY.card ⊕ Fin KA.card) ≃ (Fin KA.card ⊕ Fin KY.card) := Equiv.sumComm (Fin KY.card) (Fin KA.card)
    let Hs : SimpleGraph (Fin KY.card ⊕ Fin KA.card) :=
      { Adj := fun u v => H.Adj (sw u) (sw v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
    let eo : (Fin KY.card ⊕ Fin KA.card) ≃ (K : Set (Fin aR ⊕ Fin bR)) := sw.trans emb
    have hHs_adj : ∀ u v, Hs.Adj u v ↔ R.Adj (eo u).1 (eo v).1 := fun u v => hadj (sw u) (sw v)
    have hHs_b : ∀ u v, Hs.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h; rcases hHb (sw u) (sw v) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; cases u <;> cases v <;> simp [sw] at h1 h2 ⊢
      · left; cases u <;> cases v <;> simp [sw] at h1 h2 ⊢
    have hHs2c := two_conn_of_iso eo hHs_adj hKc hK2c
    have hphiHs : phi2 univ (fun z => u (eo z).1) = phi2 univ (fun z => u (emb z).1) := by
      unfold phi2
      have hsum : (∑ z : Fin KY.card ⊕ Fin KA.card, u (eo z).1) = ∑ z : Fin KA.card ⊕ Fin KY.card, u (emb z).1 :=
        sum_bij (fun z _ => sw z) (fun _ _ => mem_univ _) (fun _ _ _ _ h => sw.injective h)
          (fun z _ => ⟨sw.symm z, mem_univ _, sw.apply_symm_apply z⟩) (fun _ _ => rfl)
      have himg : (univ.offDiag.image fun p : (Fin KY.card ⊕ Fin KA.card) × _ => u (eo p.1).1 + u (eo p.2).1) =
          univ.offDiag.image (fun p : (Fin KA.card ⊕ Fin KY.card) × _ => u (emb p.1).1 + u (emb p.2).1) := by
        ext val; simp only [mem_image, mem_offDiag, mem_univ, true_and]
        constructor
        · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨(sw z1, sw z2), fun h => hne (sw.injective h), rfl⟩
        · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨(sw.symm z1, sw.symm z2), fun h => hne (sw.symm.injective h), by simp [eo]⟩
      rw [hsum, himg]
    have hEHs : bipEdgesIn Hs univ = bipEdgesIn H univ := by
      rw [bipEdgesIn_univ_eq, bipEdgesIn_univ_eq]
      refine card_bij (fun p _ => (p.2, p.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
      · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2.symm⟩
      · intro q hq; rw [mem_filter] at hq; exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, hq.2.symm⟩, rfl⟩
    refine close_case1_oriented8 hghlm htz hw htrade_same htrade_opp eo hHs_adj hHs_b
      (fun y1 y2 => by
        have h1 : (eo (inl y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (inr y1)).mp h; cases this
        have h2 : (eo (inl y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (inr y2)).mp h; cases this
        rw [h1, h2])
      (fun x1 x2 => by
        have h1 := (hisL (inl x1)).mpr rfl; have h2 := (hisL (inl x2)).mpr rfl
        change (emb (inl x1)).1.isLeft = (emb (inl x2)).1.isLeft; rw [h1, h2])
      (fun y x => Or.inr ⟨by change (emb (inr y)).1.isRight = true; cases h : (emb (inr y)).1 with | inl _ => exfalso; have := (hisL (inr y)).mp (by rw [h]; rfl); cases this | inr _ => rfl, (hisL (inl x)).mpr rfl⟩)
      hdel2 hKY_ge hs7 (by omega) hHs2c
      (fun y => by
        have heq : (univ.filter fun x : Fin KA.card => Hs.Adj (inl y) (inr x)).card =
            (univ.filter fun x : Fin KA.card => H.Adj (inl x) (inr y)).card := by congr 1; ext x; simp [Hs, sw, adj_comm]
        rw [heq, hdegB y]; exact hKdeg (emb (inr y)).1 (emb (inr y)).2)
      (fun x => by
        have heq : (univ.filter fun y : Fin KY.card => Hs.Adj (inl y) (inr x)).card =
            (univ.filter fun y : Fin KY.card => H.Adj (inl x) (inr y)).card := by congr 1; ext y; simp [Hs, sw, adj_comm]
        rw [heq, hdegA x]; exact hKdeg (emb (inl x)).1 (emb (inl x)).2)
      hu_min (by rw [hphiHs, hEHs]; exact hphiH_lt) env1 B1 env2 B2
      (cost1 := fun v => env1.getD (w v) 0) (cost2 := fun v => env2.getD (w v) 0)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono1 h1 h2) (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono2 h1 h2)
      hbud1 hbud2 hreq
      (stA_fn KY.card) (stY_fn KY.card) (oa_fn KY.card) (oj_raw_fn KY.card) (listMin (oj_raw_fn KY.card) oj_ov)
      zh_tbls st2cA st2cY hl1 hl2 hl3 hl4 hc1' hc2' hc3' hc4'
      (fun x y hxy h1 h2 => by
        have hradj := (hHs_adj (inl x) (inr y)).mp hxy
        have he1 := hoj_extra _ (eo (inl x)).2 _ (eo (inr y)).2 hradj
        have he2 := hoj_extra _ (eo (inr y)).2 _ (eo (inl x)).2 hradj.symm
        have hwx := hw (eo (inl x)).1; have hwy := hw (eo (inr y)).1
        have hlm1 := listMin_getD_le (oj_raw_fn KY.card) oj_ov (w (eo (inl x)).1) (by omega) (by omega)
        have hlm2 := listMin_getD_le (oj_raw_fn KY.card) oj_ov (w (eo (inr y)).1) (by omega) (by omega)
        have hlt1 : w (eo (inl x)).1 < (listMin (oj_raw_fn KY.card) oj_ov).length := by rw [listMin_length]; omega
        have hlt2 : w (eo (inr y)).1 < (listMin (oj_raw_fn KY.card) oj_ov).length := by rw [listMin_length]; omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2]
        rw [List.getD_eq_getElem _ _ hlt1] at hlm1; rw [List.getD_eq_getElem _ _ hlt2] at hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (inl x)).1 < (oj_raw_fn KY.card).length)] at h1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (inr y)).1 < (oj_raw_fn KY.card).length)] at h2 hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (inl x)).1 < oj_ov.length)] at he1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (inr y)).1 < oj_ov.length)] at he2 hlm2
        omega)
      (fun kk hk1 hks => hzh_len kk hk1 (by dsimp only [KA, KY] at hs7; omega)) (fun kk hk1 hks => hzh_chk kk hk1 (by dsimp only [KA, KY] at hs7; omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by dsimp only [KA, KY] at hs7; omega) h3 h4) (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by dsimp only [KA, KY] at hs7; omega) h3 h4)
      t1 sub hchk
lemma close_case2_voss8 {aR bR : ℕ}
    (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, 5 ≤ (K.filter (R.Adj v)).card)
    (hmin8 : 8 ≤ min (univ.filter fun x : Fin aR => inl x ∈ K).card
                     (univ.filter fun y : Fin bR => inr y ∈ K).card) :
    False := by
  obtain ⟨H, emb, hadj, _, hHb, _, _, _, hdegA, hdegB⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  obtain ⟨k, hk8, hcyc⟩ := hjvz.2 8 _ _ (by omega) (by omega) (by omega) H hHb hH2c
    (fun x => by rw [hdegA x]; exact hKdeg (emb (inl x)).1 (emb (inl x)).2)
    (fun y => by rw [hdegB y]; exact hKdeg (emb (inr y)).1 (emb (inr y)).2)
  have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1, fun h => (hadj _ _).mp h⟩, fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
  exact hRf k hk8 (hcyc.trans hHR)
lemma cherry_step_3conn_8 {aR bR d W0 delta thr_w D ds shift : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (8 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 8 + d → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 8 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (8 + d) d forb (w x) ∧
        w x ≤ exactMaxT (8 + d) d (fun r => forb ((8 + d - r) % (8 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y → ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hdel3 : 3 ≤ delta) (hdel8 : delta ≤ 8)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hmin8 : 8 ≤ min (univ.filter fun x : Fin aR => inl x ∈ K).card
                     (univ.filter fun y : Fin bR => inr y ∈ K).card)
    (ch3_tbl oj_tbl : List ℕ)
    (hch3_len : W0 < ch3_tbl.length) (hoj_len : W0 < oj_tbl.length)
    (hch3_chk : checkCherry3ConnTable 8 d delta ch3_tbl = true)
    (hoj_chk : checkOppTradeTable 8 d W0 (delta - 1) 2 (9 - delta) true oj_tbl = true)
    (hch3_lt : ∀ a, thr_w ≤ a → a ≤ W0 → ch3_tbl.getD a 0 < thr_w)
    (hoj_lt : ∀ a, thr_w ≤ a → a ≤ W0 → oj_tbl.getD a 0 < thr_w)
    {u : Fin aR ⊕ Fin bR → ℕ}
    (hphi : phi2 K u < D * bipEdgesIn R K)
    (hshift : 2 * ds ≤ 14 * shift)
    (hu_ge : ∀ z ∈ K, w z < thr_w → ds + shift ≤ u z)
    (hu_E : ∀ x ∈ K, thr_w ≤ w x → shift ≤ u x + delta * ds) :
    let E := K.filter fun v => thr_w ≤ w v
    let u_new : Fin aR ⊕ Fin bR → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - shift
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - shift
      else u v - shift
    phi2 K u_new < D * bipEdgesIn R K := by
  intro E u_new
  have hK16 : 16 ≤ K.card := by obtain ⟨_, _, _, _, _, hKcard, _, _, _, _⟩ := extract_bip_sub R hRb K; omega
  have hEK : E ⊆ K := filter_subset _ _
  have hE_ind : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := fun x hx y hy hxy => by
    rw [mem_filter] at hx hy
    have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw htrade_opp hK4 hKc hK2c hdel3 hKdeg oj_tbl hoj_len hoj_chk hx.1 hy.1 hxy
    have h2 := hoj_lt (w x) hx.2 (hw x); omega
  have hN_le1 : ∀ z ∈ K, (E.filter (R.Adj z)).card ≤ 1 := by
    intro z hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (E.filter (R.Adj z)).card)
    rw [mem_filter] at hx hy
    have hx1 := mem_filter.mp hx.1; have hy1 := mem_filter.mp hy.1
    have hle := cherry_3conn_of_table hghlm hRb hRf htrade_same hK4 hK2c hK3c hdel3 hdel8 hKdeg ch3_tbl hch3_chk
      hx1.1 hy1.1 hz hxy hx.2.symm hy.2 (by have := hw x; omega)
    have hlt := hch3_lt (w x) hx1.2 (hw x); omega
  exact top2_cherry_discharge_step hEK (m := 8) (by omega) (by omega) hphi hE_ind
    (fun x hx => hKdeg x (mem_filter.mp hx).1) hN_le1 hshift
    (fun z hz hzn => hu_ge z hz (by by_contra hge; exact hzn (mem_filter.mpr ⟨hz, by omega⟩)))
    (fun x hx => hu_E x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
lemma zar_813_arith :
    ((List.range 23).all fun na =>
      (List.range 22).all fun ny =>
        let sa := min (22 - na) (ny * (ny - 1) / 6)
        let sy := min (21 - ny) (na * (na - 1) / 6)
        decide (sa + sy ≤ 24 ∧ 10 * (sa + sy) ≤ 22 * (na + ny - 2))) = true := by decide
lemma zar_813_bounds {sa sy na ny : ℕ}
    (h1 : sa + na ≤ 22) (h2 : sy + ny ≤ 21)
    (h3 : 6 * sa ≤ ny * (ny - 1)) (h4 : 6 * sy ≤ na * (na - 1)) :
    sa + sy ≤ 24 ∧ 10 * (sa + sy) ≤ 22 * (na + ny - 2) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp zar_813_arith na (List.mem_range.mpr (by omega)))
    ny (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h
  have hsa : sa ≤ min (22 - na) (ny * (ny - 1) / 6) := le_min (by omega) (by omega)
  have hsy : sy ≤ min (21 - ny) (na * (na - 1) / 6) := le_min (by omega) (by omega)
  omega
lemma zarankiewicz_step_813 {aR bR cap_N u2_min floor_N def_v sur_N : ℕ}
    (haR : aR ≤ 22) (hbR : bR ≤ 21)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w u_old : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 9 → forb r = true →
          ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (9 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT 9 1 forb (w x))
    (K : Finset (Fin aR ⊕ Fin bR)) (hK4 : 4 ≤ K.card)
    (hcap : cap_N ≤ 2)
    (hKdeg : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card)
    (hSnbr : ∀ x ∈ K, w x = 3 → ∀ y ∈ K, R.Adj x y → w y ≤ cap_N)
    (huf : u2_min ≤ floor_N)
    (hdef : ∀ v ∈ K, w v = 3 → u2_min - u_old v ≤ def_v)
    (hsur : ∀ v ∈ K, w v ≤ cap_N → floor_N + sur_N ≤ u_old v)
    (hOge : ∀ v ∈ K, w v ≠ 3 → u2_min ≤ u_old v)
    (hratio : 22 * def_v ≤ 10 * sur_N) :
    ∃ u2 : Fin aR ⊕ Fin bR → ℕ,
      (∀ v ∈ K, u2_min ≤ u2 v) ∧
      (∀ v ∈ K, w v ≠ 3 → u2 v ≤ u_old v) ∧
      (∀ v ∈ K, w v ≤ cap_N → u_old v - sur_N ≤ u2 v ∧ floor_N ≤ u2 v) ∧
      (∀ v ∈ K, w v ≠ 3 → cap_N < w v → u2 v = u_old v) ∧
      (∑ v ∈ K, (u_old v - u2 v)) ≤ 24 * def_v ∧
      phi2 K u2 ≤ phi2 K u_old := by
  let S_hi := K.filter fun v => w v = 3
  let N := K.filter fun v => w v ≤ cap_N
  have hSK : S_hi ⊆ K := filter_subset _ _
  have hNK : N ⊆ K := filter_subset _ _
  have hdisj : Disjoint S_hi N := Finset.disjoint_left.mpr fun v h1 h2 => by rw [mem_filter] at h1 h2; omega
  let SA := S_hi.filter fun v => v.isLeft
  let SY := S_hi.filter fun v => v.isRight
  let NA := N.filter fun v => v.isLeft
  let NY := N.filter fun v => v.isRight
  have hS_split : S_hi.card = SA.card + SY.card := by
    have hd : Disjoint SA SY := Finset.disjoint_left.mpr fun v h1 h2 => by rw [mem_filter] at h1 h2; cases v <;> simp at h1 h2
    have hu : S_hi = SA ∪ SY := by ext v; cases v <;> simp [SA, SY]
    rw [hu, card_union_of_disjoint hd]
  have hN_split : N.card = NA.card + NY.card := by
    have hd : Disjoint NA NY := Finset.disjoint_left.mpr fun v h1 h2 => by rw [mem_filter] at h1 h2; cases v <;> simp at h1 h2
    have hu : N = NA ∪ NY := by ext v; cases v <;> simp [NA, NY]
    rw [hu, card_union_of_disjoint hd]
  have hSA_NA : SA.card + NA.card ≤ 22 := by
    have hd : Disjoint SA NA := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj
    have hsub : SA ∪ NA ⊆ univ.image inl := by
      intro v hv; rw [mem_union] at hv
      have hl : v.isLeft = true := by rcases hv with h | h <;> exact (mem_filter.mp h).2
      cases v with | inl x => exact mem_image_of_mem _ (mem_univ x) | inr _ => cases hl
    calc SA.card + NA.card = (SA ∪ NA).card := (card_union_of_disjoint hd).symm
      _ ≤ (univ.image (inl : Fin aR → Fin aR ⊕ Fin bR)).card := card_le_card hsub
      _ ≤ aR := card_image_le.trans (by simp)
      _ ≤ 22 := haR
  have hSY_NY : SY.card + NY.card ≤ 21 := by
    have hd : Disjoint SY NY := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj
    have hsub : SY ∪ NY ⊆ univ.image inr := by
      intro v hv; rw [mem_union] at hv
      have hr : v.isRight = true := by rcases hv with h | h <;> exact (mem_filter.mp h).2
      cases v with | inr y => exact mem_image_of_mem _ (mem_univ y) | inl _ => cases hr
    calc SY.card + NY.card = (SY ∪ NY).card := (card_union_of_disjoint hd).symm
      _ ≤ (univ.image (inr : Fin bR → Fin aR ⊕ Fin bR)).card := card_le_card hsub
      _ ≤ bR := card_image_le.trans (by simp)
      _ ≤ 21 := hbR
  have hzA : 6 * SA.card ≤ NY.card * (NY.card - 1) := by
    have h := zarankiewicz_k23_bound (m := 8) (d := 1) (w0 := 3) (delta := 4) hRb htrade_same ok_k23_8_1_3 SA NY
      (fun x hx y hy => by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => by
        have hx1 := mem_filter.mp hx; have hx2 := mem_filter.mp hx1.1
        have hsub : K.filter (R.Adj x) ⊆ NY.filter (R.Adj x) := fun y hy => by
          rw [mem_filter] at hy ⊢
          have hyr : y.isRight = true := by rcases hRb x y hy.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases x <;> simp at h hx1
          exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hy.1, hSnbr x hx2.1 hx2.2 y hy.1 hy.2⟩, hyr⟩, hy.2⟩
        exact (hKdeg x hx2.1).trans (card_le_card hsub))
    have : 2 * NY.card * (NY.card - 1) = 2 * (NY.card * (NY.card - 1)) := by ring
    omega
  have hzY : 6 * SY.card ≤ NA.card * (NA.card - 1) := by
    have h := zarankiewicz_k23_bound (m := 8) (d := 1) (w0 := 3) (delta := 4) hRb htrade_same ok_k23_8_1_3 SY NA
      (fun x hx y hy => by
        have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hy).2
        cases x <;> cases y <;> simp at h1 h2 ⊢)
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => by
        have hx1 := mem_filter.mp hx; have hx2 := mem_filter.mp hx1.1
        have hsub : K.filter (R.Adj x) ⊆ NA.filter (R.Adj x) := fun y hy => by
          rw [mem_filter] at hy ⊢
          have hyl : y.isLeft = true := by rcases hRb x y hy.2 with ⟨h, _⟩ | ⟨_, h⟩; cases x <;> simp at h hx1; exact h
          exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hy.1, hSnbr x hx2.1 hx2.2 y hy.1 hy.2⟩, hyl⟩, hy.2⟩
        exact (hKdeg x hx2.1).trans (card_le_card hsub))
    have : 2 * NA.card * (NA.card - 1) = 2 * (NA.card * (NA.card - 1)) := by ring
    omega
  obtain ⟨hS_le24, hSN_rat⟩ := zar_813_bounds hSA_NA hSY_NY hzA hzY
  have hbud : S_hi.card * def_v ≤ (N.card - 2) * sur_N := by
    have h1 : 10 * (S_hi.card * def_v) = (10 * S_hi.card) * def_v := by ring
    have h2 : (10 * S_hi.card) * def_v ≤ (22 * (N.card - 2)) * def_v := Nat.mul_le_mul_right def_v (by omega)
    have h3 : (22 * (N.card - 2)) * def_v = (N.card - 2) * (22 * def_v) := by ring
    have h4 : (N.card - 2) * (22 * def_v) ≤ (N.card - 2) * (10 * sur_N) := Nat.mul_le_mul_left _ hratio
    have h5 : (N.card - 2) * (10 * sur_N) = 10 * ((N.card - 2) * sur_N) := by ring
    omega
  obtain ⟨u2, hu2_min, hu2_le, hu2_N, hu2_eq, hu2_sum, hu2_phi⟩ :=
    exists_u2_budget_jump_top2 K S_hi N hSK hNK hdisj u_old u2_min floor_N def_v sur_N huf
      (fun v hv => hdef v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
      (fun v hv => hsur v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
      (fun v hv hvn => hOge v hv (fun h => hvn (mem_filter.mpr ⟨hv, h⟩)))
      hbud (by omega)
  refine ⟨u2, hu2_min,
    fun v hv hne => hu2_le v hv (fun h => hne (mem_filter.mp h).2),
    fun v hv hle => hu2_N v hv (mem_filter.mpr ⟨hv, hle⟩),
    fun v hv hne hgt => hu2_eq v hv (fun h => hne (mem_filter.mp h).2) (fun h => by have := (mem_filter.mp h).2; omega),
    hu2_sum.trans (Nat.mul_le_mul_right def_v (by omega)), hu2_phi⟩
abbrev W2 := ℕ × ℕ × List (ℕ × ℕ × ℕ)
lemma wit_of_list_all {P : W2 → Bool}
    {wits : List W2}
    (hall : wits.all P = true)
    (lo hi big : ℕ) (hlo : lo ≤ big) (hhi : big ≤ hi)
    (hcov : (List.range (hi + 1 - lo)).all (fun i => wits.any fun w => w.1 == lo + i) = true) :
    ∃ t1 sub, P (big, t1, sub) = true := by
  have h1 := List.all_eq_true.mp hcov (big - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (big - lo) = big by omega, List.any_eq_true] at h1
  obtain ⟨⟨b, t1, sub⟩, hmem, hbeq⟩ := h1
  have hbe : b = big := beq_iff_eq.mp hbeq
  subst hbe
  exact ⟨t1, sub, List.all_eq_true.mp hall (b, t1, sub) hmem⟩
lemma ok_zh_len_1_3 (kk : ℕ) (hk1 : 1 ≤ kk) (hk7 : kk ≤ 7) :
    3 < (zhTbls_1_3.getD kk []).length ∧ kk < zhTbls_1_3.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 ∨ kk = 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_1_3 (kk : ℕ) (hk1 : 1 ≤ kk) (hk7 : kk ≤ 7) :
    sTT 8 1 3 kk 1 1 (zhTbls_1_3.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 ∨ kk = 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
lemma ok_st2c_len_1_3 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ha7 : a0 ≤ 7) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    3 < (st2cA_1_3 a0 t0).length ∧ 3 < (st2cY_1_3 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl <;> decide
  · have ht : t0 = 5 ∨ t0 = 6 ∨ t0 = 7 := by omega
    rcases ht with rfl | rfl | rfl <;> decide
lemma ok_st2c_chk_1_3 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ha7 : a0 ≤ 7) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 8 1 3 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_1_3 a0 t0) = true ∧
    sTT 8 1 3 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_1_3 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s0, s7⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s1, s8⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s8, s9⟩
    · exact ⟨s2, s10⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s10, s11⟩
    · exact ⟨s3, s12⟩
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s11, s13⟩
    · exact ⟨s12, s14⟩
    · exact ⟨s4, s15⟩
  · have ht : t0 = 5 ∨ t0 = 6 ∨ t0 = 7 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s14, s16⟩
    · exact ⟨s15, s17⟩
    · exact ⟨s5, s18⟩
lemma ok_zh_len_1_4 (kk : ℕ) (hk1 : 1 ≤ kk) (hk7 : kk ≤ 7) :
    4 < (zhTbls_1_4.getD kk []).length ∧ kk < zhTbls_1_4.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 ∨ kk = 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_1_4 (kk : ℕ) (hk1 : 1 ≤ kk) (hk7 : kk ≤ 7) :
    sTT 8 1 4 kk 1 1 (zhTbls_1_4.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 ∨ kk = 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
lemma ok_st2c_len_1_4 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ha7 : a0 ≤ 7) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    4 < (st2cA_1_4 a0 t0).length ∧ 4 < (st2cY_1_4 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl <;> decide
  · have ht : t0 = 5 ∨ t0 = 6 ∨ t0 = 7 := by omega
    rcases ht with rfl | rfl | rfl <;> decide
lemma ok_st2c_chk_1_4 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ha7 : a0 ≤ 7) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 8 1 4 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_1_4 a0 t0) = true ∧
    sTT 8 1 4 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_1_4 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s20, s27⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s21, s28⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s28, s29⟩
    · exact ⟨s22, s30⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s30, s31⟩
    · exact ⟨s23, s32⟩
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s31, s33⟩
    · exact ⟨s32, s34⟩
    · exact ⟨s24, s35⟩
  · have ht : t0 = 5 ∨ t0 = 6 ∨ t0 = 7 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s34, s36⟩
    · exact ⟨s35, s37⟩
    · exact ⟨s25, s38⟩
def stA_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 3, 2, 1]
  | 5 => [3, 3, 2, 1]
  | 6 => [3, 3, 2, 1]
  | 7 => [3, 3, 2, 1]
  | _ => [3, 3, 3, 3]
def stY_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 3, 2, 1]
  | 5 => [3, 3, 2, 1]
  | 6 => [3, 3, 2, 1]
  | 7 => [3, 3, 2, 1]
  | _ => [3, 3, 3, 3]
def oa_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 3, 3, 2]
  | 5 => [3, 3, 3, 2]
  | 6 => [3, 3, 3, 2]
  | 7 => [3, 3, 3, 2]
  | _ => [3, 3, 3, 3]
def ojRaw_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 2, 2, 0]
  | 5 => [3, 2, 2, 0]
  | 6 => [3, 3, 2, 1]
  | 7 => [3, 3, 2, 1]
  | _ => [3, 3, 3, 3]
lemma ok_dwd_1_3_4 (s : ℕ) (hs1 : 4 ≤ s) (hs7 : s ≤ 7) :
    3 < (stA_1_3_4 s).length ∧ 3 < (stY_1_3_4 s).length ∧ 3 < (oa_1_3_4 s).length ∧ 3 < (ojRaw_1_3_4 s).length ∧
    sTT 8 1 3 (4 - 1) 1 (s - (4 - 1)) (stA_1_3_4 s) = true ∧
    sTT 8 1 3 (4 - 1) 1 (s - (4 - 1) + 1) (stY_1_3_4 s) = true ∧
    oTT 8 1 3 (4 - 1) 2 (s - (4 - 1) + 1) false (oa_1_3_4 s) = true ∧
    oTT 8 1 3 (4 - 1) 2 (s - (4 - 1) + 1) true (ojRaw_1_3_4 s) = true := by
  have hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s2, s10, o0, o1⟩
  · exact ⟨by decide, by decide, by decide, by decide, s10, s11, o2, o3⟩
  · exact ⟨by decide, by decide, by decide, by decide, s11, s13, o4, o5⟩
  · exact ⟨by decide, by decide, by decide, by decide, s13, s19, o6, o7⟩
def ojOv_b813_k1 : List ℕ := [3, 3, 3, 3]
def chk_b813_k1 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 3 10000 66829 36829 0 [0, 10000, 20000, 30000] 0 [0, 10000, 20000, 30000] 0 (stA_1_3_4 s) (stY_1_3_4 s) (oa_1_3_4 s) (listMin (ojRaw_1_3_4 s) ojOv_b813_k1) zhTbls_1_3 st2cA_1_3 st2cY_1_3 w.2.1 w.2.2
lemma w0_0_b813_k1 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b813_k1 4) = true := by decide
lemma w1_0_b813_k1 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b813_k1 5) = true := by decide
lemma w2_0_b813_k1 : ([(6, 0, []), (7, 0, []), (8, 0, [])] : List W2).all (chk_b813_k1 6) = true := by decide
lemma w2_1_b813_k1 : ([(9, 0, []), (10, 0, []), (11, 0, [])] : List W2).all (chk_b813_k1 6) = true := by decide
lemma w2_2_b813_k1 : ([(12, 0, []), (13, 0, []), (14, 0, [])] : List W2).all (chk_b813_k1 6) = true := by decide
lemma w2_3_b813_k1 : ([(15, 4, []), (16, 4, []), (17, 4, [])] : List W2).all (chk_b813_k1 6) = true := by decide
lemma w2_4_b813_k1 : ([(18, 4, []), (19, 4, []), (20, 4, [])] : List W2).all (chk_b813_k1 6) = true := by decide
lemma w2_5_b813_k1 : ([(21, 4, []), (22, 4, [])] : List W2).all (chk_b813_k1 6) = true := by decide
lemma w3_0_b813_k1 : ([(7, 0, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_1_b813_k1 : ([(8, 0, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_2_b813_k1 : ([(9, 0, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_3_b813_k1 : ([(10, 0, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_4_b813_k1 : ([(11, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_5_b813_k1 : ([(12, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_6_b813_k1 : ([(13, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_7_b813_k1 : ([(14, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_8_b813_k1 : ([(15, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_9_b813_k1 : ([(16, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_10_b813_k1 : ([(17, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_11_b813_k1 : ([(18, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_12_b813_k1 : ([(19, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_13_b813_k1 : ([(20, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_14_b813_k1 : ([(21, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma w3_15_b813_k1 : ([(22, 4, [])] : List W2).all (chk_b813_k1 7) = true := by decide
lemma ok_stage_b813_k1 (s big : ℕ) (hs1 : 4 ≤ s) (hs7 : s ≤ 7) (hsb : s ≤ big) (hba : big ≤ 22) :
    ∃ t1 sub, chk_b813_k1 s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact wit_of_list_all w0_0_b813_k1 4 22 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b813_k1 5 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 8
    · exact wit_of_list_all w2_0_b813_k1 6 8 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 11
      · exact wit_of_list_all w2_1_b813_k1 9 11 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 14
        · exact wit_of_list_all w2_2_b813_k1 12 14 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 17
          · exact wit_of_list_all w2_3_b813_k1 15 17 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 20
            · exact wit_of_list_all w2_4_b813_k1 18 20 big (by omega) hch_4 (by decide)
            ·
              exact wit_of_list_all w2_5_b813_k1 21 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 7
    · exact wit_of_list_all w3_0_b813_k1 7 7 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 8
      · exact wit_of_list_all w3_1_b813_k1 8 8 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 9
        · exact wit_of_list_all w3_2_b813_k1 9 9 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 10
          · exact wit_of_list_all w3_3_b813_k1 10 10 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 11
            · exact wit_of_list_all w3_4_b813_k1 11 11 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 12
              · exact wit_of_list_all w3_5_b813_k1 12 12 big (by omega) hch_5 (by decide)
              ·
                by_cases hch_6 : big ≤ 13
                · exact wit_of_list_all w3_6_b813_k1 13 13 big (by omega) hch_6 (by decide)
                ·
                  by_cases hch_7 : big ≤ 14
                  · exact wit_of_list_all w3_7_b813_k1 14 14 big (by omega) hch_7 (by decide)
                  ·
                    by_cases hch_8 : big ≤ 15
                    · exact wit_of_list_all w3_8_b813_k1 15 15 big (by omega) hch_8 (by decide)
                    ·
                      by_cases hch_9 : big ≤ 16
                      · exact wit_of_list_all w3_9_b813_k1 16 16 big (by omega) hch_9 (by decide)
                      ·
                        by_cases hch_10 : big ≤ 17
                        · exact wit_of_list_all w3_10_b813_k1 17 17 big (by omega) hch_10 (by decide)
                        ·
                          by_cases hch_11 : big ≤ 18
                          · exact wit_of_list_all w3_11_b813_k1 18 18 big (by omega) hch_11 (by decide)
                          ·
                            by_cases hch_12 : big ≤ 19
                            · exact wit_of_list_all w3_12_b813_k1 19 19 big (by omega) hch_12 (by decide)
                            ·
                              by_cases hch_13 : big ≤ 20
                              · exact wit_of_list_all w3_13_b813_k1 20 20 big (by omega) hch_13 (by decide)
                              ·
                                by_cases hch_14 : big ≤ 21
                                · exact wit_of_list_all w3_14_b813_k1 21 21 big (by omega) hch_14 (by decide)
                                ·
                                  exact wit_of_list_all w3_15_b813_k1 22 22 big (by omega) (by omega) (by decide)
def stA_1_3_5 (s : ℕ) : List ℕ := match s with
  | 5 => [3, 3, 2, 1]
  | 6 => [3, 3, 2, 1]
  | 7 => [3, 3, 2, 1]
  | _ => [3, 3, 3, 3]
def stY_1_3_5 (s : ℕ) : List ℕ := match s with
  | 5 => [3, 3, 2, 1]
  | 6 => [3, 3, 2, 1]
  | 7 => [3, 3, 2, 1]
  | _ => [3, 3, 3, 3]
def oa_1_3_5 (s : ℕ) : List ℕ := match s with
  | 5 => [3, 2, 2, 0]
  | 6 => [3, 2, 2, 0]
  | 7 => [3, 2, 2, 0]
  | _ => [3, 3, 3, 3]
def ojRaw_1_3_5 (s : ℕ) : List ℕ := match s with
  | 5 => [3, 2, 2, 0]
  | 6 => [3, 2, 2, 0]
  | 7 => [3, 2, 2, 0]
  | _ => [3, 3, 3, 3]
lemma ok_dwd_1_3_5 (s : ℕ) (hs1 : 5 ≤ s) (hs7 : s ≤ 7) :
    3 < (stA_1_3_5 s).length ∧ 3 < (stY_1_3_5 s).length ∧ 3 < (oa_1_3_5 s).length ∧ 3 < (ojRaw_1_3_5 s).length ∧
    sTT 8 1 3 (5 - 1) 1 (s - (5 - 1)) (stA_1_3_5 s) = true ∧
    sTT 8 1 3 (5 - 1) 1 (s - (5 - 1) + 1) (stY_1_3_5 s) = true ∧
    oTT 8 1 3 (5 - 1) 2 (s - (5 - 1) + 1) false (oa_1_3_5 s) = true ∧
    oTT 8 1 3 (5 - 1) 2 (s - (5 - 1) + 1) true (ojRaw_1_3_5 s) = true := by
  have hs : s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s3, s12, o8, o9⟩
  · exact ⟨by decide, by decide, by decide, by decide, s12, s14, o10, o11⟩
  · exact ⟨by decide, by decide, by decide, by decide, s14, s16, o12, o13⟩
def ojOv_b813_k2 : List ℕ := [3, 3, 3, 3]
def chk_b813_k2 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 3 10000 66829 40001 0 [6979, 16979, 20000, 26828] 0 [0, 10000, 20000, 26828] 76128 (stA_1_3_5 s) (stY_1_3_5 s) (oa_1_3_5 s) (listMin (ojRaw_1_3_5 s) ojOv_b813_k2) zhTbls_1_3 st2cA_1_3 st2cY_1_3 w.2.1 w.2.2
lemma w0_0_b813_k2 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b813_k2 5) = true := by decide
lemma w1_0_b813_k2 : ([(6, 0, []), (7, 0, []), (8, 0, [])] : List W2).all (chk_b813_k2 6) = true := by decide
lemma w1_1_b813_k2 : ([(9, 0, []), (10, 0, []), (11, 0, [])] : List W2).all (chk_b813_k2 6) = true := by decide
lemma w1_2_b813_k2 : ([(12, 0, []), (13, 0, []), (14, 0, [])] : List W2).all (chk_b813_k2 6) = true := by decide
lemma w1_3_b813_k2 : ([(15, 5, []), (16, 5, []), (17, 5, [])] : List W2).all (chk_b813_k2 6) = true := by decide
lemma w1_4_b813_k2 : ([(18, 5, []), (19, 5, []), (20, 5, [])] : List W2).all (chk_b813_k2 6) = true := by decide
lemma w1_5_b813_k2 : ([(21, 5, []), (22, 5, [])] : List W2).all (chk_b813_k2 6) = true := by decide
lemma w2_0_b813_k2 : ([(7, 0, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_1_b813_k2 : ([(8, 0, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_2_b813_k2 : ([(9, 0, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_3_b813_k2 : ([(10, 0, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_4_b813_k2 : ([(11, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_5_b813_k2 : ([(12, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_6_b813_k2 : ([(13, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_7_b813_k2 : ([(14, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_8_b813_k2 : ([(15, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_9_b813_k2 : ([(16, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_10_b813_k2 : ([(17, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_11_b813_k2 : ([(18, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_12_b813_k2 : ([(19, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_13_b813_k2 : ([(20, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_14_b813_k2 : ([(21, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma w2_15_b813_k2 : ([(22, 5, [])] : List W2).all (chk_b813_k2 7) = true := by decide
lemma ok_stage_b813_k2 (s big : ℕ) (hs1 : 5 ≤ s) (hs7 : s ≤ 7) (hsb : s ≤ big) (hba : big ≤ 22) :
    ∃ t1 sub, chk_b813_k2 s (big, t1, sub) = true := by
  have hs : s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl
  · exact wit_of_list_all w0_0_b813_k2 5 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 8
    · exact wit_of_list_all w1_0_b813_k2 6 8 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 11
      · exact wit_of_list_all w1_1_b813_k2 9 11 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 14
        · exact wit_of_list_all w1_2_b813_k2 12 14 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 17
          · exact wit_of_list_all w1_3_b813_k2 15 17 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 20
            · exact wit_of_list_all w1_4_b813_k2 18 20 big (by omega) hch_4 (by decide)
            ·
              exact wit_of_list_all w1_5_b813_k2 21 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 7
    · exact wit_of_list_all w2_0_b813_k2 7 7 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 8
      · exact wit_of_list_all w2_1_b813_k2 8 8 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 9
        · exact wit_of_list_all w2_2_b813_k2 9 9 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 10
          · exact wit_of_list_all w2_3_b813_k2 10 10 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 11
            · exact wit_of_list_all w2_4_b813_k2 11 11 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 12
              · exact wit_of_list_all w2_5_b813_k2 12 12 big (by omega) hch_5 (by decide)
              ·
                by_cases hch_6 : big ≤ 13
                · exact wit_of_list_all w2_6_b813_k2 13 13 big (by omega) hch_6 (by decide)
                ·
                  by_cases hch_7 : big ≤ 14
                  · exact wit_of_list_all w2_7_b813_k2 14 14 big (by omega) hch_7 (by decide)
                  ·
                    by_cases hch_8 : big ≤ 15
                    · exact wit_of_list_all w2_8_b813_k2 15 15 big (by omega) hch_8 (by decide)
                    ·
                      by_cases hch_9 : big ≤ 16
                      · exact wit_of_list_all w2_9_b813_k2 16 16 big (by omega) hch_9 (by decide)
                      ·
                        by_cases hch_10 : big ≤ 17
                        · exact wit_of_list_all w2_10_b813_k2 17 17 big (by omega) hch_10 (by decide)
                        ·
                          by_cases hch_11 : big ≤ 18
                          · exact wit_of_list_all w2_11_b813_k2 18 18 big (by omega) hch_11 (by decide)
                          ·
                            by_cases hch_12 : big ≤ 19
                            · exact wit_of_list_all w2_12_b813_k2 19 19 big (by omega) hch_12 (by decide)
                            ·
                              by_cases hch_13 : big ≤ 20
                              · exact wit_of_list_all w2_13_b813_k2 20 20 big (by omega) hch_13 (by decide)
                              ·
                                by_cases hch_14 : big ≤ 21
                                · exact wit_of_list_all w2_14_b813_k2 21 21 big (by omega) hch_14 (by decide)
                                ·
                                  exact wit_of_list_all w2_15_b813_k2 22 22 big (by omega) (by omega) (by decide)
def stA_1_4_3 (s : ℕ) : List ℕ := match s with
  | 3 => [4, 3, 2, 1, 0]
  | 4 => [4, 4, 4, 4, 3]
  | 5 => [4, 4, 4, 4, 3]
  | 6 => [4, 4, 4, 4, 3]
  | 7 => [4, 4, 4, 4, 3]
  | _ => [4, 4, 4, 4, 4]
def stY_1_4_3 (s : ℕ) : List ℕ := match s with
  | 3 => [4, 4, 4, 4, 3]
  | 4 => [4, 4, 4, 4, 3]
  | 5 => [4, 4, 4, 4, 3]
  | 6 => [4, 4, 4, 4, 3]
  | 7 => [4, 4, 4, 4, 3]
  | _ => [4, 4, 4, 4, 4]
def oa_1_4_3 (s : ℕ) : List ℕ := match s with
  | 3 => [4, 4, 3, 2, 1]
  | 4 => [4, 4, 3, 2, 1]
  | 5 => [4, 4, 3, 3, 1]
  | 6 => [4, 4, 4, 3, 2]
  | 7 => [4, 4, 4, 3, 2]
  | _ => [4, 4, 4, 4, 4]
def ojRaw_1_4_3 (s : ℕ) : List ℕ := match s with
  | 3 => [4, 2, 2, 0, 0]
  | 4 => [4, 2, 2, 0, 0]
  | 5 => [4, 3, 3, 3, 0]
  | 6 => [4, 4, 4, 3, 2]
  | 7 => [4, 4, 4, 3, 2]
  | _ => [4, 4, 4, 4, 4]
lemma ok_dwd_1_4_3 (s : ℕ) (hs1 : 3 ≤ s) (hs7 : s ≤ 7) :
    4 < (stA_1_4_3 s).length ∧ 4 < (stY_1_4_3 s).length ∧ 4 < (oa_1_4_3 s).length ∧ 4 < (ojRaw_1_4_3 s).length ∧
    sTT 8 1 4 (3 - 1) 1 (s - (3 - 1)) (stA_1_4_3 s) = true ∧
    sTT 8 1 4 (3 - 1) 1 (s - (3 - 1) + 1) (stY_1_4_3 s) = true ∧
    oTT 8 1 4 (3 - 1) 2 (s - (3 - 1) + 1) false (oa_1_4_3 s) = true ∧
    oTT 8 1 4 (3 - 1) 2 (s - (3 - 1) + 1) true (ojRaw_1_4_3 s) = true := by
  have hs : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s21, s28, o14, o15⟩
  · exact ⟨by decide, by decide, by decide, by decide, s28, s29, o16, o17⟩
  · exact ⟨by decide, by decide, by decide, by decide, s29, s39, o18, o19⟩
  · exact ⟨by decide, by decide, by decide, by decide, s39, s40, o20, o21⟩
  · exact ⟨by decide, by decide, by decide, by decide, s40, s41, o22, o23⟩
def ojOv_b814_br2b_k1 : List ℕ := [4, 4, 4, 3, 2]
def chk_b814_br2b_k1 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 s) (stY_1_4_3 s) (oa_1_4_3 s) (listMin (ojRaw_1_4_3 s) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 w.2.1 w.2.2
lemma w0_0_b814_br2b_k1 : ([(3, 0, []), (4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b814_br2b_k1 3) = true := by decide
lemma w1_0_b814_br2b_k1 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b814_br2b_k1 4) = true := by decide
lemma w2_0_b814_br2b_k1 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 3, []), (14, 3, []), (15, 3, []), (16, 3, []), (17, 3, []), (18, 3, []), (19, 3, []), (20, 3, []), (21, 3, []), (22, 3, [])] : List W2).all (chk_b814_br2b_k1 5) = true := by decide
lemma w3_0_b814_br2b_k1 : ([(6, 0, []), (7, 0, []), (8, 3, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by decide
lemma w3_1_b814_br2b_k1 : ([(9, 3, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by decide
lemma w3_2_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 10 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_2_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 10 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_2_b814_br2b_k1 : ([(10, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_2_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_2_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w3_3_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 11 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_3_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 2).all fun ib => checkCase1PairCell 6 11 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_3_b814_br2b_k1 : ([(11, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_3_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_3_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w3_4_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 12 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_4_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 3).all fun ib => checkCase1PairCell 6 12 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_4_b814_br2b_k1 : ([(12, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_4_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_4_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w3_5_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 13 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_5_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 4).all fun ib => checkCase1PairCell 6 13 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_5_b814_br2b_k1 : ([(13, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_5_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_5_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w3_6_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 14 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_6_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 5).all fun ib => checkCase1PairCell 6 14 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_6_b814_br2b_k1 : ([(14, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_6_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_6_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w3_7_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 15 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_7_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 15 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_7_b814_br2b_k1 : ([(15, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_7_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_7_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w3_8_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 16 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_8_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 16 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_8_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 16 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_8_b814_br2b_k1 : ([(16, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_8_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_8_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_8_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w3_9_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 17 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_9_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 17 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_9_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 2).all fun ib => checkCase1PairCell 6 17 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_9_b814_br2b_k1 : ([(17, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_9_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_9_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_9_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w3_10_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 18 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_10_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 18 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_10_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 3).all fun ib => checkCase1PairCell 6 18 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_10_b814_br2b_k1 : ([(18, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_10_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_10_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_10_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w3_11_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 19 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_11_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 19 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_11_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 4).all fun ib => checkCase1PairCell 6 19 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_11_b814_br2b_k1 : ([(19, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_11_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_11_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_11_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w3_12_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 20 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_12_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 20 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_12_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 5).all fun ib => checkCase1PairCell 6 20 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_12_b814_br2b_k1 : ([(20, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_12_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_12_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_12_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w3_13_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 21 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_13_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 21 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_13_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 21 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_13_b814_br2b_k1 : ([(21, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_13_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_13_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_13_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w3_14_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w3_14_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w3_14_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (16 + ib)) = true := by decide
lemma w3_14_b814_br2b_k1_c3 : ((List.range 3).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 6) (stY_1_4_3 6) (oa_1_4_3 6) (listMin (ojRaw_1_4_3 6) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (22 + ib)) = true := by decide
lemma w3_14_b814_br2b_k1 : ([(22, 4, [])] : List W2).all (chk_b814_br2b_k1 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_14_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 16
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_14_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
      rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
    ·
      by_cases hrb2 : b1 < 22
      · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_14_b814_br2b_k1_c2 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
        rw [show 4 + (a1 - 4) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
      ·
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp w3_14_b814_br2b_k1_c3 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 22) (List.mem_range.mpr (by omega))
        rw [show 4 + (a1 - 4) = a1 by omega, show 22 + (b1 - 22) = b1 by omega] at h1; exact h1
lemma w4_0_b814_br2b_k1_c0 : ((List.range 4).all fun ia => (List.range 4).all fun ib => checkCase1PairCell 7 7 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w4_0_b814_br2b_k1 : ([(7, 4, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_0_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
  rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
lemma w4_1_b814_br2b_k1_c0 : ((List.range 4).all fun ia => (List.range 5).all fun ib => checkCase1PairCell 7 8 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w4_1_b814_br2b_k1 : ([(8, 4, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_1_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
  rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
lemma w4_2_b814_br2b_k1_c0 : ((List.range 4).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 9 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w4_2_b814_br2b_k1 : ([(9, 4, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_2_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
  rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
lemma w4_3_b814_br2b_k1_c0 : ((List.range 4).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 10 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (4 + ib)) = true := by decide
lemma w4_3_b814_br2b_k1_c1 : ((List.range 4).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 10 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 4 [] (4 + ia) (10 + ib)) = true := by decide
lemma w4_3_b814_br2b_k1 : ([(10, 4, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 10
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_3_b814_br2b_k1_c0 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 4) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 4 + (b1 - 4) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_3_b814_br2b_k1_c1 (a1 - 4) (List.mem_range.mpr (by omega))) (b1 - 10) (List.mem_range.mpr (by omega))
    rw [show 4 + (a1 - 4) = a1 by omega, show 10 + (b1 - 10) = b1 by omega] at h1; exact h1
lemma w4_4_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 11 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_4_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 11 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_4_b814_br2b_k1 : ([(11, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_4_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_4_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
lemma w4_5_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 12 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_5_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 2).all fun ib => checkCase1PairCell 7 12 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_5_b814_br2b_k1 : ([(12, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_5_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_5_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
lemma w4_6_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 13 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_6_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 3).all fun ib => checkCase1PairCell 7 13 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_6_b814_br2b_k1 : ([(13, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_6_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_6_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
lemma w4_7_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 14 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_7_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 4).all fun ib => checkCase1PairCell 7 14 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_7_b814_br2b_k1 : ([(14, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_7_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_7_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
lemma w4_8_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 15 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_8_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 5).all fun ib => checkCase1PairCell 7 15 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_8_b814_br2b_k1 : ([(15, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_8_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_8_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
lemma w4_9_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 16 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_9_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 16 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_9_b814_br2b_k1 : ([(16, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_9_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_9_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
lemma w4_10_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 17 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_10_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 17 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_10_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 17 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (17 + ib)) = true := by decide
lemma w4_10_b814_br2b_k1 : ([(17, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_10_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 17
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_10_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_10_b814_br2b_k1_c2 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w4_11_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 18 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_11_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 18 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_11_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 2).all fun ib => checkCase1PairCell 7 18 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (17 + ib)) = true := by decide
lemma w4_11_b814_br2b_k1 : ([(18, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_11_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 17
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_11_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_11_b814_br2b_k1_c2 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w4_12_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 19 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_12_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 19 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_12_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 3).all fun ib => checkCase1PairCell 7 19 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (17 + ib)) = true := by decide
lemma w4_12_b814_br2b_k1 : ([(19, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_12_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 17
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_12_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_12_b814_br2b_k1_c2 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w4_13_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 20 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_13_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 20 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_13_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 4).all fun ib => checkCase1PairCell 7 20 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (17 + ib)) = true := by decide
lemma w4_13_b814_br2b_k1 : ([(20, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_13_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 17
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_13_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_13_b814_br2b_k1_c2 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w4_14_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 21 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_14_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 21 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_14_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 5).all fun ib => checkCase1PairCell 7 21 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (17 + ib)) = true := by decide
lemma w4_14_b814_br2b_k1 : ([(21, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_14_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 17
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_14_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_14_b814_br2b_k1_c2 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w4_15_b814_br2b_k1_c0 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (5 + ib)) = true := by decide
lemma w4_15_b814_br2b_k1_c1 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (11 + ib)) = true := by decide
lemma w4_15_b814_br2b_k1_c2 : ((List.range 3).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 22 3 4 10000 66829 26829 4 [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (stA_1_4_3 7) (stY_1_4_3 7) (oa_1_4_3 7) (listMin (ojRaw_1_4_3 7) ojOv_b814_br2b_k1) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [] (5 + ia) (17 + ib)) = true := by decide
lemma w4_15_b814_br2b_k1 : ([(22, 5, [])] : List W2).all (chk_b814_br2b_k1 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k1]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 11
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_15_b814_br2b_k1_c0 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 5) (List.mem_range.mpr (by omega))
    rw [show 5 + (a1 - 5) = a1 by omega, show 5 + (b1 - 5) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 17
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_15_b814_br2b_k1_c1 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 11) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 11 + (b1 - 11) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w4_15_b814_br2b_k1_c2 (a1 - 5) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 5 + (a1 - 5) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma ok_stage_b814_br2b_k1 (s big : ℕ) (hs1 : 3 ≤ s) (hs7 : s ≤ 7) (hsb : s ≤ big) (hba : big ≤ 22) :
    ∃ t1 sub, chk_b814_br2b_k1 s (big, t1, sub) = true := by
  have hs : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact wit_of_list_all w0_0_b814_br2b_k1 3 22 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b814_br2b_k1 4 22 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w2_0_b814_br2b_k1 5 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 8
    · exact wit_of_list_all w3_0_b814_br2b_k1 6 8 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 9
      · exact wit_of_list_all w3_1_b814_br2b_k1 9 9 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 10
        · exact wit_of_list_all w3_2_b814_br2b_k1 10 10 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 11
          · exact wit_of_list_all w3_3_b814_br2b_k1 11 11 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 12
            · exact wit_of_list_all w3_4_b814_br2b_k1 12 12 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 13
              · exact wit_of_list_all w3_5_b814_br2b_k1 13 13 big (by omega) hch_5 (by decide)
              ·
                by_cases hch_6 : big ≤ 14
                · exact wit_of_list_all w3_6_b814_br2b_k1 14 14 big (by omega) hch_6 (by decide)
                ·
                  by_cases hch_7 : big ≤ 15
                  · exact wit_of_list_all w3_7_b814_br2b_k1 15 15 big (by omega) hch_7 (by decide)
                  ·
                    by_cases hch_8 : big ≤ 16
                    · exact wit_of_list_all w3_8_b814_br2b_k1 16 16 big (by omega) hch_8 (by decide)
                    ·
                      by_cases hch_9 : big ≤ 17
                      · exact wit_of_list_all w3_9_b814_br2b_k1 17 17 big (by omega) hch_9 (by decide)
                      ·
                        by_cases hch_10 : big ≤ 18
                        · exact wit_of_list_all w3_10_b814_br2b_k1 18 18 big (by omega) hch_10 (by decide)
                        ·
                          by_cases hch_11 : big ≤ 19
                          · exact wit_of_list_all w3_11_b814_br2b_k1 19 19 big (by omega) hch_11 (by decide)
                          ·
                            by_cases hch_12 : big ≤ 20
                            · exact wit_of_list_all w3_12_b814_br2b_k1 20 20 big (by omega) hch_12 (by decide)
                            ·
                              by_cases hch_13 : big ≤ 21
                              · exact wit_of_list_all w3_13_b814_br2b_k1 21 21 big (by omega) hch_13 (by decide)
                              ·
                                exact wit_of_list_all w3_14_b814_br2b_k1 22 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 7
    · exact wit_of_list_all w4_0_b814_br2b_k1 7 7 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 8
      · exact wit_of_list_all w4_1_b814_br2b_k1 8 8 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 9
        · exact wit_of_list_all w4_2_b814_br2b_k1 9 9 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 10
          · exact wit_of_list_all w4_3_b814_br2b_k1 10 10 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 11
            · exact wit_of_list_all w4_4_b814_br2b_k1 11 11 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 12
              · exact wit_of_list_all w4_5_b814_br2b_k1 12 12 big (by omega) hch_5 (by decide)
              ·
                by_cases hch_6 : big ≤ 13
                · exact wit_of_list_all w4_6_b814_br2b_k1 13 13 big (by omega) hch_6 (by decide)
                ·
                  by_cases hch_7 : big ≤ 14
                  · exact wit_of_list_all w4_7_b814_br2b_k1 14 14 big (by omega) hch_7 (by decide)
                  ·
                    by_cases hch_8 : big ≤ 15
                    · exact wit_of_list_all w4_8_b814_br2b_k1 15 15 big (by omega) hch_8 (by decide)
                    ·
                      by_cases hch_9 : big ≤ 16
                      · exact wit_of_list_all w4_9_b814_br2b_k1 16 16 big (by omega) hch_9 (by decide)
                      ·
                        by_cases hch_10 : big ≤ 17
                        · exact wit_of_list_all w4_10_b814_br2b_k1 17 17 big (by omega) hch_10 (by decide)
                        ·
                          by_cases hch_11 : big ≤ 18
                          · exact wit_of_list_all w4_11_b814_br2b_k1 18 18 big (by omega) hch_11 (by decide)
                          ·
                            by_cases hch_12 : big ≤ 19
                            · exact wit_of_list_all w4_12_b814_br2b_k1 19 19 big (by omega) hch_12 (by decide)
                            ·
                              by_cases hch_13 : big ≤ 20
                              · exact wit_of_list_all w4_13_b814_br2b_k1 20 20 big (by omega) hch_13 (by decide)
                              ·
                                by_cases hch_14 : big ≤ 21
                                · exact wit_of_list_all w4_14_b814_br2b_k1 21 21 big (by omega) hch_14 (by decide)
                                ·
                                  exact wit_of_list_all w4_15_b814_br2b_k1 22 22 big (by omega) (by omega) (by decide)
def stA_1_4_4 (s : ℕ) : List ℕ := match s with
  | 4 => [4, 3, 2, 1, 0]
  | 5 => [4, 3, 2, 1, 0]
  | 6 => [4, 3, 2, 1, 0]
  | 7 => [4, 3, 2, 1, 0]
  | _ => [4, 4, 4, 4, 4]
def stY_1_4_4 (s : ℕ) : List ℕ := match s with
  | 4 => [4, 3, 2, 1, 0]
  | 5 => [4, 3, 2, 1, 0]
  | 6 => [4, 3, 2, 1, 0]
  | 7 => [4, 3, 2, 1, 0]
  | _ => [4, 4, 4, 4, 4]
def oa_1_4_4 (s : ℕ) : List ℕ := match s with
  | 4 => [4, 4, 3, 2, 1]
  | 5 => [4, 4, 3, 2, 1]
  | 6 => [4, 4, 3, 2, 1]
  | 7 => [4, 4, 3, 2, 1]
  | _ => [4, 4, 4, 4, 4]
def ojRaw_1_4_4 (s : ℕ) : List ℕ := match s with
  | 4 => [4, 2, 2, 0, 0]
  | 5 => [4, 2, 2, 0, 0]
  | 6 => [4, 3, 2, 1, 0]
  | 7 => [4, 3, 2, 1, 0]
  | _ => [4, 4, 4, 4, 4]
lemma ok_dwd_1_4_4 (s : ℕ) (hs1 : 4 ≤ s) (hs7 : s ≤ 7) :
    4 < (stA_1_4_4 s).length ∧ 4 < (stY_1_4_4 s).length ∧ 4 < (oa_1_4_4 s).length ∧ 4 < (ojRaw_1_4_4 s).length ∧
    sTT 8 1 4 (4 - 1) 1 (s - (4 - 1)) (stA_1_4_4 s) = true ∧
    sTT 8 1 4 (4 - 1) 1 (s - (4 - 1) + 1) (stY_1_4_4 s) = true ∧
    oTT 8 1 4 (4 - 1) 2 (s - (4 - 1) + 1) false (oa_1_4_4 s) = true ∧
    oTT 8 1 4 (4 - 1) 2 (s - (4 - 1) + 1) true (ojRaw_1_4_4 s) = true := by
  have hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s22, s30, o24, o25⟩
  · exact ⟨by decide, by decide, by decide, by decide, s30, s31, o26, o27⟩
  · exact ⟨by decide, by decide, by decide, by decide, s31, s33, o28, o29⟩
  · exact ⟨by decide, by decide, by decide, by decide, s33, s42, o30, o31⟩
def ojOv_b814_br2b_k2 : List ℕ := [4, 4, 4, 4, 4]
def chk_b814_br2b_k2 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 4 10000 66669 30029 0 [1120, 11120, 21120, 30000, 36640] 0 [1120, 11120, 21120, 30000, 36640] 0 (stA_1_4_4 s) (stY_1_4_4 s) (oa_1_4_4 s) (listMin (ojRaw_1_4_4 s) ojOv_b814_br2b_k2) zhTbls_1_4 st2cA_1_4 st2cY_1_4 w.2.1 w.2.2
lemma w0_0_b814_br2b_k2 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b814_br2b_k2 4) = true := by decide
lemma w1_0_b814_br2b_k2 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b814_br2b_k2 5) = true := by decide
lemma w2_0_b814_br2b_k2 : ([(6, 0, []), (7, 0, []), (8, 0, [])] : List W2).all (chk_b814_br2b_k2 6) = true := by decide
lemma w2_1_b814_br2b_k2 : ([(9, 0, []), (10, 0, []), (11, 0, [])] : List W2).all (chk_b814_br2b_k2 6) = true := by decide
lemma w2_2_b814_br2b_k2 : ([(12, 0, []), (13, 4, []), (14, 4, [])] : List W2).all (chk_b814_br2b_k2 6) = true := by decide
lemma w2_3_b814_br2b_k2 : ([(15, 4, []), (16, 4, []), (17, 4, [])] : List W2).all (chk_b814_br2b_k2 6) = true := by decide
lemma w2_4_b814_br2b_k2 : ([(18, 4, []), (19, 4, []), (20, 4, [])] : List W2).all (chk_b814_br2b_k2 6) = true := by decide
lemma w2_5_b814_br2b_k2 : ([(21, 4, []), (22, 4, [])] : List W2).all (chk_b814_br2b_k2 6) = true := by decide
lemma w3_0_b814_br2b_k2 : ([(7, 0, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_1_b814_br2b_k2 : ([(8, 0, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_2_b814_br2b_k2 : ([(9, 0, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_3_b814_br2b_k2 : ([(10, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_4_b814_br2b_k2 : ([(11, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_5_b814_br2b_k2 : ([(12, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_6_b814_br2b_k2 : ([(13, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_7_b814_br2b_k2 : ([(14, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_8_b814_br2b_k2 : ([(15, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_9_b814_br2b_k2 : ([(16, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_10_b814_br2b_k2 : ([(17, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_11_b814_br2b_k2 : ([(18, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_12_b814_br2b_k2 : ([(19, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_13_b814_br2b_k2 : ([(20, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_14_b814_br2b_k2 : ([(21, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma w3_15_b814_br2b_k2 : ([(22, 4, [])] : List W2).all (chk_b814_br2b_k2 7) = true := by decide
lemma ok_stage_b814_br2b_k2 (s big : ℕ) (hs1 : 4 ≤ s) (hs7 : s ≤ 7) (hsb : s ≤ big) (hba : big ≤ 22) :
    ∃ t1 sub, chk_b814_br2b_k2 s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact wit_of_list_all w0_0_b814_br2b_k2 4 22 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b814_br2b_k2 5 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 8
    · exact wit_of_list_all w2_0_b814_br2b_k2 6 8 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 11
      · exact wit_of_list_all w2_1_b814_br2b_k2 9 11 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 14
        · exact wit_of_list_all w2_2_b814_br2b_k2 12 14 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 17
          · exact wit_of_list_all w2_3_b814_br2b_k2 15 17 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 20
            · exact wit_of_list_all w2_4_b814_br2b_k2 18 20 big (by omega) hch_4 (by decide)
            ·
              exact wit_of_list_all w2_5_b814_br2b_k2 21 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 7
    · exact wit_of_list_all w3_0_b814_br2b_k2 7 7 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 8
      · exact wit_of_list_all w3_1_b814_br2b_k2 8 8 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 9
        · exact wit_of_list_all w3_2_b814_br2b_k2 9 9 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 10
          · exact wit_of_list_all w3_3_b814_br2b_k2 10 10 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 11
            · exact wit_of_list_all w3_4_b814_br2b_k2 11 11 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 12
              · exact wit_of_list_all w3_5_b814_br2b_k2 12 12 big (by omega) hch_5 (by decide)
              ·
                by_cases hch_6 : big ≤ 13
                · exact wit_of_list_all w3_6_b814_br2b_k2 13 13 big (by omega) hch_6 (by decide)
                ·
                  by_cases hch_7 : big ≤ 14
                  · exact wit_of_list_all w3_7_b814_br2b_k2 14 14 big (by omega) hch_7 (by decide)
                  ·
                    by_cases hch_8 : big ≤ 15
                    · exact wit_of_list_all w3_8_b814_br2b_k2 15 15 big (by omega) hch_8 (by decide)
                    ·
                      by_cases hch_9 : big ≤ 16
                      · exact wit_of_list_all w3_9_b814_br2b_k2 16 16 big (by omega) hch_9 (by decide)
                      ·
                        by_cases hch_10 : big ≤ 17
                        · exact wit_of_list_all w3_10_b814_br2b_k2 17 17 big (by omega) hch_10 (by decide)
                        ·
                          by_cases hch_11 : big ≤ 18
                          · exact wit_of_list_all w3_11_b814_br2b_k2 18 18 big (by omega) hch_11 (by decide)
                          ·
                            by_cases hch_12 : big ≤ 19
                            · exact wit_of_list_all w3_12_b814_br2b_k2 19 19 big (by omega) hch_12 (by decide)
                            ·
                              by_cases hch_13 : big ≤ 20
                              · exact wit_of_list_all w3_13_b814_br2b_k2 20 20 big (by omega) hch_13 (by decide)
                              ·
                                by_cases hch_14 : big ≤ 21
                                · exact wit_of_list_all w3_14_b814_br2b_k2 21 21 big (by omega) hch_14 (by decide)
                                ·
                                  exact wit_of_list_all w3_15_b814_br2b_k2 22 22 big (by omega) (by omega) (by decide)
def stA_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4, 3, 2, 1, 0]
  | 6 => [4, 3, 2, 1, 0]
  | 7 => [4, 3, 2, 1, 0]
  | _ => [4, 4, 4, 4, 4]
def stY_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4, 3, 2, 1, 0]
  | 6 => [4, 3, 2, 1, 0]
  | 7 => [4, 3, 2, 1, 0]
  | _ => [4, 4, 4, 4, 4]
def oa_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4, 2, 2, 0, 0]
  | 6 => [4, 2, 2, 0, 0]
  | 7 => [4, 2, 2, 0, 0]
  | _ => [4, 4, 4, 4, 4]
def ojRaw_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4, 2, 2, 0, 0]
  | 6 => [4, 2, 2, 0, 0]
  | 7 => [4, 2, 2, 0, 0]
  | _ => [4, 4, 4, 4, 4]
lemma ok_dwd_1_4_5 (s : ℕ) (hs1 : 5 ≤ s) (hs7 : s ≤ 7) :
    4 < (stA_1_4_5 s).length ∧ 4 < (stY_1_4_5 s).length ∧ 4 < (oa_1_4_5 s).length ∧ 4 < (ojRaw_1_4_5 s).length ∧
    sTT 8 1 4 (5 - 1) 1 (s - (5 - 1)) (stA_1_4_5 s) = true ∧
    sTT 8 1 4 (5 - 1) 1 (s - (5 - 1) + 1) (stY_1_4_5 s) = true ∧
    oTT 8 1 4 (5 - 1) 2 (s - (5 - 1) + 1) false (oa_1_4_5 s) = true ∧
    oTT 8 1 4 (5 - 1) 2 (s - (5 - 1) + 1) true (ojRaw_1_4_5 s) = true := by
  have hs : s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s23, s32, o32, o33⟩
  · exact ⟨by decide, by decide, by decide, by decide, s32, s34, o34, o35⟩
  · exact ⟨by decide, by decide, by decide, by decide, s34, s36, o36, o37⟩
def ojOv_b814_br2b_k3 : List ℕ := [4, 1, 0, 0, 0]
def chk_b814_br2b_k3 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 s) (stY_1_4_5 s) (oa_1_4_5 s) (listMin (ojRaw_1_4_5 s) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 w.2.1 w.2.2
lemma w0_0_b814_br2b_k3 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, []), (17, 0, []), (18, 0, []), (19, 0, []), (20, 0, []), (21, 0, []), (22, 0, [])] : List W2).all (chk_b814_br2b_k3 5) = true := by decide
lemma w1_0_b814_br2b_k3 : ([(6, 0, []), (7, 0, []), (8, 0, [])] : List W2).all (chk_b814_br2b_k3 6) = true := by decide
lemma w1_1_b814_br2b_k3 : ([(9, 0, []), (10, 0, []), (11, 0, [])] : List W2).all (chk_b814_br2b_k3 6) = true := by decide
lemma w1_2_b814_br2b_k3 : ([(12, 0, []), (13, 0, []), (14, 0, [])] : List W2).all (chk_b814_br2b_k3 6) = true := by decide
lemma w1_3_b814_br2b_k3 : ([(15, 5, []), (16, 5, []), (17, 5, [])] : List W2).all (chk_b814_br2b_k3 6) = true := by decide
lemma w1_4_b814_br2b_k3 : ([(18, 5, []), (19, 5, []), (20, 5, [])] : List W2).all (chk_b814_br2b_k3 6) = true := by decide
lemma w1_5_b814_br2b_k3 : ([(21, 5, []), (22, 5, [])] : List W2).all (chk_b814_br2b_k3 6) = true := by decide
lemma w2_0_b814_br2b_k3 : ([(7, 0, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_1_b814_br2b_k3 : ([(8, 0, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_2_b814_br2b_k3 : ([(9, 0, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_3_b814_br2b_k3 : ([(10, 0, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_4_b814_br2b_k3 : ([(11, 5, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_5_b814_br2b_k3 : ([(12, 5, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_6_b814_br2b_k3 : ([(13, 5, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by decide
lemma w2_7_b814_br2b_k3_c0 : ((List.range 1).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 7 14 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 7 [] (7 + ia) (7 + ib)) = true := by decide
lemma w2_7_b814_br2b_k3_c1 : ((List.range 1).all fun ia => (List.range 2).all fun ib => checkCase1PairCell 7 14 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 7 [] (7 + ia) (13 + ib)) = true := by decide
lemma w2_7_b814_br2b_k3 : ([(14, 7, [])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 13
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_7_b814_br2b_k3_c0 (a1 - 7) (List.mem_range.mpr (by omega))) (b1 - 7) (List.mem_range.mpr (by omega))
    rw [show 7 + (a1 - 7) = a1 by omega, show 7 + (b1 - 7) = b1 by omega] at h1; exact h1
  ·
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_7_b814_br2b_k3_c1 (a1 - 7) (List.mem_range.mpr (by omega))) (b1 - 13) (List.mem_range.mpr (by omega))
    rw [show 7 + (a1 - 7) = a1 by omega, show 13 + (b1 - 13) = b1 by omega] at h1; exact h1
lemma w2_8_b814_br2b_k3_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 15 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [(7, 15, 7)] (7 + ia) (15 + ib)) = true := by decide
lemma w2_8_b814_br2b_k3 : ([(15, 5, [(7, 15, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_8_b814_br2b_k3_c0 (a1 - 7) (List.mem_range.mpr (by omega))) (b1 - 15) (List.mem_range.mpr (by omega))
  rw [show 7 + (a1 - 7) = a1 by omega, show 15 + (b1 - 15) = b1 by omega] at h1; exact h1
lemma w2_9_b814_br2b_k3_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 16 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [(7, 16, 7)] (7 + ia) (16 + ib)) = true := by decide
lemma w2_9_b814_br2b_k3 : ([(16, 5, [(7, 16, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_9_b814_br2b_k3_c0 (a1 - 7) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
  rw [show 7 + (a1 - 7) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w2_10_b814_br2b_k3_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 17 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 5 [(7, 17, 7)] (7 + ia) (17 + ib)) = true := by decide
lemma w2_10_b814_br2b_k3 : ([(17, 5, [(7, 17, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_10_b814_br2b_k3_c0 (a1 - 7) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
  rw [show 7 + (a1 - 7) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w2_11_b814_br2b_k3_c0 : ((List.range 2).all fun ia => (List.range 11).all fun ib => checkCase1PairCell 7 18 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 17, 7), (7, 18, 7)] (6 + ia) (6 + ib)) = true := by decide
lemma w2_11_b814_br2b_k3_c1 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 18 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 17, 7), (7, 18, 7)] (6 + ia) (17 + ib)) = true := by decide
lemma w2_11_b814_br2b_k3_c2 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 18 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 17, 7), (7, 18, 7)] (6 + ia) (18 + ib)) = true := by decide
lemma w2_11_b814_br2b_k3 : ([(18, 6, [(7, 17, 7), (7, 18, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 17
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_11_b814_br2b_k3_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
    rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 18
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_11_b814_br2b_k3_c1 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_11_b814_br2b_k3_c2 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 18) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 18 + (b1 - 18) = b1 by omega] at h1; exact h1
lemma w2_12_b814_br2b_k3_c0 : ((List.range 2).all fun ia => (List.range 12).all fun ib => checkCase1PairCell 7 19 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7)] (6 + ia) (6 + ib)) = true := by decide
lemma w2_12_b814_br2b_k3_c1 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 19 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7)] (6 + ia) (18 + ib)) = true := by decide
lemma w2_12_b814_br2b_k3_c2 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 19 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7)] (6 + ia) (19 + ib)) = true := by decide
lemma w2_12_b814_br2b_k3 : ([(19, 6, [(7, 18, 7), (7, 19, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 18
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_12_b814_br2b_k3_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
    rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 19
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_12_b814_br2b_k3_c1 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 18) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 18 + (b1 - 18) = b1 by omega] at h1; exact h1
    ·
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_12_b814_br2b_k3_c2 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 19) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 19 + (b1 - 19) = b1 by omega] at h1; exact h1
lemma w2_13_b814_br2b_k3_c0 : ((List.range 2).all fun ia => (List.range 12).all fun ib => checkCase1PairCell 7 20 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7), (7, 20, 7)] (6 + ia) (6 + ib)) = true := by decide
lemma w2_13_b814_br2b_k3_c1 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 20 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7), (7, 20, 7)] (6 + ia) (18 + ib)) = true := by decide
lemma w2_13_b814_br2b_k3_c2 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 20 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7), (7, 20, 7)] (6 + ia) (19 + ib)) = true := by decide
lemma w2_13_b814_br2b_k3_c3 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 20 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 18, 7), (7, 19, 7), (7, 20, 7)] (6 + ia) (20 + ib)) = true := by decide
lemma w2_13_b814_br2b_k3 : ([(20, 6, [(7, 18, 7), (7, 19, 7), (7, 20, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 18
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_13_b814_br2b_k3_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
    rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 19
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_13_b814_br2b_k3_c1 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 18) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 18 + (b1 - 18) = b1 by omega] at h1; exact h1
    ·
      by_cases hrb2 : b1 < 20
      · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_13_b814_br2b_k3_c2 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 19) (List.mem_range.mpr (by omega))
        rw [show 6 + (a1 - 6) = a1 by omega, show 19 + (b1 - 19) = b1 by omega] at h1; exact h1
      ·
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_13_b814_br2b_k3_c3 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 20) (List.mem_range.mpr (by omega))
        rw [show 6 + (a1 - 6) = a1 by omega, show 20 + (b1 - 20) = b1 by omega] at h1; exact h1
lemma w2_14_b814_br2b_k3_c0 : ((List.range 2).all fun ia => (List.range 13).all fun ib => checkCase1PairCell 7 21 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7)] (6 + ia) (6 + ib)) = true := by decide
lemma w2_14_b814_br2b_k3_c1 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 21 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7)] (6 + ia) (19 + ib)) = true := by decide
lemma w2_14_b814_br2b_k3_c2 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 21 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7)] (6 + ia) (20 + ib)) = true := by decide
lemma w2_14_b814_br2b_k3_c3 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 21 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7)] (6 + ia) (21 + ib)) = true := by decide
lemma w2_14_b814_br2b_k3 : ([(21, 6, [(7, 19, 7), (7, 20, 7), (7, 21, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 19
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_14_b814_br2b_k3_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
    rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 20
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_14_b814_br2b_k3_c1 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 19) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 19 + (b1 - 19) = b1 by omega] at h1; exact h1
    ·
      by_cases hrb2 : b1 < 21
      · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_14_b814_br2b_k3_c2 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 20) (List.mem_range.mpr (by omega))
        rw [show 6 + (a1 - 6) = a1 by omega, show 20 + (b1 - 20) = b1 by omega] at h1; exact h1
      ·
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_14_b814_br2b_k3_c3 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 21) (List.mem_range.mpr (by omega))
        rw [show 6 + (a1 - 6) = a1 by omega, show 21 + (b1 - 21) = b1 by omega] at h1; exact h1
lemma w2_15_b814_br2b_k3_c0 : ((List.range 2).all fun ia => (List.range 13).all fun ib => checkCase1PairCell 7 22 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7), (7, 22, 7)] (6 + ia) (6 + ib)) = true := by decide
lemma w2_15_b814_br2b_k3_c1 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 22 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7), (7, 22, 7)] (6 + ia) (19 + ib)) = true := by decide
lemma w2_15_b814_br2b_k3_c2 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 22 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7), (7, 22, 7)] (6 + ia) (20 + ib)) = true := by decide
lemma w2_15_b814_br2b_k3_c3 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 22 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7), (7, 22, 7)] (6 + ia) (21 + ib)) = true := by decide
lemma w2_15_b814_br2b_k3_c4 : ((List.range 2).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 7 22 5 4 10000 66295 40001 0 [11887, 11887, 21120, 26294, 26294] 0 [3733, 11120, 21120, 26294, 26294] 88944 (stA_1_4_5 7) (stY_1_4_5 7) (oa_1_4_5 7) (listMin (ojRaw_1_4_5 7) ojOv_b814_br2b_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 6 [(7, 19, 7), (7, 20, 7), (7, 21, 7), (7, 22, 7)] (6 + ia) (22 + ib)) = true := by decide
lemma w2_15_b814_br2b_k3 : ([(22, 6, [(7, 19, 7), (7, 20, 7), (7, 21, 7), (7, 22, 7)])] : List W2).all (chk_b814_br2b_k3 7) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b814_br2b_k3]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  by_cases hrb0 : b1 < 19
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_15_b814_br2b_k3_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
    rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
  ·
    by_cases hrb1 : b1 < 20
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_15_b814_br2b_k3_c1 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 19) (List.mem_range.mpr (by omega))
      rw [show 6 + (a1 - 6) = a1 by omega, show 19 + (b1 - 19) = b1 by omega] at h1; exact h1
    ·
      by_cases hrb2 : b1 < 21
      · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_15_b814_br2b_k3_c2 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 20) (List.mem_range.mpr (by omega))
        rw [show 6 + (a1 - 6) = a1 by omega, show 20 + (b1 - 20) = b1 by omega] at h1; exact h1
      ·
        by_cases hrb3 : b1 < 22
        · have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_15_b814_br2b_k3_c3 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 21) (List.mem_range.mpr (by omega))
          rw [show 6 + (a1 - 6) = a1 by omega, show 21 + (b1 - 21) = b1 by omega] at h1; exact h1
        ·
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp w2_15_b814_br2b_k3_c4 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 22) (List.mem_range.mpr (by omega))
          rw [show 6 + (a1 - 6) = a1 by omega, show 22 + (b1 - 22) = b1 by omega] at h1; exact h1
lemma ok_stage_b814_br2b_k3 (s big : ℕ) (hs1 : 5 ≤ s) (hs7 : s ≤ 7) (hsb : s ≤ big) (hba : big ≤ 22) :
    ∃ t1 sub, chk_b814_br2b_k3 s (big, t1, sub) = true := by
  have hs : s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl
  · exact wit_of_list_all w0_0_b814_br2b_k3 5 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 8
    · exact wit_of_list_all w1_0_b814_br2b_k3 6 8 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 11
      · exact wit_of_list_all w1_1_b814_br2b_k3 9 11 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 14
        · exact wit_of_list_all w1_2_b814_br2b_k3 12 14 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 17
          · exact wit_of_list_all w1_3_b814_br2b_k3 15 17 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 20
            · exact wit_of_list_all w1_4_b814_br2b_k3 18 20 big (by omega) hch_4 (by decide)
            ·
              exact wit_of_list_all w1_5_b814_br2b_k3 21 22 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 7
    · exact wit_of_list_all w2_0_b814_br2b_k3 7 7 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 8
      · exact wit_of_list_all w2_1_b814_br2b_k3 8 8 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 9
        · exact wit_of_list_all w2_2_b814_br2b_k3 9 9 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 10
          · exact wit_of_list_all w2_3_b814_br2b_k3 10 10 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 11
            · exact wit_of_list_all w2_4_b814_br2b_k3 11 11 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 12
              · exact wit_of_list_all w2_5_b814_br2b_k3 12 12 big (by omega) hch_5 (by decide)
              ·
                by_cases hch_6 : big ≤ 13
                · exact wit_of_list_all w2_6_b814_br2b_k3 13 13 big (by omega) hch_6 (by decide)
                ·
                  by_cases hch_7 : big ≤ 14
                  · exact wit_of_list_all w2_7_b814_br2b_k3 14 14 big (by omega) hch_7 (by decide)
                  ·
                    by_cases hch_8 : big ≤ 15
                    · exact wit_of_list_all w2_8_b814_br2b_k3 15 15 big (by omega) hch_8 (by decide)
                    ·
                      by_cases hch_9 : big ≤ 16
                      · exact wit_of_list_all w2_9_b814_br2b_k3 16 16 big (by omega) hch_9 (by decide)
                      ·
                        by_cases hch_10 : big ≤ 17
                        · exact wit_of_list_all w2_10_b814_br2b_k3 17 17 big (by omega) hch_10 (by decide)
                        ·
                          by_cases hch_11 : big ≤ 18
                          · exact wit_of_list_all w2_11_b814_br2b_k3 18 18 big (by omega) hch_11 (by decide)
                          ·
                            by_cases hch_12 : big ≤ 19
                            · exact wit_of_list_all w2_12_b814_br2b_k3 19 19 big (by omega) hch_12 (by decide)
                            ·
                              by_cases hch_13 : big ≤ 20
                              · exact wit_of_list_all w2_13_b814_br2b_k3 20 20 big (by omega) hch_13 (by decide)
                              ·
                                by_cases hch_14 : big ≤ 21
                                · exact wit_of_list_all w2_14_b814_br2b_k3 21 21 big (by omega) hch_14 (by decide)
                                ·
                                  exact wit_of_list_all w2_15_b814_br2b_k3 22 22 big (by omega) (by omega) (by decide)
def ojc2_1_3_4 : List ℕ := [3, 3, 2, 1]
lemma ok_ojc2_1_3_4 : oTT 8 1 3 (4 - 1) 2 (9 - 4) true ojc2_1_3_4 = true :=
  cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
def ojc2_1_4_3 : List ℕ := [4, 4, 4, 3, 2]
lemma ok_ojc2_1_4_3 : oTT 8 1 4 (3 - 1) 2 (9 - 3) true ojc2_1_4_3 = true :=
  cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
def ojc2_1_4_4 : List ℕ := [4, 3, 2, 1, 0]
lemma ok_ojc2_1_4_4 : oTT 8 1 4 (4 - 1) 2 (9 - 4) true ojc2_1_4_4 = true :=
  cOT _ _ _ _ _ _ _ df_8_1 _ cov_8_1 (by decide)
lemma close_core_8_1_3 {aR bR : ℕ} (haR : aR ≤ 22) (hbR : bR ≤ 21) (hn3 : 3 ≤ aR + bR)
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 3)
    (hphi0 : phi2 univ (fun v => 66829 - 10000 * w v) < 10000 * bipEdgesIn R univ)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 9 → forb r = true → ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (9 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 9 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 9 → forb r = true → ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (9 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 9 1 forb (w x) ∧ w x ≤ exactMaxT 9 1 (fun r => forb ((9 - r) % 9)) (w y)) : False := by
  let u1 : Fin aR ⊕ Fin bR → ℕ := fun v => 66829 - 10000 * w v
  obtain ⟨K1, _, hK14, hK1c, hK12c, _, hK1phi, hK1deg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 36829) (by omega) (by omega) univ (by simp; omega) u1
      (fun v _ => by dsimp only [u1]; have := hw v; omega) hphi0
  have hdeg4 : ∀ v ∈ K1, 4 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1deg v hv; omega
  by_cases hs1 : min (univ.filter fun x : Fin aR => inl x ∈ K1).card
                     (univ.filter fun y : Fin bR => inr y ∈ K1).card ≤ 7
  · exact close_case1_top2_box8 (aCap := 22) (d := 1) (delta := 4) (W0 := 3) (D := 10000) (c_num := 66829) (u_min := 36829) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK14 hK1c hK12c (by omega) haR (by omega) hdeg4
      (fun v _ => by dsimp only [u1]; have := hw v; omega) hK1phi
      [0, 10000, 20000, 30000] 0 [0, 10000, 20000, 30000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
      (fun v _ => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
      (fun v _ => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
      (Or.inl rfl) ojOv_b813_k1 (by decide) (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp [ojOv_b813_k1] <;> omega)
      hs1 stA_1_3_4 stY_1_3_4 oa_1_3_4 ojRaw_1_3_4 zhTbls_1_3 st2cA_1_3 st2cY_1_3
      ok_zh_len_1_3 ok_zh_chk_1_3 ok_st2c_len_1_3 ok_st2c_chk_1_3 ok_dwd_1_3_4 ok_stage_b813_k1
  · have hSnbr : ∀ x ∈ K1, w x = 3 → ∀ y ∈ K1, R.Adj x y → w y ≤ 1 := fun x hx hwx y hy hxy => by
      have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw hopp hK14 hK1c hK12c (by omega) hdeg4 ojc2_1_3_4 (by decide) ok_ojc2_1_3_4 hx hy hxy
      rw [hwx] at h1; exact h1
    obtain ⟨u2, hu2_min, hu2_le, hu2_N, hu2_eq, hu2_sum, hu2_phi⟩ :=
      zarankiewicz_step_813 haR hbR hRb hsame K1 hK14 (u_old := u1) (cap_N := 1) (u2_min := 40001) (floor_N := 40001) (def_v := 3172) (sur_N := 6979)
        (by omega) hdeg4 hSnbr (by omega)
        (fun v _ h3 => by dsimp only [u1]; rw [h3])
        (fun v _ h1 => by dsimp only [u1]; interval_cases w v <;> simp <;> omega)
        (fun v _ hne => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega)
        (by omega)
    have hphi2 : phi2 K1 u2 < 10000 * bipEdgesIn R K1 := lt_of_le_of_lt hu2_phi hK1phi
    obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, _, hK2phi, hK2deg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 40001) (by omega) (by omega) K1 (by omega) u2 hu2_min hphi2
    have hdeg5 : ∀ v ∈ K2, 5 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
    by_cases hs2 : min (univ.filter fun x : Fin aR => inl x ∈ K2).card
                       (univ.filter fun y : Fin bR => inr y ∈ K2).card ≤ 7
    · exact close_case1_top2_box8 (aCap := 22) (d := 1) (delta := 5) (W0 := 3) (D := 10000) (c_num := 66829) (u_min := 40001) (req_max := 0)
        hghlm htz hRb hw hsame hopp hK24 hK2c hK22c (by omega) haR (by omega) hdeg5
        (fun v hv => hu2_min v (hK2sub hv)) hK2phi
        [6979, 16979, 20000, 26828] 0 [0, 10000, 20000, 26828] 76128 (fun _ => 0) (fun v => u1 v - u2 v) (by decide) (by decide)
        (fun v hv => by
          have hv1 := hK2sub hv; have hwm := hu2_min v hv1; have h := hw v
          by_cases h3 : w v = 3
          · rw [h3]; simp; omega
          · by_cases h1 : w v ≤ 1
            · have hN := (hu2_N v hv1 h1).1; dsimp only [u1] at hN; interval_cases w v <;> simp <;> omega
            · have hE := hu2_eq v hv1 h3 (by omega); dsimp only [u1] at hE; interval_cases w v <;> simp <;> omega)
        (by simp)
        (fun v hv => by
          have hv1 := hK2sub hv; have hwm := hu2_min v hv1; have h := hw v
          by_cases h3 : w v = 3
          · rw [h3]; simp; omega
          · dsimp only [u1]; interval_cases w v <;> simp <;> omega)
        ((sum_le_sum_of_subset hK2sub).trans (hu2_sum.trans (by omega)))
        (Or.inl rfl) ojOv_b813_k2 (by decide) (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp [ojOv_b813_k2] <;> omega)
        hs2 stA_1_3_5 stY_1_3_5 oa_1_3_5 ojRaw_1_3_5 zhTbls_1_3 st2cA_1_3 st2cY_1_3
        ok_zh_len_1_3 ok_zh_chk_1_3 ok_st2c_len_1_3 ok_st2c_chk_1_3 ok_dwd_1_3_5 ok_stage_b813_k2
    · exact close_case2_voss8 hjvz hRb hRf hK2c hK22c hdeg5 (by omega)
lemma close_814_branch_tail
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 22 ⊕ Fin 21)} {w : Fin 22 ⊕ Fin 21 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 4)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 9 → forb r = true → ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (9 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 9 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 9 → forb r = true → ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (9 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 9 1 forb (w x) ∧ w x ≤ exactMaxT 9 1 (fun r => forb ((9 - r) % 9)) (w y))
    (c1 ds1 sh1 c2 u2_min ds2 sh2 c3 cap_N def_v sur_N B : ℕ)
    (Lo1 Lo2 env2 Lo3 env3 e1_3 e2_3 : List ℕ)
    (hc2 : c2 = c1 - sh1) (hc3 : c3 = c2 - sh2)
    (hsh1 : ds1 ≤ 7 * sh1) (hsh2 : ds2 ≤ 7 * sh2) (hu2m : 30000 ≤ u2_min)
    (hcap : cap_N ≤ 1) (hrat : 22 * def_v ≤ 10 * sur_N) (hB : 24 * def_v ≤ B)
    (hLo1_def : ∀ a ≤ 4, Lo1.getD a 0 = c1 - 10000 * a)
    (hch1 : checkCherryTrans 4 4 2 3 ds1 sh1 Lo1 [0, 10000, 20000, 30000, 40000] Lo2 env2 = true)
    (hch2 : checkCherryTrans 4 4 0 4 ds2 sh2 Lo2 env2 Lo3 env3 = true)
    (hLo2_min : checkLoMin 4 u2_min Lo2 = true) (hmono2 : checkMonoEnv 4 env2 = true)
    (hmono31 : checkMonoEnv 4 e1_3 = true) (hmono32 : checkMonoEnv 4 e2_3 = true)
    (hL3_def : 40001 - Lo3.getD 3 0 ≤ def_v)
    (hL3_sur : ∀ a ≤ cap_N, 40001 + sur_N ≤ Lo3.getD a 0)
    (hL3_ge : ∀ a ≤ 4, a ≠ 3 → 40001 ≤ Lo3.getD a 0)
    (he1_3_N : ∀ a ≤ cap_N, env3.getD a 0 + sur_N ≤ e1_3.getD a 0)
    (he1_3_O : ∀ a ≤ 4, a ≠ 3 → cap_N < a → env3.getD a 0 ≤ e1_3.getD a 0)
    (he1_3_3 : c3 ≤ 40001 + e1_3.getD 3 0)
    (he2_3_O : ∀ a ≤ 4, a ≠ 3 → env3.getD a 0 ≤ e2_3.getD a 0)
    (he2_3_3 : c3 ≤ 40001 + e2_3.getD 3 0)
    (K1 : Finset (Fin 22 ⊕ Fin 21)) (hK14 : 4 ≤ K1.card)
    (hK1c : (R.induce (K1 : Set (Fin 22 ⊕ Fin 21))).Connected)
    (hK12c : ∀ x : (K1 : Set (Fin 22 ⊕ Fin 21)), ((R.induce (K1 : Set (Fin 22 ⊕ Fin 21))).induce {z | z ≠ x}).Connected)
    (hK13c : ∀ x y : (K1 : Set (Fin 22 ⊕ Fin 21)), x ≠ y → ((R.induce (K1 : Set (Fin 22 ⊕ Fin 21))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hdeg3 : ∀ v ∈ K1, 3 ≤ (K1.filter (R.Adj v)).card)
    (hK1phi : phi2 K1 (fun v => c1 - 10000 * w v) < 10000 * bipEdgesIn R K1)
    (hs1 : ¬ min (univ.filter fun x : Fin 22 => inl x ∈ K1).card (univ.filter fun y : Fin 21 => inr y ∈ K1).card ≤ 7)
    (ojOv_k2 ojOv_k3 : List ℕ) (hoj2_len : 4 < ojOv_k2.length) (hoj3_len : 4 < ojOv_k3.length)
    (hoj2_all : ∀ a ≤ 4, ojOv_k2.getD a 4 = 4)
    (hSnbr_k2 : ∀ K2 : Finset (Fin 22 ⊕ Fin 21), K2 ⊆ K1 → 4 ≤ K2.card →
      (R.induce (K2 : Set (Fin 22 ⊕ Fin 21))).Connected →
      (∀ x : (K2 : Set (Fin 22 ⊕ Fin 21)), ((R.induce (K2 : Set (Fin 22 ⊕ Fin 21))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K2, 4 ≤ (K2.filter (R.Adj v)).card) →
      (∀ x ∈ K2, w x = 3 → ∀ y ∈ K2, R.Adj x y → w y ≤ cap_N) ∧
      (∀ x ∈ K2, ∀ y ∈ K2, R.Adj x y → w y ≤ ojOv_k3.getD (w x) 4))
    (hst2 : ∀ s big : ℕ, 4 ≤ s → s ≤ 7 → s ≤ big → big ≤ 22 →
      ∃ t1 sub, checkCase1PairWit s big 4 4 10000 c2 u2_min 0 env2 0 env2 0
        (stA_1_4_4 s) (stY_1_4_4 s) (oa_1_4_4 s) (listMin (ojRaw_1_4_4 s) ojOv_k2) zhTbls_1_4 st2cA_1_4 st2cY_1_4 t1 sub = true)
    (hst3 : ∀ s big : ℕ, 5 ≤ s → s ≤ 7 → s ≤ big → big ≤ 22 →
      ∃ t1 sub, checkCase1PairWit s big 5 4 10000 c3 40001 0 e1_3 0 e2_3 B
        (stA_1_4_5 s) (stY_1_4_5 s) (oa_1_4_5 s) (listMin (ojRaw_1_4_5 s) ojOv_k3) zhTbls_1_4 st2cA_1_4 st2cY_1_4 t1 sub = true) :
    False := by
  let u1 : Fin 22 ⊕ Fin 21 → ℕ := fun v => c1 - 10000 * w v
  have hLo1 : ∀ v ∈ K1, Lo1.getD (w v) 0 ≤ u1 v := fun v _ => by dsimp only [u1]; rw [hLo1_def (w v) (hw v)]
  have hpw1 : ∀ v ∈ K1, c1 ≤ u1 v + [0, 10000, 20000, 30000, 40000].getD (w v) 0 + 0 := fun v _ => by
    dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega
  have hoj1 : ∀ x ∈ K1, 4 ≤ w x → ∀ y ∈ K1, R.Adj x y → w y ≤ 2 := fun x hx hwx y hy hxy => by
    have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw hopp hK14 hK1c hK12c (by omega) hdeg3 ojc2_1_4_3 (by decide) ok_ojc2_1_4_3 hx hy hxy
    have := hw x; have hx4 : w x = 4 := (by omega); rw [hx4] at h1; exact h1
  obtain ⟨hLo2, hpw2, huge2, huE2⟩ := cherry_inv_transfer (W0 := 4) (thr := 4) (ojmax := 2) (delta := 3) (ds := ds1) (sh := sh1)
    (Lo := Lo1) (env := [0, 10000, 20000, 30000, 40000]) (Lo2 := Lo2) (env2 := env2) (pen := fun _ => 0)
    (fun v _ => hw v) hLo1 hpw1 hoj1 hch1
  have hphi2 := cherry_step_3conn_8 (d := 1) (W0 := 4) (delta := 3) (thr_w := 4) (D := 10000) (ds := ds1) (shift := sh1)
    hghlm hRb hRf hw hsame hopp hK14 hK1c hK12c hK13c (by omega) (by omega) hdeg3 (by omega)
    [4, 4, 4, 3, 2] ojc2_1_4_3 (by decide) (by decide) ok_ch3_0 ok_ojc2_1_4_3
    (fun a ha1 ha2 => by interval_cases a; decide) (fun a ha1 ha2 => by interval_cases a; decide)
    hK1phi (by omega) huge2 huE2
  let E1 := K1.filter fun v => 4 ≤ w v
  let u2 : Fin 22 ⊕ Fin 21 → ℕ := fun v =>
    if v ∈ E1 then u1 v + 3 * ds1 - sh1 else if (E1.filter (R.Adj v)).Nonempty then u1 v - ds1 - sh1 else u1 v - sh1
  obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, hK23c, hK2phi, hK2deg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := u2_min) (by omega) (by omega) K1 (by omega) u2
      (fun v hv => (u_min_of_checkLoMin hLo2_min (hw v)).trans (hLo2 v hv)) hphi2
  have hdeg4 : ∀ v ∈ K2, 4 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
  by_cases hs2 : min (univ.filter fun x : Fin 22 => inl x ∈ K2).card
                     (univ.filter fun y : Fin 21 => inr y ∈ K2).card ≤ 7
  · exact close_case1_top2_box8 (aCap := 22) (d := 1) (delta := 4) (W0 := 4) (D := 10000) (c_num := c2) (u_min := u2_min) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK24 hK2c hK22c (by omega) (by omega) (by omega) hdeg4
      (fun v hv => (u_min_of_checkLoMin hLo2_min (hw v)).trans (hLo2 v (hK2sub hv))) hK2phi
      env2 0 env2 0 (fun _ => 0) (fun _ => 0) hmono2 hmono2
      (fun v hv => by rw [hc2]; exact hpw2 v (hK2sub hv)) (by simp)
      (fun v hv => by rw [hc2]; exact hpw2 v (hK2sub hv)) (by simp)
      (Or.inl rfl) ojOv_k2 hoj2_len (fun x _ y _ _ => by rw [hoj2_all (w x) (hw x)]; exact hw y)
      hs2 stA_1_4_4 stY_1_4_4 oa_1_4_4 ojRaw_1_4_4 zhTbls_1_4 st2cA_1_4 st2cY_1_4
      ok_zh_len_1_4 ok_zh_chk_1_4 ok_st2c_len_1_4 ok_st2c_chk_1_4 ok_dwd_1_4_4 hst2
  · have hoj2 : ∀ x ∈ K2, 4 ≤ w x → ∀ y ∈ K2, R.Adj x y → w y ≤ 0 := fun x hx hwx y hy hxy => by
      have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw hopp hK24 hK2c hK22c (by omega) hdeg4 ojc2_1_4_4 (by decide) ok_ojc2_1_4_4 hx hy hxy
      have := hw x; have hx4 : w x = 4 := (by omega); rw [hx4] at h1; exact h1
    obtain ⟨hLo3, hpw3, huge3, huE3⟩ := cherry_inv_transfer (W0 := 4) (thr := 4) (ojmax := 0) (delta := 4) (ds := ds2) (sh := sh2)
      (Lo := Lo2) (env := env2) (Lo2 := Lo3) (env2 := env3) (pen := fun _ => 0) (c := c2)
      (fun v _ => hw v) (fun v hv => hLo2 v (hK2sub hv)) (fun v hv => by rw [hc2]; exact hpw2 v (hK2sub hv)) hoj2 hch2
    have hphi3 := cherry_step_3conn_8 (d := 1) (W0 := 4) (delta := 4) (thr_w := 4) (D := 10000) (ds := ds2) (shift := sh2)
      hghlm hRb hRf hw hsame hopp hK24 hK2c hK22c hK23c (by omega) (by omega) hdeg4 (by omega)
      [4, 4, 4, 3, 2] ojc2_1_4_4 (by decide) (by decide) ok_ch3_1 ok_ojc2_1_4_4
      (fun a ha1 ha2 => by interval_cases a; decide) (fun a ha1 ha2 => by interval_cases a; decide)
      hK2phi (by omega) huge3 huE3
    let E2 := K2.filter fun v => 4 ≤ w v
    let u3 : Fin 22 ⊕ Fin 21 → ℕ := fun v =>
      if v ∈ E2 then u2 v + 4 * ds2 - sh2 else if (E2.filter (R.Adj v)).Nonempty then u2 v - ds2 - sh2 else u2 v - sh2
    obtain ⟨hSnbr, hoj3_edge⟩ := hSnbr_k2 K2 hK2sub hK24 hK2c hK22c hdeg4
    obtain ⟨u4, hu4_min, hu4_le, hu4_N, hu4_eq, hu4_sum, hu4_phi⟩ :=
      zarankiewicz_step_813 (by omega) (by omega) hRb hsame K2 hK24 (u_old := u3) (cap_N := cap_N) (u2_min := 40001) (floor_N := 40001) (def_v := def_v) (sur_N := sur_N)
        (by omega) hdeg4 hSnbr (by omega)
        (fun v hv h3 => by have hL : Lo3.getD (w v) 0 ≤ u3 v := hLo3 v hv; rw [h3] at hL; omega)
        (fun v hv hle => by have hL : Lo3.getD (w v) 0 ≤ u3 v := hLo3 v hv; have := hL3_sur (w v) hle; omega)
        (fun v hv hne => by have hL : Lo3.getD (w v) 0 ≤ u3 v := hLo3 v hv; have := hL3_ge (w v) (hw v) hne; omega)
        hrat
    have hphi4 : phi2 K2 u4 < 10000 * bipEdgesIn R K2 := lt_of_le_of_lt hu4_phi hphi3
    obtain ⟨K3, hK3sub, hK34, hK3c, hK32c, _, hK3phi, hK3deg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 40001) (by omega) (by omega) K2 (by omega) u4 hu4_min hphi4
    have hdeg5 : ∀ v ∈ K3, 5 ≤ (K3.filter (R.Adj v)).card := fun v hv => by have := hK3deg v hv; omega
    by_cases hs3 : min (univ.filter fun x : Fin 22 => inl x ∈ K3).card
                       (univ.filter fun y : Fin 21 => inr y ∈ K3).card ≤ 7
    · exact close_case1_top2_box8 (aCap := 22) (d := 1) (delta := 5) (W0 := 4) (D := 10000) (c_num := c3) (u_min := 40001) (req_max := 0)
        hghlm htz hRb hw hsame hopp hK34 hK3c hK32c (by omega) (by omega) (by omega) hdeg5
        (fun v hv => hu4_min v (hK3sub hv)) hK3phi
        e1_3 0 e2_3 B (fun _ => 0) (fun v => u3 v - u4 v) hmono31 hmono32
        (fun v hv => by
          have hv2 := hK3sub hv; have hwm := hu4_min v hv2
          have hp : c3 ≤ u3 v + env3.getD (w v) 0 + 0 := by rw [hc3]; exact hpw3 v hv2
          by_cases h3 : w v = 3
          · rw [h3]; omega
          · by_cases hle : w v ≤ cap_N
            · have hN := (hu4_N v hv2 hle).1; have he := he1_3_N (w v) hle; omega
            · have hE := hu4_eq v hv2 h3 (by omega); have he := he1_3_O (w v) (hw v) h3 (by omega); omega)
        (by simp)
        (fun v hv => by
          have hv2 := hK3sub hv; have hwm := hu4_min v hv2
          have hp : c3 ≤ u3 v + env3.getD (w v) 0 + 0 := by rw [hc3]; exact hpw3 v hv2
          by_cases h3 : w v = 3
          · rw [h3]; omega
          · have hle4 := hu4_le v hv2 h3; have he := he2_3_O (w v) (hw v) h3; omega)
        ((sum_le_sum_of_subset hK3sub).trans (hu4_sum.trans hB))
        (Or.inl rfl) ojOv_k3 hoj3_len (fun x hx y hy hxy => hoj3_edge x (hK3sub hx) y (hK3sub hy) hxy)
        hs3 stA_1_4_5 stY_1_4_5 oa_1_4_5 ojRaw_1_4_5 zhTbls_1_4 st2cA_1_4 st2cY_1_4
        ok_zh_len_1_4 ok_zh_chk_1_4 ok_st2c_len_1_4 ok_st2c_chk_1_4 ok_dwd_1_4_5 hst3
    · exact close_case2_voss8 hjvz hRb hRf hK3c hK32c hdeg5 (by omega)
lemma close_box_8_1_4 (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 22 ⊕ Fin 21)} {w : Fin 22 ⊕ Fin 21 → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 8 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 4) (heC_pair : 26 ≤ eC ∧ eC ≤ 28)
    (hEdge : 31 * 30 ≤ 3 * (eC + bipEdgesIn R univ + ∑ v, w v))
    (hcross : ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 7 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        eC ≤ crossGhlmCKVal 8 delta (w x) (w y))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 9 → forb r = true → ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (9 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 9 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 9 → forb r = true → ∃ h : ℕ, 8 ≤ h ∧ h < 9 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (9 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 9 1 forb (w x) ∧ w x ≤ exactMaxT 9 1 (fun r => forb ((9 - r) % 9)) (w y)) : False := by
  have hsub813 : ∀ (K1 : Finset (Fin 22 ⊕ Fin 21)) (c1 : ℕ), 4 ≤ K1.card → 66829 ≤ c1 →
      phi2 K1 (fun v => c1 - 10000 * w v) < 10000 * bipEdgesIn R K1 →
      (∀ v ∈ K1, w v ≤ 3) → False := by
    intro K1 c1 hK14 hc1 hK1phi hw3
    obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, _, _⟩ := extract_bip_sub R hRb K1
    have hKA_le : (univ.filter fun x : Fin 22 => inl x ∈ K1).card ≤ 22 := (card_le_univ _).trans (by simp)
    have hKY_le : (univ.filter fun y : Fin 21 => inr y ∈ K1).card ≤ 21 := (card_le_univ _).trans (by simp)
    have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1, fun h => (hadj _ _).mp h⟩, fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
    have hphi_sh : phi2 K1 (fun v => 66829 - 10000 * w v) < 10000 * bipEdgesIn R K1 := by
      have hsh := phi2_shift_le (K := K1) (u := fun v => c1 - 10000 * w v) (s := c1 - 66829) (by omega)
        (fun v hv => by have := hw3 v hv; omega)
      have heq : (fun v => (c1 - 10000 * w v) - (c1 - 66829)) = (fun v => 66829 - 10000 * w v) := by
        funext v; omega
      rw [heq] at hsh; exact lt_of_le_of_lt hsh hK1phi
    have hphiH : phi2 univ (fun z => 66829 - 10000 * w (emb z).1) < 10000 * bipEdgesIn H univ := by
      let u0 : Fin 22 ⊕ Fin 21 → ℕ := fun v => 66829 - 10000 * w v
      have heq : phi2 univ (fun z => u0 (emb z).1) = phi2 K1 u0 := by
        unfold phi2
        have hsum : (∑ z, u0 (emb z).1) = ∑ v ∈ K1, u0 v :=
          sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
            (fun _ _ _ _ h => emb.injective (Subtype.ext h))
            (fun v hv => ⟨emb.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ => rfl)
        have himg : (univ.offDiag.image fun p => u0 (emb p.1).1 + u0 (emb p.2).1) =
            K1.offDiag.image (fun p => u0 p.1 + u0 p.2) := by
          ext val; simp only [mem_image, mem_offDiag, mem_univ, true_and]
          constructor
          · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
            exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
          · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
            refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩
            simp only [emb.apply_symm_apply]
        rw [hsum, himg]
      rw [bipEdgesIn_univ_eq, ← hEeq]; change phi2 univ (fun z => u0 (emb z).1) < _; rw [heq]; exact hphi_sh
    exact close_core_8_1_3 hKA_le hKY_le (by omega) ht2 hghlm hjvz htz hHb
      (fun k hk hcyc => hRf k hk (hcyc.trans hHR)) (fun z => hw3 (emb z).1 (emb z).2) hphiH
      (fun x y hxy hs forb hf => hsame (emb x).1 (emb y).1 (fun h => hxy (emb.injective (Subtype.ext h)))
        (by cases hx : x.isLeft <;> cases hy : y.isLeft <;> simp [hx, hy] at hs
            · have h1 := Bool.eq_false_iff.mpr fun h => by have := (hisL x).mp h; rw [hx] at this; cases this
              have h2 := Bool.eq_false_iff.mpr fun h => by have := (hisL y).mp h; rw [hy] at this; cases this
              rw [h1, h2]
            · rw [(hisL x).mpr hx, (hisL y).mpr hy])
        forb (fun r hr hfr => by
          obtain ⟨h, hh1, hh2, j, hj1, hjr, P, hPp, hPl⟩ := hf r hr hfr
          obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
          exact ⟨h, hh1, hh2, j, hj1, hjr, Q, hQp, by omega⟩))
      (fun x y hxl hyr forb hf => hopp (emb x).1 (emb y).1 ((hisL x).mpr hxl)
        (by cases h : (emb y).1
            · exfalso; have := (hisL y).mp (by rw [h]; rfl); cases y <;> simp at this hyr
            · rfl)
        forb (fun r hr hfr => by
          obtain ⟨h, hh1, hh2, j, hj1, hjr, P, hPp, hPl⟩ := hf r hr hfr
          obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
          exact ⟨h, hh1, hh2, j, hj1, hjr, Q, hQp, by omega⟩))
  have hbr1 : ¬ (eC ≤ 24) := by omega
  have hbr2 : ¬ (eC ≤ 25) := by omega
  have heC : eC ≤ 28 := heC_pair.2
  let u1 : Fin 22 ⊕ Fin 21 → ℕ := fun v => 66829 - 10000 * w v
  have hphi0 : phi2 univ u1 < 10000 * bipEdgesIn R univ :=
    phi2_init_lt (T0 := 282) hw (by omega) (by omega) (by omega) (by omega)
  obtain ⟨K1, _, hK14, hK1c, hK12c, hK13c, hK1phi, hK1deg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 26829) (by omega) (by omega) univ (by simp) u1
      (fun v _ => by dsimp only [u1]; have := hw v; omega) hphi0
  have hdeg3 : ∀ v ∈ K1, 3 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1deg v hv; omega
  by_cases hhas4 : ∃ v ∈ K1, 4 ≤ w v
  · by_cases hs1 : min (univ.filter fun x : Fin 22 => inl x ∈ K1).card
                       (univ.filter fun y : Fin 21 => inr y ∈ K1).card ≤ 7
    · exact close_case1_top2_box8 (aCap := 22) (d := 1) (delta := 3) (W0 := 4) (D := 10000) (c_num := 66829) (u_min := 26829) (req_max := 4)
        hghlm htz hRb hw hsame hopp hK14 hK1c hK12c (by omega) (by omega) (by omega) hdeg3
        (fun v _ => by dsimp only [u1]; have := hw v; omega) hK1phi
        [0, 10000, 20000, 30000, 40000] 0 [0, 10000, 20000, 30000, 40000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
        (fun v _ => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
        (fun v _ => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
        (Or.inr hhas4) ojOv_b814_br2b_k1 (by decide)
        (fun x hx y hy hxy => by
          have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw hopp hK14 hK1c hK12c (by omega) hdeg3 ojc2_1_4_3 (by decide) ok_ojc2_1_4_3 hx hy hxy
          have := hw x; interval_cases w x <;> simp [ojc2_1_4_3, ojOv_b814_br2b_k1] at h1 ⊢ <;> omega)
        hs1 stA_1_4_3 stY_1_4_3 oa_1_4_3 ojRaw_1_4_3 zhTbls_1_4 st2cA_1_4 st2cY_1_4
        ok_zh_len_1_4 ok_zh_chk_1_4 ok_st2c_len_1_4 ok_st2c_chk_1_4 ok_dwd_1_4_3 ok_stage_b814_br2b_k1
    · exact close_814_branch_tail ht2 hghlm hjvz htz hRb hRf hw hsame hopp
        66829 1120 160 66669 30029 2613 374 66295 0 3706 8154 88944
        [66829, 56829, 46829, 36829, 26829]
        [65549, 55549, 45549, 36669, 30029] [1120, 11120, 21120, 30000, 36640]
        [62562, 55175, 45175, 36295, 40107] [3733, 11120, 21120, 30000, 26188]
        [11887, 11887, 21120, 26294, 26294] [3733, 11120, 21120, 26294, 26294]
        rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun a ha => by interval_cases a <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (fun a ha => by interval_cases a <;> decide) (fun a ha hne => by interval_cases a <;> simp at hne <;> decide)
        (fun a ha => by interval_cases a <;> decide) (fun a ha hne hgt => by interval_cases a <;> first | omega | decide) (by decide)
        (fun a ha hne => by interval_cases a <;> simp at hne <;> decide) (by decide)
        K1 hK14 hK1c hK12c hK13c hdeg3 hK1phi hs1 ojOv_b814_br2b_k2 ojOv_b814_br2b_k3 (by decide) (by decide)
        (fun a ha => by interval_cases a <;> decide)
        (fun K2 _ hK24 hK2c hK22c hdeg4 => by
          have hno : ∀ x ∈ K2, ∀ y ∈ K2, R.Adj x y →
              ¬ (w x = 2 ∧ w y = 2) ∧ ¬ (w x = 1 ∧ w y = 3) ∧ ¬ (w x = 3 ∧ w y = 1) ∧
              ¬ (w x = 1 ∧ w y = 2) ∧ ¬ (w x = 2 ∧ w y = 1) := by
            intro x hx y hy hxy
            obtain ⟨l0, hl02, hl0hi, hps⟩ := edge_bipghlm_l0_le8 hghlm hRb hRf hK24 hK2c hK22c (by omega) hdeg4 hx hy hxy
            have hc := hcross 4 (by omega) (by omega) x y hxy l0 hl02 (by omega) (fun ell h1 h2 => by
              obtain ⟨P, hPp, hPl⟩ := hps (ell - l0) (by omega); exact ⟨P, hPp, by omega⟩)
            refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
            · rw [h1, h2] at hc; have hck : crossGhlmCKVal 8 4 2 2 = 20 := (by decide); omega
            · rw [h1, h2] at hc; have hck : crossGhlmCKVal 8 4 1 3 = 23 := (by decide); omega
            · rw [h1, h2] at hc; have hck : crossGhlmCKVal 8 4 3 1 = 23 := (by decide); omega
            · rw [h1, h2] at hc; have hck : crossGhlmCKVal 8 4 1 2 = 25 := (by decide); omega
            · rw [h1, h2] at hc; have hck : crossGhlmCKVal 8 4 2 1 = 25 := (by decide); omega
          refine ⟨fun x hx h3 y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
          · have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw hopp hK24 hK2c hK22c (by omega) hdeg4 ojc2_1_4_4 (by decide) ok_ojc2_1_4_4 hx hy hxy
            rw [h3] at h1; simp [ojc2_1_4_4] at h1; by_contra hgt; exact (hno x hx y hy hxy).2.2.1 ⟨h3, by omega⟩
          · have h1 := edge_oj_of_2conn8 hghlm hRb hRf hw hopp hK24 hK2c hK22c (by omega) hdeg4 ojc2_1_4_4 (by decide) ok_ojc2_1_4_4 hx hy hxy
            have hn := hno x hx y hy hxy; have hwx := hw x; have hwy := hw y
            interval_cases w x <;> simp [ojc2_1_4_4, ojOv_b814_br2b_k3] at h1 ⊢ <;> omega)
        ok_stage_b814_br2b_k2 ok_stage_b814_br2b_k3
  · exact hsub813 K1 66829 hK14 (by omega) hK1phi (fun v hv => by by_contra hgt; exact hhas4 ⟨v, hv, by omega⟩)
end Erdos556EvenH4R1H4R1H3
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro ht2 hghlm hjvz htz R w eC hRb hRf hw heC hEdge hcross hsame hopp
  exact Erdos556EvenH4R1H4R1H3.close_box_8_1_4 ht2 hghlm hjvz htz hRb hRf hw heC hEdge hcross hsame hopp
