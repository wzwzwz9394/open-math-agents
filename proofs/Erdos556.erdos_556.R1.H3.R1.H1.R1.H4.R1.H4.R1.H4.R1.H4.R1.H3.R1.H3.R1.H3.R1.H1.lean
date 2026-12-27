import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-!
# Proof of `MicroSetup` (`5 <= m <= 7`)
-/

namespace Erdos556EvenH4R1H3R1H3R1H3R1H1

open SimpleGraph Finset
open Sum (inl inr)
open Classical (choose choose_spec)
open scoped Classical

private abbrev SG := SimpleGraph
private abbrev cG := cycleGraph

private def CycleBounds : Prop :=
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      2 * (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
        (⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))

private def KneserBounds : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 ≤ L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) → (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
      (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
      (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
      (∀ k : ℕ, 3 ≤ k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card ≤ L - k + 2 + L / (k - 1))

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

/-- Exact cyclic `{2..d+1}`-free bound `dCSharp m d` on `ZMod (m + d)`. -/
private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

/-- Exact sharp single-cycle edge bound `eCSharp m d`. -/
private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

/-- Interval `{2..d+1}`-free independence number on `[0, u)`. -/
private def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

/-- Forbidden difference predicate on `Z_{L2} x Z_{L1}` for Delsarte Cayley graph. -/
private def isForbDelsarte (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 1` (`L = m + 1`, weight `W0`). -/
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

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 2` (`L = m + 2`, weight `W0`). -/
private def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

/-- Exact cyclic `{1}`-free (no adjacent) independence number of a boolean mask on `Fin L`. -/
private def alphaCycRuns (L : ℕ) (surv : ℕ → Bool) : ℕ :=
  if (List.range L).all surv then L / 2
  else
    match (List.range L).find? (fun i => !(surv i)) with
    | none => L / 2
    | some r0 =>
      let res := (List.range L).foldl (fun (st : ℕ × ℕ) idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2)
        else (0, st.2 + (st.1 + 1) / 2)) (0, 0)
      res.2 + (res.1 + 1) / 2

/-- Exact `H3-1` equal-length bound for `d >= 2`. -/
private def eC1C2EqualGen (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCSharp m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best

/-- Exact `H4-1C'` Case A bound for `d = 1`, odd `L = 2 * M + 1`. -/
private def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns ≥ 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M ∧ nt = M then 0
      else
        let zt := if nt ≥ 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0

/-- Theorem H3-4 Divisor-Kneser coset cap `maxDfreeQR L d q r`. -/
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

/-- Minimal number of `q`-cosets needed to hold a `{2..d+1}`-free set of size `w`. -/
private def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

/-- Maximum elements of a `d+3`-window hit by `c` cosets of `q Z_L`. -/
private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

/-- Theorem H3-4 exact window intersection lower bound `kappaWin m d wa wb`. -/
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

/-- Exact integer upper bound on `m_i + m_j` for `m_1 >= ... >= m_a >= 0`, `m_r <= cap`, `sum m <= S_tot`. -/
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

/-- Candidate zipper orderings of `rem_idxs` between endpoints `i1` and `i2` (1-indexed). -/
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

/-- Exact-integer Dropped-Zipper-Hall verifier (`zhCheckOk a t y0 S_tot r_drop`). -/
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

private def CrossAndChordEngines : Prop :=
  -- (1) Sharp cyclic `{2..d+1}`-free bound `dCSharp`
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    ∀ S : Finset (ZMod (m + d)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) →
      S.card ≤ dCSharp m d) ∧
  -- (2) Sharp single-cycle edge bound `eCSharp`
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        eCSharp m d) ∧
  -- (3) Exact `1-chord+v` diagonal chord-kill for `d = 1` + analytic `minFcapD1` / `minFcapD2`
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) )) ∧
      eC ≤ 2 * L + ((m - 3) * L - minFcapD1 L S.card) / 2) ∧
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 2
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) → ¬ (cycleGraph (2 * (m + 1)) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ((m - 4) * L - minFcapD2 L S.card) / 2) ∧
  -- (4) Theorem H3-2 Doubleton Cylinder 2-Row Cross-Cycle Bound (`1 <= d1 < d2`)
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 < d2),
    let L1 := m + d1
    let L2 := m + d2
    let H := L1 - d1 - 1
    4 < H →
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let z0 := if L1 % 2 = 0 then 2 else 1
      let e12 := (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      e12 ≤ 2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H) ∧
      (d1 = 1 → d2 = 2 → 3 ≤ H - 1 →
        e12 ≤ 2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H)) ∧
      (d1 = 1 → d2 = 3 → 4 ≤ H - 1 →
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        e12 ≤ 2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))) ∧
  -- (5) Theorem H3-1 General `d1 = d2 >= 2` + Theorem H4-1C' Rotated-Grid Odd-`L` (`d1 = d2 = 1`)
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 2 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2EqualGen m d) ∧
  (∀ (m W1 W2 : ℕ) (_hm : 6 ≤ m) (_hodd : (m + 1) % 2 = 1),
    let L := m + 1
    let M := (L - 1) / 2
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W1) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W2) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W2) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W1) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        2 * max (h41cPrimeCaseA L) (M * M - (M - min W1 W2) * (M - min W1 W2))) ∧
  -- (6) Universal Pure-`Int` 1D-Bracketed Tensor PSD Delsarte Bound
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      ∀ (terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ))
        (D_hi M1 : ℤ), 0 < M1 →
        (∀ (x : Fin L2) (y : Fin L1),
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
            (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi) →
        (∀ (x x' : Fin L2) (y y' : Fin L1),
          (x ≠ x' ∨ y ≠ y') →
          isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
            (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1) →
        (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
          ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          2 * (1 + (D_hi / M1).toNat))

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

/-- Test whether bitmask `mask` encodes a `{2..d+1}`-free subset of `ZMod L`. -/
private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1) == 0
    else true

/-- Popcount of a `L`-bit mask. -/
private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

/-- Exact bitmask reflection bound: max `|T|` over `{2..d+1}`-free `S, T` on `ZMod L`
with `|S| = wS` and `(S - T)` disjoint from `forb`. -/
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

/-- Exact bitmask Kneser `r = 2` incompatibility check: returns `true` iff for EVERY
`{2..d1+1}`-free `S1, T1` (`|S1|=p1, |T1|=q1`) on `ZMod L1` and `{2..d2+1}`-free `S2, T2`
(`|S2|=p2, |T2|=q2`) on `ZMod L2`, there exists `r ∈ [1, m - 3]` with `r ∈ S1 - T1`
and `m - 2 - r ∈ S2 - T2`. -/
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

/-- Single-vertex chord-kill upper bound on `e(C_{2(m+d)})` for `5 <= m <= 9`, `d in {1, 2}`. -/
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

/-- Edge chord-kill upper bound on `e(C_{2(m+1)})` (`0` means impossible configuration). -/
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

/-- Cross-GHLM chord-kill upper bound on `e(C_{2(m+1)})` for `d = 1`. -/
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

private def SingleCycleChordKillMicro : Prop :=
  -- (1) Single-vertex chord-kill (`singleVertexCKVal`)
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hm9 : m ≤ 9) (_hd : d = 1 ∨ d = 2),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let W0 := (Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)).card
      (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ singleVertexCKVal m d W0) ∧
  -- (2) External-edge chord-kill (`edgeCKVal`, `d = 1`)
  (∀ (m : ℕ) (_hm : 5 ≤ m) (_hm8 : m ≤ 8),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin (L + 1)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨L, by omega⟩) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      let wA := (Finset.univ.filter fun j : Fin L =>
        G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
      let wY := (Finset.univ.filter fun i : Fin L =>
        G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L, by omega⟩)).card
      (edgeCKVal m wA wY = 0 → False) ∧
      (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤ edgeCKVal m wA wY) ∧
  -- (3) Cross-GHLM chord-kill (`crossGhlmCKVal`, `d = 1`)
  (∀ (m delta a b : ℕ) (_hm : 6 ≤ m) (_hm9 : m ≤ 9) (_hd3 : 3 ≤ delta) (_hd4 : delta ≤ 4),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + a) ⊕ Fin (L + b)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      ∀ (u : Fin a) (v : Fin b) (l0 : ℕ),
        G.Adj (Sum.inl ⟨L + u.val, by omega⟩) (Sum.inr ⟨L + v.val, by omega⟩) →
        2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : (G.induce {z : Fin (L + a) ⊕ Fin (L + b) |
            match z with | Sum.inl i => L ≤ i.val | Sum.inr j => L ≤ j.val}).Walk
              ⟨Sum.inl ⟨L + u.val, by omega⟩, by simp⟩
              ⟨Sum.inr ⟨L + v.val, by omega⟩, by simp⟩,
            P.IsPath ∧ P.length = 2 * ell - 1) →
        let wA := (Finset.univ.filter fun j : Fin L =>
          G.Adj (Sum.inl ⟨L + u.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
        let wY := (Finset.univ.filter fun i : Fin L =>
          G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L + v.val, by omega⟩)).card
        (Finset.univ.filter fun p : Fin L × Fin L =>
          G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤
          crossGhlmCKVal m delta wA wY)

private def MicroBandTarget (lo hi : ℕ) : Prop :=
  CycleBounds → KneserBounds → Top2CoreEngine → FiniteEngines → BipGHLM → JacksonVZ →
  CrossAndChordEngines → TradeoffAndZipperEngines → LemmaM5_3 → Top1PeelAndKonig →
  TradeoffsAndTwoCycleMicro → SingleCycleChordKillMicro →
    ∀ m : ℕ, lo ≤ m → m ≤ hi →
      ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
        (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (¬ ∃ (S : Finset (Fin (4 * m - 1))) (T : Finset (Fin (4 * m - 2))),
          S.card = 2 * m ∧ T.card = 2 * m ∧
            ∀ x ∈ S, ∀ y ∈ T, ¬ B.Adj (Sum.inl x) (Sum.inr y)) →
        ¬ (cycleGraph (2 * m) ⊑ B) →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cycleGraph (2 * (m + d)) ⊑ B) →
        3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2)


/- ### Micro-Core Residual Interfaces (`R1Micro`, `R2Micro`, `R3Micro`) -/

/-- Exact maximum `{2..d+1}`-free subset size on `ZMod (m + d)`. -/
private def exactDmax (m d : ℕ) : ℕ :=
  exactMaxT (m + d) d (fun _ => false) 0

/-- Exact single-cycle upper bound on `e(C_{2(m+d)})` for `5 <= m <= 9`. -/
private def svBoundMicro (m d W0 : ℕ) : ℕ :=
  if m = 5 ∧ d = 1 then 16
  else if d = 1 ∨ d = 2 then singleVertexCKVal m d W0
  else eCSharp m d

/-- Exact quantized Delsarte two-cycle cross-edge upper bound table on `5 <= m <= 9`. -/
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

/-- Combined two-cycle cross-edge upper bound `e12Micro m d1 d2 W1 W2` on `5 <= m <= 9`. -/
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

/-- Full 2-cycle Kneser difference-window mask (including `r = 0` common neighbor and `h ∈ [m, m+d1)`). -/
private def diffFullWinMask (L maxA sm tm : ℕ) : ℕ :=
  (List.range maxA).foldl (fun acc r =>
    if r < L then
      let hit := (List.range L).any fun s =>
        ((sm >>> s) &&& 1 == 1) &&
        (((tm >>> ((s + L - r) % L)) &&& 1 == 1) || ((tm >>> ((s + r) % L)) &&& 1 == 1))
      if hit then acc ||| (1 <<< r) else acc
    else acc) 0

/-- Full 2-cycle Kneser incompatibility checker (`true` means `(p1, p2)` and `(q1, q2)` cannot coexist
on two distinct vertices on the same side of `R`). -/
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

/-- Abstract `r = 1` residual structure for `5 <= m <= 9`. -/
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

/-- Abstract `r = 2` residual structure for `5 <= m <= 9`. -/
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

/-- Abstract `r = 3` arithmetic residual structure for `5 <= m <= 9` (100% crude-dead). -/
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




/-! ### Part 1: Verbatim Cycle-Packing Core -/

lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]
lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1
lemma cycleGraph_of_seq {V : Type*} {G : SG V} {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1))) :
    cG (2 * k) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) v u h
    rw [hu]; exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) u v h
    rw [hv]; exact hstep u
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
lemma unpC {a b L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hcyc : cG (2 * L) ⊑ G) :
    ∃ (x : Fin L → Fin a) (y : Fin L → Fin b),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i : Fin L, G.Adj (inl (x i)) (inr (y i))) ∧
      (∀ i : Fin L, G.Adj (inr (y i)) (inl (x (i + 1)))) := by
  letI : NeZero (2 * L) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨copy⟩ := hcyc
  have hstep0 : ∀ t : Fin (2 * L), G.Adj (copy t) (copy (t + 1)) := by
    intro t
    apply copy.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj']
    right
    have : t + 1 - t = 1 := by abel
    rw [this, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * L)]
  have hshift : ∃ f : Fin (2 * L) → Fin a ⊕ Fin b,
      Function.Injective f ∧ (∀ t : Fin (2 * L), G.Adj (f t) (f (t + 1))) ∧ (f 0).isLeft := by
    by_cases h0 : (copy 0).isLeft
    · exact ⟨copy, copy.injective, hstep0, h0⟩
    · refine ⟨fun t => copy (t + 1), ?_, ?_, ?_⟩
      · intro u v huv; exact add_right_cancel (copy.injective huv)
      · intro t; exact hstep0 (t + 1)
      · have hadj := hstep0 0
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact (h0 hl).elim
        · simpa using hr
  obtain ⟨f, hfinj, hfstep, hf0⟩ := hshift
  have hpar : ∀ k : ℕ, (hk : k < 2 * L) →
      (k % 2 = 0 → (f ⟨k, hk⟩).isLeft) ∧ (k % 2 = 1 → (f ⟨k, hk⟩).isRight) := by
    intro k
    induction k with
    | zero => intro hk; refine ⟨fun _ => hf0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * L := by omega
      have hprev := ih hk'
      have hsucc : (⟨k, hk'⟩ : Fin (2 * L)) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]; simp [hk]
      have hadj := hfstep ⟨k, hk'⟩
      rw [hsucc] at hadj
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hr : (f ⟨k, hk'⟩).isRight := hprev.2 (by omega)
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
        · exact hl
      · have hl : (f ⟨k, hk'⟩).isLeft := hprev.1 (by omega)
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
  have hx_ex : ∀ i : Fin L, ∃ a₀ : Fin a, f ⟨2 * i.val, by omega⟩ = inl a₀ := by
    intro i; have hl := (hpar (2 * i.val) (by omega)).1 (by omega)
    cases hfv : f ⟨2 * i.val, by omega⟩ with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr b₀ => simp [hfv] at hl
  have hy_ex : ∀ i : Fin L, ∃ b₀ : Fin b, f ⟨2 * i.val + 1, by omega⟩ = inr b₀ := by
    intro i; have hr := (hpar (2 * i.val + 1) (by omega)).2 (by omega)
    cases hfv : f ⟨2 * i.val + 1, by omega⟩ with
    | inl a₀ => simp [hfv] at hr
    | inr b₀ => exact ⟨b₀, rfl⟩
  let x : Fin L → Fin a := fun i => choose (hx_ex i)
  let y : Fin L → Fin b := fun i => choose (hy_ex i)
  have hx_eq : ∀ i : Fin L, f ⟨2 * i.val, by omega⟩ = inl (x i) :=
    fun i => choose_spec (hx_ex i)
  have hy_eq : ∀ i : Fin L, f ⟨2 * i.val + 1, by omega⟩ = inr (y i) :=
    fun i => choose_spec (hy_ex i)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : f ⟨2 * i.val, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by rw [hx_eq i, hx_eq j, hij]
    have h2 : 2 * i.val = 2 * j.val := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i j hij
    have h1 : f ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := by
      rw [hy_eq i, hy_eq j, hij]
    have h2 : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i
    have hadj := hfstep ⟨2 * i.val, by omega⟩
    have hsucc : (⟨2 * i.val, by omega⟩ : Fin (2 * L)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]
      have hlt : 2 * i.val + 1 < 2 * L := by omega
      simp [hlt]
    rw [hsucc, hx_eq i, hy_eq i] at hadj; exact hadj
  · intro i
    have hi1 : (i + 1).val < L := (i + 1).isLt
    have hadj := hfstep ⟨2 * i.val + 1, by omega⟩
    have hsucc : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * L)) + 1 =
        ⟨2 * (i + 1).val, by omega⟩ := by
      apply Fin.ext; dsimp only
      rw [fin_val_add_one (by omega : 2 ≤ 2 * L), fin_val_add_one hL]
      dsimp only; split_ifs <;> omega
    rw [hsucc, hy_eq i, hx_eq (i + 1)] at hadj; exact hadj
def pbB {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    SG (Fin a' ⊕ Fin b') :=
  { Adj := fun u v => match u, v with
      | inl x, inl y => G.Adj (inl (fL x)) (inl (fL y))
      | inl x, inr y => G.Adj (inl (fL x)) (inr (fR y))
      | inr x, inl y => G.Adj (inr (fR x)) (inl (fL y))
      | inr x, inr y => G.Adj (inr (fR x)) (inr (fR y))
    symm := ⟨fun u v h => by cases u <;> cases v <;> exact h.symm⟩
    loopless := ⟨fun u h => by cases u <;> exact h.ne rfl⟩ }
lemma pbB_b {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    ∀ u v, (pbB G fL fR hfL hfR).Adj u v →
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v huv; cases u <;> cases v <;> exact hbip _ _ huv
lemma pbB_c {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    pbB G fL fR hfL hfR ⊑ G := by
  refine ⟨⟨⟨Sum.map fL fR, fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
  intro u v huv; cases u <;> cases v <;> dsimp only [Sum.map] at huv
  · exact congrArg inl (hfL (inl.inj huv))
  · cases huv
  · cases huv
  · exact congrArg inr (hfR (inr.inj huv))
structure CObj {a b : ℕ} (B : SG (Fin a ⊕ Fin b)) (m d : ℕ) where
  x : Fin (m + d) → Fin a
  y : Fin (m + d) → Fin b
  hx : Function.Injective x
  hy : Function.Injective y
  hxy : ∀ i : Fin (m + d), B.Adj (inl (x i)) (inr (y i))
  hyx : ∀ i : Fin (m + d), B.Adj (inr (y i))
    (inl (x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩))
def CObj.lSet {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : Finset (Fin a) := univ.image C.x
def CObj.rSet {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : Finset (Fin b) := univ.image C.y
lemma CObj.lSet_card {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : C.lSet.card = m + d := by
  rw [CObj.lSet, card_image_of_injective _ C.hx, card_fin]
lemma CObj.rSet_card {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : C.rSet.card = m + d := by
  rw [CObj.rSet, card_image_of_injective _ C.hy, card_fin]
def zFin {L : ℕ} [NeZero L] (z : ZMod L) : Fin L := ⟨z.val, ZMod.val_lt z⟩
lemma zFin_injective {L : ℕ} [NeZero L] : Function.Injective (@zFin L _) :=
  fun _ _ h => ZMod.val_injective L (congrArg Fin.val h)
noncomputable def attS {a b m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    Finset (ZMod (m + d)) :=
  match v with
  | inl u => univ.filter fun j : ZMod (m + d) => B.Adj (inl u) (inr (C.y (zFin j)))
  | inr w => univ.filter fun i : ZMod (m + d) => B.Adj (inl (C.x (zFin i))) (inr w)
def inC {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (v : Fin a ⊕ Fin b) : Prop :=
  match v with
  | inl u => u ∈ C.lSet
  | inr w => w ∈ C.rSet
lemma attS_forb_step {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x hx t ht2 htd hx2
  let k := L - t + 1
  have hk_ge : m ≤ k := by omega
  have hk_lt : k < L := by omega
  have hk2 : 2 ≤ k := by omega
  let S : Set (Fin a ⊕ Fin b) := {z | inC C z ∨ z = v}
  have hmemC_x : ∀ i : Fin L, inl (C.x i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmemC_y : ∀ i : Fin L, inr (C.y i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmem_v : v ∈ S := Or.inr rfl
  have hneq_x : ∀ i : Fin L, inl (C.x i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  have hneq_y : ∀ i : Fin L, inr (C.y i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  apply hnoMid k hk_ge hk_lt
  cases v with
  | inl u =>
    have hx_adj : B.Adj (inl u) (inr (C.y (zFin x))) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl u) (inr (C.y ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨inl u, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inr (C.y ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
      else
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (inr.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hmod : (i.val / 2) % L = (j.val / 2) % L := by
            have : ((x.val + t) + i.val / 2) % L = ((x.val + t) + j.val / 2) % L := heq
            have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
              intro a b c ha hb hab
              have hmod1 : (c % L + a) % L = (c % L + b) % L := by
                rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
              have hcl := Nat.mod_lt c (by omega : 0 < L)
              have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
            exact hsub _ _ (x.val + t) h1 h2 this
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (inl.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
            intro a b c ha hb hab
            have hcl := Nat.mod_lt c (by omega : 0 < L)
            have hmod1 : (c % L + a) % L = (c % L + b) % L := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
            have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
          have := hsub _ _ (x.val + t) h1 h2 heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj.symm
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = i.val / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            have hdiv : (i + 1).val / 2 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
  | inr w =>
    have hx_adj : B.Adj (inl (C.x (zFin x))) (inr w) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl (C.x ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) (inr w) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨inr w, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
      else
        ⟨inr (C.y ⟨(x.val + t + (idx.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
        intro a b c ha hb hab
        have hcl := Nat.mod_lt c (by omega : 0 < L)
        have hmod1 : (c % L + a) % L = (c % L + b) % L := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
        have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (inl.inj hval))
          have := hsub (i.val / 2) (j.val / 2) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (inr.inj hval))
          have := hsub (i.val / 2 - 1) (j.val / 2 - 1) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj.symm
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            have hdiv : (i + 1).val / 2 - 1 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + (i.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = (i.val / 2 - 1) + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
lemma attS_forb2 {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, x + (2 : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx hx2
  have hstep := attS_forb_step hm hd C v hv hnoMid x hx 2 (by omega) (by omega)
  have heq : (((x.val + 2) % (m + d) : ℕ) : ZMod (m + d)) = x + (2 : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h2 : (2 : ZMod (m + d)).val = 2 % (m + d) := by
      simpa using (ZMod.val_natCast (n := m + d) 2)
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_add, h2, Nat.add_mod_mod]
  exact hstep (heq.symm ▸ hx2)
lemma c2m_s {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hq1 : 1 ≤ q) (hqm : q ≤ m - 1)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    {v w : Fin a ⊕ Fin b} (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (P : B.Walk v w) (hP : P.IsPath) (hPlen : P.length = 2 * q)
    (hdisj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
      (a₀ - b₀).val = m - 1 - q → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 1 - q
  have ht_lt : t < L := by omega
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 1 := by rw [Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 1), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = v := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
  have hPend : P.support[2 * q]'(by omega) = w := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]
    have := Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    rw [hget1, hget2]
    exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  cases v with
  | inl u1 =>
    cases w with
    | inr w2 => simp at hsame
    | inl u2 =>
      have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (inl.inj hij))
            have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
              convert heq using 2 <;> omega
            have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inl u2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj.symm
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + (si / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
  | inr w1 =>
    cases w with
    | inl u2 => simp at hsame
    | inr w2 =>
      have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (inl.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inr w2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inr w1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
lemma c2m_o {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hqm : q ≤ m - 2)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    {u1 : Fin a} {w2 : Fin b}
    (P : B.Walk (inl u1) (inr w2)) (hP : P.IsPath) (hPlen : P.length = 2 * q + 1)
    (hdisj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C (inl u1), ∀ b₀ ∈ attS C (inr w2),
      (a₀ - b₀).val = m - 2 - q → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 2 - q
  have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
  have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 2 := by rw [Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 2), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = inl u1 := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
  have hPend : P.support[2 * q + 1]'(by omega) = inr w2 := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]
    have := Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q + 1),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      (Walk.getVert_eq_support_getElem P (by omega)).symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      (Walk.getVert_eq_support_getElem P (by omega)).symm
    rw [hget1, hget2]; exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ 2 * q + 1 then P.support[i.val]'(by omega)
    else
      let s := i.val - (2 * q + 2)
      if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
  letI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at hij
    by_cases hi1 : i.val ≤ 2 * q + 1 <;> by_cases hj1 : j.val ≤ 2 * q + 1
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      have hmemP := hPget i.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [hij]
      split_ifs
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ (mem_univ _)
    · rw [dif_neg hi1, dif_pos hj1] at hij
      have hmemP := hPget j.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [← hij]
      split_ifs
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ (mem_univ _)
    · rw [dif_neg hi1, dif_neg hj1] at hij
      set si := i.val - (2 * q + 2); set sj := j.val - (2 * q + 2)
      by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hx (inl.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hy (inr.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
    dsimp only [f]
    by_cases hi1 : i.val < 2 * q + 1
    · have hi1' : i.val ≤ 2 * q + 1 := by omega
      have hi2 : (i + 1).val ≤ 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
      rw [dif_pos hi1', dif_pos hi2]
      have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      convert hPadj i.val hi1 using 2
    · by_cases hi_eq : i.val = 2 * q + 1
      · have hi1' : i.val ≤ 2 * q + 1 := by omega
        have hi2 : (i + 1).val = 2 * q + 2 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos hi1', dif_neg (by omega)]
        have hleft : P.support[i.val]'(by omega) = inr w2 := by convert hPend using 2
        rw [hleft]
        simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
          show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
          Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
        rw [hb_idx]; exact hb_adj.symm
      · by_cases hi_last : i.val = 2 * m - 1
        · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by convert hP0 using 2
          rw [hright]
          have hs_odd : (i.val - (2 * q + 2)) % 2 ≠ 0 := by omega
          have hs_div : (i.val - (2 * q + 2)) / 2 = t := by omega
          rw [if_neg hs_odd, hs_div, ha₀_eq]
          exact ha_adj.symm
        · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set si := i.val - (2 * q + 2)
          have hsi1 : (i + 1).val - (2 * q + 2) = si + 1 := by omega
          rw [hsi1]
          by_cases hsev : si % 2 = 0
          · rw [if_pos hsev, if_neg (by omega)]
            have hdiv : (si + 1) / 2 = si / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
          · rw [if_neg hsev, if_pos (by omega)]
            let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
lemma c2m_2 {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {B : SG (Fin a ⊕ Fin b)}
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    ∀ a1 ∈ attS C1 v, ∀ b1 ∈ attS C1 w,
    ∀ a2 ∈ attS C2 v, ∀ b2 ∈ attS C2 w,
      (a1 - b1).val + (a2 - b2).val = m - 2 → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hsum
  let t1 := (a1 - b1).val; let t2 := (a2 - b2).val
  have build_path : ∀ (d : ℕ) (hd : 1 ≤ d) (C : CObj B m d)
      (hvC : ¬ inC C v) (hwC : ¬ inC C w),
      letI : NeZero (m + d) := ⟨by omega⟩
      ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
        (a₀ - b₀).val ≤ m - 2 →
        ∃ P : B.Walk v w, P.IsPath ∧ P.length = 2 * ((a₀ - b₀).val + 1) ∧
          ∀ z ∈ P.support, z = v ∨ z = w ∨ inC C z := by
    intro d hd C hvC hwC
    letI : NeZero (m + d) := ⟨by omega⟩
    let L := m + d
    intro a₀ ha₀ b₀ hb₀ htle
    let t := (a₀ - b₀).val
    have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
      apply Fin.ext; dsimp only [zFin]
      have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
      rw [ZMod.val_add] at h1
      exact h1
    have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
        (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
      intro r1 r2 hr1 hr2 heq
      have hb := ZMod.val_lt b₀
      have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    have walk_of_seq : ∀ (n : ℕ) (g : Fin (n + 1) → Fin a ⊕ Fin b)
        (hg_inj : Function.Injective g)
        (hg_adj : ∀ k : Fin n, B.Adj (g k.castSucc) (g k.succ)),
        ∃ Q : B.Walk (g 0) (g ⟨n, by omega⟩), Q.IsPath ∧ Q.length = n ∧
          ∀ z ∈ Q.support, ∃ i : Fin (n + 1), z = g i := by
      intro n
      induction n with
      | zero =>
        intro g _ _
        refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
        intro z hz; simp at hz; exact ⟨0, hz⟩
      | succ n ih =>
        intro g hg_inj hg_adj
        let g' : Fin (n + 1) → Fin a ⊕ Fin b := fun k => g k.succ
        have hg'_inj : Function.Injective g' := fun i j h => Fin.succ_injective _ (hg_inj h)
        have hg'_adj : ∀ k : Fin n, B.Adj (g' k.castSucc) (g' k.succ) := fun k => hg_adj k.succ
        obtain ⟨Q', hQ'p, hQ'l, hQ's⟩ := ih g' hg'_inj hg'_adj
        have hstep : B.Adj (g 0) (g' 0) := hg_adj 0
        let Q : B.Walk (g 0) (g ⟨n + 1, by omega⟩) := Walk.cons hstep Q'
        have hnotmem : g 0 ∉ Q'.support := by
          intro hm; obtain ⟨i, hi⟩ := hQ's _ hm
          exact Fin.succ_ne_zero i (hg_inj hi).symm
        refine ⟨Q, Walk.IsPath.cons hQ'p hnotmem, by simp [Q, hQ'l], ?_⟩
        intro z hz
        simp only [Q, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨0, rfl⟩
        · obtain ⟨i, rfl⟩ := hQ's z hz'; exact ⟨i.succ, rfl⟩
    cases v with
    | inl u1 =>
      cases w with
      | inr w2 => simp at hsame
      | inl u2 =>
        have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inl u2
          else if k.val = 2 * (t + 1) then inl u1
          else
            let s := k.val - 1
            if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CObj.lSet, CObj.rSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (inr.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have heq := Fin.mk.inj (C.hx (inl.inj hij))
                have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
                  convert heq using 2 <;> omega
                have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj.symm
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + (s / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inl u2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inl u1 := by simp [g]
        let Q' : B.Walk (inl u2) (inl u1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, Walk.length_reverse, t]
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
    | inr w1 =>
      cases w with
      | inl u2 => simp at hsame
      | inr w2 =>
        have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inr w2
          else if k.val = 2 * (t + 1) then inr w1
          else
            let s := k.val - 1
            if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CObj.lSet, CObj.rSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hx (inl.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (inr.inj hij)))
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inr w2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inr w1 := by simp [g]
        let Q' : B.Walk (inr w2) (inr w1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, Walk.length_reverse, t]
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
  by_cases ht1 : t1 ≤ m - 3
  · obtain ⟨P, hPp, hPl, hPs⟩ := build_path d1 hd1 C1 hv1 hw1 a1 ha1 b1 hb1 (by omega)
    have hdisj2 : ∀ z ∈ P.support, ¬ inC C2 z := by
      intro z hz hC2
      rcases hPs z hz with rfl | rfl | hC1
      · exact hv2 hC2
      · exact hw2 hC2
      · exact hdisjC z ⟨hC1, hC2⟩
    exact c2m_s hm hd2 (by omega) (by omega) C2 hsame P hPp hPl hdisj2
      a2 ha2 b2 hb2 (by omega)
  · have ht2 : t2 ≤ m - 3 := by omega
    obtain ⟨P, hPp, hPl, hPs⟩ := build_path d2 hd2 C2 hv2 hw2 a2 ha2 b2 hb2 (by omega)
    have hdisj1 : ∀ z ∈ P.support, ¬ inC C1 z := by
      intro z hz hC1
      rcases hPs z hz with rfl | rfl | hC2
      · exact hv1 hC1
      · exact hw1 hC1
      · exact hdisjC z ⟨hC1, hC2⟩
    exact c2m_s hm hd1 (by omega) (by omega) C1 hsame P hPp hPl hdisj1
      a1 ha1 b1 hb1 (by omega)

def swapGraph {a b : ℕ} (G : SG (Fin a ⊕ Fin b)) : SG (Fin b ⊕ Fin a) :=
  { Adj := fun u v => G.Adj u.swap v.swap
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
def CObj.swap {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) :
    CObj (swapGraph B) m d where
  x := C.y
  y := fun i => C.x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
  hx := C.hy
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have hi := i.isLt; have hj := j.isLt
    have hL : 0 < m + d := by omega
    have hi' : (i.val + 1) % (m + d) = if i.val + 1 < m + d then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h1' : i.val + 1 = m + d := by omega
        rw [h1', Nat.mod_self]
    have hj' : (j.val + 1) % (m + d) = if j.val + 1 < m + d then j.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h2' : j.val + 1 = m + d := by omega
        rw [h2', Nat.mod_self]
    rw [hi', hj'] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => C.hyx i
  hyx := fun i => C.hxy ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
lemma attS_swap_card {a b m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    (attS C.swap v.swap).card = (attS C v).card := by
  have hL : 0 < m + d := NeZero.pos (m + d)
  cases v with
  | inl u =>
    change (attS C.swap (inr u)).card = (attS C (inl u)).card
    unfold attS
    congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
    change B.Adj (inr (C.y (zFin j))) (inl u) ↔ B.Adj (inl u) (inr (C.y (zFin j)))
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | inr w =>
    change (attS C.swap (inl w)).card = (attS C (inr w)).card
    unfold attS
    refine card_bij (fun j _ => j + (1 : ZMod (m + d))) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hval : zFin (j + (1 : ZMod (m + d))) = ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩ := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        rw [ZMod.val_add, h1, Nat.add_mod_mod]
      rw [hval]
      change B.Adj (inr w) (inl (C.x ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩)) at hj
      exact hj.symm
    · intro j1 _ j2 _ heq; exact add_right_cancel heq
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨i - (1 : ZMod (m + d)), mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel i 1⟩
      have hval : (⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩ : Fin (m + d)) = zFin i := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        have h2 : ((i - (1 : ZMod (m + d))) + (1 : ZMod (m + d))).val = i.val := by rw [sub_add_cancel]
        rw [ZMod.val_add, h1, Nat.add_mod_mod] at h2; exact h2
      change B.Adj (inr w) (inl (C.x ⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩))
      rw [hval]; exact hi.symm
lemma cfp {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (AC : Finset (Fin a)) (YC : Finset (Fin b)) :
    (univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
          G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)
  let E1 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧ G.Adj (inl p.1) (inr p.2)
  let E3 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp2.1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h hp1.2.1
    · exact h hp1.1
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p hp12 hp3
    simp only [E1, E2, E3, mem_union, mem_filter, mem_univ, true_and] at hp12 hp3
    rcases hp12 with h1 | h2
    · exact hp3.1 h1.1
    · rcases h2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp3.1 h
      · exact hp3.2.1 h
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p; simp only [E, E1, E2, E3, mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : p.1 ∈ AC <;> by_cases h2 : p.2 ∈ YC <;> tauto
  change E.card = E1.card + E2.card + E3.card
  rw [hunion, card_union_of_disjoint h12_3, card_union_of_disjoint h12]
lemma extC {a b k : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (AC : Finset (Fin a)) (YC : Finset (Fin b))
    (hAC : AC.card = k) (hYC : YC.card = k) :
    k ≤ a ∧ k ≤ b ∧
    ∃ (G' : SG (Fin (a - k) ⊕ Fin (b - k)))
      (f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b)),
      (∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ v, (f v).isLeft ↔ v.isLeft) ∧
      (∀ u v, G'.Adj u v ↔ G.Adj (f u) (f v)) ∧
      (∀ x : Fin (a - k), ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∉ AC) ∧
      (∀ y : Fin (b - k), ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∉ YC) ∧
      (∀ x0 : Fin a, x0 ∉ AC → ∃ x : Fin (a - k), f (inl x) = inl x0) ∧
      (∀ y0 : Fin b, y0 ∉ YC → ∃ y : Fin (b - k), f (inr y) = inr y0) ∧
      (univ.filter fun p : Fin (a - k) × Fin (b - k) =>
        G'.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)).card := by
  have hka : k ≤ a := by
    calc k = AC.card := hAC.symm
      _ ≤ Fintype.card (Fin a) := card_le_univ _
      _ = a := Fintype.card_fin a
  have hkb : k ≤ b := by
    calc k = YC.card := hYC.symm
      _ ≤ Fintype.card (Fin b) := card_le_univ _
      _ = b := Fintype.card_fin b
  refine ⟨hka, hkb, ?_⟩
  have hAc : ACᶜ.card = a - k := by rw [Finset.card_compl, Fintype.card_fin, hAC]
  have hYc : YCᶜ.card = b - k := by rw [Finset.card_compl, Fintype.card_fin, hYC]
  let eA : Fin (a - k) ≃ {x : Fin a // x ∈ ACᶜ} := (ACᶜ.equivFinOfCardEq hAc).symm
  let eY : Fin (b - k) ≃ {y : Fin b // y ∈ YCᶜ} := (YCᶜ.equivFinOfCardEq hYc).symm
  let f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b) :=
    { toFun := fun | inl x => inl (eA x).1 | inr y => inr (eY y).1
      inj' := fun u v huv => by
        cases u <;> cases v
        · exact congrArg inl (eA.injective (Subtype.ext (inl.inj huv)))
        · cases huv
        · cases huv
        · exact congrArg inr (eY.injective (Subtype.ext (inr.inj huv))) }
  let G' : SG (Fin (a - k) ⊕ Fin (b - k)) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', f, fun u v h => by cases u <;> cases v <;> exact hbip _ _ h,
    fun v => by cases v <;> rfl, fun _ _ => Iff.rfl,
    fun x => ⟨(eA x).1, rfl, mem_compl.mp (eA x).2⟩,
    fun y => ⟨(eY y).1, rfl, mem_compl.mp (eY y).2⟩,
    fun x0 hx0 => ⟨eA.symm ⟨x0, mem_compl.mpr hx0⟩, congrArg inl (congrArg Subtype.val (eA.apply_symm_apply _))⟩,
    fun y0 hy0 => ⟨eY.symm ⟨y0, mem_compl.mpr hy0⟩, congrArg inr (congrArg Subtype.val (eY.apply_symm_apply _))⟩, ?_⟩
  refine card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨mem_compl.mp (eA p.1).2, mem_compl.mp (eY p.2).2, hp⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
      (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(eA.symm ⟨q.1, mem_compl.mpr hq.1⟩, eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change G.Adj (inl (eA (eA.symm ⟨q.1, mem_compl.mpr hq.1⟩)).1)
        (inr (eY (eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩)).1)
      rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
    · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
lemma sa_cr {a b aR bR m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (AL : Finset (Fin a)) (YR : Finset (Fin b))
    (hdisjL : Disjoint AL C.lSet) (hdisjR : Disjoint YR C.rSet)
    (hAL_sub : ∀ x : Fin aR, ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∈ AL)
    (hYR_sub : ∀ y : Fin bR, ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∈ YR)
    (hAL_surj : ∀ x0 ∈ AL, ∃ x : Fin aR, f (inl x) = inl x0)
    (hYR_surj : ∀ y0 ∈ YR, ∃ y : Fin bR, f (inr y) = inr y0) :
    (∑ v : Fin aR ⊕ Fin bR, (attS C (f v)).card) =
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ C.lSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ YR ∧ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ AL ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    exact Finset.disjoint_left.mp hdisjL hp2.1 hp1.1
  have hun : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C.lSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)) = E1 ∪ E2 := by
    ext p; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and]; tauto
  rw [hun, card_union_of_disjoint hdisj, Fintype.sum_sum_type]
  have hL_sum : (∑ x : Fin aR, (attS C (f (inl x))).card) = E2.card := by
    let gL : Fin aR → Fin a := fun x => choose (hAL_sub x)
    have hgL_eq : ∀ x, f (inl x) = inl (gL x) := fun x => (choose_spec (hAL_sub x)).1
    have hgL_mem : ∀ x, gL x ∈ AL := fun x => (choose_spec (hAL_sub x)).2
    have hE2_eq : E2 = univ.biUnion (fun x : Fin aR =>
        (attS C (f (inl x))).image (fun j : ZMod (m + d) => (gL x, C.y (zFin j)))) := by
      ext ⟨u, v⟩; simp only [E2, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · rintro ⟨huAL, hvC, hadj⟩
        obtain ⟨x, hfx⟩ := hAL_surj u huAL
        obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
        have hgx : gL x = u := inl.inj ((hgL_eq x).symm.trans hfx)
        refine ⟨x, (j.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfx]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hgx, hz]
      · rintro ⟨x, j, hj, hpair⟩
        rw [hgL_eq x] at hj
        have hu : gL x = u := congrArg Prod.fst hpair
        have hv : C.y (zFin j) = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨hgL_mem x, mem_image_of_mem _ (mem_univ _), (mem_filter.mp hj).2⟩
    rw [hE2_eq, card_biUnion]
    · refine sum_congr rfl fun x _ => (card_image_of_injective _ fun j1 j2 h => zFin_injective (C.hy (congrArg Prod.snd h))).symm
    · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := mem_image.mp hp2
      have hfst : gL x1 = gL x2 := (congrArg Prod.fst h2).symm
      exact hne (inl.inj (f.injective (by rw [hgL_eq x1, hgL_eq x2, hfst])))
  have hR_sum : (∑ y : Fin bR, (attS C (f (inr y))).card) = E1.card := by
    let gR : Fin bR → Fin b := fun y => choose (hYR_sub y)
    have hgR_eq : ∀ y, f (inr y) = inr (gR y) := fun y => (choose_spec (hYR_sub y)).1
    have hgR_mem : ∀ y, gR y ∈ YR := fun y => (choose_spec (hYR_sub y)).2
    have hE1_eq : E1 = univ.biUnion (fun y : Fin bR =>
        (attS C (f (inr y))).image (fun i : ZMod (m + d) => (C.x (zFin i), gR y))) := by
      ext ⟨u, v⟩; simp only [E1, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · rintro ⟨huC, hvYR, hadj⟩
        obtain ⟨y, hfy⟩ := hYR_surj v hvYR
        obtain ⟨i, _, rfl⟩ := mem_image.mp huC
        have hgy : gR y = v := inr.inj ((hgR_eq y).symm.trans hfy)
        refine ⟨y, (i.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfy]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hgy, hz]
      · rintro ⟨y, i, hi, hpair⟩
        rw [hgR_eq y] at hi
        have hu : C.x (zFin i) = u := congrArg Prod.fst hpair
        have hv : gR y = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨mem_image_of_mem _ (mem_univ _), hgR_mem y, (mem_filter.mp hi).2⟩
    rw [hE1_eq, card_biUnion]
    · refine sum_congr rfl fun y _ => (card_image_of_injective _ fun i1 i2 h => zFin_injective (C.hx (congrArg Prod.fst h))).symm
    · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨i1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨i2, _, h2⟩ := mem_image.mp hp2
      have hsnd : gR y1 = gR y2 := (congrArg Prod.snd h2).symm
      exact hne (inr.inj (f.injective (by rw [hgR_eq y1, hgR_eq y2, hsnd])))
  omega
noncomputable def liftC {a b a' b' m d : ℕ}
    {B : SG (Fin a ⊕ Fin b)} {G' : SG (Fin a' ⊕ Fin b')}
    (f : (Fin a' ⊕ Fin b') ↪ (Fin a ⊕ Fin b))
    (hfAdj : ∀ u v, G'.Adj u v → B.Adj (f u) (f v))
    (hfL : ∀ x : Fin a', ∃ x0 : Fin a, f (inl x) = inl x0)
    (hfR : ∀ y : Fin b', ∃ y0 : Fin b, f (inr y) = inr y0)
    (C : CObj G' m d) : CObj B m d where
  x := fun i => choose (hfL (C.x i))
  y := fun j => choose (hfR (C.y j))
  hx := fun i j hij => C.hx (inl.inj (f.injective (by
    dsimp only at hij
    rw [choose_spec (hfL (C.x i)), choose_spec (hfL (C.x j)), hij])))
  hy := fun i j hij => C.hy (inr.inj (f.injective (by
    dsimp only at hij
    rw [choose_spec (hfR (C.y i)), choose_spec (hfR (C.y j)), hij])))
  hxy := fun i => by
    have h := hfAdj _ _ (C.hxy i)
    rwa [choose_spec (hfL (C.x i)), choose_spec (hfR (C.y i))] at h
  hyx := fun i => by
    have h := hfAdj _ _ (C.hyx i)
    rwa [choose_spec (hfR (C.y i)), choose_spec (hfL (C.x _))] at h
lemma ed_r2 {a b : ℕ} (B : SG (Fin a ⊕ Fin b))
    (A1 A2 : Finset (Fin a)) (Y1 Y2 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hY12 : Disjoint Y1 Y2) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)
  let c : Fin a × Fin b → Fin 6 := fun p =>
    if p.1 ∈ A1 ∧ p.2 ∈ Y1 then 0
    else if p.1 ∈ A2 ∧ p.2 ∈ Y2 then 1
    else if (p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1) then 2
    else if (p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1) then 3
    else if (p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2) then 4
    else 5
  have hsum : E.card = ∑ i : Fin 6, (E.filter fun p => c p = i).card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp [mem_biUnion]
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hij ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [hsum, Fin.sum_univ_six]
  have h0 : E.filter (fun p => c p = 0) = univ.filter (fun p => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all
  have h1 : E.filter (fun p => c p = 1) = univ.filter (fun p => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h2 : E.filter (fun p => c p = 2) = univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h3 : E.filter (fun p => c p = 3) = univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h4 : E.filter (fun p => c p = 4) = univ.filter (fun p => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h5 : E.filter (fun p => c p = 5) = univ.filter (fun p => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  rw [h0, h1, h2, h3, h4, h5]
lemma ed_r3 {a b : ℕ} (B : SG (Fin a ⊕ Fin b))
    (A1 A2 A3 : Finset (Fin a)) (Y1 Y2 Y3 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hA13 : Disjoint A1 A3) (hA23 : Disjoint A2 A3)
    (hY12 : Disjoint Y1 Y2) (hY13 : Disjoint Y1 Y3) (hY23 : Disjoint Y2 Y3) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card := by
  have h1 := cfp B (A1 ∪ A2 ∪ A3) (Y1 ∪ Y2 ∪ Y3)
  have hsplit_eq : ∀ (S A B' : Finset (Fin a × Fin b)),
      (∀ p, p ∈ S ↔ p ∈ A ∨ p ∈ B') → (∀ p, ¬ (p ∈ A ∧ p ∈ B')) → S.card = A.card + B'.card := by
    intro S A B' hS hD
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun p ha hb => hD p ⟨ha, hb⟩)]
    congr 1; ext p; simp only [mem_union, hS]
  have ha12 := Finset.disjoint_left.mp hA12; have ha13 := Finset.disjoint_left.mp hA13; have ha23 := Finset.disjoint_left.mp hA23
  have hy12 := Finset.disjoint_left.mp hY12; have hy13 := Finset.disjoint_left.mp hY13; have hy23 := Finset.disjoint_left.mp hY23
  have h_in_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    let S0 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)
    let P1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)
    let P2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)
    let P3 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)
    let P12 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let P13 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let P23 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)
    have s1 := hsplit_eq S0 P1 (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by
        simp only [S0, P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨(h1 | h2) | h3, (y1 | y2) | y3, hadj⟩
          · exact Or.inl ⟨h1, y1, hadj⟩
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, y2⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inl ⟨h1, y3⟩, hadj⟩))
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h2, y1⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, y2, hadj⟩))))
          · exact Or.inr (Or.inr ⟨Or.inl ⟨h2, y3⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inr ⟨h3, y1⟩, hadj⟩))
          · exact Or.inr (Or.inr ⟨Or.inr ⟨h3, y2⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, y3, hadj⟩))))
        · rintro (⟨h1, y1, hadj⟩ | ((((⟨h2, y2, hadj⟩ | ⟨h3, y3, hadj⟩) | ⟨⟨h1, y2⟩ | ⟨h2, y1⟩, hadj⟩) | ⟨⟨h1, y3⟩ | ⟨h3, y1⟩, hadj⟩) | ⟨⟨h2, y3⟩ | ⟨h3, y2⟩, hadj⟩))
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inr h3, Or.inr y3, hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inr y2), hadj⟩)
      (fun p ⟨h1, hr⟩ => by
        simp only [P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩)
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h
        · exact hy12 h1.2.1 h
        · exact ha12 h1.1 h
        · exact hy13 h1.2.1 h
        · exact ha13 h1.1 h
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h)
    have s2 := hsplit_eq (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23) P2 (P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with (((⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
        · exact ha23 h1.1 h
        · exact ha12 h h1.1
        · exact hy12 h h1.2.1
        · exact ha12 h h1.1
        · exact ha23 h1.1 h
        · exact hy23 h1.2.1 h
        · exact ha23 h1.1 h)
    have s3 := hsplit_eq (P3 ∪ P12 ∪ P13 ∪ P23) P3 (P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
        · exact ha13 h h1.1
        · exact ha23 h h1.1
        · exact ha13 h h1.1
        · exact hy13 h h1.2.1
        · exact ha23 h h1.1
        · exact hy23 h h1.2.1)
    have s4 := hsplit_eq (P12 ∪ P13 ∪ P23) P12 (P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨hl, hr⟩ => by
        simp only [P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h)
    have s5 := hsplit_eq (P13 ∪ P23) P13 P23
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [P13, P23, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha12 h1 h
        · exact hy23 h h2
        · exact ha23 h h1
        · exact hy12 h2 h)
    change S0.card = P1.card + P2.card + P3.card + P12.card + P13.card + P23.card
    omega
  have h_cr_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    let C0 := univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧ B.Adj (inl p.1) (inr p.2)
    let C1' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let C2' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)
    let C3' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)
    have t1 := hsplit_eq C0 C1' (C2' ∪ C3')
      (fun p => by
        simp only [C0, C1', C2', C3', mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨ha, hy⟩ | ⟨ha, hy⟩, hadj⟩
          · rcases ha with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inl ⟨h1, hy⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inl ⟨h2, hy⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inl ⟨h3, hy⟩, hadj⟩)
          · rcases hy with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inr ⟨ha, h1⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inr ⟨ha, h2⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inr ⟨ha, h3⟩, hadj⟩)
        · rintro (⟨⟨h1, hy⟩ | ⟨ha, h1⟩, hadj⟩ | (⟨⟨h2, hy⟩ | ⟨ha, h2⟩, hadj⟩ | ⟨⟨h3, hy⟩ | ⟨ha, h3⟩, hadj⟩))
          · exact ⟨Or.inl ⟨Or.inl (Or.inl h1), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inl h1)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inl (Or.inr h2), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inr h2)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inr h3, hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inr h3⟩, hadj⟩)
      (fun p ⟨hl, hr⟩ => by
        simp only [C1', C2', C3', mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
        · exact ha12 h1 h
        · exact h2 (Or.inl (Or.inr h))
        · exact ha13 h1 h
        · exact h2 (Or.inr h)
        · exact h1 (Or.inl (Or.inr h))
        · exact hy12 h2 h
        · exact h1 (Or.inr h)
        · exact hy13 h2 h)
    have t2 := hsplit_eq (C2' ∪ C3') C2' C3'
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [C2', C3', mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha23 h1 h
        · exact h2 (mem_union_right _ h)
        · exact h1 (mem_union_right _ h)
        · exact hy23 h2 h)
    change C0.card = C1'.card + C2'.card + C3'.card
    omega
  omega

/- Auxiliary lemmas for H1 SetupEngines -/

lemma swapGraph_bip {a b : ℕ} {G : SG (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ∀ u v, (swapGraph G).Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v huv
  have h := hbip u.swap v.swap huv
  cases u <;> cases v <;> simpa using h

lemma swapGraph_copy {a b : ℕ} {G : SG (Fin a ⊕ Fin b)} :
    swapGraph G ⊑ G :=
  ⟨⟨⟨Sum.swap, fun h => h⟩, fun u v h => by
    change u.swap = v.swap at h
    cases u <;> cases v <;> simp_all⟩⟩

lemma attS_zmod_forb {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      x + (t : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx t ht2 htd
  have h1 := attS_forb_step hm hd C v hv hnoMid x hx t ht2 htd
  have heq : x + (t : ZMod (m + d)) = (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  rwa [heq]

lemma attS_card_le_dCSharp {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hCC : CrossAndChordEngines) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (attS C v).card ≤ dCSharp m d := by
  letI : NeZero (m + d) := ⟨by omega⟩
  exact hCC.1 m d hm hd (attS C v) (attS_zmod_forb hm hd C v hv hnoMid)

lemma eC_swap_eq {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) :
    (univ.filter fun p : Fin b × Fin a =>
      p.1 ∈ C.swap.lSet ∧ p.2 ∈ C.swap.rSet ∧ (swapGraph B).Adj (inl p.1) (inr p.2)).card =
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
  have hL_eq : C.swap.lSet = C.rSet := rfl
  have hR_eq : C.swap.rSet = C.lSet := by
    ext x; simp only [CObj.rSet, CObj.lSet, CObj.swap, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      have hL : 0 < m + d := by have := i.isLt; omega
      let j : Fin (m + d) := ⟨(i.val + (m + d) - 1) % (m + d), Nat.mod_lt _ hL⟩
      refine ⟨j, ?_⟩
      congr 1; apply Fin.ext; dsimp only [j]
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · have h1 : (0 + (m + d) - 1) % (m + d) = m + d - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hi0, h1]
        have h2 : m + d - 1 + 1 = m + d := by omega
        rw [h2, Nat.mod_self]
      · have h1 : (i.val + (m + d) - 1) % (m + d) = i.val - 1 := by
          have : i.val + (m + d) - 1 = (i.val - 1) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : i.val - 1 + 1 = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt hi]
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [hL_eq] at hp; rw [hR_eq] at hp
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, hL_eq, hR_eq]
    exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩


lemma e12_le_deg {a b m d1 d2 : ℕ} [NeZero (m + d1)]
    {B : SG (Fin a ⊕ Fin b)}
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (W1 : ℕ) (hW1 : ∀ v, inC C2 v → (attS C1 v).card ≤ W1) :
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ 2 * (m + d2) * W1 := by
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)
  have hsub : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)) ⊆ E1 ∪ E2 := by
    intro p hp; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, hp.2⟩
    · exact Or.inr ⟨h1, h2, hp.2⟩
  have hE1_le : E1.card ≤ (m + d2) * W1 := by
    have hE1_sub : E1 ⊆ univ.biUnion (fun j : Fin (m + d2) =>
        (attS C1 (inr (C2.y j))).image (fun i : ZMod (m + d1) => (C1.x (zFin i), C2.y j))) := by
      intro ⟨u, v⟩ hp; simp only [E1, mem_filter, mem_univ, true_and] at hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp.1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp.2.1
      refine mem_biUnion.mpr ⟨j, mem_univ j, mem_image.mpr ⟨(i.val : ZMod (m + d1)), ?_, ?_⟩⟩
      · simp only [attS, mem_filter, mem_univ, true_and]
        have hz : zFin (i.val : ZMod (m + d1)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        rw [hz]; exact hp.2.2
      · have hz : zFin (i.val : ZMod (m + d1)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        rw [hz]
    calc E1.card ≤ (univ.biUnion (fun j : Fin (m + d2) =>
          (attS C1 (inr (C2.y j))).image (fun i : ZMod (m + d1) => (C1.x (zFin i), C2.y j)))).card :=
          card_le_card hE1_sub
      _ ≤ ∑ j : Fin (m + d2), ((attS C1 (inr (C2.y j))).image (fun i : ZMod (m + d1) => (C1.x (zFin i), C2.y j))).card :=
          card_biUnion_le
      _ ≤ ∑ j : Fin (m + d2), (attS C1 (inr (C2.y j))).card :=
          sum_le_sum fun j _ => card_image_le
      _ ≤ ∑ _j : Fin (m + d2), W1 :=
          sum_le_sum fun j _ => hW1 (inr (C2.y j)) (mem_image_of_mem C2.y (mem_univ j))
      _ = (m + d2) * W1 := by simp
  have hE2_le : E2.card ≤ (m + d2) * W1 := by
    have hE2_sub : E2 ⊆ univ.biUnion (fun i : Fin (m + d2) =>
        (attS C1 (inl (C2.x i))).image (fun j : ZMod (m + d1) => (C2.x i, C1.y (zFin j)))) := by
      intro ⟨u, v⟩ hp; simp only [E2, mem_filter, mem_univ, true_and] at hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp.1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp.2.1
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨(j.val : ZMod (m + d1)), ?_, ?_⟩⟩
      · simp only [attS, mem_filter, mem_univ, true_and]
        have hz : zFin (j.val : ZMod (m + d1)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        rw [hz]; exact hp.2.2
      · have hz : zFin (j.val : ZMod (m + d1)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        rw [hz]
    calc E2.card ≤ (univ.biUnion (fun i : Fin (m + d2) =>
          (attS C1 (inl (C2.x i))).image (fun j : ZMod (m + d1) => (C2.x i, C1.y (zFin j))))).card :=
          card_le_card hE2_sub
      _ ≤ ∑ i : Fin (m + d2), ((attS C1 (inl (C2.x i))).image (fun j : ZMod (m + d1) => (C2.x i, C1.y (zFin j)))).card :=
          card_biUnion_le
      _ ≤ ∑ i : Fin (m + d2), (attS C1 (inl (C2.x i))).card :=
          sum_le_sum fun i _ => card_image_le
      _ ≤ ∑ _i : Fin (m + d2), W1 :=
          sum_le_sum fun i _ => hW1 (inl (C2.x i)) (mem_image_of_mem C2.x (mem_univ i))
      _ = (m + d2) * W1 := by simp
  have h1 := le_trans (card_le_card hsub) (card_union_le E1 E2)
  have hmul : 2 * (m + d2) * W1 = (m + d2) * W1 + (m + d2) * W1 := by ring
  rw [hmul]; omega

lemma no_cycle_of_small_right {a b k : ℕ} (hk : 2 ≤ k) (hb : b < k)
    (G : SG (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ¬ (cG (2 * k) ⊑ G) := by
  intro hcyc
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨_, y, _, hy, _, _⟩ := unpC hk G hG hcyc
  have hle : k ≤ b := by
    calc k = (univ : Finset (Fin k)).card := (card_fin k).symm
      _ = (univ.image y).card := (card_image_of_injective _ hy).symm
      _ ≤ (univ : Finset (Fin b)).card := card_le_univ _
      _ = b := card_fin b
  omega


/-! ### Part 2: `CObj.reindex`, `CObj.rev`, `eC12_le_16`, `svBoundMicro`, and `edgeCK`/`crossGhlm` Bridges -/

private def CObj.reindex {a b m d h : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (hh1 : 1 ≤ h) (hh2 : h < m + d) : CObj B h (m + d - h) := by
  have heq : h + (m + d - h) = m + d := by omega
  exact
    { x := fun i => C.x (finCongr heq i)
      y := fun i => C.y (finCongr heq i)
      hx := fun i j hij => (finCongr heq).injective (C.hx hij)
      hy := fun i j hij => (finCongr heq).injective (C.hy hij)
      hxy := fun i => C.hxy (finCongr heq i)
      hyx := fun i => by
        have h1 := C.hyx (finCongr heq i)
        have hf : finCongr heq ⟨(i.val + 1) % (h + (m + d - h)), Nat.mod_lt _ (by omega)⟩ =
            ⟨((finCongr heq i).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; change (i.val + 1) % (h + (m + d - h)) = (i.val + 1) % (m + d)
          exact congrArg ((i.val + 1) % ·) heq
        rwa [hf] }

private lemma inC_reindex {a b m d h : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (hh1 : 1 ≤ h) (hh2 : h < m + d) (w : Fin a ⊕ Fin b) :
    inC (C.reindex hh1 hh2) w ↔ inC C w := by
  have heq : h + (m + d - h) = m + d := by omega
  cases w with
  | inl u =>
    simp only [inC, CObj.lSet, CObj.reindex, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨finCongr heq i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(finCongr heq).symm i, by simp⟩
  | inr v =>
    simp only [inC, CObj.rSet, CObj.reindex, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨finCongr heq i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(finCongr heq).symm i, by simp⟩

private lemma attS_reindex_mem {a b m d h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < m + d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    letI : NeZero (m + d) := ⟨by omega⟩
    letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
    ∀ z ∈ attS C v, (z.val : ZMod (h + (m + d - h))) ∈ attS (C.reindex hh1 hh2) v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
  have heq : h + (m + d - h) = m + d := by omega
  intro z hz
  have hzf : finCongr heq (zFin (z.val : ZMod (h + (m + d - h)))) = zFin z := by
    apply Fin.ext
    change (z.val : ZMod (h + (m + d - h))).val = z.val
    exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt z; omega)
  cases v with
  | inl u =>
    simp only [attS, mem_filter, mem_univ, true_and] at hz ⊢
    change B.Adj (inl u) (inr (C.y (finCongr heq (zFin (z.val : ZMod (h + (m + d - h)))))))
    rw [hzf]; exact hz
  | inr w =>
    simp only [attS, mem_filter, mem_univ, true_and] at hz ⊢
    change B.Adj (inl (C.x (finCongr heq (zFin (z.val : ZMod (h + (m + d - h))))))) (inr w)
    rw [hzf]; exact hz

private lemma zmod_sub_val_reindex {L L' : ℕ} [NeZero L] [NeZero L'] (heq : L' = L) (a1 a2 : ZMod L) :
    ((a1.val : ZMod L') - (a2.val : ZMod L')).val = (a1 - a2).val := by
  subst heq
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private def CObj.rev {a b m d : ℕ} (hL : 2 ≤ m + d) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) : CObj B m d where
  x := fun i => C.x ⟨m + d - 1 - i.val, by have := i.isLt; omega⟩
  y := fun i => C.y ⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩
  hx := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hy hij)
    have hi := i.isLt; have hj := j.isLt
    have hm : ∀ k : ℕ, k < m + d → (2 * (m + d) - 2 - k) % (m + d) =
        if k ≤ m + d - 2 then m + d - 2 - k else m + d - 1 := by
      intro k hk
      by_cases hle : k ≤ m + d - 2
      · rw [if_pos hle]
        have : 2 * (m + d) - 2 - k = (m + d - 2 - k) + (m + d) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hle]
        have : 2 * (m + d) - 2 - k = m + d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hm i.val hi, hm j.val hj] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => by
    have hi := i.isLt
    have h := (C.hyx ⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩).symm
    have hstep : (((2 * (m + d) - 2 - i.val) % (m + d)) + 1) % (m + d) = m + d - 1 - i.val := by
      by_cases hle : i.val ≤ m + d - 2
      · have h1 : (2 * (m + d) - 2 - i.val) % (m + d) = m + d - 2 - i.val := by
          have : 2 * (m + d) - 2 - i.val = (m + d - 2 - i.val) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show m + d - 2 - i.val + 1 = m + d - 1 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      · have hi_eq : i.val = m + d - 1 := by omega
        rw [hi_eq]
        have h1 : (2 * (m + d) - 2 - (m + d - 1)) % (m + d) = m + d - 1 := by
          have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show m + d - 1 + 1 = m + d by omega, Nat.mod_self]; omega
    convert h using 3; exact Fin.ext hstep.symm
  hyx := fun i => by
    have hi := i.isLt
    have h := (C.hxy ⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩).symm
    have hstep : m + d - 1 - (i.val + 1) % (m + d) = (2 * (m + d) - 2 - i.val) % (m + d) := by
      by_cases hle : i.val ≤ m + d - 2
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m + d)]
        have h1 : (2 * (m + d) - 2 - i.val) % (m + d) = m + d - 2 - i.val := by
          have : 2 * (m + d) - 2 - i.val = (m + d - 2 - i.val) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; omega
      · have hi_eq : i.val = m + d - 1 := by omega
        rw [hi_eq, show m + d - 1 + 1 = m + d by omega, Nat.mod_self, Nat.sub_zero]
        have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    convert h using 3; exact Fin.ext hstep

private lemma inC_rev {a b m d : ℕ} (hL : 2 ≤ m + d) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (w : Fin a ⊕ Fin b) : inC (C.rev hL) w ↔ inC C w := by
  cases w with
  | inl u =>
    simp only [inC, CObj.lSet, CObj.rev, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; refine ⟨⟨m + d - 1 - i.val, by have := i.isLt; omega⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  | inr v =>
    simp only [inC, CObj.rSet, CObj.rev, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only
      have hi := i.isLt
      by_cases hle : i.val ≤ m + d - 2
      · have h1 : (2 * (m + d) - 2 - i.val) % (m + d) = m + d - 2 - i.val := by
          have : 2 * (m + d) - 2 - i.val = (m + d - 2 - i.val) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : 2 * (m + d) - 2 - (m + d - 2 - i.val) = i.val + (m + d) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hi_eq : i.val = m + d - 1 := by omega
        rw [hi_eq]
        have h1 : (2 * (m + d) - 2 - (m + d - 1)) % (m + d) = m + d - 1 := by
          have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h1]

private lemma attS_rev_inl {a b m d : ℕ} [NeZero (m + d)] (hL : 2 ≤ m + d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (u : Fin a) (s : ZMod (m + d))
    (hs : s ∈ attS C (inl u)) :
    (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d)) ∈ attS (C.rev hL) (inl u) := by
  simp only [attS, mem_filter, mem_univ, true_and] at hs ⊢
  change B.Adj (inl u) (inr (C.y ⟨(2 * (m + d) - 2 - (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val) % (m + d), _⟩))
  have hval : (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val = (2 * (m + d) - 2 - s.val) % (m + d) :=
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
  have hs_lt := ZMod.val_lt s
  have hinv : (2 * (m + d) - 2 - (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val) % (m + d) = s.val := by
    rw [hval]
    by_cases hle : s.val ≤ m + d - 2
    · have h1 : (2 * (m + d) - 2 - s.val) % (m + d) = m + d - 2 - s.val := by
        have : 2 * (m + d) - 2 - s.val = (m + d - 2 - s.val) + (m + d) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : 2 * (m + d) - 2 - (m + d - 2 - s.val) = s.val + (m + d) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    · have h1 : s.val = m + d - 1 := by omega
      rw [h1]
      have h2 : (2 * (m + d) - 2 - (m + d - 1)) % (m + d) = m + d - 1 := by
        have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h2, h2]
  have hfin : (⟨(2 * (m + d) - 2 - (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val) % (m + d),
      Nat.mod_lt _ (by omega)⟩ : Fin (m + d)) = zFin s := Fin.ext hinv
  rw [hfin]; exact hs

private lemma attS_rev_inr {a b m d : ℕ} [NeZero (m + d)] (hL : 2 ≤ m + d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (w : Fin b) (t : ZMod (m + d))
    (ht : t ∈ attS C (inr w)) :
    ((m + d - 1 - t.val : ℕ) : ZMod (m + d)) ∈ attS (C.rev hL) (inr w) := by
  simp only [attS, mem_filter, mem_univ, true_and] at ht ⊢
  change B.Adj (inl (C.x ⟨m + d - 1 - (zFin ((m + d - 1 - t.val : ℕ) : ZMod (m + d))).val, _⟩)) (inr w)
  have ht_lt := ZMod.val_lt t
  have hval : (zFin ((m + d - 1 - t.val : ℕ) : ZMod (m + d))).val = m + d - 1 - t.val :=
    ZMod.val_natCast_of_lt (by omega)
  have hfin : (⟨m + d - 1 - (zFin ((m + d - 1 - t.val : ℕ) : ZMod (m + d))).val, by omega⟩ : Fin (m + d)) = zFin t := by
    apply Fin.ext; dsimp only; rw [hval]; dsimp only [zFin]; omega
  rw [hfin]; exact ht

/-- Direct 4-clique proof that any `C_{10}`-free graph on `C_{12}` has at most `16` edges. -/
private lemma eC12_le_16 (G : SG (Fin 6 ⊕ Fin 6))
    (hc1 : ∀ i : Fin 6, G.Adj (inl i) (inr i))
    (hc2 : ∀ i : Fin 6, G.Adj (inr i) (inl ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩))
    (hno : ¬ (cG 10 ⊑ G)) :
    (univ.filter fun p : Fin 6 × Fin 6 => G.Adj (inl p.1) (inr p.2)).card ≤ 16 := by
  let rot : ℕ → ℕ → Fin 6 := fun s k => ⟨(s + k) % 6, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : ∀ s (a b : ℕ), a < 6 → b < 6 → rot s a = rot s b → a = b := by
    intro s a b ha hb h
    have hv := congrArg Fin.val h; dsimp only [rot] at hv
    have hs : s % 6 < 6 := Nat.mod_lt s (by omega)
    have h1 : (s % 6 + a) % 6 = (s % 6 + b) % 6 := by
      have ha1 : (s % 6 + a) % 6 = (s + a) % 6 := by simp [Nat.add_mod]
      have hb1 : (s % 6 + b) % 6 = (s + b) % 6 := by simp [Nat.add_mod]
      omega
    omega
  have hc1r : ∀ s k, G.Adj (inl (rot s k)) (inr (rot s k)) := fun s k => hc1 (rot s k)
  have hc2r : ∀ s k, G.Adj (inr (rot s k)) (inl (rot s (k + 1))) := fun s k => by
    have h := hc2 (rot s k)
    have heq : (⟨((rot s k).val + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = rot s (k + 1) := by
      apply Fin.ext; dsimp only [rot]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rwa [heq] at h
  have hrot6 : ∀ s, rot s 6 = rot s 0 := fun s => Fin.ext (by
    dsimp only [rot]; rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, add_zero])
  have hc2r5 : ∀ s, G.Adj (inr (rot s 5)) (inl (rot s 0)) := fun s => by
    have h := hc2r s 5; rwa [hrot6 s] at h
  have hmkC10 : ∀ (s : ℕ) (side : Fin 10 → Bool) (idx : Fin 10 → ℕ),
      ((List.range 10).all fun i => (List.range 10).all fun j =>
        if hi : i < 10 then if hj : j < 10 then
          if i = j then true else decide (side ⟨i, hi⟩ ≠ side ⟨j, hj⟩ ∨ idx ⟨i, hi⟩ ≠ idx ⟨j, hj⟩)
        else true else true) = true →
      (∀ i : Fin 10, idx i < 6) →
      (∀ i : Fin 10,
        let v : Fin 10 → Fin 6 ⊕ Fin 6 := fun k => if side k then inl (rot s (idx k)) else inr (rot s (idx k))
        G.Adj (v i) (v (i + 1))) → False := by
    intro s side idx hdist hlt hadj
    let v : Fin 10 → Fin 6 ⊕ Fin 6 := fun k => if side k then inl (rot s (idx k)) else inr (rot s (idx k))
    have hinj : Function.Injective v := by
      intro a b hab
      by_contra hne
      have hne_v : a.val ≠ b.val := fun h => hne (Fin.ext h)
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdist a.val (List.mem_range.mpr a.isLt))
        b.val (List.mem_range.mpr b.isLt)
      simp only [a.isLt, b.isLt, ↓reduceDIte, hne_v, ↓reduceIte, decide_eq_true_eq] at h1
      dsimp only [v] at hab
      cases ha : side a <;> cases hb : side b
      · rw [ha, hb] at hab h1; simp only [Bool.false_eq_true, ↓reduceIte] at hab
        have hidx := hrot_inj s (idx a) (idx b) (hlt a) (hlt b) (inr.inj hab)
        rcases h1 with h | h <;> exact h (by first | rfl | exact hidx)
      · rw [ha, hb] at hab; simp at hab
      · rw [ha, hb] at hab; simp at hab
      · rw [ha, hb] at hab h1; simp only [↓reduceIte] at hab
        have hidx := hrot_inj s (idx a) (idx b) (hlt a) (hlt b) (inl.inj hab)
        rcases h1 with h | h <;> exact h (by first | rfl | exact hidx)
    exact hno (cycleGraph_of_seq (k := 5) (by omega) v hinj hadj)
  let altSide : Fin 10 → Bool := fun i => decide (i.val % 2 = 0)
  have hno_d1 : ∀ s : ℕ, ¬ G.Adj (inl (rot s 0)) (inr (rot s 1)) := by
    intro s h01
    let idx : Fin 10 → ℕ := fun i => match i.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 5 | _ => 5
    refine hmkC10 s altSide idx (by decide) (fun i => by fin_cases i <;> decide) (fun i => ?_)
    fin_cases i <;> dsimp only [altSide, idx] <;>
      first | exact h01 | exact hc1r s _ | exact hc2r s _ | exact (hc1r s _).symm | exact (hc2r s _).symm | exact hc2r5 s
  have hno_d4 : ∀ s : ℕ, ¬ G.Adj (inl (rot s 0)) (inr (rot s 4)) := by
    intro s h04
    let idx : Fin 10 → ℕ := fun i => match i.val with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3 | 8 => 4 | _ => 4
    refine hmkC10 s altSide idx (by decide) (fun i => by fin_cases i <;> decide) (fun i => ?_)
    fin_cases i <;> dsimp only [altSide, idx] <;>
      first | exact h04.symm | exact hc1r s _ | exact hc2r s _ | exact (hc1r s _).symm | exact (hc2r s _).symm
  have hno_A1 : ∀ s : ℕ, G.Adj (inl (rot s 0)) (inr (rot s 2)) → G.Adj (inl (rot s 1)) (inr (rot s 3)) → False := by
    intro s h1 h2
    let idx : Fin 10 → ℕ := fun i => match i.val with
      | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 5 | _ => 5
    refine hmkC10 s altSide idx (by decide) (fun i => by fin_cases i <;> decide) (fun i => ?_)
    fin_cases i <;> dsimp only [altSide, idx] <;>
      first | exact h1 | exact h2 | exact hc1r s _ | exact hc2r s _ | exact (hc1r s _).symm | exact (hc2r s _).symm | exact hc2r5 s
  have hno_A2 : ∀ s : ℕ, G.Adj (inl (rot s 0)) (inr (rot s 2)) → G.Adj (inl (rot s 2)) (inr (rot s 4)) → False := by
    intro s h1 h2
    let idx : Fin 10 → ℕ := fun i => match i.val with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 4 | 6 => 4 | 7 => 3 | 8 => 3 | _ => 2
    refine hmkC10 s altSide idx (by decide) (fun i => by fin_cases i <;> decide) (fun i => ?_)
    fin_cases i <;> dsimp only [altSide, idx] <;>
      first | exact h1.symm | exact h2 | exact hc1r s _ | exact hc2r s _ | exact (hc1r s _).symm | exact (hc2r s _).symm
  have hno_B1 : ∀ s : ℕ, G.Adj (inl (rot s 0)) (inr (rot s 3)) → G.Adj (inl (rot s 1)) (inr (rot s 4)) → False := by
    intro s h1 h2
    let idx : Fin 10 → ℕ := fun i => match i.val with
      | 0 => 0 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 1 | 7 => 4 | 8 => 5 | _ => 5
    refine hmkC10 s altSide idx (by decide) (fun i => by fin_cases i <;> decide) (fun i => ?_)
    fin_cases i <;> dsimp only [altSide, idx] <;>
      first | exact h1 | exact h2 | exact hc1r s _ | exact hc2r s _ | exact (hc1r s _).symm | exact (hc2r s _).symm | exact hc2r5 s
  have hno_B2 : ∀ s : ℕ, G.Adj (inl (rot s 0)) (inr (rot s 3)) → G.Adj (inl (rot s 2)) (inr (rot s 5)) → False := by
    intro s h1 h2
    let idx : Fin 10 → ℕ := fun i => match i.val with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 5 | 7 => 4 | 8 => 4 | _ => 3
    refine hmkC10 s altSide idx (by decide) (fun i => by fin_cases i <;> decide) (fun i => ?_)
    fin_cases i <;> dsimp only [altSide, idx] <;>
      first | exact h1.symm | exact h2 | exact hc1r s _ | exact hc2r s _ | exact (hc1r s _).symm | exact (hc2r s _).symm
  -- Partition Fin 6 x Fin 6 into 6 diagonals by (p.2.val + 6 - p.1.val) % 6!
  let E := univ.filter fun p : Fin 6 × Fin 6 => G.Adj (inl p.1) (inr p.2)
  let D : Fin 6 → Finset (Fin 6 × Fin 6) := fun t => E.filter fun p => (p.2.val + 6 - p.1.val) % 6 = t.val
  have hsum : E.card = ∑ t : Fin 6, (D t).card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp only [mem_biUnion, mem_univ, true_and, D, mem_filter]
      exact ⟨fun hp => ⟨⟨(p.2.val + 6 - p.1.val) % 6, Nat.mod_lt _ (by omega)⟩, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hab (Fin.ext ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2))
  have hD_le6 : ∀ t : Fin 6, (D t).card ≤ 6 := fun t => by
    calc (D t).card ≤ (univ.image fun i : Fin 6 => (i, rot i.val t.val)).card := by
          refine card_le_card fun p hp => ?_
          rw [mem_filter] at hp; rw [mem_image]
          refine ⟨p.1, mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
          dsimp only [rot]; have := p.1.isLt; have := p.2.isLt; have := t.isLt; omega
      _ ≤ 6 := card_image_le.trans (by simp)
  have hD1 : (D 1).card = 0 := by
    rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro p hp
    rw [mem_filter, mem_filter] at hp
    have heq : p.2 = rot p.1.val 1 := Fin.ext (by dsimp [rot]; have := p.1.isLt; have := p.2.isLt; omega)
    have h0 : p.1 = rot p.1.val 0 := Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt p.1.isLt).symm)
    exact hno_d1 p.1.val (by rw [← h0, ← heq]; exact hp.1.2)
  have hD4 : (D 4).card = 0 := by
    rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro p hp
    rw [mem_filter, mem_filter] at hp
    have heq : p.2 = rot p.1.val 4 := Fin.ext (by dsimp [rot]; have := p.1.isLt; have := p.2.isLt; omega)
    have h0 : p.1 = rot p.1.val 0 := Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt p.1.isLt).symm)
    exact hno_d4 p.1.val (by rw [← h0, ← heq]; exact hp.1.2)
  have hD2 : (D 2).card ≤ 2 := by
    -- Split D 2 into p.1.val < 3 and p.1.val >= 3; each has card <= 1!
    let S1 := (D 2).filter fun p => p.1.val < 3
    let S2 := (D 2).filter fun p => ¬ (p.1.val < 3)
    have hsp := card_filter_add_not (D 2) (fun p => p.1.val < 3)
    have h1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
      have hpD : p ∈ D 2 := (mem_filter.mp hp).1
      have hqD : q ∈ D 2 := (mem_filter.mp hq).1
      rw [mem_filter, mem_filter, mem_filter] at hp hq
      have hpe : p.2 = rot p.1.val 2 := Fin.ext (by dsimp [rot]; have := p.1.isLt; have := p.2.isLt; omega)
      have hqe : q.2 = rot q.1.val 2 := Fin.ext (by dsimp [rot]; have := q.1.isLt; have := q.2.isLt; omega)
      by_contra hne
      have hpq : p.1 ≠ q.1 := fun h => hne (Prod.ext h (by rw [hpe, hqe, h]))
      have hadj : ∀ r : Fin 6 × Fin 6, r ∈ D 2 → G.Adj (inl (rot r.1.val 0)) (inr (rot r.1.val 2)) := fun r hr => by
        rw [mem_filter, mem_filter] at hr
        have h1' : r.1 = rot r.1.val 0 := Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt r.1.isLt).symm)
        have h2' : r.2 = rot r.1.val 2 := Fin.ext (by dsimp [rot]; have := r.1.isLt; have := r.2.isLt; omega)
        rw [← h1', ← h2']; exact hr.1.2
      have hpA := hadj p hpD
      have hqA := hadj q hqD
      have hpv : p.1.val = 0 ∨ p.1.val = 1 ∨ p.1.val = 2 := by omega
      have hqv : q.1.val = 0 ∨ q.1.val = 1 ∨ q.1.val = 2 := by omega
      rcases hpv with h0 | h0 | h0 <;> rcases hqv with h0' | h0' | h0' <;>
        try (exact hpq (Fin.ext (by omega)))
      · exact hno_A1 0 (by simpa [h0] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_A2 0 (by simpa [h0] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_A1 0 (by simpa [h0'] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_A1 1 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_A2 0 (by simpa [h0'] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_A1 1 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
    have h2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
      have hpD : p ∈ D 2 := (mem_filter.mp hp).1
      have hqD : q ∈ D 2 := (mem_filter.mp hq).1
      rw [mem_filter, mem_filter, mem_filter] at hp hq
      have hpe : p.2 = rot p.1.val 2 := Fin.ext (by dsimp [rot]; have := p.1.isLt; have := p.2.isLt; omega)
      have hqe : q.2 = rot q.1.val 2 := Fin.ext (by dsimp [rot]; have := q.1.isLt; have := q.2.isLt; omega)
      by_contra hne
      have hpq : p.1 ≠ q.1 := fun h => hne (Prod.ext h (by rw [hpe, hqe, h]))
      have hadj : ∀ r : Fin 6 × Fin 6, r ∈ D 2 → G.Adj (inl (rot r.1.val 0)) (inr (rot r.1.val 2)) := fun r hr => by
        rw [mem_filter, mem_filter] at hr
        have h1' : r.1 = rot r.1.val 0 := Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt r.1.isLt).symm)
        have h2' : r.2 = rot r.1.val 2 := Fin.ext (by dsimp [rot]; have := r.1.isLt; have := r.2.isLt; omega)
        rw [← h1', ← h2']; exact hr.1.2
      have hpA := hadj p hpD
      have hqA := hadj q hqD
      have hpv : p.1.val = 3 ∨ p.1.val = 4 ∨ p.1.val = 5 := by have := p.1.isLt; omega
      have hqv : q.1.val = 3 ∨ q.1.val = 4 ∨ q.1.val = 5 := by have := q.1.isLt; omega
      rcases hpv with h0 | h0 | h0 <;> rcases hqv with h0' | h0' | h0' <;>
        try (exact hpq (Fin.ext (by omega)))
      · exact hno_A1 3 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_A2 3 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_A1 3 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_A1 4 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_A2 3 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_A1 4 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
    dsimp only [S1, S2] at h1 h2; omega
  have hD3 : (D 3).card ≤ 2 := by
    let S1 := (D 3).filter fun p => p.1.val < 3
    let S2 := (D 3).filter fun p => ¬ (p.1.val < 3)
    have hsp := card_filter_add_not (D 3) (fun p => p.1.val < 3)
    have h1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
      have hpD : p ∈ D 3 := (mem_filter.mp hp).1
      have hqD : q ∈ D 3 := (mem_filter.mp hq).1
      rw [mem_filter, mem_filter, mem_filter] at hp hq
      have hpe : p.2 = rot p.1.val 3 := Fin.ext (by dsimp [rot]; have := p.1.isLt; have := p.2.isLt; omega)
      have hqe : q.2 = rot q.1.val 3 := Fin.ext (by dsimp [rot]; have := q.1.isLt; have := q.2.isLt; omega)
      by_contra hne
      have hpq : p.1 ≠ q.1 := fun h => hne (Prod.ext h (by rw [hpe, hqe, h]))
      have hadj : ∀ r : Fin 6 × Fin 6, r ∈ D 3 → G.Adj (inl (rot r.1.val 0)) (inr (rot r.1.val 3)) := fun r hr => by
        rw [mem_filter, mem_filter] at hr
        have h1' : r.1 = rot r.1.val 0 := Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt r.1.isLt).symm)
        have h2' : r.2 = rot r.1.val 3 := Fin.ext (by dsimp [rot]; have := r.1.isLt; have := r.2.isLt; omega)
        rw [← h1', ← h2']; exact hr.1.2
      have hpA := hadj p hpD
      have hqA := hadj q hqD
      have hpv : p.1.val = 0 ∨ p.1.val = 1 ∨ p.1.val = 2 := by omega
      have hqv : q.1.val = 0 ∨ q.1.val = 1 ∨ q.1.val = 2 := by omega
      rcases hpv with h0 | h0 | h0 <;> rcases hqv with h0' | h0' | h0' <;>
        try (exact hpq (Fin.ext (by omega)))
      · exact hno_B1 0 (by simpa [h0] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_B2 0 (by simpa [h0] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_B1 0 (by simpa [h0'] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_B1 1 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_B2 0 (by simpa [h0'] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_B1 1 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
    have h2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
      have hpD : p ∈ D 3 := (mem_filter.mp hp).1
      have hqD : q ∈ D 3 := (mem_filter.mp hq).1
      rw [mem_filter, mem_filter, mem_filter] at hp hq
      have hpe : p.2 = rot p.1.val 3 := Fin.ext (by dsimp [rot]; have := p.1.isLt; have := p.2.isLt; omega)
      have hqe : q.2 = rot q.1.val 3 := Fin.ext (by dsimp [rot]; have := q.1.isLt; have := q.2.isLt; omega)
      by_contra hne
      have hpq : p.1 ≠ q.1 := fun h => hne (Prod.ext h (by rw [hpe, hqe, h]))
      have hadj : ∀ r : Fin 6 × Fin 6, r ∈ D 3 → G.Adj (inl (rot r.1.val 0)) (inr (rot r.1.val 3)) := fun r hr => by
        rw [mem_filter, mem_filter] at hr
        have h1' : r.1 = rot r.1.val 0 := Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt r.1.isLt).symm)
        have h2' : r.2 = rot r.1.val 3 := Fin.ext (by dsimp [rot]; have := r.1.isLt; have := r.2.isLt; omega)
        rw [← h1', ← h2']; exact hr.1.2
      have hpA := hadj p hpD
      have hqA := hadj q hqD
      have hpv : p.1.val = 3 ∨ p.1.val = 4 ∨ p.1.val = 5 := by have := p.1.isLt; omega
      have hqv : q.1.val = 3 ∨ q.1.val = 4 ∨ q.1.val = 5 := by have := q.1.isLt; omega
      rcases hpv with h0 | h0 | h0 <;> rcases hqv with h0' | h0' | h0' <;>
        try (exact hpq (Fin.ext (by omega)))
      · exact hno_B1 3 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_B2 3 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_B1 3 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_B1 4 (by simpa [h0, rot] using hpA) (by simpa [h0', rot] using hqA)
      · exact hno_B2 3 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
      · exact hno_B1 4 (by simpa [h0', rot] using hqA) (by simpa [h0, rot] using hpA)
    dsimp only [S1, S2] at h1 h2; omega
  rw [hsum, Fin.sum_univ_six]
  have h0 := hD_le6 0; have h5 := hD_le6 5
  omega

private lemma eC_le_svBoundMicro_left {a b m d : ℕ}
    (hm : 5 ≤ m) (hm9 : m ≤ 9) (hd1 : 1 ≤ d)
    (hCC : CrossAndChordEngines) (hSC : SingleCycleChordKillMicro)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C : CObj B m d)
    (u0 : Fin a) (hu0 : u0 ∉ C.lSet)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = inl u0})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
    svBoundMicro m d (attS C (inl u0)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let fL : Fin (L + 1) → Fin a := fun i => if hi : i.val < L then C.x ⟨i.val, hi⟩ else u0
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij; exact absurd (hij ▸ mem_image_of_mem C.x (mem_univ _)) hu0
    · rw [dif_neg hi, dif_pos hj] at hij; exact absurd (hij.symm ▸ mem_image_of_mem C.x (mem_univ _)) hu0
    · exact Fin.ext (by omega)
  let G := pbB B fL C.y hfL C.hy
  have hG_bip := pbB_b B hBp fL C.y hfL C.hy
  have hG_copy : G ⊑ B.induce {z | inC C z ∨ z = inl u0} := by
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by dsimp only [fL]; split_ifs with hi; exact Or.inl (mem_image_of_mem C.x (mem_univ _)); exact Or.inr rfl⟩
      | inr j => ⟨inr (C.y j), Or.inl (mem_image_of_mem C.y (mem_univ _))⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg inl (hfL (inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg inr (C.hy (inr.inj (congrArg Subtype.val huv)))
  have hG_noMid : ∀ k : ℕ, m ≤ k → k < L → ¬ (cG (2 * k) ⊑ G) := fun k hk1 hk2 h => hnoMid k hk1 hk2 (h.trans hG_copy)
  have hG_xy : ∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr i) := fun i => by
    show B.Adj (inl (fL ⟨i.val, by omega⟩)) (inr (C.y i)); dsimp only [fL]; rw [dif_pos i.isLt]; exact C.hxy i
  have hG_yx : ∀ i : Fin L, G.Adj (inr i)
      (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := fun i => by
    show B.Adj (inr (C.y i)) (inl (fL ⟨(i.val + 1) % L, _⟩))
    have hlt := Nat.mod_lt (i.val + 1) (by omega : 0 < L)
    dsimp only [fL]; rw [dif_pos hlt]; exact C.hyx i
  have hS_eq : (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)).card = (attS C (inl u0)).card := by
    dsimp only [attS]
    refine card_bij (fun j _ => (j.val : ZMod L)) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hz : zFin (j.val : ZMod L) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      rw [hz]; change B.Adj (inl (fL ⟨L, by omega⟩)) (inr (C.y j)) at hj
      dsimp only [fL] at hj; rw [dif_neg (by omega)] at hj; exact hj
    · intro j1 _ j2 _ h
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at h1; exact Fin.ext h1
    · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
      show B.Adj (inl (fL ⟨L, by omega⟩)) (inr (C.y (zFin z)))
      dsimp only [fL]; rw [dif_neg (by omega)]; exact hz
  have heC_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      change B.Adj (inl (fL ⟨p.1.val, by omega⟩)) (inr (C.y p.2)) at hp
      dsimp only [fL] at hp; rw [dif_pos p.1.isLt] at hp
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (C.hx (congrArg Prod.fst heq)) (C.hy (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hq.1; obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
      refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
      show B.Adj (inl (fL ⟨i.val, by omega⟩)) (inr (C.y j)); dsimp only [fL]; rw [dif_pos i.isLt, hi, hj]; exact hq.2.2
  rw [heC_eq]; unfold svBoundMicro
  by_cases h51 : m = 5 ∧ d = 1
  · rw [if_pos h51]
    rcases h51 with ⟨rfl, rfl⟩
    let emb0 : Fin 6 ⊕ Fin 6 → Fin 7 ⊕ Fin 6 := Sum.map (fun i => ⟨i.val, by omega⟩) id
    have hemb0 : Function.Injective emb0 := by
      intro x y h; cases x <;> cases y <;> simp [emb0] at h
      · exact congrArg inl (Fin.ext h)
      · exact congrArg inr h
    exact eC12_le_16 (G.comap emb0) hG_xy hG_yx (fun ⟨c⟩ => hG_noMid 5 (by omega) (by omega) ⟨⟨⟨emb0 ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hemb0.comp c.injective⟩⟩)
  · rw [if_neg h51]
    by_cases hd12 : d = 1 ∨ d = 2
    · rw [if_pos hd12]
      have h := hSC.1 m d hm hm9 hd12 G hG_bip hG_xy hG_yx hG_noMid
      dsimp only at h; rwa [hS_eq] at h
    · rw [if_neg hd12]
      let emb0 : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L := Sum.map (fun i => ⟨i.val, by omega⟩) id
      have hemb0 : Function.Injective emb0 := by
        intro x y h; cases x <;> cases y <;> simp [emb0] at h
        · exact congrArg inl (Fin.ext h)
        · exact congrArg inr h
      exact hCC.2.1 m d hm hd1 (G.comap emb0) (fun u v h => by have := hG_bip (emb0 u) (emb0 v) h; cases u <;> cases v <;> exact this)
        hG_xy hG_yx (fun k hk1 hk2 ⟨c⟩ => hG_noMid k hk1 hk2 ⟨⟨⟨emb0 ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hemb0.comp c.injective⟩⟩)

private lemma eC_le_svBoundMicro_of_v {a b m d : ℕ}
    (hm : 5 ≤ m) (hm9 : m ≤ 9) (hd1 : 1 ≤ d)
    (hCC : CrossAndChordEngines) (hSC : SingleCycleChordKillMicro)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C : CObj B m d) (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
    svBoundMicro m d (attS C v).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  cases v with
  | inl u0 => exact eC_le_svBoundMicro_left hm hm9 hd1 hCC hSC hBp C u0 hv hnoMid
  | inr w0 =>
    have hnoMidS : ∀ k : ℕ, m ≤ k → k < m + d →
        ¬ (cG (2 * k) ⊑ (swapGraph B).induce {z | inC C.swap z ∨ z = inl w0}) := by
      intro k hk1 hk2 hcyc
      have hcopy : (swapGraph B).induce {z | inC C.swap z ∨ z = inl w0} ⊑ B.induce {z | inC C z ∨ z = inr w0} := by
        refine ⟨⟨⟨fun ⟨z, hz⟩ => ⟨z.swap, ?_⟩, fun h => h⟩, ?_⟩⟩
        · rcases hz with h1 | rfl
          · left; cases z with
            | inl y0 => exact h1
            | inr x0 =>
              simp only [inC, CObj.rSet, CObj.swap, mem_image, mem_univ, true_and] at h1
              obtain ⟨i, rfl⟩ := h1; exact mem_image_of_mem C.x (mem_univ _)
          · exact Or.inr rfl
        · intro ⟨u, _⟩ ⟨w, _⟩ h; have h1 : u.swap = w.swap := congrArg Subtype.val h
          exact Subtype.ext (by cases u <;> cases w <;> simp_all)
      exact hnoMid k hk1 hk2 (hcyc.trans hcopy)
    have h1 := eC_le_svBoundMicro_left hm hm9 hd1 hCC hSC (swapGraph_bip hBp) C.swap w0 hv hnoMidS
    rw [eC_swap_eq C, show (attS C.swap (inl w0)).card = (attS C (inr w0)).card from attS_swap_card C (inr w0)] at h1
    exact h1

private lemma attS_card_le_exactDmax {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hTM : TradeoffsAndTwoCycleMicro) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (attS C v).card ≤ exactDmax m d := by
  letI : NeZero (m + d) := ⟨by omega⟩
  unfold exactDmax
  have h := hTM.1 (m + d) d (by omega) hd (fun _ => false) ∅ (attS C v)
    (fun _ h => by cases h) (attS_zmod_forb hm hd C v hv hnoMid) (fun _ h => by cases h)
  simpa using h

private lemma edgeCK_of_R {a b aR bR m : ℕ} (hm : 5 ≤ m) (hm8 : m ≤ 8)
    (hSC : SingleCycleChordKillMicro) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m 1) {R : SG (Fin aR ⊕ Fin bR)}
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDC : ∀ v, ¬ inC C (f v)) :
    letI : NeZero (m + 1) := ⟨by omega⟩
    ∀ x y, R.Adj x y →
      (edgeCKVal m (attS C (f x)).card (attS C (f y)).card = 0 → False) ∧
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
        edgeCKVal m (attS C (f x)).card (attS C (f y)).card := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let L := m + 1
  have hrun : ∀ (u0 : Fin a) (v0 : Fin b), u0 ∉ C.lSet → v0 ∉ C.rSet → B.Adj (inl u0) (inr v0) →
      (edgeCKVal m (attS C (inl u0)).card (attS C (inr v0)).card = 0 → False) ∧
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
        edgeCKVal m (attS C (inl u0)).card (attS C (inr v0)).card := by
    intro u0 v0 hu0 hv0 huv
    let fL : Fin (L + 1) → Fin a := fun i => if hi : i.val < L then C.x ⟨i.val, hi⟩ else u0
    let fR : Fin (L + 1) → Fin b := fun j => if hj : j.val < L then C.y ⟨j.val, hj⟩ else v0
    have hfL : Function.Injective fL := by
      intro i j hij; dsimp only [fL] at hij
      by_cases hi : i.val < L <;> by_cases hj : j.val < L
      · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C.hx hij))
      · rw [dif_pos hi, dif_neg hj] at hij; exact absurd (hij ▸ mem_image_of_mem C.x (mem_univ _)) hu0
      · rw [dif_neg hi, dif_pos hj] at hij; exact absurd (hij.symm ▸ mem_image_of_mem C.x (mem_univ _)) hu0
      · exact Fin.ext (by omega)
    have hfR : Function.Injective fR := by
      intro i j hij; dsimp only [fR] at hij
      by_cases hi : i.val < L <;> by_cases hj : j.val < L
      · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C.hy hij))
      · rw [dif_pos hi, dif_neg hj] at hij; exact absurd (hij ▸ mem_image_of_mem C.y (mem_univ _)) hv0
      · rw [dif_neg hi, dif_pos hj] at hij; exact absurd (hij.symm ▸ mem_image_of_mem C.y (mem_univ _)) hv0
      · exact Fin.ext (by omega)
    let G := pbB B fL fR hfL hfR
    have hG_xy : ∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩) := fun i => by
      show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C.hxy i
    have hG_yx : ∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := fun i => by
      show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
      rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C.hyx i
    have hG_uv : G.Adj (inl ⟨L, by omega⟩) (inr ⟨L, by omega⟩) := by
      show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]; exact huv
    have hwA : (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr ⟨j.val, by omega⟩)).card = (attS C (inl u0)).card := by
      dsimp only [attS]
      refine card_bij (fun j _ => (j.val : ZMod L)) ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
        have hz : zFin (j.val : ZMod L) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        rw [hz]; change B.Adj (inl (fL _)) (inr (fR _)) at hj; dsimp only [fL, fR] at hj; rw [dif_neg (by omega), dif_pos j.isLt] at hj; exact hj
      · intro j1 _ j2 _ h; have h1 := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at h1; exact Fin.ext h1
      · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
        refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
        show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos (zFin z).isLt]; exact hz
    have hwY : (univ.filter fun i : Fin L => G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨L, by omega⟩)).card = (attS C (inr v0)).card := by
      dsimp only [attS]
      refine card_bij (fun i _ => (i.val : ZMod L)) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have hz : zFin (i.val : ZMod L) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        rw [hz]; change B.Adj (inl (fL _)) (inr (fR _)) at hi; dsimp only [fL, fR] at hi; rw [dif_pos i.isLt, dif_neg (by omega)] at hi; exact hi
      · intro i1 _ i2 _ h; have h1 := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at h1; exact Fin.ext h1
      · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
        refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
        show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos (zFin z).isLt, dif_neg (by omega)]; exact hz
    have heC : (univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card =
        (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr ⟨p.2.val, by omega⟩)).card := by
      symm; refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
        change B.Adj (inl (fL _)) (inr (fR _)) at hp; dsimp only [fL, fR] at hp; rw [dif_pos p.1.isLt, dif_pos p.2.isLt] at hp
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
      · intro p1 _ p2 _ h; exact Prod.ext (C.hx (congrArg Prod.fst h)) (C.hy (congrArg Prod.snd h))
      · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
        obtain ⟨i, _, hi⟩ := mem_image.mp hq.1; obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
        refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
        show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos j.isLt, hi, hj]; exact hq.2.2
    have hres := hSC.2.1 m hm hm8 G (pbB_b B hBp fL fR hfL hfR) hG_xy hG_yx hG_uv
      (fun hcyc => hN2m (hcyc.trans (pbB_c B fL fR hfL hfR)))
    dsimp only at hres; rw [hwA, hwY, ← heC] at hres; exact hres
  intro x y hxy
  have hBxy := hfAdj x y hxy
  rcases hBp _ _ hBxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
  · cases hfx : f x with
    | inr _ => rw [hfx] at hxl; cases hxl
    | inl u0 =>
      cases hfy : f y with
      | inl _ => rw [hfy] at hyr; cases hyr
      | inr v0 =>
        have hu0 : u0 ∉ C.lSet := by have := hfDC x; rwa [hfx] at this
        have hv0 : v0 ∉ C.rSet := by have := hfDC y; rwa [hfy] at this
        rw [hfx, hfy] at hBxy; exact hrun u0 v0 hu0 hv0 hBxy
  · cases hfx : f x with
    | inl _ => rw [hfx] at hxr; cases hxr
    | inr v0 =>
      cases hfy : f y with
      | inr _ => rw [hfy] at hyl; cases hyl
      | inl u0 =>
        have hu0 : u0 ∉ C.lSet := by have := hfDC y; rwa [hfy] at this
        have hv0 : v0 ∉ C.rSet := by have := hfDC x; rwa [hfx] at this
        rw [hfx, hfy] at hBxy
        have hsymm : edgeCKVal m (attS C (inr v0)).card (attS C (inl u0)).card =
            edgeCKVal m (attS C (inl u0)).card (attS C (inr v0)).card := by
          unfold edgeCKVal; rw [min_comm, max_comm]
        rw [hsymm]; exact hrun u0 v0 hu0 hv0 hBxy.symm

private lemma crossGhlm_of_R {a b aR bR m : ℕ} (hm6 : 6 ≤ m) (hm9 : m ≤ 9)
    (hSC : SingleCycleChordKillMicro) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m 1) {R : SG (Fin aR ⊕ Fin bR)}
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin aR, ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∉ C.lSet)
    (hfRs : ∀ y : Fin bR, ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∉ C.rSet) :
    letI : NeZero (m + 1) := ⟨by omega⟩
    ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        (univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
          crossGhlmCKVal m delta (attS C (f x)).card (attS C (f y)).card := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let L := m + 1
  let gL : Fin aR → Fin a := fun x => choose (hfLs x)
  let gR : Fin bR → Fin b := fun y => choose (hfRs y)
  have hgL_eq : ∀ x, f (inl x) = inl (gL x) := fun x => (choose_spec (hfLs x)).1
  have hgL_out : ∀ x, gL x ∉ C.lSet := fun x => (choose_spec (hfLs x)).2
  have hgR_eq : ∀ y, f (inr y) = inr (gR y) := fun y => (choose_spec (hfRs y)).1
  have hgR_out : ∀ y, gR y ∉ C.rSet := fun y => (choose_spec (hfRs y)).2
  let fL : Fin (L + aR) → Fin a := fun i => if hi : i.val < L then C.x ⟨i.val, hi⟩ else gL ⟨i.val - L, by have := i.isLt; omega⟩
  let fR : Fin (L + bR) → Fin b := fun j => if hj : j.val < L then C.y ⟨j.val, hj⟩ else gR ⟨j.val - L, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij; exact absurd (hij ▸ mem_image_of_mem C.x (mem_univ _)) (hgL_out _)
    · rw [dif_neg hi, dif_pos hj] at hij; exact absurd (hij.symm ▸ mem_image_of_mem C.x (mem_univ _)) (hgL_out _)
    · rw [dif_neg hi, dif_neg hj] at hij
      have h1 : (⟨i.val - L, by have := i.isLt; omega⟩ : Fin aR) = ⟨j.val - L, by have := j.isLt; omega⟩ :=
        inl.inj (f.injective (by rw [hgL_eq, hgL_eq, hij]))
      have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij; exact absurd (hij ▸ mem_image_of_mem C.y (mem_univ _)) (hgR_out _)
    · rw [dif_neg hi, dif_pos hj] at hij; exact absurd (hij.symm ▸ mem_image_of_mem C.y (mem_univ _)) (hgR_out _)
    · rw [dif_neg hi, dif_neg hj] at hij
      have h1 : (⟨i.val - L, by have := i.isLt; omega⟩ : Fin bR) = ⟨j.val - L, by have := j.isLt; omega⟩ :=
        inr.inj (f.injective (by rw [hgR_eq, hgR_eq, hij]))
      have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega)
  let G := pbB B fL fR hfL hfR
  have hG_xy : ∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C.hxy i
  have hG_yx : ∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
    rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C.hyx i
  have heC : (univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr ⟨p.2.val, by omega⟩)).card := by
    symm; refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      change B.Adj (inl (fL _)) (inr (fR _)) at hp; dsimp only [fL, fR] at hp; rw [dif_pos p.1.isLt, dif_pos p.2.isLt] at hp
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    · intro p1 _ p2 _ h; exact Prod.ext (C.hx (congrArg Prod.fst h)) (C.hy (congrArg Prod.snd h))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hq.1; obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
      refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
      show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos j.isLt, hi, hj]; exact hq.2.2
  let S_ext : Set (Fin (L + aR) ⊕ Fin (L + bR)) := {z | match z with | inl i => L ≤ i.val | inr j => L ≤ j.val}
  let rToG : R →g G.induce S_ext :=
    { toFun := fun v => match v with
        | inl u => ⟨inl ⟨L + u.val, by omega⟩, by dsimp [S_ext]; omega⟩
        | inr w => ⟨inr ⟨L + w.val, by omega⟩, by dsimp [S_ext]; omega⟩
      map_rel' := fun {u v} h => by
        have hB := hfAdj u v h
        cases u with
        | inl u1 => cases v with
          | inl u2 => rw [hgL_eq, hgL_eq] at hB; exfalso; rcases hBp _ _ hB with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr v2 =>
            show B.Adj (inl (fL ⟨L + u1.val, _⟩)) (inr (fR ⟨L + v2.val, _⟩))
            dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
            have h1 : (⟨L + u1.val - L, by omega⟩ : Fin aR) = u1 := Fin.ext (by dsimp; omega)
            have h2 : (⟨L + v2.val - L, by omega⟩ : Fin bR) = v2 := Fin.ext (by dsimp; omega)
            rw [h1, h2, ← hgL_eq, ← hgR_eq]; exact hB
        | inr v1 => cases v with
          | inl u2 =>
            show B.Adj (inr (fR ⟨L + v1.val, _⟩)) (inl (fL ⟨L + u2.val, _⟩))
            dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
            have h1 : (⟨L + v1.val - L, by omega⟩ : Fin bR) = v1 := Fin.ext (by dsimp; omega)
            have h2 : (⟨L + u2.val - L, by omega⟩ : Fin aR) = u2 := Fin.ext (by dsimp; omega)
            rw [h1, h2, ← hgR_eq, ← hgL_eq]; exact hB
          | inr v2 => rw [hgR_eq, hgR_eq] at hB; exfalso; rcases hBp _ _ hB with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl }
  have hrToG_inj : Function.Injective rToG := by
    intro u v h; have h1 := congrArg Subtype.val h
    cases u <;> cases v <;> simp [rToG] at h1
    · exact congrArg inl (Fin.ext (by omega))
    · exact congrArg inr (Fin.ext (by omega))
  have hrun : ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ (u : Fin aR) (v : Fin bR), R.Adj (inl u) (inr v) →
        ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
          (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
            ∃ P : R.Walk (inl u) (inr v), P.IsPath ∧ P.length = 2 * ell - 1) →
          (univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
            crossGhlmCKVal m delta (attS C (f (inl u))).card (attS C (f (inr v))).card := by
    intro delta hd3 hd4 u v huv l0 hl01 hl02 hpaths
    have hGuv : G.Adj (inl ⟨L + u.val, by omega⟩) (inr ⟨L + v.val, by omega⟩) := by
      have h1 := rToG.map_rel huv; exact h1
    have hwA : (univ.filter fun j : Fin L => G.Adj (inl ⟨L + u.val, by omega⟩) (inr ⟨j.val, by omega⟩)).card = (attS C (f (inl u))).card := by
      rw [hgL_eq]; dsimp only [attS]
      refine card_bij (fun j _ => (j.val : ZMod L)) ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
        have hz : zFin (j.val : ZMod L) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        rw [hz]; change B.Adj (inl (fL _)) (inr (fR _)) at hj; dsimp only [fL, fR] at hj
        rw [dif_neg (by omega), dif_pos j.isLt] at hj
        have hu' : (⟨L + u.val - L, by omega⟩ : Fin aR) = u := Fin.ext (by dsimp; omega)
        rwa [hu'] at hj
      · intro j1 _ j2 _ h; have h1 := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at h1; exact Fin.ext h1
      · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
        refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
        show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos (zFin z).isLt]
        have hu' : (⟨L + u.val - L, by omega⟩ : Fin aR) = u := Fin.ext (by dsimp; omega)
        rwa [hu']
    have hwY : (univ.filter fun i : Fin L => G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨L + v.val, by omega⟩)).card = (attS C (f (inr v))).card := by
      rw [hgR_eq]; dsimp only [attS]
      refine card_bij (fun i _ => (i.val : ZMod L)) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have hz : zFin (i.val : ZMod L) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        rw [hz]; change B.Adj (inl (fL _)) (inr (fR _)) at hi; dsimp only [fL, fR] at hi
        rw [dif_pos i.isLt, dif_neg (by omega)] at hi
        have hv' : (⟨L + v.val - L, by omega⟩ : Fin bR) = v := Fin.ext (by dsimp; omega)
        rwa [hv'] at hi
      · intro i1 _ i2 _ h; have h1 := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at h1; exact Fin.ext h1
      · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
        refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
        show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos (zFin z).isLt, dif_neg (by omega)]
        have hv' : (⟨L + v.val - L, by omega⟩ : Fin bR) = v := Fin.ext (by dsimp; omega)
        rwa [hv']
    have hres := hSC.2.2 m delta aR bR hm6 hm9 hd3 hd4 G (pbB_b B hBp fL fR hfL hfR) hG_xy hG_yx
      (fun hcyc => hN2m (hcyc.trans (pbB_c B fL fR hfL hfR))) u v l0 hGuv hl01 hl02 (fun ell he1 he2 => by
        obtain ⟨P, hPp, hPl⟩ := hpaths ell he1 he2
        exact ⟨P.map rToG, hPp.map hrToG_inj, by rw [Walk.length_map, hPl]⟩)
    dsimp only at hres; rw [hwA, hwY, ← heC] at hres; exact hres
  intro delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths
  cases x with
  | inl u => cases y with
    | inl u2 => exfalso; have hB := hfAdj _ _ hxy; rw [hgL_eq, hgL_eq] at hB; rcases hBp _ _ hB with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
    | inr v => exact hrun delta hd3 hd4 u v hxy l0 hl01 hl02 hpaths
  | inr v => cases y with
    | inr v2 => exfalso; have hB := hfAdj _ _ hxy; rw [hgR_eq, hgR_eq] at hB; rcases hBp _ _ hB with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
    | inl u =>
      have hsymm : crossGhlmCKVal m delta (attS C (f (inr v))).card (attS C (f (inl u))).card =
          crossGhlmCKVal m delta (attS C (f (inl u))).card (attS C (f (inr v))).card := by
        unfold crossGhlmCKVal; rw [min_comm, max_comm]
      rw [hsymm]
      exact hrun delta hd3 hd4 u v hxy.symm l0 hl01 hl02 (fun ell he1 he2 => by
        obtain ⟨P, hPp, hPl⟩ := hpaths ell he1 he2
        exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩)

/-! ### Part 3: Generalized Same/Opp-Side `exactMaxT` and Full `exactKneserFullForb` Soundness -/

private lemma forb_same_exactMaxT {a b aR bR m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hTM : TradeoffsAndTwoCycleMicro) {B : SG (Fin a ⊕ Fin b)}
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B))
    (C : CObj B m d) {R : SG (Fin aR ⊕ Fin bR)}
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDC : ∀ v, ¬ inC C (f v)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        (attS C (f y)).card ≤ exactMaxT (m + d) d forb (attS C (f x)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x y hxy hsame forb hforb
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L → ¬ (cG (2 * k') ⊑ B.induce {q | inC C q ∨ q = f v}) :=
    fun v k' hk1 hk2 h => hnoMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  refine hTM.1 L d (by omega) hd forb (attS C (f x)) (attS C (f y))
    (attS_zmod_forb hm hd C (f x) (hfDC x) (hnm x))
    (attS_zmod_forb hm hd C (f y) (hfDC y) (hnm y)) ?_
  intro s hs t ht
  by_contra htf
  have htr : forb (s - t).val = true := Bool.eq_true_of_not_eq_false htf
  obtain ⟨h, hh1, hh2, j, hj1, hjr, P, hPp, hPl⟩ := hforb (s - t).val (ZMod.val_lt _) htr
  let hom : R →g B := { toFun := f, map_rel' := fun h1 => hfAdj _ _ h1 }
  let Q : B.Walk (f x) (f y) := P.map hom
  have hQp : Q.IsPath := hPp.map f.injective
  have hQl : Q.length = 2 * j := by rw [Walk.length_map, hPl]
  have hQdisj : ∀ z ∈ Q.support, ¬ inC C z := by
    intro z hz; rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz; exact hfDC w
  have hsame_f : ((f x).isLeft ∧ (f y).isLeft) ∨ ((f x).isRight ∧ (f y).isRight) := by
    have hlx := hfS x; have hly := hfS y
    cases hfx' : f x <;> cases hfy' : f y
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
    · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
    · exact Or.inr ⟨rfl, rfl⟩
  by_cases hr0 : (s - t).val = 0
  · -- s = t: common neighbor on C + Q gives C_{2*(j+1)} = C_{2*h}!
    have hh_eq : j + 1 = h := by omega
    have hst : s = t := sub_eq_zero.mp ((ZMod.natCast_zmod_val (s - t)).symm.trans (by rw [hr0, Nat.cast_zero]))
    subst hst
    have hex_z0 : ∃ z0 : Fin a ⊕ Fin b, inC C z0 ∧ B.Adj (f x) z0 ∧ B.Adj z0 (f y) := by
      rcases hsame_f with ⟨hxl, hyl⟩ | ⟨hxr, hyr⟩
      · cases hfx' : f x with
        | inr _ => rw [hfx'] at hxl; cases hxl
        | inl u1 => cases hfy' : f y with
          | inr _ => rw [hfy'] at hyl; cases hyl
          | inl u2 =>
            rw [hfx'] at hs; rw [hfy'] at ht
            exact ⟨inr (C.y (zFin s)), mem_image_of_mem C.y (mem_univ _), (mem_filter.mp hs).2, ((mem_filter.mp ht).2).symm⟩
      · cases hfx' : f x with
        | inl _ => rw [hfx'] at hxr; cases hxr
        | inr v1 => cases hfy' : f y with
          | inl _ => rw [hfy'] at hyr; cases hyr
          | inr v2 =>
            rw [hfx'] at hs; rw [hfy'] at ht
            exact ⟨inl (C.x (zFin s)), mem_image_of_mem C.x (mem_univ _), ((mem_filter.mp hs).2).symm, (mem_filter.mp ht).2⟩
    obtain ⟨z0, hz0_in, hxz0, hz0y⟩ := hex_z0
    have hQslen : Q.support.length = 2 * j + 1 := by rw [Walk.length_support, hQl]
    haveI : NeZero (2 * h) := ⟨by omega⟩
    let fCyc : Fin (2 * h) → Fin a ⊕ Fin b := fun i =>
      if hi : i.val < 2 * j + 1 then Q.support[i.val]'(by omega) else z0
    apply hnoMid h hh1 hh2
    refine cycleGraph_of_seq (by omega) fCyc ?_ ?_
    · intro i1 i2 hij; dsimp only [fCyc] at hij
      by_cases h1 : i1.val < 2 * j + 1 <;> by_cases h2 : i2.val < 2 * j + 1
      · rw [dif_pos h1, dif_pos h2] at hij
        exact Fin.ext (List.Nodup.getElem_inj_iff hQp.support_nodup |>.mp hij)
      · rw [dif_pos h1, dif_neg h2] at hij; exact absurd (hij ▸ List.getElem_mem (by omega)) (fun hm1 => hQdisj z0 hm1 hz0_in)
      · rw [dif_neg h1, dif_pos h2] at hij; exact absurd (hij.symm ▸ List.getElem_mem (by omega)) (fun hm1 => hQdisj z0 hm1 hz0_in)
      · exact Fin.ext (by omega)
    · intro i
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * h) i
      dsimp only [fCyc]
      by_cases h1 : i.val < 2 * j
      · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hg1 : Q.support[i.val]'(by omega) = Q.getVert i.val := (Walk.getVert_eq_support_getElem Q (by omega)).symm
        have hg2 : Q.support[(i + 1).val]'(by omega) = Q.getVert (i.val + 1) := by
          have := (Walk.getVert_eq_support_getElem Q (by omega : i.val + 1 ≤ Q.length)).symm; convert this using 2
        rw [hg1, hg2]; exact Q.adj_getVert_succ (by omega)
      · by_cases h2 : i.val = 2 * j
        · have hi1 : (i + 1).val = 2 * j + 1 := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos (by omega), dif_neg (by omega)]
          have hl : Q.support[i.val]'(by omega) = f y := by
            rw [← Walk.getVert_eq_support_getElem Q (by omega), h2, ← hQl]; exact Walk.getVert_length Q
          rw [hl]; exact hz0y.symm
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hr' : Q.support[(i + 1).val]'(by omega) = f x := by
            rw [← Walk.getVert_eq_support_getElem Q (by omega), hi1]; exact Walk.getVert_zero Q
          rw [hr']; exact hxz0.symm
  · -- r > 0: reindex C to h and apply c2m_s (forward or reverse)!
    let C' := C.reindex (by omega : 1 ≤ h) hh2
    letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
    have hQdisj' : ∀ z ∈ Q.support, ¬ inC C' z := fun z hz h => hQdisj z hz ((inC_reindex C (by omega) hh2 z).mp h)
    have hre : h + (m + d - h) = L := by omega
    rcases hjr with hfwd | hrev
    · exact hnoMid h hh1 hh2 (c2m_s (q := j) (by omega) (by omega) hj1 (by omega) C' hsame_f Q hQp hQl hQdisj'
        (s.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f x) s hs)
        (t.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f y) t ht)
        (by rw [zmod_sub_val_reindex hre s t]; omega))
    · have hts : (t - s).val = L - (s - t).val := by
        have h1 : (t - s) + (s - t) = 0 := by abel
        have h2 := congrArg ZMod.val h1; rw [ZMod.val_add, ZMod.val_zero] at h2
        have ha := ZMod.val_lt (t - s); have hb := ZMod.val_lt (s - t)
        change ((t - s).val + (s - t).val) % L = 0 at h2
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
        dsimp only [L] at hk ⊢
        have hpos : 0 < (s - t).val := by omega
        have hk1 : k = 1 := by
          rcases k with _ | _ | k'
          · omega
          · rfl
          · have : (m + d) * (k' + 1 + 1) ≥ 2 * (m + d) := by nlinarith
            omega
        subst hk1; omega
      have hsame_f' : ((f y).isLeft ∧ (f x).isLeft) ∨ ((f y).isRight ∧ (f x).isRight) :=
        hsame_f.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
      exact hnoMid h hh1 hh2 (c2m_s (q := j) (by omega) (by omega) hj1 (by omega) C' hsame_f' Q.reverse hQp.reverse
        (by simp [hQl]) (fun z hz => hQdisj' z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        (t.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f y) t ht)
        (s.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f x) s hs)
        (by rw [zmod_sub_val_reindex hre t s, hts]; omega))

private lemma forb_opp_exactMaxT {a b aR bR m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hTM : TradeoffsAndTwoCycleMicro) {B : SG (Fin a ⊕ Fin b)}
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B))
    (C : CObj B m d) {R : SG (Fin aR ⊕ Fin bR)}
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDC : ∀ v, ¬ inC C (f v)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        (attS C (f y)).card ≤ exactMaxT (m + d) d forb (attS C (f x)).card ∧
        (attS C (f x)).card ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (attS C (f y)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x y hxl hyr forb hforb
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L → ¬ (cG (2 * k') ⊑ B.induce {q | inC C q ∨ q = f v}) :=
    fun v k' hk1 hk2 h => hnoMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hdisj_forb : ∀ s ∈ attS C (f x), ∀ t ∈ attS C (f y), forb (s - t).val = false := by
    intro s hs t ht
    by_contra htf
    have htr : forb (s - t).val = true := Bool.eq_true_of_not_eq_false htf
    obtain ⟨h, hh1, hh2, j, hj1, hjr, P, hPp, hPl⟩ := hforb (s - t).val (ZMod.val_lt _) htr
    have hfxl : (f x).isLeft := (hfS x).mpr hxl
    have hfyr : (f y).isRight := by cases hfy' : f y; exfalso; have := (hfS y).mp (by rw [hfy']; rfl); cases y <;> simp at this hyr; rfl
    cases hfx' : f x with
    | inr _ => rw [hfx'] at hfxl; cases hfxl
    | inl u1 => cases hfy' : f y with
      | inl _ => rw [hfy'] at hfyr; cases hfyr
      | inr w2 =>
        let hom : R →g B := { toFun := f, map_rel' := fun h1 => hfAdj _ _ h1 }
        let Q : B.Walk (inl u1) (inr w2) := (P.map hom).copy hfx' hfy'
        have hQp : Q.IsPath := by simpa [Q] using hPp.map f.injective
        have hQl : Q.length = 2 * (j - 1) + 1 := by simp [Q, hPl]; omega
        have hQdisj : ∀ z ∈ Q.support, ¬ inC C z := by
          intro z hz; have hz' : z ∈ (P.map hom).support := by simpa [Q] using hz
          rw [Walk.support_map, List.mem_map] at hz'; obtain ⟨w, _, rfl⟩ := hz'; exact hfDC w
        rw [hfx'] at hs; rw [hfy'] at ht
        let C' := C.reindex (by omega : 1 ≤ h) hh2
        letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
        have hre : h + (m + d - h) = L := by omega
        have hQdisj' : ∀ z ∈ Q.support, ¬ inC C' z := fun z hz h1 => hQdisj z hz ((inC_reindex C (by omega) hh2 z).mp h1)
        rcases hjr with hfwd | ⟨hr_pos, hrev⟩
        · exact hnoMid h hh1 hh2 (c2m_o (q := j - 1) (by omega) (by omega) (by omega) C' Q hQp hQl hQdisj'
            (s.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (inl u1) s hs)
            (t.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (inr w2) t ht)
            (by rw [zmod_sub_val_reindex hre s t]; omega))
        · -- Backward arc on C': use C'.rev!
          have hL2 : 2 ≤ h + (m + d - h) := by omega
          let Cr := C'.rev hL2
          have hQdisj_r : ∀ z ∈ Q.support, ¬ inC Cr z := fun z hz h1 => hQdisj' z hz ((inC_rev hL2 C' z).mp h1)
          let s1 : ZMod (h + (m + d - h)) := (s.val : ZMod (h + (m + d - h)))
          let t1 : ZMod (h + (m + d - h)) := (t.val : ZMod (h + (m + d - h)))
          have hs1 : s1 ∈ attS C' (inl u1) := attS_reindex_mem (by omega) hh2 C (inl u1) s hs
          have ht1 : t1 ∈ attS C' (inr w2) := attS_reindex_mem (by omega) hh2 C (inr w2) t ht
          let sr : ZMod (h + (m + d - h)) := (((2 * (h + (m + d - h)) - 2 - s1.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h)))
          let tr : ZMod (h + (m + d - h)) := ((h + (m + d - h) - 1 - t1.val : ℕ) : ZMod (h + (m + d - h)))
          have hsr : sr ∈ attS Cr (inl u1) := attS_rev_inl hL2 C' u1 s1 hs1
          have htr' : tr ∈ attS Cr (inr w2) := attS_rev_inr hL2 C' w2 t1 ht1
          have hst_lt : (s - t).val < m + d := ZMod.val_lt (s - t)
          have hdiff_r : (sr - tr).val = h - 2 - (j - 1) := by
            have hs1v : s1.val = s.val := ZMod.val_natCast_of_lt (by have := ZMod.val_lt s; omega)
            have ht1v : t1.val = t.val := ZMod.val_natCast_of_lt (by have := ZMod.val_lt t; omega)
            have hst_val : (s1 - t1).val = (s - t).val := zmod_sub_val_reindex hre s t
            have hsr_eq : sr = -(s1 + (2 : ZMod (h + (m + d - h)))) := by
              dsimp only [sr]; rw [ZMod.natCast_mod]
              have hs1_lt := ZMod.val_lt s1
              have hadd : (2 * (h + (m + d - h)) - 2 - s1.val) + (s1.val + 2) = 2 * (h + (m + d - h)) := by omega
              have hcast : ((2 * (h + (m + d - h)) - 2 - s1.val : ℕ) : ZMod (h + (m + d - h))) + (s1 + 2) = 0 := by
                have : (s1 + 2 : ZMod (h + (m + d - h))) = ((s1.val + 2 : ℕ) : ZMod (h + (m + d - h))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, ← Nat.cast_add, hadd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
              exact eq_neg_of_add_eq_zero_left hcast
            have htr_eq : tr = -(t1 + (1 : ZMod (h + (m + d - h)))) := by
              dsimp only [tr]
              have ht1_lt := ZMod.val_lt t1
              have hadd : (h + (m + d - h) - 1 - t1.val) + (t1.val + 1) = h + (m + d - h) := by omega
              have hcast : ((h + (m + d - h) - 1 - t1.val : ℕ) : ZMod (h + (m + d - h))) + (t1 + 1) = 0 := by
                have : (t1 + 1 : ZMod (h + (m + d - h))) = ((t1.val + 1 : ℕ) : ZMod (h + (m + d - h))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, ← Nat.cast_add, hadd, ZMod.natCast_self]
              exact eq_neg_of_add_eq_zero_left hcast
            have hsub_eq : sr - tr = ((L - (s - t).val - 1 : ℕ) : ZMod (h + (m + d - h))) := by
              rw [hsr_eq, htr_eq]
              have h1 : -(s1 + 2) - -(t1 + 1) = -((s1 - t1) + 1) := by ring
              rw [h1]
              have hst_lt : (s - t).val < L := ZMod.val_lt (s - t)
              have hadd : (L - (s - t).val - 1) + ((s1 - t1).val + 1) = h + (m + d - h) := by omega
              have hcast : ((L - (s - t).val - 1 : ℕ) : ZMod (h + (m + d - h))) + ((s1 - t1) + 1) = 0 := by
                have : ((s1 - t1) + 1 : ZMod (h + (m + d - h))) = (((s1 - t1).val + 1 : ℕ) : ZMod (h + (m + d - h))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, ← Nat.cast_add, hadd, ZMod.natCast_self]
              exact (eq_neg_of_add_eq_zero_left hcast).symm
            have hst_lt : (s - t).val < L := ZMod.val_lt (s - t)
            dsimp only [L] at hst_lt ⊢
            rw [hsub_eq, ZMod.val_natCast_of_lt (by omega)]; omega
          exact hnoMid h hh1 hh2 (c2m_o (q := j - 1) (by omega) (by omega) (by omega) Cr Q hQp hQl hQdisj_r sr hsr tr htr' hdiff_r)
  constructor
  · exact hTM.1 L d (by omega) hd forb (attS C (f x)) (attS C (f y))
      (attS_zmod_forb hm hd C (f x) (hfDC x) (hnm x))
      (attS_zmod_forb hm hd C (f y) (hfDC y) (hnm y)) hdisj_forb
  · refine hTM.1 L d (by omega) hd (fun r => forb ((L - r) % L)) (attS C (f y)) (attS C (f x))
      (attS_zmod_forb hm hd C (f y) (hfDC y) (hnm y))
      (attS_zmod_forb hm hd C (f x) (hfDC x) (hnm x)) ?_
    intro t ht s hs
    have hmod : (L - (t - s).val) % L = (s - t).val := by
      by_cases h0 : (t - s).val = 0
      · have hst : s = t := (sub_eq_zero.mp ((ZMod.natCast_zmod_val (t - s)).symm.trans (by rw [h0, Nat.cast_zero]))).symm
        subst hst; simp
      · have h1 : (t - s) + (s - t) = 0 := by abel
        have h2 := congrArg ZMod.val h1; rw [ZMod.val_add, ZMod.val_zero] at h2
        have ha := ZMod.val_lt (t - s); have hb := ZMod.val_lt (s - t)
        change ((t - s).val + (s - t).val) % L = 0 at h2
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
        dsimp only [L] at hk ⊢
        have hk1 : k = 1 := by
          rcases k with _ | _ | k'
          · omega
          · rfl
          · have : (m + d) * (k' + 1 + 1) ≥ 2 * (m + d) := by nlinarith
            omega
        subst hk1
        have hsub_eq : m + d - (t - s).val = (s - t).val := by omega
        rw [hsub_eq, Nat.mod_eq_of_lt hb]
    rw [hmod]; exact hdisj_forb s hs t ht

/-! ### Part 4: Full 2-Cycle Kneser Soundness (`exactKneserFullForb`) -/

private lemma shift_and_one_eq_tb (n k : ℕ) : (((n >>> k) &&& 1) == 1) = n.testBit k := by
  rw [Nat.testBit, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one (n >>> k) with h | h <;> simp [h]

private lemma foldl_or_bit_ms (n : ℕ) (p : ℕ → Bool) :
    (List.range n).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0 < 2 ^ n ∧
    ∀ k : ℕ, ((List.range n).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0).testBit k =
      (decide (k < n) && p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range n).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0
    have hlt := ih.1; have htb := ih.2
    constructor
    · split_ifs
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow (lt_trans hlt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)))
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
      · exact lt_trans hlt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
    · intro k; split_ifs with hp
      · rw [Nat.testBit_or, htb k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hkn : k < n
        · have hne : n ≠ k := by omega
          simp [hkn, Nat.lt_succ_of_lt hkn, hne]
        · by_cases heq : k = n
          · subst heq; simp [hp]
          · have h1 : ¬ (k < n + 1) := by omega
            simp [hkn, h1, show n ≠ k by omega]
      · rw [htb k]
        by_cases hkn : k < n
        · simp [hkn, Nat.lt_succ_of_lt hkn]
        · by_cases heq : k = n
          · subst heq; simp [Bool.eq_false_iff.mpr hp]
          · have h1 : ¬ (k < n + 1) := by omega
            simp [hkn, h1]

private noncomputable def zmodMask (L : ℕ) [NeZero L] (S : Finset (ZMod L)) : ℕ :=
  (List.range L).foldl (fun acc (x : ℕ) => if ((x : ZMod L) ∈ S) then acc ||| (1 <<< x) else acc) 0

private lemma zmodMask_spec (L : ℕ) [NeZero L] (S : Finset (ZMod L)) :
    zmodMask L S < 2 ^ L ∧
    ∀ k : ℕ, (zmodMask L S).testBit k = (decide (k < L) && decide ((k : ZMod L) ∈ S)) := by
  have h := foldl_or_bit_ms L (fun (x : ℕ) => decide ((x : ZMod L) ∈ S))
  have heq : zmodMask L S = (List.range L).foldl (fun acc (x : ℕ) => if decide ((x : ZMod L) ∈ S) then acc ||| (1 <<< x) else acc) 0 := by
    unfold zmodMask; congr 1; funext acc (x : ℕ); by_cases hx : (x : ZMod L) ∈ S <;> simp [hx]
  rw [heq]; exact h

private lemma popcntL_zmodMask (L : ℕ) [NeZero L] (S : Finset (ZMod L)) :
    popcntL L (zmodMask L S) = S.card := by
  have haux : ∀ n mk, (List.range n).foldl (fun acc x => acc + ((mk >>> x) &&& 1)) 0 =
      ((Finset.range n).filter fun x => mk.testBit x).card := by
    intro n mk; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      have hbit : ((mk >>> n) &&& 1) = if mk.testBit n then 1 else 0 := by
        rw [Nat.testBit, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one (mk >>> n) with h | h <;> simp [h]
      rw [hbit]; by_cases h : mk.testBit n = true
      · simp only [h, ↓reduceIte]; rw [Finset.card_insert_of_notMem (by simp)]
      · have hf : mk.testBit n = false := Bool.eq_false_iff.mpr h; simp [hf]
  unfold popcntL; rw [haux]
  refine card_bij (fun x _ => (x : ZMod L)) ?_ ?_ ?_
  · intro x hx; rw [mem_filter, Finset.mem_range] at hx
    have hb := (zmodMask_spec L S).2 x; rw [hx.2] at hb; simp [hx.1] at hb; exact hb
  · intro x1 hx1 x2 hx2 h
    rw [mem_filter, Finset.mem_range] at hx1 hx2
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx1.1, ZMod.val_natCast_of_lt hx2.1] at h1
  · intro z hz
    refine ⟨z.val, mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩, ZMod.natCast_zmod_val z⟩
    rw [(zmodMask_spec L S).2 z.val]; simp [ZMod.val_lt z, hz]

private lemma isDfreeMask_zmodMask (L d : ℕ) [NeZero L] (hL : 0 < L) (S : Finset (ZMod L))
    (hforb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) :
    isDfreeMask L d (zmodMask L S) = true := by
  unfold isDfreeMask; rw [List.all_eq_true]; intro x hx; rw [List.mem_range] at hx
  rw [shift_and_one_eq_tb, (zmodMask_spec L S).2 x]
  by_cases hxS : (x : ZMod L) ∈ S
  · simp only [hx, hxS, decide_true, Bool.true_and, ↓reduceIte]
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    have hbit : (((zmodMask L S >>> ((x + (j + 2)) % L)) &&& 1) == 0) = !((zmodMask L S).testBit ((x + (j + 2)) % L)) := by
      rw [Nat.testBit, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one (zmodMask L S >>> ((x + (j + 2)) % L)) with h | h <;> simp [h]
    rw [hbit, (zmodMask_spec L S).2 ((x + (j + 2)) % L)]
    have hlt := Nat.mod_lt (x + (j + 2)) hL
    have hnot : (((x + (j + 2)) % L : ℕ) : ZMod L) ∉ S := by
      rw [ZMod.natCast_mod, Nat.cast_add]; exact hforb (x : ZMod L) hxS (j + 2) (by omega) (by omega)
    simp only [hlt, hnot, decide_true, decide_false, Bool.true_and, Bool.not_false]
  · simp [hx, hxS]

private lemma diffFullWinMask_testBit (L maxA : ℕ) [NeZero L] (S T : Finset (ZMod L)) (r : ℕ)
    (hr : ((diffFullWinMask L maxA (zmodMask L S) (zmodMask L T) >>> r) &&& 1 == 1) = true) :
    r < L ∧ ∃ s ∈ S, ∃ t ∈ T, (s - t).val = r ∨ (t - s).val = r := by
  rw [shift_and_one_eq_tb] at hr
  have hspec := (foldl_or_bit_ms maxA (fun r0 =>
    decide (r0 < L) && (List.range L).any fun s =>
      ((zmodMask L S >>> s) &&& 1 == 1) &&
      (((zmodMask L T >>> ((s + L - r0) % L)) &&& 1 == 1) || ((zmodMask L T >>> ((s + r0) % L)) &&& 1 == 1)))).2 r
  have heq : diffFullWinMask L maxA (zmodMask L S) (zmodMask L T) =
      (List.range maxA).foldl (fun acc r0 =>
        if (decide (r0 < L) && (List.range L).any fun s =>
          ((zmodMask L S >>> s) &&& 1 == 1) &&
          (((zmodMask L T >>> ((s + L - r0) % L)) &&& 1 == 1) || ((zmodMask L T >>> ((s + r0) % L)) &&& 1 == 1)))
        then acc ||| (1 <<< r0) else acc) 0 := by
    unfold diffFullWinMask; congr 1; funext acc r0
    by_cases h1 : r0 < L <;> simp [h1]
  rw [heq, hspec] at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true] at hr
  rcases hr with ⟨_, hrL, s, hsL, hsS, ht1 | ht2⟩
  · rw [shift_and_one_eq_tb, (zmodMask_spec L S).2 s] at hsS; simp [hsL] at hsS
    rw [shift_and_one_eq_tb, (zmodMask_spec L T).2 ((s + L - r) % L)] at ht1
    simp only [Nat.mod_lt _ (NeZero.pos L), decide_true, Bool.true_and, decide_eq_true_eq] at ht1
    refine ⟨hrL, (s : ZMod L), hsS, (((s + L - r) % L : ℕ) : ZMod L), ht1, Or.inl ?_⟩
    rw [ZMod.natCast_mod]
    have hsub : (s : ZMod L) - ((s + L - r : ℕ) : ZMod L) = (r : ZMod L) := by
      have hadd : (s + L - r) + r = s + L := by omega
      have hcast : ((s + L - r : ℕ) : ZMod L) + (r : ZMod L) = (s : ZMod L) := by
        rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
      exact (eq_sub_of_add_eq' hcast).symm
    rw [hsub, ZMod.val_natCast_of_lt hrL]
  · rw [shift_and_one_eq_tb, (zmodMask_spec L S).2 s] at hsS; simp [hsL] at hsS
    rw [shift_and_one_eq_tb, (zmodMask_spec L T).2 ((s + r) % L)] at ht2
    simp only [Nat.mod_lt _ (NeZero.pos L), decide_true, Bool.true_and, decide_eq_true_eq] at ht2
    refine ⟨hrL, (s : ZMod L), hsS, (((s + r) % L : ℕ) : ZMod L), ht2, Or.inr ?_⟩
    rw [ZMod.natCast_mod]
    have hsub : ((s + r : ℕ) : ZMod L) - (s : ZMod L) = (r : ZMod L) := by push_cast; ring
    rw [hsub, ZMod.val_natCast_of_lt hrL]

private lemma exactKneserFullForb_sound {a b m d1 d2 : ℕ}
    (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    {B : SG (Fin a ⊕ Fin b)}
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v) (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w)
    (hnm1 : ∀ z, z = v ∨ z = w → ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B.induce {q | inC C1 q ∨ q = z}))
    (hnm2 : ∀ z, z = v ∨ z = w → ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {q | inC C2 q ∨ q = z})) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    exactKneserFullForb m d1 d2 (attS C1 v).card (attS C1 w).card (attS C2 v).card (attS C2 w).card = false := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  by_contra hne
  have htr : exactKneserFullForb m d1 d2 (attS C1 v).card (attS C1 w).card (attS C2 v).card (attS C2 w).card = true :=
    Bool.eq_true_of_not_eq_false hne
  unfold exactKneserFullForb at htr
  by_cases h0 : (attS C1 v).card = 0 ∨ (attS C1 w).card = 0 ∨ (attS C2 v).card = 0 ∨ (attS C2 w).card = 0
  · rw [if_pos h0] at htr; cases htr
  · rw [if_neg h0] at htr
    push_neg at h0
    rcases h0 with ⟨hp1, hq1, hp2, hq2⟩
    let L1 := m + d1; let L2 := m + d2
    obtain ⟨s1_0, hs1_0⟩ := card_pos.mp (Nat.pos_of_ne_zero hp1)
    obtain ⟨s2_0, hs2_0⟩ := card_pos.mp (Nat.pos_of_ne_zero hp2)
    let S1' : Finset (ZMod L1) := (attS C1 v).image (· - s1_0)
    let T1' : Finset (ZMod L1) := (attS C1 w).image (· - s1_0)
    let S2' : Finset (ZMod L2) := (attS C2 v).image (· - s2_0)
    let T2' : Finset (ZMod L2) := (attS C2 w).image (· - s2_0)
    have hshift_forb : ∀ (L d : ℕ) [NeZero L] (A : Finset (ZMod L)) (c : ZMod L),
        (∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ A) →
        ∀ x ∈ A.image (· - c), ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ A.image (· - c) := by
      intro L d _ A c hf x hx t ht1 ht2 hmem
      obtain ⟨a0, ha0, rfl⟩ := mem_image.mp hx
      obtain ⟨b0, hb0, hbe⟩ := mem_image.mp hmem
      have : b0 = a0 + (t : ZMod L) := by linear_combination hbe
      subst this; exact hf a0 ha0 t ht1 ht2 hb0
    have hS1'c : S1'.card = (attS C1 v).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hT1'c : T1'.card = (attS C1 w).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hS2'c : S2'.card = (attS C2 v).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hT2'c : T2'.card = (attS C2 w).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have h0S1' : (0 : ZMod L1) ∈ S1' := mem_image.mpr ⟨s1_0, hs1_0, sub_self s1_0⟩
    have h0S2' : (0 : ZMod L2) ∈ S2' := mem_image.mpr ⟨s2_0, hs2_0, sub_self s2_0⟩
    let sm1 := zmodMask L1 S1'; let tm1 := zmodMask L1 T1'
    let sm2 := zmodMask L2 S2'; let tm2 := zmodMask L2 T2'
    have hsh1 : 1 <<< L1 = 2 ^ L1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsh2 : 1 <<< L2 = 2 ^ L2 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsm1_in : sm1 ∈ ((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
        popcntL L1 mk == (attS C1 v).card && (mk &&& 1 == 1) := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨by rw [hsh1]; exact (zmodMask_spec L1 S1').1,
        isDfreeMask_zmodMask L1 d1 (by omega) S1' (hshift_forb L1 d1 _ s1_0 (attS_zmod_forb hm hd1 C1 v hv1 (hnm1 v (Or.inl rfl))))⟩,
        by rw [popcntL_zmodMask, hS1'c], ?_⟩
      have hb := (zmodMask_spec L1 S1').2 0
      rw [← shift_and_one_eq_tb, Nat.shiftRight_zero] at hb
      simp only [show 0 < L1 by omega, Nat.cast_zero, h0S1', decide_true, Bool.true_and] at hb
      exact beq_iff_eq.mp hb
    have htm1_in : tm1 ∈ ((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
        popcntL L1 mk == (attS C1 w).card := by
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨⟨by rw [hsh1]; exact (zmodMask_spec L1 T1').1,
        isDfreeMask_zmodMask L1 d1 (by omega) T1' (hshift_forb L1 d1 _ s1_0 (attS_zmod_forb hm hd1 C1 w hw1 (hnm1 w (Or.inr rfl))))⟩,
        by rw [popcntL_zmodMask, hT1'c]⟩
    have hsm2_in : sm2 ∈ ((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
        popcntL L2 mk == (attS C2 v).card && (mk &&& 1 == 1) := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨by rw [hsh2]; exact (zmodMask_spec L2 S2').1,
        isDfreeMask_zmodMask L2 d2 (by omega) S2' (hshift_forb L2 d2 _ s2_0 (attS_zmod_forb hm (by omega) C2 v hv2 (hnm2 v (Or.inl rfl))))⟩,
        by rw [popcntL_zmodMask, hS2'c], ?_⟩
      have hb := (zmodMask_spec L2 S2').2 0
      rw [← shift_and_one_eq_tb, Nat.shiftRight_zero] at hb
      simp only [show 0 < L2 by omega, Nat.cast_zero, h0S2', decide_true, Bool.true_and] at hb
      exact beq_iff_eq.mp hb
    have htm2_in : tm2 ∈ ((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
        popcntL L2 mk == (attS C2 w).card := by
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨⟨by rw [hsh2]; exact (zmodMask_spec L2 T2').1,
        isDfreeMask_zmodMask L2 d2 (by omega) T2' (hshift_forb L2 d2 _ s2_0 (attS_zmod_forb hm (by omega) C2 w hw2 (hnm2 w (Or.inr rfl))))⟩,
        by rw [popcntL_zmodMask, hT2'c]⟩
    have hm1_in : diffFullWinMask L1 (m + d1 - 1) sm1 tm1 ∈
        ((((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
            popcntL L1 mk == (attS C1 v).card && (mk &&& 1 == 1)).flatMap fun sm =>
          (((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
            popcntL L1 mk == (attS C1 w).card).map fun tm => diffFullWinMask L1 (m + d1 - 1) sm tm).eraseDups := by
      rw [List.mem_eraseDups, List.mem_flatMap]
      exact ⟨sm1, hsm1_in, List.mem_map.mpr ⟨tm1, htm1_in, rfl⟩⟩
    have hm2_in : diffFullWinMask L2 (m + d1 - 1) sm2 tm2 ∈
        ((((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
            popcntL L2 mk == (attS C2 v).card && (mk &&& 1 == 1)).flatMap fun sm =>
          (((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
            popcntL L2 mk == (attS C2 w).card).map fun tm => diffFullWinMask L2 (m + d1 - 1) sm tm).eraseDups := by
      rw [List.mem_eraseDups, List.mem_flatMap]
      exact ⟨sm2, hsm2_in, List.mem_map.mpr ⟨tm2, htm2_in, rfl⟩⟩
    dsimp only at htr
    have hhit := List.all_eq_true.mp (List.all_eq_true.mp htr _ hm1_in) _ hm2_in
    rw [List.any_eq_true] at hhit; obtain ⟨dh, hdh, hhit2⟩ := hhit; rw [List.mem_range] at hdh
    rw [List.any_eq_true] at hhit2; obtain ⟨r1, hr1, hbits⟩ := hhit2; rw [List.mem_range] at hr1
    rw [Bool.and_eq_true] at hbits
    let h := m + dh; let r2 := h - r1 - 2
    obtain ⟨_, s1', hs1', t1', ht1', hd1_eq⟩ := diffFullWinMask_testBit L1 (m + d1 - 1) S1' T1' r1 hbits.1
    obtain ⟨_, s2', hs2', t2', ht2', hd2_eq⟩ := diffFullWinMask_testBit L2 (m + d1 - 1) S2' T2' r2 hbits.2
    obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hs1'; obtain ⟨b1, hb1, rfl⟩ := mem_image.mp ht1'
    obtain ⟨a2, ha2, rfl⟩ := mem_image.mp hs2'; obtain ⟨b2, hb2, rfl⟩ := mem_image.mp ht2'
    have hsub1 : (a1 - s1_0) - (b1 - s1_0) = a1 - b1 := by ring
    have hsub1' : (b1 - s1_0) - (a1 - s1_0) = b1 - a1 := by ring
    have hsub2 : (a2 - s2_0) - (b2 - s2_0) = a2 - b2 := by ring
    have hsub2' : (b2 - s2_0) - (a2 - s2_0) = b2 - a2 := by ring
    rw [hsub1, hsub1'] at hd1_eq; rw [hsub2, hsub2'] at hd2_eq
    -- Reindex C1 and C2 to h (and reverse if needed so (a - b).val = r)!
    have hh1 : 5 ≤ h := by omega
    have hh2_1 : h < L1 := by omega
    have hh2_2 : h < L2 := by omega
    letI : NeZero (h + (L1 - h)) := ⟨by omega⟩
    letI : NeZero (h + (L2 - h)) := ⟨by omega⟩
    have hre1 : h + (L1 - h) = L1 := by omega
    have hre2 : h + (L2 - h) = L2 := by omega
    have hpick : ∀ (d : ℕ) [NeZero (m + d)] (hd : 1 ≤ d) (hh_lt : h < m + d) (C : CObj B m d)
        (a0 b0 : ZMod (m + d)) (ha0 : a0 ∈ attS C v) (hb0 : b0 ∈ attS C w) (r : ℕ)
        (hr_eq : (a0 - b0).val = r ∨ (b0 - a0).val = r),
        letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
        ∃ (C' : CObj B h (m + d - h)) (a' b' : ZMod (h + (m + d - h))),
          (∀ z, inC C' z ↔ inC C z) ∧ a' ∈ attS C' v ∧ b' ∈ attS C' w ∧ (a' - b').val = r := by
      intro d _ hd hh_lt C a0 b0 ha0 hb0 r hr_eq
      letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
      have hre : h + (m + d - h) = m + d := by omega
      let Ci := C.reindex (by omega : 1 ≤ h) hh_lt
      let a1' : ZMod (h + (m + d - h)) := (a0.val : ZMod (h + (m + d - h)))
      let b1' : ZMod (h + (m + d - h)) := (b0.val : ZMod (h + (m + d - h)))
      have ha1' : a1' ∈ attS Ci v := attS_reindex_mem (by omega) hh_lt C v a0 ha0
      have hb1' : b1' ∈ attS Ci w := attS_reindex_mem (by omega) hh_lt C w b0 hb0
      rcases hr_eq with hfwd | hrev
      · exact ⟨Ci, a1', b1', inC_reindex C (by omega) hh_lt, ha1', hb1', by rw [zmod_sub_val_reindex hre a0 b0]; exact hfwd⟩
      · have hL2' : 2 ≤ h + (m + d - h) := by omega
        let Cr := Ci.rev hL2'
        have hinCr : ∀ z, inC Cr z ↔ inC C z := fun z => (inC_rev hL2' Ci z).trans (inC_reindex C (by omega) hh_lt z)
        rcases hsame with ⟨hvl, hwl⟩ | ⟨hvr, hwr⟩
        · cases hv' : v with
          | inr _ => rw [hv'] at hvl; cases hvl
          | inl u1 => cases hw' : w with
            | inr _ => rw [hw'] at hwl; cases hwl
            | inl u2 =>
              rw [hv'] at ha1'; rw [hw'] at hb1'
              let ar := (((2 * (h + (m + d - h)) - 2 - a1'.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h)))
              let br := (((2 * (h + (m + d - h)) - 2 - b1'.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h)))
              have har : ar ∈ attS Cr (inl u1) := attS_rev_inl hL2' Ci u1 a1' ha1'
              have hbr : br ∈ attS Cr (inl u2) := attS_rev_inl hL2' Ci u2 b1' hb1'
              have hsub_rev : ar - br = b1' - a1' := by
                have hmk : ∀ z : ZMod (h + (m + d - h)),
                    (((2 * (h + (m + d - h)) - 2 - z.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h))) = -(z + 2) := by
                  intro z; rw [ZMod.natCast_mod]
                  have hzlt := ZMod.val_lt z
                  have hadd : (2 * (h + (m + d - h)) - 2 - z.val) + (z.val + 2) = 2 * (h + (m + d - h)) := by omega
                  have hc : ((2 * (h + (m + d - h)) - 2 - z.val : ℕ) : ZMod (h + (m + d - h))) + (z + 2) = 0 := by
                    have : (z + 2 : ZMod (h + (m + d - h))) = ((z.val + 2 : ℕ) : ZMod (h + (m + d - h))) := by
                      push_cast; rw [ZMod.natCast_zmod_val]
                    rw [this, ← Nat.cast_add, hadd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
                  exact eq_neg_of_add_eq_zero_left hc
                dsimp only [ar, br]; rw [hmk a1', hmk b1']; ring
              refine ⟨Cr, ar, br, hinCr, har, hbr, ?_⟩
              rw [hsub_rev, zmod_sub_val_reindex hre b0 a0]; exact hrev
        · cases hv' : v with
          | inl _ => rw [hv'] at hvr; cases hvr
          | inr u1 => cases hw' : w with
            | inl _ => rw [hw'] at hwr; cases hwr
            | inr u2 =>
              rw [hv'] at ha1'; rw [hw'] at hb1'
              let ar := ((h + (m + d - h) - 1 - a1'.val : ℕ) : ZMod (h + (m + d - h)))
              let br := ((h + (m + d - h) - 1 - b1'.val : ℕ) : ZMod (h + (m + d - h)))
              have har : ar ∈ attS Cr (inr u1) := attS_rev_inr hL2' Ci u1 a1' ha1'
              have hbr : br ∈ attS Cr (inr u2) := attS_rev_inr hL2' Ci u2 b1' hb1'
              have hsub_rev : ar - br = b1' - a1' := by
                have hmk : ∀ z : ZMod (h + (m + d - h)),
                    ((h + (m + d - h) - 1 - z.val : ℕ) : ZMod (h + (m + d - h))) = -(z + 1) := by
                  intro z; have hzlt := ZMod.val_lt z
                  have hadd : (h + (m + d - h) - 1 - z.val) + (z.val + 1) = h + (m + d - h) := by omega
                  have hc : ((h + (m + d - h) - 1 - z.val : ℕ) : ZMod (h + (m + d - h))) + (z + 1) = 0 := by
                    have : (z + 1 : ZMod (h + (m + d - h))) = ((z.val + 1 : ℕ) : ZMod (h + (m + d - h))) := by
                      push_cast; rw [ZMod.natCast_zmod_val]
                    rw [this, ← Nat.cast_add, hadd, ZMod.natCast_self]
                  exact eq_neg_of_add_eq_zero_left hc
                dsimp only [ar, br]; rw [hmk a1', hmk b1']; ring
              refine ⟨Cr, ar, br, hinCr, har, hbr, ?_⟩
              rw [hsub_rev, zmod_sub_val_reindex hre b0 a0]; exact hrev
    obtain ⟨C1', a1', b1', h1eq, ha1', hb1', hd1'⟩ := hpick d1 hd1 hh2_1 C1 a1 b1 ha1 hb1 r1 hd1_eq
    obtain ⟨C2', a2', b2', h2eq, ha2', hb2', hd2'⟩ := hpick d2 (by omega) hh2_2 C2 a2 b2 ha2 hb2 r2 hd2_eq
    exact hB_noMid h (by omega) hh2_1 (c2m_2 hh1 (by omega) (by omega) C1' C2'
      (fun z ⟨h1, h2⟩ => hdisjC z ⟨(h1eq z).mp h1, (h2eq z).mp h2⟩)
      hvw hsame (fun h1 => hv1 ((h1eq v).mp h1)) (fun h2 => hv2 ((h2eq v).mp h2))
      (fun h1 => hw1 ((h1eq w).mp h1)) (fun h2 => hw2 ((h2eq w).mp h2))
      a1' ha1' b1' hb1' a2' ha2' b2' hb2' (by omega))

/-! ### Part 5: 1D-Bracketed Pure-`Int` Delsarte Verifier -/

private def maxProd4 (a2 b2 a1 b1 : ℤ) : ℤ :=
  max (max (a2 * a1) (a2 * b1)) (max (b2 * a1) (b2 * b1))

private lemma mul_le_maxProd4 {a2 b2 a1 b1 u v : ℤ} (hu1 : a2 ≤ u) (hu2 : u ≤ b2)
    (hv1 : a1 ≤ v) (hv2 : v ≤ b1) : u * v ≤ maxProd4 a2 b2 a1 b1 := by
  unfold maxProd4
  by_cases hv : 0 ≤ v
  · have h1 : u * v ≤ b2 * v := mul_le_mul_of_nonneg_right hu2 hv
    by_cases hb2 : 0 ≤ b2
    · exact h1.trans ((mul_le_mul_of_nonneg_left hv2 hb2).trans (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact h1.trans ((mul_le_mul_of_nonpos_left hv1 (by omega)).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
  · have h1 : u * v ≤ a2 * v := mul_le_mul_of_nonpos_right hu1 (by omega)
    by_cases ha2 : 0 ≤ a2
    · exact h1.trans ((mul_le_mul_of_nonneg_left hv2 ha2).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact h1.trans ((mul_le_mul_of_nonpos_left hv1 (by omega)).trans (le_trans (le_max_left _ _) (le_max_left _ _)))

private def checkBracket1D (L : ℕ) (cs ss los his : Array (Array ℤ)) : Bool :=
  (List.range cs.size).all fun r =>
    let c := cs.getD r #[]
    let s := ss.getD r #[]
    let lo := los.getD r #[]
    let hi := his.getD r #[]
    (List.range L).all fun x =>
      (List.range L).all fun xp =>
        let dx := (x + L - xp) % L
        let v := c.getD x 0 * c.getD xp 0 + s.getD x 0 * s.getD xp 0
        decide (lo.getD dx 0 ≤ v ∧ v ≤ hi.getD dx 0)

private def checkDelsarteOffDx (m d1 d2 : ℕ)
    (lo2 hi2 lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (M1 : ℤ) (dx : ℕ) : Bool :=
  (List.range (m + d1)).all fun dy =>
    if (dx = 0 ∧ dy = 0) ∨ isForbDelsarte m d1 d2 dx dy then true
    else
      let tot := (coeffs.map fun t =>
        (t.2.2 : ℤ) * maxProd4
          ((lo2.getD t.1 #[]).getD dx 0) ((hi2.getD t.1 #[]).getD dx 0)
          ((lo1.getD t.2.1 #[]).getD dy 0) ((hi1.getD t.2.1 #[]).getD dy 0)).sum
      decide (tot ≤ -M1)

private def checkDelsarteCert (m d1 d2 : ℕ)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  decide (0 < M1) &&
  decide (2 * (1 + (D_hi / M1).toNat) ≤ target) &&
  checkBracket1D L2 c2s s2s lo2 hi2 &&
  checkBracket1D L1 c1s s1s lo1 hi1 &&
  decide ((coeffs.map fun t => (t.2.2 : ℤ) * (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0).sum ≤ D_hi) &&
  (List.range L2).all (checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1)

private lemma checkDelsarteCert_of_parts (m d1 d2 : ℕ)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ)
    (h1 : (decide (0 < M1) && decide (2 * (1 + (D_hi / M1).toNat) ≤ target) &&
      decide ((coeffs.map fun t => (t.2.2 : ℤ) * (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0).sum ≤ D_hi)) = true)
    (hbr2 : checkBracket1D (m + d2) c2s s2s lo2 hi2 = true)
    (hbr1 : checkBracket1D (m + d1) c1s s1s lo1 hi1 = true)
    (hoff : (List.range (m + d2)).all (checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1) = true) :
    checkDelsarteCert m d1 d2 c2s s2s lo2 hi2 c1s s1s lo1 hi1 coeffs D_hi M1 target = true := by
  unfold checkDelsarteCert
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨⟨⟨h1.1.1, h1.1.2⟩, hbr2⟩, hbr1⟩, h1.2⟩, hoff⟩

private lemma delsarte_of_cert (m d1 d2 : ℕ) (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ)
    (hidx : coeffs.all (fun t => decide (t.1 < c2s.size ∧ t.2.1 < c1s.size)) = true)
    (hchk : checkDelsarteCert m d1 d2 c2s s2s lo2 hi2 c1s s1s lo1 hi1 coeffs D_hi M1 target = true)
    (hCC : CrossAndChordEngines)
    (G : SG (Fin ((m + d1) + (m + d2)) ⊕ Fin ((m + d1) + (m + d2))))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h1a : ∀ i : Fin (m + d1), G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (h2a : ∀ i : Fin (m + d2), G.Adj (inl ⟨(m + d1) + i.val, by omega⟩) (inr ⟨(m + d1) + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d2), G.Adj (inr ⟨(m + d1) + i.val, by omega⟩)
      (inl ⟨(m + d1) + (i.val + 1) % (m + d2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d2); omega⟩))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ G)) :
    (univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (inl p.1) (inr p.2)).card ≤ target := by
  let L1 := m + d1; let L2 := m + d2
  unfold checkDelsarteCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hM1, htarget⟩, hbr2⟩, hbr1⟩, hdiag⟩, hoff⟩ := hchk
  have hb2 : ∀ r < c2s.size, ∀ x xp : Fin L2,
      let dx := (x.val + L2 - xp.val) % L2
      let v := (c2s.getD r #[]).getD x.val 0 * (c2s.getD r #[]).getD xp.val 0 +
               (s2s.getD r #[]).getD x.val 0 * (s2s.getD r #[]).getD xp.val 0
      (lo2.getD r #[]).getD dx 0 ≤ v ∧ v ≤ (hi2.getD r #[]).getD dx 0 := by
    intro r hr x xp; unfold checkBracket1D at hbr2
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbr2 r (List.mem_range.mpr hr))
      x.val (List.mem_range.mpr x.isLt)) xp.val (List.mem_range.mpr xp.isLt)
    simpa using this
  have hb1 : ∀ r < c1s.size, ∀ y yp : Fin L1,
      let dy := (y.val + L1 - yp.val) % L1
      let v := (c1s.getD r #[]).getD y.val 0 * (c1s.getD r #[]).getD yp.val 0 +
               (s1s.getD r #[]).getD y.val 0 * (s1s.getD r #[]).getD yp.val 0
      (lo1.getD r #[]).getD dy 0 ≤ v ∧ v ≤ (hi1.getD r #[]).getD dy 0 := by
    intro r hr y yp; unfold checkBracket1D at hbr1
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbr1 r (List.mem_range.mpr hr))
      y.val (List.mem_range.mpr y.isLt)) yp.val (List.mem_range.mpr yp.isLt)
    simpa using this
  let terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ) :=
    coeffs.map fun t =>
      (fun x => (c2s.getD t.1 #[]).getD x.val 0,
       fun x => (s2s.getD t.1 #[]).getD x.val 0,
       fun y => (c1s.getD t.2.1 #[]).getD y.val 0,
       fun y => (s1s.getD t.2.1 #[]).getD y.val 0,
       t.2.2)
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g h; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
  have hD_ok : ∀ (x : Fin L2) (y : Fin L1),
      (terms.map fun t => (t.2.2.2.2 : ℤ) *
        (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
        (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi := by
    intro x y; refine le_trans ?_ hdiag; simp only [terms, List.map_map]
    apply hsum_le; intro t ht
    have hti := List.all_eq_true.mp hidx t ht; simp only [decide_eq_true_eq] at hti
    have h2 := (hb2 t.1 hti.1 x x).2; have h1 := (hb1 t.2.1 hti.2 y y).2
    have hz2 : (x.val + L2 - x.val) % L2 = 0 := by rw [show x.val + L2 - x.val = L2 by omega, Nat.mod_self]
    have hz1 : (y.val + L1 - y.val) % L1 = 0 := by rw [show y.val + L1 - y.val = L1 by omega, Nat.mod_self]
    simp only [hz2] at h2; simp only [hz1] at h1
    have hnn2 : 0 ≤ (c2s.getD t.1 #[]).getD x.val 0 * (c2s.getD t.1 #[]).getD x.val 0 +
        (s2s.getD t.1 #[]).getD x.val 0 * (s2s.getD t.1 #[]).getD x.val 0 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hnn1 : 0 ≤ (c1s.getD t.2.1 #[]).getD y.val 0 * (c1s.getD t.2.1 #[]).getD y.val 0 +
        (s1s.getD t.2.1 #[]).getD y.val 0 * (s1s.getD t.2.1 #[]).getD y.val 0 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hprod := mul_le_mul h2 h1 hnn1 (le_trans hnn2 h2)
    have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg t.2.2)
    simpa [Function.comp, mul_assoc] using hmul
  have hO_ok : ∀ (x x' : Fin L2) (y y' : Fin L1),
      (x ≠ x' ∨ y ≠ y') →
      isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
      (terms.map fun t => (t.2.2.2.2 : ℤ) *
        (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
        (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1 := by
    intro x x' y y' hne hnf
    let dx := (x.val + L2 - x'.val) % L2; let dy := (y.val + L1 - y'.val) % L1
    have hne_d : ¬ (dx = 0 ∧ dy = 0) := by
      rintro ⟨hdx, hdy⟩
      have hx : x = x' := Fin.ext (by
        have hxl := x.isLt; have hx'l := x'.isLt
        by_cases hle : x'.val ≤ x.val
        · have heq : (x.val + L2 - x'.val) % L2 = x.val - x'.val := by
            rw [show x.val + L2 - x'.val = (x.val - x'.val) + L2 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          change (x.val + L2 - x'.val) % L2 = 0 at hdx; omega
        · have heq : (x.val + L2 - x'.val) % L2 = x.val + L2 - x'.val := Nat.mod_eq_of_lt (by omega)
          change (x.val + L2 - x'.val) % L2 = 0 at hdx; omega)
      have hy : y = y' := Fin.ext (by
        have hyl := y.isLt; have hy'l := y'.isLt
        by_cases hle : y'.val ≤ y.val
        · have heq : (y.val + L1 - y'.val) % L1 = y.val - y'.val := by
            rw [show y.val + L1 - y'.val = (y.val - y'.val) + L1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          change (y.val + L1 - y'.val) % L1 = 0 at hdy; omega
        · have heq : (y.val + L1 - y'.val) % L1 = y.val + L1 - y'.val := Nat.mod_eq_of_lt (by omega)
          change (y.val + L1 - y'.val) % L1 = 0 at hdy; omega)
      rcases hne with h | h <;> contradiction
    have hoff_dx : checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1 dx = true :=
      List.all_eq_true.mp hoff dx (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    unfold checkDelsarteOffDx at hoff_dx
    have hoff_d := List.all_eq_true.mp hoff_dx dy (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hcond_f : ¬ ((dx = 0 ∧ dy = 0) ∨ isForbDelsarte m d1 d2 dx dy = true) := by
      rintro (h | h)
      · exact hne_d h
      · change isForbDelsarte m d1 d2 dx dy = false at hnf; rw [hnf] at h; cases h
    rw [if_neg hcond_f, decide_eq_true_eq] at hoff_d
    refine le_trans ?_ hoff_d; simp only [terms, List.map_map]
    apply hsum_le; intro t ht
    have hti := List.all_eq_true.mp hidx t ht; simp only [decide_eq_true_eq] at hti
    have h2 := hb2 t.1 hti.1 x x'; have h1 := hb1 t.2.1 hti.2 y y'
    have hmp := mul_le_maxProd4 h2.1 h2.2 h1.1 h1.2
    have hmul := mul_le_mul_of_nonneg_left hmp (Nat.cast_nonneg t.2.2)
    simpa [Function.comp, mul_assoc, dx, dy] using hmul
  exact (hCC.2.2.2.2.2.2.2 m d1 d2 hm hd1 hd12 G hG h1a h1b h2a h2b hmid terms D_hi M1 hM1 hD_ok hO_ok).trans htarget

/-! ### Part 6: Shared 1D Bracket Tables and Band Delsarte Certificates -/

private def del1d_6_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000], #[100000,50000,-50000,-100000,-50000,50000], #[100000,-50000,-50000,100000,-50000,-50000], #[100000,-100000,100000,-100000,100000,-100000]]
private def del1d_6_s : Array (Array ℤ) := #[#[0,0,0,0,0,0], #[0,86603,86603,0,-86603,-86603], #[0,86603,-86603,0,86603,-86603], #[0,0,0,0,0,0]]
private def del1d_6_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000000000,5000000000,-5000079609,-10000079609,-5000079609,5000000000], #[10000000000,-5000079609,-5000079609,10000000000,-5000079609,-5000079609], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private def del1d_6_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000079609,5000079609,-5000000000,-10000000000,-5000000000,5000079609], #[10000079609,-5000000000,-5000000000,10000079609,-5000000000,-5000000000], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private lemma del1d_6_ok : checkBracket1D 6 del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi = true := by decide

private def del1d_7_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000], #[100000,62349,-22252,-90097,-90097,-22252,62349], #[100000,-22252,-90097,62349,62349,-90097,-22252], #[100000,-90097,62349,-22252,-22252,62349,-90097]]
private def del1d_7_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0], #[0,78183,97493,43388,-43388,-97493,-78183], #[0,97493,-43388,-78183,78183,43388,-97493], #[0,43388,-78183,97493,-97493,78183,-43388]]
private def del1d_7_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[9999979290,6234864728,-2225253849,-9009733545,-9009733545,-2225253849,6234864728], #[9999979290,-2225253849,-9009733545,6234864728,6234864728,-9009733545,-2225253849], #[9999979290,-9009733545,6234864728,-2225253849,-2225253849,6234864728,-9009733545]]
private def del1d_7_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000036553,6234950865,-2225183688,-9009661857,-9009661857,-2225183688,6234950865], #[10000036553,-2225183688,-9009661857,6234950865,6234950865,-9009661857,-2225183688], #[10000036553,-9009661857,6234950865,-2225183688,-2225183688,6234950865,-9009661857]]
private lemma del1d_7_ok : checkBracket1D 7 del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi = true := by decide

private def del1d_8_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000], #[100000,70711,0,-70711,-100000,-70711,0,70711], #[100000,0,-100000,0,100000,0,-100000,0], #[100000,-70711,0,70711,-100000,70711,0,-70711], #[100000,-100000,100000,-100000,100000,-100000,100000,-100000]]
private def del1d_8_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0], #[0,70711,100000,70711,0,-70711,-100000,-70711], #[0,100000,0,-100000,0,100000,0,-100000], #[0,70711,-100000,70711,0,-70711,100000,-70711], #[0,0,0,0,0,0,0,0]]
private def del1d_8_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000000000,7071100000,0,-7071100000,-10000091042,-7071100000,0,7071100000], #[10000000000,0,-10000000000,0,10000000000,0,-10000000000,0], #[10000000000,-7071100000,0,7071100000,-10000091042,7071100000,0,-7071100000], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private def del1d_8_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000091042,7071100000,0,-7071100000,-10000000000,-7071100000,0,7071100000], #[10000000000,0,-10000000000,0,10000000000,0,-10000000000,0], #[10000091042,-7071100000,0,7071100000,-10000000000,7071100000,0,-7071100000], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private lemma del1d_8_ok : checkBracket1D 8 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi = true := by decide

private def del1d_9_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000,100000], #[100000,76604,17365,-50000,-93969,-93969,-50000,17365,76604], #[100000,17365,-93969,-50000,76604,76604,-50000,-93969,17365], #[100000,-50000,-50000,100000,-50000,-50000,100000,-50000,-50000], #[100000,-93969,76604,-50000,17365,17365,-50000,76604,-93969]]
private def del1d_9_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0], #[0,64279,98481,86603,34202,-34202,-86603,-98481,-64279], #[0,98481,34202,-86603,-64279,64279,86603,-34202,-98481], #[0,86603,-86603,0,86603,-86603,0,86603,-86603], #[0,34202,-64279,86603,-98481,98481,-86603,64279,-34202]]
private def del1d_9_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[9999949765,7660396157,1736382975,-5000079609,-9397000043,-9397000043,-5000079609,1736382975,7660396157], #[9999949765,1736382975,-9397000043,-5000079609,7660396157,7660396157,-5000079609,-9397000043,1736382975], #[10000000000,-5000079609,-5000079609,10000000000,-5000079609,-5000079609,10000000000,-5000079609,-5000079609], #[9999949765,-9397000043,7660396157,-5000079609,1736382975,1736382975,-5000079609,7660396157,-9397000043]]
private def del1d_9_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000079609,7660500043,1736554237,-4999930918,-9396871634,-9396871634,-4999930918,1736554237,7660500043], #[10000079609,1736554237,-9396871634,-4999930918,7660500043,7660500043,-4999930918,-9396871634,1736554237], #[10000079609,-5000000000,-5000000000,10000079609,-5000000000,-5000000000,10000079609,-5000000000,-5000000000], #[10000079609,-9396871634,7660500043,-4999930918,1736554237,1736554237,-4999930918,7660500043,-9396871634]]
private lemma del1d_9_ok : checkBracket1D 9 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi = true := by decide

private def del1d_10_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000,100000,100000], #[100000,80902,30902,-30902,-80902,-100000,-80902,-30902,30902,80902], #[100000,30902,-80902,-80902,30902,100000,30902,-80902,-80902,30902], #[100000,-30902,-80902,80902,30902,-100000,30902,80902,-80902,-30902], #[100000,-80902,30902,30902,-80902,100000,-80902,30902,30902,-80902], #[100000,-100000,100000,-100000,100000,-100000,100000,-100000,100000,-100000]]
private def del1d_10_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0], #[0,58779,95106,95106,58779,0,-58779,-95106,-95106,-58779], #[0,95106,58779,-58779,-95106,0,95106,58779,-58779,-95106], #[0,95106,-58779,-58779,95106,0,-95106,58779,58779,-95106], #[0,58779,-95106,95106,-58779,0,58779,-95106,95106,-58779], #[0,0,0,0,0,0,0,0,0,0]]
private def del1d_10_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000000000,8090200000,3090162763,-3090201970,-8090269178,-10000104445,-8090269178,-3090201970,3090162763,8090200000], #[10000000000,3090162763,-8090269178,-8090269178,3090162763,10000000000,3090162763,-8090269178,-8090269178,3090162763], #[10000000000,-3090201970,-8090269178,8090200000,3090162763,-10000104445,3090162763,8090200000,-8090269178,-3090201970], #[10000000000,-8090269178,3090162763,3090162763,-8090269178,10000000000,-8090269178,3090162763,3090162763,-8090269178], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private def del1d_10_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000104445,8090269178,3090201970,-3090162763,-8090200000,-10000000000,-8090200000,-3090162763,3090201970,8090269178], #[10000104445,3090201970,-8090200000,-8090200000,3090201970,10000104445,3090201970,-8090200000,-8090200000,3090201970], #[10000104445,-3090162763,-8090200000,8090269178,3090201970,-10000000000,3090201970,8090269178,-8090200000,-3090162763], #[10000104445,-8090200000,3090201970,3090201970,-8090200000,10000104445,-8090200000,3090201970,3090201970,-8090200000], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private lemma del1d_10_ok : checkBracket1D 10 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi = true := by decide

private def del1d_11_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000], #[100000,84125,41542,-14231,-65486,-95949,-95949,-65486,-14231,41542,84125], #[100000,41542,-65486,-95949,-14231,84125,84125,-14231,-95949,-65486,41542], #[100000,-14231,-95949,41542,84125,-65486,-65486,84125,41542,-95949,-14231], #[100000,-65486,-14231,84125,-95949,41542,41542,-95949,84125,-14231,-65486], #[100000,-95949,84125,-65486,41542,-14231,-14231,41542,-65486,84125,-95949]]
private def del1d_11_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0], #[0,54064,90963,98982,75575,28173,-28173,-75575,-98982,-90963,-54064], #[0,90963,75575,-28173,-98982,-54064,54064,98982,28173,-75575,-90963], #[0,98982,-28173,-90963,54064,75575,-75575,-54064,90963,28173,-98982], #[0,75575,-98982,54064,28173,-90963,90963,-28173,-54064,98982,-75575], #[0,28173,-54064,75575,-90963,98982,-98982,90963,-75575,54064,-28173]]
private def del1d_11_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[9999928530,8412490689,4154070105,-1423212759,-6548633384,-9594948137,-9594948137,-6548633384,-1423212759,4154070105,8412490689], #[9999928530,4154070105,-6548633384,-9594948137,-1423212759,8412490689,8412490689,-1423212759,-9594948137,-6548633384,4154070105], #[9999928530,-1423212759,-9594948137,4154070105,8412490689,-6548633384,-6548633384,8412490689,4154070105,-9594948137,-1423212759], #[9999928530,-6548633384,-1423212759,8412490689,-9594948137,4154070105,4154070105,-9594948137,8412490689,-1423212759,-6548633384], #[9999928530,-9594948137,8412490689,-6548633384,4154070105,-1423212759,-1423212759,4154070105,-6548633384,8412490689,-9594948137]]
private def del1d_11_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000005133,8412544382,4154200000,-1423100000,-6548529605,-9594854697,-9594854697,-6548529605,-1423100000,4154200000,8412544382], #[10000005133,4154200000,-6548529605,-9594854697,-1423100000,8412544382,8412544382,-1423100000,-9594854697,-6548529605,4154200000], #[10000005133,-1423100000,-9594854697,4154200000,8412544382,-6548529605,-6548529605,8412544382,4154200000,-9594854697,-1423100000], #[10000005133,-6548529605,-1423100000,8412544382,-9594854697,4154200000,4154200000,-9594854697,8412544382,-1423100000,-6548529605], #[10000005133,-9594854697,8412544382,-6548529605,4154200000,-1423100000,-1423100000,4154200000,-6548529605,8412544382,-9594854697]]
private lemma del1d_11_ok : checkBracket1D 11 del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi = true := by decide

private def del1d_12_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000], #[100000,86603,50000,0,-50000,-86603,-100000,-86603,-50000,0,50000,86603], #[100000,50000,-50000,-100000,-50000,50000,100000,50000,-50000,-100000,-50000,50000], #[100000,0,-100000,0,100000,0,-100000,0,100000,0,-100000,0], #[100000,-50000,-50000,100000,-50000,-50000,100000,-50000,-50000,100000,-50000,-50000], #[100000,-86603,50000,0,-50000,86603,-100000,86603,-50000,0,50000,-86603], #[100000,-100000,100000,-100000,100000,-100000,100000,-100000,100000,-100000,100000,-100000]]
private def del1d_12_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0], #[0,50000,86603,100000,86603,50000,0,-50000,-86603,-100000,-86603,-50000], #[0,86603,86603,0,-86603,-86603,0,86603,86603,0,-86603,-86603], #[0,100000,0,-100000,0,100000,0,-100000,0,100000,0,-100000], #[0,86603,-86603,0,86603,-86603,0,86603,-86603,0,86603,-86603], #[0,50000,-86603,100000,-86603,50000,0,-50000,86603,-100000,86603,-50000], #[0,0,0,0,0,0,0,0,0,0,0,0]]
private def del1d_12_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000000000,8660300000,5000000000,0,-5000079609,-8660300000,-10000079609,-8660300000,-5000079609,0,5000000000,8660300000], #[10000000000,5000000000,-5000079609,-10000079609,-5000079609,5000000000,10000000000,5000000000,-5000079609,-10000079609,-5000079609,5000000000], #[10000000000,0,-10000000000,0,10000000000,0,-10000000000,0,10000000000,0,-10000000000,0], #[10000000000,-5000079609,-5000079609,10000000000,-5000079609,-5000079609,10000000000,-5000079609,-5000079609,10000000000,-5000079609,-5000079609], #[10000000000,-8660300000,5000000000,0,-5000079609,8660300000,-10000079609,8660300000,-5000079609,0,5000000000,-8660300000], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private def del1d_12_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000079609,8660300000,5000079609,0,-5000000000,-8660300000,-10000000000,-8660300000,-5000000000,0,5000079609,8660300000], #[10000079609,5000079609,-5000000000,-10000000000,-5000000000,5000079609,10000079609,5000079609,-5000000000,-10000000000,-5000000000,5000079609], #[10000000000,0,-10000000000,0,10000000000,0,-10000000000,0,10000000000,0,-10000000000,0], #[10000079609,-5000000000,-5000000000,10000079609,-5000000000,-5000000000,10000079609,-5000000000,-5000000000,10000079609,-5000000000,-5000000000], #[10000079609,-8660300000,5000079609,0,-5000000000,8660300000,-10000000000,8660300000,-5000000000,0,5000079609,-8660300000], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private lemma del1d_12_ok : checkBracket1D 12 del1d_12_c del1d_12_s del1d_12_lo del1d_12_hi = true := by decide

private def del1d_13_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000], #[100000,88546,56806,12054,-35460,-74851,-97094,-97094,-74851,-35460,12054,56806,88546], #[100000,56806,-35460,-97094,-74851,12054,88546,88546,12054,-74851,-97094,-35460,56806], #[100000,12054,-97094,-35460,88546,56806,-74851,-74851,56806,88546,-35460,-97094,12054], #[100000,-35460,-74851,88546,12054,-97094,56806,56806,-97094,12054,88546,-74851,-35460], #[100000,-74851,12054,56806,-97094,88546,-35460,-35460,88546,-97094,56806,12054,-74851], #[100000,-97094,88546,-74851,56806,-35460,12054,12054,-35460,56806,-74851,88546,-97094]]
private def del1d_13_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0], #[0,46472,82298,99271,93502,66312,23932,-23932,-66312,-93502,-99271,-82298,-46472], #[0,82298,93502,23932,-66312,-99271,-46472,46472,99271,66312,-23932,-93502,-82298], #[0,99271,23932,-93502,-46472,82298,66312,-66312,-82298,46472,93502,-23932,-99271], #[0,93502,-66312,-46472,99271,-23932,-82298,82298,23932,-99271,46472,66312,-93502], #[0,66312,-99271,82298,-23932,-46472,93502,-93502,46472,23932,-82298,99271,-66312], #[0,23932,-46472,66312,-82298,93502,-99271,99271,-93502,82298,-66312,46472,-23932]]
private def del1d_13_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[9999882440,8854496732,5680600000,1205263376,-3546124648,-7485212404,-9709471882,-9709471882,-7485212404,-3546124648,1205263376,5680600000,8854496732], #[9999882440,5680600000,-3546124648,-9709471882,-7485212404,1205263376,8854496732,8854496732,1205263376,-7485212404,-9709471882,-3546124648,5680600000], #[9999882440,1205263376,-9709471882,-3546124648,8854496732,5680600000,-7485212404,-7485212404,5680600000,8854496732,-3546124648,-9709471882,1205263376], #[9999882440,-3546124648,-7485212404,8854496732,1205263376,-9709471882,5680600000,5680600000,-9709471882,1205263376,8854496732,-7485212404,-3546124648], #[9999882440,-7485212404,1205263376,5680600000,-9709471882,8854496732,-3546124648,-3546124648,8854496732,-9709471882,5680600000,1205263376,-7485212404], #[9999882440,-9709471882,8854496732,-7485212404,5680600000,-3546124648,1205263376,1205263376,-3546124648,5680600000,-7485212404,8854496732,-9709471882]]
private def del1d_13_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000040900,8854602202,5680747332,1205400000,-3545966028,-7485065234,-9709330882,-9709330882,-7485065234,-3545966028,1205400000,5680747332,8854602202], #[10000040900,5680747332,-3545966028,-9709330882,-7485065234,1205400000,8854602202,8854602202,1205400000,-7485065234,-9709330882,-3545966028,5680747332], #[10000040900,1205400000,-9709330882,-3545966028,8854602202,5680747332,-7485065234,-7485065234,5680747332,8854602202,-3545966028,-9709330882,1205400000], #[10000040900,-3545966028,-7485065234,8854602202,1205400000,-9709330882,5680747332,5680747332,-9709330882,1205400000,8854602202,-7485065234,-3545966028], #[10000040900,-7485065234,1205400000,5680747332,-9709330882,8854602202,-3545966028,-3545966028,8854602202,-9709330882,5680747332,1205400000,-7485065234], #[10000040900,-9709330882,8854602202,-7485065234,5680747332,-3545966028,1205400000,1205400000,-3545966028,5680747332,-7485065234,8854602202,-9709330882]]
private lemma del1d_13_ok : checkBracket1D 13 del1d_13_c del1d_13_s del1d_13_lo del1d_13_hi = true := by decide

private def del1d_14_c : Array (Array ℤ) := #[#[100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000], #[100000,90097,62349,22252,-22252,-62349,-90097,-100000,-90097,-62349,-22252,22252,62349,90097], #[100000,62349,-22252,-90097,-90097,-22252,62349,100000,62349,-22252,-90097,-90097,-22252,62349], #[100000,22252,-90097,-62349,62349,90097,-22252,-100000,-22252,90097,62349,-62349,-90097,22252], #[100000,-22252,-90097,62349,62349,-90097,-22252,100000,-22252,-90097,62349,62349,-90097,-22252], #[100000,-62349,-22252,90097,-90097,22252,62349,-100000,62349,22252,-90097,90097,-22252,-62349], #[100000,-90097,62349,-22252,-22252,62349,-90097,100000,-90097,62349,-22252,-22252,62349,-90097], #[100000,-100000,100000,-100000,100000,-100000,100000,-100000,100000,-100000,100000,-100000,100000,-100000]]
private def del1d_14_s : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0], #[0,43388,78183,97493,97493,78183,43388,0,-43388,-78183,-97493,-97493,-78183,-43388], #[0,78183,97493,43388,-43388,-97493,-78183,0,78183,97493,43388,-43388,-97493,-78183], #[0,97493,43388,-78183,-78183,43388,97493,0,-97493,-43388,78183,78183,-43388,-97493], #[0,97493,-43388,-78183,78183,43388,-97493,0,97493,-43388,-78183,78183,43388,-97493], #[0,78183,-97493,43388,43388,-97493,78183,0,-78183,97493,-43388,-43388,97493,-78183], #[0,43388,-78183,97493,-97493,78183,-43388,0,43388,-78183,97493,-97493,78183,-43388], #[0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def del1d_14_lo : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[9999979290,9009661857,6234864728,2225183688,-2225253849,-6234950865,-9009733545,-10000036553,-9009733545,-6234950865,-2225253849,2225183688,6234864728,9009661857], #[9999979290,6234864728,-2225253849,-9009733545,-9009733545,-2225253849,6234864728,9999979290,6234864728,-2225253849,-9009733545,-9009733545,-2225253849,6234864728], #[9999979290,2225183688,-9009733545,-6234950865,6234864728,9009661857,-2225253849,-10000036553,-2225253849,9009661857,6234864728,-6234950865,-9009733545,2225183688], #[9999979290,-2225253849,-9009733545,6234864728,6234864728,-9009733545,-2225253849,9999979290,-2225253849,-9009733545,6234864728,6234864728,-9009733545,-2225253849], #[9999979290,-6234950865,-2225253849,9009661857,-9009733545,2225183688,6234864728,-10000036553,6234864728,2225183688,-9009733545,9009661857,-2225253849,-6234950865], #[9999979290,-9009733545,6234864728,-2225253849,-2225253849,6234864728,-9009733545,9999979290,-9009733545,6234864728,-2225253849,-2225253849,6234864728,-9009733545], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private def del1d_14_hi : Array (Array ℤ) := #[#[10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000,10000000000], #[10000036553,9009733545,6234950865,2225253849,-2225183688,-6234864728,-9009661857,-9999979290,-9009661857,-6234864728,-2225183688,2225253849,6234950865,9009733545], #[10000036553,6234950865,-2225183688,-9009661857,-9009661857,-2225183688,6234950865,10000036553,6234950865,-2225183688,-9009661857,-9009661857,-2225183688,6234950865], #[10000036553,2225253849,-9009661857,-6234864728,6234950865,9009733545,-2225183688,-9999979290,-2225183688,9009733545,6234950865,-6234864728,-9009661857,2225253849], #[10000036553,-2225183688,-9009661857,6234950865,6234950865,-9009661857,-2225183688,10000036553,-2225183688,-9009661857,6234950865,6234950865,-9009661857,-2225183688], #[10000036553,-6234864728,-2225183688,9009733545,-9009661857,2225253849,6234950865,-9999979290,6234950865,2225253849,-9009661857,9009733545,-2225183688,-6234864728], #[10000036553,-9009661857,6234950865,-2225183688,-2225183688,6234950865,-9009661857,10000036553,-9009661857,6234950865,-2225183688,-2225183688,6234950865,-9009661857], #[10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000,10000000000,-10000000000]]
private lemma del1d_14_ok : checkBracket1D 14 del1d_14_c del1d_14_s del1d_14_lo del1d_14_hi = true := by decide

private def del_coeffs_5_1_2 : List (ℕ × ℕ × ℕ) := [(0,1,327),(0,3,668),(1,2,570),(1,3,607),(2,0,365),(2,1,1787),(2,2,1282),(3,0,981),(3,3,1201)]
private lemma del_ok_5_1_2 : checkDelsarteCert 5 1 2 del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi del_coeffs_5_1_2 (778805640348819299960503 : ℤ) (99776024155186400161765 : ℤ) 16 = true :=
  checkDelsarteCert_of_parts 5 1 2 del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi del_coeffs_5_1_2 (778805640348819299960503 : ℤ) (99776024155186400161765 : ℤ) 16 (by decide) del1d_7_ok del1d_6_ok (by decide)
private lemma del_idx_5_1_2 : del_coeffs_5_1_2.all (fun t => decide (t.1 < del1d_7_c.size ∧ t.2.1 < del1d_6_c.size)) = true := by decide

private def del_coeffs_5_1_3 : List (ℕ × ℕ × ℕ) := [(0,3,1000),(1,0,500),(1,3,500),(2,1,2000),(2,2,2000),(3,0,500),(3,3,500),(4,0,1000),(4,3,1000)]
private lemma del_ok_5_1_3 : checkDelsarteCert 5 1 3 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi del_coeffs_5_1_3 (900005005200000000000000 : ℤ) (99997497400000000000000 : ℤ) 20 = true :=
  checkDelsarteCert_of_parts 5 1 3 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi del_coeffs_5_1_3 (900005005200000000000000 : ℤ) (99997497400000000000000 : ℤ) 20 (by decide) del1d_8_ok del1d_6_ok (by decide)
private lemma del_idx_5_1_3 : del_coeffs_5_1_3.all (fun t => decide (t.1 < del1d_8_c.size ∧ t.2.1 < del1d_6_c.size)) = true := by decide

private def del_coeffs_5_2_2 : List (ℕ × ℕ × ℕ) := [(0,3,1008),(1,2,747),(2,1,184),(3,0,1085),(3,2,485),(3,3,1130)]
private lemma del_ok_5_2_2 : checkDelsarteCert 5 2 2 del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_5_2_2 (463902626336451766125714 : ℤ) (99979276640848532376915 : ℤ) 10 = true :=
  checkDelsarteCert_of_parts 5 2 2 del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_5_2_2 (463902626336451766125714 : ℤ) (99979276640848532376915 : ℤ) 10 (by decide) del1d_7_ok del1d_7_ok (by decide)
private lemma del_idx_5_2_2 : del_coeffs_5_2_2.all (fun t => decide (t.1 < del1d_7_c.size ∧ t.2.1 < del1d_7_c.size)) = true := by decide

private def del_coeffs_6_1_2 : List (ℕ × ℕ × ℕ) := [(0,2,487),(0,3,902),(1,0,354),(1,2,845),(1,3,359),(2,0,387),(2,1,1330),(2,3,1175),(3,0,853),(3,1,1331),(3,3,2042),(4,1,225),(4,2,277)]
private lemma del_ok_6_1_2 : checkDelsarteCert 6 1 2 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_2 (1056708545785201607100402 : ℤ) (99883255631086028317152 : ℤ) 22 = true :=
  checkDelsarteCert_of_parts 6 1 2 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_2 (1056708545785201607100402 : ℤ) (99883255631086028317152 : ℤ) 22 (by decide) del1d_8_ok del1d_7_ok (by decide)
private lemma del_idx_6_1_2 : del_coeffs_6_1_2.all (fun t => decide (t.1 < del1d_8_c.size ∧ t.2.1 < del1d_7_c.size)) = true := by decide

private def del_coeffs_6_1_3 : List (ℕ × ℕ × ℕ) := [(0,2,616),(1,2,1366),(1,3,1475),(2,0,33),(2,1,2729),(2,3,423),(3,0,20),(3,1,1116),(3,3,1794),(4,0,1010),(4,2,1707),(4,3,348)]
private lemma del_ok_6_1_3 : checkDelsarteCert 6 1 3 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_3 (1263713800473997207740366 : ℤ) (99899477963898346465527 : ℤ) 26 = true :=
  checkDelsarteCert_of_parts 6 1 3 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_3 (1263713800473997207740366 : ℤ) (99899477963898346465527 : ℤ) 26 (by decide) del1d_9_ok del1d_7_ok (by decide)
private lemma del_idx_6_1_3 : del_coeffs_6_1_3.all (fun t => decide (t.1 < del1d_9_c.size ∧ t.2.1 < del1d_7_c.size)) = true := by decide

private def del_coeffs_6_1_4 : List (ℕ × ℕ × ℕ) := [(0,2,133),(1,0,743),(1,2,1646),(1,3,2160),(2,0,437),(2,1,1030),(2,2,354),(2,3,445),(3,0,952),(3,1,1895),(3,3,1702),(4,1,309),(4,3,1957),(5,0,558),(5,1,1075),(5,2,472),(5,3,169)]
private lemma del_ok_6_1_4 : checkDelsarteCert 6 1 4 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_4 (1603719114626306812421330 : ℤ) (99889216781621031012550 : ℤ) 34 = true :=
  checkDelsarteCert_of_parts 6 1 4 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_4 (1603719114626306812421330 : ℤ) (99889216781621031012550 : ℤ) 34 (by decide) del1d_10_ok del1d_7_ok (by decide)
private lemma del_idx_6_1_4 : del_coeffs_6_1_4.all (fun t => decide (t.1 < del1d_10_c.size ∧ t.2.1 < del1d_7_c.size)) = true := by decide

private def del_coeffs_6_1_5 : List (ℕ × ℕ × ℕ) := [(0,1,239),(1,0,492),(1,2,1553),(1,3,1833),(2,1,755),(2,2,1264),(2,3,573),(3,0,1164),(3,1,1981),(3,3,517),(4,0,57),(4,1,194),(4,3,2645),(5,0,491),(5,1,1540),(5,2,947),(5,3,317)]
private lemma del_ok_6_1_5 : checkDelsarteCert 6 1 5 del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_5 (1656206086141979099245331 : ℤ) (99855075811014626423262 : ℤ) 34 = true :=
  checkDelsarteCert_of_parts 6 1 5 del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_5 (1656206086141979099245331 : ℤ) (99855075811014626423262 : ℤ) 34 (by decide) del1d_11_ok del1d_7_ok (by decide)
private lemma del_idx_6_1_5 : del_coeffs_6_1_5.all (fun t => decide (t.1 < del1d_11_c.size ∧ t.2.1 < del1d_7_c.size)) = true := by decide

private def del_coeffs_6_2_2 : List (ℕ × ℕ × ℕ) := [(0,2,86),(0,3,2000),(2,4,414),(3,0,2000),(3,3,2000),(4,2,500)]
private lemma del_ok_6_2_2 : checkDelsarteCert 6 2 2 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_6_2_2 (700007283376577291528000 : ℤ) (99996358303422708472000 : ℤ) 16 = true :=
  checkDelsarteCert_of_parts 6 2 2 del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_6_2_2 (700007283376577291528000 : ℤ) (99996358303422708472000 : ℤ) 16 (by decide) del1d_8_ok del1d_8_ok (by decide)
private lemma del_idx_6_2_2 : del_coeffs_6_2_2.all (fun t => decide (t.1 < del1d_8_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_1_2 : List (ℕ × ℕ × ℕ) := [(0,1,4624),(0,3,9559),(1,2,9345),(1,3,13594),(1,4,2797),(2,0,10216),(2,1,8937),(2,4,6582),(3,0,5505),(3,1,7664),(3,2,13402),(3,3,14428),(3,4,7367),(4,1,16072),(4,2,487),(4,4,9177)]
private lemma del_ok_7_1_2 : checkDelsarteCert 7 1 2 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_2 (13975768138278232949671710 : ℤ) (999832754768712462933292 : ℤ) 28 = true :=
  checkDelsarteCert_of_parts 7 1 2 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_2 (13975768138278232949671710 : ℤ) (999832754768712462933292 : ℤ) 28 (by decide) del1d_9_ok del1d_8_ok (by decide)
private lemma del_idx_7_1_2 : del_coeffs_7_1_2.all (fun t => decide (t.1 < del1d_9_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_1_3 : List (ℕ × ℕ × ℕ) := [(0,3,1172),(0,4,172),(2,0,212),(2,1,1448),(2,4,1236),(3,0,1236),(3,3,1448),(3,4,212),(5,0,172),(5,1,1172),(5,4,1000)]
private lemma del_ok_7_1_3 : checkDelsarteCert 7 1 3 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_3 (948010820082737721374240 : ℤ) (99782249975520000000000 : ℤ) 20 = true :=
  checkDelsarteCert_of_parts 7 1 3 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_3 (948010820082737721374240 : ℤ) (99782249975520000000000 : ℤ) 20 (by decide) del1d_10_ok del1d_8_ok (by decide)
private lemma del_idx_7_1_3 : del_coeffs_7_1_3.all (fun t => decide (t.1 < del1d_10_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_1_4 : List (ℕ × ℕ × ℕ) := [(0,1,285),(0,2,198),(0,3,1096),(1,2,42),(1,3,594),(1,4,398),(2,0,537),(2,1,2493),(2,2,1153),(2,3,314),(2,4,1359),(3,0,863),(3,3,1131),(3,4,622),(4,0,1179),(4,1,566),(4,2,1087),(4,3,1682),(4,4,35),(5,1,1474),(5,4,1164)]
private lemma del_ok_7_1_4 : checkDelsarteCert 7 1 4 del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_4 (1827209628752247247608844 : ℤ) (99724822943020467619184 : ℤ) 40 = true :=
  checkDelsarteCert_of_parts 7 1 4 del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_4 (1827209628752247247608844 : ℤ) (99724822943020467619184 : ℤ) 40 (by decide) del1d_11_ok del1d_8_ok (by decide)
private lemma del_idx_7_1_4 : del_coeffs_7_1_4.all (fun t => decide (t.1 < del1d_11_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_1_5 : List (ℕ × ℕ × ℕ) := [(0,3,2000),(1,3,1000),(2,0,259),(2,1,3000),(2,2,2000),(2,4,1741),(3,0,1000),(3,4,1000),(4,0,1741),(4,2,2000),(4,3,3000),(4,4,259),(5,1,1000),(6,1,2000),(6,4,1000)]
private lemma del_ok_7_1_5 : checkDelsarteCert 7 1 5 del1d_12_c del1d_12_s del1d_12_lo del1d_12_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_5 (2300023662537982100624000 : ℤ) (99964282285380000000000 : ℤ) 48 = true :=
  checkDelsarteCert_of_parts 7 1 5 del1d_12_c del1d_12_s del1d_12_lo del1d_12_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_5 (2300023662537982100624000 : ℤ) (99964282285380000000000 : ℤ) 48 (by decide) del1d_12_ok del1d_8_ok (by decide)
private lemma del_idx_7_1_5 : del_coeffs_7_1_5.all (fun t => decide (t.1 < del1d_12_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_1_6 : List (ℕ × ℕ × ℕ) := [(0,1,124),(0,2,67),(0,3,403),(1,0,234),(1,1,1),(1,2,181),(1,3,599),(1,4,154),(2,0,155),(2,1,697),(2,2,471),(2,3,301),(2,4,382),(3,0,341),(3,1,480),(3,3,129),(3,4,327),(4,0,352),(4,1,112),(4,2,284),(4,3,792),(4,4,318),(5,0,296),(5,1,479),(5,2,364),(5,3,248),(5,4,52),(6,0,30),(6,1,748),(6,2,128),(6,3,109),(6,4,641)]
private lemma del_ok_7_1_6 : checkDelsarteCert 7 1 6 del1d_13_c del1d_13_s del1d_13_lo del1d_13_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_6 (999908600875722385571000 : ℤ) (41512058654793267341968 : ℤ) 50 = true :=
  checkDelsarteCert_of_parts 7 1 6 del1d_13_c del1d_13_s del1d_13_lo del1d_13_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_6 (999908600875722385571000 : ℤ) (41512058654793267341968 : ℤ) 50 (by decide) del1d_13_ok del1d_8_ok (by decide)
private lemma del_idx_7_1_6 : del_coeffs_7_1_6.all (fun t => decide (t.1 < del1d_13_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_1_7 : List (ℕ × ℕ × ℕ) := [(0,1,56),(0,2,1),(0,3,434),(0,4,1),(1,0,301),(1,2,125),(1,3,578),(1,4,126),(2,0,12),(2,1,655),(2,2,458),(2,3,218),(2,4,407),(3,0,303),(3,1,662),(3,3,20),(3,4,417),(4,0,420),(4,1,18),(4,3,660),(4,4,306),(5,0,406),(5,1,215),(5,2,455),(5,3,651),(5,4,13),(6,0,123),(6,1,580),(6,2,126),(6,4,300),(7,0,2),(7,1,435),(7,2,3),(7,3,56),(7,4,457)]
private lemma del_ok_7_1_7 : checkDelsarteCert 7 1 7 del1d_14_c del1d_14_s del1d_14_lo del1d_14_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_7 (1000007895903276692468082 : ℤ) (44799940705627244215330 : ℤ) 46 = true :=
  checkDelsarteCert_of_parts 7 1 7 del1d_14_c del1d_14_s del1d_14_lo del1d_14_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_7 (1000007895903276692468082 : ℤ) (44799940705627244215330 : ℤ) 46 (by decide) del1d_14_ok del1d_8_ok (by decide)
private lemma del_idx_7_1_7 : del_coeffs_7_1_7.all (fun t => decide (t.1 < del1d_14_c.size ∧ t.2.1 < del1d_8_c.size)) = true := by decide

private def del_coeffs_7_2_2 : List (ℕ × ℕ × ℕ) := [(0,3,2000),(3,0,2000),(3,3,4000)]
private lemma del_ok_7_2_2 : checkDelsarteCert 7 2 2 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del_coeffs_7_2_2 (800009553105350371524000 : ℤ) (99996815614649628476000 : ℤ) 18 = true :=
  checkDelsarteCert_of_parts 7 2 2 del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del_coeffs_7_2_2 (800009553105350371524000 : ℤ) (99996815614649628476000 : ℤ) 18 (by decide) del1d_9_ok del1d_9_ok (by decide)
private lemma del_idx_7_2_2 : del_coeffs_7_2_2.all (fun t => decide (t.1 < del1d_9_c.size ∧ t.2.1 < del1d_9_c.size)) = true := by decide

private def del_coeffs_7_2_3 : List (ℕ × ℕ × ℕ) := [(0,3,1774),(1,4,128),(2,4,165),(3,0,1620),(3,1,167),(3,2,123),(3,3,2548),(4,2,113),(4,3,632),(4,4,505),(5,0,104),(5,1,436)]
private lemma del_ok_7_2_3 : checkDelsarteCert 7 2 3 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del_coeffs_7_2_3 (831511514810066972343905 : ℤ) (99954964419731426133928 : ℤ) 18 = true :=
  checkDelsarteCert_of_parts 7 2 3 del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del_coeffs_7_2_3 (831511514810066972343905 : ℤ) (99954964419731426133928 : ℤ) 18 (by decide) del1d_10_ok del1d_9_ok (by decide)
private lemma del_idx_7_2_3 : del_coeffs_7_2_3.all (fun t => decide (t.1 < del1d_10_c.size ∧ t.2.1 < del1d_9_c.size)) = true := by decide

private lemma delsarteMicro_bound (m d1 d2 : ℕ) (hm_lo : 5 ≤ m) (hm_hi : m ≤ 7)
    (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2) (hCC : CrossAndChordEngines)
    (G : SG (Fin ((m + d1) + (m + d2)) ⊕ Fin ((m + d1) + (m + d2))))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h1a : ∀ i : Fin (m + d1), G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (h2a : ∀ i : Fin (m + d2), G.Adj (inl ⟨(m + d1) + i.val, by omega⟩) (inr ⟨(m + d1) + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d2), G.Adj (inr ⟨(m + d1) + i.val, by omega⟩)
      (inl ⟨(m + d1) + (i.val + 1) % (m + d2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d2); omega⟩))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ G)) :
    (univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (inl p.1) (inr p.2)).card ≤ delsarteMicro m d1 d2 := by
  have htriv : (univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (inl p.1) (inr p.2)).card ≤ 2 * (m + d2) * (m + d1) := by
    let A := univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      p.1.val < m + d1 ∧ m + d1 ≤ p.2.val
    let B' := univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      m + d1 ≤ p.1.val ∧ p.2.val < m + d1
    have hsub : (univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
        ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
          G.Adj (inl p.1) (inr p.2)) ⊆ A ∪ B' := by
      intro p hp; simp only [A, B', mem_union, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.1
    have hA : A.card ≤ (m + d1) * (m + d2) := by
      calc A.card ≤ (univ.image fun q : Fin (m + d1) × Fin (m + d2) =>
            ((⟨q.1.val, by omega⟩ : Fin ((m + d1) + (m + d2))), (⟨(m + d1) + q.2.val, by omega⟩ : Fin ((m + d1) + (m + d2))))).card := by
            refine card_le_card fun p hp => ?_; simp only [A, mem_filter, mem_univ, true_and] at hp
            exact mem_image.mpr ⟨(⟨p.1.val, hp.1⟩, ⟨p.2.val - (m + d1), by have := p.2.isLt; omega⟩), mem_univ _,
              Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
        _ ≤ (m + d1) * (m + d2) := card_image_le.trans (by simp)
    have hB' : B'.card ≤ (m + d2) * (m + d1) := by
      calc B'.card ≤ (univ.image fun q : Fin (m + d2) × Fin (m + d1) =>
            ((⟨(m + d1) + q.1.val, by omega⟩ : Fin ((m + d1) + (m + d2))), (⟨q.2.val, by omega⟩ : Fin ((m + d1) + (m + d2))))).card := by
            refine card_le_card fun p hp => ?_; simp only [B', mem_filter, mem_univ, true_and] at hp
            exact mem_image.mpr ⟨(⟨p.1.val - (m + d1), by have := p.1.isLt; omega⟩, ⟨p.2.val, hp.2⟩), mem_univ _,
              Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)⟩
        _ ≤ (m + d2) * (m + d1) := card_image_le.trans (by simp)
    have h1 := le_trans (card_le_card hsub) (card_union_le A B')
    have hmul : (m + d1) * (m + d2) + (m + d2) * (m + d1) = 2 * (m + d2) * (m + d1) := by ring
    omega
  unfold delsarteMicro
  have hm_c : m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hm_c with rfl | rfl | rfl
  ·
    by_cases hC0 : d1 = 1 ∧ d2 = 2
    · rcases hC0 with ⟨rfl, rfl⟩
      exact delsarte_of_cert 5 1 2 (by omega) (by omega) (by omega) del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi del_coeffs_5_1_2 (778805640348819299960503 : ℤ) (99776024155186400161765 : ℤ) 16 del_idx_5_1_2 del_ok_5_1_2 hCC G hG h1a h1b h2a h2b hmid
    ·
        by_cases hC1 : d1 = 1 ∧ d2 = 3
        · rcases hC1 with ⟨rfl, rfl⟩
          exact delsarte_of_cert 5 1 3 (by omega) (by omega) (by omega) del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_6_c del1d_6_s del1d_6_lo del1d_6_hi del_coeffs_5_1_3 (900005005200000000000000 : ℤ) (99997497400000000000000 : ℤ) 20 del_idx_5_1_3 del_ok_5_1_3 hCC G hG h1a h1b h2a h2b hmid
        ·
            by_cases hC2 : d1 = 2 ∧ d2 = 2
            · rcases hC2 with ⟨rfl, rfl⟩
              exact delsarte_of_cert 5 2 2 (by omega) (by omega) (by omega) del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_5_2_2 (463902626336451766125714 : ℤ) (99979276640848532376915 : ℤ) 10 del_idx_5_2_2 del_ok_5_2_2 hCC G hG h1a h1b h2a h2b hmid
            ·
                split <;> first | (exfalso; omega) | exact htriv
  ·
    by_cases hC0 : d1 = 1 ∧ d2 = 2
    · rcases hC0 with ⟨rfl, rfl⟩
      exact delsarte_of_cert 6 1 2 (by omega) (by omega) (by omega) del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_2 (1056708545785201607100402 : ℤ) (99883255631086028317152 : ℤ) 22 del_idx_6_1_2 del_ok_6_1_2 hCC G hG h1a h1b h2a h2b hmid
    ·
        by_cases hC1 : d1 = 1 ∧ d2 = 3
        · rcases hC1 with ⟨rfl, rfl⟩
          exact delsarte_of_cert 6 1 3 (by omega) (by omega) (by omega) del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_3 (1263713800473997207740366 : ℤ) (99899477963898346465527 : ℤ) 26 del_idx_6_1_3 del_ok_6_1_3 hCC G hG h1a h1b h2a h2b hmid
        ·
            by_cases hC2 : d1 = 1 ∧ d2 = 4
            · rcases hC2 with ⟨rfl, rfl⟩
              exact delsarte_of_cert 6 1 4 (by omega) (by omega) (by omega) del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_4 (1603719114626306812421330 : ℤ) (99889216781621031012550 : ℤ) 34 del_idx_6_1_4 del_ok_6_1_4 hCC G hG h1a h1b h2a h2b hmid
            ·
                by_cases hC3 : d1 = 1 ∧ d2 = 5
                · rcases hC3 with ⟨rfl, rfl⟩
                  exact delsarte_of_cert 6 1 5 (by omega) (by omega) (by omega) del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi del1d_7_c del1d_7_s del1d_7_lo del1d_7_hi del_coeffs_6_1_5 (1656206086141979099245331 : ℤ) (99855075811014626423262 : ℤ) 34 del_idx_6_1_5 del_ok_6_1_5 hCC G hG h1a h1b h2a h2b hmid
                ·
                    by_cases hC4 : d1 = 2 ∧ d2 = 2
                    · rcases hC4 with ⟨rfl, rfl⟩
                      exact delsarte_of_cert 6 2 2 (by omega) (by omega) (by omega) del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_6_2_2 (700007283376577291528000 : ℤ) (99996358303422708472000 : ℤ) 16 del_idx_6_2_2 del_ok_6_2_2 hCC G hG h1a h1b h2a h2b hmid
                    ·
                        split <;> first | (exfalso; omega) | exact htriv
  ·
    by_cases hC0 : d1 = 1 ∧ d2 = 2
    · rcases hC0 with ⟨rfl, rfl⟩
      exact delsarte_of_cert 7 1 2 (by omega) (by omega) (by omega) del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_2 (13975768138278232949671710 : ℤ) (999832754768712462933292 : ℤ) 28 del_idx_7_1_2 del_ok_7_1_2 hCC G hG h1a h1b h2a h2b hmid
    ·
        by_cases hC1 : d1 = 1 ∧ d2 = 3
        · rcases hC1 with ⟨rfl, rfl⟩
          exact delsarte_of_cert 7 1 3 (by omega) (by omega) (by omega) del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_3 (948010820082737721374240 : ℤ) (99782249975520000000000 : ℤ) 20 del_idx_7_1_3 del_ok_7_1_3 hCC G hG h1a h1b h2a h2b hmid
        ·
            by_cases hC2 : d1 = 1 ∧ d2 = 4
            · rcases hC2 with ⟨rfl, rfl⟩
              exact delsarte_of_cert 7 1 4 (by omega) (by omega) (by omega) del1d_11_c del1d_11_s del1d_11_lo del1d_11_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_4 (1827209628752247247608844 : ℤ) (99724822943020467619184 : ℤ) 40 del_idx_7_1_4 del_ok_7_1_4 hCC G hG h1a h1b h2a h2b hmid
            ·
                by_cases hC3 : d1 = 1 ∧ d2 = 5
                · rcases hC3 with ⟨rfl, rfl⟩
                  exact delsarte_of_cert 7 1 5 (by omega) (by omega) (by omega) del1d_12_c del1d_12_s del1d_12_lo del1d_12_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_5 (2300023662537982100624000 : ℤ) (99964282285380000000000 : ℤ) 48 del_idx_7_1_5 del_ok_7_1_5 hCC G hG h1a h1b h2a h2b hmid
                ·
                    by_cases hC4 : d1 = 1 ∧ d2 = 6
                    · rcases hC4 with ⟨rfl, rfl⟩
                      exact delsarte_of_cert 7 1 6 (by omega) (by omega) (by omega) del1d_13_c del1d_13_s del1d_13_lo del1d_13_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_6 (999908600875722385571000 : ℤ) (41512058654793267341968 : ℤ) 50 del_idx_7_1_6 del_ok_7_1_6 hCC G hG h1a h1b h2a h2b hmid
                    ·
                        by_cases hC5 : d1 = 1 ∧ d2 = 7
                        · rcases hC5 with ⟨rfl, rfl⟩
                          exact delsarte_of_cert 7 1 7 (by omega) (by omega) (by omega) del1d_14_c del1d_14_s del1d_14_lo del1d_14_hi del1d_8_c del1d_8_s del1d_8_lo del1d_8_hi del_coeffs_7_1_7 (1000007895903276692468082 : ℤ) (44799940705627244215330 : ℤ) 46 del_idx_7_1_7 del_ok_7_1_7 hCC G hG h1a h1b h2a h2b hmid
                        ·
                            by_cases hC6 : d1 = 2 ∧ d2 = 2
                            · rcases hC6 with ⟨rfl, rfl⟩
                              exact delsarte_of_cert 7 2 2 (by omega) (by omega) (by omega) del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del_coeffs_7_2_2 (800009553105350371524000 : ℤ) (99996815614649628476000 : ℤ) 18 del_idx_7_2_2 del_ok_7_2_2 hCC G hG h1a h1b h2a h2b hmid
                            ·
                                by_cases hC7 : d1 = 2 ∧ d2 = 3
                                · rcases hC7 with ⟨rfl, rfl⟩
                                  exact delsarte_of_cert 7 2 3 (by omega) (by omega) (by omega) del1d_10_c del1d_10_s del1d_10_lo del1d_10_hi del1d_9_c del1d_9_s del1d_9_lo del1d_9_hi del_coeffs_7_2_3 (831511514810066972343905 : ℤ) (99954964419731426133928 : ℤ) 18 del_idx_7_2_3 del_ok_7_2_3 hCC G hG h1a h1b h2a h2b hmid
                                ·
                                    split <;> first | (exfalso; omega) | exact htriv


/-! ### Part 7: `e12_le_e12Micro`, `eC12_sum_le_38`, and `build_R1` / `build_R2` / `build_R3` / `setup_micro` -/

private lemma e12_le_e12Micro {a b m d1 d2 : ℕ}
    (hm_lo : 5 ≤ m) (hm_hi : m ≤ 7) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines) (hTM : TradeoffsAndTwoCycleMicro)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet)
    (hnoMid1 : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B.induce {z | inC C1 z ∨ inC C2 z}))
    (W1 W2 : ℕ)
    (hW1 : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, inC C2 v → (attS C1 v).card ≤ W1)
    (hW2_eq : letI : NeZero (m + d2) := ⟨by omega⟩; d1 = d2 → ∀ v, inC C1 v → (attS C2 v).card ≤ W2) :
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ e12Micro m d1 d2 W1 W2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  let fL : Fin (L1 + L2) → Fin a := fun i =>
    if h : i.val < L1 then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - L1, by have := i.isLt; omega⟩
  let fR : Fin (L1 + L2) → Fin b := fun j =>
    if h : j.val < L1 then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - L1, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL (hij ▸ mem_image_of_mem C1.x (mem_univ _)))
    · rw [dif_neg hi, dif_pos hj] at hij
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL (hij.symm ▸ mem_image_of_mem C1.x (mem_univ _)))
    · rw [dif_neg hi, dif_neg hj] at hij; have := Fin.mk.inj (C2.hx hij); exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR (hij ▸ mem_image_of_mem C1.y (mem_univ _)))
    · rw [dif_neg hi, dif_pos hj] at hij
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR (hij.symm ▸ mem_image_of_mem C1.y (mem_univ _)))
    · rw [dif_neg hi, dif_neg hj] at hij; have := Fin.mk.inj (C2.hy hij); exact Fin.ext (by omega)
  let G := pbB B fL fR hfL hfR
  have hG_bip := pbB_b B hBp fL fR hfL hfR
  have hG_copy : G ⊑ B.induce {z | inC C1 z ∨ inC C2 z} := by
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by dsimp only [fL]; split_ifs with hi; exact Or.inl (mem_image_of_mem C1.x (mem_univ _)); exact Or.inr (mem_image_of_mem C2.x (mem_univ _))⟩
      | inr j => ⟨inr (fR j), by dsimp only [fR]; split_ifs with hj; exact Or.inl (mem_image_of_mem C1.y (mem_univ _)); exact Or.inr (mem_image_of_mem C2.y (mem_univ _))⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg inl (hfL (inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg inr (hfR (inr.inj (congrArg Subtype.val huv)))
  have hG_noMid : ∀ k : ℕ, m ≤ k → k < L1 → ¬ (cG (2 * k) ⊑ G) := fun k hk1 hk2 h => hnoMid1 k hk1 hk2 (h.trans hG_copy)
  have hC1_xy : ∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i
  have hC1_yx : ∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
    rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C1.hyx i
  have hC2_xy : ∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
    have heq : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp; omega)
    rw [heq]; exact C2.hxy i
  have hC2_yx : ∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩)
      (inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
    have h1 : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp; omega)
    have h2 : (⟨L1 + (i.val + 1) % L2 - L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩ : Fin L2) =
        ⟨(i.val + 1) % L2, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact C2.hyx i
  have hcard_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧ G.Adj (inl p.1) (inr p.2)).card := by
    symm; refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.2⟩
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; dsimp only [fL, fR]; rw [dif_pos h1, dif_neg (by omega)]; exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
      · right; dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos h2]; exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    · intro p1 _ p2 _ h; exact Prod.ext (hfL (congrArg Prod.fst h)) (hfR (congrArg Prod.snd h))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by omega⟩, ⟨L1 + j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, Or.inl ⟨i.isLt, by show L1 ≤ L1 + j.val; omega⟩, ?_⟩, ?_⟩
        · show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by omega⟩ : Fin L2) = j := Fin.ext (by dsimp; omega)
          rw [hj', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by omega⟩ : Fin L2) = j := Fin.ext (by dsimp; omega)
          rw [hj', hi, hj]
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨L1 + i.val, by omega⟩, ⟨j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, Or.inr ⟨by show L1 ≤ L1 + i.val; omega, j.isLt⟩, ?_⟩, ?_⟩
        · show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by omega⟩ : Fin L2) = i := Fin.ext (by dsimp; omega)
          rw [hi', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by omega⟩ : Fin L2) = i := Fin.ext (by dsimp; omega)
          rw [hi', hi, hj]
  have hdeg : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      if d1 = d2 then min (2 * L2 * W1) (2 * L1 * W2) else 2 * L2 * W1 := by
    by_cases heq : d1 = d2
    · rw [if_pos heq]; refine le_min (e12_le_deg C1 C2 W1 hW1) ?_
      have h2 := e12_le_deg C2 C1 W2 (hW2_eq heq)
      have heq_f : (univ.filter fun p : Fin a × Fin b =>
          ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)) =
          (univ.filter fun p : Fin a × Fin b =>
          ((p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet) ∨ (p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet)) ∧ B.Adj (inl p.1) (inr p.2)) := by
        ext p; simp only [mem_filter, mem_univ, true_and]; tauto
      rw [heq_f]; exact h2
    · rw [if_neg heq]; exact e12_le_deg C1 C2 W1 hW1
  have hcb := hCB.2.2 m d1 d2 (by omega) hd1 hd12 G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx hG_noMid
  have hdels := delsarteMicro_bound m d1 d2 hm_lo hm_hi hd1 hd12 hCC G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx hG_noMid
  have hd11 : (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
      ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧ G.Adj (inl p.1) (inr p.2)).card ≤
      (if d1 = 1 ∧ d2 = 1 then
        if m = 6 then 14 else if m = 7 then 16 else if m = 8 then 22 else if m = 9 then 32 else
          (if d1 = d2 then min (2 * L2 * W1) (2 * L1 * W2) else 2 * L2 * W1)
       else (if d1 = d2 then min (2 * L2 * W1) (2 * L1 * W2) else 2 * L2 * W1)) := by
    by_cases h11 : d1 = 1 ∧ d2 = 1
    · rw [if_pos h11]; rcases h11 with ⟨rfl, rfl⟩
      by_cases hm6 : m = 6
      · subst hm6; rw [if_pos rfl]
        exact hTM.2.2.2 6 (Or.inl rfl) G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx (hG_noMid 6 (by omega) (by omega))
      · rw [if_neg hm6]; by_cases hm7 : m = 7
        · subst hm7; rw [if_pos rfl]
          exact hTM.2.2.2 7 (Or.inr (Or.inl rfl)) G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx (hG_noMid 7 (by omega) (by omega))
        · rw [if_neg hm7]; by_cases hm8 : m = 8
          · subst hm8; rw [if_pos rfl]
            exact hTM.2.2.2 8 (Or.inr (Or.inr rfl)) G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx (hG_noMid 8 (by omega) (by omega))
          · rw [if_neg hm8]; by_cases hm9 : m = 9
            · subst hm9; rw [if_pos rfl]
              have hfe := hFE.2.1 9 (by omega) G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx (hG_noMid 9 (by omega) (by omega))
              dsimp only [L1, L2] at hfe ⊢
              have h64 : (if (9 + 1) % 4 = 0 then (9 + 1) * (9 + 1) else if (9 + 1) % 2 = 1 then (9 + 1 - 1) * (9 + 1 - 1) else (9 + 1 - 2) * (9 + 1 - 2)) = 64 := by decide
              rw [h64] at hfe; omega
            · rw [if_neg hm9]; rw [← hcard_eq]; exact hdeg
    · rw [if_neg h11]; rw [← hcard_eq]; exact hdeg
  unfold e12Micro; dsimp only
  rw [hcard_eq] at hdeg ⊢
  exact le_min (le_min hdeg hcb) (le_min hd11 hdels)

private lemma eC12_sum_le_38 {a b : ℕ} (hTM : TradeoffsAndTwoCycleMicro)
    {B : SG (Fin a ⊕ Fin b)} (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN10 : ¬ (cG 10 ⊑ B))
    (C1 C2 : CObj B 5 1) (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet) :
    (univ.filter fun p : Fin a × Fin b => p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
    (univ.filter fun p : Fin a × Fin b => p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card ≤ 38 := by
  let fL : Fin 12 → Fin a := fun i => if h : i.val < 6 then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - 6, by have := i.isLt; omega⟩
  let fR : Fin 12 → Fin b := fun j => if h : j.val < 6 then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - 6, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL (hij ▸ mem_image_of_mem C1.x (mem_univ _)))
    · rw [dif_neg hi, dif_pos hj] at hij
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL (hij.symm ▸ mem_image_of_mem C1.x (mem_univ _)))
    · rw [dif_neg hi, dif_neg hj] at hij; have := Fin.mk.inj (C2.hx hij); exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR (hij ▸ mem_image_of_mem C1.y (mem_univ _)))
    · rw [dif_neg hi, dif_pos hj] at hij
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR (hij.symm ▸ mem_image_of_mem C1.y (mem_univ _)))
    · rw [dif_neg hi, dif_neg hj] at hij; have := Fin.mk.inj (C2.hy hij); exact Fin.ext (by omega)
  let G := pbB B fL fR hfL hfR
  have h1a : ∀ i : Fin 6, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i
  have h1b : ∀ i : Fin 6, G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C1.hyx i
  have h2a : ∀ i : Fin 6, G.Adj (inl ⟨6 + i.val, by omega⟩) (inr ⟨6 + i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
    have heq : (⟨6 + i.val - 6, by have := i.isLt; omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
    rw [heq]; exact C2.hxy i
  have h2b : ∀ i : Fin 6, G.Adj (inr ⟨6 + i.val, by omega⟩)
      (inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
    have h1 : (⟨6 + i.val - 6, by have := i.isLt; omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
    have h2 : (⟨6 + (i.val + 1) % 6 - 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩ : Fin 6) =
        ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact C2.hyx i
  have h38 := hTM.2.2.1 G (pbB_b B hBp fL fR hfL hfR) h1a h1b h2a h2b (fun h => hN10 (h.trans (pbB_c B fL fR hfL hfR)))
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)
  let E12 := univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)
  have hd12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun p h1 h2 =>
    Finset.disjoint_left.mp hdisjL (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  have hd12_c : Disjoint (E1 ∪ E2) E12 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [E1, E2, E12, mem_union, mem_filter, mem_univ, true_and] at h1 h2
    rcases h1 with ⟨ha, hy, _⟩ | ⟨ha, hy, _⟩ <;> rcases h2.1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Finset.disjoint_left.mp hdisjR hy h2'
    · exact Finset.disjoint_left.mp hdisjL ha h1'
    · exact Finset.disjoint_left.mp hdisjL h1' ha
    · exact Finset.disjoint_left.mp hdisjR h2' hy
  have hcard : (E1 ∪ E2 ∪ E12).card = (univ.filter fun p : Fin 12 × Fin 12 => G.Adj (inl p.1) (inr p.2)).card := by
    symm; refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [E1, E2, E12, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
      by_cases h1 : p.1.val < 6 <;> by_cases h2 : p.2.val < 6
      · left; left; change B.Adj (inl (fL p.1)) (inr (fR p.2)) at hp
        dsimp only [fL, fR] at hp ⊢; rw [dif_pos h1, dif_pos h2] at hp ⊢
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
      · right; change B.Adj (inl (fL p.1)) (inr (fR p.2)) at hp
        dsimp only [fL, fR] at hp ⊢; rw [dif_pos h1, dif_neg h2] at hp ⊢
        exact ⟨Or.inl ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩, hp⟩
      · right; change B.Adj (inl (fL p.1)) (inr (fR p.2)) at hp
        dsimp only [fL, fR] at hp ⊢; rw [dif_neg h1, dif_pos h2] at hp ⊢
        exact ⟨Or.inr ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩, hp⟩
      · left; right; change B.Adj (inl (fL p.1)) (inr (fR p.2)) at hp
        dsimp only [fL, fR] at hp ⊢; rw [dif_neg h1, dif_neg h2] at hp ⊢
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    · intro p1 _ p2 _ h; exact Prod.ext (hfL (congrArg Prod.fst h)) (hfR (congrArg Prod.snd h))
    · intro q hq; simp only [E1, E2, E12, mem_union, mem_filter, mem_univ, true_and] at hq
      rcases hq with (⟨h1, h2, ha⟩ | ⟨h1, h2, ha⟩) | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ha⟩
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos j.isLt, hi, hj]; exact ha
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos j.isLt, hi, hj]
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨6 + i.val, by omega⟩, ⟨6 + j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
          have hi' : (⟨6 + i.val - 6, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
          have hj' : (⟨6 + j.val - 6, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
          rw [hi', hj', hi, hj]; exact ha
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]
          have hi' : (⟨6 + i.val - 6, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
          have hj' : (⟨6 + j.val - 6, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
          rw [hi', hj', hi, hj]
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by omega⟩, ⟨6 + j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨6 + j.val - 6, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
          rw [hj', hi, hj]; exact ha
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨6 + j.val - 6, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
          rw [hj', hi, hj]
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨6 + i.val, by omega⟩, ⟨j.val, by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨6 + i.val - 6, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
          rw [hi', hi, hj]; exact ha
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨6 + i.val - 6, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
          rw [hi', hi, hj]
  rw [card_union_of_disjoint hd12_c, card_union_of_disjoint hd12] at hcard
  change E1.card + E2.card + E12.card ≤ 38; omega

private lemma build_R1_micro {m d1 : ℕ}
    (hm_lo : 5 ≤ m) (hm_hi : m ≤ 7) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hCC : CrossAndChordEngines) (hTM : TradeoffsAndTwoCycleMicro) (hSC : SingleCycleChordKillMicro)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1)
    {R : SG (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1))}
    (f : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (3 * m - 1 - d1), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet)
    (hfRs : ∀ y : Fin (3 * m - 2 - d1), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet → ∃ x : Fin (3 * m - 1 - d1), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet → ∃ y : Fin (3 * m - 2 - d1), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) => R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∧ p.2 ∉ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R1Micro m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  have hfDC : ∀ v, ¬ inC C1 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact hx0
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact hy0
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  let w : Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1) → ℕ := fun v => (attS C1 (f v)).card
  have hne : (univ : Finset (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1))).Nonempty := ⟨inl ⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨vstar, _, hvstar_max⟩ := exists_max_image univ w hne
  let W0 := w vstar
  have hW0_le : W0 ≤ exactDmax m d1 := attS_card_le_exactDmax (by omega) hd1_lo hTM C1 (f vstar) (hfDC vstar) (hnm (f vstar))
  let eC := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  have heC_le : eC ≤ svBoundMicro m d1 W0 := eC_le_svBoundMicro_of_v (by omega) (by omega) hd1_lo hCC hSC hBp C1 (f vstar) (hfDC vstar) (hnm (f vstar))
  have hcross_eq : ∑ v, w v = (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet) ∨ (p.1 ∉ C1.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f C1.lSetᶜ C1.rSetᶜ disjoint_compl_left disjoint_compl_left
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0)) (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hbip_eq : bipEdgesIn R Finset.univ = (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) => R.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEdgesIn; simp only [mem_univ, true_and]
  have hpart := cfp B C1.lSet C1.rSet
  have hEdgeIneq : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v) := by
    rw [hbip_eq, hR_card, hcross_eq]; dsimp only [eC]; omega
  refine ⟨d1, hd1_lo, hd1_hi, W0, hW0_le, R, w, eC, hRb, hRf, fun v => hvstar_max v (mem_univ v), heC_le, hEdgeIneq, ?_, ?_, ?_, ?_⟩
  · intro hd1eq hm8 x y hxy; subst hd1eq
    exact edgeCK_of_R (by omega) hm8 hSC hBp hN2m C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC x y hxy
  · intro hd1eq hm6 delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths; subst hd1eq
    exact crossGhlm_of_R hm6 (by omega) hSC hBp hN2m C1 f (fun u v h => (hfAdj u v).mp h) hfLs hfRs delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths
  · exact forb_same_exactMaxT (by omega) hd1_lo hTM hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC
  · exact forb_opp_exactMaxT (by omega) hd1_lo hTM hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC

private lemma copy_induce_sub {V : Type*} {G : SG V} {P Q : Set V}
    (hPQ : ∀ x, x ∈ P → x ∈ Q) : G.induce P ⊑ G.induce Q := by
  refine ⟨⟨⟨fun x => ⟨x.val, hPQ x.val x.2⟩, fun h => h⟩, ?_⟩⟩
  intro x y h
  change (⟨x.val, hPQ x.val x.2⟩ : Q) = ⟨y.val, hPQ y.val y.2⟩ at h
  have h2 := congrArg Subtype.val h
  exact Subtype.ext h2

private lemma build_R2_ordered_micro {m d1 d2 : ℕ}
    (hm_lo : 5 ≤ m) (hm_hi : m ≤ 7) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd_hi : d1 + d2 ≤ 2 * m - 2)
    (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines) (hTM : TradeoffsAndTwoCycleMicro) (hSC : SingleCycleChordKillMicro)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2) (hd12L : Disjoint C1.lSet C2.lSet) (hd12R : Disjoint C1.rSet C2.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hW1_le_W2 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩;
      d1 = d2 → ((univ.filter fun z => ¬ inC C1 z).image (fun z => (attS C1 z).card)).max.getD 0 ≤
        ((univ.filter fun z => ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0)
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (2 * m - 1 - d1 - d2), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet)
    (hfRs : ∀ y : Fin (2 * m - 2 - d1 - d2), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet → ∃ x : Fin (2 * m - 1 - d1 - d2), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet → ∃ y : Fin (2 * m - 2 - d1 - d2), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) => R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R2Micro m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  have hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd12L h1 h2 | inr v => exact Finset.disjoint_left.mp hd12R h1 h2
  have hfDC1 : ∀ v, ¬ inC C1 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_left _ h)
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_left _ h)
  have hfDC2 : ∀ v, ¬ inC C2 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_right _ h)
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_right _ h)
  have hnm1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hnm2 : ∀ v, ¬ inC C1 v → ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v}) := by
    intro v hv1 k' hk1 hk2 h
    have hmem : ∀ q, (inC C2 q ∨ q = v) → ¬ inC C1 q := fun q hq => by
      rcases hq with hq2 | rfl; exact fun hq1 => hdisjC q ⟨hq1, hq2⟩; exact hv1
    exact hNM2 k' hk1 hk2 (h.trans (copy_induce_sub hmem))
  let S1_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) := univ.filter fun z => ¬ inC C1 z
  have hS1_ne : S1_out.Nonempty := ⟨inl (C2.x ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, fun h => hdisjC _ ⟨h, mem_image_of_mem C2.x (mem_univ _)⟩⟩⟩
  obtain ⟨v1star, hv1m, hv1max⟩ := exists_max_image S1_out (fun z => (attS C1 z).card) hS1_ne
  let W1 := (attS C1 v1star).card
  have hW1_all : ∀ z, ¬ inC C1 z → (attS C1 z).card ≤ W1 := fun z hz => hv1max z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have hW1_le : W1 ≤ exactDmax m d1 := attS_card_le_exactDmax (by omega) hd1_lo hTM C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  let S2_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
    if d1 = d2 then univ.filter fun z => ¬ inC C2 z else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z
  have hS2_ne : S2_out.Nonempty := by
    have hv0 : ¬ inC C1 (f (inl ⟨0, by omega⟩)) ∧ ¬ inC C2 (f (inl ⟨0, by omega⟩)) := ⟨hfDC1 _, hfDC2 _⟩
    dsimp only [S2_out]; split_ifs
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.2⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
  obtain ⟨v2star, hv2m, hv2max⟩ := exists_max_image S2_out (fun z => (attS C2 z).card) hS2_ne
  let W2 := (attS C2 v2star).card
  have hv2_notC2 : ¬ inC C2 v2star := by
    dsimp only [S2_out] at hv2m; split_ifs at hv2m; exact (mem_filter.mp hv2m).2; exact (mem_filter.mp hv2m).2.2
  have hv2_nm2 : ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v2star}) := by
    intro k' hk1 hk2 h; by_cases heq : d1 = d2
    · exact hB_noMid k' hk1 (by omega) (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
    · dsimp only [S2_out] at hv2m; rw [if_neg heq] at hv2m; exact hnm2 v2star (mem_filter.mp hv2m).2.1 k' hk1 hk2 h
  have hW2_le : W2 ≤ exactDmax m d2 := attS_card_le_exactDmax (by omega) (by omega) hTM C2 v2star hv2_notC2 hv2_nm2
  have hW1_le_W2' : d1 = d2 → W1 ≤ W2 := by
    intro heq; have h1 := hW1_le_W2 heq
    have hmax_eq : ∀ (S : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))) (g : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) → ℕ)
        (v : Fin (4 * m - 1) ⊕ Fin (4 * m - 2)), v ∈ S → (∀ z ∈ S, g z ≤ g v) → (S.image g).max.getD 0 = g v := by
      intro S g v hv hmax
      have hm_eq : (S.image g).max = some (g v) := le_antisymm
        (Finset.max_le fun a ha => by obtain ⟨z, hz, rfl⟩ := mem_image.mp ha; exact WithBot.coe_le_coe.mpr (hmax z hz))
        (Finset.le_max (mem_image_of_mem _ hv))
      rw [hm_eq]; rfl
    have hm1 := hmax_eq S1_out (fun z => (attS C1 z).card) v1star hv1m hv1max
    have hS2eq : S2_out = univ.filter fun z => ¬ inC C2 z := if_pos heq
    have hm2 := hmax_eq S2_out (fun z => (attS C2 z).card) v2star hv2m hv2max
    rw [hS2eq] at hm2; dsimp only [S1_out, W1, W2] at hm1 hm2 ⊢; omega
  let eC1 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  let eC2 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  let e12 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card
  have heC1_le : eC1 ≤ svBoundMicro m d1 W1 := eC_le_svBoundMicro_of_v (by omega) (by omega) hd1_lo hCC hSC hBp C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  have heC2_le : eC2 ≤ svBoundMicro m d2 W2 := eC_le_svBoundMicro_of_v (by omega) (by omega) (by omega) hCC hSC hBp C2 v2star hv2_notC2 hv2_nm2
  have he12_le : e12 ≤ e12Micro m d1 d2 W1 W2 := e12_le_e12Micro hm_lo hm_hi hd1_lo hd12 hCB hFE hCC hTM hBp C1 C2 hd12L hd12R
    (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    W1 W2 (fun v hv2 => hW1_all v (fun hv1 => hdisjC v ⟨hv1, hv2⟩))
    (fun heq v hv1 => hv2max v (by dsimp only [S2_out]; rw [if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv2 => hdisjC v ⟨hv1, hv2⟩⟩))
  let w1 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => (attS C1 (f v)).card
  let w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => (attS C2 (f v)).card
  have hw_le : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 := fun v =>
    ⟨hW1_all (f v) (hfDC1 v), by
      apply hv2max (f v); dsimp only [S2_out]; split_ifs
      · exact mem_filter.mpr ⟨mem_univ _, hfDC2 v⟩
      · exact mem_filter.mpr ⟨mem_univ _, hfDC1 v, hfDC2 v⟩⟩
  have hcr1_eq : ∑ v, w1 v = (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f (C1.lSet ∪ C2.lSet)ᶜ (C1.rSet ∪ C2.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ hb))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ hb))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0)) (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcr2_eq : ∑ v, w2 v = (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C2.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C2 f (C1.lSet ∪ C2.lSet)ᶜ (C1.rSet ∪ C2.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0)) (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hbip_eq : bipEdgesIn R Finset.univ = (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) => R.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEdgesIn; simp only [mem_univ, true_and]
  have hdecomp := ed_r2 B C1.lSet C2.lSet C1.rSet C2.rSet hd12L hd12R
  have hEdgeIneq : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)) := by
    rw [Finset.sum_add_distrib, hcr1_eq, hcr2_eq, hbip_eq, hR_card]; dsimp only [eC1, eC2, e12]; omega
  -- Extract B1 = B \ C1 for C2's forb_same/forb_opp (which need no C_{2k} for k < m + d2 in B1)!
  obtain ⟨_, _, B1, g1, hB1_bip, _, hg1_adj, hg1L_sub, hg1R_sub, hg1L_surj, hg1R_surj, _⟩ :=
    extC B hBp C1.lSet C1.rSet C1.lSet_card C1.rSet_card
  have hB1_noMid : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B1) := fun k hk1 hk2 hcyc => by
    refine hNM2 k hk1 hk2 (hcyc.trans ⟨⟨⟨fun v => ⟨g1 v, ?_⟩, fun h => (hg1_adj _ _).mp h⟩, fun _ _ h => g1.injective (congrArg Subtype.val h)⟩⟩)
    cases v with
    | inl u => obtain ⟨x0, hx0, hnot⟩ := hg1L_sub u; rw [hx0]; exact hnot
    | inr v => obtain ⟨y0, hy0, hnot⟩ := hg1R_sub v; rw [hy0]; exact hnot
  let invL1 : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet → Fin (4 * m - 1 - (m + d1)) := fun x0 hx0 => choose (hg1L_surj x0 hx0)
  let invR1 : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet → Fin (4 * m - 2 - (m + d1)) := fun y0 hy0 => choose (hg1R_surj y0 hy0)
  have hinvL1 : ∀ x0 (hx0 : x0 ∉ C1.lSet), g1 (inl (invL1 x0 hx0)) = inl x0 := fun x0 hx0 => choose_spec (hg1L_surj x0 hx0)
  have hinvR1 : ∀ y0 (hy0 : y0 ∉ C1.rSet), g1 (inr (invR1 y0 hy0)) = inr y0 := fun y0 hy0 => choose_spec (hg1R_surj y0 hy0)
  have hx2_not1 : ∀ i : Fin (m + d2), C2.x i ∉ C1.lSet := fun i h => Finset.disjoint_left.mp hd12L h (mem_image_of_mem C2.x (mem_univ i))
  have hy2_not1 : ∀ j : Fin (m + d2), C2.y j ∉ C1.rSet := fun j h => Finset.disjoint_left.mp hd12R h (mem_image_of_mem C2.y (mem_univ j))
  let C2_in_B1 : CObj B1 m d2 :=
    { x := fun i => invL1 (C2.x i) (hx2_not1 i),
       y := fun j => invR1 (C2.y j) (hy2_not1 j),
       hx := fun i j h => C2.hx (inl.inj (by have h1 := congrArg (fun u => g1 (inl u)) h; dsimp only at h1; simp only [hinvL1] at h1; exact h1)),
       hy := fun i j h => C2.hy (inr.inj (by have h1 := congrArg (fun u => g1 (inr u)) h; dsimp only at h1; simp only [hinvR1] at h1; exact h1)),
       hxy := fun i => (hg1_adj _ _).mpr (by simp only [hinvL1, hinvR1]; exact C2.hxy i),
       hyx := fun i => (hg1_adj _ _).mpr (by simp only [hinvR1, hinvL1]; exact C2.hyx i) }
  have hfx_not1 : ∀ u : Fin (2 * m - 1 - d1 - d2), choose (hfLs u) ∉ C1.lSet := fun u h => (choose_spec (hfLs u)).2 (mem_union_left _ h)
  have hfy_not1 : ∀ w : Fin (2 * m - 2 - d1 - d2), choose (hfRs w) ∉ C1.rSet := fun w h => (choose_spec (hfRs w)).2 (mem_union_left _ h)
  let mapB1 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) →
      (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) := fun v => match v with
    | inl u => inl (invL1 (choose (hfLs u)) (hfx_not1 u))
    | inr w => inr (invR1 (choose (hfRs w)) (hfy_not1 w))
  have hgf0 : ∀ z, g1 (mapB1 z) = f z := fun z => by
    cases z with
    | inl a => dsimp only [mapB1]; rw [hinvL1 _ (hfx_not1 a), ← (choose_spec (hfLs a)).1]
    | inr b => dsimp only [mapB1]; rw [hinvR1 _ (hfy_not1 b), ← (choose_spec (hfRs b)).1]
  let f_in_B1 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪
      (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) :=
    { toFun := mapB1, inj' := fun u v h => f.injective (by rw [← hgf0 u, ← hgf0 v, h]) }
  have hfB1_side : ∀ v, (f_in_B1 v).isLeft ↔ v.isLeft := fun v => by cases v <;> rfl
  have hfB1_adj : ∀ u v, R.Adj u v → B1.Adj (f_in_B1 u) (f_in_B1 v) := fun u v h =>
    (hg1_adj _ _).mpr (by change B.Adj (g1 (mapB1 u)) (g1 (mapB1 v)); rw [hgf0 u, hgf0 v]; exact (hfAdj u v).mp h)
  have hfB1_DC2 : ∀ v, ¬ inC C2_in_B1 (f_in_B1 v) := fun v hmem => by
    apply hfDC2 v; cases v with
    | inl a =>
      change invL1 (choose (hfLs a)) (hfx_not1 a) ∈ C2_in_B1.lSet at hmem
      obtain ⟨i, _, hi⟩ := mem_image.mp hmem
      have h1 := congrArg (fun u => g1 (inl u)) hi; dsimp only [C2_in_B1] at h1
      simp only [hinvL1] at h1
      have hfa : f (inl a) = inl (C2.x i) := (choose_spec (hfLs a)).1.trans h1.symm
      rw [hfa]; exact mem_image_of_mem C2.x (mem_univ i)
    | inr b =>
      change invR1 (choose (hfRs b)) (hfy_not1 b) ∈ C2_in_B1.rSet at hmem
      obtain ⟨j, _, hj⟩ := mem_image.mp hmem
      have h1 := congrArg (fun u => g1 (inr u)) hj; dsimp only [C2_in_B1] at h1
      simp only [hinvR1] at h1
      have hfb : f (inr b) = inr (C2.y j) := (choose_spec (hfRs b)).1.trans h1.symm
      rw [hfb]; exact mem_image_of_mem C2.y (mem_univ j)
  have hatt_B1_eq : ∀ v, (attS C2_in_B1 (f_in_B1 v)).card = w2 v := fun v => by
    dsimp only [w2]; congr 1; cases v with
    | inl a =>
      have hfa : f (inl a) = inl (choose (hfLs a)) := (choose_spec (hfLs a)).1
      have hfb1 : f_in_B1 (inl a) = inl (invL1 (choose (hfLs a)) (hfx_not1 a)) := rfl
      rw [hfa, hfb1]; ext j; dsimp only [attS, C2_in_B1]; simp only [mem_filter, mem_univ, true_and]
      rw [hg1_adj, hinvL1 _ (hfx_not1 a), hinvR1 _ (hy2_not1 _)]
    | inr b =>
      have hfb : f (inr b) = inr (choose (hfRs b)) := (choose_spec (hfRs b)).1
      have hfb1 : f_in_B1 (inr b) = inr (invR1 (choose (hfRs b)) (hfy_not1 b)) := rfl
      rw [hfb, hfb1]; ext i; dsimp only [attS, C2_in_B1]; simp only [mem_filter, mem_univ, true_and]
      rw [hg1_adj, hinvL1 _ (hx2_not1 _), hinvR1 _ (hfy_not1 b)]
  refine ⟨d1, d2, hd1_lo, hd1_hi, hd12, hd_hi, W1, W2, hW1_le, hW2_le, hW1_le_W2',
    R, w1, w2, eC1, eC2, e12, hRb, hRf, hw_le, heC1_le, heC2_le, he12_le, ?_, hEdgeIneq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm5 hd1eq hd2eq; subst hm5 hd1eq hd2eq; exact eC12_sum_le_38 hTM hBp hN2m C1 C2 hd12L hd12R
  · intro hd1eq hm8 x y hxy; subst hd1eq
    exact edgeCK_of_R (by omega) hm8 hSC hBp hN2m C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC1 x y hxy
  · intro hd2eq hm8 x y hxy; subst hd2eq
    exact edgeCK_of_R (by omega) hm8 hSC hBp hN2m C2 f hfS (fun u v h => (hfAdj u v).mp h) hfDC2 x y hxy
  · intro hd1eq hm6 delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths; subst hd1eq
    exact crossGhlm_of_R hm6 (by omega) hSC hBp hN2m C1 f (fun u v h => (hfAdj u v).mp h)
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, fun h => hx0 (mem_union_left _ h)⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, fun h => hy0 (mem_union_left _ h)⟩)
      delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths
  · intro hd2eq hm6 delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths; subst hd2eq
    exact crossGhlm_of_R hm6 (by omega) hSC hBp hN2m C2 f (fun u v h => (hfAdj u v).mp h)
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, fun h => hx0 (mem_union_right _ h)⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, fun h => hy0 (mem_union_right _ h)⟩)
      delta hd3 hd4 x y hxy l0 hl01 hl02 hpaths
  · intro x y hxy hsame
    refine ⟨forb_same_exactMaxT (by omega) hd1_lo hTM hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC1 x y hxy hsame, ?_⟩
    intro forb hforb
    have h2 := forb_same_exactMaxT (by omega) (by omega) hTM hB1_noMid C2_in_B1 f_in_B1 hfB1_side hfB1_adj hfB1_DC2 x y hxy hsame forb hforb
    rwa [hatt_B1_eq x, hatt_B1_eq y] at h2
  · intro x y hxl hyr
    refine ⟨forb_opp_exactMaxT (by omega) hd1_lo hTM hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC1 x y hxl hyr, ?_⟩
    intro forb hforb
    have h2 := forb_opp_exactMaxT (by omega) (by omega) hTM hB1_noMid C2_in_B1 f_in_B1 hfB1_side hfB1_adj hfB1_DC2 x y hxl hyr forb hforb
    rwa [hatt_B1_eq x, hatt_B1_eq y] at h2
  · intro x y hxy hsame
    have hsame_f : ((f x).isLeft ∧ (f y).isLeft) ∨ ((f x).isRight ∧ (f y).isRight) := by
      have hlx := hfS x; have hly := hfS y
      cases hfx' : f x <;> cases hfy' : f y
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
      · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
      · exact Or.inr ⟨rfl, rfl⟩
    exact exactKneserFullForb_sound (by omega) hd1_lo hd12 hB_noMid C1 C2 hdisjC
      (fun h => hxy (f.injective h)) hsame_f (hfDC1 x) (hfDC2 x) (hfDC1 y) (hfDC2 y)
      (fun z _ => hnm1 z)
      (fun z hz => by rcases hz with rfl | rfl; exact hnm2 (f x) (hfDC1 x); exact hnm2 (f y) (hfDC1 y))

private lemma build_R2_micro {m d1 d2 : ℕ}
    (hm_lo : 5 ≤ m) (hm_hi : m ≤ 7) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd_hi : d1 + d2 ≤ 2 * m - 2)
    (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines) (hTM : TradeoffsAndTwoCycleMicro) (hSC : SingleCycleChordKillMicro)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2) (hd12L : Disjoint C1.lSet C2.lSet) (hd12R : Disjoint C1.rSet C2.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (2 * m - 1 - d1 - d2), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet)
    (hfRs : ∀ y : Fin (2 * m - 2 - d1 - d2), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet → ∃ x : Fin (2 * m - 1 - d1 - d2), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet → ∃ y : Fin (2 * m - 2 - d1 - d2), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) => R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R2Micro m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  by_cases heq : d1 = d2
  · subst heq
    by_cases hord : ((univ.filter fun z => ¬ inC C1 z).image (fun z => (attS C1 z).card)).max.getD 0 ≤
        ((univ.filter fun z => ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0
    · exact build_R2_ordered_micro hm_lo hm_hi hd1_lo hd1_hi (le_refl d1) hd_hi hCB hFE hCC hTM hSC
        hBp hN2m hB_noMid hge C1 C2 hd12L hd12R hNM2 (fun _ => hord)
        f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card
    · exact build_R2_ordered_micro hm_lo hm_hi hd1_lo hd1_hi (le_refl d1) hd_hi hCB hFE hCC hTM hSC
        hBp hN2m hB_noMid hge C2 C1 hd12L.symm hd12R.symm
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        (fun _ => by omega) f hRb hRf hfS hfAdj
        (fun x => by rw [union_comm]; exact hfLs x) (fun y => by rw [union_comm]; exact hfRs y)
        (fun x0 hx0 => hfLj x0 (by rwa [union_comm])) (fun y0 hy0 => hfRj y0 (by rwa [union_comm]))
        (by rw [hR_card]; congr 1; ext p; simp only [mem_filter, mem_univ, true_and, mem_union]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by tauto, by tauto, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨by tauto, by tauto, h3⟩⟩)
  · exact build_R2_ordered_micro hm_lo hm_hi hd1_lo hd1_hi hd12 hd_hi hCB hFE hCC hTM hSC
      hBp hN2m hB_noMid hge C1 C2 hd12L hd12R hNM2 (fun h => absurd h heq)
      f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card

private lemma build_R3_micro {m d1 d2 d3 : ℕ}
    (hm_lo : 5 ≤ m) (hm_hi : m ≤ 7) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hd_hi : d1 + d2 + d3 ≤ m - 2)
    (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines) (hTM : TradeoffsAndTwoCycleMicro) (hSC : SingleCycleChordKillMicro)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    (hd12L : Disjoint C1.lSet C2.lSet) (hd13L : Disjoint C1.lSet C3.lSet) (hd23L : Disjoint C2.lSet C3.lSet)
    (hd12R : Disjoint C1.rSet C2.rSet) (hd13R : Disjoint C1.rSet C3.rSet) (hd23R : Disjoint C2.rSet C3.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}))
    {R : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hfLs : ∀ x : Fin (m - 1 - d1 - d2 - d3), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet)
    (hfRs : ∀ y : Fin (m - 2 - d1 - d2 - d3), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet → ∃ x : Fin (m - 1 - d1 - d2 - d3), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet → ∃ y : Fin (m - 2 - d1 - d2 - d3), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) => R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R3Micro m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  letI : NeZero (m + d3) := ⟨by omega⟩
  have hdisj12 : ∀ z, ¬ (inC C1 z ∧ inC C2 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd12L h1 h2 | inr v => exact Finset.disjoint_left.mp hd12R h1 h2
  have hdisj13 : ∀ z, ¬ (inC C1 z ∧ inC C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd13L h1 h2 | inr v => exact Finset.disjoint_left.mp hd13R h1 h2
  have hdisj23 : ∀ z, ¬ (inC C2 z ∧ inC C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd23L h1 h2 | inr v => exact Finset.disjoint_left.mp hd23R h1 h2
  have hfDC1 : ∀ v, ¬ inC C1 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_left _ (mem_union_left _ h))
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_left _ (mem_union_left _ h))
  have hfDC2 : ∀ v, ¬ inC C2 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_left _ (mem_union_right _ h))
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_left _ (mem_union_right _ h))
  have hfDC3 : ∀ v, ¬ inC C3 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_right _ h)
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_right _ h)
  have hnm1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hnm2 : ∀ v, ¬ inC C1 v → ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v}) := by
    intro v hv1 k' hk1 hk2 h
    have hmem : ∀ q, (inC C2 q ∨ q = v) → ¬ inC C1 q := fun q hq => by
      rcases hq with hq2 | rfl; exact fun hq1 => hdisj12 q ⟨hq1, hq2⟩; exact hv1
    exact hNM2 k' hk1 hk2 (h.trans (copy_induce_sub hmem))
  have hnm3 : ∀ v, ¬ inC C1 v → ¬ inC C2 v → ∀ k' : ℕ, m ≤ k' → k' < m + d3 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C3 q ∨ q = v}) := by
    intro v hv1 hv2 k' hk1 hk2 h
    have hmem : ∀ q, (inC C3 q ∨ q = v) → ¬ inC C1 q ∧ ¬ inC C2 q := fun q hq => by
      rcases hq with hq3 | rfl; exact ⟨fun hq1 => hdisj13 q ⟨hq1, hq3⟩, fun hq2 => hdisj23 q ⟨hq2, hq3⟩⟩; exact ⟨hv1, hv2⟩
    exact hNM3 k' hk1 hk2 (h.trans (copy_induce_sub hmem))
  let S1_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) := univ.filter fun z => ¬ inC C1 z
  let S2_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
    if d1 = d2 then univ.filter fun z => ¬ inC C2 z else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z
  let S3_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
    if d1 = d3 then univ.filter fun z => ¬ inC C3 z
    else if d2 = d3 then univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C3 z
    else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z ∧ ¬ inC C3 z
  have hv0 : ¬ inC C1 (f (inl ⟨0, by omega⟩)) ∧ ¬ inC C2 (f (inl ⟨0, by omega⟩)) ∧ ¬ inC C3 (f (inl ⟨0, by omega⟩)) := ⟨hfDC1 _, hfDC2 _, hfDC3 _⟩
  have hS1_ne : S1_out.Nonempty := ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.1⟩⟩
  have hS2_ne : S2_out.Nonempty := by
    dsimp only [S2_out]; split_ifs
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.2.1⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.1, hv0.2.1⟩⟩
  have hS3_ne : S3_out.Nonempty := by
    dsimp only [S3_out]; split_ifs
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.2.2⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.1, hv0.2.2⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
  obtain ⟨v1star, hv1m, hv1max⟩ := exists_max_image S1_out (fun z => (attS C1 z).card) hS1_ne
  obtain ⟨v2star, hv2m, hv2max⟩ := exists_max_image S2_out (fun z => (attS C2 z).card) hS2_ne
  obtain ⟨v3star, hv3m, hv3max⟩ := exists_max_image S3_out (fun z => (attS C3 z).card) hS3_ne
  let W1 := (attS C1 v1star).card; let W2 := (attS C2 v2star).card; let W3 := (attS C3 v3star).card
  have hv2_notC2 : ¬ inC C2 v2star := by dsimp only [S2_out] at hv2m; split_ifs at hv2m; exact (mem_filter.mp hv2m).2; exact (mem_filter.mp hv2m).2.2
  have hv3_notC3 : ¬ inC C3 v3star := by dsimp only [S3_out] at hv3m; split_ifs at hv3m; exact (mem_filter.mp hv3m).2; exact (mem_filter.mp hv3m).2.2; exact (mem_filter.mp hv3m).2.2.2
  have hv2_nm2 : ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v2star}) := by
    intro k' hk1 hk2 h; by_cases heq : d1 = d2
    · exact hB_noMid k' hk1 (by omega) (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
    · dsimp only [S2_out] at hv2m; rw [if_neg heq] at hv2m; exact hnm2 v2star (mem_filter.mp hv2m).2.1 k' hk1 hk2 h
  have hv3_nm3 : ∀ k' : ℕ, m ≤ k' → k' < m + d3 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C3 q ∨ q = v3star}) := by
    intro k' hk1 hk2 h; by_cases heq13 : d1 = d3
    · exact hB_noMid k' hk1 (by omega) (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
    · by_cases heq23 : d2 = d3
      · dsimp only [S3_out] at hv3m; rw [if_neg heq13, if_pos heq23] at hv3m
        refine hNM2 k' hk1 (by omega) (h.trans (copy_induce_sub fun q hq => ?_))
        rcases hq with hq3 | rfl; exact fun hq1 => hdisj13 q ⟨hq1, hq3⟩; exact (mem_filter.mp hv3m).2.1
      · dsimp only [S3_out] at hv3m; rw [if_neg heq13, if_neg heq23] at hv3m
        exact hnm3 v3star (mem_filter.mp hv3m).2.1 (mem_filter.mp hv3m).2.2.1 k' hk1 hk2 h
  have hW1_le : W1 ≤ exactDmax m d1 := attS_card_le_exactDmax (by omega) hd1_lo hTM C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  have hW2_le : W2 ≤ exactDmax m d2 := attS_card_le_exactDmax (by omega) (by omega) hTM C2 v2star hv2_notC2 hv2_nm2
  have hW3_le : W3 ≤ exactDmax m d3 := attS_card_le_exactDmax (by omega) (by omega) hTM C3 v3star hv3_notC3 hv3_nm3
  let eC1 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  let eC2 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  let eC3 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C3.lSet ∧ p.2 ∈ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  let e12 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card
  let e13 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => ((p.1 ∈ C1.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card
  let e23 := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => ((p.1 ∈ C2.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card
  have heC1_le : eC1 ≤ svBoundMicro m d1 W1 := eC_le_svBoundMicro_of_v (by omega) (by omega) hd1_lo hCC hSC hBp C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  have heC2_le : eC2 ≤ svBoundMicro m d2 W2 := eC_le_svBoundMicro_of_v (by omega) (by omega) (by omega) hCC hSC hBp C2 v2star hv2_notC2 hv2_nm2
  have heC3_le : eC3 ≤ svBoundMicro m d3 W3 := eC_le_svBoundMicro_of_v (by omega) (by omega) (by omega) hCC hSC hBp C3 v3star hv3_notC3 hv3_nm3
  have hW1_all : ∀ z, ¬ inC C1 z → (attS C1 z).card ≤ W1 := fun z hz => hv1max z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have hW2_out1 : ∀ z, ¬ inC C1 z → ¬ inC C2 z → (attS C2 z).card ≤ W2 := fun z hz1 hz2 => by
    apply hv2max z; dsimp only [S2_out]; split_ifs
    · exact mem_filter.mpr ⟨mem_univ _, hz2⟩
    · exact mem_filter.mpr ⟨mem_univ _, hz1, hz2⟩
  have he12_le : e12 ≤ e12Micro m d1 d2 W1 W2 := e12_le_e12Micro hm_lo hm_hi hd1_lo hd12 hCB hFE hCC hTM hBp C1 C2 hd12L hd12R
    (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    W1 W2 (fun v hv2 => hW1_all v (fun hv1 => hdisj12 v ⟨hv1, hv2⟩))
    (fun heq v hv1 => hv2max v (by dsimp only [S2_out]; rw [if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv2 => hdisj12 v ⟨hv1, hv2⟩⟩))
  have he13_le : e13 ≤ e12Micro m d1 d3 W1 W3 := e12_le_e12Micro hm_lo hm_hi hd1_lo (by omega) hCB hFE hCC hTM hBp C1 C3 hd13L hd13R
    (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    W1 W3 (fun v hv3 => hW1_all v (fun hv1 => hdisj13 v ⟨hv1, hv3⟩))
    (fun heq v hv1 => hv3max v (by dsimp only [S3_out]; rw [if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv3 => hdisj13 v ⟨hv1, hv3⟩⟩))
  have he23_le : e23 ≤ e12Micro m d2 d3 W2 W3 := e12_le_e12Micro hm_lo hm_hi (by omega) hd23 hCB hFE hCC hTM hBp C2 C3 hd23L hd23R
    (fun k hk1 hk2 h => hNM2 k hk1 hk2 (h.trans (copy_induce_sub fun q hq => by rcases hq with h2 | h3; exact fun h1 => hdisj12 q ⟨h1, h2⟩; exact fun h1 => hdisj13 q ⟨h1, h3⟩)))
    W2 W3 (fun v hv3 => hW2_out1 v (fun hv1 => hdisj13 v ⟨hv1, hv3⟩) (fun hv2 => hdisj23 v ⟨hv2, hv3⟩))
    (fun heq v hv2 => hv3max v (by
      dsimp only [S3_out]; by_cases h13 : d1 = d3
      · rw [if_pos h13]; exact mem_filter.mpr ⟨mem_univ _, fun hv3 => hdisj23 v ⟨hv2, hv3⟩⟩
      · rw [if_neg h13, if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv1 => hdisj12 v ⟨hv1, hv2⟩, fun hv3 => hdisj23 v ⟨hv2, hv3⟩⟩))
  have hcr1_eq : ∑ v, (attS C1 (f v)).card = (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_left _ hb)))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_left _ hb)))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0)) (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcr2_eq : ∑ v, (attS C2 (f v)).card = (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C2 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_right _ hb)))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_right _ hb)))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0)) (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcr3_eq : ∑ v, (attS C3 (f v)).card = (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C3.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C3 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0)) (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hR_le : (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) => R.Adj (inl p.1) (inr p.2)).card ≤
      (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3) :=
    (card_le_univ _).trans (by simp)
  have hW_sum : ∑ v : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3),
      ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) ≤
      ((m - 1 - d1 - d2 - d3) + (m - 2 - d1 - d2 - d3)) * (W1 + W2 + W3) := by
    have h1 : ∀ v : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3),
        (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card ≤ W1 + W2 + W3 := fun v => by
      have ha := hW1_all (f v) (hfDC1 v)
      have hb := hW2_out1 (f v) (hfDC1 v) (hfDC2 v)
      have hc : (attS C3 (f v)).card ≤ W3 := by
        apply hv3max (f v); dsimp only [S3_out]; split_ifs
        · exact mem_filter.mpr ⟨mem_univ _, hfDC3 v⟩
        · exact mem_filter.mpr ⟨mem_univ _, hfDC1 v, hfDC3 v⟩
        · exact mem_filter.mpr ⟨mem_univ _, hfDC1 v, hfDC2 v, hfDC3 v⟩
      omega
    calc ∑ v, ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card)
        ≤ ∑ _v : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3), (W1 + W2 + W3) := sum_le_sum fun v _ => h1 v
      _ = ((m - 1 - d1 - d2 - d3) + (m - 2 - d1 - d2 - d3)) * (W1 + W2 + W3) := by simp
  have hdecomp := ed_r3 B C1.lSet C2.lSet C3.lSet C1.rSet C2.rSet C3.rSet hd12L hd13L hd23L hd12R hd13R hd23R
  have hEdgeIneq : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 +
      (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3) +
      ((m - 1 - d1 - d2 - d3) + (m - 2 - d1 - d2 - d3)) * (W1 + W2 + W3)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcr1_eq, hcr2_eq, hcr3_eq] at hW_sum
    dsimp only [eC1, eC2, eC3, e12, e13, e23]; omega
  refine ⟨d1, d2, d3, hd1_lo, hd1_hi, hd12, hd23, hd_hi, W1, W2, W3, hW1_le, hW2_le, hW3_le,
    eC1, eC2, eC3, e12, e13, e23, heC1_le, heC2_le, heC3_le, he12_le, he13_le, he23_le, ?_, hEdgeIneq⟩
  intro hm5 h1 h2 h3; subst hm5 h1 h2 h3
  exact ⟨eC12_sum_le_38 hTM hBp hN2m C1 C2 hd12L hd12R,
         eC12_sum_le_38 hTM hBp hN2m C1 C3 hd13L hd13R,
         eC12_sum_le_38 hTM hBp hN2m C2 C3 hd23L hd23R⟩

private theorem setup_micro :
    CycleBounds → KneserBounds → FiniteEngines → CrossAndChordEngines →
    TradeoffAndZipperEngines → TradeoffsAndTwoCycleMicro → SingleCycleChordKillMicro →
      ∀ m : ℕ, 5 ≤ m → m ≤ 7 →
        ∀ B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
          (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
          ¬ (cG (2 * m) ⊑ B) →
          (∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cG (2 * (m + d)) ⊑ B) →
          (4 * m - 1) * (4 * m - 2) ≤ 3 * bipEdgesIn B Finset.univ →
          R1Micro m ∨ R2Micro m ∨ R3Micro m := by
  intro hCB _hKn hFE hCC _hTZ hTM hSC m hm_lo hm_hi B hBp hN2m hB_hasMid hge_bip
  have hge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEdgesIn at hge_bip; simp only [mem_univ, true_and] at hge_bip; exact hge_bip
  have hex1 : ∃ k : ℕ, m ≤ k ∧ cG (2 * k) ⊑ B := by
    obtain ⟨d, hd1, _, hcyc⟩ := hB_hasMid; exact ⟨m + d, by omega, hcyc⟩
  obtain ⟨k1, hk1_spec, hk1_min⟩ : ∃ k1 : ℕ, (m ≤ k1 ∧ cG (2 * k1) ⊑ B) ∧ (∀ k : ℕ, m ≤ k → k < k1 → ¬ (cG (2 * k) ⊑ B)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun k hkm hlt hck => Nat.find_min hex1 hlt ⟨hkm, hck⟩⟩
  have hk1_gt : m < k1 := by
    by_contra hle
    have heq : k1 = m := by omega
    rw [heq] at hk1_spec; exact hN2m hk1_spec.2
  have hk1_le7 : k1 ≤ m + 7 := by obtain ⟨d, _, hd7, hcyc⟩ := hB_hasMid; by_contra hgt; exact hk1_min (m + d) (by omega) (by omega) hcyc
  let d1 := k1 - m
  have hd1_lo : 1 ≤ d1 := by omega
  have hd1_hi : d1 ≤ 7 := by omega
  have hmd1 : m + d1 = k1 := by omega
  letI : NeZero (m + d1) := ⟨by omega⟩
  obtain ⟨x1, y1, hx1, hy1, hxy1, hyx1⟩ := unpC (by omega : 2 ≤ m + d1) B hBp (by rw [hmd1]; exact hk1_spec.2)
  let C1 : CObj B m d1 :=
    { x := x1, y := y1, hx := hx1, hy := hy1, hxy := hxy1,
       hyx := fun i => by
         have h := hyx1 i
         have heq : i + 1 = ⟨(i.val + 1) % (m + d1), Nat.mod_lt _ (by omega)⟩ := by
           apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d1)]
           have hi := i.isLt; split_ifs with hlt
           · exact (Nat.mod_eq_of_lt hlt).symm
           · change 0 = (i.val + 1) % (m + d1); rw [show i.val + 1 = m + d1 by omega, Nat.mod_self]
         rwa [heq] at h }
  obtain ⟨_, _, R1, f1, hR1_bip, hf1_side, hf1_adj, hf1L_sub, hf1R_sub, hf1L_surj, hf1R_surj, hR1_card⟩ :=
    extC B hBp C1.lSet C1.rSet C1.lSet_card C1.rSet_card
  have heq_a1 : 4 * m - 1 - (m + d1) = 3 * m - 1 - d1 := by omega
  have heq_b1 : 4 * m - 2 - (m + d1) = 3 * m - 2 - d1 := by omega
  by_cases hex2 : ∃ k : ℕ, m ≤ k ∧ cG (2 * k) ⊑ R1
  · right
    obtain ⟨k2, hk2_spec, hk2_min⟩ : ∃ k2 : ℕ, (m ≤ k2 ∧ cG (2 * k2) ⊑ R1) ∧ (∀ k : ℕ, m ≤ k → k < k2 → ¬ (cG (2 * k) ⊑ R1)) :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun k hkm hlt hck => Nat.find_min hex2 hlt ⟨hkm, hck⟩⟩
    have hR1_copy : R1 ⊑ B := ⟨⟨⟨f1, fun h => (hf1_adj _ _).mp h⟩, f1.injective⟩⟩
    have hk2_ge1 : k1 ≤ k2 := by by_contra hlt; exact hk1_min k2 hk2_spec.1 (by omega) (hk2_spec.2.trans hR1_copy)
    let d2 := k2 - m
    have hd12 : d1 ≤ d2 := by omega
    have hmd2 : m + d2 = k2 := by omega
    letI : NeZero (m + d2) := ⟨by omega⟩
    obtain ⟨x2, y2, hx2, hy2, hxy2, hyx2⟩ := unpC (by omega : 2 ≤ m + d2) R1 hR1_bip (by rw [hmd2]; exact hk2_spec.2)
    let C2_R1 : CObj R1 m d2 :=
      { x := x2, y := y2, hx := hx2, hy := hy2, hxy := hxy2,
         hyx := fun i => by
           have h := hyx2 i
           have heq : i + 1 = ⟨(i.val + 1) % (m + d2), Nat.mod_lt _ (by omega)⟩ := by
             apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d2)]
             have hi := i.isLt; split_ifs with hlt
             · exact (Nat.mod_eq_of_lt hlt).symm
             · change 0 = (i.val + 1) % (m + d2); rw [show i.val + 1 = m + d2 by omega, Nat.mod_self]
           rwa [heq] at h }
    let C2 : CObj B m d2 := liftC f1 (fun u v h => (hf1_adj u v).mp h)
      (fun x => by obtain ⟨x0, hx0, _⟩ := hf1L_sub x; exact ⟨x0, hx0⟩)
      (fun y => by obtain ⟨y0, hy0, _⟩ := hf1R_sub y; exact ⟨y0, hy0⟩) C2_R1
    have hd12L : Disjoint C1.lSet C2.lSet := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx2; obtain ⟨x0, hfx, hx0⟩ := hf1L_sub (C2_R1.x i)
      have heq := inl.inj ((choose_spec (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩)).symm.trans hfx)
      exact hx0 (heq ▸ hx1)
    have hd12R : Disjoint C1.rSet C2.rSet := Finset.disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy2; obtain ⟨y0, hfy, hy0⟩ := hf1R_sub (C2_R1.y j)
      have heq := inr.inj ((choose_spec (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩)).symm.trans hfy)
      exact hy0 (heq ▸ hy1)
    have hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}) := by
      intro k hk1 hk2 hcyc
      let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z} → _ := fun ⟨z, hz⟩ => match z, hz with
        | inl x0, hx0 => inl (choose (hf1L_surj x0 hx0)) | inr y0, hy0 => inr (choose (hf1R_surj y0 hy0))
      have hfg : ∀ z : {z // ¬ inC C1 z}, f1 (g z) = z.val := fun ⟨z, hz⟩ => by
        cases z with | inl x0 => exact choose_spec (hf1L_surj x0 hz) | inr y0 => exact choose_spec (hf1R_surj y0 hz)
      exact hk2_min k hk1 (by omega) (hcyc.trans ⟨⟨⟨g, fun h => (hf1_adj _ _).mpr (by rw [hfg, hfg]; exact h)⟩,
        fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩)
    have hcard_uL2 : (C1.lSet ∪ C2.lSet).card = (m + d1) + (m + d2) := by rw [card_union_of_disjoint hd12L, C1.lSet_card, C2.lSet_card]
    have hcard_uR2 : (C1.rSet ∪ C2.rSet).card = (m + d1) + (m + d2) := by rw [card_union_of_disjoint hd12R, C1.rSet_card, C2.rSet_card]
    obtain ⟨_, hkb2, R2, f2, hR2_bip, hf2_side, hf2_adj, hf2L_sub, hf2R_sub, hf2L_surj, hf2R_surj, hR2_card⟩ :=
      extC B hBp (C1.lSet ∪ C2.lSet) (C1.rSet ∪ C2.rSet) hcard_uL2 hcard_uR2
    by_cases hex3 : ∃ k : ℕ, m ≤ k ∧ cG (2 * k) ⊑ R2
    · right
      obtain ⟨k3, hk3_spec, hk3_min⟩ : ∃ k3 : ℕ, (m ≤ k3 ∧ cG (2 * k3) ⊑ R2) ∧ (∀ k : ℕ, m ≤ k → k < k3 → ¬ (cG (2 * k) ⊑ R2)) :=
        ⟨Nat.find hex3, Nat.find_spec hex3, fun k hkm hlt hck => Nat.find_min hex3 hlt ⟨hkm, hck⟩⟩
      have hR2_to_R1 : R2 ⊑ B.induce {z | ¬ inC C1 z} := ⟨⟨⟨fun v => ⟨f2 v, by
        cases v with
        | inl x => obtain ⟨x0, hx0, hnot⟩ := hf2L_sub x; rw [hx0]; exact fun h => hnot (mem_union_left _ h)
        | inr y => obtain ⟨y0, hy0, hnot⟩ := hf2R_sub y; rw [hy0]; exact fun h => hnot (mem_union_left _ h)⟩,
        fun h => (hf2_adj _ _).mp h⟩, fun _ _ h => f2.injective (congrArg Subtype.val h)⟩⟩
      have hk3_ge2 : k2 ≤ k3 := by by_contra hlt; exact hNM2 k3 hk3_spec.1 (by omega) (hk3_spec.2.trans hR2_to_R1)
      let d3 := k3 - m
      have hd23 : d2 ≤ d3 := by omega
      have hmd3 : m + d3 = k3 := by omega
      letI : NeZero (m + d3) := ⟨by omega⟩
      obtain ⟨x3, y3, hx3, hy3, hxy3, hyx3⟩ := unpC (by omega : 2 ≤ m + d3) R2 hR2_bip (by rw [hmd3]; exact hk3_spec.2)
      let C3_R2 : CObj R2 m d3 :=
        { x := x3, y := y3, hx := hx3, hy := hy3, hxy := hxy3,
           hyx := fun i => by
             have h := hyx3 i
             have heq : i + 1 = ⟨(i.val + 1) % (m + d3), Nat.mod_lt _ (by omega)⟩ := by
               apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d3)]
               have hi := i.isLt; split_ifs with hlt
               · exact (Nat.mod_eq_of_lt hlt).symm
               · change 0 = (i.val + 1) % (m + d3); rw [show i.val + 1 = m + d3 by omega, Nat.mod_self]
             rwa [heq] at h }
      let C3 : CObj B m d3 := liftC f2 (fun u v h => (hf2_adj u v).mp h)
        (fun x => by obtain ⟨x0, hx0, _⟩ := hf2L_sub x; exact ⟨x0, hx0⟩)
        (fun y => by obtain ⟨y0, hy0, _⟩ := hf2R_sub y; exact ⟨y0, hy0⟩) C3_R2
      have hd13L : Disjoint C1.lSet C3.lSet := Finset.disjoint_left.mpr fun x hx1 hx3 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3; obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have heq := inl.inj ((choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)).symm.trans hfx)
        exact hx0 (mem_union_left _ (heq ▸ hx1))
      have hd13R : Disjoint C1.rSet C3.rSet := Finset.disjoint_left.mpr fun y hy1 hy3 => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3; obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have heq := inr.inj ((choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)).symm.trans hfy)
        exact hy0 (mem_union_left _ (heq ▸ hy1))
      have hd23L : Disjoint C2.lSet C3.lSet := Finset.disjoint_left.mpr fun x hx2 hx3 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3; obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have heq := inl.inj ((choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)).symm.trans hfx)
        exact hx0 (mem_union_right _ (heq ▸ hx2))
      have hd23R : Disjoint C2.rSet C3.rSet := Finset.disjoint_left.mpr fun y hy2 hy3 => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3; obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have heq := inr.inj ((choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)).symm.trans hfy)
        exact hy0 (mem_union_right _ (heq ▸ hy2))
      have hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}) := by
        intro k hk1 hk2 hcyc
        let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z ∧ ¬ inC C2 z} → _ := fun ⟨z, hz⟩ => match z, hz with
          | inl x0, hx0 => inl (choose (hf2L_surj x0 (fun h => by rcases mem_union.mp h with h1 | h2; exact hx0.1 h1; exact hx0.2 h2)))
          | inr y0, hy0 => inr (choose (hf2R_surj y0 (fun h => by rcases mem_union.mp h with h1 | h2; exact hy0.1 h1; exact hy0.2 h2)))
        have hfg : ∀ z : {z // ¬ inC C1 z ∧ ¬ inC C2 z}, f2 (g z) = z.val := fun ⟨z, hz⟩ => by
          cases z with
          | inl x0 => exact choose_spec (hf2L_surj x0 (fun h => by rcases mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
          | inr y0 => exact choose_spec (hf2R_surj y0 (fun h => by rcases mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
        exact hk3_min k hk1 (by omega) (hcyc.trans ⟨⟨⟨g, fun h => (hf2_adj _ _).mpr (by rw [hfg, hfg]; exact h)⟩,
          fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩)
      have hcard_uL3 : (C1.lSet ∪ C2.lSet ∪ C3.lSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13L, hd23L⟩), hcard_uL2, C3.lSet_card]
      have hcard_uR3 : (C1.rSet ∪ C2.rSet ∪ C3.rSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13R, hd23R⟩), hcard_uR2, C3.rSet_card]
      obtain ⟨_, hkb3, R3, f3, _, _, _, hf3L_sub, hf3R_sub, hf3L_surj, hf3R_surj, hR3_card⟩ :=
        extC B hBp (C1.lSet ∪ C2.lSet ∪ C3.lSet) (C1.rSet ∪ C2.rSet ∪ C3.rSet) hcard_uL3 hcard_uR3
      have heq_a3 : 4 * m - 1 - ((m + d1) + (m + d2) + (m + d3)) = m - 1 - d1 - d2 - d3 := by omega
      have heq_b3 : 4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)) = m - 2 - d1 - d2 - d3 := by omega
      let e3 : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2) + (m + d3))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)))) :=
        Equiv.sumCongr (finCongr heq_a3.symm) (finCongr heq_b3.symm)
      let R3' : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) :=
        { Adj := fun u v => R3.Adj (e3 u) (e3 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f3' : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e3.toEmbedding.trans f3
      have hR3'_card : (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) => R3'.Adj (inl p.1) (inr p.2)).card =
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
        rw [← hR3_card]
        refine card_bij (fun p _ => (finCongr heq_a3.symm p.1, finCongr heq_b3.symm p.2))
          (fun _ h => by simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h)
          (fun _ _ _ _ h => Prod.ext ((finCongr heq_a3.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b3.symm).injective (congrArg Prod.snd h)))
          (fun q hq => ⟨((finCongr heq_a3.symm).symm q.1, (finCongr heq_b3.symm).symm q.2), by
            simp only [mem_filter, mem_univ, true_and] at hq ⊢
            change R3.Adj (inl (finCongr heq_a3.symm ((finCongr heq_a3.symm).symm q.1))) (inr (finCongr heq_b3.symm ((finCongr heq_b3.symm).symm q.2)))
            rw [(finCongr heq_a3.symm).apply_symm_apply, (finCongr heq_b3.symm).apply_symm_apply]; exact hq,
            Prod.ext ((finCongr heq_a3.symm).apply_symm_apply q.1) ((finCongr heq_b3.symm).apply_symm_apply q.2)⟩)
      exact build_R3_micro hm_lo hm_hi hd1_lo hd1_hi hd12 hd23 (by omega) hCB hFE hCC hTM hSC
        hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 C3 hd12L hd13L hd23L hd12R hd13R hd23R hNM2 hNM3 (R := R3') f3'
        (fun x => hf3L_sub (finCongr heq_a3.symm x)) (fun y => hf3R_sub (finCongr heq_b3.symm y))
        (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf3L_surj x0 hx0; refine ⟨(finCongr heq_a3.symm).symm x, ?_⟩; change f3 (inl (finCongr heq_a3.symm ((finCongr heq_a3.symm).symm x))) = inl x0; rwa [(finCongr heq_a3.symm).apply_symm_apply])
        (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf3R_surj y0 hy0; refine ⟨(finCongr heq_b3.symm).symm y, ?_⟩; change f3 (inr (finCongr heq_b3.symm ((finCongr heq_b3.symm).symm y))) = inr y0; rwa [(finCongr heq_b3.symm).apply_symm_apply])
        hR3'_card
    · left
      have heq_a2 : 4 * m - 1 - ((m + d1) + (m + d2)) = 2 * m - 1 - d1 - d2 := by omega
      have heq_b2 : 4 * m - 2 - ((m + d1) + (m + d2)) = 2 * m - 2 - d1 - d2 := by omega
      let e2 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2)))) :=
        Equiv.sumCongr (finCongr heq_a2.symm) (finCongr heq_b2.symm)
      let R2' : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) :=
        { Adj := fun u v => R2.Adj (e2 u) (e2 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f2' : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e2.toEmbedding.trans f2
      have hR2'_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) => R2'.Adj (inl p.1) (inr p.2)).card =
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
        rw [← hR2_card]
        refine card_bij (fun p _ => (finCongr heq_a2.symm p.1, finCongr heq_b2.symm p.2))
          (fun _ h => by simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h)
          (fun _ _ _ _ h => Prod.ext ((finCongr heq_a2.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b2.symm).injective (congrArg Prod.snd h)))
          (fun q hq => ⟨((finCongr heq_a2.symm).symm q.1, (finCongr heq_b2.symm).symm q.2), by
            simp only [mem_filter, mem_univ, true_and] at hq ⊢
            change R2.Adj (inl (finCongr heq_a2.symm ((finCongr heq_a2.symm).symm q.1))) (inr (finCongr heq_b2.symm ((finCongr heq_b2.symm).symm q.2)))
            rw [(finCongr heq_a2.symm).apply_symm_apply, (finCongr heq_b2.symm).apply_symm_apply]; exact hq,
            Prod.ext ((finCongr heq_a2.symm).apply_symm_apply q.1) ((finCongr heq_b2.symm).apply_symm_apply q.2)⟩)
      exact build_R2_micro hm_lo hm_hi hd1_lo hd1_hi hd12 (by omega) hCB hFE hCC hTM hSC
        hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 hd12L hd12R hNM2 (R := R2') f2'
        (fun u v h => by have := hR2_bip (e2 u) (e2 v) h; cases u <;> cases v <;> exact this)
        (fun k hkm hcyc => hex3 ⟨k, hkm, hcyc.trans ⟨⟨⟨e2, fun h => h⟩, e2.injective⟩⟩⟩)
        (fun v => by have := hf2_side (e2 v); cases v <;> exact this)
        (fun u v => hf2_adj (e2 u) (e2 v))
        (fun x => hf2L_sub (finCongr heq_a2.symm x)) (fun y => hf2R_sub (finCongr heq_b2.symm y))
        (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf2L_surj x0 hx0; refine ⟨(finCongr heq_a2.symm).symm x, ?_⟩; change f2 (inl (finCongr heq_a2.symm ((finCongr heq_a2.symm).symm x))) = inl x0; rwa [(finCongr heq_a2.symm).apply_symm_apply])
        (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf2R_surj y0 hy0; refine ⟨(finCongr heq_b2.symm).symm y, ?_⟩; change f2 (inr (finCongr heq_b2.symm ((finCongr heq_b2.symm).symm y))) = inr y0; rwa [(finCongr heq_b2.symm).apply_symm_apply])
        hR2'_card
  · left
    let e1 : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ≃ (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) :=
      Equiv.sumCongr (finCongr heq_a1.symm) (finCongr heq_b1.symm)
    let R1' : SG (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) :=
      { Adj := fun u v => R1.Adj (e1 u) (e1 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
    let f1' : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
      e1.toEmbedding.trans f1
    have hR1'_card : (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) => R1'.Adj (inl p.1) (inr p.2)).card =
        (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∉ C1.lSet ∧ p.2 ∉ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
      rw [← hR1_card]
      refine card_bij (fun p _ => (finCongr heq_a1.symm p.1, finCongr heq_b1.symm p.2))
        (fun _ h => by simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h)
        (fun _ _ _ _ h => Prod.ext ((finCongr heq_a1.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b1.symm).injective (congrArg Prod.snd h)))
        (fun q hq => ⟨((finCongr heq_a1.symm).symm q.1, (finCongr heq_b1.symm).symm q.2), by
          simp only [mem_filter, mem_univ, true_and] at hq ⊢
          change R1.Adj (inl (finCongr heq_a1.symm ((finCongr heq_a1.symm).symm q.1))) (inr (finCongr heq_b1.symm ((finCongr heq_b1.symm).symm q.2)))
          rw [(finCongr heq_a1.symm).apply_symm_apply, (finCongr heq_b1.symm).apply_symm_apply]; exact hq,
          Prod.ext ((finCongr heq_a1.symm).apply_symm_apply q.1) ((finCongr heq_b1.symm).apply_symm_apply q.2)⟩)
    exact build_R1_micro hm_lo hm_hi hd1_lo hd1_hi hCC hTM hSC
      hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 (R := R1') f1'
      (fun u v h => by have := hR1_bip (e1 u) (e1 v) h; cases u <;> cases v <;> exact this)
      (fun k hkm hcyc => hex2 ⟨k, hkm, hcyc.trans ⟨⟨⟨e1, fun h => h⟩, e1.injective⟩⟩⟩)
      (fun v => by have := hf1_side (e1 v); cases v <;> exact this)
      (fun u v => hf1_adj (e1 u) (e1 v))
      (fun x => hf1L_sub (finCongr heq_a1.symm x)) (fun y => hf1R_sub (finCongr heq_b1.symm y))
      (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf1L_surj x0 hx0; refine ⟨(finCongr heq_a1.symm).symm x, ?_⟩; change f1 (inl (finCongr heq_a1.symm ((finCongr heq_a1.symm).symm x))) = inl x0; rwa [(finCongr heq_a1.symm).apply_symm_apply])
      (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf1R_surj y0 hy0; refine ⟨(finCongr heq_b1.symm).symm y, ?_⟩; change f1 (inr (finCongr heq_b1.symm ((finCongr heq_b1.symm).symm y))) = inr y0; rwa [(finCongr heq_b1.symm).apply_symm_apply])
      hR1'_card

end Erdos556EvenH4R1H3R1H3R1H3R1H1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 :=
  Erdos556EvenH4R1H3R1H3R1H3R1H1.setup_micro
