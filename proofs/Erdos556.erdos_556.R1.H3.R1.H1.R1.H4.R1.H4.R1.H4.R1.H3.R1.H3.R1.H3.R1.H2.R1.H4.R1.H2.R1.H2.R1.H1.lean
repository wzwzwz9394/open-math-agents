import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Erdős 556, residual three-cycle verifier: m = 35, offsets (1,1,2), 0 ≤ W₁ ≤ 12.
2535 triples. 2066 direct, 455 plain-cap and 14 window-cap checks; multiplier 1000.

To avoid recomputing divisor minima inside the greedy clique scan we tabulate
κ and interval partitions on [0,18], proving both functions equal to the
originals (with a fallback elsewhere). A second table records the output of
the scan on the triples that need it. We also precompute the trade-off curves
and the chord bounds.
All lookups are proved equal to the parent's definitions before use.

The private arithmetic below is adapted from the imported reduction
(Apache-2.0; the scan and the final check are parameterized here):
https://github.com/lefttosolve2/open-math-agents/blob/3c273944e25a16b7c52d57aca957114dfb2ac7ec/reductions/Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean
-/
namespace OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1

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


private def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

private def eC1C2EqualW (m d W1 W2 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    let base :=
      if L % 4 = 0 then (L * L) / 2
      else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2
      else ((L - 2) * (L - 2)) / 2
    if L % 2 = 1 then
      let M := (L - 1) / 2
      let wmin := min W1 W2
      min base (2 * max (h41cPrimeCaseA L) (M * M - (M - wmin) * (M - wmin)))
    else base
  else eC1C2EqualGen m d

private def eC1C2Base (m d1 d2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (2 * L2 * dCSharp m d1)
    (L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
  if d1 = d2 then
    if d1 = 1 then
      let eq1 :=
        if L1 % 4 = 0 then (L1 * L1) / 2
        else if L1 % 2 = 1 then ((L1 - 1) * (L1 - 1)) / 2
        else ((L1 - 2) * (L1 - 2)) / 2
      min b0 eq1
    else min b0 (eC1C2EqualGen m d1)
  else
    let H := m - 1
    let z0 := if L1 % 2 = 0 then 2 else 1
    if 4 < H then
      let b1 := min b0 (2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H))
      let b2 :=
        if d1 = 1 ∧ d2 = 2 ∧ 3 ≤ H - 1 then
          min b1 (2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H))
        else b1
      if d1 = 1 ∧ d2 = 3 ∧ 4 ≤ H - 1 then
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        min b2 (2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))
      else b2
    else b0

private def e12EdgeBound (e12B : ℕ → ℕ → ℕ → ℕ) (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (e12B m d1 d2) (2 * L2 * W1)
  if d1 = d2 then min b0 (min (2 * L1 * W2) (eC1C2EqualW m d1 W1 W2)) else b0

private def eC21_35 (m d W0 : ℕ) : ℕ :=
  if m = 21 ∧ d = 1 ∧ W0 = 10 then 180
  else if m = 23 ∧ d = 1 ∧ W0 = 8 then 252
  else if m = 23 ∧ d = 1 ∧ W0 = 9 then 248
  else if m = 23 ∧ d = 1 ∧ W0 = 10 then 236
  else if m = 23 ∧ d = 1 ∧ W0 = 11 then 193
  else if m = 23 ∧ d = 1 ∧ W0 = 12 then 168
  else chordBound m d W0

private def e12_21_35 (m d1 d2 : ℕ) : ℕ :=
  if m = 22 ∧ d1 = 1 ∧ d2 = 2 then 236
  else if m = 23 ∧ d1 = 1 ∧ d2 = 2 then 260
  else if m = 24 ∧ d1 = 1 ∧ d2 = 2 then 288
  else if m = 27 ∧ d1 = 1 ∧ d2 = 2 then 348
  else eC1C2Base m d1 d2

private def gapBound (L d k s1 : ℕ) : ℕ :=
  let n2 := (s1 + 1) / 2
  if L < (s1 - n2) + n2 * (d + 2) then 0 else
  let b1 := alphaIv (L - (s1 - n2) - (n2 - 1) * (d + 2) - k) d
  if k ≤ 2 * d + 2 ∧ 2 ≤ s1 then
    if d + 2 ≤ k then max b1 ((2 * (L - s1) - 2 * n2 * (k - d - 2)) / (d + 3))
    else max b1 ((2 * (L - s1) + 2 * (min s1 ((L - s1) / (d + 1))) * (d + 2 - k)) / (d + 3))
  else b1

private def tradeT (m d k s : ℕ) : ℕ :=
  let L := m + d
  if s = 0 then dCSharp m d
  else if dCSharp m d < s ∨ L ≤ k then 0
  else
    let b0 := min (dCSharp m d) (gapBound L d k s)
    let b1 := if 2 * d + 3 ≤ k ∧ k < L then min b0 ((2 * (L + 2 * d + 3 - k)) / (d + 3) - s) else b0
    let b2 := if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then min b1 ((2 * L - (k - d) * s) / (d + 3)) else b1
    if d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L then min b2 (L - k + 2 + L / (k - 1) - 2 * s) else b2

private def symStep (dmax : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (dmax + 1)).map fun s1 =>
    if s1 = 0 then dmax
    else
      let hi := f.getD s1 0
      ((List.range hi).map (fun j => j + 1)).foldl
        (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0

private def getF (m d k : ℕ) (y0_del : Bool) : List ℕ :=
  let L := m + d
  let dmax := dCSharp m d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  symStep dmax (symStep dmax f0)

private def m0OfF (f : List ℕ) (W : ℕ) : ℕ :=
  let Whi := min W (f.length - 1)
  ((List.range (Whi + 1)).find? (fun M0 =>
    (List.range (Whi - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0)))).elim Whi id

private def excOfF (f : List ℕ) (W deg_pen : ℕ) : ℕ × ℕ :=
  let M0 := m0OfF f W
  let Whi := min W (f.length - 1)
  let best :=
    (List.range (Whi - M0)).foldl (fun acc j =>
      let w := M0 + 1 + j
      let fw := f.getD w 0
      let val := (w - M0) - deg_pen * (M0 - fw)
      max acc val) 0
  (M0, best)

private def insertSortedNat (x : ℕ) (l : List ℕ) : List ℕ :=
  (l.foldr (fun h (acc : List ℕ × List ℕ) =>
    if x < h then (x :: h :: acc.2, h :: acc.2)
    else if x = h then (h :: acc.2, h :: acc.2)
    else (h :: acc.1, h :: acc.2)) ([x], [])).1

private def sortDedupNat (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

private def mkIntervals (W : ℕ) (pts : List ℕ) : List (ℕ × ℕ) :=
  let st := pts.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
    if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) (1, [(0, 0)])
  if st.1 ≤ W then st.2 ++ [(st.1, W)] else st.2

private def kneserIntervals (m d W : ℕ) : List (ℕ × ℕ) :=
  if W = 0 then [(0, 0)]
  else if W ≤ 8 then (0, 0) :: (List.range W).map (fun j => (j + 1, j + 1))
  else
    let L := m + d
    let jumps := (List.range (W - 1)).filterMap fun j =>
      let w := j + 2
      if kappaWin m d (w - 1) (w - 1) + 3 ≤ kappaWin m d w w then some (w - 1) else none
    let base1 := [L / 4, L / 3, (2 * L) / 5, (3 * L) / 7, W - 4, W - 2, W - 1, W] ++ jumps
    let pts1 := sortDedupNat (base1.filter fun x => decide (1 ≤ x ∧ x ≤ W))
    let pts :=
      if pts1.length ≤ 7 then pts1
      else
        let base2 := [L / 4, L / 3, (2 * L) / 5, W - 3, W - 1, W] ++ jumps.take 3
        let must := (sortDedupNat (base2.filter fun x => decide (1 ≤ x ∧ x ≤ W))).take 7
        sortDedupNat (must ++ [W])
    mkIntervals W pts

private def epsAllpairsTop1 (delta u_min a_max y_max : ℕ) : ℕ :=
  ([0, 1].flatMap fun eA =>
    [0, 1].flatMap fun eY =>
      let e := eA + eY
      if e = 0 then []
      else
        let y_lo := max 1 (delta - eY); let y_hi := y_max - eY
        let a_lo := max 1 (delta - eA); let a_hi := a_max - eA
        if y_hi < y_lo ∨ a_hi < a_lo then []
        else
          [a_lo, a_hi].flatMap fun a =>
            [y_lo, y_hi].map fun y =>
              let n1 := a + y
              if n1 ≤ 1 then 0
              else
                let lhs := 1000 * (eA * y + eY * a + eA * eY)
                let base := e * u_min
                if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0).foldl max 0

/- Cache both the base point of the trade-off curve and its excess at
   penalty k. Both quantities depend only on the offset, k and one weight,
   not on the other two weights. Each record is two five-bit naturals. -/
private abbrev Curve := ℕ → ℕ → ℕ → ℕ → ℕ × ℕ

private def curve (m d k w : ℕ) := excOfF (getF m d k false) w k

private def points : Nat := 0x80200802008020080200802008020080100000000000000200802008020080200802008020080200400000000000000802008020080200802008020080200801000000000000002008020080200802008020080200802004000000000000088220882208822088220882208822008010000000000000421084210842108421084210842088020040000000000001084210842108421084210842108220080100000000000004210842108421084210842108420880200400000000000000c0300c0300c0300c0300c0300c030080100000000000002308c2308c2308c2308c2308c2300c0200400000000000001004010040100401004010040100300801000000000000004010040100401004010040100400c0200400000000000001004010040100401004010040100300801000000000000004010040100401004010040100400c0200400000000000009024090240902409024090240100300801000000000000044110441104411044110440900400c0200400000000000011044110441104411044110240100300801000000000000044110441104411044110440900400c0200400000000000001405014050140501405014050100300801000000000000025094250942509425094250140400c0200400000000000001806018060180601806018050100300801000000000000006018060180601806018060140400c0200400000000000001806018060180601806018050100300801000000000000006018060180601806018060140400c0200400000000000009826098260982609826018050100300801000000000000046118461184611846098060140400c0200400000000000011846118461184611826018050100300801000000000000046118461184611846098060140400c020040000000000000200802008020080200701805010030080100000000000000902409024090240801c060140400c020040000000000000280a0280a028090200701805010030080100000000000002c0b00c02c0a0240801c060140400c020040000000000000380d0300b028090200701805010030080100000000000000e0340c02c0a0240801c060140400c020040000000000000380d0300b02809020070180501003008010002108421084210842108421084210842108421084210040000802008020080200802008020080200802008020080100002008020080200802008020080200802008020080200400008020080200802008020080200802008020080200801000220882208822088220882208822088220882208802004001084210842108421084210842108421084210822008010004210842108421084210842108421084210842088020040000c0300c0300c0300c0300c0300c0300c0300c03008010002308c2308c2308c2308c2308c2308c2308c2300c0200400010040100401004010040100401004010040100300801000040100401004010040100401004010040100400c0200400010040100401004010040100401004010040100300801000240902409024090240902409024090240900400c0200400110441104411044110441104411044110240100300801000441104411044110441104411044110440900400c0200400014050140501405014050140501405014050100300801000250942509425094250942509425094250140400c0200400018060180601806018060180601806018050100300801000060180601806018060180601806018060140400c0200400018060180601806018060180601806018050100300801000260982609826098260982609826098060140400c0200400118461184611846118461184611826018050100300801000461184611846118461184611846098060140400c020040001c0701c0701c0701c0701c0701c070180501003008010002709c2709c2709c2709c2709c2701c060140400c020040002008020080200802008020080200701805010030080100008020080200802008020080200801c060140400c0200400020080200802008020080200802007018050100300801000280a0280a0280a0280a0280a00801c060140400c02004001204812048120481204812028020070180501003008010000a0280a0280a0280a0280a0240801c060140400c02004000300c0300c0300c0300b0280902007018050100300801000120441003c0e0340c02c0a0240801c060140400c0200400048110400f0380d0300b0280902007018050100300801000120441003c0e0340c02c0a0240801c060140400c0200400

private def decode (j k w : ℕ) : ℕ × ℕ :=
  let z := Nat.shiftRight points (10 * (((j - 1) * 35 + k) * 19 + w))
  (Nat.land z 31, Nat.land (Nat.shiftRight z 5) 31)

private def fastCurve (m j k w : ℕ) :=
  if m = 35 ∧ 1 ≤ j ∧ j ≤ 2 ∧ k < 35 ∧ w ≤ dCSharp m j then decode j k w
  else curve m j k w

private def accurateRows (j : ℕ) :=
  (List.range 35).all fun k => (List.range (dCSharp 35 j + 1)).all fun w =>
    decide (decode j k w = curve 35 j k w)

set_option maxHeartbeats 0 in
private theorem rows_ok (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 2) : accurateRows j = true := by
  interval_cases j <;> decide +kernel

private theorem curve_eq : fastCurve = curve := by
  funext m j k w
  unfold fastCurve
  split
  · next h =>
      obtain ⟨rfl,hl,hu,hk,hw⟩ := h
      have row := List.all_eq_true.mp (rows_ok j hl hu) k (List.mem_range.mpr hk)
      exact of_decide_eq_true (List.all_eq_true.mp row w (List.mem_range.mpr (Nat.lt_succ_of_le hw)))
  · rfl

private def checkTcoresR3 (p : Curve) (m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto : ℕ) : Bool :=
  let n_max := aR + yR
  let checkNoPeel (n_lo n_hi deg_lim : ℕ) : Bool :=
    if n_hi < n_lo then true
    else
      let p1_hi := min (2 * deg_lim) n_hi
      let ok1 := if n_lo ≤ p1_hi then
        [n_lo, p1_hi].all fun n =>
          decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
        else true
      let p2_lo := max n_lo (2 * deg_lim)
      let ok2 := if p2_lo ≤ n_hi then
        ([p2_lo, n_hi].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
        ([p2_lo, n_hi].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
        else true
      ok1 && ok2
  if yR < t_auto then checkNoPeel (2 * delta) n_max yR
  else
    let ts := (List.range (yR + 1 - t_auto)).map (fun j => t_auto + j)
    let wsScan := ts.foldl (fun (st : ℕ × List ℕ) t =>
      let w1 := (p m d1 (t - 1) W1).1
      let w2 := (p m d2 (t - 1) W2).1
      let w3 := (p m d3 (t - 1) W3).1
      let cw := min st.1 (w1 + w2 + w3)
      (cw, st.2 ++ [cw])) (W, [])
    let ws := wsScan.2
    let deg0 := t_auto - 1
    if !checkNoPeel (2 * delta) n_max deg0 then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        let s_lo := 2 * tr
        if n_max < s_lo then true
        else
          let deg_top := if r = K_lay then yR else ts.getD (r + 1) 0 - 1
          let mb := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
          let bad_below := (List.range r).foldl (fun acc j =>
            let prev := if j = 0 then W else ws.getD (j - 1) W
            acc + 6 * (prev - ws.getD j W)) 0
          let e1 := p m d1 (tr - 1) W1
          let e2 := p m d2 (tr - 1) W2
          let e3 := p m d3 (tr - 1) W3
          let tot_M0 := e1.1 + e2.1 + e3.1
          let tot_ex := 2 * (e1.2 + e2.2 + e3.2)
          let n_cap := if 0 < deg_top then deg_top + (aR * yR) / deg_top else n_max + 1
          let rawCuts := [s_lo, n_max, n_max + 1]
            ++ (if s_lo < 2 * deg_top ∧ 2 * deg_top ≤ n_max then [2 * deg_top] else [])
            ++ (if s_lo < n_cap ∧ n_cap ≤ n_max then [n_cap] else [])
          let cuts := sortDedupNat rawCuts
          (List.range (cuts.length - 1)).all fun ci =>
            let nlo := cuts.getD ci 0
            let nhi := cuts.getD (ci + 1) 0 - 1
            if nhi < nlo then true
            else
              let ePiece (n : ℕ) : ℕ :=
                if nhi ≤ 2 * deg_top then (n * n) / 4
                else if n_cap ≤ nlo then aR * yR
                else deg_top * (n - deg_top)
              let pieceOk (w_sl w_co : ℕ) : Bool :=
                [nlo, nhi].all fun n =>
                  let vh := 1000 * ePiece n + lam * (w_sl * n + w_co)
                  decide (vh < C * (n - 1)) &&
                  if n < n_max then
                    decide (vh + mb + lam * bad_below < C * n) &&
                    decide (vh + mb * (n_max - n) + lam * bad_below < C * (n_max - 1))
                  else true
              pieceOk W 0 || pieceOk tot_M0 tot_ex

private def runR3Aux (p : Curve) (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) : Bool :=
  (fuel.repeat (fun (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) => fun C W W1 W2 W3 =>
    if C ≤ lam * W + 1000 then false
    else
      let u_min := C - lam * W
      let delta := u_min / 1000 + 1
      if yR < delta then true
      else
        let t_auto := max delta ((aR + 2) / 2)
        if checkTcoresR3 p m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
        else if delta < 2 then false
        else
          let wn1 := (p m d1 (delta - 1) W1).1
          let wn2 := (p m d2 (delta - 1) W2).1
          let wn3 := (p m d3 (delta - 1) W3).1
          let drop1 := W1 - wn1; let drop2 := W2 - wn2; let drop3 := W3 - wn3
          let bestDrop := max drop1 (max drop2 drop3)
          if bestDrop = 0 then false
          else
            let tup :=
              if bestDrop = drop1 then (wn1, W2, W3)
              else if bestDrop = drop2 then (W1, wn2, W3)
              else (W1, W2, wn3)
            let W1' := tup.1; let W2' := tup.2.1; let W3' := tup.2.2
            let W' := min W (W1' + W2' + W3')
            let e1 := epsAllpairsTop1 delta u_min aR yR
            if C ≤ e1 then false
            else ih (C - e1) W' W1' W2' W3')
    (fun _ _ _ _ _ => false)) C W W1 W2 W3

private def scanCap (κ : ℕ → ℕ → ℕ → ℕ → ℕ) (iv : ℕ → ℕ → ℕ → List (ℕ × ℕ)) (m d1 d2 d3 W0 W1 W2 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := iv m d1 W0
  let ivs1 := iv m d2 W1
  let ivs2 := iv m d3 W2
  let scan := ivs0.foldl (fun (st0 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p0 =>
    let k0 := if 1 ≤ p0.1 then κ m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st1 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p1 =>
      let k1 := if 1 ≤ p1.1 then κ m d2 p1.1 p1.1 else 0
      let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
      ivs2.foldl (fun (st2 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p2 =>
        let k2 := if 1 ≤ p2.1 then κ m d3 p2.1 p2.1 else 0
        if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
          (st2.1, (p0, p1, p2) :: st2.2)
        else
          (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.1.2 + c.2.1.2 + c.2.2.2)
  let conf (c c2 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧
      B < κ m d1 c.1.1 c2.1.1 + κ m d2 c.2.1.1 c2.2.1.1) ||
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < κ m d1 c.1.1 c2.1.1 + κ m d3 c.2.2.1 c2.2.2.1) ||
    decide (1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < κ m d2 c.2.1.1 c2.2.1.1 + κ m d3 c.2.2.1 c2.2.2.1)
  let cliques : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
        if cl.all (fun c2 => conf c c2) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1 + W2) W_cap, 2 * ex_side)

private def verify (kn : ℕ × ℕ) (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (p : Curve) (wit : Option (Bool × ℕ)) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  wit.elim
    (decide (eFixed + E_R + nR * (W1 + W2 + W3) < target) ||
     decide (eFixed + kn.2 + E_R + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2
      let Wcap := if useKn then kn.1 else W1 + W2 + W3
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_R
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
        let C := max c1 c2
        0 < C && runR3Aux p m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3

/- The contribution of one cycle only uses one of the three weights.
   Avoid repeating its minimization when varying the other weights. -/
private def chords : Nat := 0x41d486e1e78425099e789e2789e2789e2789e2789e2789e201872349265b9aa769fe85a2288a2288a2288a2288a2288

private def costAt (j a : ℕ) :=
  Nat.land (Nat.shiftRight chords (10 * ((j - 1) * 19 + a))) 1023

private def cost (m j a : ℕ) :=
  if m = 35 ∧ 1 ≤ j ∧ j ≤ 2 ∧ a < 19 then costAt j a else eC21_35 m j a

set_option maxHeartbeats 0 in
private theorem cost_eq : cost = eC21_35 := by
  have columns : (List.range 2).all (fun k => (List.range 19).all fun w =>
      decide (costAt (k+1) w = eC21_35 35 (k+1) w)) = true := by decide +kernel
  funext m j a
  unfold cost
  split
  · next h =>
      obtain ⟨rfl,hl,hu,ha⟩ := h
      have hs := List.all_eq_true.mp columns (j-1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hl] at hs
      exact of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr ha))
  · rfl

private def fixed (g : ℕ → ℕ → ℕ → ℕ) (m d a b c : ℕ) :=
  g m 1 a + g m 1 b + g m d c +
    e12EdgeBound e12_21_35 m 1 1 a b + e12EdgeBound e12_21_35 m 1 d a c + e12EdgeBound e12_21_35 m 1 d b c

private def windows : Nat := 0x82082082082082082082082082002082082082082082082082082080082082082082082082082082082002082082082082082082082082080082082059551349140f38d30b28902082081551349140f38d30b28920082082051349140f38d30b28920702082081349140f38d30b28920718082082049140f38d30b28920718502082081140f38d30b28920718510082082040f38d30b28920718510302082080f38d30b28920718510308082082038d30b28920718510308102082080d30b28920718510308100082082030b28920718510308100002082080b2892071851030810000008208202892071851030810000000208208092071851030810000000000000000000000000000000000000186186186175d741041041038e3806186186185d759041041040e38d01861861861451441041040c30c3006186175d751451041038e30b2cb0186185d659451241040e38c2ca28061861759551349040f38d30b2890175d451450a28a28a28a2892082005d751451328a28a28a28a24820701759451248a28a28a28a28820618041041041028a28820820820618501041041040a28a20820820618410041041040f28a28820820718510301041038e38a28a20820514410308041040e38d28a28820714510308101040c30c30924820618410308100038e30b2cb20820618510308100000e38c2ca28820618410308100000038d30b289207185103081000000000000000000000000000000000000

private def pieces : List (List (ℕ × ℕ)) :=
  [[(0, 0)],
   [(0, 0), (1, 1)],
   [(0, 0), (1, 1), (2, 2)],
   [(0, 0), (1, 1), (2, 2), (3, 3)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8)],
   [(0, 0), (1, 5), (6, 6), (7, 7), (8, 8), (9, 9)],
   [(0, 0), (1, 6), (7, 8), (9, 9), (10, 10)],
   [(0, 0), (1, 6), (7, 7), (8, 9), (10, 10), (11, 11)],
   [(0, 0), (1, 6), (7, 8), (9, 9), (10, 10), (11, 11), (12, 12)],
   [(0, 0), (1, 6), (7, 9), (10, 11), (12, 12), (13, 13)],
   [(0, 0), (1, 6), (7, 9), (10, 10), (11, 12), (13, 13), (14, 14)],
   [(0, 0), (1, 6), (7, 9), (10, 11), (12, 12), (13, 13), (14, 14), (15, 15)],
   [(0, 0), (1, 6), (7, 9), (10, 12), (13, 14), (15, 15), (16, 16)],
   [(0, 0), (1, 6), (7, 9), (10, 12), (13, 14), (15, 16), (17, 17)],
   [(0, 0), (1, 6), (7, 9), (10, 12), (13, 14), (15, 15), (16, 17), (18, 18)],
   [(0, 0)],
   [(0, 0), (1, 1)],
   [(0, 0), (1, 1), (2, 2)],
   [(0, 0), (1, 1), (2, 2), (3, 3)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)],
   [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8)],
   [(0, 0), (1, 5), (6, 7), (8, 8), (9, 9)],
   [(0, 0), (1, 6), (7, 8), (9, 9), (10, 10)],
   [(0, 0), (1, 7), (8, 9), (10, 10), (11, 11)],
   [(0, 0), (1, 8), (9, 9), (10, 10), (11, 11), (12, 12)],
   [(0, 0), (1, 9), (10, 11), (12, 12), (13, 13)],
   [(0, 0), (1, 9), (10, 10), (11, 12), (13, 13), (14, 14)],
   [(0, 0), (1, 9), (10, 11), (12, 12), (13, 13), (14, 14), (15, 15)],
   [(0, 0), (1, 9), (10, 12), (13, 14), (15, 15), (16, 16)],
   [(0, 0), (1, 9), (10, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17)],
   [(0, 0), (1, 9), (10, 12), (13, 14), (15, 15), (16, 16), (17, 17), (18, 18)]]

private def lookup (d x y : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight windows (6 * ((d - 1) * 361 + x * 19 + y))) 63

private def parts (d x : ℕ) := pieces.getD ((d - 1) * 19 + x) []

private def cached (m d x y : ℕ) :=
  if m = 35 ∧ 1 ≤ d ∧ d ≤ 2 ∧ x ≤ 18 ∧ y ≤ 18 then lookup d x y
  else kappaWin m d x y

private def cut (m d x : ℕ) :=
  if m = 35 ∧ 1 ≤ d ∧ d ≤ 2 ∧ x ≤ 18 then parts d x
  else kneserIntervals m d x

private theorem grid {n : ℕ} {p : ℕ → Bool}
    (h : (List.range (n+1)).all p = true) (i : ℕ) (hi : i ≤ n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

private def valid (k : ℕ) : Bool :=
  (List.range 19).all fun x =>
    decide (parts k x = kneserIntervals 35 k x) &&
    (List.range 19).all fun y => decide (lookup k x y = kappaWin 35 k x y)

set_option maxHeartbeats 0 in
private theorem checked (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 2) : valid k = true := by
  interval_cases k <;> decide +kernel

private theorem cached_eq : cached = kappaWin := by
  funext m k x y
  unfold cached
  split
  · next h =>
      obtain ⟨rfl, hl, hu, hx, hy⟩ := h
      have row := grid (n := 18) (checked k hl hu) x hx
      exact of_decide_eq_true (grid (n := 18) (Bool.and_eq_true_iff.mp row).2 y hy)
  · rfl

private theorem cut_eq : cut = kneserIntervals := by
  funext m k x
  unfold cut
  split
  · next h =>
      obtain ⟨rfl, hl, hu, hx⟩ := h
      have row := grid (n := 18) (checked k hl hu) x hx
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp row).1
  · rfl

private abbrev Entry := (ℕ × ℕ × ℕ) × ℕ × ℕ

private def slow (a b c : ℕ) := scanCap cached cut 35 1 1 2 a b c

private def memo (rows : List Entry) (a b c : ℕ) :=
  rows.foldr (fun e z => if e.1 = (a,b,c) then e.2 else z) (slow a b c)

private theorem extend {a b c : ℕ} {v : ℕ × ℕ} {rows : List Entry}
    (h : slow a b c = v) (ih : memo rows = slow) :
    memo (((a,b,c),v) :: rows) = slow := by
  funext x y z
  change (if (a,b,c) = (x,y,z) then v else memo rows x y z) = slow x y z
  rw [ih]
  split
  · next he =>
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
      exact h.symm
  · rfl

private def entries : List Entry :=
  [((11,17,13),36,10),
   ((11,17,14),37,10),
   ((11,18,12),35,14),
   ((11,18,13),36,14),
   ((11,18,14),37,12),
   ((12,16,13),37,8),
   ((12,16,14),38,8),
   ((12,17,12),36,10),
   ((12,17,13),37,10),
   ((12,17,14),38,10),
   ((12,18,11),35,12),
   ((12,18,12),36,12),
   ((12,18,13),37,12),
   ((12,18,14),38,12)]

/- Keep the independently kernel-checked computations in one proof so the
   kernel can release intermediate state without scheduling one task per row. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem accurate : memo entries = slow := by
  have cap_0 : slow 11 17 13 = (36,10) := by decide +kernel
  have cap_1 : slow 11 17 14 = (37,10) := by decide +kernel
  have cap_2 : slow 11 18 12 = (35,14) := by decide +kernel
  have cap_3 : slow 11 18 13 = (36,14) := by decide +kernel
  have cap_4 : slow 11 18 14 = (37,12) := by decide +kernel
  have cap_5 : slow 12 16 13 = (37,8) := by decide +kernel
  have cap_6 : slow 12 16 14 = (38,8) := by decide +kernel
  have cap_7 : slow 12 17 12 = (36,10) := by decide +kernel
  have cap_8 : slow 12 17 13 = (37,10) := by decide +kernel
  have cap_9 : slow 12 17 14 = (38,10) := by decide +kernel
  have cap_10 : slow 12 18 11 = (35,12) := by decide +kernel
  have cap_11 : slow 12 18 12 = (36,12) := by decide +kernel
  have cap_12 : slow 12 18 13 = (37,12) := by decide +kernel
  have cap_13 : slow 12 18 14 = (38,12) := by decide +kernel
  unfold entries
  exact extend cap_0 (extend cap_1 (extend cap_2 (extend cap_3 (extend cap_4 (extend cap_5 (extend cap_6 (extend cap_7 (extend cap_8 (extend cap_9 (extend cap_10 (extend cap_11 (extend cap_12 (extend cap_13 (rfl))))))))))))))

private def checkWith (p : Curve) (g : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ × ℕ) (a b c : ℕ) :=
  verify (f a b c) 35 1 1 2 (fixed g 35 2 a b c) a b c p

private def check := checkWith fastCurve cost


private def witness (a b c : ℕ) : Option (Bool × ℕ) :=
  if fixed cost 35 2 a b c + 870 + 59 * (a+b+c) < 6394 then none else
  some (entries.any (fun e => e.1 == (a,b,c)), 1000)

/- Radix 19 for b and 15 for c. Skip precisely the out-of-order triples. -/
private def hit (a b c : ℕ) : Bool :=
  decide (b < a ∨ (1 = 2 ∧ c < b)) ||
  check (memo entries) a b c (witness a b c)

private def test (i : ℕ) := hit (i / 285) (i / 15 % 19) (i % 15)

private def segment (lo n : ℕ) : Bool :=
  (List.range (n+1)).all fun j => test (lo+j)

private def Covered (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i ≤ hi → test i = true

private theorem run {lo n : ℕ} (h : segment lo n = true) : Covered lo (lo+n) := by
  intro i hl hu
  have ht := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using ht

private theorem combine {l j u : ℕ} (hl : Covered l j) (hr : Covered (j+1) u) : Covered l u := by
  intro i h₁ h₂
  by_cases t : i ≤ j
  · exact hl i h₁ t
  · exact hr i (by omega) h₂

/- Keep the independently kernel-checked computations in one proof so the
   kernel can release intermediate state without scheduling one task per row. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem complete : Covered 0 3704 := by
  have part0 : segment 0 64 = true := by decide +kernel
  have part1 : segment 65 64 = true := by decide +kernel
  have part2 : segment 130 64 = true := by decide +kernel
  have part3 : segment 195 64 = true := by decide +kernel
  have part4 : segment 260 79 = true := by decide +kernel
  have part5 : segment 340 64 = true := by decide +kernel
  have part6 : segment 405 64 = true := by decide +kernel
  have part7 : segment 470 64 = true := by decide +kernel
  have part8 : segment 535 94 = true := by decide +kernel
  have part9 : segment 630 64 = true := by decide +kernel
  have part10 : segment 695 64 = true := by decide +kernel
  have part11 : segment 760 64 = true := by decide +kernel
  have part12 : segment 825 108 = true := by decide +kernel
  have part13 : segment 934 64 = true := by decide +kernel
  have part14 : segment 999 64 = true := by decide +kernel
  have part15 : segment 1064 64 = true := by decide +kernel
  have part16 : segment 1129 108 = true := by decide +kernel
  have part17 : segment 1238 64 = true := by decide +kernel
  have part18 : segment 1303 64 = true := by decide +kernel
  have part19 : segment 1368 108 = true := by decide +kernel
  have part20 : segment 1477 87 = true := by decide +kernel
  have part21 : segment 1565 64 = true := by decide +kernel
  have part22 : segment 1630 64 = true := by decide +kernel
  have part23 : segment 1695 108 = true := by decide +kernel
  have part24 : segment 1804 64 = true := by decide +kernel
  have part25 : segment 1869 64 = true := by decide +kernel
  have part26 : segment 1934 108 = true := by decide +kernel
  have part27 : segment 2043 108 = true := by decide +kernel
  have part28 : segment 2152 51 = true := by decide +kernel
  have part29 : segment 2204 25 = true := by decide +kernel
  have part30 : segment 2230 12 = true := by decide +kernel
  have part31 : segment 2243 12 = true := by decide +kernel
  have part32 : segment 2256 8 = true := by decide +kernel
  have part33 : segment 2265 13 = true := by decide +kernel
  have part34 : segment 2279 108 = true := by decide +kernel
  have part35 : segment 2388 55 = true := by decide +kernel
  have part36 : segment 2444 14 = true := by decide +kernel
  have part37 : segment 2459 13 = true := by decide +kernel
  have part38 : segment 2473 12 = true := by decide +kernel
  have part39 : segment 2486 12 = true := by decide +kernel
  have part40 : segment 2499 4 = true := by decide +kernel
  have part41 : segment 2504 12 = true := by decide +kernel
  have part42 : segment 2517 11 = true := by decide +kernel
  have part43 : segment 2529 4 = true := by decide +kernel
  have part44 : segment 2534 11 = true := by decide +kernel
  have part45 : segment 2546 10 = true := by decide +kernel
  have part46 : segment 2557 4 = true := by decide +kernel
  have part47 : segment 2562 108 = true := by decide +kernel
  have part48 : segment 2671 42 = true := by decide +kernel
  have part49 : segment 2714 12 = true := by decide +kernel
  have part50 : segment 2727 11 = true := by decide +kernel
  have part51 : segment 2739 4 = true := by decide +kernel
  have part52 : segment 2744 11 = true := by decide +kernel
  have part53 : segment 2756 10 = true := by decide +kernel
  have part54 : segment 2767 4 = true := by decide +kernel
  have part55 : segment 2772 9 = true := by decide +kernel
  have part56 : segment 2782 4 = true := by decide +kernel
  have part57 : segment 2787 8 = true := by decide +kernel
  have part58 : segment 2796 4 = true := by decide +kernel
  have part59 : segment 2801 8 = true := by decide +kernel
  have part60 : segment 2810 4 = true := by decide +kernel
  have part61 : segment 2815 4 = true := by decide +kernel
  have part62 : segment 2820 7 = true := by decide +kernel
  have part63 : segment 2828 4 = true := by decide +kernel
  have part64 : segment 2833 7 = true := by decide +kernel
  have part65 : segment 2841 4 = true := by decide +kernel
  have part66 : segment 2846 108 = true := by decide +kernel
  have part67 : segment 2955 56 = true := by decide +kernel
  have part68 : segment 3012 10 = true := by decide +kernel
  have part69 : segment 3023 4 = true := by decide +kernel
  have part70 : segment 3028 9 = true := by decide +kernel
  have part71 : segment 3038 4 = true := by decide +kernel
  have part72 : segment 3043 8 = true := by decide +kernel
  have part73 : segment 3052 4 = true := by decide +kernel
  have part74 : segment 3057 8 = true := by decide +kernel
  have part75 : segment 3066 4 = true := by decide +kernel
  have part76 : segment 3071 7 = true := by decide +kernel
  have part77 : segment 3079 4 = true := by decide +kernel
  have part78 : segment 3084 4 = true := by decide +kernel
  have part79 : segment 3089 6 = true := by decide +kernel
  have part80 : segment 3096 4 = true := by decide +kernel
  have part81 : segment 3101 6 = true := by decide +kernel
  have part82 : segment 3108 4 = true := by decide +kernel
  have part83 : segment 3113 4 = true := by decide +kernel
  have part84 : segment 3118 5 = true := by decide +kernel
  have part85 : segment 3124 4 = true := by decide +kernel
  have part86 : segment 3129 4 = true := by decide +kernel
  have part87 : segment 3134 108 = true := by decide +kernel
  have part88 : segment 3243 66 = true := by decide +kernel
  have part89 : segment 3310 4 = true := by decide +kernel
  have part90 : segment 3315 8 = true := by decide +kernel
  have part91 : segment 3324 4 = true := by decide +kernel
  have part92 : segment 3329 7 = true := by decide +kernel
  have part93 : segment 3337 4 = true := by decide +kernel
  have part94 : segment 3342 7 = true := by decide +kernel
  have part95 : segment 3350 4 = true := by decide +kernel
  have part96 : segment 3355 4 = true := by decide +kernel
  have part97 : segment 3360 6 = true := by decide +kernel
  have part98 : segment 3367 4 = true := by decide +kernel
  have part99 : segment 3372 5 = true := by decide +kernel
  have part100 : segment 3378 4 = true := by decide +kernel
  have part101 : segment 3383 4 = true := by decide +kernel
  have part102 : segment 3388 5 = true := by decide +kernel
  have part103 : segment 3394 4 = true := by decide +kernel
  have part104 : segment 3399 4 = true := by decide +kernel
  have part105 : segment 3404 4 = true := by decide +kernel
  have part106 : segment 3409 4 = true := by decide +kernel
  have part107 : segment 3414 4 = true := by decide +kernel
  have part108 : segment 3419 108 = true := by decide +kernel
  have part109 : segment 3528 79 = true := by decide +kernel
  have part110 : segment 3608 4 = true := by decide +kernel
  have part111 : segment 3613 7 = true := by decide +kernel
  have part112 : segment 3621 4 = true := by decide +kernel
  have part113 : segment 3626 6 = true := by decide +kernel
  have part114 : segment 3633 4 = true := by decide +kernel
  have part115 : segment 3638 4 = true := by decide +kernel
  have part116 : segment 3643 5 = true := by decide +kernel
  have part117 : segment 3649 4 = true := by decide +kernel
  have part118 : segment 3654 4 = true := by decide +kernel
  have part119 : segment 3659 4 = true := by decide +kernel
  have part120 : segment 3664 4 = true := by decide +kernel
  have part121 : segment 3669 4 = true := by decide +kernel
  have part122 : segment 3674 4 = true := by decide +kernel
  have part123 : segment 3679 4 = true := by decide +kernel
  have part124 : segment 3684 4 = true := by decide +kernel
  have part125 : segment 3689 4 = true := by decide +kernel
  have part126 : segment 3694 4 = true := by decide +kernel
  have part127 : segment 3699 4 = true := by decide +kernel
  have part128 : segment 3704 0 = true := by decide +kernel
  exact (combine (combine (combine (combine (combine (combine (combine (run part0) (run part1)) (combine (run part2) (run part3))) (combine (combine (run part4) (run part5)) (combine (run part6) (run part7)))) (combine (combine (combine (run part8) (run part9)) (combine (run part10) (run part11))) (combine (combine (run part12) (run part13)) (combine (run part14) (run part15))))) (combine (combine (combine (combine (run part16) (run part17)) (combine (run part18) (run part19))) (combine (combine (run part20) (run part21)) (combine (run part22) (run part23)))) (combine (combine (combine (run part24) (run part25)) (combine (run part26) (run part27))) (combine (combine (run part28) (run part29)) (combine (run part30) (run part31)))))) (combine (combine (combine (combine (combine (run part32) (run part33)) (combine (run part34) (run part35))) (combine (combine (run part36) (run part37)) (combine (run part38) (run part39)))) (combine (combine (combine (run part40) (run part41)) (combine (run part42) (run part43))) (combine (combine (run part44) (run part45)) (combine (run part46) (run part47))))) (combine (combine (combine (combine (run part48) (run part49)) (combine (run part50) (run part51))) (combine (combine (run part52) (run part53)) (combine (run part54) (run part55)))) (combine (combine (combine (run part56) (run part57)) (combine (run part58) (run part59))) (combine (combine (run part60) (run part61)) (combine (run part62) (run part63))))))) (combine (combine (combine (combine (combine (combine (run part64) (run part65)) (combine (run part66) (run part67))) (combine (combine (run part68) (run part69)) (combine (run part70) (run part71)))) (combine (combine (combine (run part72) (run part73)) (combine (run part74) (run part75))) (combine (combine (run part76) (run part77)) (combine (run part78) (run part79))))) (combine (combine (combine (combine (run part80) (run part81)) (combine (run part82) (run part83))) (combine (combine (run part84) (run part85)) (combine (run part86) (run part87)))) (combine (combine (combine (run part88) (run part89)) (combine (run part90) (run part91))) (combine (combine (run part92) (run part93)) (combine (run part94) (run part95)))))) (combine (combine (combine (combine (combine (run part96) (run part97)) (combine (run part98) (run part99))) (combine (combine (run part100) (run part101)) (combine (run part102) (run part103)))) (combine (combine (combine (run part104) (run part105)) (combine (run part106) (run part107))) (combine (combine (run part108) (run part109)) (combine (run part110) (run part111))))) (combine (combine (combine (combine (run part112) (run part113)) (combine (run part114) (run part115))) (combine (combine (run part116) (run part117)) (combine (run part118) (run part119)))) (combine (combine (combine (run part120) (run part121)) (combine (run part122) (run part123))) (combine (combine (run part124) (run part125)) (combine (run part126) (combine (run part127) (run part128)))))))))

private theorem slow_eq : slow = scanCap kappaWin kneserIntervals 35 1 1 2 := by
  unfold slow
  rw [cached_eq, cut_eq]

private theorem original (a b c : ℕ) (hl : 0 ≤ a) (hu : a ≤ 12) (hb : b ≤ 18)
    (hc : c ≤ 14) (hab : a ≤ b) (hbc : 1 = 2 → b ≤ c) :
    checkWith curve eC21_35 (scanCap kappaWin kneserIntervals 35 1 1 2) a b c (witness a b c) = true := by
  let i := 285*a + 15*b + c
  have ht := complete i (by unfold i; omega) (by unfold i; omega)
  have ha : i / 285 = a := by unfold i; omega
  have he : i / 15 % 19 = b := by unfold i; omega
  have hf : i % 15 = c := by unfold i; omega
  unfold test at ht
  rw [ha, he, hf] at ht
  unfold hit at ht
  have hn : ¬ (b < a ∨ (1 = 2 ∧ c < b)) := by
    rintro (bad | ⟨eq, bad⟩)
    · exact (not_lt.mpr hab) bad
    · exact (not_lt.mpr (hbc eq)) bad
  rw [decide_eq_false hn, Bool.false_or, accurate, slow_eq] at ht
  unfold check at ht
  rw [curve_eq, cost_eq] at ht
  exact ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem result : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro a b c hl hu _ hb hc hab hbc
  have hx : ∃ w, checkWith curve eC21_35 (scanCap kappaWin kneserIntervals 35 1 1 2) a b c w = true :=
    ⟨witness a b c, original a b c hl hu hb hc hab hbc⟩
  exact hx

end OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1.result
