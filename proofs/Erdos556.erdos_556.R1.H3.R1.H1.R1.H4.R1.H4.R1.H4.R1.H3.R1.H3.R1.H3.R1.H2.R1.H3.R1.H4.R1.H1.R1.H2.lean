import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Erdős 556, residual three-cycle verifier: m = 32, offsets (1,1,2), 10 ≤ W₁ ≤ 12.
252 triples. 35 direct, 196 plain-cap and 21 window-cap checks; multiplier 1000.

To avoid recomputing divisor minima inside the greedy clique scan we tabulate
κ and interval partitions on [0,18], proving both functions equal to the
originals (with a fallback elsewhere). A second table records the output of
the scan on the triples that need it. Each entry is checked separately. The
last step rewrites both tables away, giving the parent's exact verifier.

The private arithmetic below is adapted from the imported reduction
(Apache-2.0; the scan and the final check are parameterized here):
https://github.com/lefttosolve2/open-math-agents/blob/3c273944e25a16b7c52d57aca957114dfb2ac7ec/reductions/Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.R1.lean
-/
namespace OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2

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

private def checkTcoresR3 (m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto : ℕ) : Bool :=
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
      let w1 := m0OfF (getF m d1 (t - 1) false) W1
      let w2 := m0OfF (getF m d2 (t - 1) false) W2
      let w3 := m0OfF (getF m d3 (t - 1) false) W3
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
          let e1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let e2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let e3 := excOfF (getF m d3 (tr - 1) false) W3 (tr - 1)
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

private def runR3Aux (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) : Bool :=
  (fuel.repeat (fun (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) => fun C W W1 W2 W3 =>
    if C ≤ lam * W + 1000 then false
    else
      let u_min := C - lam * W
      let delta := u_min / 1000 + 1
      if yR < delta then true
      else
        let t_auto := max delta ((aR + 2) / 2)
        if checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
        else if delta < 2 then false
        else
          let wn1 := m0OfF (getF m d1 (delta - 1) false) W1
          let wn2 := m0OfF (getF m d2 (delta - 1) false) W2
          let wn3 := m0OfF (getF m d3 (delta - 1) false) W3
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

private def verify (kn : ℕ × ℕ) (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) : Bool :=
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
        0 < C && runR3Aux m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3

private def fixed (m d a b c : ℕ) :=
  eC21_35 m 1 a + eC21_35 m 1 b + eC21_35 m d c +
    e12EdgeBound e12_21_35 m 1 1 a b + e12EdgeBound e12_21_35 m 1 d a c + e12EdgeBound e12_21_35 m 1 d b c

private def windows : Nat := 0x75d75d75d75d75d75d75d75d75d01d75d75d75d75d75d75d75d75d74075d75d75d75d75d75d75d75d75d01d75d75d75d75d75d75d75d75d74075d75d75d75d75d75d75d75d75d01d75d75d51349140f38d30b28920075d75d7534513cf34d2cb2491c701d75d75d49140f38d30b28920718075d75d7513cf34d2cb2491c714501d75d75d40f38d30b28920718510075d75d74f34d2cb2491c714510301d75d75d38d30b28920718510308075d75d74d2cb2491c714510308101d75d75d30b28920718510308100075d75d74b2491c714510308100001d75d75d28920718510308100000075d75d7491c714510308100000001d75d75d20718510308100000000000000000000000000000000000001d75d75d75d75d75d75d75d75d74075d75d75d75d75d75d75d75d75d01d75b69961759551349140f38d30075d6975d751451145138e38b2cb01d7595d759451345140e38d2cb28075d61759551349140f38d30b28901d75751451145138e38b2cb20820075d59451344924924924924820701d75551349124924924924920718075d51145138924924920820618501d75345140e24924924820718510075d49140f38924924920718510301d75138e38b24920820618510308075d40e38d2c924820718510308101d74f38d30b24920718510308100075d38b2cb20820618510308100001d74d2cb28820718510308100000075d30b289207185103081000000000000000000000000000000000000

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
   [(0, 0), (1, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 12)],
   [(0, 0), (1, 6), (7, 8), (9, 9), (10, 11), (12, 12), (13, 13)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 12), (13, 13), (14, 14)],
   [(0, 0), (1, 6), (7, 8), (9, 11), (12, 12), (13, 13), (14, 14), (15, 15)],
   [(0, 0), (1, 6), (7, 8), (9, 11), (12, 12), (13, 13), (14, 15), (16, 16)],
   [(0, 0), (1, 6), (7, 8), (9, 11), (12, 12), (13, 13), (14, 14), (15, 16), (17, 17)],
   [(0, 0), (1, 6), (7, 8), (9, 11), (12, 12), (13, 13), (14, 15), (16, 17), (18, 18)],
   [(0, 0)],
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
   [(0, 0), (1, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 12)],
   [(0, 0), (1, 6), (7, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 12), (13, 13), (14, 14)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 13), (14, 15), (16, 16)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 13), (14, 14), (15, 16), (17, 17)],
   [(0, 0), (1, 6), (7, 8), (9, 10), (11, 11), (12, 13), (14, 15), (16, 17), (18, 18)]]

private def lookup (d x y : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight windows (6 * ((d - 1) * 361 + x * 19 + y))) 63

private def parts (d x : ℕ) := pieces.getD ((d - 1) * 19 + x) []

private def cached (m d x y : ℕ) :=
  if m = 32 ∧ 1 ≤ d ∧ d ≤ 2 ∧ x ≤ 18 ∧ y ≤ 18 then lookup d x y
  else kappaWin m d x y

private def cut (m d x : ℕ) :=
  if m = 32 ∧ 1 ≤ d ∧ d ≤ 2 ∧ x ≤ 18 then parts d x
  else kneserIntervals m d x

private theorem grid {n : ℕ} {p : ℕ → Bool}
    (h : (List.range (n+1)).all p = true) (i : ℕ) (hi : i ≤ n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

private def valid (k : ℕ) : Bool :=
  (List.range 19).all fun x =>
    decide (parts k x = kneserIntervals 32 k x) &&
    (List.range 19).all fun y => decide (lookup k x y = kappaWin 32 k x y)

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

private def slow (a b c : ℕ) := scanCap cached cut 32 1 1 2 a b c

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
  [((10,16,12),33,10),
   ((10,16,13),34,10),
   ((11,14,13),35,6),
   ((11,15,12),34,8),
   ((11,15,13),35,8),
   ((11,16,10),32,10),
   ((11,16,11),33,10),
   ((11,16,12),34,10),
   ((11,16,13),35,10),
   ((12,13,13),35,6),
   ((12,14,11),33,8),
   ((12,14,12),34,8),
   ((12,14,13),35,8),
   ((12,15,10),32,10),
   ((12,15,11),33,10),
   ((12,15,12),34,10),
   ((12,15,13),35,10),
   ((12,16,10),32,12),
   ((12,16,11),33,12),
   ((12,16,12),34,12),
   ((12,16,13),35,12)]

set_option maxHeartbeats 0 in
private theorem cap_0 : slow 10 16 12 = (33,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_1 : slow 10 16 13 = (34,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_2 : slow 11 14 13 = (35,6) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_3 : slow 11 15 12 = (34,8) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_4 : slow 11 15 13 = (35,8) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_5 : slow 11 16 10 = (32,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_6 : slow 11 16 11 = (33,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_7 : slow 11 16 12 = (34,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_8 : slow 11 16 13 = (35,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_9 : slow 12 13 13 = (35,6) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_10 : slow 12 14 11 = (33,8) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_11 : slow 12 14 12 = (34,8) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_12 : slow 12 14 13 = (35,8) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_13 : slow 12 15 10 = (32,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_14 : slow 12 15 11 = (33,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_15 : slow 12 15 12 = (34,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_16 : slow 12 15 13 = (35,10) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_17 : slow 12 16 10 = (32,12) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_18 : slow 12 16 11 = (33,12) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_19 : slow 12 16 12 = (34,12) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem cap_20 : slow 12 16 13 = (35,12) := by decide +kernel

/- Each entry is a closed computation, independent of the remainder of the table. -/
set_option maxHeartbeats 0 in
private theorem accurate : memo entries = slow := by
  unfold entries
  exact extend cap_0 (extend cap_1 (extend cap_2 (extend cap_3 (extend cap_4 (extend cap_5 (extend cap_6 (extend cap_7 (extend cap_8 (extend cap_9 (extend cap_10 (extend cap_11 (extend cap_12 (extend cap_13 (extend cap_14 (extend cap_15 (extend cap_16 (extend cap_17 (extend cap_18 (extend cap_19 (extend cap_20 (rfl)))))))))))))))))))))

private def check (f : ℕ → ℕ → ℕ → ℕ × ℕ) (a b c : ℕ) :=
  verify (f a b c) 32 1 1 2 (fixed 32 2 a b c) a b c


private def witness (a b c : ℕ) : Option (Bool × ℕ) :=
  if fixed 32 2 a b c + 702 + 53 * (a+b+c) < 5334 then none else
  some (entries.any (fun e => e.1 == (a,b,c)), 1000)

/- Radix 17 for b and 14 for c. Skip precisely the out-of-order triples. -/
private def hit (a b c : ℕ) : Bool :=
  decide (b < a ∨ (1 = 2 ∧ c < b)) ||
  check (memo entries) a b c (witness a b c)

private def test (i : ℕ) := hit (i / 238) (i / 14 % 17) (i % 14)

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

set_option maxHeartbeats 0 in
private theorem part0 : segment 2380 108 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part1 : segment 2489 41 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part2 : segment 2531 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part3 : segment 2542 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part4 : segment 2553 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part5 : segment 2560 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part6 : segment 2570 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part7 : segment 2579 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part8 : segment 2586 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part9 : segment 2595 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part10 : segment 2602 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part11 : segment 2610 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part12 : segment 2617 108 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part13 : segment 2726 55 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part14 : segment 2782 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part15 : segment 2792 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part16 : segment 2799 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part17 : segment 2808 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part18 : segment 2816 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part19 : segment 2823 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part20 : segment 2831 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part21 : segment 2838 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part22 : segment 2845 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part23 : segment 2852 108 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part24 : segment 2961 71 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part25 : segment 3033 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part26 : segment 3041 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part27 : segment 3048 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part28 : segment 3056 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part29 : segment 3063 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part30 : segment 3070 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part31 : segment 3077 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part32 : segment 3084 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part33 : segment 3091 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem complete : Covered 2380 3093 :=
  (combine (combine (combine (combine (combine (run part0) (run part1)) (combine (run part2) (run part3))) (combine (combine (run part4) (run part5)) (combine (run part6) (run part7)))) (combine (combine (combine (run part8) (run part9)) (combine (run part10) (run part11))) (combine (combine (run part12) (run part13)) (combine (run part14) (combine (run part15) (run part16)))))) (combine (combine (combine (combine (run part17) (run part18)) (combine (run part19) (run part20))) (combine (combine (run part21) (run part22)) (combine (run part23) (run part24)))) (combine (combine (combine (run part25) (run part26)) (combine (run part27) (run part28))) (combine (combine (run part29) (run part30)) (combine (run part31) (combine (run part32) (run part33)))))))

private theorem slow_eq : slow = scanCap kappaWin kneserIntervals 32 1 1 2 := by
  unfold slow
  rw [cached_eq, cut_eq]

private theorem original (a b c : ℕ) (hl : 10 ≤ a) (hu : a ≤ 12) (hb : b ≤ 16)
    (hc : c ≤ 13) (hab : a ≤ b) (hbc : 1 = 2 → b ≤ c) :
    check (scanCap kappaWin kneserIntervals 32 1 1 2) a b c (witness a b c) = true := by
  let i := 238*a + 14*b + c
  have ht := complete i (by unfold i; omega) (by unfold i; omega)
  have ha : i / 238 = a := by unfold i; omega
  have he : i / 14 % 17 = b := by unfold i; omega
  have hf : i % 14 = c := by unfold i; omega
  unfold test at ht
  rw [ha, he, hf] at ht
  unfold hit at ht
  have hn : ¬ (b < a ∨ (1 = 2 ∧ c < b)) := by
    rintro (bad | ⟨eq, bad⟩)
    · exact (not_lt.mpr hab) bad
    · exact (not_lt.mpr (hbc eq)) bad
  rw [decide_eq_false hn, Bool.false_or, accurate, slow_eq] at ht
  exact ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem result : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro a b c hl hu _ hb hc hab hbc
  have hx : ∃ w, check (scanCap kappaWin kneserIntervals 32 1 1 2) a b c w = true :=
    ⟨witness a b c, original a b c hl hu hb hc hab hbc⟩
  exact hx

end OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2.result
