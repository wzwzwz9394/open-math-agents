import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
The 27 maximal graphs of minimum degree five are witnessed here independently
of the upper bound on their number. All graph data and permutations are checked
by the kernel. Representative graphs are drawn from Brendan McKay's catalogue
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html (Ramsey(3,7), order 22).
-/

/- Sound Boolean checks for a graph encoded by lists of adjacency masks. -/

namespace RamseyMask

open Finset SimpleGraph

def graph (n : Nat) (adj : List Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : Nat) (adj : List Nat) : DecidableRel (graph n adj).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true))

-- A directed edge requires its reverse, and the two rows must have no common bit.
def graphOK (n : Nat) (adj : List Nat) : Bool :=
  adj.length == n && (List.range n).all fun i =>
    let a := adj[i]?.getD 0
    decide (a < 1 <<< n) && !a.testBit i && (List.range n).all fun j =>
      let b := adj[j]?.getD 0
      !a.testBit j || (b.testBit i && (a &&& b == 0))

def maskSet (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Peel one set bit per step. The zero case also rules out surplus bits.
def independentOK (n : Nat) (adj : List Nat) : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask =>
    let i := mask.log2
    let rest := mask % (1 <<< i)
    mask != 0 && decide (i < n) && ((adj[i]?.getD 0) &&& rest == 0) &&
      independentOK n adj k rest

variable {n k mask : Nat} {adj : List Nat}

private theorem edge_check (h : graphOK n adj = true) (i j : Fin n)
    (hit : (adj[i.val]?.getD 0).testBit j.val = true) :
    i ≠ j ∧ (adj[j.val]?.getD 0).testBit i.val = true ∧
      ((adj[i.val]?.getD 0) &&& (adj[j.val]?.getD 0)) = 0 := by
  simp only [graphOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, noLoop⟩, row⟩ := h.2 i.val i.isLt
  constructor
  · rintro rfl
    simp [hit] at noLoop
  · exact (row j.val j.isLt).resolve_left (by simp [hit])

theorem adj_iff (h : graphOK n adj = true) (i j : Fin n) :
    (graph n adj).Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true := by
  refine ⟨fun e => e.2.1, fun hit => ?_⟩
  obtain ⟨hne, reverse, _⟩ := edge_check h i j hit
  exact ⟨hne, hit, reverse⟩

private theorem no_common {a b : Nat} (zero : a &&& b = 0) {i : Nat}
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have heq := congrArg (fun x : Nat => x.testBit i) zero
  simp [ha, hb] at heq

theorem triangleFree (h : graphOK n adj = true) : (graph n adj).CliqueFree 3 := by
  intro s hs
  obtain ⟨i, j, v, ij, iv, jv, _⟩ := is3Clique_iff.mp hs
  exact no_common (edge_check h i j ij.2.1).2.2 iv.2.1 jv.2.1

@[simp] theorem mem_maskSet {i : Fin n} :
    i ∈ maskSet n mask ↔ mask.testBit i.val = true := by
  simp [maskSet]

theorem maskSet_insert (h : mask ≠ 0) (hi : mask.log2 < n) :
    maskSet n mask =
      insert (⟨mask.log2, hi⟩ : Fin n) (maskSet n (mask % (1 <<< mask.log2))) := by
  ext x
  rw [mem_maskSet, mem_insert, mem_maskSet, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hit
    have le := (Nat.le_log2 h).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with e | lt
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨lt, hit⟩
  · rintro (rfl | ⟨_, hit⟩)
    · exact Nat.testBit_log2 h
    · exact hit

theorem independent (h : independentOK n adj k mask = true) :
    (graph n adj)ᶜ.IsNClique k (maskSet n mask) := by
  induction k generalizing mask with
  | zero =>
    simp only [independentOK, beq_iff_eq] at h
    subst mask
    simp [maskSet]
  | succ k ih =>
    simp only [independentOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hi⟩, zero⟩, rest⟩ := h
    rw [maskSet_insert hne hi]
    apply (ih rest).insert
    intro x hx
    have hit := mem_maskSet.mp hx
    refine ⟨?_, fun adjx => no_common zero adjx.2.1 hit⟩
    rintro rfl
    simp [Nat.one_shiftLeft] at hit

end RamseyMask

namespace RamseyDelete
open RamseyMask

abbrev Edge := Nat × Nat

def «matches» (e : Edge) (x y : Fin 22) : Prop :=
  (e.1 = x.val ∧ e.2 = y.val) ∨ (e.1 = y.val ∧ e.2 = x.val)

-- XOR only with the bit already present, so a second deletion changes nothing.
private def clearBit (j row : Nat) : Nat :=
  row ^^^ (row &&& (1 <<< j))

private def eraseOne (a : List Nat) (e : Edge) : List Nat :=
  (a.modify e.1 (clearBit e.2)).modify e.2 (clearBit e.1)

def erase (a : List Nat) : List Edge → List Nat
  | [] => a
  | e :: es => eraseOne (erase a es) e

private theorem clearBit_iff (j row y : Nat) :
    (clearBit j row).testBit y = true ↔ row.testBit y = true ∧ j ≠ y := by
  rw [clearBit, Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : j = y <;> cases row.testBit y <;> simp [h]

private theorem modify_iff (a : List Nat) (i j x y : Nat) :
    ((a.modify i (clearBit j))[x]?.getD 0).testBit y = true ↔
      (a[x]?.getD 0).testBit y = true ∧ ¬ (i = x ∧ j = y) := by
  rw [List.getElem?_modify]
  by_cases h : i = x <;> cases a[x]? <;> simp [h, clearBit_iff]

private theorem eraseOne_adj (a : List Nat) (e : Edge) (x y : Fin 22) :
    (graph 22 (eraseOne a e)).Adj x y ↔ (graph 22 a).Adj x y ∧ ¬ «matches» e x y := by
  simp only [graph, eraseOne, modify_iff, «matches»]
  grind

theorem erase_adj (a : List Nat) (es : List Edge) (x y : Fin 22) :
    (graph 22 (erase a es)).Adj x y ↔
      (graph 22 a).Adj x y ∧ ∀ e ∈ es, ¬ «matches» e x y := by
  induction es with
  | nil => simp [erase]
  | cons e es ih =>
    rw [erase, eraseOne_adj, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

end RamseyDelete

namespace RamseyDelete
open SimpleGraph RamseyMask

instance (e : Edge) (x y : Fin 22) : Decidable («matches» e x y) := by
  unfold «matches»
  infer_instance

abbrev Lock := Edge × Nat

def locks (a : List Nat) (opt : List Edge) (fixed : List Lock) : Bool :=
  (fixed.all fun w => independentOK 22 (erase a [w.1]) 7 w.2) &&
  decide (∀ x y : Fin 22, (graph 22 a).Adj x y →
    (opt.any fun e => decide («matches» e x y)) = true ∨
    (fixed.any fun w => decide («matches» w.1 x y)) = true)

private theorem absent {e : Edge} {x y : Fin 22} (match1 : «matches» e x y)
    {D : SimpleGraph (Fin 22)} (no : ¬ D.Adj x y)
    (u v : Fin 22) (match2 : «matches» e u v) : ¬ D.Adj u v := by
  rcases match1 with ⟨r,s⟩ | ⟨r,s⟩ <;> rcases match2 with ⟨p,q⟩ | ⟨p,q⟩
  · have ux : u = x := Fin.ext (p.symm.trans r)
    have vy : v = y := Fin.ext (q.symm.trans s)
    rwa [ux, vy]
  · have uy : u = y := Fin.ext (q.symm.trans s)
    have vx : v = x := Fin.ext (p.symm.trans r)
    rw [uy, vx]
    exact fun h => no h.symm
  · have uy : u = y := Fin.ext (p.symm.trans r)
    have vx : v = x := Fin.ext (q.symm.trans s)
    rw [uy, vx]
    exact fun h => no h.symm
  · have ux : u = x := Fin.ext (q.symm.trans s)
    have vy : v = y := Fin.ext (p.symm.trans r)
    rwa [ux, vy]

theorem subgraph {a : List Nat} {opt : List Edge} {fixed : List Lock}
    (cert : locks a opt fixed = true) (D : SimpleGraph (Fin 22))
    (le : D ≤ graph 22 a) (small : Dᶜ.CliqueFree 7) :
    ∃ ds ∈ opt.sublists, D = graph 22 (erase a ds) := by
  classical
  rw [locks, Bool.and_eq_true] at cert
  let gone := fun e : Edge => decide (∀ u v : Fin 22, «matches» e u v → ¬ D.Adj u v)
  refine ⟨opt.filter gone, List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
  ext x y
  rw [erase_adj]
  constructor
  · intro yes
    refine ⟨le yes, ?_⟩
    intro e he same
    exact of_decide_eq_true (List.mem_filter.mp he).2 x y same yes
  rintro ⟨had, remains⟩
  by_contra no
  rcases of_decide_eq_true cert.2 x y had with free | kept
  · obtain ⟨e, he, hit⟩ := List.any_eq_true.mp free
    have h := of_decide_eq_true hit
    exact remains e (List.mem_filter.mpr ⟨he, decide_eq_true (absent h no)⟩) h
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp kept
    have cut : D ≤ graph 22 (erase a [w.1]) := by
      intro u v edge
      rw [erase_adj]
      refine ⟨le edge, ?_⟩
      intro e he m
      obtain rfl := List.mem_singleton.mp he
      exact absent (of_decide_eq_true hit) no u v m edge
    have witness := independent (List.all_eq_true.mp cert.1 w hw)
    exact (CliqueFree.anti (compl_le_compl cut) small) _ witness

end RamseyDelete

/- Verify a relabelling from a to b and return the inverse isomorphism.
    Each unordered pair is checked once, using both directed mask bits. -/
namespace RamseyDelete
open RamseyMask SimpleGraph

private def edgeBit (a : List Nat) (i j : Nat) : Bool :=
  i != j && (a[i]?.getD 0).testBit j && (a[j]?.getD 0).testBit i

private theorem edgeBit_iff (a : List Nat) (i j : Fin 22) :
    (graph 22 a).Adj i j ↔ edgeBit a i.val j.val = true := by
  have ne : i ≠ j ↔ i.val ≠ j.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, edgeBit, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

def checkIso (a b p : List Nat) : Bool :=
  p.length == 22 && (List.range 22).all fun i =>
    let x := p[i]?.getD 22
    decide (x < 22) && (List.range i).all fun j =>
      let y := p[j]?.getD 22
      x != y && (edgeBit b x y == edgeBit a i j)

theorem iso_of_check {a b p : List Nat} (ok : checkIso a b p = true) :
    Nonempty (graph 22 b ≃g graph 22 a) := by
  simp only [checkIso, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Fin 22 → Fin 22 := fun i => ⟨p[i.val]?.getD 22, (ok.2 _ i.isLt).1⟩
  have pair (i j : Fin 22) (lt : j.val < i.val) :
      f i ≠ f j ∧ ((graph 22 b).Adj (f i) (f j) ↔ (graph 22 a).Adj i j) := by
    have h := (ok.2 i.val i.isLt).2 j.val lt
    refine ⟨Fin.ne_of_val_ne h.1, ?_⟩
    rw [edgeBit_iff, edgeBit_iff]
    exact iff_of_eq (congrArg (fun z : Bool => z = true) h.2)
  have injective : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact ((pair j i lt).1 hij.symm).elim
    · exact Fin.ext eq
    · exact ((pair i j gt).1 hij).elim
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, rfl⟩)
  have forward : graph 22 a ≃g graph 22 b := by
    refine ⟨e, ?_⟩
    intro i j
    change (graph 22 b).Adj (f i) (f j) ↔ (graph 22 a).Adj i j
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · rw [(graph 22 b).adj_comm (f i) (f j), (graph 22 a).adj_comm i j]
      exact (pair j i lt).2
    · have h : i = j := Fin.ext eq
      subst j
      simp
    · exact (pair i j gt).2
  exact ⟨forward.symm⟩

end RamseyDelete

/- Generated by mask_data.py from Brendan D. McKay's ANU r37_22.g6 in score order. -/

namespace Ramsey22
open RamseyMask

def all191 (f : Fin 191 → Bool) : Bool :=
  (List.range 191).all fun i => if h : i < 191 then f ⟨i, h⟩ else false

theorem of_all191 {f : Fin 191 → Bool} (ok : all191 f = true) (i : Fin 191) : f i = true := by
  have h := List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt)
  simpa [i.isLt] using h

private theorem addGraph {a : List Nat} {as : List (List Nat)}
    (ok : graphOK 22 a = true) (rest : as.all (graphOK 22) = true) :
    (a :: as).all (graphOK 22) = true := by
  simp [ok, rest]

def a0 : List Nat := [1081366,2105481,2113609,1052710,69921,295960,534660,148034,664080,360832,608288,398400,575512,115010,275588,143905,3155472,3180928,3164704,3151168,983049,983046]
theorem oka0 : graphOK 22 a0 = true := by decide +kernel

def a1 : List Nat := [3195008,2891840,2752896,657952,1376832,1115400,167954,331781,18980,9496,2396704,2396424,1068224,1278466,725249,535617,2121904,286796,134290,1097742,536625,68615]
theorem oka1 : graphOK 22 a1 = true := by decide +kernel

def a2 : List Nat := [919680,2624064,2637872,3212032,1314948,303620,1245442,41233,5320,147498,1859840,1077251,690448,199840,101892,3166368,811080,2110017,2163761,70663,35928,425998]
theorem oka2 : graphOK 22 a2 = true := by decide +kernel

def a3 : List Nat := [919680,2361872,3212032,2629728,1245442,1069192,299528,41249,17556,655430,1847552,1077251,2165856,199816,428320,3686592,798740,2122257,83011,99849,35892,167950]
theorem oka3 : graphOK 22 a3 = true := by decide +kernel

def a4 : List Nat := [919680,297248,3212032,2375776,1118592,1703946,172552,2105873,525334,20676,1466624,1077251,2886160,593088,101896,3686466,417812,2163809,70667,45345,35892,168076]
theorem oka4 : graphOK 22 a4 = true := by decide +kernel

def a5 : List Nat := [919680,297248,3212032,2244704,1122688,1576970,299528,2114065,525334,139460,1462528,1077251,2165856,2886160,593032,3801154,413716,99849,74819,57633,35892,45196]
theorem oka5 : graphOK 22 a5 = true := by decide +kernel

def a6 : List Nat := [2719746,1458177,2121800,1085572,330272,656656,1376516,2753032,6752,9616,3195424,3195152,2433288,1708548,592902,396297,151633,106658,561234,286881,11338,7301]
theorem oka6 : graphOK 22 a6 = true := by decide +kernel

def a7 : List Nat := [71170,788737,42248,150020,1314912,2687120,2236560,1097824,3215366,3932169,3293189,3186698,57617,596036,791688,399492,401697,623688,115218,156194,3984,3936]
theorem oka7 : graphOK 22 a7 = true := by decide +kernel

def a8 : List Nat := [471040,2441248,3702912,1708096,590624,1181714,2138248,279620,308240,3426320,2296192,562720,2115849,1589569,144002,198980,1082387,50217,525187,272412,74284,5702]
theorem oka8 : graphOK 22 a8 = true := by decide +kernel

def a9 : List Nat := [2753600,3416192,610336,2121776,1314952,165900,100481,850,2720896,1722496,1075457,2360928,2269204,594954,296460,1069408,1188164,332321,673810,271109,99858,6411]
theorem oka9 : graphOK 22 a9 = true := by decide +kernel

def a10 : List Nat := [407552,1392672,2754688,3702848,672032,2101778,328840,1089604,3477520,306208,1200704,1131013,558369,2687617,2133010,152200,141634,99349,525123,274460,3466,24876]
theorem oka10 : graphOK 22 a10 = true := by decide +kernel

def a11 : List Nat := [1192064,3672080,2441248,155840,360578,558148,3149864,793,3015808,1673344,92448,398850,608321,2884617,1086476,2245168,136724,100617,1059092,13090,279107,41286]
theorem oka11 : graphOK 22 a11 = true := by decide +kernel

def a12 : List Nat := [3424320,1769488,664096,426256,2109450,2392196,592001,1066080,3739656,1152004,2892416,1224768,281360,85012,176257,543272,271170,2115598,70697,34118,2947,132401]
theorem oka12 : graphOK 22 a12 = true := by decide +kernel

def a13 : List Nat := [1577280,2916384,1851408,2371712,2230404,1245250,25633,98840,483329,1722496,2588736,340496,182281,559432,2102084,1062018,527776,5936,3342,74247,2130469,1066010]
theorem oka13 : graphOK 22 a13 = true := by decide +kernel

def a14 : List Nat := [2916384,2703376,1843264,1315088,172042,1183873,2163844,19040,745480,2789504,677952,1385600,75304,2103572,296322,1131025,39234,263984,149517,1799,2132012,1057347]
theorem oka14 : graphOK 22 a14 = true := by decide +kernel

def a15 : List Nat := [1134720,2785408,3163200,3014688,1321024,43144,593940,262691,3738112,160128,800772,148784,2131521,2164272,559621,1331234,401729,1116682,99480,17738,164117,12558]
theorem oka15 : graphOK 22 a15 = true := by decide +kernel

def a16 : List Nat := [2441344,2756672,1708064,1351696,132744,2392132,1130530,534545,942592,1151248,2705424,1475712,287238,2167176,38209,543272,140865,67862,6441,34182,2099788,1057827]
theorem oka16 : graphOK 22 a16 = true := by decide +kernel

def a17 : List Nat := [2629638,1314825,344081,688162,1054852,2106440,98976,147792,3997824,4063296,1656864,2524176,614418,430113,2135172,1075272,136516,76424,11014,5897,34578,19233]
theorem oka17 : graphOK 22 a17 = true := by decide +kernel

def a18 : List Nat := [3245056,2646144,1087616,1443904,802976,2236496,70184,1302,1770112,2147648,14977,2688012,918596,1344546,1245714,664069,280897,53544,2175000,39186,24845,264739]
theorem oka18 : graphOK 22 a18 = true := by decide +kernel

def a19 : List Nat := [3424320,598560,274704,1609744,2293772,2490498,559233,1066080,3768324,1217538,2892416,1257536,2116108,52230,209025,271176,280850,543280,99365,132426,2953,5425]
theorem oka19 : graphOK 22 a19 = true := by decide +kernel

def a20 : List Nat := [1134720,3219520,3801096,299140,42144,2361424,671778,793,3047552,609408,1446416,1192480,2624521,804882,2138689,1130776,426499,68932,75048,13124,35847,20774]
theorem oka20 : graphOK 22 a20 = true := by decide +kernel

def a21 : List Nat := [3227712,2760768,2379904,690304,1051296,98640,266275,9244,3540000,2524176,545664,2125848,1117252,362626,166917,1073704,667681,82698,533316,1377290,561425,2823]
theorem oka21 : graphOK 22 a21 = true := by decide +kernel

def a22 : List Nat := [3704832,2506880,569472,1118752,458944,533576,3162160,2326,1836672,2263304,233760,29313,2362380,1378340,624706,280069,2122776,1574418,45330,147749,139593,70211]
theorem oka22 : graphOK 22 a22 = true := by decide +kernel

def a23 : List Nat := [2433152,1705088,602120,3409924,2119744,1606720,131760,49219,3752448,15680,2179618,623128,1344020,1196549,271760,2234528,134405,368706,675849,264486,12586,34073]
theorem oka23 : graphOK 22 a23 = true := by decide +kernel

def a24 : List Nat := [680064,3215488,821312,3412000,2245696,622728,1057300,264227,3803648,315712,1875984,29060,657930,2165825,1116689,2229796,417826,102673,67212,5413,17738,41242]
theorem oka24 : graphOK 22 a24 = true := by decide +kernel

def a25 : List Nat := [1581062,2363401,344081,688162,1053828,2107464,98976,147792,3997824,4063296,2787344,1393696,614418,430113,2136196,1074248,137540,75400,11014,5897,35601,18210]
theorem oka25 : graphOK 22 a25 = true := by decide +kernel

def a26 : List Nat := [1581062,2363401,344081,688162,1053828,2107464,98976,147792,3997824,4063296,2721808,1459232,614418,430113,2136196,1074248,136516,76424,11014,5897,35601,18210]
theorem oka26 : graphOK 22 a26 = true := by decide +kernel

def a27 : List Nat := [3440768,2818112,2132040,1066020,197024,533016,1318918,544785,3719184,2445344,2437128,1777668,1214080,52320,140168,78085,36370,284690,656961,264610,6473,1799]
theorem oka27 : graphOK 22 a27 = true := by decide +kernel

def a28 : List Nat := [2384000,3182600,1450016,592002,656576,2146372,1114672,4377,3768448,2496576,2430992,1091080,26242,595973,1708065,395554,140616,115220,558597,287000,18758,1827]
theorem oka28 : graphOK 22 a28 = true := by decide +kernel

def a29 : List Nat := [2760832,3179528,3674176,854018,1134624,297104,155780,865,1508480,1104000,538882,2229800,394772,1377345,2884176,721442,2138392,39233,28968,50189,8982,83975]
theorem oka29 : graphOK 22 a29 = true := by decide +kernel

def a30 : List Nat := [1839360,3801120,2400320,2121920,1051808,86034,655884,360472,2328577,3217472,2834448,795408,172577,1120268,1344552,545156,10144,267586,149637,35907,25107,1806]
theorem oka30 : graphOK 22 a30 = true := by decide +kernel

def a31 : List Nat := [2760768,1839232,278928,3178656,3211332,148040,33841,67598,1578500,2369824,2441536,1229440,2269442,1135105,535588,792648,664720,333857,165382,114947,10522,5657]
theorem oka31 : graphOK 22 a31 = true := by decide +kernel

def a32 : List Nat := [2629638,1314825,344081,688162,1054852,2106440,98976,147792,3997824,4063296,1722400,2458640,614418,430113,2135172,1075272,137540,75400,11014,5897,34578,19233]
theorem oka32 : graphOK 22 a32 = true := by decide +kernel

def a33 : List Nat := [1839360,2818064,2384000,2138272,1083458,1327176,70704,655884,2312193,3217536,3833920,795408,156225,1120268,561444,345112,41794,267650,165925,19587,9777,1806]
theorem oka33 : graphOK 22 a33 = true := by decide +kernel

def a34 : List Nat := [2949248,1101952,1214528,3163152,667656,328384,2629668,2339,1451136,3704864,626952,29316,2362386,100688,919562,271878,1188897,2179348,53537,18001,66318,135753]
theorem oka34 : graphOK 22 a34 = true := by decide +kernel

def a35 : List Nat := [71170,272641,148232,560132,2363552,1122384,2146464,1704016,3215366,3702789,3416073,3293194,57617,660514,792644,397896,917793,108676,115730,90760,4000,3920]
theorem oka35 : graphOK 22 a35 = true := by decide +kernel

def a36 : List Nat := [245792,2113952,1081952,136272,75912,786439,2621580,1310802,761858,479236,1394696,2786320,3703304,3424528,534019,268549,2098961,1051401,42656,22880,144516,79938]
theorem oka36 : graphOK 22 a36 = true := by decide +kernel

def a37 : List Nat := [2902016,1277984,1605920,2240528,329224,16582,3417120,2628128,2299908,1204368,575568,1058177,1327496,100936,71201,2368518,549138,787210,168017,197765,6726,33225]
theorem oka37 : graphOK 22 a37 = true := by decide +kernel

def a38 : List Nat := [2902016,1277984,1605920,2240528,329224,16582,3417120,2628128,2296324,1073552,575568,1058177,1392776,100936,136737,2368518,536850,803082,168017,197765,6726,33225]
theorem oka38 : graphOK 22 a38 = true := by decide +kernel

def a39 : List Nat := [3235840,954368,2360608,2211856,1191944,1575428,3935232,2818816,1071236,315552,233540,205152,2098962,821265,656137,1058314,265353,19602,74310,24802,33137,4301]
theorem oka39 : graphOK 22 a39 = true := by decide +kernel

def a40 : List Nat := [3313664,876544,2326544,2376224,1585156,1575944,3411456,2671872,469120,630856,143584,53600,330769,2098962,1181834,264837,1053446,541957,37194,131762,82033,8397]
theorem oka40 : graphOK 22 a40 = true := by decide +kernel

def a41 : List Nat := [2457632,166432,328848,1704208,2117644,1581059,627072,3293252,2369608,3481602,2664452,87298,1443920,149280,567440,1066051,133701,77962,529157,279656,37544,1937]
theorem oka41 : graphOK 22 a41 = true := by decide +kernel

def a42 : List Nat := [3457024,2394144,721440,2691088,1188872,1065222,3683328,2327808,795296,2104580,279248,1720834,180808,115024,15393,536707,1319052,268436,197891,35148,67697,715]
theorem oka42 : graphOK 22 a42 = true := by decide +kernel

def a43 : List Nat := [2642432,3022848,1167360,1581440,2262048,1378320,1064064,2555976,2104840,1278209,803152,573792,393541,114762,142341,272916,533156,21138,38050,68619,2097772,1048979]
theorem oka43 : graphOK 22 a43 = true := by decide +kernel

def a44 : List Nat := [2770944,1212704,1409056,2174992,787976,16582,3679264,2365984,2443266,1138832,182352,1058177,1720456,297544,5921,2630662,656140,332803,139668,102481,6726,33225]
theorem oka44 : graphOK 22 a44 = true := by decide +kernel

def a45 : List Nat := [3342352,2916384,2472,5204,786953,1073158,2770952,2772996,3448836,2141200,1507848,332356,1091720,201504,360672,152322,551937,42177,19730,1114322,529697,963]
theorem oka45 : graphOK 22 a45 = true := by decide +kernel

def a46 : List Nat := [2627840,1578496,706560,3481600,2441248,1220624,1447040,2720320,246785,411778,2107714,1115653,106563,545832,1057556,266660,6552,2098020,557656,270471,18538,132249]
theorem oka46 : graphOK 22 a46 = true := by decide +kernel

def a47 : List Nat := [2981888,3543040,2624520,1204228,606752,1089808,1600512,1316608,2246816,2263184,229572,328516,630914,2363496,295256,22049,1055761,526090,26755,135253,65770,8967]
theorem oka47 : graphOK 22 a47 = true := by decide +kernel

def a48 : List Nat := [2916384,1245456,721952,295568,2107402,1069061,104832,3285064,2900034,2707464,3444740,1458256,140896,610448,43808,148553,270918,39046,68873,1057541,527522,1937]
theorem oka48 : graphOK 22 a48 = true := by decide +kernel

def a49 : List Nat := [3809280,791584,3213344,1196560,2457608,49414,2904320,508416,198240,2630024,3164418,697348,237634,285185,9448,1054896,528788,6537,1056978,68163,295949,1621]
theorem oka49 : graphOK 22 a49 = true := by decide +kernel

def a50 : List Nat := [2508800,1212704,1671200,2633744,329224,16582,3417120,2628128,2705410,1204368,182352,1058177,1392776,100936,5921,2368518,143636,591363,561233,393612,6726,33225]
theorem oka50 : graphOK 22 a50 = true := by decide +kernel

def a51 : List Nat := [3833856,2753568,336160,2361872,1134600,1097734,2713600,3478016,2117124,565640,1351938,1184072,567440,136772,393584,71201,164052,92163,541836,266819,3249,459]
theorem oka51 : graphOK 22 a51 = true := by decide +kernel

def a52 : List Nat := [2031616,3424272,2662432,752,70666,133388,3167240,2787336,3183136,795912,166480,1377440,794960,1249796,753730,279940,2123793,25761,39427,21125,10563,65990]
theorem oka52 : graphOK 22 a52 = true := by decide +kernel

def a53 : List Nat := [1442050,622721,3670560,491536,2115624,13332,1892352,2373634,2699265,321540,2557984,1574544,1098144,132064,201296,2101834,1066250,549897,1737,133446,71749,34196]
theorem oka53 : graphOK 22 a53 = true := by decide +kernel

def a54 : List Nat := [2949152,459280,1213456,35232,2629638,1069065,1675392,402504,3489800,3181570,594564,668168,2362464,1132688,696608,279116,9539,2115718,37251,19537,9060,135953]
theorem oka54 : graphOK 22 a54 = true := by decide +kernel

def a55 : List Nat := [3540992,3739648,2393120,106768,672264,1597444,844800,754432,3150984,1321104,198980,562689,411906,2228840,2166896,1050828,279690,13457,70213,2290,33571,24839]
theorem oka55 : graphOK 22 a55 = true := by decide +kernel

def a56 : List Nat := [1254400,2932736,2112000,1579264,2523168,1654800,3413120,239680,2123272,1507588,559425,279692,114764,786821,137506,1053842,2101921,541329,10834,140330,33385,65878]
theorem oka56 : graphOK 22 a56 = true := by decide +kernel

def a57 : List Nat := [3018752,1933312,2172960,2122768,1180040,1098244,3301632,2628112,361552,459936,1575688,410756,1155201,790604,591976,2232610,21254,35409,11011,25731,5234,32973]
theorem oka57 : graphOK 22 a57 = true := by decide +kernel

def a58 : List Nat := [2187296,3411984,3186696,673796,623618,1442305,2954240,3835904,483840,2627872,157776,329352,172610,529669,1082633,282772,1050961,5544,35170,8920,82086,711]
theorem oka58 : graphOK 22 a58 = true := by decide +kernel

def a59 : List Nat := [3743744,2508800,1475072,2691104,50464,1056920,2786432,344416,2234512,2124804,1376848,1606402,1106184,397857,529042,71764,165001,74054,533638,280649,7205,843]
theorem oka59 : graphOK 22 a59 = true := by decide +kernel

def a60 : List Nat := [2818080,917776,1344016,99488,2109446,1067017,1284096,3817480,3187202,203012,1454088,2630240,542288,85264,307360,541004,270921,1731,2180102,39043,1508,264593]
theorem oka60 : graphOK 22 a60 = true := by decide +kernel

def a61 : List Nat := [2818080,917776,1344528,98976,2117638,1058825,1284096,3809288,3180034,413960,203012,2638944,534096,315552,1124880,532812,279625,1731,2171398,39043,16868,264593]
theorem oka61 : graphOK 22 a61 = true := by decide +kernel

def a62 : List Nat := [2884624,2752772,1376770,1261600,1105921,2136072,3973120,3348480,316418,185348,1059585,804000,533408,201808,2099992,66416,565388,270986,133445,71747,1244,16611]
theorem oka62 : graphOK 22 a62 = true := by decide +kernel

def a63 : List Nat := [1724416,2957312,3309824,2425376,1084448,548888,3426432,726080,793604,568328,2114448,197456,2138497,1184290,99425,283156,1067146,272517,164170,931,73813,5198]
theorem oka63 : graphOK 22 a63 = true := by decide +kernel

def a64 : List Nat := [2531328,3737600,1622528,3412000,197920,540824,2311296,1082208,2379920,2238596,1583184,312834,696584,87553,10596,71813,303186,1053265,592137,267302,132238,843]
theorem oka64 : graphOK 22 a64 = true := by decide +kernel

def a65 : List Nat := [2392224,1769488,591392,426256,2117642,1058821,1153152,672321,3739656,3416196,1232900,2900064,271696,184864,76944,533577,278854,2106506,72201,35206,1890,133905]
theorem oka65 : graphOK 22 a65 = true := by decide +kernel

def a66 : List Nat := [987136,3317760,608264,3408900,2146592,1835536,3230720,836352,1190032,2298016,696392,299332,1075713,333058,135380,68754,41541,18179,10409,2098341,4458,524890]
theorem oka66 : graphOK 22 a66 = true := by decide +kernel

def a67 : List Nat := [3080192,3686416,3186720,3632,135434,327820,951040,2758688,2171984,2175048,1593608,1351816,296592,543492,435202,88132,1082145,1065169,22625,9411,199686,903]
theorem oka67 : graphOK 22 a67 = true := by decide +kernel

def a68 : List Nat := [2220032,3293216,2490888,1607684,332064,533522,2954240,2918912,3802128,1119364,35680,91272,57936,1185825,792579,136329,133713,106758,1065172,16872,271114,455]
theorem oka68 : graphOK 22 a68 = true := by decide +kernel

def a69 : List Nat := [688642,328065,2884640,1277968,2103336,1073172,1872000,2245698,3690498,3489793,1087620,812048,197968,2328608,35744,25673,537098,274569,133702,67909,1896,9108]
theorem oka69 : graphOK 22 a69 = true := by decide +kernel

def a70 : List Nat := [623106,393601,2294816,1867792,2103336,1073172,1280128,2638914,3168258,3555329,1087620,787792,206096,2920480,99232,25673,282693,528966,76298,141449,1896,9108]
theorem oka70 : graphOK 22 a70 = true := by decide +kernel

def a71 : List Nat := [3948544,2327552,2125832,1837060,1212960,79888,2397312,1777728,1096192,2688272,1073730,2244904,655716,263588,101381,541010,279202,268434,204873,37513,1433,2631]
theorem oka71 : graphOK 22 a71 = true := by decide +kernel

def a72 : List Nat := [3212032,3932176,2326560,533552,151562,1312780,3821568,1187072,835713,691201,2376328,2122400,360656,493576,68944,1061636,552965,8916,13602,66378,32995,3143]
theorem oka72 : graphOK 22 a72 = true := by decide +kernel

def a73 : List Nat := [3212032,2457632,3801104,542768,274444,1180682,3944448,1121536,950401,793601,2122400,2237064,164560,101456,492552,1077506,548995,22820,17234,66380,32997,3143]
theorem oka73 : graphOK 22 a73 = true := by decide +kernel

def a74 : List Nat := [2588672,3735584,2622984,1187972,278880,38930,3676176,2378248,2238992,1118596,1333252,67040,140896,364808,230544,1597473,27139,545033,533649,426054,34378,455]
theorem oka74 : graphOK 22 a74 = true := by decide +kernel

def a75 : List Nat := [3751936,2531328,2887712,114832,1051176,132372,443136,3539976,2173024,2171984,51872,791824,1263620,1590018,13385,1573962,267017,528610,67782,174085,45201,903]
theorem oka75 : graphOK 22 a75 = true := by decide +kernel

def a76 : List Nat := [3186696,3227652,798722,673793,2393120,1245712,1746944,2969600,493056,2640160,1585424,332360,167044,83013,41610,20817,10658,2101608,1051028,1740,263267,131731]
theorem oka76 : graphOK 22 a76 = true := by decide +kernel

def a77 : List Nat := [2686980,1441800,21761,43522,3207168,838656,2789504,1400896,428548,607496,3154468,3150120,329812,656536,131764,65912,168577,90434,2101666,1057377,527506,265297]
theorem oka77 : graphOK 22 a77 = true := by decide +kernel

def a78 : List Nat := [2752672,1409040,330272,165136,2637834,1060869,1675392,280129,3489800,3285124,80008,1623044,2491488,575008,141712,2107466,132422,86537,528774,272465,2914,37649]
theorem oka78 : graphOK 22 a78 = true := by decide +kernel

def a79 : List Nat := [1343746,721025,3670560,491536,2107432,21524,1761280,3428354,2772993,190468,2557984,1578512,43424,332368,66528,2101833,1074186,1866,533641,264518,67781,34196]
theorem oka79 : graphOK 22 a79 = true := by decide +kernel

def a80 : List Nat := [2949152,459280,1213456,35232,2629638,1069065,1675392,402504,3489800,3187714,594564,1716232,2362464,84624,696608,279116,9539,2115718,37251,19537,2916,135953]
theorem oka80 : graphOK 22 a80 = true := by decide +kernel

def a81 : List Nat := [3571712,2693120,2768912,549408,1351684,1115400,1663232,1609216,2136160,2429064,290976,409986,1181442,2229336,35916,82321,164450,79877,527889,262350,4337,8967]
theorem oka81 : graphOK 22 a81 = true := by decide +kernel

def a82 : List Nat := [3276866,852097,2752800,1376784,42024,22548,835841,3195394,71236,141704,1444112,2688544,1351968,2642448,205024,200912,51466,50693,2102346,1058886,529545,272517]
theorem oka82 : graphOK 22 a82 = true := by decide +kernel

def a83 : List Nat := [3481600,2801664,1836288,2263072,1118752,540824,3282048,99168,2125956,2369680,122948,1655304,819536,657153,265506,1053834,134289,335946,152069,14374,34901,843]
theorem oka83 : graphOK 22 a83 = true := by decide +kernel

def a84 : List Nat := [4063232,3211456,1597472,2396176,68648,131860,691202,805378,2431008,2139296,283216,1057232,1705224,461316,2262148,1131080,565522,28769,9609,69829,38919,17163]
theorem oka84 : graphOK 22 a84 = true := by decide +kernel

def a85 : List Nat := [3170336,2100752,3670040,98596,397318,524489,2459680,2270240,2496520,1998850,1392770,1073474,1671440,854145,691201,21192,144456,82832,10064,29220,7685,455]
theorem oka85 : graphOK 22 a85 = true := by decide +kernel

def a86 : List Nat := [2957312,3411984,2768928,101408,164130,1049116,1673728,1478912,2640016,2364512,1720840,401736,598658,1103873,337156,2105560,151625,68756,19075,5445,9442,33543]
theorem oka86 : graphOK 22 a86 = true := by decide +kernel

def a87 : List Nat := [672258,360705,2506784,1671184,2102312,1058836,2711680,1478720,3682306,3420161,1460240,2720800,82832,164704,37957,26762,137290,74885,525958,264521,1960,2900]
theorem oka87 : graphOK 22 a87 = true := by decide +kernel

def a88 : List Nat := [2705408,3317760,1331456,2262048,852512,1060888,3018880,1163584,2631812,2120720,1647112,1442561,98916,279842,139909,790666,136337,84042,43092,34129,3238,843]
theorem oka88 : graphOK 22 a88 = true := by decide +kernel

def a89 : List Nat := [3158048,2639888,1082408,590356,425994,458757,2795520,3493888,1672704,2377992,2240772,1118786,560257,345153,172674,20820,10664,1066096,533168,266570,133509,1731]
theorem oka89 : graphOK 22 a89 = true := by decide +kernel

def a90 : List Nat := [3425280,2850816,2238496,114832,1311016,528916,2405376,3801608,2117136,360864,721217,823556,1132640,1654852,143625,1051210,13834,279686,133713,11426,45201,455]
theorem oka90 : graphOK 22 a90 = true := by decide +kernel

def a91 : List Nat := [2155008,2167840,2301960,1867780,1589536,395282,4128768,3165696,2396688,721281,696450,569504,1198338,1313797,331921,68873,49734,5732,24936,3672,12504,455]
theorem oka91 : graphOK 22 a91 = true := by decide +kernel

def a92 : List Nat := [3286016,2638368,1445920,2689040,1343752,98438,4030464,1052448,2252944,462978,807041,319624,2139652,596225,1117442,137328,25192,557829,3668,140362,16597,4427]
theorem oka92 : graphOK 22 a92 = true := by decide +kernel

def a93 : List Nat := [672258,360705,2506784,1671184,2102312,1058836,2449536,1740864,3682306,3420161,1460240,2720800,82832,164704,37957,26762,137290,74885,525894,264585,1960,2900]
theorem oka93 : graphOK 22 a93 = true := by decide +kernel

def a94 : List Nat := [3276866,852097,2752800,1376784,37928,26644,835841,3195394,71236,141704,1444112,2688544,2646288,1348128,200928,205008,51466,50693,2106442,1054790,533641,268421]
theorem oka94 : graphOK 22 a94 = true := by decide +kernel

def a95 : List Nat := [2902016,1277984,1605920,2240528,329224,16582,3417120,2628128,2312196,1204368,575568,1058177,1392776,100936,5921,2368518,536850,787210,168017,197765,6726,33225]
theorem oka95 : graphOK 22 a95 = true := by decide +kernel

def a96 : List Nat := [2199560,3932192,3276824,786693,3620,155666,2644480,2404864,2231816,1114576,610576,303440,1180865,1640608,1344608,673921,402945,102692,84106,42058,29190,455]
theorem oka96 : graphOK 22 a96 = true := by decide +kernel

def a97 : List Nat := [2279424,3159040,983552,1900800,450624,2917504,3676176,1142816,2234888,1106180,215074,271681,295362,526994,525969,70193,2131084,1049877,6204,24684,131786,65891]
theorem oka97 : graphOK 22 a97 = true := by decide +kernel

def a98 : List Nat := [336002,659521,2116104,1082628,1396768,2793488,3260418,3325953,2953224,1974276,2500616,1643524,43282,22049,532692,266472,133457,67234,34577,19234,2776,1508]
theorem oka98 : graphOK 22 a98 = true := by decide +kernel

def a99 : List Nat := [2626816,1575552,2269192,1392644,2128896,2198080,1970208,2457858,1075329,290850,1474577,393522,98897,590612,656152,529572,143528,85060,3784,57411,2098506,1048757]
theorem oka99 : graphOK 22 a99 = true := by decide +kernel

def a100 : List Nat := [336002,659521,2116104,1082628,1396768,2793488,3260418,3325953,3022856,1904644,2693128,1451012,42514,22817,532692,266472,132689,68002,35601,18210,2776,1508]
theorem oka100 : graphOK 22 a100 = true := by decide +kernel

def a101 : List Nat := [21764,43528,2686985,1441798,3207168,838656,2789504,1400896,428545,607490,3154465,3150114,329809,656530,131761,65906,168580,90440,2101672,1057380,527512,265300]
theorem oka101 : graphOK 22 a101 = true := by decide +kernel

def a102 : List Nat := [3539200,3473920,641024,668672,1579584,438400,2220048,3687456,602625,180498,362632,2237460,2113848,1050984,266948,1050212,132422,68137,541731,262556,41107,6339]
theorem oka102 : graphOK 22 a102 = true := by decide +kernel

def a103 : List Nat := [1507584,2648064,3244544,922624,2918528,2172480,1626144,1208336,538113,395556,1098024,1118738,2099656,295330,328898,140372,542757,2130569,25113,65882,3269,135222]
theorem oka103 : graphOK 22 a103 = true := by decide +kernel

def a104 : List Nat := [2203652,2376200,1575937,1708034,3543552,2707584,3220736,436256,837696,624658,430148,2102148,11320,544961,1188130,1050497,393825,83096,66962,9004,49244,2163]
theorem oka104 : graphOK 22 a104 = true := by decide +kernel

def a105 : List Nat := [3281920,920064,3170312,884740,3776512,2382080,446592,2166080,1704608,2199810,319617,1089698,533089,138260,590948,3672,148120,74051,1049706,20762,264469,693]
theorem oka105 : graphOK 22 a105 = true := by decide +kernel

def a106 : List Nat := [2626688,1575680,2301960,1359876,2128896,3541504,1675520,1075457,2490562,61474,1277969,98482,393809,787092,590488,2100808,281668,529700,78120,155715,1258,33077]
theorem oka106 : graphOK 22 a106 = true := by decide +kernel

def a107 : List Nat := [885248,3287040,708608,3474432,2263424,1249472,2376992,811056,1585232,160769,559688,332818,2100004,99202,1114820,1057813,26665,262710,133321,2098565,49450,528474]
theorem oka107 : graphOK 22 a107 = true := by decide +kernel

def a108 : List Nat := [2362376,2211844,1188098,1577473,3938304,2819584,3235968,950592,2100868,311592,1069345,229649,205848,823364,656962,1059458,268386,22692,74385,24760,33884,371]
theorem oka108 : graphOK 22 a108 = true := by decide +kernel

def a109 : List Nat := [3802112,1769728,366592,2384384,2285632,578688,1839632,3418144,2137090,231496,336161,541572,139620,529560,1116216,1049396,2115078,266771,132300,10339,49347,65945]
theorem oka109 : graphOK 22 a109 = true := by decide +kernel

def a110 : List Nat := [120,3670084,491522,2499585,1396737,576001,1923,2373696,3047488,1380448,575560,1246368,688784,1654920,2237488,1053988,2107924,22796,924,13602,43538,82314]
theorem oka110 : graphOK 22 a110 = true := by decide +kernel

def a111 : List Nat := [2886144,1836288,1138696,2265092,697472,1671744,2508832,3231760,239618,156705,2165266,1054017,796808,2102036,557764,278840,263588,1049432,102467,20531,133286,9417]
theorem oka111 : graphOK 22 a111 = true := by decide +kernel

def a112 : List Nat := [2627840,1574528,2301960,1359876,2496000,2128896,3770368,2523394,1074305,59410,98610,393825,1146929,787236,590632,5832,283716,1575060,75928,155715,135498,245]
theorem oka112 : graphOK 22 a112 = true := by decide +kernel

def a113 : List Nat := [2822144,3294208,886784,1352192,811104,3179792,1245840,2634048,411808,2116680,594466,1061636,298113,198808,99090,151596,25669,41283,2101532,1049749,526442,262819]
theorem oka113 : graphOK 22 a113 = true := by decide +kernel

def a114 : List Nat := [2362880,1839360,2326536,1597444,3850240,473088,1186944,2949696,223234,1216641,614465,557409,2114146,2131240,267544,272916,1050020,884,49315,3226,66138,12437]
theorem oka114 : graphOK 22 a114 = true := by decide +kernel

def a115 : List Nat := [2163464,2132996,1449986,1593345,3082240,3752192,3449856,2789888,428065,1328257,660034,1061138,330888,608324,172584,82370,45105,17812,4948,9400,2668,243]
theorem oka115 : graphOK 22 a115 = true := by decide +kernel

def a116 : List Nat := [3346432,2908160,3702792,265732,3182080,2312448,2239616,856640,799776,155800,82264,528504,51585,1114946,1054242,462868,42145,557665,1081738,133510,286741,119]
theorem oka116 : graphOK 22 a116 = true := by decide +kernel

def a117 : List Nat := [279618,2138625,1184008,592004,3981312,4128768,559873,395016,2171076,1069250,3215489,2498632,820740,1591554,205329,200786,50472,51364,6321,12408,9780,3378]
theorem oka117 : graphOK 22 a117 = true := by decide +kernel

def a118 : List Nat := [2267136,3171328,983552,1900800,2762880,2888768,1171488,1363984,2253320,1087748,231458,280081,74401,266578,526786,526017,2102348,1049877,10412,49212,131786,65843]
theorem oka118 : graphOK 22 a118 = true := by decide +kernel

def a119 : List Nat := [279618,2171393,657544,1085700,4096000,4014080,592641,296708,2236616,1069250,3281025,2383940,853512,1607938,166433,90264,168034,83220,6321,12404,9784,3378]
theorem oka119 : graphOK 22 a119 = true := by decide +kernel

def a120 : List Nat := [401538,593985,2116104,1082628,1396768,2793488,3325954,3260417,2957320,1970180,2758664,1385476,42514,22817,532692,266472,133522,67169,35601,18210,2776,1508]
theorem oka120 : graphOK 22 a120 = true := by decide +kernel

def a121 : List Nat := [2492928,1967104,2203656,1593348,379008,3223808,1377664,2760784,575584,582657,2103874,1058065,427048,264868,2229016,1053460,655476,86147,12371,66442,34922,17573]
theorem oka121 : graphOK 22 a121 = true := by decide +kernel

def a122 : List Nat := [2626816,1575552,2441224,1220612,2128896,4067328,3246592,2196738,1075329,159810,1441937,393554,98865,787224,557844,282824,659652,69160,44068,90147,1386,245]
theorem oka122 : graphOK 22 a122 = true := by decide +kernel

def a123 : List Nat := [2703360,1474560,156208,102512,3148044,787596,1198600,1136672,804368,2195780,2269472,819408,2760840,1381380,33221,19978,139913,70726,2107682,1055009,532690,267793]
theorem oka123 : graphOK 22 a123 = true := by decide +kernel

def a124 : List Nat := [3346432,2908160,3702792,265732,3182080,2312448,2239616,868928,792096,139672,82264,528504,59649,1118786,1053858,462868,42145,557665,1081738,133510,286741,119]
theorem oka124 : graphOK 22 a124 = true := by decide +kernel

def a125 : List Nat := [1317376,2884864,1253384,2670596,480256,3842048,694400,3473984,249858,664705,1083922,2180161,2105681,283172,1059096,263528,526740,884,41107,66154,17573,6314]
theorem oka125 : graphOK 22 a125 = true := by decide +kernel

def a126 : List Nat := [2556928,858112,3309824,1597952,1868416,1200448,2664480,2188304,329252,2230552,530817,1066562,2139170,397512,297128,86100,1081731,533029,24851,132186,67644,4805]
theorem oka126 : graphOK 22 a126 = true := by decide +kernel

def a127 : List Nat := [3672072,1839108,2301954,442369,2950656,3441728,676384,1519616,2803712,1091664,145456,329473,2131138,542340,1122632,70440,51348,1484,2234,8531,17059,4405]
theorem oka127 : graphOK 22 a127 = true := by decide +kernel

def a128 : List Nat := [401538,593985,2116104,1082628,1396768,2793488,3325954,3260417,3018760,1908740,2435080,1709060,43282,22049,532692,266472,132754,67937,34577,19234,2776,1508]
theorem oka128 : graphOK 22 a128 = true := by decide +kernel

def a129 : List Nat := [2172936,2245124,1609730,1836033,3563520,2952192,2789888,3260672,407680,1384514,176168,1098017,83268,526097,530578,265412,135841,66898,33592,24684,2716,243]
theorem oka129 : graphOK 22 a129 = true := by decide +kernel

def a130 : List Nat := [3768320,2125832,396296,1573382,2965632,2777344,1459712,1221648,1152032,2197576,2621892,1077764,919810,329890,34930,279425,140049,69860,45140,5177,2505,1587]
theorem oka130 : graphOK 22 a130 = true := by decide +kernel

def a131 : List Nat := [2492928,1967104,2154504,1642500,2732032,3229952,379008,3285312,820384,1139713,2104066,533601,410648,264852,528996,1179988,131704,102531,12611,18714,33450,1205]
theorem oka131 : graphOK 22 a131 = true := by decide +kernel

def a132 : List Nat := [2755584,1446400,2719752,1335300,3760128,2461952,435328,2120000,1704608,2123010,1118785,368769,533666,6744,164504,1067108,134196,82243,526442,266517,34074,693]
theorem oka132 : graphOK 22 a132 = true := by decide +kernel

def a133 : List Nat := [279618,592129,2236552,1085956,4014080,4096000,2171649,296708,1069250,657608,3215489,2384386,918792,1607748,166161,90280,164946,86564,6321,12850,9528,3188]
theorem oka133 : graphOK 22 a133 = true := by decide +kernel

def a134 : List Nat := [2234880,1967104,3678216,376836,2744320,3217664,2184320,1476672,705056,1377537,43586,541857,565345,398356,1050968,5528,131704,74115,2105994,6422,17062,262261]
theorem oka134 : graphOK 22 a134 = true := by decide +kernel

def a135 : List Nat := [279618,592129,2236552,1085956,4014080,4096000,2171649,296708,1069250,657608,3281025,2384386,853256,1607748,166161,90280,168018,83492,6321,12850,9528,3188]
theorem oka135 : graphOK 22 a135 = true := by decide +kernel

def a136 : List Nat := [2886144,1836288,2269192,1134596,3315712,2712064,2557056,1622336,2167426,1180961,39490,91153,533784,1316900,395432,328852,35176,541268,57411,135331,8858,373]
theorem oka136 : graphOK 22 a136 = true := by decide +kernel

def a137 : List Nat := [2885888,1836544,2187272,1216516,3362816,2795520,2720896,1458752,238081,2103682,157762,1115681,795160,1053988,558228,278888,264532,1464,102531,20579,10394,629]
theorem oka137 : graphOK 22 a137 = true := by decide +kernel

def a138 : List Nat := [3016704,1443328,1155080,2641924,3747840,379136,3195520,853312,3285152,600130,2148482,1054241,428056,279316,140392,529508,131764,86275,12451,33433,2390,1369]
theorem oka138 : graphOK 22 a138 = true := by decide +kernel

def a139 : List Nat := [3220480,2889728,3440648,672260,2770176,2648128,1249824,1491456,1124880,2098632,268817,165154,58434,397601,69816,596100,311617,10456,74886,1081402,524741,567]
theorem oka139 : graphOK 22 a139 = true := by decide +kernel

def a140 : List Nat := [1753088,2433032,3674120,3590,3153408,1222784,2507520,2442272,1150016,106584,139672,540984,442388,542242,14529,2102049,656258,70753,1577154,337925,262453,32982]
theorem oka140 : graphOK 22 a140 = true := by decide +kernel

def a141 : List Nat := [3964928,3235840,2758656,395008,2311232,340352,795408,674336,3178600,2166984,538648,1344644,1066532,164962,299154,92417,557618,1056924,18537,66757,137475,791]
theorem oka141 : graphOK 22 a141 = true := by decide +kernel

def a142 : List Nat := [1201152,2402304,983552,3735808,2666624,1601600,2262176,1329232,442888,3149060,795201,660098,329777,197682,2163105,1114450,61452,10565,5510,3132,33449,16986]
theorem oka142 : graphOK 22 a142 = true := by decide +kernel

def a143 : List Nat := [3346432,2908160,3702792,265732,3182080,2312448,2239616,868928,799776,143512,82264,528504,51969,1114946,1053858,462868,42145,557665,1081738,133510,286741,119]
theorem oka143 : graphOK 22 a143 = true := by decide +kernel

def a144 : List Nat := [2364928,1837312,2326536,1597444,3354624,2933248,2755712,1380672,2107010,1181985,115009,90690,573585,297240,138280,1061924,527508,279124,139427,69738,33434,373]
theorem oka144 : graphOK 22 a144 = true := by decide +kernel

def a145 : List Nat := [3932162,208897,2393096,1591300,2826752,1511680,1135744,2271296,2155552,1103888,657732,329352,2622050,1311122,394056,590724,34930,17586,26661,37913,8809,4501]
theorem oka145 : graphOK 22 a145 = true := by decide +kernel

def a146 : List Nat := [2758656,1443328,2695176,1359876,3973120,1265920,2310784,1578304,2394272,563266,2211970,1123073,271009,153620,533608,132888,265316,41059,69914,17045,2234,1365]
theorem oka146 : graphOK 22 a146 = true := by decide +kernel

def a147 : List Nat := [3016704,1443328,1155080,2641924,3747840,1425664,3195520,853312,2238624,600130,2148482,1054465,428056,279316,140392,529508,131764,86275,12451,33433,2166,1369]
theorem oka147 : graphOK 22 a147 = true := by decide +kernel

def a148 : List Nat := [2885888,1836544,2183176,1220612,3366912,2791424,2458752,1720896,234497,2140290,26946,1115681,1319204,529944,296084,17256,526676,262584,151619,73891,6298,629]
theorem oka148 : graphOK 22 a148 = true := by decide +kernel

def a149 : List Nat := [2758656,1443328,2695176,1359876,3973120,1167616,2310784,1578304,2492576,563266,2211970,1123073,271009,153620,533608,132664,265316,41283,69914,17045,2234,1365]
theorem oka149 : graphOK 22 a149 = true := by decide +kernel

def a150 : List Nat := [2362880,1839360,2277384,1646596,3490816,2859008,3281536,821568,2107010,115009,659729,1261697,107586,282920,535060,1053348,6712,265316,139411,17578,34906,373]
theorem oka150 : graphOK 22 a150 = true := by decide +kernel

def a151 : List Nat := [4063232,581640,3215368,395270,364032,2182400,1157248,2901056,1868320,2253072,1188016,528504,190468,267842,1053346,2101586,655476,71177,8601,67971,17733,33445]
theorem oka151 : graphOK 22 a151 = true := by decide +kernel

def a152 : List Nat := [2279424,3159040,983552,1900800,450624,2917504,3676176,1142816,2241032,1100036,215074,271937,295362,526738,525969,70193,2131084,1049877,6204,24684,131786,65891]
theorem oka152 : graphOK 22 a152 = true := by decide +kernel

def a153 : List Nat := [3342340,3932168,823297,221186,2233536,2196160,1591344,1319216,678016,406560,639504,368960,1114900,2624136,2360648,1182756,7209,33561,19078,9542,37059,24627]
theorem oka153 : graphOK 22 a153 = true := by decide +kernel

def a154 : List Nat := [544898,303169,2165768,1180420,1388576,2801680,3866626,3604481,2664456,2380808,1614340,1331460,166417,148754,76321,70946,49364,12520,526994,263521,3288,996]
theorem oka154 : graphOK 22 a154 = true := by decide +kernel

def a155 : List Nat := [2626816,1575552,2269192,1392644,2128896,4067328,3246592,2457858,1075329,290882,1474577,393554,98865,590612,656152,529604,143560,85028,3752,57379,1386,245]
theorem oka155 : graphOK 22 a155 = true := by decide +kernel

def a156 : List Nat := [3571712,3751936,2366976,1584384,1381440,2761856,2148880,1100064,2491016,1638724,49212,196812,696340,348200,140482,70849,43538,22817,532757,266794,667,359]
theorem oka156 : graphOK 22 a156 = true := by decide +kernel

def a157 : List Nat := [3235840,954368,279144,139668,2168872,1090580,2142340,1654856,1868808,628740,217376,418320,1050194,526441,35973,17250,263825,3148810,2164998,2106242,135585,917585]
theorem oka157 : graphOK 22 a157 = true := by decide +kernel

def a158 : List Nat := [2736128,1454080,69816,1345796,2630724,803396,1148976,2277636,602248,3286048,315920,159816,2100486,35602,1051809,9417,393541,592514,2163754,1179953,541258,266897]
theorem oka158 : graphOK 22 a158 = true := by decide +kernel

def a159 : List Nat := [2703362,1474561,156208,102512,3148044,787596,1198600,1136672,804368,2195780,2269472,819408,2760840,1381380,33221,19978,139913,70726,2107682,1055009,532690,267793]
theorem oka159 : graphOK 22 a159 = true := by decide +kernel

def a160 : List Nat := [3203072,987136,278744,2232868,561444,336920,1771524,3220484,2310672,1614088,184480,323648,1051674,133793,527621,69137,33250,9546,3147814,2114130,266945,786825]
theorem oka160 : graphOK 22 a160 = true := by decide +kernel

def a161 : List Nat := [3694592,495616,270952,2119940,2365536,1196308,213140,1086784,598184,627716,418432,1613848,8858,7429,33897,2116226,3146562,2622562,1573910,396033,329889,229401]
theorem oka161 : graphOK 22 a161 = true := by decide +kernel

def a162 : List Nat := [3203072,987136,2101864,1131540,561448,401556,1771524,2184224,2302480,1622276,434312,323648,1050774,527649,133769,69137,33226,17762,3148834,2105938,266825,786821]
theorem oka162 : graphOK 22 a162 = true := by decide +kernel

def a163 : List Nat := [2736128,1454080,70040,796708,548964,1147928,2394640,2277892,1106948,602304,2494752,1200200,36358,2097946,264593,4577,393765,593026,83018,1180185,2623778,1057985]
theorem oka163 : graphOK 22 a163 = true := by decide +kernel

def a164 : List Nat := [2801664,1388544,197016,3180612,2121828,1149456,660504,1840132,836100,2240800,123072,290856,35522,527890,1051921,5417,2622502,1311301,2230658,74177,147626,328217]
theorem oka164 : graphOK 22 a164 = true := by decide +kernel

def a165 : List Nat := [3235840,954368,2103472,279152,1090572,205068,2142344,1654852,1868832,628744,217360,418308,1050182,526449,35977,17234,263841,3148834,2165002,2106242,135569,917573]
theorem oka165 : graphOK 22 a165 = true := by decide +kernel

def a166 : List Nat := [3260416,929792,70352,2109888,2122020,1639568,672780,180268,1409048,1845252,307296,250368,1051662,67098,264401,527745,10533,3147970,2115330,2130530,135969,917529]
theorem oka166 : graphOK 22 a166 = true := by decide +kernel

def a167 : List Nat := [3203072,987136,270568,2167316,1213480,545044,1771524,2266116,2302496,1622280,352400,323648,1050794,527621,134689,68241,34122,16850,3148806,2105954,266833,786825]
theorem oka167 : graphOK 22 a167 = true := by decide +kernel

def a168 : List Nat := [2719746,1458177,49560,330276,660548,544968,297264,3277860,3211844,689416,344720,3293256,3244080,1032192,11302,12869,13577,10898,2106442,1057329,530818,268673]
theorem oka168 : graphOK 22 a168 = true := by decide +kernel

def a169 : List Nat := [3203072,987136,2101872,561456,401548,345100,1771524,3228688,2302472,1622276,176288,323648,1051662,527633,133793,69129,33250,17746,3147826,2105930,266945,786821]
theorem oka169 : graphOK 22 a169 = true := by decide +kernel

def a170 : List Nat := [3203072,987136,20848,2232880,303244,336908,1771524,3228688,2302468,1622280,692384,323648,1051662,526641,133765,69137,33250,17738,3147826,2106946,266945,786825]
theorem oka170 : graphOK 22 a170 = true := by decide +kernel

def a171 : List Nat := [2777088,1413120,1131056,2261296,274572,536652,1458336,2719824,352776,692484,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526674,263841,2106438,1054857]
theorem oka171 : graphOK 22 a171 = true := by decide +kernel

def a172 : List Nat := [3768320,3555328,2636032,1324544,1123648,2239104,2658832,1331488,164500,82280,2246680,1147940,196812,49212,534146,272705,268817,529698,622730,409669,2203,1127]
theorem oka172 : graphOK 22 a172 = true := by decide +kernel

def a173 : List Nat := [126,3751937,3547137,919681,856321,2143233,1100289,1155592,2278416,2491584,1639200,2175048,1198128,542884,274754,786912,134290,70412,49692,42010,5318,2854]
theorem oka173 : graphOK 22 a173 = true := by decide +kernel

def a174 : List Nat := [3866624,3457024,1188960,1319744,1114592,2134548,2115612,2762768,168984,150568,2687748,103104,1329440,114828,537154,534818,273425,263045,725002,312449,4127,1251]
theorem oka174 : graphOK 22 a174 = true := by decide +kernel

def a175 : List Nat := [2777088,1413120,1131056,2261296,274572,536652,1458336,2719824,614920,430340,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526930,263585,2106438,1054857]
theorem oka175 : graphOK 22 a175 = true := by decide +kernel

def a176 : List Nat := [2777088,1413120,1131056,2261296,274572,536652,2506912,1671248,352776,692484,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526674,263841,2106502,1054793]
theorem oka176 : graphOK 22 a176 = true := by decide +kernel

def a177 : List Nat := [3457024,3866624,2131248,2121904,1184268,1116236,169504,101640,159876,92240,1327300,2753184,2687312,1344264,526089,532677,266914,264530,730113,317442,9267,6159]
theorem oka177 : graphOK 22 a177 = true := by decide +kernel

def a178 : List Nat := [2777088,1413120,1131056,2261296,274572,536652,2506912,1671248,614920,430340,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526930,263585,2106502,1054793]
theorem oka178 : graphOK 22 a178 = true := by decide +kernel

def a179 : List Nat := [3203072,987136,2101872,561456,401548,345100,1771524,2184208,2302472,1622276,1220768,323648,1050766,527633,133793,69129,33250,17746,3147826,2105930,267841,786821]
theorem oka179 : graphOK 22 a179 = true := by decide +kernel

def a180 : List Nat := [3203072,987136,270552,2167332,545060,427032,1771524,2266116,2302480,1622280,1138848,323648,1050778,527621,134673,68257,34122,16866,3147814,2105938,267841,786825]
theorem oka180 : graphOK 22 a180 = true := by decide +kernel

def a181 : List Nat := [126,2281473,1165313,2433537,3674369,1837185,926721,2334752,216080,676872,3179328,2109732,330258,1067208,271110,787590,528780,1049538,53352,98928,140340,3226]
theorem oka181 : graphOK 22 a181 = true := by decide +kernel

def a182 : List Nat := [126,3317761,2892033,2769409,3229697,824321,1380481,2247744,1218564,302088,1122976,533392,2106208,23558,303256,82722,689232,328074,148068,1116204,525650,4254]
theorem oka182 : graphOK 22 a182 = true := by decide +kernel

def a183 : List Nat := [126,3325953,3350529,807937,797185,1345665,2691329,722464,427584,2118032,1059208,2245680,1188424,54292,76298,598306,311492,6534,2163000,1081560,529446,264774]
theorem oka183 : graphOK 22 a183 = true := by decide +kernel

def a184 : List Nat := [3936256,253952,2266624,1251584,676224,365120,2761760,3221520,2400280,1597476,1392708,835720,8253,5058,2100754,1050918,525482,262238,134433,68177,34441,16837]
theorem oka184 : graphOK 22 a184 = true := by decide +kernel

def a185 : List Nat := [126,3934209,3342849,812033,1753089,2396417,209025,1066816,600224,827524,2265224,184578,1576032,3146568,2164888,69168,311620,265300,197162,4890,12438,25638]
theorem oka185 : graphOK 22 a185 = true := by decide +kernel

def a186 : List Nat := [126,3186945,2762753,3358721,2900481,1348609,856193,2117184,154626,1249424,598432,1376644,2106208,283654,41368,737314,36424,295692,141424,1082452,526890,4254]
theorem oka186 : graphOK 22 a186 = true := by decide +kernel

def a187 : List Nat := [126,2789377,2427905,1466369,2631169,1642625,1100033,2539552,2564160,1382416,1216532,664132,26146,39192,594120,74946,49956,3466,525196,280626,2098792,1048982]
theorem oka187 : graphOK 22 a187 = true := by decide +kernel

def a188 : List Nat := [126,3031041,2198529,1355777,2631169,1706241,1134721,2531392,2445344,1280016,1458196,274980,657736,84120,42306,541324,533316,5794,3466,102450,2098792,1048982]
theorem oka188 : graphOK 22 a188 = true := by decide +kernel

def a189 : List Nat := [126,3969,405633,2443265,1597953,3183617,753921,3686406,3412034,2555922,925730,1736714,606500,2196500,168088,288864,1061448,20036,34572,7376,68016,9128]
theorem oka189 : graphOK 22 a189 = true := by decide +kernel

def a190 : List Nat := [126,3969,2398209,2302977,1458689,639105,1585409,3538978,2326594,2658322,1851402,1646598,213572,313416,2110512,1057572,268584,528792,74900,134752,36048,17292]
theorem oka190 : graphOK 22 a190 = true := by decide +kernel

def aTab190 : List (List Nat) := a190 :: []
theorem okaTab190 : aTab190.all (graphOK 22) = true :=
  addGraph oka190 (rfl)

def aTab180 : List (List Nat) := a180 :: a181 :: a182 :: a183 :: a184 :: a185 :: a186 :: a187 :: a188 :: a189 :: aTab190
theorem okaTab180 : aTab180.all (graphOK 22) = true :=
  addGraph oka180 (addGraph oka181 (addGraph oka182 (addGraph oka183 (addGraph oka184 (addGraph oka185 (addGraph oka186 (addGraph oka187 (addGraph oka188 (addGraph oka189 (okaTab190))))))))))

def aTab170 : List (List Nat) := a170 :: a171 :: a172 :: a173 :: a174 :: a175 :: a176 :: a177 :: a178 :: a179 :: aTab180
theorem okaTab170 : aTab170.all (graphOK 22) = true :=
  addGraph oka170 (addGraph oka171 (addGraph oka172 (addGraph oka173 (addGraph oka174 (addGraph oka175 (addGraph oka176 (addGraph oka177 (addGraph oka178 (addGraph oka179 (okaTab180))))))))))

def aTab160 : List (List Nat) := a160 :: a161 :: a162 :: a163 :: a164 :: a165 :: a166 :: a167 :: a168 :: a169 :: aTab170
theorem okaTab160 : aTab160.all (graphOK 22) = true :=
  addGraph oka160 (addGraph oka161 (addGraph oka162 (addGraph oka163 (addGraph oka164 (addGraph oka165 (addGraph oka166 (addGraph oka167 (addGraph oka168 (addGraph oka169 (okaTab170))))))))))

def aTab150 : List (List Nat) := a150 :: a151 :: a152 :: a153 :: a154 :: a155 :: a156 :: a157 :: a158 :: a159 :: aTab160
theorem okaTab150 : aTab150.all (graphOK 22) = true :=
  addGraph oka150 (addGraph oka151 (addGraph oka152 (addGraph oka153 (addGraph oka154 (addGraph oka155 (addGraph oka156 (addGraph oka157 (addGraph oka158 (addGraph oka159 (okaTab160))))))))))

def aTab140 : List (List Nat) := a140 :: a141 :: a142 :: a143 :: a144 :: a145 :: a146 :: a147 :: a148 :: a149 :: aTab150
theorem okaTab140 : aTab140.all (graphOK 22) = true :=
  addGraph oka140 (addGraph oka141 (addGraph oka142 (addGraph oka143 (addGraph oka144 (addGraph oka145 (addGraph oka146 (addGraph oka147 (addGraph oka148 (addGraph oka149 (okaTab150))))))))))

def aTab130 : List (List Nat) := a130 :: a131 :: a132 :: a133 :: a134 :: a135 :: a136 :: a137 :: a138 :: a139 :: aTab140
theorem okaTab130 : aTab130.all (graphOK 22) = true :=
  addGraph oka130 (addGraph oka131 (addGraph oka132 (addGraph oka133 (addGraph oka134 (addGraph oka135 (addGraph oka136 (addGraph oka137 (addGraph oka138 (addGraph oka139 (okaTab140))))))))))

def aTab120 : List (List Nat) := a120 :: a121 :: a122 :: a123 :: a124 :: a125 :: a126 :: a127 :: a128 :: a129 :: aTab130
theorem okaTab120 : aTab120.all (graphOK 22) = true :=
  addGraph oka120 (addGraph oka121 (addGraph oka122 (addGraph oka123 (addGraph oka124 (addGraph oka125 (addGraph oka126 (addGraph oka127 (addGraph oka128 (addGraph oka129 (okaTab130))))))))))

def aTab110 : List (List Nat) := a110 :: a111 :: a112 :: a113 :: a114 :: a115 :: a116 :: a117 :: a118 :: a119 :: aTab120
theorem okaTab110 : aTab110.all (graphOK 22) = true :=
  addGraph oka110 (addGraph oka111 (addGraph oka112 (addGraph oka113 (addGraph oka114 (addGraph oka115 (addGraph oka116 (addGraph oka117 (addGraph oka118 (addGraph oka119 (okaTab120))))))))))

def aTab100 : List (List Nat) := a100 :: a101 :: a102 :: a103 :: a104 :: a105 :: a106 :: a107 :: a108 :: a109 :: aTab110
theorem okaTab100 : aTab100.all (graphOK 22) = true :=
  addGraph oka100 (addGraph oka101 (addGraph oka102 (addGraph oka103 (addGraph oka104 (addGraph oka105 (addGraph oka106 (addGraph oka107 (addGraph oka108 (addGraph oka109 (okaTab110))))))))))

def aTab90 : List (List Nat) := a90 :: a91 :: a92 :: a93 :: a94 :: a95 :: a96 :: a97 :: a98 :: a99 :: aTab100
theorem okaTab90 : aTab90.all (graphOK 22) = true :=
  addGraph oka90 (addGraph oka91 (addGraph oka92 (addGraph oka93 (addGraph oka94 (addGraph oka95 (addGraph oka96 (addGraph oka97 (addGraph oka98 (addGraph oka99 (okaTab100))))))))))

def aTab80 : List (List Nat) := a80 :: a81 :: a82 :: a83 :: a84 :: a85 :: a86 :: a87 :: a88 :: a89 :: aTab90
theorem okaTab80 : aTab80.all (graphOK 22) = true :=
  addGraph oka80 (addGraph oka81 (addGraph oka82 (addGraph oka83 (addGraph oka84 (addGraph oka85 (addGraph oka86 (addGraph oka87 (addGraph oka88 (addGraph oka89 (okaTab90))))))))))

def aTab70 : List (List Nat) := a70 :: a71 :: a72 :: a73 :: a74 :: a75 :: a76 :: a77 :: a78 :: a79 :: aTab80
theorem okaTab70 : aTab70.all (graphOK 22) = true :=
  addGraph oka70 (addGraph oka71 (addGraph oka72 (addGraph oka73 (addGraph oka74 (addGraph oka75 (addGraph oka76 (addGraph oka77 (addGraph oka78 (addGraph oka79 (okaTab80))))))))))

def aTab60 : List (List Nat) := a60 :: a61 :: a62 :: a63 :: a64 :: a65 :: a66 :: a67 :: a68 :: a69 :: aTab70
theorem okaTab60 : aTab60.all (graphOK 22) = true :=
  addGraph oka60 (addGraph oka61 (addGraph oka62 (addGraph oka63 (addGraph oka64 (addGraph oka65 (addGraph oka66 (addGraph oka67 (addGraph oka68 (addGraph oka69 (okaTab70))))))))))

def aTab50 : List (List Nat) := a50 :: a51 :: a52 :: a53 :: a54 :: a55 :: a56 :: a57 :: a58 :: a59 :: aTab60
theorem okaTab50 : aTab50.all (graphOK 22) = true :=
  addGraph oka50 (addGraph oka51 (addGraph oka52 (addGraph oka53 (addGraph oka54 (addGraph oka55 (addGraph oka56 (addGraph oka57 (addGraph oka58 (addGraph oka59 (okaTab60))))))))))

def aTab40 : List (List Nat) := a40 :: a41 :: a42 :: a43 :: a44 :: a45 :: a46 :: a47 :: a48 :: a49 :: aTab50
theorem okaTab40 : aTab40.all (graphOK 22) = true :=
  addGraph oka40 (addGraph oka41 (addGraph oka42 (addGraph oka43 (addGraph oka44 (addGraph oka45 (addGraph oka46 (addGraph oka47 (addGraph oka48 (addGraph oka49 (okaTab50))))))))))

def aTab30 : List (List Nat) := a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 :: a39 :: aTab40
theorem okaTab30 : aTab30.all (graphOK 22) = true :=
  addGraph oka30 (addGraph oka31 (addGraph oka32 (addGraph oka33 (addGraph oka34 (addGraph oka35 (addGraph oka36 (addGraph oka37 (addGraph oka38 (addGraph oka39 (okaTab40))))))))))

def aTab20 : List (List Nat) := a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: aTab30
theorem okaTab20 : aTab20.all (graphOK 22) = true :=
  addGraph oka20 (addGraph oka21 (addGraph oka22 (addGraph oka23 (addGraph oka24 (addGraph oka25 (addGraph oka26 (addGraph oka27 (addGraph oka28 (addGraph oka29 (okaTab30))))))))))

def aTab10 : List (List Nat) := a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: aTab20
theorem okaTab10 : aTab10.all (graphOK 22) = true :=
  addGraph oka10 (addGraph oka11 (addGraph oka12 (addGraph oka13 (addGraph oka14 (addGraph oka15 (addGraph oka16 (addGraph oka17 (addGraph oka18 (addGraph oka19 (okaTab20))))))))))

def aTab0 : List (List Nat) := a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: aTab10
theorem okaTab0 : aTab0.all (graphOK 22) = true :=
  addGraph oka0 (addGraph oka1 (addGraph oka2 (addGraph oka3 (addGraph oka4 (addGraph oka5 (addGraph oka6 (addGraph oka7 (addGraph oka8 (addGraph oka9 (okaTab10))))))))))

theorem adjRows_size : aTab0.length = 191 := by decide +kernel

def a (i : Fin 191) : List Nat := aTab0[i.val]?.getD []

theorem hGraph (i : Fin 191) : graphOK 22 (a i) = true := by
  have hi : i.val < aTab0.length := by rw [adjRows_size]; exact i.isLt
  unfold a
  rw [List.getElem?_eq_getElem hi]
  exact List.all_eq_true.mp okaTab0 _ (List.getElem_mem hi)

theorem triangle (i : Fin 191) : (graph 22 (a i)).CliqueFree 3 := triangleFree (hGraph i)

end Ramsey22

namespace RamseyDelete
open RamseyMask SimpleGraph

abbrev Result := Sum Nat (Fin 191 × List Nat)

def target (i : Fin 191) := graph 22 (Ramsey22.a i)

def verify (a : List Nat) (ds : List Edge) : Result → Bool
  | .inl seven => independentOK 22 (erase a ds) 7 seven
  | .inr (i,p) => checkIso (erase a ds) (Ramsey22.a i) p

def casesOK (a : List Nat) : List (List Edge) → List Result → Bool
  | [], [] => true
  | ds :: tail, w :: ws => verify a ds w && casesOK a tail ws
  | _, _ => false

private theorem checked {a : List Nat} {ds : List Edge} {opts : List (List Edge)}
    {ws : List Result} (ok : casesOK a opts ws = true) (mem : ds ∈ opts) :
    ∃ w, verify a ds w = true := by
  induction opts generalizing ws with
  | nil => simp at mem
  | cons e tail ih =>
    cases ws with
    | nil => simp [casesOK] at ok
    | cons w rest =>
      rw [casesOK, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | hm
      · exact ⟨w, ok.1⟩
      · exact ih ok.2 hm

theorem transfer {a : List Nat} {opt : List Edge} {fixed : List Lock} {ws : List Result}
    (valid : locks a opt fixed = true) (ok : casesOK a opt.sublists ws = true)
    (D : SimpleGraph (Fin 22)) (le : D ≤ graph 22 a) (small : Dᶜ.CliqueFree 7) :
    ∃ i, Nonempty (target i ≃g D) := by
  obtain ⟨ds, mem, rfl⟩ := subgraph valid D le small
  obtain ⟨w, hit⟩ := checked ok mem
  rcases w with m | ⟨i, p⟩
  · rw [verify] at hit
    exact (small _ (independent hit)).elim
  · rw [verify] at hit
    exact ⟨i, iso_of_check hit⟩

end RamseyDelete

namespace RamseyDelete
open SimpleGraph RamseyMask

private def keep : List (Fin 191) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,174,175,176,177,178,179,180,184]
private def inverse : List (Fin 178) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,0,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,0,109,110,111,112,113,114,115,116,117,118,119,120,0,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,0,170,171,172,173,174,175,176,0,0,0,177,0,0,0,0,0,0]
private def other : List (Fin 191) := [77,110,123,173,181,182,183,185,186,187,188,189,190]
def index (j : Fin 178) := keep[j.val]?.getD 0
def revIndex (i : Fin 191) := inverse[i.val]?.getD 0

set_option maxHeartbeats 4000000 in
theorem partition (i : Fin 191) : index (revIndex i) = i ∨ i ∈ other := by
  revert i
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem degrees : other.all (fun i => decide
    ((∃ x, (graph 22 (Ramsey22.a i)).degree x < 5) ∨
     (∀ x, (graph 22 (Ramsey22.a i)).degree x = 6))) = true := by
  decide +kernel

theorem locate (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (v : Fin 22) (deg : G.degree v = 5) (least : ∀ w, G.degree v ≤ G.degree w)
    (i : Fin 191) (iso : Nonempty (target i ≃g G)) :
    ∃ j, Nonempty (target (index j) ≃g G) := by
  rcases partition i with eq | miss
  · exact ⟨revIndex i, by rw [eq]; exact iso⟩
  obtain ⟨e⟩ := iso
  change graph 22 (Ramsey22.a i) ≃g G at e
  rcases of_decide_eq_true (List.all_eq_true.mp degrees i miss) with ⟨x, hx⟩ | reg
  · have h := least (e x)
    rw [e.degree_eq, deg] at h
    omega
  · obtain ⟨x, rfl⟩ := e.surjective v
    rw [e.degree_eq, reg x] at deg
    contradiction

end RamseyDelete

/- Elementary upper bounds R(3,3) ≤ 6, R(3,4) ≤ 9 and R(3,5) ≤ 14. -/

namespace RamseySmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

-- An independent k-set among the non-neighbours extends by the deleted vertex.
theorem peel (G : SimpleGraph V) (h3 : G.CliqueFree 3)
    (hk : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (G.induce (Gᶜ.neighborSet v)).CliqueFree 3 ∧
    (G.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree k := by
  have eq : (G.induce (Gᶜ.neighborSet v))ᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨h3.cliqueFreeOn, ?_⟩
  intro t ht hc
  exact hk (insert v t) (hc.insert (fun _ hb => ht hb))

variable [Fintype V]

-- In a triangle-free graph every open neighbourhood is independent.
theorem degree_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  have independent : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree h3 v
  exact lt_of_not_ge fun h => hk.mono h (G.neighborFinset v) ⟨independent, rfl⟩

theorem r33_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have lo := degree_lt G h3 hc v
  have hi := degree_lt Gᶜ hc (by simpa using h3 : Gᶜᶜ.CliqueFree 3) v
  rw [G.degree_compl] at hi
  omega

theorem r34_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    Fintype.card V ≤ 8 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  -- Equality would force a cubic graph on nine vertices.
  have forced (w : V) : G.degree w = 3 ∧ Fintype.card V = 9 := by
    have up := degree_lt G h3 hc w
    obtain ⟨ht, hi⟩ := peel G h3 hc w
    have rem := r33_card _ ht hi
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
    omega
  have deg (w : V) : G.degree w = 3 := (forced w).1
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp only [deg, sum_const, card_univ, nsmul_eq_mul, (forced v).2] at handshake
  omega

theorem r35_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    Fintype.card V ≤ 13 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have up := degree_lt G h3 hc v
  obtain ⟨ht, hi⟩ := peel G h3 hc v
  have rem := r34_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
  omega

theorem r35_of_card (G : SimpleGraph V) (card : 14 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : False :=
  (Nat.not_lt_of_ge (r35_card G h3 hc)) card

theorem r35 : ∀ G : SimpleGraph (Fin 14), G.CliqueFree 3 → Gᶜ.CliqueFree 5 → False :=
  fun G => r35_of_card G (by simp)

end RamseySmall

namespace RamseyFive
open SimpleGraph Finset
open scoped Classical

def saturated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

theorem pullback {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (sat : saturated G) : saturated H := by
  intro x y ne no
  obtain ⟨z, h, k⟩ := sat (e x) (e y) (fun he => ne (e.injective he))
    (fun edge => no (e.map_adj_iff.mp edge))
  obtain ⟨w, rfl⟩ := e.surjective z
  exact ⟨w, e.map_adj_iff.mp h, e.map_adj_iff.mp k⟩

end RamseyFive

namespace RamseyFive
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V]

abbrev MaximalFive (G : SimpleGraph V) : Prop :=
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
    ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) G

def TwoFive (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ x y, x ≠ y ∧ G.degree x = 5 ∧ G.degree y = 5 ∧
    ∀ z, z ≠ x → z ≠ y → G.degree z = 6

private theorem mono_degree {G H : SimpleGraph V} (le : G ≤ H) (x : V) :
    G.degree x ≤ H.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  exact (H.mem_neighborFinset x y).mpr (le ((G.mem_neighborFinset x y).mp hy))

-- Each endpoint of a new edge must have gone from degree five to six.
private theorem endpoint {G H : SimpleGraph V} (le : G ≤ H)
    (lo : ∀ u, 5 ≤ G.degree u) (tri : H.CliqueFree 3) (small : Hᶜ.CliqueFree 7)
    {x y : V} (edge : H.Adj x y) (miss : ¬ G.Adj x y) :
    G.degree x = 5 ∧ H.degree x = 6 := by
  have sub : insert y (G.neighborFinset x) ⊆ H.neighborFinset x := by
    intro z hz
    apply (H.mem_neighborFinset x z).mpr
    rcases mem_insert.mp hz with rfl | h
    · exact edge
    · exact le ((G.mem_neighborFinset x z).mp h)
  have fresh : y ∉ G.neighborFinset x := fun h => miss ((G.mem_neighborFinset x y).mp h)
  have inc := card_le_card sub
  rw [card_insert_of_notMem fresh, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at inc
  have up := RamseySmall.degree_lt H tri small x
  have low := lo x
  omega

theorem maximal_of_criterion (G : SimpleGraph V) [d : DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7)
    (minimum : ∃ v, G.degree v = 5 ∧ ∀ w, G.degree v ≤ G.degree w)
    (criterion : saturated G ∨ TwoFive G) : MaximalFive G := by
  -- The predicate under Maximal uses classical adjacency decisions.
  have hd : d = fun u v => Classical.propDecidable (G.Adj u v) := Subsingleton.elim _ _
  subst d
  refine ⟨⟨tri, small, minimum⟩, ?_⟩
  intro H good le x y edge
  by_contra miss
  obtain ⟨ht, hs, v, dv, _⟩ := good
  rcases criterion with sat | ⟨p, q, _, _, _, rest⟩
  · obtain ⟨z, xz, yz⟩ := sat x y edge.ne miss
    exact ht {x, y, z} (is3Clique_triple_iff.mpr ⟨edge, le xz, le yz⟩)
  obtain ⟨u, du, least⟩ := minimum
  have low (w : V) : 5 ≤ G.degree w := du.ge.trans (least w)
  obtain ⟨gx, dx⟩ := endpoint le low ht hs edge miss
  obtain ⟨gy, dy⟩ := endpoint le low ht hs edge.symm (fun h => miss h.symm)
  have gv := le_antisymm ((mono_degree le v).trans dv.le) (low v)
  have only (w : V) (dw : G.degree w = 5) : w = p ∨ w = q := by
    by_contra! h
    have := rest w h.1 h.2
    omega
  have vx : v ≠ x := fun h => by rw [h, dx] at dv; contradiction
  have vy : v ≠ y := fun h => by rw [h, dy] at dv; contradiction
  rcases only x gx with ex | ex <;> rcases only y gy with ey | ey <;>
    rcases only v gv with ev | ev <;>
    first | exact edge.ne (ex.trans ey.symm)
          | exact vx (ev.trans ex.symm)
          | exact vy (ev.trans ey.symm)
end RamseyFive

namespace RamseyWalks

open SimpleGraph Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

-- Count walks with fixed endpoints by choosing the first step.
def walks (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → ℕ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z ∈ G.neighborFinset x, walks G k z y

-- Keep multiplicities, since different vertices can have equal diagonal counts.
def closed5 (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  (univ : Finset V).val.map fun x => walks G 5 x x

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem walks_iso (e : G ≃g H) (k : ℕ) (x y : V) :
    walks G k x y = walks H k (e x) (e y) := by
  induction k generalizing x with
  | zero =>
    have he : e x = e y ↔ x = y := e.injective.eq_iff
    simp only [walks, he]
  | succ k ih =>
    simp only [walks]
    refine Finset.sum_equiv e.toEquiv ?_ ?_
    · intro z
      rw [G.mem_neighborFinset, H.mem_neighborFinset]
      exact e.map_adj_iff.symm
    · intro z _
      exact ih z

theorem closed5_iso (e : G ≃g H) : closed5 G = closed5 H := by
  have diag : (fun x => walks G 5 x x) = (fun y => walks H 5 y y) ∘ e.toEquiv :=
    funext fun x => walks_iso e 5 x x
  unfold closed5
  rw [diag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem not_iso_of_closed5_ne (h : closed5 G ≠ closed5 H) : ¬Nonempty (G ≃g H) := by
  rintro ⟨e⟩
  exact h (closed5_iso e)

theorem census_nonisomorphic (A : Fin 191 → SimpleGraph V) [∀ i, DecidableRel (A i).Adj]
    (h : Function.Injective (fun i => closed5 (A i))) :
    ∀ i j, i ≠ j → ¬Nonempty (A i ≃g A j) := by
  intro i j hij
  exact not_iso_of_closed5_ne (fun eq => hij (h eq))


end RamseyWalks

namespace RamseyWalks

-- Sum over natural indices below n without constructing Finset or Fintype values.
def total (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n

def common (n : ℕ) (adj : List ℕ) (v i : ℕ) : ℕ :=
  let both := adj[v]?.getD 0 &&& adj[i]?.getD 0
  total n fun z => if both.testBit z then 1 else 0

def diagonal5 (n : ℕ) (adj : List ℕ) (v : ℕ) : ℕ :=
  total n fun i => common n adj v i *
    total n fun j => if (adj[i]?.getD 0).testBit j then common n adj v j else 0

def score (n : ℕ) (adj : List ℕ) : ℕ :=
  total n fun v => diagonal5 n adj v ^ 3

open SimpleGraph Finset

theorem total_eq_sum (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← show total k f = ∑ i : Fin k, f i.castSucc.val from ih]
    rfl

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (adj : List ℕ)
    (edge : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)

private theorem step_sum (x : Fin n) (g : Fin n → ℕ) :
    (∑ y ∈ G.neighborFinset x, g y) = ∑ y : Fin n, if G.Adj x y then g y else 0 := by
  rw [G.neighborFinset_eq_filter, Finset.sum_filter]

-- Group the first two steps by their endpoint i, with arbitrary suffix weight g.
include edge in
private theorem two_steps (x : Fin n) (g : Fin n → ℕ) :
    (∑ y ∈ G.neighborFinset x, ∑ i ∈ G.neighborFinset y, g i) =
      ∑ i : Fin n, common n adj x.val i.val * g i := by
  calc
    _ = ∑ y ∈ G.neighborFinset x, ∑ i : Fin n, if G.Adj y i then g i else 0 :=
      Finset.sum_congr rfl (fun y _ => step_sum G y g)
    _ = ∑ i : Fin n, ∑ y ∈ G.neighborFinset x, if G.Adj y i then g i else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [step_sum, common, total_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro y _
      simp only [Nat.testBit_and, Bool.and_eq_true, ← edge, G.adj_comm i y]
      by_cases h : G.Adj x y <;> by_cases k : G.Adj y i <;> simp [h, k]

private theorem split_two (k : ℕ) (x y : Fin n) :
    walks G (k + 2) x y =
      ∑ a ∈ G.neighborFinset x, ∑ i ∈ G.neighborFinset a, walks G k i y := by
  simp only [walks]

include edge in
private theorem walks_two (x y : Fin n) : walks G 2 x y = common n adj y.val x.val := by
  rw [split_two G 0, two_steps G adj edge]
  simp [walks, mul_ite, common, Nat.and_comm]

include edge in
theorem walks_five (x : Fin n) : walks G 5 x x = diagonal5 n adj x.val := by
  rw [split_two G 3, two_steps G adj edge, diagonal5, total_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [walks, step_sum, total_eq_sum]
  simp only [walks_two G adj edge, ← edge]

include edge in
theorem score_eq :
    ((closed5 G).map (fun v => v ^ 3)).sum = score n adj := by
  rw [closed5, Multiset.map_map, score, total_eq_sum]
  change (∑ x : Fin n, walks G 5 x x ^ 3) = _
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun a : ℕ => a ^ 3) (walks_five G adj edge x))


end RamseyWalks

namespace RamseyWalks

-- Primitive arithmetic only. There is no dependency on a graph representation.
def fastTotal (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i s => s + f i) n

-- Discard one maximal set bit per iteration, stopping on the empty mask.
def pop (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ go m => if m = 0 then 0 else go (m % (1 <<< m.log2)) + 1) fuel

def fastCommon (n : Nat) (adj : List Nat) (v i : Nat) : Nat :=
  pop n ((adj[v]?.getD 0 &&& adj[i]?.getD 0) % (1 <<< n))

def fastDiagonal (n : Nat) (adj : List Nat) (v : Nat) : Nat :=
  fastTotal n fun i =>
    let w := fastCommon n adj v i
    if w = 0 then 0 else w *
      fastTotal n fun j => if (adj[i]?.getD 0).testBit j then fastCommon n adj v j else 0

def fastScore (n : Nat) (adj : List Nat) : Nat :=
  fastTotal n fun v => fastDiagonal n adj v ^ 3

end RamseyWalks

namespace RamseyWalks

open RamseyMask Finset

private theorem pop_card (n k m : ℕ) (hk : k ≤ n) (bound : m < 2 ^ k) :
    pop k m = (maskSet n m).card := by
  induction k generalizing m with
  | zero =>
    have hz : m = 0 := by simpa using bound
    subst m
    simp [pop, maskSet]
  | succ k ih =>
    change (if m = 0 then 0 else pop k (m % (1 <<< m.log2)) + 1) = _
    by_cases h : m = 0
    · subst m
      simp [maskSet]
    rw [if_neg h]
    have log : m.log2 < k + 1 := (Nat.log2_lt h).mpr bound
    have lt : m.log2 < n := lt_of_lt_of_le log hk
    have smaller : m % (1 <<< m.log2) < 2 ^ k := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ log))
    rw [maskSet_insert h lt, Finset.card_insert_of_notMem, ih _ (by omega) smaller]
    simp [Nat.one_shiftLeft]

theorem fastCommon_eq (n : ℕ) (adj : List ℕ) (v i : ℕ) :
    fastCommon n adj v i = common n adj v i := by
  let m := adj[v]?.getD 0 &&& adj[i]?.getD 0
  change pop n (m % (1 <<< n)) = total n (fun z => if m.testBit z then 1 else 0)
  rw [Nat.one_shiftLeft, pop_card n n _ le_rfl (Nat.mod_lt _ (Nat.pow_pos (by decide))),
    total_eq_sum, Finset.sum_boole, Nat.cast_id, maskSet]
  apply congrArg Finset.card
  ext j
  simp [Nat.testBit_mod_two_pow]

theorem fastScore_eq (n : ℕ) (adj : List ℕ) : fastScore n adj = score n adj := by
  have sums (k : ℕ) (f : ℕ → ℕ) : fastTotal k f = total k f := rfl
  have hz (x y : ℕ) : (if x = 0 then 0 else x * y) = x * y := by
    by_cases h : x = 0 <;> simp [h]
  simp only [fastScore, score, fastDiagonal, diagonal5, fastCommon_eq, sums, hz]

end RamseyWalks

/- Numeric separation certificate. Its connection to each graph is a separate obligation. -/
namespace RamseyScores

def values : List ℕ :=
  [53969280, 66832424, 68271256, 69216944, 69221936, 70180488, 70591072, 81830608,
   82951680, 83144352, 83690488, 84041224, 84601424, 84955944, 84956088, 85195896,
   85214088, 85390448, 85627800, 85648152, 86373808, 86455360, 86847328, 87279608,
   87289352, 87493408, 87522016, 88430976, 88507680, 88722184, 88912840, 89045712,
   89662896, 89973824, 89994368, 90563264, 90868752, 100094264, 100764096, 101790704,
   101954240, 102240232, 102751896, 102905592, 103488456, 103490280, 103622224, 103803616,
   104070168, 104747000, 104824096, 104880776, 105128072, 105380264, 105488072, 105586992,
   105755088, 105788832, 105896352, 106555336, 106565328, 106655232, 106701112, 106744312,
   106749784, 107051472, 107512304, 107516008, 108503496, 108805712, 108871760, 109027648,
   109063896, 109086120, 109128168, 109163160, 109203096, 109212816, 109567040, 109988616,
   110092440, 110190920, 110213392, 110403512, 110411000, 110524688, 110620728, 110629552,
   111567264, 111612936, 111639264, 111784272, 112925272, 112987200, 113053248, 113510824,
   113512272, 120914632, 121493952, 122326688, 123010544, 123142736, 123801616, 124203472,
   124601488, 125151992, 125185736, 125309768, 125538824, 125976960, 126002704, 126322464,
   127432648, 128369264, 128423360, 128637488, 128845664, 128861600, 128891256, 129076160,
   129469376, 129828984, 130311808, 131213600, 131412880, 131514440, 132018248, 132295920,
   132422704, 132529400, 132772616, 132975360, 133000320, 133823328, 133879288, 134008800,
   134129168, 134255368, 134350400, 134446696, 134601216, 134813648, 135148008, 135410576,
   135461832, 135756664, 135833160, 136995904, 137179936, 138378152, 138433400, 138488216,
   138906912, 140485104, 140493552, 140515432, 145020080, 145837512, 146693824, 147431872,
   148864272, 150202840, 152137416, 153381904, 153485296, 157541224, 158622224, 158986776,
   160339080, 160604992, 161860904, 161923056, 163695072, 163757880, 163890864, 164860640,
   165196352, 166001600, 167948080, 170217120, 170222832, 173908272, 173966832, 174189648,
   174276440, 181101504, 186456160, 193685776, 204533328, 223976240, 225195960]

theorem size : values.length = 191 := by decide +kernel

theorem separated : values.Nodup := by
  have c : List.IsChain (· < ·) values := by decide +kernel
  have p : values.Pairwise (· < ·) := List.isChain_iff_pairwise.mp c
  exact p.imp (fun {x y} h => ne_of_lt h)

def expected (i : Fin 191) : ℕ := values.get (i.cast size.symm)

theorem distinct : Function.Injective expected := by
  intro i j h
  have eq : i.cast size.symm = j.cast size.symm := separated.get_inj_iff.mp h
  exact Fin.ext (congrArg Fin.val eq)

end RamseyScores

namespace RamseyMask

open SimpleGraph Finset

def setOfMask (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Bit t of a column records membership in row t.
def column (i : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.bit (r.testBit i) (column i rs)

theorem column_bit (i : Nat) (rows : List Nat) (t : Nat) (ht : t < rows.length) :
    (column i rows).testBit t = rows[t].testBit i := by
  induction rows generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    cases t with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ t =>
      rw [column, Nat.testBit_bit_succ]
      exact ih t (Nat.lt_of_succ_lt_succ ht)

-- Process vertices k-1 down to 0. The two masks record forbidden vertices
-- and the rows still containing every selected vertex, respectively.
def coverDFS (adj columns : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, possible => possible != 0
  | k + 1, blocked, possible =>
    coverDFS adj columns k blocked possible &&
      (blocked.testBit k || coverDFS adj columns k (blocked ||| adj[k]?.getD 0)
        (possible &&& columns[k]?.getD 0))

def checkCover (n : Nat) (adj rows columns : List Nat) : Bool :=
  (List.range n).all (fun i => columns[i]?.getD 0 == column i rows) &&
    coverDFS adj columns n 0 (2 ^ rows.length - 1)

private theorem dfs_sound {n : Nat} (G : SimpleGraph (Fin n)) (adj columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (S : Finset (Fin n)) (hS : Gᶜ.IsClique S)
    (k blocked possible : Nat) (hk : k ≤ n)
    (free : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false)
    (ok : coverDFS adj columns k blocked possible = true) :
    ∃ t, possible.testBit t = true ∧
      ∀ i ∈ S, i.val < k → (columns[i.val]?.getD 0).testBit t = true := by
  induction k generalizing blocked possible with
  | zero =>
    have h : possible ≠ 0 := by simpa [coverDFS] using ok
    have hex : ∃ t, possible.testBit t = true := by
      by_contra hnone
      apply h
      apply Nat.eq_of_testBit_eq
      intro t
      cases he : possible.testBit t with
      | false => exact (Nat.zero_testBit t).symm
      | true => exact (hnone ⟨t, he⟩).elim
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    rw [coverDFS, Bool.and_eq_true] at ok
    let v : Fin n := ⟨k, hk⟩
    have lower : k ≤ n := Nat.le_of_succ_le hk
    by_cases hv : v ∈ S
    · have hz : blocked.testBit k = false := free v hv (Nat.lt_succ_self _)
      have take := ok.2
      rw [hz, Bool.false_or] at take
      have next : ∀ i ∈ S, i.val < k → (blocked ||| adj[k]?.getD 0).testBit i.val = false := by
        intro i hi hik
        have hne : v ≠ i := fun h => (Nat.ne_of_lt hik) (congrArg Fin.val h.symm)
        have hn : ¬ (adj[k]?.getD 0).testBit i.val = true :=
          fun h => (hS hv hi hne).2 ((hAdj v i).mpr h)
        rw [Nat.testBit_or, free i hi (Nat.lt_succ_of_lt hik), Bool.false_or]
        exact Bool.eq_false_iff.mpr hn
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower next take
      rw [Nat.testBit_and, Bool.and_eq_true] at ht
      refine ⟨t, ht.1, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · rw [h]
        exact ht.2
    · have rest : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false :=
        fun i hi hik => free i hi (Nat.lt_succ_of_lt hik)
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower rest ok.1
      refine ⟨t, ht, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · have he : i = v := Fin.ext h
        exact (hv (he ▸ hi)).elim

theorem cover_of_check {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : checkCover n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S → ∃ r ∈ rows, S ⊆ setOfMask n r := by
  intro S hS
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨t, ht, hcol⟩ := dfs_sound G adj columns hAdj S hS n 0 _ le_rfl
    (fun i _ _ => Nat.zero_testBit i.val) ok.2
  have hlt : t < rows.length := by simpa using ht
  refine ⟨rows[t], List.getElem_mem hlt, ?_⟩
  intro i hi
  have hc : columns[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have h := hcol i hi i.isLt
  rw [hc, column_bit _ _ _ hlt] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

-- Remove the highest bit six times. Zero remains zero, so rows may be shorter.
def smallOK : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask => smallOK k (mask % (1 <<< mask.log2))

theorem small_of_check (n k mask : Nat) (ok : smallOK k mask = true) :
    (setOfMask n mask).card ≤ k := by
  induction k generalizing mask with
  | zero =>
    have hz : mask = 0 := eq_of_beq ok
    simp [hz, setOfMask]
  | succ k ih =>
    let rest := mask % (1 <<< mask.log2)
    have top (x : Fin n) (hx : x ∈ setOfMask n mask \ setOfMask n rest) :
        x.val = mask.log2 := by
      obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hx
      have hit := (Finset.mem_filter.mp hmem).2
      have hne : mask ≠ 0 := by
        intro hz
        simp [hz] at hit
      apply le_antisymm ((Nat.le_log2 hne).mpr (Nat.ge_two_pow_of_testBit hit))
      by_contra! lt
      apply hout
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [rest, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hit, lt,
        decide_true, Bool.and_self]
    have hone : (setOfMask n mask \ setOfMask n rest).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => Fin.ext ((top x hx).trans (top y hy).symm)
    exact Finset.card_le_card_sdiff_add_card.trans
      ((Nat.add_le_add hone (ih rest ok)).trans_eq (Nat.add_comm 1 k))

def coverOK (n : Nat) (adj rows columns : List Nat) : Bool :=
  checkCover n adj rows columns && rows.all (smallOK 6)

theorem coverIndex {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S →
      ∃ a : Fin rows.length, S ⊆ setOfMask n (rows.get a) := by
  intro S hS
  rw [coverOK, Bool.and_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨a, hsub⟩

theorem noSeven {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) : Gᶜ.CliqueFree 7 := by
  intro S hS
  rw [coverOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS.isClique
  have hle := (Finset.card_le_card hsub).trans (small_of_check n 6 r (ok.2 r hr))
  rw [hS.card_eq] at hle
  exact (by decide : ¬ (7 : ℕ) ≤ 6) hle

end RamseyMask

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts0 : List Edge := [(4,18),(5,21)]
private def fixed0 : List Lock := [((0,3),443),((0,11),18611),((0,19),541349),((0,20),1312069),((0,21),2115203),((1,2),439),((1,12),12595),((1,18),329027),((1,19),2623114),((1,20),1057114),((2,13),12597),((2,16),70437),((2,17),151605),((2,21),2623116),((3,14),18618),((3,15),35034),((3,17),141370),((3,18),1312076),((4,9),947),((4,10),1491),((4,16),74035),((4,19),526524),((4,21),2099418),((5,6),499),((5,10),1955),((5,15),49331),((5,18),267045),((5,20),1052988),((6,9),1987),((6,12),340289),((6,14),49363),((6,17),172115),((6,19),1868868),((7,12),4533),((7,13),8627),((7,16),66467),((7,17),147635),((7,18),263621),((7,20),1049052),((8,11),2490),((8,14),16819),((8,15),33235),((8,17),139571),((8,19),525228),((8,21),2098634),((9,11),527020),((9,13),74531),((9,15),50819),((9,20),2036224),((10,11),576644),((10,12),268037),((10,13),75075),((10,17),3032576),((11,16),2173002),((11,18),3065856),((12,15),1226768),((12,21),3035648),((13,14),155699),((13,19),2043904),((14,16),213539),((14,20),1885188),((15,16),3507264)]
private def outcomes0 : List Result := [
  .inr (127,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (72,[1,5,2,4,0,10,7,13,6,8,9,19,11,15,12,14,16,17,3,20,18,21]),
  .inr (73,[5,2,4,1,11,0,8,6,14,7,9,10,19,12,15,16,13,18,21,17,20,3]),
  .inr (31,[3,4,2,5,1,0,13,10,11,12,19,15,16,8,9,17,18,14,6,20,21,7])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges0 :
    locks (Ramsey22.a 127) opts0 fixed0 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases0 :
    casesOK (Ramsey22.a 127) opts0.sublists outcomes0 = true := by decide +kernel

theorem down0 (D : SimpleGraph (Fin 22)) (le : D ≤ target 127) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges0 cases0 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts1 : List Edge := [(7,21),(8,20),(16,19)]
private def fixed1 : List Lock := [((0,17),131191),((0,18),262759),((0,19),528505),((0,20),1052851),((0,21),2101587),((1,3),4219),((1,13),8375),((1,14),16727),((1,15),33447),((1,19),655478),((2,3),8381),((2,12),4215),((2,16),67975),((2,20),1179830),((2,21),2228566),((3,11),76169),((3,17),1188024),((3,18),791144),((4,9),631),((4,10),1367),((4,11),2455),((4,15),41141),((4,16),70035),((4,18),393334),((5,8),375),((5,10),1639),((5,11),2727),((5,14),671860),((5,16),70307),((5,21),2625656),((6,7),247),((6,11),3399),((6,13),24917),((6,15),819812),((6,16),70979),((6,20),1315426),((7,10),3463),((7,14),24981),((7,18),1315490),((7,19),663732),((8,9),1863),((8,15),43397),((8,18),2364738),((8,19),672084),((9,13),41637),((9,14),52741),((9,17),393830),((9,21),2364994),((10,13),27909),((10,17),445444),((10,20),1379842),((11,12),72067),((11,19),714756),((12,13),12473),((12,14),20825),((12,15),37545),((12,17),1183922),((13,18),452612),((14,20),3694616),((15,21),2477056),((16,17),1288320)]
private def outcomes1 : List Result := [
  .inr (151,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (72,[1,2,3,5,7,14,9,0,6,12,8,11,13,15,16,17,10,18,20,21,19,4]),
  .inr (73,[2,1,3,5,7,9,13,6,0,8,12,10,14,15,18,16,11,17,20,21,4,19]),
  .inl 3150226,
  .inr (96,[1,4,3,2,12,15,16,13,14,6,7,17,8,9,11,10,0,21,20,5,18,19]),
  .inr (31,[3,2,6,4,13,17,19,1,11,9,12,16,10,8,18,14,0,21,20,7,15,5]),
  .inr (31,[4,5,7,3,12,19,18,10,0,13,8,15,11,9,14,17,1,20,21,6,2,16]),
  .inl 3150226]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges1 :
    locks (Ramsey22.a 151) opts1 fixed1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases1 :
    casesOK (Ramsey22.a 151) opts1.sublists outcomes1 = true := by decide +kernel

theorem down1 (D : SimpleGraph (Fin 22)) (le : D ≤ target 151) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges1 cases1 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts2 : List Edge := [(0,21),(1,20)]
private def fixed2 : List Lock := [((0,15),32831),((0,17),131231),((0,18),266347),((0,20),1071393),((1,14),16447),((1,16),65647),((1,19),532631),((1,21),2140690),((2,9),575),((2,10),9415),((2,11),2359),((2,12),4207),((2,18),393422),((2,21),2760852),((3,8),319),((3,10),5323),((3,11),2619),((3,13),8351),((3,19),590029),((3,20),1380456),((4,6),127),((4,10),9875),((4,12),4667),((4,16),81981),((4,18),295482),((4,20),1098036),((5,7),191),((5,10),5475),((5,13),8503),((5,17),163902),((5,19),540981),((5,21),2146872),((6,9),4715),((6,11),6499),((6,14),82029),((6,15),1614148),((6,21),2429128),((7,8),5571),((7,11),7811),((7,14),2380424),((7,15),163998),((7,20),1381568),((8,9),2867),((8,17),172310),((8,18),1333536),((8,21),2664720),((9,16),86569),((9,19),2664976),((9,20),1333792),((10,14),2383360),((10,15),1617152),((11,16),88353),((11,17),174610),((12,13),13507),((12,15),299562),((12,17),397514),((12,19),595137),((13,14),549141),((13,16),598213),((13,18),402626),((14,17),2277912),((15,16),1163556),((18,19),984256)]
private def outcomes2 : List Result := [
  .inr (156,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (110,[0,1,17,7,10,16,15,9,18,8,11,12,14,13,20,5,19,4,3,21,6,2]),
  .inr (110,[1,0,7,17,16,10,9,15,8,18,11,12,13,14,5,20,4,19,21,3,2,6]),
  .inr (77,[0,1,15,14,12,13,11,10,9,8,4,5,6,7,20,21,18,19,16,17,2,3])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges2 :
    locks (Ramsey22.a 156) opts2 fixed2 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases2 :
    casesOK (Ramsey22.a 156) opts2.sublists outcomes2 = true := by decide +kernel

theorem down2 (D : SimpleGraph (Fin 22)) (le : D ≤ target 156) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges2 cases2 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts3 : List Edge := [(2,6),(3,7),(4,16),(14,15),(18,21)]
private def fixed3 : List Lock := [((0,13),8599),((0,14),17003),((0,16),67691),((0,20),1050187),((0,21),2098083),((1,12),6535),((1,15),33943),((1,17),131479),((1,18),262763),((1,19),526443),((2,3),560141),((2,5),2471),((2,9),919),((2,14),225540),((2,18),296085),((3,4),1627),((3,8),875),((3,13),3155466),((3,17),393833),((4,5),883),((4,11),2455),((4,12),135573),((4,21),2105750),((5,10),1643),((5,13),225568),((5,15),430241),((5,20),1065578),((6,7),979),((6,12),217440),((6,13),25426),((6,15),560201),((6,21),2114154),((7,14),25490),((7,16),209284),((7,19),558229),((7,20),1057942),((8,10),1431),((8,15),39301),((8,18),394065),((8,19),737632),((8,20),1065810),((9,11),2667),((9,12),136097),((9,15),296593),((9,16),82538),((9,19),787049),((10,12),40069),((10,14),1066570),((10,16),1117258),((10,17),165013),((11,13),2107782),((11,14),84074),((11,17),137605),((11,18),788585),((12,20),1677316),((13,19),765956),((16,18),868456),((17,20),1458768),((17,21),2240900),((19,21),2693160)]
private def outcomes3 : List Result := [
  .inr (157,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (103,[3,2,1,13,7,14,0,8,5,11,6,4,20,18,19,16,12,15,21,9,10,17]),
  .inr (97,[3,0,13,1,12,7,9,2,10,4,5,6,15,20,19,14,18,21,11,17,16,8]),
  .inr (39,[0,1,2,5,11,8,4,3,9,10,7,6,17,20,21,12,16,19,18,15,14,13]),
  .inr (99,[3,0,5,11,1,9,6,17,4,15,13,7,19,18,16,12,2,8,21,10,14,20]),
  .inr (43,[4,3,2,12,0,14,1,18,6,16,11,9,19,17,15,13,5,8,20,7,10,21]),
  .inr (38,[1,0,9,4,3,13,8,2,10,7,6,12,21,16,20,11,5,18,14,19,15,17]),
  .inr (10,[3,0,1,5,4,14,2,7,9,16,10,8,17,21,20,11,6,12,18,13,15,19]),
  .inr (98,[0,3,19,5,4,14,9,17,21,11,6,12,20,13,1,2,16,15,8,10,7,18]),
  .inr (41,[2,1,3,8,6,19,0,21,13,20,14,12,15,18,4,5,7,11,17,9,10,16]),
  .inr (37,[2,3,14,0,11,10,16,1,18,9,6,7,13,19,5,4,20,21,12,17,15,8]),
  .inr (9,[1,2,6,0,10,11,3,4,17,15,9,8,14,21,7,5,20,19,16,12,18,13]),
  .inr (37,[5,4,8,11,0,21,12,20,13,17,15,19,18,7,2,3,1,10,16,9,6,14]),
  .inr (8,[7,4,3,12,0,17,1,21,11,20,15,13,16,14,6,5,2,8,19,9,10,18]),
  .inr (7,[4,2,19,1,0,9,14,7,11,17,21,16,10,18,5,3,6,8,13,15,20,12]),
  .inr (1,[3,0,4,6,1,18,2,8,12,16,10,13,21,17,9,7,5,15,20,14,11,19]),
  .inr (104,[0,3,18,8,11,7,10,6,14,4,5,9,12,15,16,17,21,19,1,20,13,2]),
  .inr (54,[2,0,3,11,13,7,1,9,12,8,6,14,16,17,15,18,20,19,5,21,10,4]),
  .inr (40,[2,5,18,1,13,8,12,0,14,6,7,9,10,16,15,11,21,19,3,20,17,4]),
  .inr (16,[2,0,4,3,15,9,6,1,13,10,8,11,14,20,17,16,19,18,7,21,12,5]),
  .inr (45,[3,1,13,16,0,17,9,11,14,8,7,20,21,10,12,15,2,19,5,18,6,4]),
  .inr (21,[5,2,3,19,1,17,0,20,10,11,9,13,21,16,15,14,4,18,7,12,8,6]),
  .inr (11,[3,1,16,2,5,10,12,0,18,9,8,15,19,14,17,11,7,21,4,20,13,6]),
  .inr (3,[2,0,5,3,6,12,1,4,13,14,10,15,18,21,20,11,8,19,7,17,16,9]),
  .inr (41,[4,5,16,6,8,11,17,7,15,9,10,18,13,12,2,1,21,19,0,20,14,3]),
  .inr (17,[6,0,4,11,10,20,3,17,18,12,8,14,19,15,7,1,16,21,2,13,9,5]),
  .inr (8,[6,5,18,0,12,8,19,2,16,9,10,14,11,13,7,4,21,17,1,20,15,3]),
  .inr (2,[6,2,7,0,11,13,9,3,18,15,10,12,14,17,8,5,20,19,4,21,16,1]),
  .inr (9,[7,5,13,10,0,19,16,20,14,12,18,21,17,8,1,2,4,11,3,15,9,6]),
  .inr (2,[8,5,1,11,0,19,4,20,14,21,16,17,18,12,6,2,3,13,9,15,10,7]),
  .inr (1,[9,7,19,1,6,15,20,5,21,14,11,17,12,13,3,0,8,18,2,16,10,4]),
  .inr (0,[2,8,5,10,11,18,7,1,16,15,20,12,17,14,3,9,0,19,4,13,21,6])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges3 :
    locks (Ramsey22.a 157) opts3 fixed3 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases3 :
    casesOK (Ramsey22.a 157) opts3.sublists outcomes3 = true := by decide +kernel

theorem down3 (D : SimpleGraph (Fin 22)) (le : D ≤ target 157) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges3 cases3 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts4 : List Edge := [(2,7),(3,8),(5,14),(13,15),(19,20)]
private def fixed4 : List Lock := [((0,14),17223),((0,15),35123),((0,16),65723),((0,19),525003),((0,21),2098503),((1,12),4283),((1,13),9387),((1,17),132423),((1,18),262983),((1,20),1050803),((2,3),140365),((2,4),2839),((2,5),3367),((2,12),405573),((2,16),625158),((3,11),2235),((3,15),115226),((3,18),266905),((3,20),1052857),((4,6),731),((4,10),1211),((4,13),12473),((4,19),590490),((4,21),2132274),((5,6),1259),((5,9),699),((5,18),1312945),((5,19),591018),((6,11),2887),((6,15),49990),((6,16),590538),((6,20),1180997),((7,8),2483),((7,14),82586),((7,15),100530),((7,17),135353),((7,21),2163882),((8,12),316176),((8,13),140613),((8,16),100658),((8,19),541510),((9,10),1739),((9,13),13001),((9,17),394053),((9,20),1313425),((9,21),2114374),((10,12),13481),((10,14),2114886),((10,15),2133254),((10,18),394565),((11,12),268945),((11,13),1060001),((11,14),51974),((11,17),1182001),((12,21),2256968),((14,20),1491204),((16,17),1282096),((16,18),381456),((17,19),684104),((18,21),2507076)]
private def outcomes4 : List Result := [
  .inr (158,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (97,[2,1,0,11,15,14,4,3,8,7,5,6,21,12,19,18,17,20,10,9,13,16]),
  .inr (107,[2,3,13,1,7,8,4,9,0,6,5,11,16,18,12,17,15,10,20,19,21,14]),
  .inr (40,[0,1,5,3,10,11,6,2,4,8,7,9,19,13,15,21,20,16,14,12,18,17]),
  .inr (99,[2,1,12,6,4,0,10,16,5,8,14,18,9,11,3,17,15,7,19,21,20,13]),
  .inr (37,[1,0,3,12,13,4,9,2,8,10,6,7,21,11,5,20,17,19,18,16,14,15]),
  .inr (43,[5,0,13,1,6,3,7,15,2,8,10,17,14,12,4,18,16,9,19,20,21,11]),
  .inr (8,[2,0,5,1,11,4,9,6,3,8,10,14,17,12,7,21,20,13,16,19,18,15]),
  .inr (100,[0,2,5,19,15,4,12,17,8,20,6,10,21,3,16,1,13,11,14,18,9,7]),
  .inr (38,[2,4,0,14,21,11,7,1,17,13,6,12,18,3,20,5,19,16,10,8,9,15]),
  .inr (48,[3,2,8,1,14,6,11,21,0,12,13,20,19,5,7,4,18,10,16,15,17,9]),
  .inr (11,[0,2,1,4,19,11,9,3,6,10,8,15,21,5,17,7,20,14,18,12,16,13]),
  .inr (38,[5,3,11,8,10,0,19,20,9,18,15,16,13,4,1,2,7,12,21,14,17,6]),
  .inr (7,[6,0,3,14,11,2,15,5,19,8,20,18,9,1,4,7,17,16,10,13,12,21]),
  .inr (10,[6,4,11,2,9,0,13,20,1,12,15,21,14,5,3,7,16,8,17,18,19,10]),
  .inr (1,[5,1,7,2,12,0,14,9,4,15,11,17,18,6,3,8,16,13,21,20,19,10]),
  .inr (108,[1,3,7,18,17,8,11,6,13,10,5,4,19,12,21,16,15,20,9,2,0,14]),
  .inr (39,[3,5,1,18,17,12,10,0,13,8,7,6,19,11,21,16,15,20,9,4,2,14]),
  .inr (61,[2,0,9,3,12,14,13,8,1,11,6,7,17,19,20,15,18,21,16,4,5,10]),
  .inr (16,[1,3,0,7,14,16,10,2,5,9,8,11,18,15,17,19,21,20,13,6,4,12]),
  .inr (45,[2,0,15,9,14,1,18,12,13,19,6,10,17,16,3,11,8,20,21,5,4,7]),
  .inr (9,[4,0,2,16,14,5,15,1,13,11,9,8,19,10,7,20,12,21,17,3,6,18]),
  .inr (21,[4,1,14,0,10,2,12,15,3,18,8,16,17,19,5,20,11,13,21,7,6,9]),
  .inr (2,[3,0,2,4,14,5,15,6,1,13,10,12,19,11,8,20,21,17,18,9,7,16]),
  .inr (48,[4,5,6,15,16,8,18,7,17,19,9,10,12,2,21,3,11,20,14,1,0,13]),
  .inr (10,[7,5,0,18,17,11,16,3,19,14,10,8,12,4,20,6,13,21,9,2,1,15]),
  .inr (25,[6,0,10,4,21,11,14,17,3,18,8,12,19,1,16,7,15,13,20,5,2,9]),
  .inr (3,[4,3,0,7,18,11,14,2,9,12,10,15,19,6,20,8,17,21,13,1,5,16]),
  .inr (11,[7,5,11,12,18,1,20,17,16,21,13,14,10,2,3,0,9,15,19,4,6,8]),
  .inr (1,[8,6,0,20,21,7,16,3,19,18,10,13,15,1,9,5,14,17,12,2,4,11]),
  .inr (3,[8,6,11,1,13,0,17,20,5,19,16,21,12,3,2,4,14,15,18,7,9,10]),
  .inr (0,[1,10,8,4,17,9,15,2,6,18,20,12,19,11,3,0,13,14,16,7,5,21])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges4 :
    locks (Ramsey22.a 158) opts4 fixed4 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases4 :
    casesOK (Ramsey22.a 158) opts4.sublists outcomes4 = true := by decide +kernel

theorem down4 (D : SimpleGraph (Fin 22)) (le : D ≤ target 158) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges4 cases4 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts5 : List Edge := [(0,1),(14,15)]
private def fixed5 : List Lock := [((0,14),156209),((0,16),102513),((0,19),565457),((0,21),2130373),((1,15),102514),((1,17),156210),((1,18),284178),((1,20),1068554),((2,4),70742),((2,5),37221),((2,9),263821),((2,13),41413),((2,14),89094),((2,17),1181965),((3,4),139929),((3,5),27178),((3,6),263373),((3,12),24074),((3,15),172425),((3,16),2165006),((4,8),37233),((4,11),23090),((4,20),1316369),((4,21),2629842),((5,7),41201),((5,10),22066),((5,18),299121),((5,19),549426),((6,9),263889),((6,11),72006),((6,14),86130),((6,17),172145),((6,20),1085765),((7,11),141705),((7,12),37317),((7,14),542346),((7,16),591046),((7,20),1311885),((8,9),140169),((8,10),70982),((8,14),88354),((8,18),295365),((8,19),2621838),((9,15),172593),((9,16),86578),((9,21),2124298),((10,13),28170),((10,15),296133),((10,17),394889),((10,21),2622606),((11,15),174369),((11,18),1313805),((11,19),544266),((12,13),29234),((12,17),1186081),((12,19),546322),((12,21),2167110),((13,16),2171234),((13,18),303313),((13,20),1190153),((16,17),3344672),((18,21),2916548),((19,20),1852936)]
private def outcomes5 : List Result := [
  .inr (159,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (123,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (101,[2,3,14,15,5,4,8,12,10,9,13,11,6,7,0,1,16,17,20,21,18,19]),
  .inr (77,[0,1,14,15,5,4,8,12,10,9,13,11,6,7,2,3,16,17,20,21,18,19])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges5 :
    locks (Ramsey22.a 159) opts5 fixed5 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases5 :
    casesOK (Ramsey22.a 159) opts5.sublists outcomes5 = true := by decide +kernel

theorem down5 (D : SimpleGraph (Fin 22)) (le : D ≤ target 159) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges5 cases5 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts6 : List Edge := [(2,6),(3,17),(7,20),(10,12),(15,16)]
private def fixed6 : List Lock := [((0,13),9307),((0,14),16603),((0,15),33227),((0,20),1050919),((0,21),2098771),((1,12),4579),((1,16),68635),((1,17),133671),((1,18),262363),((1,19),526631),((2,3),3343),((2,4),3607),((2,7),2471),((2,14),2249252),((2,18),463365),((3,5),491),((3,9),731),((3,12),266697),((3,21),2106458),((4,5),755),((4,8),475),((4,12),266961),((4,15),49370),((4,19),592921),((5,10),3367),((5,13),569636),((5,16),199205),((5,18),266721),((6,11),2267),((6,16),328793),((6,17),135905),((6,19),528865),((6,20),1057882),((7,10),1243),((7,13),24794),((7,16),199313),((7,21),2114258),((8,9),995),((8,14),49610),((8,16),593157),((8,17),657701),((8,21),3148070),((9,13),2106962),((9,15),49890),((9,19),593413),((9,20),3148326),((10,14),25690),((10,15),42314),((10,17),200197),((11,12),137765),((11,13),1059866),((11,14),2312720),((11,15),1083686),((11,18),330777),((12,20),1610020),((13,17),3366928),((14,19),708768),((18,20),1385496),((18,21),2420800),((19,21),2789412)]
private def outcomes6 : List Result := [
  .inr (160,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (102,[3,1,2,15,14,6,0,11,7,5,4,8,9,13,19,12,21,20,16,18,17,10]),
  .inr (106,[1,2,12,0,4,10,18,6,14,7,15,5,21,20,9,11,16,3,17,13,8,19]),
  .inr (44,[0,2,3,4,13,9,1,12,6,10,7,8,18,14,21,11,20,5,16,15,17,19]),
  .inr (105,[3,0,11,5,7,8,13,1,6,14,9,4,21,19,15,16,17,12,20,10,2,18]),
  .inr (42,[2,0,4,13,10,6,1,3,7,8,12,11,14,19,17,9,21,15,20,18,5,16]),
  .inr (47,[2,5,18,1,7,12,14,0,9,17,16,6,20,19,11,10,15,4,13,8,3,21]),
  .inr (12,[2,0,4,3,12,8,7,1,11,15,16,10,18,19,13,9,20,6,21,14,5,17]),
  .inr (111,[0,2,4,17,15,8,7,10,5,6,1,12,3,11,19,18,16,20,13,14,21,9]),
  .inr (46,[1,4,2,17,15,8,3,11,7,6,0,13,5,10,19,12,16,21,14,18,20,9]),
  .inr (52,[0,3,15,2,8,21,10,14,12,13,1,11,5,16,18,20,6,4,7,9,17,19]),
  .inr (18,[0,4,3,6,17,12,1,11,8,9,2,13,5,10,20,15,19,7,18,14,21,16]),
  .inr (53,[3,2,7,12,13,8,11,1,6,14,0,10,5,16,18,17,19,20,21,9,4,15]),
  .inr (15,[0,3,4,13,11,10,1,6,8,9,2,15,5,12,20,14,19,21,18,17,7,16]),
  .inr (20,[2,4,16,0,9,14,18,1,11,12,6,8,7,21,17,19,13,5,15,10,3,20]),
  .inr (4,[0,2,3,6,14,15,4,5,10,13,1,12,9,19,18,11,20,8,21,16,7,17]),
  .inr (98,[2,0,5,4,15,12,17,19,6,20,8,10,18,11,21,3,1,16,13,7,9,14]),
  .inr (37,[4,2,0,11,21,7,1,14,6,13,12,17,8,9,18,3,5,20,19,15,16,10]),
  .inr (37,[3,5,11,0,10,19,20,8,15,18,16,9,14,17,13,4,2,1,7,6,12,21]),
  .inr (7,[2,5,0,1,9,18,6,12,20,11,14,17,19,15,10,3,4,7,16,21,13,8]),
  .inr (41,[5,2,8,6,11,12,21,3,14,15,17,9,16,20,13,1,4,7,18,10,0,19]),
  .inr (9,[5,1,0,10,19,8,4,6,9,14,16,12,13,15,17,2,7,20,21,18,3,11]),
  .inr (8,[5,7,12,0,8,13,21,3,15,16,19,9,18,20,11,4,6,2,14,10,1,17]),
  .inr (1,[7,3,6,1,15,13,8,4,10,21,20,14,19,16,12,0,9,5,17,11,2,18]),
  .inr (41,[1,4,6,8,19,18,7,16,10,13,0,20,3,9,15,5,2,21,12,14,17,11]),
  .inr (8,[4,6,0,12,17,14,2,18,10,11,1,20,3,9,16,5,7,21,13,15,19,8]),
  .inr (9,[2,7,10,0,11,21,20,13,18,17,3,15,6,12,14,5,1,4,8,9,16,19]),
  .inr (1,[0,9,1,6,18,17,5,19,11,12,2,16,4,14,21,7,3,8,13,10,20,15]),
  .inr (17,[0,7,10,11,20,15,16,5,9,18,3,12,4,13,19,1,6,17,14,8,2,21]),
  .inr (2,[5,6,0,11,19,12,3,7,10,14,4,21,1,15,18,2,8,20,17,16,9,13]),
  .inr (2,[2,8,11,0,13,17,20,1,16,18,9,15,7,21,14,5,6,3,12,10,4,19]),
  .inr (0,[9,2,10,11,19,12,1,5,20,17,4,13,6,15,16,8,3,0,14,21,7,18])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges6 :
    locks (Ramsey22.a 160) opts6 fixed6 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases6 :
    casesOK (Ramsey22.a 160) opts6.sublists outcomes6 = true := by decide +kernel

theorem down6 (D : SimpleGraph (Fin 22)) (le : D ≤ target 160) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges6 cases6 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts7 : List Edge := [(3,8),(7,10),(12,13),(16,21),(18,20)]
private def fixed7 : List Lock := [((0,13),8811),((0,14),153861),((0,19),525419),((0,20),1049879),((0,21),2099811),((1,12),7267),((1,15),33899),((1,16),598170),((1,17),131739),((1,18),262763),((2,3),99357),((2,5),72741),((2,6),3399),((2,9),1065750),((2,13),221332),((2,18),399621),((3,11),2667),((3,12),37993),((3,14),25242),((3,21),2105962),((4,5),699),((4,6),1057370),((4,11),3351),((4,12),38165),((4,18),393881),((4,21),2122386),((5,8),2915),((5,14),2116258),((5,17),393897),((5,20),1057386),((6,7),747),((6,14),2116418),((6,16),72801),((6,17),396097),((7,8),396161),((7,12),202885),((7,15),229525),((7,20),1057434),((8,13),1073938),((8,16),72965),((8,19),1574166),((9,10),1643),((9,12),268897),((9,15),295529),((9,16),197273),((9,19),533098),((10,13),533610),((10,14),1066262),((10,17),138501),((10,18),269409),((11,13),420480),((11,15),40033),((11,19),2624610),((11,20),1202436),((14,15),1229076),((15,21),2659424),((16,20),1286168),((17,19),729240),((17,21),2251012),((18,19),827496)]
private def outcomes7 : List Result := [
  .inr (161,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (103,[0,1,15,2,5,10,6,12,3,4,7,9,21,17,20,11,19,14,13,18,8,16]),
  .inr (107,[1,0,6,8,7,5,14,2,12,10,3,4,19,21,20,15,9,16,18,11,17,13]),
  .inr (43,[1,2,8,3,6,10,11,5,4,9,0,7,20,21,19,16,15,14,12,17,18,13]),
  .inr (119,[1,3,18,11,19,5,4,17,14,7,10,6,2,0,21,8,15,20,12,9,16,13]),
  .inr (54,[1,3,19,0,12,10,6,20,2,14,13,21,5,4,16,8,15,7,11,17,9,18]),
  .inr (61,[3,1,11,14,12,6,10,2,20,21,0,13,4,5,16,18,8,17,19,7,15,9]),
  .inr (21,[0,3,18,2,10,8,9,4,5,13,1,12,7,6,21,11,15,17,19,16,20,14]),
  .inr (104,[1,2,7,17,12,5,13,6,16,15,8,4,10,18,14,20,0,19,11,9,21,3]),
  .inr (41,[0,3,11,1,13,10,14,7,2,12,6,9,17,16,15,20,4,19,8,18,21,5]),
  .inr (40,[3,4,8,11,10,7,17,0,15,16,1,6,12,18,14,20,2,19,13,9,21,5]),
  .inr (8,[1,3,8,4,11,10,15,2,7,13,0,9,19,18,16,20,6,17,12,14,21,5]),
  .inr (54,[5,4,7,18,16,6,10,9,15,17,11,8,1,3,12,21,2,19,13,14,20,0]),
  .inr (17,[2,5,20,1,19,8,9,17,7,15,11,12,3,4,18,13,6,21,10,14,16,0]),
  .inr (16,[7,5,9,16,14,8,12,1,17,20,3,10,6,4,13,21,2,18,15,11,19,0]),
  .inr (2,[4,1,13,5,14,10,16,3,8,17,0,15,9,7,18,21,6,19,11,12,20,2]),
  .inr (108,[2,0,19,7,9,14,5,16,6,4,12,15,18,13,17,11,21,10,3,20,1,8]),
  .inr (39,[4,2,19,1,9,14,7,16,0,6,11,15,18,13,17,10,21,8,5,20,3,12]),
  .inr (48,[1,0,12,6,14,13,9,3,7,10,2,11,15,17,16,18,21,19,5,20,4,8]),
  .inr (10,[2,1,12,0,9,15,10,6,3,8,4,13,18,19,17,16,20,14,5,21,7,11]),
  .inr (61,[4,5,17,9,16,10,6,15,8,7,19,18,3,1,12,13,20,11,0,21,2,14]),
  .inr (16,[6,4,18,0,13,12,8,19,2,11,15,21,7,5,14,10,17,9,3,20,1,16]),
  .inr (25,[4,3,18,11,21,8,9,6,16,13,0,14,5,2,20,15,17,19,1,12,7,10]),
  .inr (3,[1,5,19,0,13,16,10,8,2,15,6,17,7,9,18,14,20,12,3,21,4,11]),
  .inr (45,[5,4,17,15,21,7,6,11,12,10,16,8,9,13,14,18,3,19,0,20,2,1]),
  .inr (9,[3,6,19,2,17,18,9,20,1,8,10,12,16,13,14,15,7,11,0,21,4,5]),
  .inr (11,[4,6,10,11,19,8,13,0,17,14,2,9,12,16,18,20,3,21,5,15,7,1]),
  .inr (1,[2,4,15,0,12,11,10,5,3,13,1,14,20,19,21,16,9,18,6,17,8,7]),
  .inr (21,[7,6,17,14,21,9,8,20,15,16,19,11,0,3,10,12,5,18,1,13,4,2]),
  .inr (2,[9,7,19,2,18,16,10,20,6,12,11,21,4,1,14,15,8,13,0,17,3,5]),
  .inr (3,[7,9,12,11,18,10,16,4,20,21,3,14,1,5,13,17,2,19,6,15,8,0]),
  .inr (0,[4,6,18,9,17,20,21,1,3,14,10,15,7,5,16,13,2,19,11,12,0,8])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges7 :
    locks (Ramsey22.a 161) opts7 fixed7 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases7 :
    casesOK (Ramsey22.a 161) opts7.sublists outcomes7 = true := by decide +kernel

theorem down7 (D : SimpleGraph (Fin 22)) (le : D ≤ target 161) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges7 cases7 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts8 : List Edge := [(2,6),(3,20),(5,17),(10,18),(15,16)]
private def fixed8 : List Lock := [((0,13),8907),((0,14),17763),((0,15),33131),((0,20),1050775),((0,21),2097771),((1,12),4459),((1,16),68631),((1,17),133271),((1,18),262603),((1,19),526635),((2,3),2447),((2,5),3367),((2,9),2711),((2,12),839940),((2,21),3148822),((3,4),731),((3,10),1387),((3,14),49514),((3,16),463369),((4,5),1651),((4,8),2455),((4,12),463377),((4,15),434324),((4,19),592917),((5,7),491),((5,13),2105962),((5,18),266601),((6,11),2411),((6,16),71265),((6,17),393929),((6,19),528745),((6,20),1066338),((7,10),1747),((7,12),266697),((7,14),835972),((7,16),198805),((7,21),2106058),((8,9),875),((8,13),41418),((8,16),593157),((8,17),657797),((8,21),2114914),((9,14),2115154),((9,15),41674),((9,19),593441),((9,20),3149330),((10,13),1074198),((10,15),50530),((10,17),199701),((11,12),73249),((11,13),1058966),((11,14),1068054),((11,15),1083782),((11,18),395413),((12,20),1594656),((13,19),958596),((14,17),483348),((18,20),1400852),((18,21),2372168),((19,21),2708512)]
private def outcomes8 : List Result := [
  .inr (162,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (109,[2,0,3,14,4,13,1,7,6,9,5,8,21,12,11,15,20,19,10,17,16,18]),
  .inr (114,[2,1,10,0,11,6,14,7,5,13,9,4,19,17,21,15,18,12,20,8,3,16]),
  .inr (51,[2,0,4,3,11,12,1,7,6,14,9,10,20,13,18,8,21,19,15,17,5,16]),
  .inr (112,[0,3,10,4,9,1,16,7,13,5,17,6,15,19,21,11,18,2,20,14,12,8]),
  .inr (50,[0,2,4,9,13,3,1,12,6,10,7,8,16,21,14,11,20,5,19,15,17,18]),
  .inr (57,[4,2,19,1,18,0,14,12,9,10,15,6,13,17,20,8,16,5,21,11,3,7]),
  .inr (19,[1,0,4,3,12,2,7,8,11,17,15,10,21,13,19,9,20,6,18,14,5,16]),
  .inr (121,[1,2,8,11,4,14,5,9,7,6,0,12,15,17,10,18,13,21,3,16,20,19]),
  .inr (56,[3,4,0,13,7,16,1,9,6,10,2,14,17,12,8,11,18,21,5,15,19,20]),
  .inr (70,[3,2,8,1,7,14,12,9,6,11,0,13,21,15,18,19,17,16,5,10,4,20]),
  .inr (24,[0,3,2,6,9,15,1,10,8,11,4,16,18,17,13,14,20,21,5,12,7,19]),
  .inr (67,[0,3,15,14,13,2,12,20,8,6,1,7,11,21,17,19,10,4,5,9,18,16]),
  .inr (22,[0,4,3,12,10,5,1,13,8,9,2,14,16,19,11,15,18,7,6,17,21,20]),
  .inr (28,[1,4,13,2,18,0,16,14,9,11,5,8,19,21,20,15,17,6,7,10,3,12]),
  .inr (5,[0,2,3,5,12,6,4,15,10,14,1,13,21,18,19,11,20,8,9,16,7,17]),
  .inr (100,[2,1,4,18,15,5,16,13,7,20,8,10,12,21,11,3,0,17,19,6,9,14]),
  .inr (38,[3,2,0,14,10,11,1,7,6,18,9,16,19,13,12,4,5,20,8,15,17,21]),
  .inr (48,[5,3,8,1,16,6,21,11,13,19,17,10,18,12,20,2,4,7,15,9,0,14]),
  .inr (11,[5,0,1,4,18,11,3,9,8,21,16,14,20,10,15,2,7,17,12,13,6,19]),
  .inr (38,[4,5,11,8,21,0,20,19,15,13,17,12,7,18,16,3,2,1,14,6,9,10]),
  .inr (7,[0,7,2,13,11,3,4,17,21,8,19,18,15,9,16,1,6,5,14,20,12,10]),
  .inr (10,[5,6,11,2,17,0,20,13,15,14,19,8,16,12,21,4,7,3,18,10,1,9]),
  .inr (1,[6,5,7,2,21,0,9,14,11,18,19,13,16,15,17,1,8,3,20,10,4,12]),
  .inr (48,[2,4,6,15,14,8,7,18,9,12,0,20,11,19,10,5,3,21,1,13,17,16]),
  .inr (10,[4,7,0,18,9,11,3,16,10,12,1,21,13,14,8,5,6,20,2,15,19,17]),
  .inr (25,[0,7,11,5,21,10,16,15,9,18,3,12,14,19,13,1,6,17,4,8,2,20]),
  .inr (3,[6,4,0,7,13,11,2,14,10,19,5,21,17,12,15,3,8,20,1,16,9,18]),
  .inr (11,[2,7,11,12,19,1,17,20,13,10,6,15,9,21,14,5,0,3,4,8,16,18]),
  .inr (1,[1,8,0,20,12,7,3,16,10,15,4,17,14,18,13,6,5,9,2,11,19,21]),
  .inr (3,[3,8,11,1,18,0,20,17,16,12,9,15,14,19,21,6,4,2,7,10,5,13]),
  .inr (0,[11,1,8,4,16,9,2,15,20,19,5,14,13,18,12,10,0,3,7,21,6,17])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges8 :
    locks (Ramsey22.a 162) opts8 fixed8 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases8 :
    casesOK (Ramsey22.a 162) opts8.sublists outcomes8 = true := by decide +kernel

theorem down8 (D : SimpleGraph (Fin 22)) (le : D ≤ target 162) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges8 cases8 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts9 : List Edge := [(6,9),(8,14),(11,20),(12,15),(16,18)]
private def fixed9 : List Lock := [((0,14),155749),((0,15),34331),((0,16),65947),((0,19),524771),((0,21),2097947),((1,12),4507),((1,13),548966),((1,17),131867),((1,18),264595),((1,20),1049755),((2,3),50702),((2,4),3607),((2,7),272549),((2,8),2855),((2,12),143461),((2,16),607302),((3,5),491),((3,11),2459),((3,13),1057993),((3,18),266649),((3,19),590282),((4,5),2483),((4,6),475),((4,13),1323153),((4,14),50714),((4,19),592274),((5,10),3623),((5,15),829476),((5,16),590306),((5,20),1061089),((6,11),2531),((6,15),115786),((6,18),266721),((6,21),2637926),((7,9),923),((7,14),83146),((7,15),99482),((7,17),135577),((7,21),2163098),((8,10),1435),((8,13),12769),((8,15),2130714),((8,20),1053081),((9,12),135961),((9,13),272933),((9,16),99866),((9,19),560646),((10,12),603328),((10,17),1181209),((10,18),830468),((10,21),2131482),((11,12),268689),((11,14),52742),((11,17),395813),((13,21),2893860),((14,18),1491460),((16,17),1265736),((17,19),680036),((19,20),1598532),((20,21),3310104)]
private def outcomes9 : List Result := [
  .inr (163,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (113,[2,1,7,6,13,4,3,12,8,0,5,9,21,17,11,18,19,10,20,16,14,15]),
  .inr (111,[3,1,9,5,14,6,7,13,0,4,11,16,10,19,2,21,17,8,20,15,18,12]),
  .inr (46,[5,0,9,7,18,6,3,14,1,2,10,16,11,19,4,20,17,8,21,15,12,13]),
  .inr (105,[1,2,7,10,6,15,12,8,16,5,4,0,21,14,17,9,11,20,13,18,3,19]),
  .inr (47,[0,3,7,8,9,11,4,12,10,1,6,5,20,17,15,16,18,13,14,21,2,19]),
  .inr (41,[3,0,11,10,14,13,7,12,1,6,9,2,16,15,4,17,8,18,21,19,5,20]),
  .inr (8,[3,1,8,10,15,11,2,13,4,0,9,7,18,16,6,19,12,14,21,17,5,20]),
  .inr (117,[0,3,20,5,4,21,15,9,13,12,8,17,2,19,14,1,10,7,16,18,11,6]),
  .inr (60,[1,3,11,6,9,12,2,21,13,0,14,20,5,16,8,4,19,7,15,17,10,18]),
  .inr (53,[5,0,15,6,9,14,11,21,3,7,16,19,1,18,2,4,12,8,20,13,17,10]),
  .inr (15,[5,2,16,8,17,9,1,18,0,4,12,19,6,20,3,7,13,10,21,11,14,15]),
  .inr (53,[1,4,13,9,6,18,20,8,17,12,10,2,5,14,19,0,7,21,11,15,3,16]),
  .inr (20,[1,3,9,10,11,17,5,14,19,0,8,4,7,12,13,6,16,15,18,20,2,21]),
  .inr (17,[4,3,21,9,8,18,16,14,0,10,13,6,5,19,7,2,11,15,17,20,1,12]),
  .inr (2,[1,4,13,10,16,14,3,17,5,0,15,8,7,18,6,9,11,12,20,19,2,21]),
  .inr (115,[0,2,19,10,7,12,15,5,4,14,11,6,13,17,21,16,3,20,1,9,18,8]),
  .inr (65,[1,0,12,13,10,14,2,8,6,3,11,9,18,15,20,16,4,21,5,17,7,19]),
  .inr (52,[5,1,19,12,9,13,10,7,0,15,16,6,14,18,3,17,2,21,4,8,20,11]),
  .inr (18,[5,2,16,8,14,9,1,18,0,3,10,19,11,20,4,21,6,12,7,17,15,13]),
  .inr (42,[3,5,10,18,7,17,15,6,9,13,11,0,14,8,21,12,4,20,1,16,2,19]),
  .inr (12,[1,5,12,14,11,13,6,8,9,3,10,0,18,15,20,16,4,21,7,17,2,19]),
  .inr (9,[6,3,19,18,9,17,20,8,2,10,12,1,13,14,7,16,0,21,4,11,5,15]),
  .inr (1,[4,2,15,11,10,12,5,13,0,1,14,3,19,21,9,20,6,17,8,18,7,16]),
  .inr (60,[5,4,17,9,6,16,15,7,10,19,18,8,1,12,20,3,0,21,2,11,13,14]),
  .inr (26,[2,5,19,9,8,20,7,12,10,1,15,17,3,21,16,4,0,13,6,18,11,14]),
  .inr (20,[7,6,20,11,10,12,18,15,2,16,21,13,1,17,4,3,0,14,5,9,19,8]),
  .inr (4,[9,1,17,10,16,13,4,21,0,3,19,20,5,18,2,7,6,15,8,14,11,12]),
  .inr (15,[6,7,11,17,8,20,21,10,14,13,15,3,5,9,19,2,4,18,1,16,0,12]),
  .inr (4,[5,7,14,16,10,18,8,15,11,6,12,2,9,13,20,1,3,21,4,17,0,19]),
  .inr (2,[7,9,19,16,10,18,20,12,2,11,21,6,1,14,8,4,0,17,3,13,5,15]),
  .inr (0,[6,4,18,20,21,17,1,14,9,10,15,3,5,16,2,7,11,12,0,19,8,13])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges9 :
    locks (Ramsey22.a 163) opts9 fixed9 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases9 :
    casesOK (Ramsey22.a 163) opts9.sublists outcomes9 = true := by decide +kernel

theorem down9 (D : SimpleGraph (Fin 22)) (le : D ≤ target 163) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges9 cases9 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts10 : List Edge := [(2,8),(4,14),(5,9),(12,15),(17,20)]
private def fixed10 : List Lock := [((0,14),286821),((0,15),35399),((0,17),131483),((0,19),525851),((0,21),2097635),((1,12),5403),((1,13),8619),((1,16),65947),((1,18),263707),((1,20),1051207),((2,3),267309),((2,4),3607),((2,7),2759),((2,16),377412),((2,17),2256932),((3,6),491),((3,11),2459),((3,15),254088),((3,20),1053977),((3,21),2228650),((4,5),443),((4,6),2515),((4,13),74137),((4,21),2230674),((5,11),2531),((5,15),319588),((5,16),74153),((5,20),1315877),((6,10),3655),((6,12),274533),((6,17),254144),((6,19),559686),((7,10),1435),((7,12),12713),((7,18),328345),((7,19),559762),((7,20),1116561),((8,9),923),((8,14),147882),((8,15),166290),((8,18),267545),((8,19),656666),((9,12),267801),((9,13),123584),((9,17),166546),((9,21),2132550),((10,13),13609),((10,14),672810),((10,15),560646),((10,16),70937),((11,12),1056017),((11,13),76225),((11,14),51782),((11,18),1313349),((13,19),684072),((14,20),1360452),((16,19),1673744),((16,21),2220224),((17,18),421928),((18,21),2383972)]
private def outcomes10 : List Result := [
  .inr (164,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (102,[0,2,3,13,12,4,5,10,1,9,7,6,15,14,21,20,19,17,16,18,11,8]),
  .inr (106,[3,0,11,5,1,8,9,4,16,6,13,17,12,19,2,18,7,15,10,14,21,20]),
  .inr (37,[1,0,4,9,3,12,13,10,2,8,6,7,11,21,5,20,18,16,19,15,14,17]),
  .inr (113,[3,0,8,5,14,1,4,7,11,2,6,10,19,16,9,20,17,18,12,13,21,15]),
  .inr (46,[3,2,1,10,12,0,6,9,4,5,7,8,17,15,16,21,19,20,14,18,11,13]),
  .inr (47,[4,1,10,6,2,3,11,7,15,0,8,13,18,21,5,14,17,16,12,9,20,19]),
  .inr (8,[2,0,4,9,5,1,11,8,6,3,10,14,12,17,7,21,16,19,13,15,18,20]),
  .inr (120,[0,2,4,12,5,19,15,20,16,8,6,10,3,21,17,1,14,18,11,7,9,13]),
  .inr (44,[1,3,0,14,11,7,10,19,2,18,6,9,4,13,20,5,21,17,16,15,12,8]),
  .inr (44,[5,4,11,8,0,17,21,13,20,12,15,16,3,19,2,1,10,7,9,6,18,14]),
  .inr (7,[6,0,2,15,3,14,11,8,5,19,20,18,1,9,4,7,10,13,16,21,12,17]),
  .inr (65,[2,3,6,11,7,0,14,12,20,1,13,21,4,17,9,5,15,16,8,10,18,19]),
  .inr (18,[1,3,0,10,15,2,9,16,4,5,8,12,6,17,19,7,20,21,18,14,11,13]),
  .inr (12,[6,3,9,10,2,5,13,12,20,1,14,21,4,17,0,7,15,16,8,11,18,19]),
  .inr (1,[5,1,0,14,7,2,12,15,9,4,11,17,6,18,3,8,21,20,13,10,19,16]),
  .inr (115,[1,3,18,8,4,16,17,9,6,13,7,5,14,19,21,15,12,2,20,10,0,11]),
  .inr (42,[1,4,2,19,9,12,8,16,0,14,7,6,13,10,21,15,17,5,20,18,3,11]),
  .inr (52,[4,2,20,11,0,17,18,8,6,14,9,7,15,19,3,10,13,1,21,12,5,16]),
  .inr (9,[4,0,5,15,2,16,14,11,1,13,9,8,10,19,7,20,17,3,21,18,6,12]),
  .inr (60,[2,0,13,14,10,3,12,11,8,1,6,7,19,17,20,15,16,4,21,9,5,18]),
  .inr (15,[1,4,0,12,14,2,9,16,3,5,8,10,13,11,19,21,20,7,18,17,6,15]),
  .inr (20,[5,0,19,8,2,3,17,9,13,1,10,15,16,20,4,18,12,6,14,11,7,21]),
  .inr (2,[3,0,5,15,2,4,14,13,6,1,10,12,11,19,8,20,18,9,17,16,7,21]),
  .inr (65,[5,4,7,19,6,16,15,17,9,18,10,8,3,12,20,2,14,0,21,13,1,11]),
  .inr (12,[7,4,2,19,9,16,15,17,0,18,11,8,3,12,20,6,13,5,21,14,1,10]),
  .inr (18,[7,6,15,13,0,21,20,17,19,11,14,18,3,16,4,1,9,2,12,8,5,10]),
  .inr (1,[8,6,7,16,0,20,21,18,3,19,10,13,1,15,9,5,12,2,17,11,4,14]),
  .inr (26,[6,0,11,14,10,4,21,18,17,3,8,12,1,19,16,7,20,5,13,9,2,15]),
  .inr (4,[4,3,0,19,11,1,13,17,2,9,10,15,6,14,20,8,18,7,21,16,5,12]),
  .inr (4,[8,6,11,12,0,7,18,14,20,5,16,21,3,17,2,4,13,1,15,10,9,19]),
  .inr (0,[1,10,9,15,8,4,17,18,2,6,20,12,11,19,3,0,16,7,14,21,5,13])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges10 :
    locks (Ramsey22.a 164) opts10 fixed10 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases10 :
    casesOK (Ramsey22.a 164) opts10.sublists outcomes10 = true := by decide +kernel

theorem down10 (D : SimpleGraph (Fin 22)) (le : D ≤ target 164) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges10 cases10 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts11 : List Edge := [(2,7),(3,6),(5,16),(14,15),(18,21)]
private def fixed11 : List Lock := [((0,13),143753),((0,14),17011),((0,16),67923),((0,20),1050183),((0,21),2097843),((1,12),6323),((1,15),35979),((1,17),131911),((1,18),262771),((1,19),526451),((2,4),855),((2,5),1639),((2,11),560141),((2,12),209164),((2,21),2122502),((3,4),2459),((3,5),3243),((3,9),1058318),((3,14),90382),((3,18),430217),((4,10),1651),((4,13),225552),((4,15),39089),((4,20),1065586),((5,8),883),((5,13),2107042),((5,17),393841),((6,7),755),((6,12),217424),((6,13),25414),((6,15),560225),((6,21),2114162),((7,14),2114226),((7,16),209288),((7,19),530609),((7,20),3147426),((8,10),1863),((8,15),39305),((8,18),394053),((8,19),737604),((8,20),1065798),((9,11),2675),((9,12),136081),((9,15),296609),((9,16),82758),((9,19),787057),((10,12),40073),((10,14),1066566),((10,16),1123342),((10,17),394821),((11,13),2107786),((11,14),84306),((11,17),137609),((11,18),268465),((12,20),1677320),((13,19),761868),((16,18),999492),((17,20),1286156),((17,21),2240904),((19,21),2725896)]
private def outcomes11 : List Result := [
  .inr (165,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (109,[1,3,2,5,12,15,10,0,4,7,6,11,18,8,19,13,20,9,14,21,17,16]),
  .inr (126,[1,2,7,3,13,14,0,10,5,9,6,4,21,18,19,17,11,15,20,8,12,16]),
  .inr (56,[1,0,3,2,12,11,5,4,7,9,6,8,20,14,21,16,18,10,13,17,15,19]),
  .inr (112,[2,1,11,12,5,0,4,18,8,15,14,6,9,21,16,10,3,19,20,7,13,17]),
  .inr (38,[1,0,3,9,13,4,8,2,10,7,6,12,21,16,20,11,5,18,14,19,15,17]),
  .inr (57,[5,0,8,3,10,4,1,16,7,13,11,6,18,20,14,19,2,17,21,12,9,15]),
  .inr (10,[3,0,4,1,14,5,2,7,9,16,10,8,17,21,20,11,6,12,18,13,15,19]),
  .inr (128,[0,3,4,19,14,5,9,16,21,11,6,12,20,13,1,2,17,15,8,10,7,18]),
  .inr (50,[1,4,0,7,21,11,19,2,13,12,6,14,18,8,5,3,20,10,9,16,15,17]),
  .inr (78,[2,3,6,0,19,7,1,20,14,21,13,12,15,18,5,4,9,10,17,8,11,16]),
  .inr (22,[1,3,0,2,19,15,6,4,10,13,8,11,20,14,7,5,18,9,12,16,17,21]),
  .inr (50,[5,3,11,17,10,0,9,20,18,16,15,8,13,14,1,4,2,21,19,12,6,7]),
  .inr (7,[4,2,0,19,9,1,14,7,11,17,21,16,10,18,5,3,6,8,13,15,20,12]),
  .inr (19,[6,2,9,5,17,1,3,20,16,21,14,10,12,19,7,4,0,13,18,8,11,15]),
  .inr (1,[3,0,1,4,18,6,2,8,12,16,10,13,21,17,9,7,5,15,20,14,11,19]),
  .inr (129,[0,2,18,17,8,4,10,5,14,6,7,9,15,13,16,12,21,20,1,19,11,3]),
  .inr (51,[1,4,2,9,13,8,15,0,11,7,6,18,16,10,19,12,21,14,3,20,17,5]),
  .inr (80,[2,0,13,3,7,11,1,9,12,8,6,14,16,17,15,18,20,19,5,21,10,4]),
  .inr (24,[1,2,0,4,17,14,5,3,9,10,8,13,19,16,21,15,20,11,6,18,12,7]),
  .inr (67,[4,2,19,18,6,0,14,10,16,11,9,7,13,17,12,15,3,21,5,20,8,1]),
  .inr (11,[3,1,5,16,10,2,12,0,18,9,8,15,19,14,17,11,7,21,4,20,13,6]),
  .inr (28,[6,0,15,3,11,1,2,17,12,19,10,8,18,20,16,13,4,21,7,14,9,5]),
  .inr (3,[2,0,6,5,12,3,1,4,13,14,10,15,18,21,20,11,8,19,7,17,16,9]),
  .inr (78,[5,4,7,16,10,6,17,9,15,8,11,18,14,12,2,3,20,19,1,21,13,0]),
  .inr (19,[7,4,1,15,13,9,18,0,12,8,11,19,16,10,6,2,20,17,3,21,14,5]),
  .inr (32,[6,0,10,4,20,11,3,17,18,12,8,14,19,15,7,1,16,21,2,13,9,5]),
  .inr (5,[4,3,0,1,18,11,9,2,12,15,10,19,17,13,8,6,20,14,5,21,16,7]),
  .inr (22,[7,5,15,21,9,0,12,18,20,16,17,14,10,11,1,3,4,19,6,13,8,2]),
  .inr (1,[9,7,6,19,15,1,20,5,21,14,11,17,12,13,3,0,8,18,2,16,10,4]),
  .inr (5,[8,6,11,7,14,0,5,20,17,21,16,13,12,19,4,3,2,18,9,15,10,1]),
  .inr (0,[2,8,11,5,18,10,7,1,16,15,20,12,17,14,3,9,0,19,4,13,21,6])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges11 :
    locks (Ramsey22.a 165) opts11 fixed11 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases11 :
    casesOK (Ramsey22.a 165) opts11.sublists outcomes11 = true := by decide +kernel

theorem down11 (D : SimpleGraph (Fin 22)) (le : D ≤ target 165) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges11 cases11 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts12 : List Edge := [(4,5),(10,12),(11,15),(13,16),(19,21)]
private def fixed12 : List Lock := [((0,14),152353),((0,15),307297),((0,16),66259),((0,20),1050835),((0,21),2098019),((1,12),4819),((1,13),10535),((1,17),132635),((1,18),264239),((1,19),527375),((2,4),3103),((2,6),2407),((2,7),3463),((2,9),49710),((2,12),143653),((2,16),738316),((3,6),98906),((3,7),1691),((3,8),2351),((3,12),184872),((3,13),188460),((3,21),2146350),((4,8),979),((4,13),272593),((4,14),83482),((4,21),2163410),((5,7),995),((5,10),3119),((5,16),115242),((5,19),534821),((5,20),1097774),((6,10),1747),((6,14),2114402),((6,17),136033),((6,19),534977),((7,14),2115458),((7,15),99026),((7,17),668033),((8,15),185120),((8,16),2163650),((8,18),272677),((8,20),3148226),((9,11),2771),((9,13),13153),((9,18),266961),((9,19),656921),((9,20),1114834),((10,13),535813),((10,15),99866),((10,18),789517),((11,12),14689),((11,14),1068046),((11,16),1116370),((11,17),141605),((12,20),1380560),((14,18),442412),((15,19),1015832),((17,20),1540120),((17,21),2249504),((18,21),2404448)]
private def outcomes12 : List Result := [
  .inr (166,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (126,[0,3,15,5,2,1,6,12,8,4,11,7,14,20,21,10,16,13,9,19,18,17]),
  .inr (114,[0,3,17,16,6,12,8,5,7,4,1,15,2,20,11,18,9,13,19,14,21,10]),
  .inr (57,[1,3,17,7,0,5,11,9,12,6,2,8,4,21,18,16,15,10,13,14,20,19]),
  .inr (121,[3,0,6,4,8,5,7,16,15,10,13,1,18,11,19,2,20,17,9,21,12,14]),
  .inr (56,[5,2,10,7,0,1,6,15,17,8,18,3,11,13,20,4,19,12,9,21,14,16]),
  .inr (48,[1,0,12,14,6,7,9,13,11,10,3,2,5,15,16,4,17,19,18,21,20,8]),
  .inr (10,[2,1,12,9,0,3,10,15,13,8,6,4,5,18,17,7,19,14,16,20,21,11]),
  .inr (135,[0,2,19,20,12,16,5,4,8,9,15,11,13,3,18,14,1,21,7,17,6,10]),
  .inr (80,[1,3,19,12,0,2,6,10,21,14,20,13,11,5,16,9,4,7,8,15,17,18]),
  .inr (70,[1,4,15,20,14,16,10,6,9,13,2,19,3,5,7,17,0,11,21,12,18,8]),
  .inr (28,[2,3,21,12,0,6,10,9,14,8,4,15,1,7,18,17,5,11,19,16,20,13]),
  .inr (70,[5,0,11,7,8,12,6,10,21,18,17,3,19,1,20,2,4,15,9,16,13,14]),
  .inr (24,[5,4,11,9,2,1,8,12,18,13,20,0,14,6,19,3,7,17,10,21,16,15]),
  .inr (25,[4,3,18,21,11,16,9,8,14,13,6,0,1,5,20,7,2,19,15,17,12,10]),
  .inr (3,[1,5,19,13,0,2,10,16,17,15,8,6,3,7,18,4,9,12,14,20,21,11]),
  .inr (129,[1,3,8,15,12,16,11,7,6,13,5,4,18,10,14,21,17,20,19,0,9,2]),
  .inr (78,[1,0,10,14,3,2,13,11,8,12,9,6,7,17,15,20,16,19,21,5,18,4]),
  .inr (51,[3,5,13,16,12,19,17,6,7,10,0,8,2,15,11,21,9,14,20,1,18,4]),
  .inr (19,[3,5,13,16,2,6,14,11,8,10,0,9,1,18,12,20,15,17,21,7,19,4]),
  .inr (67,[5,1,6,13,15,12,8,9,11,17,10,0,19,14,16,3,18,21,20,4,7,2]),
  .inr (22,[6,2,9,10,3,1,8,17,16,11,18,0,15,12,20,4,21,19,13,7,14,5]),
  .inr (11,[4,6,10,19,11,17,13,8,9,14,0,2,5,12,18,7,16,21,20,3,15,1]),
  .inr (1,[2,4,15,12,0,3,10,11,14,13,5,1,6,20,21,8,19,18,16,9,17,7]),
  .inr (80,[5,4,7,16,18,15,10,6,8,17,9,11,13,1,12,20,3,19,21,2,14,0]),
  .inr (32,[2,5,20,19,1,7,9,8,12,15,17,11,10,3,18,16,4,21,13,6,14,0]),
  .inr (24,[6,7,17,19,15,21,12,8,10,16,3,14,0,5,9,20,4,11,18,1,13,2]),
  .inr (5,[5,7,18,17,6,8,16,10,15,13,2,11,0,9,12,20,1,14,21,4,19,3]),
  .inr (28,[7,5,11,18,13,16,9,10,19,20,17,1,15,2,12,4,3,21,14,6,8,0]),
  .inr (5,[9,1,14,12,3,4,10,16,21,19,20,0,11,5,17,2,7,18,15,8,13,6]),
  .inr (3,[7,9,12,18,11,20,16,10,14,21,4,3,6,1,13,8,5,19,17,2,15,0]),
  .inr (0,[7,5,19,16,8,2,20,21,13,12,0,11,10,4,17,1,6,18,15,3,14,9])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges12 :
    locks (Ramsey22.a 166) opts12 fixed12 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases12 :
    casesOK (Ramsey22.a 166) opts12.sublists outcomes12 = true := by decide +kernel

theorem down12 (D : SimpleGraph (Fin 22)) (le : D ≤ target 166) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges12 cases12 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts13 : List Edge := [(2,6),(3,16),(4,20),(10,18),(14,17)]
private def fixed13 : List Lock := [((0,13),8427),((0,14),16843),((0,15),33899),((0,20),1050795),((0,21),2098787),((1,12),2110034),((1,16),68119),((1,17),134187),((1,18),262379),((1,19),526615),((2,3),3343),((2,5),3623),((2,7),2455),((2,13),2175508),((2,18),332309),((3,4),475),((3,9),747),((3,12),315720),((3,21),2131050),((4,5),755),((4,10),3351),((4,15),315728),((4,17),199189),((5,8),491),((5,12),463393),((5,14),24810),((5,19),658473),((6,11),2283),((6,16),328401),((6,17),434280),((6,19),786889),((6,20),1057002),((7,10),1259),((7,12),266705),((7,15),41194),((7,17),199329),((7,21),2106066),((8,9),979),((8,13),25034),((8,16),592149),((8,17),658693),((8,21),3149062),((9,14),25298),((9,15),2131554),((9,19),592405),((9,20),3149318),((10,13),42090),((10,14),50506),((10,16),200197),((11,12),72213),((11,13),1058986),((11,14),1067402),((11,15),1084458),((11,18),330385),((12,20),1611012),((13,19),876688),((15,16),3383328),((18,20),1482792),((18,21),2372176),((19,21),2707476)]
private def outcomes13 : List Result := [
  .inr (167,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (118,[1,2,0,15,7,12,3,11,5,6,4,8,9,21,13,14,19,18,17,16,20,10]),
  .inr (122,[1,2,12,0,10,4,15,5,13,8,17,6,21,9,11,20,3,18,16,14,7,19]),
  .inr (50,[0,2,3,4,9,13,1,12,6,10,7,8,16,21,11,14,5,20,19,15,17,18]),
  .inr (125,[2,1,6,11,0,12,15,7,4,14,9,5,21,17,13,20,10,18,19,8,3,16]),
  .inr (59,[4,0,2,18,1,17,3,9,6,7,11,12,13,15,8,14,19,21,20,16,5,10]),
  .inr (62,[5,2,13,4,0,10,17,6,8,14,19,7,20,12,11,21,1,18,16,9,3,15]),
  .inr (19,[1,0,2,4,3,12,7,8,11,17,15,10,21,13,9,19,6,20,18,14,5,16]),
  .inr (131,[1,2,16,5,11,6,4,9,7,8,0,12,14,17,18,10,21,13,3,15,19,20]),
  .inr (63,[0,3,4,10,8,11,1,15,6,7,2,13,9,20,17,12,21,18,5,16,19,14]),
  .inr (75,[0,5,18,1,15,6,11,7,9,13,3,12,17,16,14,20,4,10,2,8,19,21]),
  .inr (22,[0,4,5,3,12,10,1,13,8,9,2,14,16,19,15,11,7,18,6,17,21,20]),
  .inr (69,[3,2,14,8,1,7,11,9,6,12,0,13,21,15,17,16,19,18,5,10,4,20]),
  .inr (23,[4,1,0,13,2,16,5,18,8,9,3,15,17,21,11,12,20,19,7,10,6,14]),
  .inr (27,[1,3,15,0,7,12,13,8,9,18,4,11,20,16,17,19,5,14,2,10,6,21]),
  .inr (5,[0,2,6,3,5,12,4,15,10,14,1,13,21,18,11,19,8,20,9,16,7,17]),
  .inr (120,[2,1,5,4,18,15,17,13,7,20,8,10,12,21,3,11,16,0,19,6,9,14]),
  .inr (44,[4,1,0,11,7,21,2,14,6,13,12,16,8,19,3,9,20,5,17,15,18,10]),
  .inr (44,[3,5,11,0,17,10,20,8,15,19,18,9,14,13,4,16,2,1,7,6,12,21]),
  .inr (7,[0,7,3,2,13,11,4,17,21,8,19,18,15,9,1,16,5,6,14,20,12,10]),
  .inr (65,[4,2,6,7,0,15,20,11,13,17,18,8,19,12,3,21,9,5,16,10,1,14]),
  .inr (18,[6,1,0,15,2,20,4,10,8,17,11,18,13,16,3,12,19,7,21,14,5,9]),
  .inr (12,[4,6,9,2,5,15,20,10,14,17,18,8,19,12,3,21,0,7,16,11,1,13]),
  .inr (1,[6,5,0,7,2,21,9,14,11,18,19,13,16,15,1,17,3,8,20,10,4,12]),
  .inr (65,[3,5,7,6,16,14,9,19,10,12,1,21,11,17,4,8,20,2,0,13,18,15]),
  .inr (12,[3,7,2,9,16,13,0,19,11,12,1,21,10,17,4,8,20,6,5,14,18,15]),
  .inr (18,[3,7,15,0,21,9,19,13,14,16,5,12,10,17,6,18,4,1,2,8,11,20]),
  .inr (1,[1,8,7,0,20,12,3,16,10,15,4,17,14,18,6,13,9,5,2,11,19,21]),
  .inr (26,[0,7,10,11,5,21,16,15,9,18,3,12,14,19,1,13,17,6,4,8,2,20]),
  .inr (4,[6,4,0,11,1,18,2,19,10,14,5,21,12,17,3,15,20,8,7,16,9,13]),
  .inr (4,[3,8,11,0,7,13,20,12,16,17,9,15,19,14,6,21,2,4,1,10,5,18]),
  .inr (0,[11,1,9,8,4,16,2,15,20,19,5,14,13,18,10,12,3,0,7,21,6,17])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges13 :
    locks (Ramsey22.a 167) opts13 fixed13 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases13 :
    casesOK (Ramsey22.a 167) opts13.sublists outcomes13 = true := by decide +kernel

theorem down13 (D : SimpleGraph (Fin 22)) (le : D ≤ target 167) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges13 cases13 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts14 : List Edge := [(7,21),(8,20),(11,17),(12,16)]
private def fixed14 : List Lock := [((0,1),8603),((0,15),49561),((0,16),330277),((0,19),544969),((0,21),3154469),((1,14),49562),((1,17),660550),((1,18),297266),((1,20),3154470),((2,3),13389),((2,4),10805),((2,7),12997),((2,8),11557),((2,14),2834500),((2,15),1540132),((3,5),3310632),((3,9),13001),((3,11),10649),((3,16),2834504),((3,18),278937),((4,6),3228240),((4,10),11569),((4,12),12697),((4,17),1540144),((4,19),557466),((5,6),1057381),((5,7),10673),((5,12),14885),((5,14),1327665),((5,19),560418),((6,8),12745),((6,11),14917),((6,15),2655306),((6,18),283329),((7,10),13513),((7,17),151753),((7,20),1327761),((8,9),11057),((8,16),100658),((8,21),2655498),((9,10),11813),((9,15),100914),((9,17),1442341),((9,19),2687558),((10,14),152649),((10,16),2688070),((10,18),1442853),((11,14),280977),((11,20),1059365),((11,21),2107942),((12,15),561546),((12,20),1061445),((12,21),2110022),((13,14),24985),((13,15),41370),((13,16),76326),((13,17),144453),((13,18),272689),((13,19),536778),((18,21),3129344),((19,20),2080768)]
private def outcomes14 : List Result := [
  .inr (168,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (140,[3,2,17,6,5,14,7,0,16,8,15,18,13,4,12,10,9,20,21,11,19,1]),
  .inr (140,[2,3,17,5,6,7,14,16,0,15,8,13,18,4,10,12,20,9,11,21,1,19]),
  .inr (89,[2,3,21,7,6,14,13,1,0,12,11,18,17,8,9,10,20,19,16,15,4,5]),
  .inr (130,[1,3,7,15,17,8,16,10,4,18,6,0,5,11,20,13,14,2,9,12,19,21]),
  .inr (85,[3,2,10,14,18,11,13,1,7,17,9,0,6,12,20,16,15,4,19,8,21,5]),
  .inr (86,[2,5,13,12,11,7,18,15,0,16,6,1,8,10,20,14,19,3,9,17,4,21]),
  .inr (36,[1,7,17,9,11,12,15,3,0,16,10,2,19,13,20,8,14,4,18,21,6,5]),
  .inr (130,[3,1,7,17,15,16,8,4,10,6,18,5,0,11,13,20,2,14,12,9,21,19]),
  .inr (86,[5,2,13,11,12,18,7,0,15,6,16,8,1,10,14,20,3,19,17,9,21,4]),
  .inr (85,[2,3,10,18,14,13,11,7,1,9,17,6,0,12,16,20,4,15,8,19,5,21]),
  .inr (36,[6,2,16,10,8,14,13,0,4,11,17,18,1,12,9,21,3,15,20,19,5,7]),
  .inl 989188,
  .inl 989188,
  .inl 989188,
  .inl 989188]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges14 :
    locks (Ramsey22.a 168) opts14 fixed14 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases14 :
    casesOK (Ramsey22.a 168) opts14.sublists outcomes14 = true := by decide +kernel

theorem down14 (D : SimpleGraph (Fin 22)) (le : D ≤ target 168) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges14 cases14 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts15 : List Edge := [(2,6),(4,17),(7,20),(10,12),(15,16)]
private def fixed15 : List Lock := [((0,13),8907),((0,14),17747),((0,15),33139),((0,20),1050931),((0,21),2097779),((1,12),4467),((1,16),68623),((1,17),133263),((1,18),262859),((1,19),526643),((2,4),3351),((2,5),2471),((2,9),2703),((2,12),438404),((2,21),3148814),((3,4),1627),((3,5),747),((3,8),2447),((3,12),266953),((3,15),434316),((3,19),592909),((4,7),499),((4,13),2105970),((4,18),315728),((5,10),1395),((5,14),49522),((5,16),2306592),((5,18),266721),((6,11),2419),((6,16),329289),((6,17),135905),((6,19),528753),((6,20),1066322),((7,10),1739),((7,14),315840),((7,16),198797),((7,21),2106058),((8,9),883),((8,13),41442),((8,16),593157),((8,17),657797),((8,21),2114898),((9,14),2115146),((9,15),41698),((9,19),593425),((9,20),3148338),((10,13),353292),((10,15),50514),((10,17),199693),((11,12),137889),((11,13),1255436),((11,14),1068046),((11,15),1083698),((11,18),330765),((12,20),1610032),((13,19),700576),((14,17),483340),((18,20),1393676),((18,21),2420800),((19,21),3738640)]
private def outcomes15 : List Result := [
  .inr (169,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (118,[0,3,1,6,13,14,2,4,5,10,7,9,20,12,11,15,19,18,8,16,17,21]),
  .inr (122,[0,3,11,9,1,6,18,7,14,4,16,5,17,19,21,12,15,2,20,13,10,8]),
  .inr (44,[0,2,4,13,3,9,1,12,6,10,7,8,18,21,14,11,20,5,16,15,17,19]),
  .inr (132,[3,0,5,7,12,8,16,1,6,15,9,4,21,13,20,14,17,10,19,11,2,18]),
  .inr (63,[4,1,0,7,17,12,3,2,6,14,8,9,19,11,15,10,21,18,13,16,5,20]),
  .inr (62,[4,1,11,12,5,7,18,3,9,10,16,6,19,15,20,13,17,2,21,8,0,14]),
  .inr (12,[2,0,3,12,4,8,7,1,11,15,16,10,18,13,19,9,20,6,21,14,5,17]),
  .inr (137,[1,2,17,15,5,8,4,11,6,7,0,12,3,19,9,18,16,21,13,14,20,10]),
  .inr (59,[2,3,4,7,8,14,0,11,6,10,1,13,5,17,9,18,19,21,12,16,20,15]),
  .inr (75,[1,4,14,16,0,12,10,19,8,6,2,7,3,21,17,18,11,5,20,9,15,13]),
  .inr (18,[0,4,6,17,3,12,1,11,8,9,2,13,5,20,10,15,19,7,18,14,21,16]),
  .inr (79,[3,2,12,14,8,7,11,0,6,13,1,10,5,17,18,16,20,19,21,9,4,15]),
  .inr (23,[0,5,4,9,11,12,1,3,8,14,2,17,6,16,18,13,20,19,15,10,7,21]),
  .inr (27,[0,5,17,16,1,11,14,6,10,12,2,8,4,21,20,15,13,3,19,9,7,18]),
  .inr (4,[0,2,6,14,3,15,4,5,10,13,1,12,9,18,19,11,20,8,21,16,7,17]),
  .inr (128,[2,0,4,15,5,12,16,19,6,20,8,10,18,21,11,3,1,17,13,7,9,14]),
  .inr (50,[3,1,0,10,11,14,2,7,6,18,9,16,17,13,12,4,5,20,8,15,19,21]),
  .inr (50,[4,5,11,21,0,8,20,17,15,13,19,12,7,18,16,3,1,2,14,6,9,10]),
  .inr (7,[2,5,1,9,0,18,6,12,20,11,14,17,19,10,15,3,4,7,16,21,13,8]),
  .inr (78,[4,2,6,10,7,12,20,0,13,15,17,8,16,14,21,3,5,9,18,11,1,19]),
  .inr (22,[5,1,0,9,15,11,4,2,8,20,12,16,21,10,13,3,7,18,14,17,6,19]),
  .inr (19,[4,6,9,13,1,10,20,5,14,12,18,8,15,16,21,2,7,0,19,11,3,17]),
  .inr (1,[7,3,1,15,6,13,8,4,10,21,20,14,19,12,16,0,9,5,17,11,2,18]),
  .inr (78,[3,5,7,19,6,18,9,16,11,14,1,21,0,15,8,4,2,20,12,13,17,10]),
  .inr (19,[2,7,1,17,9,19,0,15,11,16,3,21,5,12,8,4,6,20,10,14,18,13]),
  .inr (22,[3,7,15,19,0,14,18,21,17,10,6,13,2,20,16,5,1,4,11,8,12,9]),
  .inr (1,[0,9,6,18,1,17,5,19,11,12,2,16,4,21,14,7,3,8,13,10,20,15]),
  .inr (32,[0,7,11,20,10,15,16,5,9,18,3,12,4,19,13,1,6,17,14,8,2,21]),
  .inr (5,[6,4,0,14,11,19,2,1,10,17,5,21,7,12,15,3,8,20,13,16,9,18]),
  .inr (5,[3,8,11,18,0,13,20,7,16,12,9,15,1,17,21,6,4,2,19,10,5,14]),
  .inr (0,[9,2,11,19,10,12,1,5,20,17,4,13,6,16,15,8,3,0,14,21,7,18])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges15 :
    locks (Ramsey22.a 169) opts15 fixed15 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases15 :
    casesOK (Ramsey22.a 169) opts15.sublists outcomes15 = true := by decide +kernel

theorem down15 (D : SimpleGraph (Fin 22)) (le : D ≤ target 169) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges15 cases15 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts16 : List Edge := [(7,21),(8,16),(10,12),(11,15),(14,17)]
private def fixed16 : List Lock := [((0,13),275137),((0,14),16755),((0,15),33227),((0,20),1050931),((0,21),2097779),((1,12),4467),((1,16),68623),((1,17),133683),((1,18),262603),((1,19),526479),((2,4),3607),((2,5),2727),((2,6),41166),((2,8),2447),((2,12),397957),((2,14),353292),((3,4),1371),((3,5),491),((3,9),2703),((3,12),266697),((3,17),434316),((3,21),2122826),((4,7),499),((4,13),2106962),((4,15),49522),((4,18),463377),((5,10),1395),((5,13),2154594),((5,16),199217),((5,18),266721),((6,11),2419),((6,16),353352),((6,17),135793),((6,19),528753),((6,20),1065330),((7,10),1483),((7,14),49610),((7,16),199301),((7,20),1089678),((8,9),883),((8,13),25930),((8,17),657713),((8,21),2113906),((9,14),2114162),((9,15),307904),((9,19),657969),((9,20),3148338),((10,15),50506),((10,17),200197),((10,19),592909),((11,12),137777),((11,13),1059854),((11,14),1067314),((11,18),330765),((12,20),1593648),((13,19),827532),((15,16),3383300),((18,20),1385484),((18,21),2420800),((19,21),3803184)]
private def outcomes16 : List Result := [
  .inr (170,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (132,[2,1,7,13,11,6,8,0,14,4,10,5,12,15,21,16,17,9,18,20,19,3]),
  .inr (137,[0,3,10,7,6,14,13,16,1,9,4,5,17,19,11,21,2,20,15,12,8,18]),
  .inr (78,[1,0,10,14,11,13,12,2,3,8,9,6,7,15,16,20,5,17,19,21,18,4]),
  .inr (125,[0,3,17,16,4,8,5,10,6,7,1,13,2,12,9,18,15,19,14,21,20,11]),
  .inr (62,[0,3,12,15,8,9,7,1,13,6,2,11,5,10,19,18,17,16,14,20,21,4]),
  .inr (59,[1,5,15,10,6,16,12,19,2,9,0,8,4,17,11,21,3,20,7,13,14,18]),
  .inr (19,[3,5,13,16,11,14,10,6,2,8,0,9,1,12,15,20,7,18,17,21,19,4]),
  .inr (131,[3,0,8,6,15,7,10,4,5,14,13,1,18,20,19,2,21,11,17,9,12,16]),
  .inr (63,[5,2,7,11,16,6,12,1,10,9,18,0,17,14,19,3,21,8,20,15,13,4]),
  .inr (75,[2,3,13,6,8,9,20,11,1,17,10,0,14,21,19,5,4,15,16,7,12,18]),
  .inr (22,[6,2,9,10,17,8,11,1,3,16,18,0,15,20,21,4,7,12,19,13,14,5]),
  .inr (65,[0,1,12,14,13,10,8,9,6,11,2,3,4,15,18,5,20,16,17,19,21,7]),
  .inr (12,[5,1,12,13,14,11,8,0,9,10,6,3,4,15,18,7,20,16,17,19,21,2]),
  .inr (18,[2,5,16,9,8,14,18,19,0,10,1,3,6,20,11,7,4,21,17,13,12,15]),
  .inr (1,[2,4,15,12,11,10,13,3,0,14,5,1,6,21,19,8,9,20,18,16,17,7]),
  .inr (133,[0,2,19,20,4,5,9,16,12,8,15,11,13,18,1,14,17,3,21,7,6,10]),
  .inr (79,[4,0,14,17,9,6,7,2,16,10,19,12,8,13,5,11,20,1,15,18,21,3]),
  .inr (79,[1,5,15,13,6,9,21,20,3,18,11,8,12,17,0,19,2,4,14,10,7,16]),
  .inr (32,[2,5,20,19,8,9,15,7,1,12,17,11,10,18,4,16,6,3,21,13,14,0]),
  .inr (69,[1,4,15,20,6,10,13,19,14,9,2,17,3,7,0,18,11,5,12,21,16,8]),
  .inr (27,[7,6,16,21,9,10,11,5,15,8,3,17,1,12,4,14,13,2,18,20,19,0]),
  .inr (23,[2,6,21,14,8,10,15,20,0,18,1,11,4,16,3,19,5,7,9,17,12,13]),
  .inr (5,[5,7,18,17,10,16,13,8,6,15,2,11,0,12,1,20,4,9,14,21,19,3]),
  .inr (69,[5,0,12,7,10,6,16,11,8,21,18,3,17,20,4,2,19,1,15,9,13,14]),
  .inr (23,[7,3,9,16,10,8,12,5,13,17,19,4,11,14,6,1,20,2,21,18,15,0]),
  .inr (27,[2,4,18,12,10,9,19,13,0,20,14,1,17,21,6,3,5,7,16,8,11,15]),
  .inr (5,[9,1,14,12,16,10,19,4,3,21,20,0,11,17,7,2,8,5,18,15,13,6]),
  .inr (26,[4,3,18,21,8,9,13,16,11,14,6,0,1,20,2,7,17,5,19,15,12,10]),
  .inr (4,[7,5,14,18,16,10,15,2,11,12,8,6,3,13,9,4,20,1,17,19,21,0]),
  .inr (4,[1,9,17,13,10,16,21,20,0,19,4,3,6,18,5,8,2,7,14,12,15,11]),
  .inr (0,[4,6,18,17,20,21,14,3,9,15,1,10,11,16,5,0,2,7,19,13,12,8])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges16 :
    locks (Ramsey22.a 170) opts16 fixed16 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases16 :
    casesOK (Ramsey22.a 170) opts16.sublists outcomes16 = true := by decide +kernel

theorem down16 (D : SimpleGraph (Fin 22)) (le : D ≤ target 170) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges16 cases16 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts17 : List Edge := [(6,20),(7,21),(8,18),(9,19),(14,15),(16,17)]
private def fixed17 : List Lock := [((0,13),9295),((0,14),18995),((0,17),133427),((0,19),526415),((0,21),2098483),((1,12),6223),((1,15),34099),((1,16),67123),((1,18),263311),((1,20),1050931),((2,4),1367),((2,5),1447),((2,9),1615),((2,14),290956),((2,16),602188),((2,20),1054861),((3,4),1627),((3,5),1707),((3,8),1359),((3,15),569420),((3,17),405644),((3,21),2106446),((4,7),1459),((4,12),1710352),((4,13),2106962),((4,18),329265),((5,6),1395),((5,12),1055137),((5,13),2434592),((5,19),657714),((6,7),1231),((6,14),618568),((6,17),657734),((6,18),329289),((7,15),438404),((7,16),329353),((7,19),657798),((8,9),1843),((8,13),569668),((8,14),149810),((8,16),99633),((9,12),291464),((9,15),99889),((9,17),150066),((10,11),3151),((10,12),38213),((10,14),26250),((10,17),2229554),((10,19),533582),((10,20),1082673),((11,13),27274),((11,15),39237),((11,16),1116721),((11,18),268429),((11,21),2116146),((12,21),2535428),((13,20),1335944),((18,19),880648),((20,21),3228208)]
private def outcomes17 : List Result := [
  .inr (171,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (138,[0,2,14,7,6,10,1,9,8,5,12,4,15,21,17,16,13,18,20,11,3,19]),
  .inr (138,[2,0,7,14,10,6,9,1,5,8,4,12,21,15,16,17,18,13,11,20,19,3]),
  .inr (87,[2,3,12,13,8,9,0,1,6,7,10,11,20,21,14,15,16,17,19,18,4,5]),
  .inr (136,[0,3,7,10,15,6,17,4,1,8,5,13,16,18,19,12,20,9,2,21,14,11]),
  .inr (84,[0,4,15,7,9,14,2,13,1,6,12,8,10,21,20,11,16,19,5,17,3,18]),
  .inr (71,[4,2,6,16,18,7,19,0,1,10,8,11,13,17,15,14,21,9,3,20,12,5]),
  .inr (30,[1,7,11,12,13,9,6,2,0,8,10,14,16,20,19,15,18,17,3,21,4,5]),
  .inr (136,[3,0,10,7,6,15,4,17,8,1,13,5,18,16,12,19,9,20,21,2,11,14]),
  .inr (71,[2,4,16,6,7,18,0,19,10,1,11,8,17,13,14,15,9,21,20,3,5,12]),
  .inr (84,[4,0,7,15,14,9,13,2,6,1,8,12,21,10,11,20,19,16,17,5,18,3]),
  .inr (30,[7,1,12,11,9,13,2,6,8,0,14,10,20,16,15,19,17,18,21,3,5,4]),
  .inr (82,[2,3,7,6,15,14,13,12,0,1,11,10,16,17,21,18,20,19,4,5,9,8]),
  .inr (29,[2,5,16,10,8,13,0,17,1,3,14,9,18,20,21,11,15,19,7,6,4,12]),
  .inr (29,[5,2,10,16,13,8,17,0,3,1,9,14,20,18,11,21,19,15,6,7,12,4]),
  .inr (6,[6,7,15,14,10,11,4,5,1,0,12,13,21,20,18,19,17,16,9,8,3,2]),
  .inr (119,[1,2,18,20,4,5,14,15,10,12,6,8,19,21,0,3,7,9,17,16,11,13]),
  .inr (54,[1,5,19,7,6,10,2,15,13,11,21,8,12,16,4,3,14,17,20,9,0,18]),
  .inr (54,[5,1,7,19,10,6,15,2,11,13,8,21,16,12,3,4,17,14,9,20,18,0]),
  .inr (17,[2,3,20,21,9,8,7,6,11,10,12,13,19,18,4,5,15,14,17,16,1,0]),
  .inr (61,[3,4,11,17,10,6,20,8,0,19,13,18,12,16,5,1,21,7,2,15,14,9]),
  .inr (21,[0,7,18,17,9,8,5,15,1,19,12,11,10,21,6,3,13,16,4,20,2,14]),
  .inr (16,[7,6,9,18,12,8,17,2,3,15,10,21,14,13,4,5,20,11,1,19,16,0]),
  .inr (2,[4,9,13,19,16,10,8,6,0,11,15,21,14,18,7,1,17,12,3,20,5,2]),
  .inr (61,[4,3,17,11,6,10,8,20,19,0,18,13,16,12,1,5,7,21,15,2,9,14]),
  .inr (16,[6,7,18,9,8,12,2,17,15,3,21,10,13,14,5,4,11,20,19,1,0,16]),
  .inr (21,[7,0,17,18,8,9,15,5,19,1,11,12,21,10,3,6,16,13,20,4,14,2]),
  .inr (2,[9,4,19,13,10,16,6,8,11,0,21,15,18,14,1,7,12,17,20,3,2,5]),
  .inr (25,[4,5,18,19,9,8,16,17,0,1,14,15,21,20,2,3,13,12,6,7,11,10]),
  .inr (3,[1,7,19,12,10,16,2,20,6,3,17,14,13,18,9,5,15,21,8,4,0,11]),
  .inr (3,[7,1,12,19,16,10,20,2,3,6,14,17,18,13,5,9,21,15,4,8,11,0]),
  .inr (0,[7,4,19,18,20,21,2,3,11,10,13,15,16,17,6,5,12,14,0,1,8,9]),
  .inr (117,[0,2,19,21,5,4,15,16,11,13,9,7,20,18,6,8,3,1,17,14,12,10]),
  .inr (60,[1,5,16,12,6,9,2,15,10,13,21,7,11,17,18,14,3,4,20,8,0,19]),
  .inr (60,[5,1,12,16,9,6,15,2,13,10,7,21,17,11,14,18,4,3,8,20,19,0]),
  .inr (26,[2,3,21,20,9,8,7,6,11,10,12,13,19,18,14,15,5,4,17,16,1,0]),
  .inr (53,[1,5,14,18,9,6,20,11,3,17,8,21,13,15,16,10,4,0,2,19,12,7]),
  .inr (20,[1,7,12,17,10,11,5,18,2,19,14,15,9,20,21,8,3,6,4,13,0,16]),
  .inr (15,[6,5,9,20,17,8,21,1,0,14,10,18,11,16,12,15,7,2,3,19,13,4]),
  .inr (4,[5,9,13,18,16,10,8,4,0,11,15,21,14,17,19,12,7,1,2,20,6,3]),
  .inr (53,[5,1,18,14,6,9,11,20,17,3,21,8,15,13,10,16,0,4,19,2,7,12]),
  .inr (15,[5,6,20,9,8,17,1,21,14,0,18,10,16,11,15,12,2,7,19,3,4,13]),
  .inr (20,[7,1,17,12,11,10,18,5,19,2,15,14,20,9,8,21,6,3,13,4,16,0]),
  .inr (4,[9,5,18,13,10,16,4,8,11,0,21,15,17,14,12,19,1,7,20,2,3,6]),
  .inr (17,[4,5,19,18,9,8,16,17,1,0,14,15,21,20,12,13,3,2,6,7,10,11]),
  .inr (2,[1,7,18,14,10,16,3,20,2,5,17,12,13,19,21,15,4,9,8,6,0,11]),
  .inr (2,[7,1,14,18,16,10,20,3,5,2,12,17,19,13,15,21,9,4,6,8,11,0]),
  .inr (0,[6,5,16,17,20,21,1,0,8,9,14,12,18,19,13,15,4,7,3,2,10,11]),
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges17 :
    locks (Ramsey22.a 171) opts17 fixed17 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases17 :
    casesOK (Ramsey22.a 171) opts17.sublists outcomes17 = true := by decide +kernel

theorem down17 (D : SimpleGraph (Fin 22)) (le : D ≤ target 171) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges17 cases17 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts18 : List Edge := [(6,21),(7,20),(10,17),(11,16),(14,19),(15,18)]
private def fixed18 : List Lock := [((0,15),32831),((0,16),65647),((0,19),526491),((0,20),1311845),((0,21),2230425),((1,14),16447),((1,17),131231),((1,18),263271),((1,20),1115238),((1,21),2623642),((2,8),367),((2,11),2207),((2,12),282677),((2,13),9415),((2,19),557118),((2,21),2261148),((3,9),671),((3,10),1135),((3,12),561210),((3,13),10443),((3,18),278589),((3,20),1130604),((4,6),127),((4,8),282929),((4,10),1687),((4,13),10899),((4,16),98366),((4,20),3707408),((5,7),191),((5,9),561714),((5,11),2411),((5,13),9571),((5,17),147517),((5,21),3428640),((6,9),1735),((6,12),5475),((6,15),98414),((6,19),590186),((7,8),2507),((7,12),6803),((7,14),147613),((7,18),393877),((8,9),14083),((8,15),562466),((8,17),149833),((9,14),285201),((9,16),99974),((10,11),11459),((10,14),279653),((10,21),3421440),((11,15),559258),((11,20),3422464),((12,16),595234),((12,17),399889),((13,14),289089),((13,15),566914),((16,18),1377380),((17,19),2754712),((18,19),1840416)]
private def outcomes18 : List Result := [
  .inr (172,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (140,[2,1,11,6,15,10,0,7,5,17,9,4,14,8,16,20,12,13,18,19,21,3]),
  .inr (140,[1,2,6,11,10,15,7,0,17,5,4,9,14,8,20,16,13,12,19,18,3,21]),
  .inl 3350720,
  .inr (139,[1,2,4,16,13,9,5,7,17,6,0,10,14,8,20,11,12,3,15,19,18,21]),
  .inr (86,[2,4,9,11,16,20,0,7,12,13,3,10,18,6,15,19,14,1,8,21,17,5]),
  .inl 1246404,
  .inl 3350720,
  .inr (139,[2,1,16,4,9,13,7,5,6,17,10,0,14,8,11,20,3,12,19,15,21,18]),
  .inl 2296008,
  .inr (86,[4,2,11,9,20,16,7,0,13,12,10,3,18,6,19,15,1,14,21,8,5,17]),
  .inl 3350720,
  .inr (76,[0,1,10,9,17,18,6,7,12,11,5,4,19,8,16,15,3,2,14,13,21,20]),
  .inl 2296008,
  .inl 1246404,
  .inl 3350720,
  .inr (145,[2,0,14,4,7,5,11,12,6,16,13,8,9,17,1,10,15,20,19,3,21,18]),
  .inr (89,[2,4,16,6,12,9,0,14,7,21,19,8,13,11,1,20,10,18,17,5,15,3]),
  .inr (85,[5,2,14,8,16,9,13,1,10,18,12,15,11,17,4,7,6,20,21,0,3,19]),
  .inl 3350720,
  .inr (85,[0,2,6,9,10,8,7,12,16,17,1,11,15,18,4,13,14,3,19,5,20,21]),
  .inr (36,[1,6,18,11,16,20,0,12,9,17,4,13,15,10,3,14,8,2,19,5,21,7]),
  .inl 1246404,
  .inl 3350720,
  .inl 2705672,
  .inl 2296008,
  .inl 2705672,
  .inl 3350720,
  .inl 2705672,
  .inl 2296008,
  .inl 1246404,
  .inl 3350720,
  .inr (145,[0,2,4,14,5,7,12,11,16,6,8,13,9,17,10,1,20,15,3,19,18,21]),
  .inr (85,[2,5,8,14,9,16,1,13,18,10,15,12,11,17,7,4,20,6,0,21,19,3]),
  .inr (89,[4,2,6,16,9,12,14,0,21,7,8,19,13,11,20,1,18,10,5,17,3,15]),
  .inl 3350720,
  .inl 1476100,
  .inl 1476100,
  .inl 1246404,
  .inl 3350720,
  .inr (85,[2,0,9,6,8,10,12,7,17,16,11,1,15,18,13,4,3,14,5,19,21,20]),
  .inl 2296008,
  .inr (36,[6,1,11,18,20,16,12,0,17,9,13,4,15,10,14,3,2,8,5,19,7,21]),
  .inl 3350720,
  .inl 1476100,
  .inl 2296008,
  .inl 1246404,
  .inl 3350720,
  .inr (89,[4,5,9,10,6,7,19,20,11,12,13,14,8,21,0,1,15,16,2,3,17,18]),
  .inr (36,[6,5,20,8,11,9,4,14,10,16,15,12,13,17,0,3,21,18,1,7,19,2]),
  .inr (36,[5,6,8,20,9,11,14,4,16,10,12,15,13,17,3,0,18,21,7,1,2,19]),
  .inl 3350720,
  .inl 1476100,
  .inl 1476100,
  .inl 1246404,
  .inl 3350720,
  .inl 2705672,
  .inl 2296008,
  .inl 2705672,
  .inl 3350720,
  .inl 2705672,
  .inl 2296008,
  .inl 1246404,
  .inl 3350720]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges18 :
    locks (Ramsey22.a 172) opts18 fixed18 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases18 :
    casesOK (Ramsey22.a 172) opts18.sublists outcomes18 = true := by decide +kernel

theorem down18 (D : SimpleGraph (Fin 22)) (le : D ≤ target 172) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges18 cases18 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts19 : List Edge := [(3,8),(7,17),(10,16),(13,15)]
private def fixed19 : List Lock := [((0,16),66019),((0,17),134171),((0,19),526367),((0,20),1311201),((0,21),2115613),((1,14),17579),((1,15),36895),((1,18),262627),((1,20),1114594),((1,21),2623518),((2,5),278949),((2,6),967),((2,10),3103),((2,13),12823),((2,17),657438),((2,20),3426564),((3,6),1259),((3,9),4639),((3,13),11291),((3,18),279721),((3,20),1199144),((4,5),3131),((4,6),12883),((4,7),4255),((4,8),280853),((4,16),593950),((4,20),3811344),((5,9),995),((5,12),5291),((5,15),50345),((5,21),3418400),((6,11),10595),((6,14),279009),((6,21),3416896),((7,11),3243),((7,13),8675),((7,19),590306),((7,21),2199692),((8,10),1507),((8,12),4999),((8,15),295813),((8,17),663906),((9,10),5827),((9,11),3418880),((9,14),279429),((9,17),668178),((10,19),658458),((10,21),2247704),((11,12),6175),((11,15),51229),((11,16),722986),((12,14),53277),((12,18),299541),((12,20),1151680),((13,14),289057),((13,16),598370),((14,19),2639900),((15,19),2658332),((16,18),1376736),((17,18),1451104),((18,19),1843552)]
private def outcomes19 : List Result := [
  .inr (174,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (141,[2,0,4,1,9,6,16,7,3,13,10,5,8,14,15,18,12,17,20,11,21,19]),
  .inr (124,[2,1,11,8,17,6,5,0,9,10,4,16,7,12,14,13,15,3,18,20,19,21]),
  .inr (64,[3,1,7,2,17,6,9,0,4,14,8,13,10,15,11,16,12,5,19,18,20,21]),
  .inr (116,[2,1,17,7,11,5,6,4,12,16,0,10,8,9,13,14,3,15,18,20,19,21]),
  .inr (55,[5,1,9,0,15,7,11,6,3,17,4,10,8,18,12,16,2,13,21,14,20,19]),
  .inl 197802,
  .inl 197802,
  .inr (134,[1,2,11,12,8,14,5,9,15,6,7,16,4,0,21,3,17,10,13,18,19,20]),
  .inr (74,[0,1,7,2,8,11,9,13,4,10,14,12,6,3,20,5,17,18,19,15,21,16]),
  .inr (58,[2,0,19,10,12,9,6,1,17,11,7,18,8,4,16,5,15,3,14,20,13,21]),
  .inr (14,[0,2,17,3,14,10,8,1,7,12,9,16,11,4,13,6,15,5,20,21,18,19]),
  .inr (49,[2,4,19,12,8,9,6,10,17,13,0,14,7,1,18,3,5,11,15,20,16,21]),
  .inr (13,[1,2,13,0,16,11,8,10,7,12,3,17,9,6,14,4,5,15,20,21,19,18]),
  .inl 197802,
  .inl 197802]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges19 :
    locks (Ramsey22.a 174) opts19 fixed19 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases19 :
    casesOK (Ramsey22.a 174) opts19.sublists outcomes19 = true := by decide +kernel

theorem down19 (D : SimpleGraph (Fin 22)) (le : D ≤ target 174) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges19 cases19 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts20 : List Edge := [(6,20),(7,21),(8,19),(9,18),(14,15),(16,17)]
private def fixed20 : List Lock := [((0,13),9295),((0,14),18995),((0,17),133427),((0,19),526415),((0,21),2098483),((1,12),6223),((1,15),34099),((1,16),67123),((1,18),263311),((1,20),1050931),((2,4),1367),((2,5),1447),((2,9),1615),((2,14),290956),((2,16),602188),((2,20),1054861),((3,4),1627),((3,5),1707),((3,8),1359),((3,15),569420),((3,17),405644),((3,21),2106446),((4,7),1459),((4,12),1726480),((4,13),2106962),((4,18),296241),((5,6),1395),((5,12),1055137),((5,13),2466848),((5,19),543282),((6,7),1231),((6,14),543306),((6,17),700484),((6,18),296261),((7,15),296325),((7,16),356488),((7,19),543370),((8,9),1843),((8,13),405892),((8,14),149810),((8,16),99633),((9,12),602696),((9,15),99889),((9,17),150066),((10,11),3151),((10,12),38213),((10,14),26250),((10,17),2229554),((10,19),533582),((10,20),1082673),((11,13),27274),((11,15),39237),((11,16),1116721),((11,18),268429),((11,21),2116146),((12,21),2527492),((13,20),1339528),((18,19),880648),((20,21),3228208)]
private def outcomes20 : List Result := [
  .inr (175,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (147,[0,2,14,7,6,10,1,9,8,5,12,4,15,21,17,16,13,18,20,11,3,19]),
  .inr (147,[2,0,7,14,10,6,9,1,5,8,4,12,21,15,16,17,18,13,11,20,19,3]),
  .inr (93,[2,3,12,13,8,9,0,1,6,7,10,11,20,21,14,15,16,17,19,18,4,5]),
  .inr (144,[3,0,7,11,6,16,4,17,1,8,15,5,10,19,20,9,18,13,21,2,12,14]),
  .inr (81,[2,5,9,11,7,18,0,15,1,12,13,6,10,19,21,8,16,17,20,4,3,14]),
  .inr (90,[4,1,6,14,13,12,11,2,0,10,9,7,16,20,18,17,21,8,19,5,15,3]),
  .inr (33,[5,1,11,12,9,13,2,7,0,8,15,10,16,20,18,17,19,14,21,3,4,6]),
  .inr (144,[0,3,11,7,16,6,17,4,8,1,5,15,19,10,9,20,13,18,2,21,14,12]),
  .inr (90,[1,4,14,6,12,13,2,11,10,0,7,9,20,16,17,18,8,21,5,19,3,15]),
  .inr (81,[5,2,11,9,18,7,15,0,12,1,6,13,19,10,8,21,17,16,4,20,14,3]),
  .inr (33,[1,5,12,11,13,9,7,2,8,0,10,15,20,16,17,18,14,19,3,21,6,4]),
  .inr (82,[2,3,7,6,15,14,13,12,0,1,11,10,16,17,21,18,20,19,4,5,9,8]),
  .inr (29,[2,5,16,10,8,13,0,17,1,3,14,9,18,20,21,11,15,19,7,6,4,12]),
  .inr (29,[5,2,10,16,13,8,17,0,3,1,9,14,20,18,11,21,19,15,6,7,12,4]),
  .inr (6,[6,7,15,14,10,11,4,5,1,0,12,13,21,20,18,19,17,16,9,8,3,2]),
  .inr (135,[0,3,19,21,5,4,16,17,11,13,8,7,20,18,1,2,9,6,15,14,12,10]),
  .inr (80,[1,5,19,7,6,10,2,15,13,11,21,8,12,16,4,3,14,17,20,9,0,18]),
  .inr (80,[5,1,7,19,10,6,15,2,11,13,8,21,16,12,3,4,17,14,9,20,18,0]),
  .inr (32,[2,3,20,21,9,8,7,6,11,10,12,13,19,18,4,5,15,14,17,16,1,0]),
  .inr (70,[5,1,11,15,6,10,12,16,3,19,21,9,7,20,4,0,18,13,17,2,8,14]),
  .inr (24,[5,6,11,17,8,12,1,21,0,14,18,10,9,19,7,4,13,16,20,3,2,15]),
  .inr (28,[7,2,11,21,9,10,16,6,1,15,19,14,18,12,3,5,20,8,17,4,13,0]),
  .inr (5,[9,5,14,18,10,16,4,8,0,11,21,15,12,17,7,1,19,13,20,2,3,6]),
  .inr (70,[1,5,15,11,10,6,16,12,19,3,9,21,20,7,0,4,13,18,2,17,14,8]),
  .inr (28,[2,7,21,11,10,9,6,16,15,1,14,19,12,18,5,3,8,20,4,17,0,13]),
  .inr (24,[6,5,17,11,12,8,21,1,14,0,10,18,19,9,4,7,16,13,3,20,15,2]),
  .inr (5,[5,9,18,14,16,10,8,4,11,0,15,21,17,12,1,7,13,19,2,20,6,3]),
  .inr (25,[4,5,18,19,9,8,16,17,0,1,14,15,21,20,2,3,13,12,6,7,11,10]),
  .inr (3,[1,7,19,12,10,16,2,20,6,3,17,14,13,18,9,5,15,21,8,4,0,11]),
  .inr (3,[7,1,12,19,16,10,20,2,3,6,14,17,18,13,5,9,21,15,4,8,11,0]),
  .inr (0,[7,4,19,18,20,21,2,3,11,10,13,15,16,17,6,5,12,14,0,1,8,9]),
  .inr (119,[0,3,19,21,4,5,16,17,11,13,9,7,20,18,6,8,2,1,15,14,12,10]),
  .inr (61,[1,5,16,12,6,10,2,15,9,14,21,7,11,17,18,13,3,4,20,8,0,19]),
  .inr (61,[5,1,12,16,10,6,15,2,14,9,7,21,17,11,13,18,4,3,8,20,19,0]),
  .inr (25,[2,3,21,20,9,8,7,6,11,10,12,13,19,18,14,15,5,4,17,16,1,0]),
  .inr (54,[4,3,12,16,6,10,9,20,0,18,17,14,7,19,21,8,5,1,15,2,11,13]),
  .inr (16,[5,4,13,14,8,12,1,19,0,16,20,11,9,18,21,10,7,6,17,2,3,15]),
  .inr (21,[6,3,10,21,9,8,20,4,2,14,16,13,17,18,12,11,7,0,15,5,19,1]),
  .inr (3,[9,5,13,18,10,16,4,8,0,11,21,15,12,19,17,14,7,1,20,2,3,6]),
  .inr (54,[3,4,16,12,10,6,20,9,18,0,14,17,19,7,8,21,1,5,2,15,13,11]),
  .inr (21,[3,6,21,10,8,9,4,20,14,2,13,16,18,17,11,12,0,7,5,15,1,19]),
  .inr (16,[4,5,14,13,12,8,19,1,16,0,11,20,18,9,10,21,6,7,2,17,15,3]),
  .inr (3,[5,9,18,13,16,10,8,4,11,0,15,21,19,12,14,17,1,7,2,20,6,3]),
  .inr (17,[4,5,19,18,9,8,16,17,1,0,14,15,21,20,12,13,3,2,6,7,10,11]),
  .inr (2,[1,7,18,14,10,16,3,20,2,5,17,12,13,19,21,15,4,9,8,6,0,11]),
  .inr (2,[7,1,14,18,16,10,20,3,5,2,12,17,19,13,15,21,9,4,6,8,11,0]),
  .inr (0,[6,5,16,17,20,21,1,0,8,9,14,12,18,19,13,15,4,7,3,2,10,11]),
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges20 :
    locks (Ramsey22.a 175) opts20 fixed20 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases20 :
    casesOK (Ramsey22.a 175) opts20.sublists outcomes20 = true := by decide +kernel

theorem down20 (D : SimpleGraph (Fin 22)) (le : D ≤ target 175) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges20 cases20 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts21 : List Edge := [(6,21),(7,20),(8,18),(9,19),(14,15),(16,17)]
private def fixed21 : List Lock := [((0,13),9295),((0,14),18995),((0,17),133427),((0,19),526415),((0,21),2098483),((1,12),6223),((1,15),34099),((1,16),67123),((1,18),263311),((1,20),1050931),((2,4),1367),((2,5),1447),((2,9),1615),((2,14),290956),((2,16),602188),((2,20),1054797),((3,4),1627),((3,5),1707),((3,8),1359),((3,15),569420),((3,17),405644),((3,21),2106510),((4,7),1459),((4,12),1055057),((4,13),2777106),((4,18),329265),((5,6),1395),((5,12),1413153),((5,13),2107042),((5,19),657714),((6,7),1231),((6,14),618568),((6,17),657734),((6,18),329289),((7,15),438404),((7,16),329353),((7,19),657798),((8,9),1843),((8,13),569668),((8,14),149810),((8,16),99633),((9,12),291464),((9,15),99889),((9,17),150066),((10,11),3151),((10,12),38213),((10,14),26250),((10,17),2229554),((10,19),533582),((10,20),1082673),((11,13),27274),((11,15),39237),((11,16),1116721),((11,18),268429),((11,21),2116146),((12,21),2502788),((13,20),1401352),((18,19),880648),((20,21),3228208)]
private def outcomes21 : List Result := [
  .inr (176,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (146,[3,0,7,16,6,10,1,9,5,8,4,13,21,14,20,11,12,18,17,15,19,2]),
  .inr (146,[0,3,16,7,10,6,9,1,8,5,13,4,14,21,11,20,18,12,15,17,2,19]),
  .inr (87,[2,3,12,13,8,9,0,1,6,7,10,11,20,21,14,15,16,17,19,18,4,5]),
  .inr (148,[0,3,7,10,14,6,16,4,1,9,5,12,15,18,19,13,20,11,2,21,17,8]),
  .inr (91,[2,4,7,15,11,10,1,12,0,9,6,18,19,13,21,8,14,16,5,17,20,3]),
  .inr (83,[0,5,12,10,15,6,17,1,2,8,9,11,7,20,18,14,19,13,3,21,4,16]),
  .inr (30,[1,7,11,12,13,9,6,2,0,8,10,14,16,20,19,15,18,17,3,21,4,5]),
  .inr (148,[3,0,10,7,6,14,4,16,9,1,12,5,18,15,13,19,11,20,21,2,8,17]),
  .inr (83,[5,0,10,12,6,15,1,17,8,2,11,9,20,7,14,18,13,19,21,3,16,4]),
  .inr (91,[4,2,15,7,10,11,12,1,9,0,18,6,13,19,8,21,16,14,17,5,3,20]),
  .inr (30,[7,1,12,11,9,13,2,6,8,0,14,10,20,16,15,19,17,18,21,3,5,4]),
  .inr (94,[2,3,7,6,15,14,12,13,0,1,11,10,16,17,21,18,20,19,4,5,9,8]),
  .inr (34,[6,1,10,17,8,16,0,18,4,3,9,11,20,13,19,14,12,21,7,5,15,2]),
  .inr (34,[1,6,17,10,16,8,18,0,3,4,11,9,13,20,14,19,21,12,5,7,2,15]),
  .inr (6,[6,7,15,14,10,11,4,5,1,0,12,13,21,20,18,19,17,16,9,8,3,2]),
  .inr (117,[1,3,18,20,5,4,14,17,10,12,6,8,19,21,0,2,7,9,16,15,11,13]),
  .inr (53,[4,0,13,15,6,9,2,19,12,7,10,16,18,14,5,1,8,21,20,11,17,3]),
  .inr (53,[0,4,15,13,9,6,19,2,7,12,16,10,14,18,1,5,21,8,11,20,3,17]),
  .inr (17,[2,3,20,21,9,8,7,6,11,10,12,13,19,18,4,5,15,14,17,16,1,0]),
  .inr (60,[3,4,11,17,9,6,20,8,0,19,14,18,12,16,5,1,21,7,2,15,13,10]),
  .inr (20,[3,6,9,20,11,10,4,13,0,16,8,21,17,12,7,1,14,15,5,18,19,2]),
  .inr (15,[2,7,16,11,17,8,19,3,4,13,12,15,9,20,6,5,18,10,1,21,0,14]),
  .inr (2,[4,9,13,19,16,10,8,6,0,11,15,21,14,18,7,1,17,12,3,20,5,2]),
  .inr (60,[4,3,17,11,6,9,8,20,19,0,18,14,16,12,1,5,7,21,15,2,10,13]),
  .inr (15,[7,2,11,16,8,17,3,19,13,4,15,12,20,9,5,6,10,18,21,1,14,0]),
  .inr (20,[6,3,20,9,10,11,13,4,16,0,21,8,12,17,1,7,15,14,18,5,2,19]),
  .inr (2,[9,4,19,13,10,16,6,8,11,0,21,15,18,14,1,7,12,17,20,3,2,5]),
  .inr (26,[4,5,18,19,9,8,16,17,0,1,14,15,21,20,2,3,13,12,6,7,11,10]),
  .inr (4,[7,1,14,17,10,16,2,20,6,3,12,19,18,13,9,5,15,21,8,4,11,0]),
  .inr (4,[1,7,17,14,16,10,20,2,3,6,19,12,13,18,5,9,21,15,4,8,0,11]),
  .inr (0,[7,4,19,18,20,21,2,3,11,10,13,15,16,17,6,5,12,14,0,1,8,9]),
  .inr (133,[1,2,20,18,5,4,14,15,12,10,6,9,21,19,8,7,3,0,17,16,13,11]),
  .inr (69,[4,0,7,20,6,10,2,18,8,14,13,16,15,12,21,9,1,5,19,11,17,3]),
  .inr (69,[0,4,20,7,10,6,18,2,14,8,16,13,12,15,9,21,5,1,11,19,3,17]),
  .inr (26,[2,3,21,20,9,8,7,6,11,10,12,13,19,18,14,15,5,4,17,16,1,0]),
  .inr (79,[0,5,13,17,9,6,19,11,3,16,7,21,14,15,18,10,4,1,2,20,12,8]),
  .inr (27,[6,4,12,21,9,10,3,14,0,15,11,19,16,18,20,8,7,2,5,13,17,1]),
  .inr (23,[3,6,14,16,10,8,19,1,0,13,12,15,9,21,18,17,7,2,5,20,4,11]),
  .inr (4,[5,9,13,18,16,10,8,4,0,11,15,21,14,17,19,12,7,1,2,20,6,3]),
  .inr (79,[5,0,17,13,6,9,11,19,16,3,21,7,15,14,10,18,1,4,20,2,8,12]),
  .inr (23,[6,3,16,14,8,10,1,19,13,0,15,12,21,9,17,18,2,7,20,5,11,4]),
  .inr (27,[4,6,21,12,10,9,14,3,15,0,19,11,18,16,8,20,2,7,13,5,1,17]),
  .inr (4,[9,5,18,13,10,16,4,8,11,0,21,15,17,14,12,19,1,7,20,2,3,6]),
  .inr (32,[4,5,19,18,9,8,16,17,1,0,14,15,21,20,12,13,3,2,6,7,10,11]),
  .inr (5,[7,1,12,17,10,16,2,20,3,6,13,19,18,14,21,15,5,9,8,4,11,0]),
  .inr (5,[1,7,17,12,16,10,20,2,6,3,19,13,14,18,15,21,9,5,4,8,0,11]),
  .inr (0,[6,5,16,17,20,21,1,0,8,9,14,12,18,19,13,15,4,7,3,2,10,11]),
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges21 :
    locks (Ramsey22.a 176) opts21 fixed21 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases21 :
    casesOK (Ramsey22.a 176) opts21.sublists outcomes21 = true := by decide +kernel

theorem down21 (D : SimpleGraph (Fin 22)) (le : D ≤ target 176) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges21 cases21 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts22 : List Edge := [(6,9),(7,8),(10,14),(11,17),(12,16),(13,15),(18,19)]
private def fixed22 : List Lock := [((0,14),24755),((0,15),34099),((0,18),264271),((0,20),1116237),((0,21),2622769),((1,16),67663),((1,17),135695),((1,19),525619),((1,20),1312846),((1,21),2121906),((2,4),8407),((2,5),4775),((2,8),2383),((2,10),5647),((2,15),299534),((2,21),3424452),((3,4),2395),((3,5),1835),((3,7),4751),((3,13),10319),((3,14),280654),((3,21),3441416),((4,9),1843),((4,12),12467),((4,17),663729),((4,20),3424464),((5,6),8435),((5,11),3379),((5,16),591153),((5,20),3441440),((6,10),3403),((6,12),6223),((6,15),297290),((6,17),663749),((7,10),5795),((7,11),10439),((7,15),299682),((7,16),598213),((8,12),5899),((8,13),9523),((8,14),280914),((8,17),657161),((9,11),3851),((9,13),12935),((9,14),283270),((9,16),591625),((10,18),296242),((10,20),1150216),((11,19),591949),((11,21),2189392),((12,19),659981),((12,21),2257056),((13,18),286898),((13,20),1140804),((14,19),2646192),((15,19),2655536),((16,18),1378380),((17,18),1446412)]
private def outcomes22 : List Result := [
  .inr (177,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (142,[3,2,4,5,12,13,1,6,7,0,15,10,11,14,20,21,17,18,8,9,16,19]),
  .inr (142,[2,3,12,13,5,4,7,1,0,6,11,15,14,10,17,18,21,20,9,8,19,16]),
  .inl 3408832,
  .inr (143,[2,1,17,11,6,5,16,12,9,10,0,8,7,4,3,15,14,13,20,18,21,19]),
  .inr (74,[1,0,9,11,8,7,3,10,12,4,2,14,13,6,5,20,18,17,19,15,21,16]),
  .inr (68,[1,0,18,19,6,7,9,3,4,10,2,11,12,8,5,20,15,16,17,13,21,14]),
  .inl 3408832,
  .inr (143,[1,2,6,5,11,17,9,16,10,12,7,0,4,8,14,13,15,3,18,20,19,21]),
  .inr (68,[0,1,6,7,19,18,4,9,10,3,12,2,8,11,15,16,20,5,13,17,14,21]),
  .inr (74,[0,1,8,7,11,9,12,3,4,10,13,2,6,14,18,17,20,5,15,19,16,21]),
  .inl 3408832,
  .inr (66,[5,3,12,8,11,13,16,17,14,15,0,1,6,7,4,9,10,2,19,21,18,20]),
  .inr (13,[2,1,8,11,16,13,6,12,17,7,0,3,10,9,4,14,15,5,20,21,19,18]),
  .inr (14,[0,2,14,17,10,8,16,4,7,12,1,3,11,9,5,15,13,6,21,20,19,18]),
  .inl 3408832,
  .inr (143,[1,2,5,6,17,11,12,10,16,9,8,4,0,7,13,14,3,15,18,20,19,21]),
  .inr (68,[0,1,7,6,18,19,3,10,9,4,11,8,2,12,16,15,5,20,13,17,14,21]),
  .inr (74,[0,1,7,8,9,11,10,4,3,12,14,6,2,13,17,18,5,20,15,19,16,21]),
  .inl 3408832,
  .inr (66,[3,5,13,11,12,8,17,15,16,14,1,7,0,6,2,10,4,9,21,19,20,18]),
  .inr (14,[2,0,8,10,14,17,4,12,16,7,3,9,1,11,6,13,5,15,20,21,18,19]),
  .inr (13,[1,2,13,16,8,11,12,7,6,17,3,9,0,10,5,15,4,14,21,20,18,19]),
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inr (143,[2,1,11,17,5,6,10,9,12,16,4,7,8,0,15,3,13,14,20,18,21,19]),
  .inr (74,[1,0,11,9,7,8,4,12,10,3,6,13,14,2,20,5,17,18,19,15,21,16]),
  .inr (68,[1,0,19,18,7,6,10,4,3,9,8,12,11,2,20,5,16,15,17,13,21,14]),
  .inl 3408832,
  .inl 58418,
  .inl 58418,
  .inl 58418,
  .inl 3408832,
  .inr (66,[3,5,11,13,8,12,14,16,15,17,6,0,7,1,10,2,9,4,21,19,20,18]),
  .inr (14,[2,0,10,8,17,14,7,16,12,4,11,1,9,3,13,6,15,5,20,21,18,19]),
  .inr (13,[1,2,16,13,11,8,17,6,7,12,10,0,9,3,15,5,14,4,21,20,18,19]),
  .inl 3408832,
  .inl 58418,
  .inl 58418,
  .inl 58418,
  .inl 3408832,
  .inr (66,[5,3,8,12,13,11,15,14,17,16,7,6,1,0,9,4,2,10,19,21,18,20]),
  .inr (13,[2,1,11,8,13,16,7,17,12,6,9,10,3,0,14,4,5,15,20,21,19,18]),
  .inr (14,[0,2,17,14,8,10,12,7,4,16,9,11,3,1,15,5,6,13,21,20,19,18]),
  .inl 3408832,
  .inl 58418,
  .inl 58418,
  .inl 58418,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inr (153,[0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,2,3,20,21]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inr (96,[2,1,12,9,6,7,15,16,10,11,0,13,14,8,4,17,18,19,3,5,21,20]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inr (96,[1,2,6,7,9,12,10,15,11,16,14,0,8,13,18,19,17,4,5,3,20,21]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inr (31,[4,3,13,8,9,12,17,19,14,18,0,1,11,10,2,16,15,5,6,7,21,20]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inr (96,[1,2,7,6,12,9,16,11,15,10,13,8,0,14,19,18,4,17,5,3,20,21]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inr (31,[3,4,12,9,13,8,19,18,17,14,1,10,0,11,5,15,2,16,7,6,20,21]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inr (96,[2,1,9,12,7,6,11,10,16,15,8,14,13,0,17,4,19,18,3,5,21,20]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inl 58418,
  .inl 58418,
  .inl 58418,
  .inl 3408832,
  .inr (31,[3,4,9,12,8,13,14,17,18,19,11,0,10,1,15,5,16,2,7,6,20,21]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inl 58418,
  .inl 58418,
  .inl 58418,
  .inl 3408832,
  .inr (31,[4,3,8,13,12,9,18,14,19,17,10,11,1,0,16,2,5,15,6,7,21,20]),
  .inl 1835596,
  .inl 2884016,
  .inl 3408832,
  .inl 58418,
  .inl 58418,
  .inl 58418,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832,
  .inl 202765,
  .inl 202765,
  .inl 202765,
  .inl 3408832]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges22 :
    locks (Ramsey22.a 177) opts22 fixed22 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases22 :
    casesOK (Ramsey22.a 177) opts22.sublists outcomes22 = true := by decide +kernel

theorem down22 (D : SimpleGraph (Fin 22)) (le : D ≤ target 177) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges22 cases22 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts23 : List Edge := [(6,21),(7,20),(8,19),(9,18),(14,15),(16,17)]
private def fixed23 : List Lock := [((0,13),9295),((0,14),18995),((0,17),133427),((0,19),526415),((0,21),2098483),((1,12),6223),((1,15),34099),((1,16),67123),((1,18),263311),((1,20),1050931),((2,4),1367),((2,5),1447),((2,9),1615),((2,14),290956),((2,16),602188),((2,20),1054797),((3,4),1627),((3,5),1707),((3,8),1359),((3,15),569420),((3,17),405644),((3,21),2106510),((4,7),1459),((4,12),1055057),((4,13),2646546),((4,18),296241),((5,6),1395),((5,12),1347873),((5,13),2107042),((5,19),543282),((6,7),1231),((6,14),543306),((6,17),700484),((6,18),296261),((7,15),296325),((7,16),356488),((7,19),543370),((8,9),1843),((8,13),405892),((8,14),149810),((8,16),99633),((9,12),602696),((9,15),99889),((9,17),150066),((10,11),3151),((10,12),38213),((10,14),26250),((10,17),2229554),((10,19),533582),((10,20),1082673),((11,13),27274),((11,15),39237),((11,16),1116721),((11,18),268429),((11,21),2116146),((12,21),2494852),((13,20),1404936),((18,19),880648),((20,21),3228208)]
private def outcomes23 : List Result := [
  .inr (178,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (149,[3,0,7,16,6,10,1,9,5,8,4,13,21,14,20,11,12,18,17,15,19,2]),
  .inr (149,[0,3,16,7,10,6,9,1,8,5,13,4,14,21,11,20,18,12,15,17,2,19]),
  .inr (93,[2,3,12,13,8,9,0,1,6,7,10,11,20,21,14,15,16,17,19,18,4,5]),
  .inr (150,[3,0,7,12,6,15,5,17,1,8,14,4,9,20,19,10,18,13,21,2,11,16]),
  .inr (88,[5,0,7,18,6,15,1,17,2,8,10,9,19,12,20,11,14,13,21,3,16,4]),
  .inr (92,[2,3,8,10,14,7,9,1,0,13,15,6,11,20,17,19,21,12,16,5,4,18]),
  .inr (33,[5,1,11,12,9,13,2,7,0,8,15,10,16,20,18,17,19,14,21,3,4,6]),
  .inr (150,[0,3,12,7,15,6,17,5,8,1,4,14,20,9,10,19,13,18,2,21,16,11]),
  .inr (92,[3,2,10,8,7,14,1,9,13,0,6,15,20,11,19,17,12,21,5,16,18,4]),
  .inr (88,[0,5,18,7,15,6,17,1,8,2,9,10,12,19,11,20,13,14,3,21,4,16]),
  .inr (33,[1,5,12,11,13,9,7,2,8,0,10,15,20,16,17,18,14,19,3,21,6,4]),
  .inr (94,[2,3,7,6,15,14,12,13,0,1,11,10,16,17,21,18,20,19,4,5,9,8]),
  .inr (34,[6,1,10,17,8,16,0,18,4,3,9,11,20,13,19,14,12,21,7,5,15,2]),
  .inr (34,[1,6,17,10,16,8,18,0,3,4,11,9,13,20,14,19,21,12,5,7,2,15]),
  .inr (6,[6,7,15,14,10,11,4,5,1,0,12,13,21,20,18,19,17,16,9,8,3,2]),
  .inr (133,[0,3,19,21,5,4,16,17,11,13,8,7,20,18,1,2,9,6,15,14,12,10]),
  .inr (79,[4,1,14,15,6,9,2,20,12,8,10,18,17,13,5,0,7,21,19,11,16,3]),
  .inr (79,[1,4,15,14,9,6,20,2,8,12,18,10,13,17,0,5,21,7,11,19,3,16]),
  .inr (32,[2,3,20,21,9,8,7,6,11,10,12,13,19,18,4,5,15,14,17,16,1,0]),
  .inr (69,[5,1,12,15,6,10,11,19,3,17,21,9,7,20,4,0,16,13,18,2,8,14]),
  .inr (23,[7,2,9,21,8,10,5,20,4,11,17,18,16,14,6,3,12,15,19,1,13,0]),
  .inr (27,[2,7,18,16,9,10,13,5,1,17,20,8,12,21,6,4,19,11,14,3,0,15]),
  .inr (5,[9,5,14,18,10,16,4,8,0,11,21,15,12,17,7,1,19,13,20,2,3,6]),
  .inr (69,[1,5,15,12,10,6,19,11,17,3,9,21,20,7,0,4,13,16,2,18,14,8]),
  .inr (27,[7,2,16,18,10,9,5,13,17,1,8,20,21,12,4,6,11,19,3,14,15,0]),
  .inr (23,[2,7,21,9,10,8,20,5,11,4,18,17,14,16,3,6,15,12,1,19,0,13]),
  .inr (5,[5,9,18,14,16,10,8,4,11,0,15,21,17,12,1,7,13,19,2,20,6,3]),
  .inr (26,[4,5,18,19,9,8,16,17,0,1,14,15,21,20,2,3,13,12,6,7,11,10]),
  .inr (4,[7,1,14,17,10,16,2,20,6,3,12,19,18,13,9,5,15,21,8,4,11,0]),
  .inr (4,[1,7,17,14,16,10,20,2,3,6,19,12,13,18,5,9,21,15,4,8,0,11]),
  .inr (0,[7,4,19,18,20,21,2,3,11,10,13,15,16,17,6,5,12,14,0,1,8,9]),
  .inr (135,[1,2,20,18,5,4,14,15,12,10,6,9,21,19,8,7,3,0,17,16,13,11]),
  .inr (70,[4,0,7,20,6,10,2,17,8,14,13,18,15,11,21,9,1,5,16,12,19,3]),
  .inr (70,[0,4,20,7,10,6,17,2,14,8,18,13,11,15,9,21,5,1,12,16,3,19]),
  .inr (25,[2,3,21,20,9,8,7,6,11,10,12,13,19,18,14,15,5,4,17,16,1,0]),
  .inr (80,[4,3,12,16,6,10,9,20,0,18,17,14,7,19,21,8,5,1,15,2,11,13]),
  .inr (24,[7,4,9,19,8,12,3,20,2,15,16,13,17,11,18,10,6,5,21,1,14,0]),
  .inr (28,[5,3,12,18,10,9,17,4,0,13,20,8,11,21,14,19,7,2,16,6,1,15]),
  .inr (3,[9,5,13,18,10,16,4,8,0,11,21,15,12,19,17,14,7,1,20,2,3,6]),
  .inr (80,[3,4,16,12,10,6,20,9,18,0,14,17,19,7,8,21,1,5,2,15,13,11]),
  .inr (28,[3,5,18,12,9,10,4,17,13,0,8,20,21,11,19,14,2,7,6,16,15,1]),
  .inr (24,[4,7,19,9,12,8,20,3,15,2,13,16,11,17,10,18,5,6,1,21,0,14]),
  .inr (3,[5,9,18,13,16,10,8,4,11,0,15,21,19,12,14,17,1,7,2,20,6,3]),
  .inr (32,[4,5,19,18,9,8,16,17,1,0,14,15,21,20,12,13,3,2,6,7,10,11]),
  .inr (5,[7,1,12,17,10,16,2,20,3,6,13,19,18,14,21,15,5,9,8,4,11,0]),
  .inr (5,[1,7,17,12,16,10,20,2,6,3,19,13,14,18,15,21,9,5,4,8,0,11]),
  .inr (0,[6,5,16,17,20,21,1,0,8,9,14,12,18,19,13,15,4,7,3,2,10,11]),
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384,
  .inl 1294384]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges23 :
    locks (Ramsey22.a 178) opts23 fixed23 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases23 :
    casesOK (Ramsey22.a 178) opts23.sublists outcomes23 = true := by decide +kernel

theorem down23 (D : SimpleGraph (Fin 22)) (le : D ≤ target 178) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges23 cases23 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts24 : List Edge := [(2,6),(4,17),(5,18),(7,12),(10,20),(11,14),(15,16)]
private def fixed24 : List Lock := [((0,13),8907),((0,14),17747),((0,15),33139),((0,20),1050767),((0,21),2097779),((1,12),4467),((1,16),68623),((1,17),133263),((1,18),262859),((1,19),526643),((2,4),3351),((2,5),2471),((2,9),2703),((2,12),791813),((2,21),3170318),((3,4),1627),((3,5),747),((3,8),2447),((3,12),267849),((3,15),434316),((3,19),592909),((4,7),499),((4,13),2105970),((4,18),267601),((5,10),1395),((5,14),49522),((5,16),2306592),((6,11),2419),((6,16),71249),((6,17),393929),((6,19),528753),((6,20),1081714),((7,10),1739),((7,14),835972),((7,16),198797),((7,21),2106058),((8,9),883),((8,13),41442),((8,16),593157),((8,17),657797),((8,21),2114898),((9,14),2115146),((9,15),41698),((9,19),593425),((9,20),3148338),((10,13),353292),((10,15),50514),((10,17),199693),((11,12),73233),((11,13),1058958),((11,15),1083698),((11,18),330765),((12,20),1610032),((13,19),958596),((14,17),483340),((18,20),1400844),((18,21),2420800),((19,21),2708496)]
private def outcomes24 : List Result := [
  .inr (179,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (152,[0,3,1,7,12,13,2,6,5,10,4,9,20,15,11,14,19,18,8,16,17,21]),
  .inr (155,[0,3,11,9,1,6,17,7,13,4,15,5,18,19,21,12,16,2,20,14,10,8]),
  .inr (95,[0,1,4,13,3,9,2,12,6,10,7,8,16,21,14,11,20,5,17,15,19,18]),
  .inr (144,[1,2,12,10,14,0,4,5,6,7,9,13,15,11,18,8,21,17,3,16,20,19]),
  .inr (81,[1,4,3,10,14,5,0,6,7,9,8,17,13,11,16,12,20,15,2,18,21,19]),
  .inr (90,[0,5,15,16,3,1,11,7,13,6,17,8,9,14,21,10,19,2,4,12,18,20]),
  .inr (33,[0,3,4,16,6,1,2,10,9,11,17,14,15,12,19,8,21,7,5,13,18,20]),
  .inr (148,[1,2,17,15,8,5,4,0,6,7,11,13,3,10,19,9,21,16,12,14,20,18]),
  .inr (83,[2,3,4,7,16,9,1,0,6,12,13,14,5,10,18,8,21,17,11,15,19,20]),
  .inr (91,[0,5,20,19,3,6,12,2,10,7,16,8,4,15,21,9,17,1,18,11,14,13]),
  .inr (30,[0,3,4,16,5,10,2,1,9,11,17,15,7,12,19,8,21,6,14,13,18,20]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (149,[2,1,5,7,8,12,15,11,6,14,0,4,20,21,13,19,9,17,18,10,3,16]),
  .inr (88,[4,1,2,7,8,14,3,11,6,12,0,10,20,19,9,16,17,21,13,15,5,18]),
  .inr (92,[4,1,13,10,0,12,16,17,7,11,2,6,19,20,15,18,9,5,21,14,3,8]),
  .inr (34,[2,0,4,10,3,12,5,14,8,13,1,9,19,20,11,15,18,7,21,16,6,17]),
  .inr (70,[3,2,8,7,14,1,12,9,6,11,0,13,21,15,18,19,17,16,5,10,4,20]),
  .inr (24,[0,3,2,9,15,6,1,10,8,11,4,16,18,17,13,14,20,21,5,12,7,19]),
  .inr (28,[1,4,13,18,0,2,16,14,9,11,5,8,19,21,20,15,17,6,7,10,3,12]),
  .inr (5,[0,2,3,12,6,5,4,15,10,14,1,13,21,18,19,11,20,8,9,16,7,17]),
  .inr (79,[3,2,12,14,8,7,11,0,6,13,1,10,5,17,18,16,20,19,21,9,4,15]),
  .inr (23,[0,5,4,9,11,12,1,3,8,14,2,17,6,16,18,13,20,19,15,10,7,21]),
  .inr (27,[0,5,17,16,1,11,14,6,10,12,2,8,4,21,20,15,13,3,19,9,7,18]),
  .inr (4,[0,2,6,14,3,15,4,5,10,13,1,12,9,18,19,11,20,8,21,16,7,17]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (138,[3,1,5,7,8,16,11,13,6,15,4,0,18,21,2,19,9,20,17,10,12,14]),
  .inr (71,[5,0,1,6,10,15,3,9,7,17,8,2,21,13,4,12,19,20,14,18,11,16]),
  .inr (84,[3,2,6,7,1,11,17,16,9,10,8,0,19,21,4,18,13,5,20,14,12,15]),
  .inr (29,[4,0,3,10,1,11,6,15,8,18,9,2,19,20,5,12,17,7,21,13,14,16]),
  .inr (54,[0,2,11,7,13,3,9,14,6,12,8,1,17,16,5,18,15,20,4,10,21,19]),
  .inr (16,[0,2,3,9,15,4,1,11,8,13,10,6,20,14,7,16,17,19,5,12,21,18]),
  .inr (21,[2,5,19,17,1,3,20,13,9,10,11,0,16,21,7,14,15,4,6,8,12,18]),
  .inr (3,[0,2,3,12,6,5,4,15,10,13,14,1,21,18,7,11,20,8,9,16,17,19]),
  .inr (60,[0,2,13,12,10,14,8,3,6,11,7,1,4,17,5,19,15,20,18,9,21,16]),
  .inr (15,[4,1,0,9,14,12,3,2,8,16,10,5,7,11,6,13,21,19,15,17,18,20]),
  .inr (20,[0,5,19,17,2,8,13,3,10,9,15,1,6,20,7,16,18,4,21,11,14,12]),
  .inr (2,[0,3,5,14,2,15,6,4,10,13,12,1,9,19,7,11,20,8,21,16,17,18]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (154,[2,0,4,17,5,13,18,15,6,20,8,9,12,21,10,3,1,19,14,7,11,16]),
  .inr (95,[3,2,0,10,11,14,1,7,6,18,9,16,19,13,12,4,5,20,8,15,17,21]),
  .inr (95,[4,5,11,21,0,8,20,19,15,13,17,12,7,18,16,3,2,1,14,6,9,10]),
  .inr (35,[3,4,0,8,1,16,6,13,20,9,17,14,12,11,19,2,5,7,18,21,15,10]),
  .inr (82,[0,5,9,16,8,3,13,10,15,7,18,19,11,6,20,1,4,12,2,14,21,17]),
  .inr (29,[1,6,4,18,12,5,0,9,8,16,11,19,14,10,15,3,7,17,2,13,21,20]),
  .inr (29,[3,7,12,20,4,2,17,14,13,10,21,15,9,16,19,1,6,0,5,8,11,18]),
  .inr (6,[0,9,2,20,3,6,5,12,11,14,18,17,13,15,16,1,8,4,7,10,19,21]),
  .inr (94,[0,4,9,16,8,11,13,2,14,7,19,18,3,6,21,1,5,12,10,15,20,17]),
  .inr (34,[3,5,2,13,15,11,0,1,8,17,12,19,6,10,14,4,7,18,9,16,21,20]),
  .inr (34,[4,7,15,20,2,9,18,6,16,10,21,14,1,17,19,3,5,0,11,8,12,13]),
  .inr (6,[0,8,2,20,3,13,4,7,10,14,17,18,6,15,19,1,9,5,12,11,16,21]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (93,[4,1,7,13,6,17,19,14,9,20,2,11,15,21,10,5,0,18,16,8,3,12]),
  .inr (33,[6,2,0,11,8,19,3,17,9,20,1,15,18,16,10,4,7,21,14,13,5,12]),
  .inr (33,[4,7,8,12,0,14,21,18,13,16,5,10,17,20,15,6,2,3,19,9,1,11]),
  .inr (6,[2,4,1,15,0,17,8,19,10,20,7,12,18,21,13,3,5,9,16,11,6,14]),
  .inr (25,[0,7,11,21,10,5,16,15,9,18,3,12,14,19,13,1,6,17,4,8,2,20]),
  .inr (3,[6,4,0,13,11,7,2,14,10,19,5,21,17,12,15,3,8,20,1,16,9,18]),
  .inr (3,[3,8,11,18,0,1,20,17,16,12,9,15,14,19,21,6,4,2,7,10,5,13]),
  .inr (0,[11,1,8,16,9,4,2,15,20,19,5,14,13,18,12,10,0,3,7,21,6,17]),
  .inr (32,[0,7,11,20,10,15,16,5,9,18,3,12,4,19,13,1,6,17,14,8,2,21]),
  .inr (5,[6,4,0,14,11,19,2,1,10,17,5,21,7,12,15,3,8,20,13,16,9,18]),
  .inr (5,[3,8,11,18,0,13,20,7,16,12,9,15,1,17,21,6,4,2,19,10,5,14]),
  .inr (0,[9,2,11,19,10,12,1,5,20,17,4,13,6,16,15,8,3,0,14,21,7,18]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (87,[4,0,7,13,6,15,18,16,8,20,11,2,17,21,3,5,1,19,14,9,10,12]),
  .inr (30,[5,2,0,11,8,19,3,17,9,20,10,7,18,16,1,4,6,21,15,13,14,12]),
  .inr (30,[4,6,8,12,0,15,21,18,13,16,14,1,17,20,7,5,2,3,19,9,10,11]),
  .inr (6,[2,5,1,15,0,18,9,16,11,20,12,7,17,21,6,3,4,8,19,10,13,14]),
  .inr (17,[0,6,11,20,10,4,17,14,8,18,12,3,15,19,2,1,7,16,5,9,13,21]),
  .inr (2,[2,6,0,13,11,7,3,12,10,18,15,9,17,14,4,5,8,20,1,16,21,19]),
  .inr (2,[5,8,11,19,0,1,20,17,16,14,21,4,12,18,9,2,6,3,7,10,15,13]),
  .inr (0,[8,2,10,18,11,5,1,12,20,16,15,7,14,17,4,9,3,0,6,21,13,19]),
  .inr (26,[0,6,11,21,10,14,17,4,8,18,12,3,5,19,2,1,7,16,15,9,13,20]),
  .inr (4,[3,4,0,13,11,19,2,1,10,17,15,9,7,14,5,6,8,20,12,16,21,18]),
  .inr (4,[6,8,11,18,0,12,20,7,16,14,21,5,1,17,9,3,4,2,19,10,15,13]),
  .inr (0,[10,1,9,17,8,15,2,4,20,18,12,6,7,19,5,11,0,3,13,21,14,16]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 1068046,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges24 :
    locks (Ramsey22.a 179) opts24 fixed24 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases24 :
    casesOK (Ramsey22.a 179) opts24.sublists outcomes24 = true := by decide +kernel

theorem down24 (D : SimpleGraph (Fin 22)) (le : D ≤ target 179) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges24 cases24 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts25 : List Edge := [(2,6),(3,16),(5,18),(7,12),(10,20),(11,15),(14,17)]
private def fixed25 : List Lock := [((0,13),8411),((0,14),16843),((0,15),33883),((0,20),1050779),((0,21),2098771),((1,12),2110050),((1,16),68135),((1,17),134171),((1,18),262363),((1,19),526631),((2,3),3343),((2,4),3607),((2,7),2471),((2,13),2175524),((2,18),398853),((3,5),491),((3,9),731),((3,12),267593),((3,21),2131034),((4,5),755),((4,8),475),((4,12),267857),((4,14),24794),((4,19),658457),((5,10),3367),((5,15),577828),((5,17),199205),((6,11),2267),((6,16),328401),((6,17),394329),((6,19),786889),((6,20),1056986),((7,10),1243),((7,15),41178),((7,17),199313),((7,21),2106066),((8,9),995),((8,13),25034),((8,16),592165),((8,17),658693),((8,21),3148070),((9,14),25314),((9,15),2131538),((9,19),592421),((9,20),3148326),((10,13),42074),((10,14),50506),((10,16),200197),((11,12),72229),((11,13),1058970),((11,14),1067302),((11,18),330385),((12,20),1593636),((13,19),1663136),((15,16),3383312),((18,20),1482776),((18,21),2420800),((19,21),2707492)]
private def outcomes25 : List Result := [
  .inr (180,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),
  .inr (152,[1,2,0,14,15,4,3,11,5,7,6,8,9,21,12,13,19,18,17,16,20,10]),
  .inr (155,[1,2,12,0,4,10,16,5,14,8,18,6,21,9,11,20,3,17,15,13,7,19]),
  .inr (95,[0,1,3,4,13,9,2,12,6,10,7,8,16,21,11,14,5,20,17,15,19,18]),
  .inr (150,[1,2,16,11,9,0,5,4,6,7,10,13,14,12,8,18,17,21,3,15,19,20]),
  .inr (88,[2,3,4,16,19,0,1,9,6,7,11,13,10,18,8,14,17,21,5,15,20,12]),
  .inr (92,[0,5,18,4,11,3,9,6,14,8,19,12,15,10,13,21,1,16,2,7,17,20]),
  .inr (33,[0,3,6,4,16,1,2,10,9,11,17,14,15,12,8,19,7,21,5,13,18,20]),
  .inr (136,[1,2,11,14,16,5,4,0,6,7,9,12,3,10,8,19,17,21,13,15,20,18]),
  .inr (71,[1,3,5,12,13,8,0,4,7,6,9,14,2,16,10,15,19,20,11,18,21,17]),
  .inr (84,[1,5,18,3,10,12,13,0,14,15,19,11,4,7,6,20,2,17,8,9,16,21]),
  .inr (30,[0,3,5,4,16,10,2,1,9,11,17,15,7,12,8,19,6,21,14,13,18,20]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (146,[2,1,8,5,7,12,15,11,6,14,0,4,20,21,19,13,17,9,18,10,3,16]),
  .inr (83,[4,1,2,8,10,13,3,18,6,7,0,11,14,20,16,9,21,17,19,15,5,12]),
  .inr (91,[3,1,9,0,7,14,17,8,11,13,4,6,21,19,20,18,5,12,16,10,2,15]),
  .inr (34,[2,0,3,4,10,12,5,14,8,13,1,9,19,20,15,11,7,18,21,16,6,17]),
  .inr (69,[3,2,14,8,7,1,11,9,6,12,0,13,21,15,17,16,19,18,5,10,4,20]),
  .inr (23,[4,1,0,13,16,2,5,18,8,9,3,15,17,21,11,12,20,19,7,10,6,14]),
  .inr (27,[1,3,15,0,12,7,13,8,9,18,4,11,20,16,17,19,5,14,2,10,6,21]),
  .inr (5,[0,2,6,3,12,5,4,15,10,14,1,13,21,18,11,19,8,20,9,16,7,17]),
  .inr (53,[3,2,7,12,13,8,11,1,6,14,0,10,5,18,17,16,20,19,21,9,4,15]),
  .inr (15,[0,3,4,13,11,10,1,6,8,9,2,15,5,20,14,12,21,19,18,17,7,16]),
  .inr (20,[2,4,16,0,9,14,18,1,11,12,6,8,7,17,19,21,5,13,15,10,3,20]),
  .inr (4,[0,2,3,6,14,15,4,5,10,13,1,12,9,18,11,19,8,20,21,16,7,17]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (147,[3,1,8,5,7,16,11,13,6,15,4,0,18,21,19,2,20,9,17,10,12,14]),
  .inr (81,[3,0,1,12,11,8,4,16,7,10,6,2,17,19,14,5,20,15,21,18,13,9]),
  .inr (90,[3,2,10,0,6,18,19,8,12,20,9,1,21,16,15,4,5,11,17,13,7,14]),
  .inr (29,[4,0,1,3,10,11,6,15,8,18,9,2,19,20,12,5,7,17,21,13,14,16]),
  .inr (80,[0,2,13,11,7,3,9,14,6,12,8,1,17,16,18,5,20,15,4,10,21,19]),
  .inr (24,[2,1,0,14,17,4,3,13,8,9,10,5,16,19,15,6,20,21,7,12,18,11]),
  .inr (28,[0,6,15,1,11,3,17,8,10,12,19,2,20,18,13,7,4,16,5,9,14,21]),
  .inr (3,[0,2,6,3,12,5,4,15,10,13,14,1,21,18,11,7,8,20,9,16,17,19]),
  .inr (61,[0,2,9,14,12,13,8,3,6,11,7,1,4,17,19,5,20,15,18,10,21,16]),
  .inr (16,[3,1,0,16,14,10,2,7,8,9,11,5,6,18,15,4,17,19,21,12,20,13]),
  .inr (21,[1,4,14,2,10,12,15,0,8,18,16,3,7,17,19,6,5,20,11,9,13,21]),
  .inr (2,[0,3,2,5,14,15,6,4,10,13,12,1,9,19,11,7,8,20,21,16,17,18]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (154,[2,1,5,4,17,12,19,14,7,20,9,8,13,21,3,11,18,0,15,6,10,16]),
  .inr (95,[4,2,0,11,21,7,1,14,6,13,12,17,8,18,3,9,20,5,19,15,16,10]),
  .inr (95,[3,5,11,0,10,19,20,8,15,18,16,9,14,13,4,17,1,2,7,6,12,21]),
  .inr (35,[3,4,1,0,8,16,6,13,20,9,17,14,12,11,2,19,7,5,18,21,15,10]),
  .inr (94,[0,5,8,9,16,3,12,10,15,7,18,19,11,6,1,20,13,4,2,14,21,17]),
  .inr (34,[4,5,2,15,20,1,0,11,8,10,14,21,9,17,3,12,18,7,6,16,19,13]),
  .inr (34,[3,7,15,2,13,6,18,9,16,17,19,12,11,10,4,21,0,5,1,8,14,20]),
  .inr (6,[0,9,3,2,20,6,5,12,11,14,18,17,13,15,1,16,4,8,7,10,19,21]),
  .inr (82,[0,4,8,9,16,11,12,2,14,7,19,18,3,6,1,21,13,5,10,15,20,17]),
  .inr (29,[3,6,4,12,20,9,0,5,8,10,15,21,2,16,1,11,17,7,14,13,19,18]),
  .inr (29,[1,7,12,4,18,14,17,2,13,16,19,11,5,10,3,21,0,6,9,8,15,20]),
  .inr (6,[0,8,3,2,20,13,4,7,10,14,17,18,6,15,1,19,5,9,12,11,16,21]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (87,[4,1,6,7,13,17,19,14,9,20,2,11,15,21,5,10,18,0,16,8,3,12]),
  .inr (30,[4,2,0,8,12,17,3,19,9,16,1,14,15,20,5,10,21,6,18,13,7,11]),
  .inr (30,[5,6,8,0,11,18,21,15,13,20,7,10,19,16,4,14,3,2,17,9,1,12]),
  .inr (6,[2,4,0,1,15,17,8,19,10,20,7,12,18,21,3,13,9,5,16,11,6,14]),
  .inr (26,[0,7,10,11,21,5,16,15,9,18,3,12,14,19,1,13,17,6,4,8,2,20]),
  .inr (4,[6,4,0,11,18,1,2,19,10,14,5,21,12,17,3,15,20,8,7,16,9,13]),
  .inr (4,[3,8,11,0,13,7,20,12,16,17,9,15,19,14,6,21,2,4,1,10,5,18]),
  .inr (0,[11,1,9,8,16,4,2,15,20,19,5,14,13,18,10,12,3,0,7,21,6,17]),
  .inr (17,[0,7,10,11,20,15,16,5,9,18,3,12,4,19,1,13,17,6,14,8,2,21]),
  .inr (2,[5,6,0,11,19,12,3,7,10,14,4,21,1,18,2,15,20,8,17,16,9,13]),
  .inr (2,[2,8,11,0,13,17,20,1,16,18,9,15,7,14,5,21,3,6,12,10,4,19]),
  .inr (0,[9,2,10,11,19,12,1,5,20,17,4,13,6,16,8,15,0,3,14,21,7,18]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inr (93,[4,0,6,7,13,15,18,16,8,20,11,2,17,21,5,3,19,1,14,9,10,12]),
  .inr (33,[4,2,0,8,12,17,3,19,9,16,10,5,14,20,6,1,21,7,18,13,15,11]),
  .inr (33,[6,7,8,0,11,18,21,14,13,20,15,1,19,16,4,5,3,2,17,9,10,12]),
  .inr (6,[2,5,0,1,15,18,9,16,11,20,12,7,17,21,3,6,8,4,19,10,13,14]),
  .inr (32,[0,6,10,11,20,4,17,14,8,18,12,3,15,19,1,2,16,7,5,9,13,21]),
  .inr (5,[3,4,0,11,18,1,2,19,10,12,15,9,13,17,6,5,20,8,7,16,21,14]),
  .inr (5,[6,8,11,0,14,7,20,13,16,17,21,5,19,12,3,9,2,4,1,10,15,18]),
  .inr (0,[8,2,11,10,18,5,1,12,20,16,15,7,14,17,9,4,0,3,6,21,13,19]),
  .inr (25,[0,6,10,11,21,14,17,4,8,18,12,3,5,19,1,2,16,7,15,9,13,20]),
  .inr (3,[3,4,0,11,18,14,2,7,10,12,15,9,1,19,6,5,20,8,17,16,21,13]),
  .inr (3,[6,8,11,0,13,17,20,1,16,19,21,5,7,12,3,9,2,4,14,10,15,18]),
  .inr (0,[10,1,8,9,17,15,2,4,20,18,12,6,7,19,11,5,3,0,13,21,14,16]),
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 1084678,
  .inl 266721,
  .inl 266721,
  .inl 266721,
  .inl 266721]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges25 :
    locks (Ramsey22.a 180) opts25 fixed25 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases25 :
    casesOK (Ramsey22.a 180) opts25.sublists outcomes25 = true := by decide +kernel

theorem down25 (D : SimpleGraph (Fin 22)) (le : D ≤ target 180) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges25 cases25 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete


private def opts26 : List Edge := []
private def fixed26 : List Lock := [((0,12),5059),((0,18),262239),((0,19),524463),((0,20),1050679),((0,21),2098235),((1,13),8255),((1,14),16559),((1,15),33371),((1,16),67671),((1,17),132515),((2,9),607),((2,10),1087),((2,12),1055046),((2,15),49357),((2,17),147877),((2,21),3147830),((3,8),431),((3,11),2111),((3,12),266954),((3,16),98905),((3,17),165513),((3,20),1310814),((4,7),191),((4,8),2359),((4,12),365136),((4,14),24637),((4,17),142385),((4,19),2622522),((5,6),127),((5,9),1595),((5,12),529826),((5,15),42041),((5,16),75829),((5,18),786606),((6,10),1627),((6,13),75861),((6,17),199489),((6,19),786638),((6,21),2359898),((7,11),2471),((7,13),24749),((7,16),82373),((7,20),1573286),((7,21),2266752),((8,13),142625),((8,15),165761),((8,18),267202),((8,21),2105090),((9,13),42521),((9,14),49865),((9,19),530306),((9,20),1055554),((10,14),148897),((10,16),200449),((10,18),2360858),((10,20),3148850),((11,14),84293),((11,15),100945),((11,18),1312854),((11,19),1575206),((12,13),2798592),((14,21),2940936),((15,20),1429568),((16,19),1790208),((17,18),970880)]
private def outcomes26 : List Result := [
  .inr (184,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem edges26 :
    locks (Ramsey22.a 184) opts26 fixed26 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem cases26 :
    casesOK (Ramsey22.a 184) opts26.sublists outcomes26 = true := by decide +kernel

theorem down26 (D : SimpleGraph (Fin 22)) (le : D ≤ target 184) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (target j ≃g D) :=
  RamseyDelete.transfer edges26 cases26 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph

private def mxIds : List (Fin 191) := [127,151,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,174,175,176,177,178,179,180,184]

def mxIndex (i : Fin 27) : Fin 191 := mxIds[i.val]?.getD 0


set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
theorem injective_index : Function.Injective mxIndex := by
  have distinct : ∀ i j : Fin 27, mxIndex i = mxIndex j → i = j := by decide +kernel
  intro i j
  exact distinct i j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
theorem below (i : Fin 27) (D : SimpleGraph (Fin 22))
    (le : D ≤ RamseyDelete.target (mxIndex i)) (small : Dᶜ.CliqueFree 7) :
    ∃ j, Nonempty (RamseyDelete.target j ≃g D) := by
  fin_cases i
  · exact down0 D le small
  · exact down1 D le small
  · exact down2 D le small
  · exact down3 D le small
  · exact down4 D le small
  · exact down5 D le small
  · exact down6 D le small
  · exact down7 D le small
  · exact down8 D le small
  · exact down9 D le small
  · exact down10 D le small
  · exact down11 D le small
  · exact down12 D le small
  · exact down13 D le small
  · exact down14 D le small
  · exact down15 D le small
  · exact down16 D le small
  · exact down17 D le small
  · exact down18 D le small
  · exact down19 D le small
  · exact down20 D le small
  · exact down21 D le small
  · exact down22 D le small
  · exact down23 D le small
  · exact down24 D le small
  · exact down25 D le small
  · exact down26 D le small

end RamseyMaxFive

namespace RamseyMaxFive
open RamseyWalks RamseyScores RamseyMask Ramsey22


private def rows_127 : List ℕ := [435,437,442,444,467,469,474,476,931,933,938,940,1475,1477,1482,1484,1923,1925,1930,1932,2234,2236,2266,2268,4405,4412,4901,4908,6204,8499,8506,8531,8538,10298,10330,12593,12600,14392,16563,16565,17059,17061,18051,18053,18610,18612,20533,21029,22580,32979,32981,33987,33989,35026,35028,41043,43090,49299,49301,50307,50309,51346,51348,66339,66346,66883,66890,67331,67338,70433,70440,74019,74026,74051,74058,78113,78120,139315,141362,143409,145456,147507,148003,149554,151601,152097,153648,172051,174098,180243,182290,197155,201249,204835,208929,263493,263941,267013,280069,283141,296005,312325,329025,329473,332545,336193,340225,414209,463361,471041,524972,525964,526508,528940,530476,541348,542340,542884,545316,546852,574596,575620,594472,676384,677920,725536,804356,807428,836612,938496,987648,1048924,1049932,1050716,1052956,1054748,1057112,1058904,1061144,1062936,1083476,1091664,1115464,1122632,1126664,1194000,1222672,1312068,1344580,1377600,1384768,1388800,1519616,1579020,1868804,2035712,2098378,2098826,2099402,2107466,2115202,2131138,2132162,2140226,2147458,2148482,2163786,2164234,2170954,2271234,2279426,2623112,2639488,2671744,2672768,2688520,2803712,2901504,2933760,2950656,3031552,3063808,3080704,3156040,3188800,3212360,3219528,3319808,3441728,3448896,3474496,3481664,3579904,3612672,3736584,3835904,3965952,3998720,4096000,4128768,303169,434177,442369,1315076,1573900,1607684,1642504,1710080,1839108,2245122,2294274,2301954,2623624,3672072]
private def cols_127 : List ℕ := [11248566309812931928793734647686210796209517783786006669112115,5759265950627214211551793494945775540964628709712357734198105429,501364669808805000759733469929880441023593246162475835942677162,19874634999233209300033504654148535999383886490170709228302159052,139371490714010294543682759037733117975593215,80995936807792324671002383911088033551,1613006727090150909646679197556781214631049627098285126775024,6582018229329802520915701604094686265705035309211902010456014847,12855504354071927417600393173367769945317873519830575396945919,2468256844659155148713821405157910488330730482105640479181704960,26039430042618414204480314859878560604131822262131727082188800,20003215224811152749407812669478567339868013299580328389228101632,732763748182099631368543788441324043349068394447357775892709376,3295853014289151525069797723017588985607238274788683896839995392,829180036149064770108554410792713622033608772107713041519345664,63230646998632610418783488867950097156457639035115434605019136,5040404567574916384939687850778785829678655110696675459003842560,5975870107192133246888851448221804527937019339890807222285893632,437011442567164717177042146614011650223952634562653559881465856,20544677799701220377580660698905756745802859676678340638308040704,13975540158660474190805183061146811957155720305749865585497341952,25506927576522952552333711958549841602104626075546581946242957312]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_127 : coverOK 22 a127 rows_127 cols_127 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_127 : (graph 22 a127)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a127 rows_127 cols_127 (adj_iff oka127) pass_127

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_127 : fastScore 22 a127 = 132295920 := by decide +kernel

private def rows_151 : List ℕ := [119,183,343,407,615,679,1351,1607,2439,2695,3335,3591,4211,4217,4275,4281,4435,4441,4499,4505,4707,4713,4771,4777,5443,5449,5699,5705,8373,8377,8597,8601,10629,16725,16729,17733,17737,19717,24853,24857,26885,33445,33449,35461,36357,41125,41129,43141,52229,59397,67971,68227,68867,69123,70019,70025,70275,70281,70915,70921,71171,71177,74121,76161,83209,85249,90377,92417,98953,99849,100993,101889,106633,108673,115721,117761,122889,124929,131190,131254,131414,131478,133510,139444,139668,141700,147796,155924,157956,172196,174212,190468,262758,263750,265734,266850,267842,298500,314372,331266,333314,364032,379904,393318,444420,528504,529000,529992,655476,663604,671828,679956,696356,712708,787044,788036,791136,792128,803908,819748,820740,836612,917604,933956,950308,966660,1052850,1052856,1053346,1053352,1056952,1082024,1089704,1116802,1118850,1118856,1147528,1149568,1155208,1157248,1179826,1188016,1220768,1222784,1315362,1378818,1380866,1411584,1577016,1577512,1581112,1606184,1613864,1712176,1744928,1839648,1868320,1998880,2101586,2101592,2102594,2102600,2113880,2114888,2122008,2166018,2168066,2168072,2180360,2182400,2187528,2189568,2228562,2244944,2253072,2255104,2364482,2427906,2429954,2444288,2625624,2626632,2637912,2638920,2646040,2768976,2777104,2888768,2901056,3031104,3475458,3477506,3540994,3674136,3678232,3809296,395270,558600,574472,581640,1181826,1441826,1476608,2230530,2490434,2508800,3149842,3215368,3219464,3221504,3276818,3287040,3936256,4063232]
private def cols_151 : List ℕ := [302231454903657293676543,1791847338581172511839942107841010447091494016180069699933265919,100433627766186892221457451839223731102939404493418798256127,618507989904055350393309902639226846851636162709605529909108736,1748436650921989628940095313753005382919706671932858885850787855,3213876088518345601749486281277000562648975460075167823228979,25712453965201803016292992422448062200603527740233434956771541,1606938044258990297842622220280057441925635024651962614072106,12855504449852528133044417660396439703953747582422281157018956,200867255532514703192960296199920811075221706642490001459888,603207008020678217552133839120478644852302833495069280963776,4186181886309093499202228518057587736334779061990721926669012736,6890566227772995613977313551494825216269959479754596353606414336,4526016449552262907449125693285578098331924220680745891439575040,52628588791213592554104628952166074079861136229013746817695744,7833822965762883220719744299350214385797334026906539657265152,1439821196829229968121529792421487446803204622450212919977181184,18201945086712051242103493391557035118535421691796737207778148352,19832942135352980599758636551889613247885375180414682453313060864,19747550205810433206704322703779729005238202839380047887549333504,26236576312968866934371054742992715152812654204817011986550226944,26315317846412990573791983264083920550645045684803371981464403968]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_151 : coverOK 22 a151 rows_151 cols_151 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_151 : (graph 22 a151)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a151 rows_151 cols_151 (adj_iff oka151) pass_151

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_151 : fastScore 22 a151 = 138488216 := by decide +kernel

private def rows_156 : List ℕ := [63,111,159,207,311,359,571,667,2355,2611,4203,4299,4451,4651,4747,5315,5443,5763,6435,6691,7427,7683,8343,8391,8471,8519,8851,9411,9539,9859,10515,10771,11523,11779,16445,16693,16953,18737,18993,21033,22817,23073,32830,33078,33338,35122,35378,41238,43282,43538,49212,49460,49720,51504,51760,65645,65741,65893,69737,69833,69985,70849,70977,81965,82213,86057,86305,131230,131278,131738,139414,139462,139922,140482,140930,163870,164378,172054,172562,196812,266346,266442,266794,266890,267458,267906,268834,269826,283176,285216,295466,297506,311848,313888,331880,331976,332992,348200,393418,393866,394434,394882,426506,458952,459968,532629,532677,532757,532805,533697,533825,534801,535809,540949,542993,565524,567568,573716,575760,590021,590149,591041,591169,606469,663700,663748,664768,696340,721092,722112,1071392,1098020,1100064,1114468,1118560,1119552,1130788,1134880,1333280,1361952,1380448,1381440,1396768,1508416,1581380,1582400,1584384,1614084,1616128,1622276,1624320,1638724,1639744,1655044,1712196,1713216,1744900,1769540,1770560,2140688,2146840,2148880,2228888,2237072,2238080,2261528,2269712,2364040,2365056,2366976,2380296,2382336,2408968,2411008,2429064,2430080,2445320,2491016,2492032,2523656,2556040,2557056,2664464,2672656,2760848,2761856,2793488,2819200,3415040,3430400,3459072,3478528,3493888,3605504,3681280,3713024,3721216,3810304,3842048,3867648,1056000,2108928,3571712,3751936]
private def cols_156 : List ℕ := [20644531744715267495234333701180489727,9828314852285972709107648430079,312054428873692463296682218515585830128019570751,2617755504190510783814282641896913681622164160026537167,140989752717094337556709165978416443993184090643620692949,8317862177015617645236026303890506447075187,625216800784804783099498216531847275643356159018,274963825509971484013310857738105816163805522829538150540,1606938044259013089551406147194640338512953551243989417791792,3213877453396090883947523208634303930537751641423123151741632,5866592587015540171659045147575350649350506331117367902568448,4999337619041241184503712471765090411673010192535337941336832,1617530826853393588812496733233764435863756835886711183506432,3891980845551985954654547290539066520177653430322288903847936,12964581374922627233895415991433786414262492796408765674946560,6981823659197157473157573932389971711598930577968708844519424,13681144156808392004254389028091981289930385672043127633870848,7846750906765313752476395499974401804611536072608950310141952,6452474394914137433604825704920714512198865444005774031323136,14437720180266394689333903359184072270476879470969368677974016,22496740300768132940857033877928744044722340158823921585487872,24104070663884123382310765933658337195416686765232064563249152]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_156 : coverOK 22 a156 rows_156 cols_156 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_156 : (graph 22 a156)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a156 rows_156 cols_156 (adj_iff oka156) pass_156

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_156 : fastScore 22 a156 = 145020080 := by decide +kernel

private def rows_157 : List ℕ := [407,619,851,867,915,931,1175,1611,1619,1683,2155,2403,2439,2467,3147,3207,6533,6561,8598,9106,9366,9874,17002,17234,17250,25362,33941,35973,39045,42132,67690,67938,82026,82274,131477,131921,131937,131985,132001,135557,135585,139668,140176,143748,148304,148320,156432,163989,168069,172180,176260,209156,213344,217376,225536,241668,262761,263753,263761,263825,272016,279144,296081,304272,393809,393825,393873,393889,397473,402064,410192,410208,418320,426129,430209,434320,438400,526441,527433,530473,558101,560133,560137,563205,563209,591976,596008,606312,610344,628740,628744,688149,692229,737376,741408,757764,786537,787529,787537,790569,802920,806952,820233,820241,823305,917585,917601,921633,933968,933984,938016,950289,954369,1050186,1050194,1051722,1057814,1058322,1065546,1065554,1073682,1090580,1116234,1130570,1312328,1312336,1320464,1327688,1327696,1335824,1352720,1576008,1606676,1608708,1608712,1640520,1654856,1673220,1673224,1836104,1836112,1851464,1851472,1868808,1868816,2098082,2099590,2099618,2100358,2103684,2103712,2105734,2106242,2106502,2107010,2109828,2114090,2114338,2122498,2133124,2136196,2139268,2142340,2164778,2164998,2165026,2168872,2169092,2169120,2171142,2175236,2179114,2179362,2183208,2183456,2187522,2191616,2201604,2201608,2207748,3147274,3148806,3148810,3154950,3155458,3162634,3170818,3181572,3181576,3187716,3213318,3213322,3219462,3227658,3235842,3246084,3246088,3252228,421888]
private def cols_157 : List ℕ := [8109089127701127170472597841510399,48842223083704279048274092332972078147476884943233953366015,259927528962321567674999228626496392571782943974003465097281,116575801493108759185969446949889040204039968754918783730818,29277687098667334097593534631976171797742421,45423746570056606935528846799432814294423597194816554,10587456247584601299834982370327373295930766,11052561530824556257669083618773710738784362934897,176479850462589482932369703085764724901678213917259837,173171996785841964013664775673988978138007952304900670398,1420623370071079405733092102782107933150408058431471666112,155956516636377713832818054060925000751116578456278386605056,401735985855867100836014618328393535846467772546137207275520,634907684771891069116603187048562840954031137180051314573312,439544429618417449198753735191478161789602692634038740451328,352892154130829513137893056305437453731549066547577854361600,400166768114749752138100805955109436350785000313796142563328,401734511064747568885490533429396300926435711001171905740800,401734511064747612792783634364404398640993281786283307302912,44598768148510472492282269078046432877871104,401732978569206747598122551414916066323148417942306378743808,401734511064747524284000126024044367559114203148975196864512]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_157 : coverOK 22 a157 rows_157 cols_157 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_157 : (graph 22 a157)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a157 rows_157 cols_157 (adj_iff oka157) pass_157

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_157 : fastScore 22 a157 = 145837512 := by decide +kernel

private def rows_158 : List ℕ := [187,667,715,839,1195,1227,1351,2227,2355,2707,2823,2835,3235,3335,3363,4281,4761,4809,9385,9417,12457,12489,17222,35122,35590,35602,49926,49938,65722,66202,66730,67762,68242,68770,69816,70296,74920,77992,82458,86552,100402,100882,115218,119312,132421,135225,140329,140357,140361,143401,143433,159816,262981,264849,264965,264977,266897,266945,274625,279364,297732,297744,312068,312080,315920,393541,401477,405569,409924,417860,421952,442628,442640,446480,525002,525514,529096,533704,536776,541254,541258,545352,553032,559622,573958,590474,590986,592514,593026,594568,599176,602248,606730,610824,618504,625154,639490,643584,791232,798912,803396,807488,811076,815168,821764,836100,840192,1050801,1050929,1051809,1051909,1051937,1052849,1057953,1061025,1083696,1116336,1117344,1118384,1123488,1126560,1148976,1151024,1179953,1180933,1180961,1183793,1188869,1188897,1191969,1212720,1216560,1312913,1313029,1313041,1314961,1323137,1345796,1345808,1442053,1442065,1445905,1449989,1454081,1474820,1474832,1478672,2098502,2100486,2100514,2113862,2132230,2132258,2146566,2163754,2165794,2171944,2197538,2229572,2237480,2237508,2237512,2244932,2252868,2252872,2277636,2622534,2622538,2624518,2630724,2630728,2637894,2637898,2646084,2646088,2656262,2670598,2688010,2690050,2696200,2703370,2711560,2721794,2736130,3149060,3149088,3180804,3180832,3214368,3220512,3246112,3278084,3278112,3286020,3286048,3309828,3309856,151576,789120]
private def cols_158 : List ℕ := [21773977502089159712217097643348286936973311,20650433808683876911006837514811785541403368714777165823,66032327784181716623644728913452740133512372457190136489032,200872842471064802137986917910020999003677826813907466944567,200867255532373922852021584285392925655552916773194445196163,134810567739970223976852237513387487667257361818784502174097,47468478659933382900291862300180487907781811309772908,401734511064747569021606082391237914790540602406505816232631,160433893235170334263892464237957634777102704770930631011656,401734511064747568885490523231680381894220287573998941965838,48330123215605908878331428472341429698070070879792227184752,404070465657780465307128218070761209070799992838184752938880,200867255532373887717855132408767659366144540844388179476480,38451117571108994077974316027917122318862567520216591106048,200884253749327855612667026845963443053895733715616162381824,152532489891891484226138117843565065050344755607055097659392,2770560376285458266064577750696770582174610491623017021440,398595960290225135597914874246843620728200938584927293669376,401734511064747747286007593621483131698928703382764753256448,401759030899865318318046470034948503093970432473772893143040,200842735603720108626973116072936775824870292192208204333056,200867255532373606036783673297660193029529193035957056569344]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_158 : coverOK 22 a158 rows_158 cols_158 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_158 : (graph 22 a158)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a158 rows_158 cols_158 (adj_iff oka158) pass_158

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_158 : fastScore 22 a158 = 146693824 := by decide +kernel

private def rows_159 : List ℕ := [19978,21042,22034,23074,24066,25138,27146,27170,33221,36977,37189,37217,41073,41169,41313,41409,69746,69958,69986,70726,70738,71942,71970,72710,86066,87058,88098,89090,102512,102724,102752,139657,139825,139913,139921,141577,141601,141833,141857,156208,158216,158240,172081,172177,172321,172417,263309,263365,263377,263817,263825,267333,267345,267793,284176,295109,295121,299077,299089,332868,332880,349200,364612,364624,393865,393873,426129,525454,525510,525522,525962,525970,532690,533130,533138,542218,542226,549386,549394,565456,590918,590930,607250,664200,664208,680456,680464,696464,787596,787652,787664,788104,788112,804360,804368,819396,819408,853060,853072,869392,884804,884816,918152,918160,934408,934416,950416,1050893,1051661,1052169,1054981,1055009,1055265,1055749,1056257,1068552,1071648,1072640,1085701,1085729,1120516,1120544,1121284,1136672,1137664,1151236,1151264,1181961,1181985,1182217,1182241,1198600,1198624,1212705,1311757,1312265,1315845,1316353,1328648,1332736,1347589,1381380,1397760,1413124,1442313,1458696,2097550,2097606,2099470,2105698,2105738,2105794,2107658,2107682,2123786,2123810,2130372,2138464,2138560,2163014,2163042,2164998,2165026,2181154,2195780,2195808,2236808,2238728,2238752,2254856,2254880,2269472,2269568,2621582,2621638,2629770,2629826,2646026,2654404,2662592,2687046,2719812,2760840,2777096,2793600,3148044,3213572,3213600,3229728,3244292,3244320,3279112,3279136,3295240,3295264,3309856,397,3086,4657,8306,1474561,2703362]
private def cols_159 : List ℕ := [2109106183089924760683480283671153428060177042515559180205824,4218214269849398672671948116946801908028542022139413358641407,302237657142908954277582201302935045096450518905399913612544,317061319894802789210364369062806091991620149059658067214401,1205203533194242706656471569391299138088419684539206552597030,1288963614405694242070395965510477251724966603157751244085930,803474888786974999541172266844677924539349115302244780080896,100465612718289134546776702573786770941913431126203151982848,162763296120278611763667294921806346416901181947084028693760,401734511064747637061063053150553603343578141231284584710399,200867255532373794177570038797128247422148720679666826346517,248681119234019675105737899449113763438041907648488687010009,401734511064747590750844390304123945252571611914402558578206,803513045365533381584696861155591478396715502433802584649952,3251943471571658925720039908394058811795169003330850621751551,1659537514634502520229651000119805799709282612073752258739968,3216921157250486445729315416205878943967735662530015627509760,1704276042911713447418873307325729952225991154640337107943424,1606938044258990364723164815142974074347771225429335911432192,3213925116402666846512634946024867142155557079635084487688192,1707322632167869548522848049967849744599624608444175525871616,3314309716284167354102316021331155301559170584083564198887424]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_159 : coverOK 22 a159 rows_159 cols_159 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_159 : (graph 22 a159)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a159 rows_159 cols_159 (adj_iff oka159) pass_159

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_159 : fastScore 22 a159 = 147431872 := by decide +kernel

private def rows_160 : List ℕ := [219,459,483,723,739,1115,1355,1619,2203,2343,2443,2467,2599,2707,2723,3099,3335,3339,3591,3603,4577,4833,9306,9546,16602,17106,17122,21216,24666,33226,33250,37344,41290,49354,49378,53472,57418,68633,69125,69137,133669,133777,133793,135717,135841,152224,184480,199173,199185,201221,262361,262601,262865,263257,263497,263761,266689,266945,271448,271688,278744,279248,283328,286808,295368,299456,303432,307520,311496,315584,319560,323648,328729,329233,336920,352280,393873,397953,410256,414336,446592,459281,463361,475664,479744,526629,526729,526753,527621,527625,528677,528801,561444,561568,569604,592901,592905,657445,657569,659493,659617,692260,692384,722949,724997,786825,787721,790913,795912,819592,823680,827656,831744,853001,861192,921729,954496,987137,1050918,1051674,1051910,1051914,1057818,1058054,1058058,1073178,1081638,1089798,1089802,1105930,1117208,1123352,1138712,1575204,1576196,1576200,1582340,1582344,1605924,1614084,1614088,1641476,1641480,1647620,1647624,1706020,1736740,1771524,2098770,2099750,2100742,2100754,2106450,2114130,2114146,2118240,2121810,2146402,2150496,2154562,2158656,2166276,2166288,2230820,2232868,2249248,2265124,2281504,2296324,2296336,2298372,2310672,2314752,3147814,3148806,3148818,3154950,3154962,3170322,3178534,3186694,3194914,3203074,3214340,3214352,3220484,3220496,3235856,3278884,3309604,3325984,3344388,3344400,3358736,356352,602116,864256,2142212,2174980,2191360]
private def cols_160 : List ℕ := [218393346015007487426778003417333759,12247992755611587379367994804494388586191416234479714303,657197820189334331342673758708622384148483958868647120015872,29498130019046422483804954011535610088686947,19150690602375504199360359260323204277496205877289608061353,2750075583775075420134784588859485119204436558125850450452,2917651095814158486853401097769495789657606062335,126771727802331531427925252201540895,2777335840023923116387994521608046546980422,11689175373422200720895964562062100579067745616556184,184258652325696620155325232689222755051249182165852717280,9844836305771868336902314698291748475472408259227255045888,1581829645152964877553089093035113730749826253678471608795136,1582181249265390310973245953149296583777195683763950519844864,842906654718241045157489110567854275013104124340970425679872,203232662683049005476551125353471129415533166399193146720256,1403312308360304115065589721624824579062634935627304998535168,24716100044014767634145973670591318406209449451311664726016,125542034707733615276716120730587494029338220535384941527040,150650441649280695133093419212483135270462903886735820718080,25108394968925666852509295951215834395143061178475771592704,1431179195668162857342636812001377678299844678964015773253632]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_160 : coverOK 22 a160 rows_160 cols_160 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_160 : (graph 22 a160)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a160 rows_160 cols_160 (adj_iff oka160) pass_160

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_160 : fastScore 22 a160 = 148864272 := by decide +kernel

private def rows_161 : List ℕ := [619,667,683,1131,1303,2659,2723,2883,3171,3335,3395,7265,7429,7489,8810,8858,8874,25234,33897,34069,37985,38149,38209,72709,72737,99349,99353,99369,103429,103457,131737,137477,139928,153860,156304,164117,168197,196757,196761,198789,202757,204952,213140,215172,219140,221328,229397,229401,233477,237592,262761,262825,264801,264865,265025,268385,268609,270952,271016,295017,299105,299329,303208,327849,329889,333857,336040,360489,364577,368680,393865,395905,396033,399617,402056,412288,412416,416000,418432,430337,458889,460929,464897,467080,477312,481280,483456,491529,495617,499720,525418,532586,532634,532650,540822,549010,558184,562272,565352,598168,598184,606356,614544,623636,623640,623656,627716,627744,630808,630824,1049878,1057306,1057354,1065238,1065746,1073682,1082644,1086724,1086784,1188376,1196308,1196816,1200388,1204752,1212692,1216772,1220632,1573910,1573914,1573962,1581082,1581130,1589270,1597458,1606676,1606680,1606728,1610756,1610816,1613848,1613896,2099810,2099874,2100034,2100322,2100486,2100546,2104416,2104580,2104640,2105954,2106018,2115718,2115846,2116226,2116354,2119940,2122370,2361952,2362016,2362176,2365536,2365760,2368096,2368160,2378368,2378496,2382080,2384512,2622562,2626656,2629730,2629794,2637958,2646146,3146562,3147014,3147074,3151108,3151168,3154498,3162374,3162882,3166468,3170818,3671046,3671106,3675140,3675200,3678274,3686406,3690500,3694594,151,787,1051,2183,131857,610308]
private def cols_161 : List ℕ := [389180307593974207357818944238875791111024755166184679948287,197126814796411631220723532519440781913027885080316167309311,519691183722781840358104675666434792929621778373060711682576,50216813883093448337239586180254972859214268582562380496911,288746679827787315917005706388714010689708852368290932752402,11263432234312500419824180279724289887630432780241261,1277579746052193373781683739055979882811576430079396572585,112987873586376540597044812571207845251426121945591910203462,225998602304613315476853306904127527614536230172333447853712,226007893323102083575049788095800705790124436632972529221863,50953850702146555097029210104453090906318680723665989680920,100433628105068299846804477233831081256883224520266784718816,405474951248627476362500603521414341893359111717358482241536,7087825210621051766649299978816557925096062552726275604480,412765450587644928285972890120235732899280233121164552175616,2765964534694652588281288303445660258795520,401734511064747568885490524382732276696428376017663753715712,200867255532373784442914738112109140027929304508491169267712,747923462904089568390736951082597119563298471149568,414239721820410038502722174335835537819205460234154996137984,12554155580287712256237903666324412443300599751751606730752,12554203470773358740078429030087440140239926807882880778240]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_161 : coverOK 22 a161 rows_161 cols_161 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_161 : (graph 22 a161)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a161 rows_161 cols_161 (adj_iff oka161) pass_161

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_161 : fastScore 22 a161 = 150202840 := by decide +kernel

private def rows_162 : List ℕ := [363,459,619,715,723,1379,1619,1635,2199,2347,2439,2443,2603,2699,2707,3095,3335,3363,3603,3619,4457,4713,5473,5729,8906,8914,17762,21856,33130,33226,37224,41162,49506,53600,68629,69137,69153,71201,133269,133769,133777,198677,199185,262601,262857,262865,266569,266825,271048,271056,275016,295368,299336,303304,307272,315712,323648,352276,393365,393865,393873,397833,401556,402056,402064,406024,434308,434312,438280,458773,459281,463361,466964,467472,471552,526633,526725,526729,527621,527649,528681,529697,546080,561448,577824,592901,592929,594977,611360,657541,657545,722949,786821,786825,790793,819588,819592,823560,835844,839936,917637,917641,921609,950404,950408,954376,983045,987137,1050774,1051014,1051670,1051910,1051938,1056918,1066006,1066246,1066274,1073174,1081734,1089670,1097990,1098018,1105926,1117204,1131540,1138708,1181844,1187988,1220740,1247252,1253396,1575300,1576196,1576224,1590532,1590560,1606020,1622276,1622304,1641476,1641504,1655812,1655840,1706116,1736836,1771524,2097770,2098770,2098786,2099754,2100754,2100770,2101864,2102880,2105930,2105938,2110024,2114642,2114658,2118752,2121810,2130026,2134120,2138186,2142280,2146402,2150496,2154562,2158656,2166288,2166304,2168352,2184224,2241032,2273288,2296336,2302480,2306560,3148818,3148834,3163154,3163170,3170322,3194914,3203074,3214352,3214368,3228688,3228704,3235856,3344400,3350544,286800,319492,356352,868356,872448,2191360,2230792,3317760]
private def cols_162 : List ℕ := [252301740158099475058608960438271,48656983961462745886914416038700919427684287644236251135,62771017353866889469458744422704745478144260622064916989184,401734547026577548682702176206323412225270410523103414204943,12022955063415375980728279608464276523358157395630804484432,506500402490354369677976952902467630095654202212613755557,6277102483670434507352818561418030623073241788287294636287,33541548845118682446568202532832116100590874,694180481563570503884747544176671302290979,401734863508973013009076622482578324320794524056174770024668,741355943521507846908468340744536222950575317558592766176,403452105577530234052103767880751896759742900721556216872704,326409527197130085096724088825397512572758428835670536486912,1052230152163701853625415036399544254506902638237647179350016,396878039386315384040420916594841121415687825768593735286784,816060030183857964610408909487749444192650605029904900685824,382854512459012012322118705488667984061003547502311886553088,1209911730647046598742051678509521844022204166914408970190848,194590153796987103678909472443951260835221535894602562666496,150650441649280427532317481668627606042270419321327565406208,809745740740996691265583039805006192584354311461369909608448,1412347890462003082660071826099232377480156884410961741479936]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_162 : coverOK 22 a162 rows_162 cols_162 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_162 : (graph 22 a162)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a162 rows_162 cols_162 (adj_iff oka162) pass_162

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_162 : fastScore 22 a162 = 152137416 := by decide +kernel

private def rows_163 : List ℕ := [411,459,483,795,1179,1227,1563,2451,2467,2599,2835,2851,3219,3591,3603,4505,4553,4577,12513,34330,36358,36370,50694,50698,65946,65994,66714,66762,67986,68754,70040,70088,83018,99354,101394,115722,131865,135449,135497,135521,139365,143457,155748,159840,264593,264609,264741,264977,264993,266641,266657,272421,272545,274593,393765,394001,394017,397585,397601,401445,405537,524770,526754,528864,536800,540774,541766,548964,549956,553056,560134,568324,574470,582660,590274,591042,592258,593026,594368,599232,601216,602304,607298,615488,618560,625666,633856,640002,648192,788896,790944,796708,796832,798880,829444,1049753,1049801,1050137,1052825,1052873,1057861,1057985,1061057,1074244,1082904,1099268,1099272,1106948,1115288,1115336,1118360,1118408,1123520,1126592,1131592,1134664,1139776,1142848,1147928,1164296,1172480,1180185,1183769,1183817,1187909,1192001,1200200,1204292,1208384,1212952,1229316,1229320,1236996,1314961,1323137,1442309,1442321,1445905,1449989,1454081,1475076,1475088,1482756,2097946,2099750,2099986,2100002,2114086,2130458,2132486,2132498,2146822,2146826,2162970,2165010,2167064,2195482,2197522,2211850,2229016,2232600,2245156,2261528,2277892,2277896,2361892,2362128,2362144,2394628,2394640,2490916,2491152,2491168,2494736,2494752,2523652,2523664,2623526,2623778,2637862,2656262,2670598,2689282,2721794,2736130,2885668,2885920,2887968,2918404,103,1095,11269,11393,1050117,2183176,2248712,2248736,2641952,2691328,2707456]
private def cols_163 : List ℕ := [24323769224623389342853635327463878382242076860664735334399,2402761446820173235924854822789896061939813810962397954047,18493631323936314838750898400249489868669231806181893218816,75325220856582340494592198623716410920046279530358101344379,111596967072794197450970060602816686713096550367155417,302430172615130992837650905978754985719337967286756430973700,2353913150770005287108682323193946482752612416973250691110,6277101735386680796502917100978840192160818121553182429623,402035308494853436028446034781371516285863394203440173518223,12554359112670889411506215259618886935009633004336025464392,23539131507700052864386646816269258907771747352820569370736,9975589611341340164137166914995840402162204254927204679552,1582025832666045799772530441985164649827701419276344544952320,9415652603080027794085825012891569842213075152771590914048,1180123477458575162427187772679960321904705239737009593909248,433841073527783942132169227667706839249434428298430513152,1230354850011653007436975222576989837466254794948800921206784,150650631760682582634947928218115099747825240243758667137024,735789374790193633013971507773162598134834682489080905728,1406855234881597217958589009683079455801547287973899020533760,12554203470773372678044178111687289518806715044312050040832,1582614275034366876431725809060921324391947230111313948573696]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_163 : coverOK 22 a163 rows_163 cols_163 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_163 : (graph 22 a163)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a163 rows_163 cols_163 (adj_iff oka163) pass_163

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_163 : fastScore 22 a163 = 153381904 := by decide +kernel

private def rows_164 : List ℕ := [411,427,483,667,1307,1323,1563,2451,2499,2631,2707,2755,3347,3591,3603,5401,5417,8617,8673,12585,35398,35474,35522,49734,49858,65945,66201,67985,68033,68241,68289,69913,74121,74177,78089,101008,101056,115392,123072,131482,131498,132378,132394,133522,134418,136472,136488,139688,143656,147626,155816,159784,166034,197016,199056,200984,205192,209160,221320,225288,231568,254080,263705,267289,267301,267305,270437,274469,274473,286820,290852,290856,311876,319556,328217,331801,339977,356360,377408,385088,525850,527878,527890,559622,559634,573958,656410,656426,658450,660504,660520,671786,675880,690194,787992,791576,791588,791592,806948,806952,836100,1051205,1051921,1052165,1052177,1053969,1083972,1116433,1116481,1116689,1116737,1118481,1122625,1126657,1149456,1149504,1311301,1312261,1312273,1315845,1315857,1318981,1323013,1344068,1351748,1376785,1376833,1380369,1384513,1388545,1409552,1409600,1417280,1576452,1576464,1608196,1608208,1836548,1836560,1840132,1840144,1868292,1868304,2097634,2099650,2105824,2113638,2113762,2121828,2121952,2125860,2132038,2132162,2146374,2146498,2154564,2154688,2228642,2229538,2230658,2231554,2233632,2236832,2240800,2244770,2252960,2256928,2263170,2277506,2285696,2622502,2624518,2626596,2637862,2641956,2656262,2670598,2753570,2755586,2757664,2768930,2773024,2787330,2801666,3180612,3186756,3673092,3675140,3704836,103,1063,17034,82568,344584,541194,803336,3148096,3149056,3151104,3154240,3158020,3158272]
private def cols_164 : List ℕ := [2353913150770005287767586638260548878759453131940666802175,30621528809064638052748927283928258842150867199379442270207,1610052265263456514690301265561356642420486390193786002088448,97295076898493551839454736060580050355642856035403342512251,7427897867407185532840313310098487953642713,2359512032558356774003499431316404887649107126199899848742,904760847398748177068262230123014244826385369914299183794948,9415653989617870747384901627897576884819982901231250443663,4720380505033985350949749943641281893971109569714219396338103,97295076898493560892465711243225211098744836265206694833736,604466632589206151188026327890842502253247706075611976036464,301822365979254348645479283249405016624147807165871339634560,5222748664549507477046016743170307577199067527877701612961792,5624332195670044246055441627789137920935356074377194719019008,97312067334574095645944344051930182068404366026865480040448,484413572055885817099422893406973766995652045657632407552,18831305206160042302353951629718373689271781404162461270016,24329863106234907804664134873548925054946667382473490432,62771017353866818625394874301103531277969923360836856840192,76036297259024276108946721384893311681515336233315083485184,6328078667058043701970594077981570570353651860145537202257920,6328103186986697533891582613005917134965327946126124040323072]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_164 : coverOK 22 a164 rows_164 cols_164 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_164 : (graph 22 a164)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a164 rows_164 cols_164 (adj_iff oka164) pass_164

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_164 : fastScore 22 a164 = 153485296 := by decide +kernel

private def rows_165 : List ℕ := [627,691,839,851,915,1607,1635,1699,2163,2227,2387,2443,2451,3171,3211,3235,6321,6537,6545,17010,17222,17234,25350,35977,36001,39049,39073,67922,73998,82246,82258,90374,131909,131921,131985,135561,135569,143752,148292,148304,156420,168073,176264,205068,209160,213316,213328,217360,221444,225536,237580,241672,262769,262833,263749,263777,263841,266417,279152,296097,299169,393797,393809,393873,397457,410180,410192,418308,430209,438400,526449,527457,530481,558093,560137,560161,563209,563233,628744,688141,692233,737348,737360,741392,753676,757768,786545,787525,787553,790577,802928,806960,820229,820257,823329,917573,917585,921617,933956,933968,938000,950277,954369,1050182,1050210,1051746,1057806,1058310,1065542,1065570,1073670,1090572,1122318,1130566,1138694,1155084,1312324,1312352,1320452,1327684,1327712,1335812,1352708,1576032,1606668,1608712,1608736,1654852,1671180,1673224,1836100,1836128,1851460,1851488,1868804,1868832,2097842,2098066,2098850,2099378,2099594,2099602,2100362,2100386,2103472,2103688,2103696,2105738,2106242,2106506,2107010,2109832,2114098,2114322,2122498,2133128,2133152,2136200,2136224,2139272,2142344,2165002,2165010,2169096,2169104,2171146,2175240,2179346,2183440,2187522,2191616,2201608,2207752,3147298,3148810,3148834,3154954,3155458,3162658,3170818,3181576,3181600,3187720,3213322,3219466,3235842,3246088,3252232,271,1039,131341,140160,272000,304256,402048,421888,434180,591952,595984,1116226,1640512,2117680]
private def cols_165 : List ℕ := [2746232009231672834178157880572381231872244155782462439423,804733319969028854413174697167887218699249402552302052114431,103179859775418565084675336388991251170951260193229387071524,3085042386786807921166282742084264883213270250385739761664,3816477855705565808115711507504072451385057285575409121695515,3213879596496517027300917904646176045030176552166950756262851,2611274321920859197776288371579524351158312746890451781952877,47078263018283145980922173702034989133346814907182540642962,5100148150271809917624557014709490538547064584991959030812,34525412450888162473407498454265922762065151025057455669503,19627041544003166678748570782536045432713135770842146332896,3013123845024585845370093264761269597330021529800304323198720,3665827424446634441061775537852531485652832982361235524091904,198005615826422646989231170772602371902069137453174772203520,3264143094436160461681959486282154128618615294819284423278592,113292806831935956807929561379051998263488105928559163342848,3013388903849439916819337759459268174253194506216055574102016,180466674892367071960278945927322076951479257881773969768448,194590153796987103764671179340871821893438560812555862802432,2209539810856111628957299529087033750588315029088646782255104,2410799373274325667933038455347727275167318455158627899539456,3214268407376442218544551635589515437548788485278332010627072]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_165 : coverOK 22 a165 rows_165 cols_165 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_165 : (graph 22 a165)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a165 rows_165 cols_165 (adj_iff oka165) pass_165

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_165 : fastScore 22 a165 = 157541224 := by decide +kernel

private def rows_166 : List ℕ := [723,867,963,1563,1683,1923,2095,2259,2343,2403,2499,3087,3099,3219,3335,3459,4817,4961,5057,10533,10593,10689,12641,12737,49198,49706,66258,67098,67218,70352,83466,98842,98898,102992,115210,132633,135969,139557,143649,152352,155940,160032,180268,180776,184864,188452,192544,198168,214536,229912,234000,246280,250368,264237,264401,266449,272421,272481,272577,274529,274625,307296,331984,364624,393261,401445,405537,426028,434212,438304,491544,495632,527373,527385,527505,527621,527745,534789,534913,536961,656397,656409,656645,663813,667905,672780,673028,680196,684288,721944,738312,788493,788505,788625,790673,796677,796801,798849,856208,917517,917529,921617,925701,929793,983064,987152,1050834,1051662,1051674,1051794,1065998,1097742,1114322,1115162,1115282,1131530,1146906,1146962,1163274,1312976,1321152,1376464,1409048,1409104,1575948,1575960,1576080,1590284,1639448,1639568,1655816,1837068,1837080,1837200,1845252,1845376,1900568,1900688,2098018,2098114,2099074,2099494,2099554,2099650,2100486,2100610,2102112,2102208,2107684,2107744,2107840,2109792,2109888,2113830,2114338,2114822,2115330,2118432,2122020,2126112,2130530,2134624,2142304,2146342,2146850,2150944,2154532,2158624,2163394,2164354,2167488,2180610,2196034,2200128,2212354,2216448,3147970,3148806,3148930,3156160,3163142,3194886,3203076,3211458,3212418,3228674,3244098,3260418,555,131625,132865,135697,149248,741376,1343500,1351684,1351744,1597444,3155972,3186752]
private def cols_166 : List ℕ := [5884782876925013216096052604220247019647285772313593643007,777679789869177249207199261770396708840037536763532607487,677937906558141157082200303313305600650984876234820880451904,26285363516931725795782575531301804967066506543548923385928,3138550867693340660756319609401563796475177195624011477145,1176956949385010885253266437554833980409176642964634075970,904013871443261827557204883807636610433558325755638466414215,38027664626041680699087526471937649084680571538075133109,7846377170694852243676495970172857886185653634593844021030,12161980093972300013319619284423387884418232548535461937215,7922047878144879861520659827005370251297507403158094149688,401735947779319714839686009362580206610419410903210053402560,15692815941682985025577908347713046857097622767198162845696,1556728126893392234310947553555082210110827017540412196257792,219954562686644751231212713138877418048264121213038331166720,979531395004757160282410176177453480724574243046847420563456,12934357771734987189625052284229819532769094241335960928256,24323769224623387959863684095427995152745874234220241485824,175758848590827061733149591756549967264935031016013411909632,213421459003147146318844716549298724489893537421862696386560,1582221860394933916264754167736504567286364909363362206318592,1205595852052704373855762162367781444456163044542242980102144]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_166 : coverOK 22 a166 rows_166 cols_166 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_166 : (graph 22 a166)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a166 rows_166 cols_166 (adj_iff oka166) pass_166

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_166 : fastScore 22 a166 = 158622224 := by decide +kernel

private def rows_167 : List ℕ := [235,459,467,723,739,1131,1355,1635,2219,2327,2443,2451,2583,2707,2723,3115,3335,3339,3591,3619,8426,8914,8930,16842,16850,24778,24786,33898,34122,41066,49482,57418,68117,68241,68257,70165,134185,134661,134689,136709,199173,199201,201221,262377,262601,262609,262865,262881,266577,266833,270568,271056,271072,275024,278984,278992,282960,286920,286928,290896,303208,311624,315712,319560,323648,328337,328353,332305,336528,336544,340496,352400,356368,434216,459297,463361,467488,471552,526613,526729,526737,527621,527625,528661,529669,545044,562436,577796,591893,592017,593941,610324,658437,658441,660485,693252,722949,724997,786825,786833,790801,803208,803216,807184,835848,839936,852113,856081,868496,872464,987137,1050794,1051018,1051690,1051910,1051914,1056938,1065354,1073290,1082410,1082630,1082634,1089578,1097990,1097994,1105930,1182760,1213480,1220648,1575304,1576196,1576200,1589640,1606916,1606920,1622276,1622280,1707012,1707016,1737732,1737736,1771524,2098786,2099734,2100742,2100770,2105938,2105954,2110032,2121810,2125904,2131042,2138210,2154562,2158656,2165268,2167316,2175504,2183188,2191376,2231812,2231840,2233860,2266116,2296324,2296352,2298372,2302496,2306560,3148806,3148834,3179526,3179554,3186722,3194886,3203074,3279876,3279904,3310596,3310624,3317792,3344388,3344416,3350560,5441,5697,16662,38208,393257,438272,917513,950280,954368,1116320,1122464,1138816,1640576,1654788,1654912,2102848,2113558,2135104,2150404,2273280,3227652,3235840]
private def cols_167 : List ℕ := [2035154078269900403899886396011680667804998404668618964991,1607036219006309204561894561098474414536113504471755601739775,33946667836404832338300752539242333421300743969700928075141632,5100145160001679981268574835894351955338290854342576735587,1607036123975024120176876968804568582377090699110026900945420,38075829214807903332431618156648944517731138285004662555057,4017614829862713673592348396156042045113940137434850622701823,590047563126347991806689878125996433570238123940032451472671,318759072500105056118666201383742419660468941474731593286,803518062722258581323718869492545382113145794197111995920536,4017616277823495675949265283947340132814983692521740442763488,112997315872568213174388988268800252307773295684386806562560,23307933100909474729058393341423698554796561324683950710325248,64353645481786322179500088864695621496711072567568528449732608,85820633077758175819318738226066879935849100572250979791011840,22507531844041845346556492547246662739435740709153975723622400,77923962398754147769316392228520977501132393285145716680818688,12867690663578743790496957281304226941647593030263507764903936,12161884612311693979931844603296370600786525483384256331776,714020322400234942460826784384834392253828110116601636847616,77923965462270620023740987636168626016207357235235484130607104,102040590330374536345561140297583603879722898436871209602777088]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_167 : coverOK 22 a167 rows_167 cols_167 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_167 : (graph 22 a167)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a167 rows_167 cols_167 (adj_iff oka167) pass_167

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_167 : fastScore 22 a167 = 158986776 := by decide +kernel

private def rows_168 : List ℕ := [8601,8602,10545,10546,10641,10642,10789,10790,10801,10802,10897,10898,11301,11302,11553,11554,12489,12490,12681,12682,12869,12870,12993,12994,13381,13382,13385,13386,13577,13578,14721,14722,14853,14854,14977,14978,15365,15366,15617,15618,16793,20681,20873,21185,33178,35122,35218,36130,49560,68134,68146,68242,100402,100498,136261,136265,136457,151625,151817,264497,264593,264741,264753,264849,268673,268805,268929,278929,279185,283009,283265,297264,297360,311696,330276,330288,330384,344720,362544,362640,376976,413953,528586,528778,529478,529482,529674,530818,531462,531714,544968,545160,557450,558346,559490,560386,573832,624770,660548,660552,660744,675912,676104,689416,704776,792960,807296,821632,835968,886912,901248,938240,966912,1032192,1057317,1057329,1057349,1057829,1057861,1057865,1180709,1180741,1180745,1196105,1311269,1311281,1327633,1376804,1376816,1393168,1409072,1425424,1441829,1507364,1540128,1556480,2105894,2105906,2105926,2106406,2106438,2106442,2163238,2163250,2163270,2195506,2622534,2622538,2655242,2687046,2753604,2753608,2768968,2786312,2801672,2818116,2834496,2867200,3154468,3154480,3154500,3154980,3155012,3155016,3194904,3211812,3211824,3211844,3228176,3228224,3244080,3260432,3277860,3277892,3277896,3293256,3310600,3310624,3325960,3342372,3342404,3358784,3375136,3391488,66242,82624,132385,165152,393505,397317,426272,590018,591878,606400,792580,854020,921604,983044,1056793,1064985,1065537,1458177,2105370,2129946,2130978,2719746,3153944]
private def cols_168 : List ℕ := [6027292702261213952818126629290956869627079989008922588829013,96425722828071151835045793378185356833374338286082328418233002,383690160522238361307882524367727206648478986987387864756416,123332495447653208041256616438489772333017613368677064929902595,123332494901859032034619292635001352142576503632434443902259007,25713271636999087233952849455967689544956102068879935248856012,1622709040632899612639445594047173779584885192387884911624192,15766314124428264574790676771172319355786815309599579507763,2255833436154588399503495257801542071968844324265654009919,1607011605497319129942178174118353078548702407879854126010304,25711303276555256869184424138146375599078500436014683585048576,81602322560026849929865263353779828453300571366241171734524,126326672424656950372195264869726415009358593384649615933440,109673521520699104962014949845405759547769503841580924136325119,5636902158343601775266856784703864636004758787484135578402816,89990314978293156853017332530581036001948272551919980199804928,51695168661183717569441243631135298600305851734453250999451648,3518241956912326247200708162552219518317169543812702634246144,3593248424650413069835340746959888851827959408601804142804992,51820613376485108332052711535667135882501908587597773498482688,108870077018474879646867445029099222617125325043235802891419648,199260342008043448021337920897924836871053485229389733852872704]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_168 : coverOK 22 a168 rows_168 cols_168 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_168 : (graph 22 a168)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a168 rows_168 cols_168 (adj_iff oka168) pass_168

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_168 : fastScore 22 a168 = 160339080 := by decide +kernel

private def rows_169 : List ℕ := [371,483,627,715,739,1363,1611,1619,2191,2355,2439,2467,2611,2699,2723,3087,3335,3347,3595,3603,4465,4577,4721,4833,8906,8930,13024,17746,33138,33250,37232,37344,41186,45280,49490,53584,68621,69129,69137,133261,133769,133793,135841,144032,176288,198669,199177,262857,263753,266689,266945,271048,275136,299456,307392,315712,323648,328717,329225,345100,352268,393357,393865,397953,401548,402056,406144,434308,438400,458765,459273,463361,466956,467464,471552,526641,526725,526753,527621,527633,528689,528801,561456,561568,577808,592901,592913,657541,657569,659617,692384,722949,786821,787717,790913,804100,819588,823680,835844,839936,852997,869380,917637,921729,950404,954496,983045,987137,1050930,1051662,1051910,1051922,1065998,1066246,1066258,1073166,1081650,1097990,1098002,1105926,1117196,1131532,1138700,1247244,1253388,1575216,1576196,1576208,1590532,1590544,1605936,1622276,1622288,1641476,1641488,1655812,1655824,1771524,2097778,2098762,2098770,2099762,2100746,2100754,2101872,2105930,2105954,2110048,2114634,2114642,2121802,2130034,2134128,2138210,2142304,2146386,2150480,2154562,2158656,2166280,2166288,2241056,2273312,2296328,2302472,2306560,3147826,3148810,3148818,3163146,3163154,3170314,3178546,3186722,3194898,3203074,3214344,3214352,3228680,3228688,3235848,3317792,3344392,3350536,8334,33158,41094,70161,263489,279624,279872,286792,319492,356352,593937,610320,872448,1220612,1706016,1736708,1736736,2167312,2183184,2191360,2230816,3278880]
private def cols_169 : List ℕ := [25696885229239224376952763211163099695370656768029112664063,171735188257464429002818999064198265278600036900372742143,1010785018897832582761557690476846801739251060533177937396992,3968113824483333037864283109646774715110146117844708139336,9717150635514945263105213271482422051214391420091848885670565,79141701762807633146832562829060170451461877556072232980077079,5884782877655744173160311602022794251205157136085338292479,171639500576979552136134943364647384681036510399882620186,2010634149616046193013268656259361328928895404363079683619,28925080956178015497413850286956450610538773476634121445601500,2747671532077720152951740456677466697105537675250463899872,77534767053489995189608506858910482656823591947304742719323904,22685641831172717641417213968132669065976213845622601420898304,13078480985708135730598096144252085202062752147322920178286592,19458233500923421471099292525070340892425231354669744024190976,2617701698020485236120451405619877461453069363270414470479872,22685663190357332277086504445451019199851229148241835983896576,80146056412445325216788148826957365444338994681043553223704576,125149715849271947728976051949716451107089228658277785534464,2987900426044060043934242374202543636963931662669280964509696,54435050769108413333764970968246804169020791072187057178673152,99630183263986050937474934314977474774737027916348980077789184]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_169 : coverOK 22 a169 rows_169 cols_169 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_169 : (graph 22 a169)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a169 rows_169 cols_169 (adj_iff oka169) pass_169

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_169 : fastScore 22 a169 = 160604992 := by decide +kernel

private def rows_170 : List ℕ := [371,459,483,627,739,1355,1363,1619,2191,2355,2443,2467,2611,2695,2723,3087,3339,3347,3591,3603,4465,4577,4721,4833,16754,17738,17746,20848,25674,33226,33250,37344,41102,41162,49482,49506,53600,57418,68621,69125,69137,133681,133765,133793,135729,135841,199173,199185,201233,262601,263497,266689,266945,275136,279880,287816,295368,299456,303244,303304,307392,311624,315712,319560,323648,328717,329221,336908,337412,353288,393861,397953,402052,406144,434308,438400,459269,463361,467460,471552,526477,526641,526729,526753,528689,528801,545072,561568,577824,591885,657457,657541,657569,659505,659617,692384,722949,722961,725009,786573,786825,790913,819340,819592,823680,835848,839936,851981,917637,921729,950404,954496,983045,987137,1050930,1051662,1051914,1051922,1057806,1065266,1066250,1066258,1074186,1089550,1097994,1098018,1105930,1117196,1123340,1139720,1575216,1589552,1622280,1622304,1640460,1706032,1771524,1771536,2097778,2098770,2099762,2100742,2100754,2101872,2106886,2106946,2113650,2114642,2117744,2122818,2146402,2150496,2154562,2158656,2166276,2166288,2172420,2230832,2232880,2296324,2296336,2298384,2302468,2306560,3147826,3148806,3148818,3154950,3162162,3163154,3171330,3186694,3194914,3203074,3214340,3214352,3220484,3228688,3236864,3278896,3317764,3344388,3344400,3350532,8838,8898,263745,271936,356352,610320,868360,872448,1575176,1605644,1654792,1654800,1736708,1736736,2110016,2183184,2191360,2265120,2273280,3309600]
private def cols_170 : List ℕ := [98079714615416886934950927473578939016862616307263078399,73583707828557673001602506453119623324938650825903833087,113029331576464340503576271513778405265643081281564976652544,45508987581553435566347126301823495611979048303514240517410,854477610656206347988343706059661881670240217998708537168585,16270248470754438928491350593617957151761242338830014085093917,402077790065924331547075721562657499919138527684191042142463,73559785961562665201205565079571605071553502598951628054,6277101735386680784321456835605181582643437041739489283687,402102310017916661300239328100420330290391853964799750467736,294984018777559012614963174395509401964658169461922037984,6287134958262428645707763172036799634144086046188176932608,12458085350465248010697207924872259068539820225995617766211584,8437101058465151247645571934266556566047762374145470021763072,2491617665353844220802501358246720653291960558247095952211968,22810989259842847643175825012073079175381207104735003564572672,2491639267352963452458519444398199267136367803232749193527296,22798457256628509294326412844502111082107359551159634885607424,5394384303847928781421402304122698374460180183002466222080,400949873347824234137099084435934357991564748102899922370560,13250986283306552920830239882210412804462734798663182205321216,25309298717007750693659187544198704408085139453894811445100544]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_170 : coverOK 22 a170 rows_170 cols_170 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_170 : (graph 22 a170)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a170 rows_170 cols_170 (adj_iff oka170) pass_170

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_170 : fastScore 22 a170 = 161860904 := by decide +kernel

private def rows_171 : List ℕ := [1103,1167,1331,1351,1363,1415,1443,1587,1611,1619,1675,1699,2127,2191,2355,2375,2387,2439,2467,2611,2635,2643,2699,2723,6221,6285,6469,6533,9294,9358,9802,9866,18994,19082,19106,25226,34097,34117,34129,37189,67121,67145,67153,75336,99377,99409,133426,133510,133538,137604,149554,149666,263309,263817,263841,266381,271500,272008,274572,287368,290952,329225,329249,337416,352776,356360,361505,405636,422016,438276,526414,526662,526674,530508,530756,532558,536652,561476,569412,602184,618504,634944,657670,657682,661764,673810,692484,700420,1050929,1051041,1051185,1051273,1051297,1054857,1055105,1067568,1067656,1067680,1071240,1081649,1114673,1131056,1146929,1182000,1182112,1186176,1198128,1198240,1202304,1212720,1311369,1311393,1314953,1327752,1327776,1331336,1376777,1376801,1380361,1393160,1393184,1396744,1409057,1413121,1458336,1462400,1595400,1658888,1706256,1710336,1722384,1726464,1736976,1741056,2098482,2098502,2098514,2098738,2098770,2106438,2106946,2114098,2131248,2131268,2131280,2139204,2164272,2164304,2172480,2179632,2196528,2196560,2204736,2228530,2244658,2261296,2401284,2426400,2434560,2441760,2449920,2458656,2466816,2531332,2621766,2621778,2629702,2654532,2654544,2662468,2719824,2728000,2752774,2752786,2760710,2768914,2777090,2785540,2785552,2793476,69705,102465,139398,155778,295941,299013,372736,542730,548874,684032,1085697,1474592,1478656,1654800,1671184,1675264,2122242,2506784,2514944,2523168,2703376,2711552]
private def cols_171 : List ℕ := [1647432706430830522751764420915042597091080237809190043647,101040681739724128817105776050833381165646631128706802778111,80678573456192259610805454959654796933793383285652631595,590010783233367210726972248129898626378286314364337140995,1644601099575878009998012615193796159058056200014184531444372,1007474828533480868897759406435521807871214972768505207474372,4603449558457303120611650465590059056673813755719684889,18389946490390666364185435016415203476139305995703037026,1569868710032450852179188924869505639268935540827314700412,100433627768928550540145704019731980885184613874226477666176,24519938072972560375494488210608848789259666927655063551,196159429230833779059175154549042045599094634243457806336,58999545827795855172541280363053764405127401036582154665984,3717338543413833034877374184067270865635321218396460154880000,5537789250253667958243128969291628264785953784841764939497472,889955222236165577264475199501985629580230474758266361479168,4908796238774876055926364142721860782175728417991789400555520,1416290995514112336379170644607008470664917798055627326488576,1415658080853566174142152984352896858464401735770442414686208,4910068205549157033449933320431700143935906799197105296506880,98864352332340222052191754898460498230258251780872984330240,6327320081765315075813556025457414836078701931883235807068160]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_171 : coverOK 22 a171 rows_171 cols_171 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_171 : (graph 22 a171)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a171 rows_171 cols_171 (adj_iff oka171) pass_171

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_171 : fastScore 22 a171 = 161923056 := by decide +kernel

private def rows_172 : List ℕ := [63,111,159,207,363,663,1127,1223,1379,1671,2203,2251,2379,2707,5411,6675,9411,9539,9859,10435,10563,10883,13571,13827,14595,14851,16445,16493,16745,18761,32830,32926,33430,34438,49212,65646,65742,65898,66662,66758,66914,74946,75074,82028,82280,98350,98446,99366,99462,114732,131229,131277,131733,133273,133321,133777,141505,141953,147485,147533,149529,149577,163996,164500,180252,196812,213068,229516,245772,263269,263521,267553,268817,271681,272705,275713,275969,276737,276993,278581,278629,278881,280897,282673,282913,284689,284929,393749,395793,403521,403969,409621,409669,411665,411713,526490,526994,529698,530962,534146,535170,537858,538114,538882,539138,557114,557210,557714,558722,561202,561682,562210,562690,590122,591138,599170,599298,622634,622730,623650,623746,1115236,1115488,1123648,1130596,1130848,1147940,1163300,1261636,1294340,1311844,1312096,1316128,1320256,1324288,1324544,1327204,1327456,1331488,1458244,1578272,1586432,1586688,1610784,1611264,1639712,1647872,1672224,2230424,2230928,2239104,2246680,2261144,2261648,2277400,2326664,2342920,2365968,2373888,2374144,2381840,2382080,2492944,2501120,2508816,2623640,2624144,2628112,2632320,2636032,2636288,2654360,2654864,2658832,2719880,3391488,3420416,3420672,3428608,3547648,3682560,3682816,3707392,3744000,4147,53296,204992,263685,526602,1082884,1101856,1212932,1253440,1312260,1442308,1450048,2115848,2150416,2179336,2302080,2623752,2687240,2695296,3198976,3227904,3310080,3350528,3555328,3768320]
private def cols_172 : List ℕ := [220679357884687995603601971949258603112545352152099323903,416838787115521769476128847336839848432973023101216358399,41781958426167594620953661181637235176656026668416072942319,5323374617451701958997943638154649701711996457851313004223519,200940836628717296601058985890508792779533511462962841297957,1642835219808469027423070583070518871517249508617033367891,56591995333095544735087302915175612549012415257503027894746,7231319312319294415538766119553134106739344135896512871607980,31034397570726513033088720048775073777167595406757567902404880,51463809547625542222307850710892339339163513553165525750948384,13535000616927885901004506121013308329164315870062342259648,1707763993876616853038944920949519807927181104250854351354880,13058025857169912911687944307088362863432684638227876483743744,110131865940747363886775202815725081425951653730907557568905216,244959236868063240941821542403362325078394774336369440854114304,475860076082839423003967059485902327098027585944796444435152896,550784402183019111772847978646550557014571016619268866981232640,360842430703465012928808591427525296175492836233073551218835456,205776146685636554561691881426921795906273406272816312387371008,422625120994249735078499212588123707154904387620411820457590784,809996447768618530989249415124927441876785456225708476444180480,822651869552765487682673029204966393969085740667130677964046336]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_172 : coverOK 22 a172 rows_172 cols_172 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_172 : (graph 22 a172)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a172 rows_172 cols_172 (adj_iff oka172) pass_172

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_172 : fastScore 22 a172 = 163695072 := by decide +kernel

private def rows_174 : List ℕ := [483,903,963,1195,1251,2079,3099,3115,4127,4239,4631,4743,4803,5147,5259,5315,8547,9027,9315,10531,11283,11299,12819,12867,13331,13379,17577,18461,19481,19497,36893,37005,37397,37509,37569,37913,38025,38081,49181,49293,50201,50313,66018,66438,66498,69774,70278,70338,102540,103044,103104,114828,134170,134186,136218,140386,142354,142370,144402,144450,150552,150568,168984,181272,262625,263045,263105,263393,270689,271169,271457,272673,273425,273441,278917,278945,279713,280597,280837,280865,281617,281633,295445,295557,295617,296129,311317,311429,312337,312449,526366,528414,528918,532834,533314,534818,537106,537154,590178,590598,590658,593934,594438,594498,657434,657450,659482,663650,665618,665634,667666,667714,720938,720994,725002,725058,1114592,1115072,1130912,1147584,1188960,1190944,1199136,1311200,1311680,1311968,1319264,1319744,1320032,1321248,1322016,1327520,1328288,1329440,1330208,1344192,1344704,1361024,1581408,1581888,1583392,1638752,1639232,1712224,1714208,1769568,2115612,2134044,2134548,2146332,2199564,2200068,2211852,2246680,2265112,2277400,2330632,2342920,2377748,2377988,2392596,2408468,2623516,2625564,2626068,2634256,2687748,2691084,2691588,2754584,2756632,2762768,2764816,2822152,3391488,3416832,3418368,3426560,3678976,3680512,3736320,3811328,2311,65706,82088,82308,169024,213032,233536,270865,526598,1163392,1213504,1229824,1261600,1278016,2179332,2360068,2368016,2369552,2623748,3227904,3244544,3295232,3441152,3457024,3866624]
private def cols_174 : List ℕ := [790767699086798650912907066010797478768108027645974806527,1587665380337060857259330596876218931432933533230557036543,1909863373532035533684001361076932258445170437776691058183970,232953744671847186863834885414925082357083593111981024232,1205988182228019858929968511629276350391335149858937113683296,25341346263758420787624526469029539326310410705038350287001,56984314191557276600527310387270727387502677617465178427413,3224370617981830471121422631398482101025345430341573204511,5123742478543712291622900158141657908690968199329111404642311,32742149253543059255481301611656993641021664951860545752013830,18929384920775459468755001354757710947865175790932769169624,15267490948206581683729553348574173682556188470137112818614496,490418671766597785631027891751958310423093467914770120448,1205992537971594527171951407252279732843628818990404753883136,67632902582650435139801101576410382561672873407697363293700096,83633455393947499351669044326940492259060367843913089603862528,112665236364694262594516836775193008193045260082706999729455104,115794385382814040549691081936212219252729360982671765639528448,78539881886113953248110493898586975109027037299677300149714944,104452547923065889735836435326981280532272954880669515289460736,202571494759568188996855579103630885878845948241040284489613312,205587642167366731751502227828163106495278206901449101076856832]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_174 : coverOK 22 a174 rows_174 cols_174 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_174 : (graph 22 a174)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a174 rows_174 cols_174 (adj_iff oka174) pass_174

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_174 : fastScore 22 a174 = 163890864 := by decide +kernel

private def rows_175 : List ℕ := [1103,1167,1331,1351,1363,1415,1443,1587,1611,1619,1675,1699,2127,2191,2355,2375,2387,2439,2467,2611,2635,2643,2699,2723,6221,6285,6469,6533,9294,9358,9802,9866,18994,19082,19106,25226,34097,34117,34129,37189,67121,67145,67153,75336,99377,99409,133426,133510,133538,137604,149554,149666,263309,263557,263585,266381,266629,271500,274572,290952,296197,296225,299269,356360,361505,397700,405636,422016,430340,438276,526414,526922,526930,530508,532558,533066,536652,543242,543250,549386,569412,598600,602184,614920,618504,634944,673810,700420,1050929,1051041,1051185,1051273,1051297,1054857,1055105,1067568,1067656,1067680,1071240,1081649,1114673,1131056,1146929,1182000,1182112,1186176,1198128,1198240,1202304,1212720,1311137,1314953,1315201,1331336,1343777,1347841,1380361,1396744,1409057,1413121,1442208,1446272,1458336,1462400,1474848,1478912,1591816,1591824,1595400,1655304,1655312,1658888,1722384,1726464,2098482,2098502,2098514,2098738,2098770,2106438,2106946,2114098,2131248,2131268,2131280,2139204,2164272,2164304,2172480,2179632,2196528,2196560,2204736,2228530,2244658,2261296,2393348,2393376,2401284,2458656,2466816,2523396,2523424,2531332,2622034,2629702,2630210,2638354,2646530,2662468,2687568,2695744,2703888,2712064,2719824,2728000,2760710,2768914,2777090,2793476,69705,102465,139398,155778,328713,336904,372736,657414,661508,684032,1114633,1392672,1671184,1675264,1736720,1740800,2228486,2441248,2449408,2506784,2514944,2785296]
private def cols_175 : List ℕ := [1598392849123122079268907348157535474070200941657022529535,100648848333646317102079349747836962310423993214843878375423,101029098874913276996202046581359909897946830122694872313899,1644367715349098748846945199392752858321555460543979992323,3245261820395529228227319697102116271519607326977211895464596,1007474828536403872172421377127354436017367098575845182949572,4674724070306656594126607767555639192209972752911799065,18389946490390666320258603593210561553150944808798661730,100433627775287062688884288928519731339677298404309709865084,1569298560649922066238983144157784337343183496117166280576,73559788803923635853898461162836995373691304019991990271,588478287692501338538653652271903456252910688442521743360,64050651130489824849095492540419806056650297460160913735680,2009624011844226484675895145918678002052326207346776190484480,3016944874740550494591198749053286134655210673830600248393728,3308134598109614089185340540786717056523884674696286528602112,626317229378618192141862671260077182151277388451017025126400,5801434946183509763448304987966937792197496083875233548730368,3016319023377169768920279287270851794570502374108771215474688,3309407263025553438671807017513745207829806160858776495718400,98864352332340222052191754898460498230258251780872984330240,6327320081765315075813556025457414836078701931883235807068160]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_175 : coverOK 22 a175 rows_175 cols_175 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_175 : (graph 22 a175)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a175 rows_175 cols_175 (adj_iff oka175) pass_175

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_175 : fastScore 22 a175 = 164860640 := by decide +kernel

private def rows_176 : List ℕ := [1103,1167,1331,1351,1363,1415,1443,1587,1611,1619,1675,1699,2127,2191,2355,2375,2387,2439,2467,2611,2635,2643,2699,2723,6221,6285,6469,6533,9294,9358,9802,9866,18994,19082,19106,25226,34097,34117,34129,37189,67121,67145,67153,75336,99377,99409,133426,133510,133538,137604,149554,149666,263309,263817,263841,266381,271500,272008,274572,287368,290952,329225,329249,337416,352776,356360,361505,405636,422016,438276,526414,526662,526674,530508,530756,532558,536652,561476,569412,602184,618504,634944,657670,657682,661764,673810,692484,700420,1050929,1050961,1051185,1051209,1051217,1054793,1055041,1067568,1081649,1081681,1085761,1114673,1114697,1114705,1118281,1131056,1146929,1146961,1151041,1182000,1198128,1212720,1376777,1376801,1380361,1393160,1393184,1396744,1409057,1413121,1575248,1579080,1579328,1595400,1605968,1610048,1642568,1658888,1671248,1675328,1706256,1710336,1722384,1726464,1736976,1741056,2098482,2098566,2098594,2098738,2098850,2106502,2107010,2114098,2114210,2122370,2131248,2164272,2179632,2196528,2228530,2228614,2228642,2236550,2244658,2244770,2252930,2261296,2360992,2368644,2369152,2376352,2384512,2401284,2426400,2434560,2441760,2449920,2458656,2466816,2498692,2506912,2515072,2531332,2752774,2752786,2760710,2768914,2777090,2785540,2785552,2793476,22664,42052,107584,153728,295941,299013,372736,542730,548874,684032,1067528,1458208,1462272,1474592,1478656,1654800,2131204,2523168,2703376,2711552,2719760,2727936]
private def cols_176 : List ℕ := [73559785961562665201459126150075409689565656617169453055,588663863369740443549088363417771401633759019929698303999,100511243654905792631133474463175205040171557839193078149163,2159286217080037401494095394732216747065269838609434817795,2058889812193875647315008062915935044911538651219460813832852,216560010742782483336168059948839068255598627374003829622980,9194973245195333444906521309348545306417403167534846745,13795081749655125952626729890947465418165587553169058914,100434220410995028532022112891310198709583233482617279463548,1569275524185895382568949446656766284368342314822319738752,100467342969794934106767047752835545036844959224815889158143,1779227322945296969663261494176601085947419229318035795968,32331058425647657259327349862397480239009494498882833350656,4018630232999073862644570332375469846985115819513726061510656,1267792329567454347341569132993914654491989013272340012728320,5159959805172004563956418940629181006384408015302754710847488,6076338689919384584653552189968458438321368400566339713892352,248743948350511586171855029151956648728918064419170802466816,248117164034570232378695319622573734164900725596243898662912,6077609122368152975213390985162023268235407809371303812530176,98864352332340222052191754898460498230258251780872984330240,6327320081765315075813556025457414836078701931883235807068160]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_176 : coverOK 22 a176 rows_176 cols_176 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_176 : (graph 22 a176)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a176 rows_176 cols_176 (adj_iff oka176) pass_176

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_176 : fastScore 22 a176 = 165196352 := by decide +kernel

private def rows_177 : List ℕ := [1331,1803,1827,2127,2379,2387,3339,3347,4623,4743,4771,5643,5667,6159,7179,8371,8391,8403,9267,10311,10323,11283,12423,12451,13347,14343,15363,24754,24774,24786,26694,26706,28806,28834,30726,34098,34570,34594,36106,36114,38410,38434,39946,67661,67913,67921,68873,68881,75845,75857,76817,92228,92240,101640,101648,135693,135813,135841,136713,136737,143493,143521,144417,159876,159904,169480,169504,264270,264522,264530,266766,266886,266914,268302,278706,278726,278738,280646,280658,282758,282786,284678,295218,295690,295714,297226,297234,299530,299554,301066,311346,313362,315426,317442,525617,526089,526113,532657,532677,532689,533553,589901,590153,590161,591113,591121,598085,598097,599057,655885,656005,656033,656905,656929,663685,663713,664609,720909,721929,729093,730113,1116236,1116488,1132612,1149192,1184268,1184388,1200260,1217032,1312844,1313096,1315340,1315460,1316876,1327300,1329220,1331332,1333252,1344264,1345800,1348104,1349640,1366016,1638476,1638728,1704460,1704580,1769484,2121904,2121936,2131248,2131744,2187344,2196752,2252960,2262560,2375856,2375888,2392368,2392864,2408496,2622768,2623264,2629808,2629840,2630704,2687312,2688272,2695248,2696208,2753184,2754080,2760864,2761760,2827264,3391488,3424448,3441408,3735872,3801728,116752,184352,221188,230408,1165312,1232896,1261572,1277960,1573060,1573640,2211856,2277408,2318336,2327552,2359632,2359968,3227712,3244288,3293312,3310080,3408192,3408512,3457024,3670208,3670784,3866624]
private def cols_177 : List ℕ := [2658455971762791126431115965865394175,19807040480992140604802596863,496528555240871697632825575139255715147680697831869981448,993057110481357681588701768191954611168671965203037972826,26679216360863459197457514559860630849015730573521288855713,53358452260484861152124864217834831795217918126900111512581,14588377231293217977273361829457999820384573150291840829423672,16521724955943209624729608253042669691331150487661461381547520,27544707627569995525006862411460493763845415007515407523250423,29779356232697408369138427396831387032782942332626849266409222,12566503337079362697638035269928470083011178833533932427463,26052424194729401021150414810149518329952620163880214776,52104848389450258790907936916731174036865491046013894400,6283274826032054421207486611326083012880261051637441724416,6941087754546407406048641511870242689697147669197851899985920,7449637300591332588312170669312384057620386160891921273192448,51744058018103460173154924211507767521851794668341464110465024,52649556400026743868756934664824339343352272635970393676447744,11323891817983317680885945720592206945576422327918412966133760,89989708632338059076855658403924795226804754447162188641599488,102745147444919439129075178545549112657022209789435666128437248,102842467089637071473571550144335661530554657269602963538575360]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_177 : coverOK 22 a177 rows_177 cols_177 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_177 : (graph 22 a177)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a177 rows_177 cols_177 (adj_iff oka177) pass_177

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_177 : fastScore 22 a177 = 166001600 := by decide +kernel

private def rows_178 : List ℕ := [1103,1167,1331,1351,1363,1415,1443,1587,1611,1619,1675,1699,2127,2191,2355,2375,2387,2439,2467,2611,2635,2643,2699,2723,6221,6285,6469,6533,9294,9358,9802,9866,18994,19082,19106,25226,34097,34117,34129,37189,67121,67145,67153,75336,99377,99409,133426,133510,133538,137604,149554,149666,263309,263557,263585,266381,266629,271500,274572,290952,296197,296225,299269,356360,361505,397700,405636,422016,430340,438276,526414,526922,526930,530508,532558,533066,536652,543242,543250,549386,569412,598600,602184,614920,618504,634944,673810,700420,1050929,1050961,1051185,1051209,1051217,1054793,1055041,1067568,1081649,1081681,1085761,1114673,1114697,1114705,1118281,1131056,1146929,1146961,1151041,1182000,1198128,1212720,1343777,1347841,1380361,1396744,1409057,1413121,1474848,1478912,1575496,1575504,1579080,1591816,1591824,1595400,1638984,1638992,1642568,1655304,1655312,1658888,1671248,1675328,1722384,1726464,2098482,2098566,2098594,2098738,2098850,2106502,2107010,2114098,2114210,2122370,2131248,2164272,2179632,2196528,2228530,2228614,2228642,2236550,2244658,2244770,2252930,2261296,2360708,2360736,2368644,2393348,2393376,2401284,2458656,2466816,2490756,2490784,2498692,2506912,2515072,2523396,2523424,2531332,2638354,2646530,2703888,2712064,2760710,2768914,2777090,2793476,22664,42052,107584,153728,328713,336904,372736,657414,661508,684032,1186048,1392672,1458208,1462272,1736720,1740800,2172416,2441248,2449408,2719760,2727936,2785296]
private def cols_178 : List ℕ := [24519928653854221733805098594358261965023653716958380031,196847855007419515591000357085601201044187090287765487615,592409169994334930072212357523511625526934201378260824107,75092281502428555031572559489330056651381299590739277059,4042453739082570627914076258055847722819245206554800552493716,210282909873426866543225429695628180892174175556553897953476,9194973245195337384738300815882865038535108317412430617,13793185451280689106090360609877015855327221738992184418,1569277751379739798925847458440270453117437112387572842620,100433717560847645066724654400255215625179411493669307944832,100516382548686580638697508939902394298200749205904773091327,2171546181406964528648267177467473791881019057092811550720,65629121537581690373585330443544134305912014661564369993728,2110048443843592383698094251175666737818423023935879274037248,625370717889510986820001417336174362443235151286764451135488,5699716421927458194936953195930595080823454275945783592222720,3116758852955494252304406195141321769889903143102502091620352,3310988708629157425398008345240844959857167779275389563568128,624743268157771078208842685015033719131042052264085969436672,5700983018244952129383243619769563283269266482703461741756416,98864352332340222052191754898460498230258251780872984330240,6327320081765315075813556025457414836078701931883235807068160]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_178 : coverOK 22 a178 rows_178 cols_178 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_178 : (graph 22 a178)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a178 rows_178 cols_178 (adj_iff oka178) pass_178

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_178 : fastScore 22 a178 = 167948080 := by decide +kernel

private def rows_179 : List ℕ := [371,483,627,715,739,1363,1611,1619,2191,2355,2439,2467,2611,2699,2723,3087,3335,3347,3595,3603,4465,4721,5457,5713,8906,8930,17746,21840,33138,33250,37232,41186,49490,53584,68621,69129,69137,71185,133261,133769,133793,198669,199177,262857,263753,267585,267841,271048,283968,315712,323648,328717,329225,333313,345100,352268,393357,393865,401548,402056,434308,458765,459273,463361,466956,467464,471552,526641,526725,526753,527621,527633,528689,529681,546064,561456,577808,592901,592913,594961,611344,657541,657569,722949,786821,787717,791809,804100,808192,819588,835844,839936,852997,857089,869380,873472,917637,950404,983045,987137,1050766,1050930,1051014,1051042,1056910,1073166,1081650,1081734,1081762,1089670,1089698,1097990,1098002,1105926,1138700,1181836,1187980,1220740,1220768,1247244,1253388,1575216,1575300,1575328,1605936,1606020,1606048,1622276,1622288,1706116,1706144,1736836,1736864,1771524,2097778,2098762,2098770,2099762,2100746,2100754,2101872,2102864,2105930,2105954,2110048,2114634,2114642,2118736,2121802,2130034,2134128,2138210,2142304,2146386,2150480,2154562,2158656,2166280,2166288,2168336,2184208,2241056,2273312,2296328,2302472,2306560,3147826,3170314,3178546,3186722,3194898,3203074,3235848,3317792,3344392,3350536,17422,17670,135713,139936,262593,275008,279624,286792,295360,303296,319492,356352,438272,659489,692256,954368,1640464,1654788,1654800,2180104,2191360,2230816,3147786,3213328,3227664,3278880]
private def cols_179 : List ℕ := [786553336349417456552421612729870982870807368606670651391,401734804300497249698763825532380602140276820390909567827967,12652570528302690783279627287819324591506034112040976614656,451969888719673238336020280138726548914395396476500506353992,2441792577032271313157058227348437265388649135682457423188645,3417098419770150514733342910029322233689639689665564770327063,96547219257237461392864199902415368266950274085022597375,75858529272861508841391355529239201716649025819086187802,26243986137328347377301344795053815946020861327789198883,200871469981157119114674981884518154601607308811787190431964,50223231210911453764317923259359495216673979687111515668704,4626224003031002731210836363809181778268285792246265877102336,106518018245160523077817041415588003350899491607186141872128,101185386685982846951780310041279873700161264670437716000768,1795564023418590638487891547790944579866900230142718707236864,5271802251394338677146840198513487318677125728501982298112,2605193457521326942633058124305181203062837777216598318252032,3420629360197897990798322313638132912918285007043573021933568,3921656089075809588539010043745272458443042924891329265664,49432176166170111036982254735976515456796871835573903425536,6069957473806355497979862304355139203032887323184073290022912,6377535458933838960153437629892738213992661132871021036044288]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_179 : coverOK 22 a179 rows_179 cols_179 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_179 : (graph 22 a179)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a179 rows_179 cols_179 (adj_iff oka179) pass_179

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_179 : fastScore 22 a179 = 170217120 := by decide +kernel

private def rows_180 : List ℕ := [219,459,483,723,739,1115,1355,1619,2203,2343,2443,2467,2599,2707,2723,3099,3335,3339,3591,3603,8410,8914,8930,16842,16866,24778,24802,33882,34122,41050,49482,57418,68133,68241,68257,70181,134169,134661,134673,136709,199173,199185,201221,262361,262601,262865,263257,263497,263761,267585,267841,270552,271056,278984,286920,296024,296264,300352,303192,311624,315712,319560,323648,328337,336528,394265,394769,398849,427032,434200,459281,463361,467472,471552,526629,526729,526753,527621,527625,528677,529669,545060,562436,577796,591909,592033,593957,610340,658437,658441,660485,693252,722949,724997,786825,787721,791809,803208,820488,824576,835848,839936,918537,922625,951304,955392,987137,1050778,1050918,1051018,1051042,1056922,1065254,1065354,1065378,1073290,1073314,1089562,1097990,1097994,1105930,1138848,1220632,1575204,1575304,1575328,1589540,1589640,1589664,1622276,1622280,1640484,1640608,1654820,1654944,1771524,2098770,2099750,2100742,2100754,2105938,2105954,2110048,2121826,2125920,2131026,2138194,2154562,2158656,2165284,2167332,2175520,2183204,2191392,2231812,2231824,2233860,2266116,2296324,2296336,2298372,2302480,2306560,3147814,3162150,3170338,3186706,3194886,3203074,3213348,3227684,3235872,3317776,3344388,3344400,3350544,4449,4705,20832,34054,74400,275008,352384,356352,438272,852097,868480,872448,1116304,1122448,1181720,1705992,1736708,1736712,2102848,2130950,2135104,2150404,2262032,2273280,3147794,3309572]
private def cols_180 : List ℕ := [49327200221620797628409391433654956596524288077170999295,1657155625126451308660734708363658048702373354898002601312255,3471238040358372667184615673348770840575557140305670901666304,17262029772313372102108491477943625310094901063617432683875,2011418865252244368648504821887290820474529071153085909868969,2208282228118968394449097673452706036221189300055726612,125545770165615188197970100938568836644317635138714327843071,1331738625012457445713038345042435503139121397829725089055,1245152626953537410076812116326730830576387066251382342,25113196001603424819107876843182624002823988560484954304664,577494125903687648397521350731335628527537217880862151901408,1612038226098002393131382084748362629882630320017843166379776,1130114987157298346347904136471130046914686568194332310896640,804301224601369553511123265035111184145155347639609938935808,201180272867715075126173254496310986952324535912094909857792,4789453916917708506733564925216015318237482135699840105971712,1540247076290737712847264604159601978980383453321449439232,4442643362954906939616314380284660414107603093497422987395072,389253867379935770023020307135648340113422966896747085824,22313135075007341864799184985361745843453408125143096492032,4845530316629335173240008407697928682130016254035857969774592,6402643865875385683143446573136748694672102630021977677496320]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_180 : coverOK 22 a180 rows_180 cols_180 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_180 : (graph 22 a180)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a180 rows_180 cols_180 (adj_iff oka180) pass_180

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_180 : fastScore 22 a180 = 170222832 := by decide +kernel

private def rows_184 : List ℕ := [63,95,175,207,423,455,603,715,963,1083,1195,1443,1563,1675,1923,2103,2135,2343,2375,2643,2883,3123,3363,3603,3843,5058,6018,6978,7938,8253,9273,10293,11313,16557,16589,16805,16837,24621,33369,33481,34329,34441,42009,49353,67669,67909,68177,68417,72512,75797,82245,98897,132513,132993,134433,134913,137088,139008,142369,147873,165505,169600,199425,203520,253953,262238,262350,262746,262858,266946,278732,295512,295624,299712,311496,315584,361040,365120,380992,524462,524710,525482,525730,529794,540844,541092,548908,656800,660864,672160,676224,693376,708736,786574,802956,811020,835720,839808,843784,1050678,1050710,1050918,1050950,1055042,1058868,1116244,1116484,1120576,1124372,1130820,1134912,1251584,1265920,1310806,1376340,1384468,1392708,1396800,1400836,1573158,1589540,1597476,1720608,1724672,1728544,1859588,2098234,2098714,2100274,2100754,2104834,2106424,2108464,2131480,2139160,2235904,2239520,2266624,2300416,2331136,2359834,2392600,2400280,2458128,2462208,2465808,2622506,2630696,2663432,2761760,2790400,2794496,2924552,3147826,3156016,3221520,3287072,3348480,3352576,3481616,3809312,3936258,20928,57353,90117,106513,114753,155681,173057,180353,206849,213249,229889,249856,270364,385024,558216,712704,790658,1181984,1269760,1314882,1577218,1835014,1855488,2165264,2334720,2363906,2626562,2883594,2920448,3151874,3407890,3477504,3670050,3805184,3940352]
private def cols_184 : List ℕ := [11960929399916109482578956670950085380682995688538111,35919013613634431390036213117105471847774159961731190751231,12283932953779337722402111512895366921014498750907252799,784757454835821545550741258945622914161126155065820722895,6326165585516009871411583641802687661306951480640052761155,25109173377977446340941325709438283631787769036904109084181,3065090463843116218397763479744932843172567235793060330,479658991365453014142776824578819285919397360361827772,6899228935256302893355290221558428490541833651423168816,245205272849287633452228144043383080437746352972465992128,392415013583010958658634148128369224892096276095228214784,3188358470068491720727003319027515586851683340916614987776,68101431950458146916289290283110654414058612900459255431168,100533505516380000602855493511920099065139184988749863845888,26307912218945200477358963026280830556958852704037240832,1667709615233633630713780072321054431064613115495601668096,12702926042400902546476523650570644280573662936365833125888,50317407663239291839039222147541049200012773948078965129216,121855305399683532137585920526358649777298478103275413438464,178548660946397941626627795505585722121931841914107479457792,197776978280052308127732689347259409205369451851608129273856,200818215680912082548516335518861020136398862997705017262080]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem pass_184 : coverOK 22 a184 rows_184 cols_184 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem small_184 : (graph 22 a184)ᶜ.CliqueFree 7 :=
  RamseyMask.noSeven _ a184 rows_184 cols_184 (adj_iff oka184) pass_184

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem score_184 : fastScore 22 a184 = 174276440 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
theorem small_max (i : Fin 27) : (graph 22 (a (mxIndex i)))ᶜ.CliqueFree 7 := by
  fin_cases i
  · exact small_127
  · exact small_151
  · exact small_156
  · exact small_157
  · exact small_158
  · exact small_159
  · exact small_160
  · exact small_161
  · exact small_162
  · exact small_163
  · exact small_164
  · exact small_165
  · exact small_166
  · exact small_167
  · exact small_168
  · exact small_169
  · exact small_170
  · exact small_171
  · exact small_172
  · exact small_174
  · exact small_175
  · exact small_176
  · exact small_177
  · exact small_178
  · exact small_179
  · exact small_180
  · exact small_184

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
theorem score_max (i : Fin 27) :
    ((closed5 (graph 22 (a (mxIndex i)))).map (fun v => v ^ 3)).sum = expected (mxIndex i) := by
  refine (score_eq _ _ (adj_iff (hGraph (mxIndex i)))).trans ?_
  rw [← fastScore_eq]
  fin_cases i
  · exact score_127
  · exact score_151
  · exact score_156
  · exact score_157
  · exact score_158
  · exact score_159
  · exact score_160
  · exact score_161
  · exact score_162
  · exact score_163
  · exact score_164
  · exact score_165
  · exact score_166
  · exact score_167
  · exact score_168
  · exact score_169
  · exact score_170
  · exact score_171
  · exact score_172
  · exact score_174
  · exact score_175
  · exact score_176
  · exact score_177
  · exact score_178
  · exact score_179
  · exact score_180
  · exact score_184
end RamseyMaxFive

namespace RamseyMaxFive
open SimpleGraph RamseyDelete RamseyFive RamseyMask
open scoped Classical

def examples (i : Fin 27) := target (mxIndex i)

instance (i : Fin 27) : DecidableRel (examples i).Adj :=
  inferInstanceAs (DecidableRel (graph 22 (Ramsey22.a (mxIndex i))).Adj)

-- In this labelling the degree-five vertices occupy the first two or four places.
set_option maxHeartbeats 30000000 in
theorem degrees :
    ∀ i : Fin 27, ∀ z : Fin 22, (graph 22 (Ramsey22.a (mxIndex i))).degree z =
        if z.val < (if i.val < 2 then 4 else 2) then 5 else 6 := by
  decide +kernel

set_option maxHeartbeats 50000000 in
private theorem sat0 : saturated (examples 0) := by
  unfold saturated examples target
  decide +kernel

set_option maxHeartbeats 50000000 in
private theorem sat1 : saturated (examples 1) := by
  unfold saturated examples target
  decide +kernel

theorem crit (i : Fin 27) : saturated (examples i) ∨ TwoFive (examples i) := by
  by_cases small : i.val < 2
  · have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact .inl sat0
    · exact .inl sat1
  refine .inr ⟨0,1,by decide,?_,?_,?_⟩
  · simpa [small] using! degrees i 0
  · simpa [small] using! degrees i 1
  · intro z a b
    have lo : ¬ z.val < 2 := by omega
    simpa [small,lo] using! degrees i z

theorem minimum (i : Fin 27) : (examples i).degree 0 = 5 ∧ ∀ z, 5 ≤ (examples i).degree z := by
  constructor
  · have h := degrees i 0
    split_ifs at h <;> first | exact h | omega
  intro z
  have h := degrees i z
  change 5 ≤ (graph 22 (Ramsey22.a (mxIndex i))).degree z
  rw [h]
  split_ifs <;> decide

theorem separate (i j : Fin 27) (ne : i ≠ j) : ¬Nonempty (examples i ≃g examples j) := by
  rintro ⟨iso⟩
  change graph 22 (Ramsey22.a (mxIndex i)) ≃g graph 22 (Ramsey22.a (mxIndex j)) at iso
  apply ne
  apply injective_index
  apply RamseyScores.distinct
  rw [← score_max i, ← score_max j]
  exact congrArg (fun s : Multiset ℕ => (s.map (fun v => v ^ 3)).sum) (RamseyWalks.closed5_iso iso)

private theorem bounds (i : Fin 27) {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (le : G ≤ examples i) (small : Gᶜ.CliqueFree 7) (low : ∀ v, 5 ≤ G.degree v) :
    ∃ j, Nonempty (target (index j) ≃g G) := by
  have sub : G.neighborFinset 0 ⊆ (examples i).neighborFinset 0 := by
    intro x hx
    exact ((examples i).mem_neighborFinset 0 x).mpr (le ((G.mem_neighborFinset 0 x).mp hx))
  have h := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, (minimum i).1] at h
  obtain ⟨j, iso⟩ := below i G le small
  exact locate G 0 (le_antisymm h (low 0)) (fun w => h.trans (low w)) j iso

def Witness : Prop :=
  ∃ A : Fin 27 → SimpleGraph (Fin 16 ⊕ Fin 6),
    (∀ i, Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
      K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
      ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) (A i)) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (A i ≃g A j)) ∧
    ∃ B : Fin 178 → SimpleGraph (Fin 16 ⊕ Fin 6),
      ∀ i (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj],
        G ≤ A i → G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
        (∀ v, 5 ≤ G.degree v) → ∃ j, Nonempty (B j ≃g G)

theorem witnesses : Witness := by
  let e : (Fin 16 ⊕ Fin 6) ≃ Fin 22 := Fintype.equivOfCardEq (by simp)
  let A := fun i => (examples i).comap e
  let u : ∀ i, A i ≃g examples i := fun i => SimpleGraph.Iso.comap e (examples i)
  let B := fun j => (target (index j)).comap e
  refine ⟨A, ?_, ?_, B, ?_⟩
  · intro i
    let c : (A i)ᶜ ↪g (examples i)ᶜ := SimpleGraph.Embedding.complEquiv (u i).toEmbedding
    apply maximal_of_criterion
    · exact CliqueFree.comap (u i).toEmbedding.isContained (Ramsey22.triangle (mxIndex i))
    · exact CliqueFree.comap c.isContained (small_max i)
    · obtain ⟨v, hv⟩ := (u i).surjective 0
      have h : (A i).degree v = 5 := by rw [← (u i).degree_eq, hv, (minimum i).1]
      exact ⟨v,h,fun w => by rw [h,← (u i).degree_eq]; exact (minimum i).2 _⟩
    · rcases crit i with sat | ⟨x,y,ne,hx,hy,rest⟩
      · exact .inl (RamseyFive.pullback (u i) sat)
      obtain ⟨v,rfl⟩ := (u i).surjective x
      obtain ⟨w,rfl⟩ := (u i).surjective y
      refine .inr ⟨v,w,fun eq => ne (congrArg (u i) eq), ?_, ?_, ?_⟩
      · rwa [← (u i).degree_eq]
      · rwa [← (u i).degree_eq]
      intro z a b
      rw [← (u i).degree_eq]
      exact rest _ (fun h => a ((u i).injective h)) (fun h => b ((u i).injective h))
  · rintro i j ne ⟨iso⟩
    exact separate i j ne ⟨((u i).symm.trans iso).trans (u j)⟩
  · intro i G dec le _ small low
    let D := G.comap e.symm
    let f : D ≃g G := SimpleGraph.Iso.comap e.symm G
    let c : Dᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv f.toEmbedding
    have h : D ≤ examples i := by
      intro x y adj
      have t := le (show G.Adj (e.symm x) (e.symm y) from adj)
      change (examples i).Adj (e (e.symm x)) (e (e.symm y)) at t
      simpa using t
    obtain ⟨j,⟨iso⟩⟩ := bounds i h (CliqueFree.comap c.isContained small)
      (fun z => by rw [← f.degree_eq]; exact low _)
    exact ⟨j,⟨((SimpleGraph.Iso.comap e (target (index j))).trans iso).trans f⟩⟩

end RamseyMaxFive

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := RamseyMaxFive.witnesses
