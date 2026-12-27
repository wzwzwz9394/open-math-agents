import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

-- === MOD 513: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
namespace Sparse
variable {C : Type} {n b : ℕ}
public def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val
variable [LinearOrder C]
public def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)
namespace Sorted
variable {f : Fin n → C × Signed b}
theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [if_pos rfl]
  · exact fun j _ hji => if_neg fun e => hji (h e.symm)
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun e => hn ⟨i, Subtype.ext e.symm⟩)
theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)
theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]
end Sorted
theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)
end Sparse
variable (s : Scale)
public abbrev width := s.B 1000
public abbrev fuel := s.B (10^200)
public structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)
public abbrev block := s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))
public abbrev packetLimit := s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))
public abbrev amountFuel := s.B (((10 ^ 200) * 10 ^ 20))
public def quota := 3 * (s.N * s.B (peak-gap))
public abbrev Index := Fin (packetLimit s)
public abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)
public abbrev Extra := Option Bool
public def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne
public def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0
theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]
namespace Starter
variable {s} (A : Starter s)
public abbrev Public := A.Coord ⊕ Extra
public def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))
public def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)
public def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)
public def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)
public def hot : A.Public := .inr (some true)
public def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat
public abbrev publicSum := Jobs.total A.publicRow
theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      change (Multiset.map A.publicRow (r ::ₘ m)).sum = A.publicRow r + (Multiset.map A.publicRow m).sum
      simp
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]
theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]
theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩
theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact (Nat.le_trans (BoundCore.R_add s true (load (A.charges m)) 3 { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (load (A.charges m)) (m.card * fuel s) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 1 }) (Soup.FastData.load_charges A.data m) (BoundCore.R_mul s true m.card (fuel s) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.R_trans true m.card (block s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) hm (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150)))) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact (Nat.le_trans (BoundCore.R_trans true (A.exponent m).natAbs (m.card * 2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 2 })) (Soup.FastData.exponent_bound A.data m) (BoundCore.L_mul s true m.card (2 ^ fuel s) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true m.card (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) hm (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 150)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (amountFuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20))))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (Nat.le_trans (BoundCore.R_trans true (A.charges m a).natAbs (m.card * (fuel s * 2 ^ fuel s)) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 3 })) (Soup.FastData.charges_bound A.data m a) (BoundCore.L_mul s true m.card (fuel s * 2 ^ fuel s) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 2 (BoundCore.R_trans true m.card (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) hm (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 150)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_mul s true (fuel s) (2 ^ fuel s) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 200) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 200) })) (BoundCore.L_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 200) } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (amountFuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20))))))
    · rw [Int.natAbs_natCast]; exact (Nat.le_trans (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) hm (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 150)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 150) } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (amountFuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20))))))
    · simpa
    · exact h
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega
public abbrev Packet := A.Public × Signed (amountFuel s)
public abbrev Job := Capsule A.Key A.Packet (packetLimit s)
public abbrev Profile := Finset A.Job
public def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
public def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
public def temperature (p : A.Profile) := A.net p A.hot
public structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)
theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2
public abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option
public abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)
public abbrev Vec := Fin (block s) → Option A.Row
public def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets
public def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v
public def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k
public def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j
public abbrev State (j : A.Job) := {v // A.Pass j v}
public def emit (j : A.Job) (v : A.State j) := contents v.val
theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h
theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1
theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)
theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm
theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩
theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2
theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]
public def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)
theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl
theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl
theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        (2:ℝ) ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => (2:ℝ) ^ A.temperature p)
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]
end Starter
public abbrev tape := s.B (((10 ^ 200) * 10 ^ 30))
public def recutIndex := peak - gap / 2
public def volume := s.N * s.B recutIndex
variable {s}
public def terminals (n : Index s) := (n.val+1) * tape s
theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)
public abbrev Terminals (n : Index s) := Fin (terminals n)
public def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)
namespace Starter
variable (A : Starter s)
theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact (Nat.le_trans (BoundCore.R_mul s true (Capsule.volume p) (tape s) { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 } (BoundCore.R_trans true (Capsule.volume p) (quota s) (BoundCore.v s { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 3 }) h.volume (BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) { n := 0, b := 0, t := 0, c := 3 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_mul s true s.N (s.B (peak - gap)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak - gap)) (BoundCore.v s { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100))))))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 30))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 30)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((((10 ^ 100) - 1) * ((10 ^ 200) * 10 ^ 85)) * ((10 ^ 200) * 10 ^ 185) + 1) * ((10 ^ 200) * 10 ^ 30)), t := 0, c := 3 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)))))))
theorem public_fast : A.publicCodec.Fast (width s) (s.B (((10 ^ 200) * 10 ^ 10))) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (fuel s + (3 * 1 + 1))) 5 { n := 0, b := (10 ^ 200), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true 3 (fuel s + (3 * 1 + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (fuel s) (3 * 1 + 1) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true (3 * 1 + 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_add s true (3 * 1) 1 { n := 0, b := 0, t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 1 { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 7 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 10))))))
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (((10 ^ 200) * 10 ^ 25))) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 10)) + (7 * amountFuel s + 37)) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 9 } 9 1 (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 10))) (7 * amountFuel s + 37) { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } 1 8 (BoundCore.R_trans true (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 10))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (7 * amountFuel s) 37 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 7 } 7 1 (BoundCore.R_mul s true 7 (amountFuel s) { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20)))) (BoundCore.R_trans true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 10 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 25))))))
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (((10 ^ 200) * 10 ^ 25))) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B (((10 ^ 200) * 10 ^ 25))) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 25)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 30))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 30))))))
public def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)
theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i
public def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2
theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]
theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩
private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (Nat.le_trans (BoundCore.L_pow s true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (quota s) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 4 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 3 } (BoundCore.R_trans true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 4 })) (BoundCore.L_add (Nat.card A.Key * (packetLimit s * Nat.card A.Packet)) 1 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 }) (BoundCore.L_mul s true (Nat.card A.Key) (packetLimit s * Nat.card A.Packet) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (Nat.card A.Key) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 })) (BoundCore.R_trans true (Nat.card A.Key) (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (card_le A.data.key_fast) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_mul s true (packetLimit s) (Nat.card A.Packet) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (packetLimit s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 160))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (Nat.card A.Packet) (2 ^ s.B (((10 ^ 200) * 10 ^ 25))) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 })) (card_le (packet_fast A)) (BoundCore.L_pow s true 2 (s.B (((10 ^ 200) * 10 ^ 25))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 25))))))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 }).add 1) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 4 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 }) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 } 3 1 (Nat.le_refl (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) { n := 0, b := 0, t := 0, c := 3 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_mul s true s.N (s.B (peak - gap)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak - gap)) (BoundCore.v s { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 1, b := (((((10 ^ 100) - 1) * ((10 ^ 200) * 10 ^ 88)) * ((10 ^ 200) * 10 ^ 187) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 12 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (volume s) { n := 0, b := 0, t := 0, c := 1 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99))))))))
end Starter
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end

-- === MOD 514: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}
namespace Codec.Emits
variable {c : Codec C} {q : σ → C → ℤ}
theorem pull (h : c.Emits w S k q) (f : τ → σ) :
    c.Emits w (S.pull f) k (fun t => q (f t)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := (r.dst_easy i).pull _
    amount_easy i := (r.amount_easy i).pull _
    small i t := r.small i _
    spec t := r.spec _
  }⟩⟩
theorem comp {d : Codec τ} {q : τ → C → ℤ} {f : σ → τ}
    (h : c.Emits w d.src k q) (hf : d.Easy w S l f) :
    c.Emits w S (d.len*l + k) (fun s => q (f s)) := by
  apply (h.pull f).after
  rw [pull_src]
  exact hf.make
private theorem padLE [Nonempty C] (h : c.Emits w S k q) {n : ℕ} (hn : k ≤ n) :
    Nonempty (c.Emissions w S k q (Fin n)) := by
  obtain ⟨r⟩ := h.pad
  let e : Fin n ≃ Fin k ⊕ Fin (n-k) := Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  simpa using Nonempty.intro ((r.add (Emissions.idle Classical.ofNonempty)).reindex e)
theorem by_cases {P : σ → Prop} (h : Test w S k P)
    (yes : c.Emits w (S.pull Subtype.val) l (fun s : {s // P s} => q s.val))
    (no : c.Emits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => q s.val)) :
    c.Emits w S (k+l+m+1) q := by
  cases isEmpty_or_nonempty C
  · exact zero.congr (fun _ c => isEmptyElim c)
  obtain ⟨y⟩ := yes.padLE (n := l+m) (by omega)
  obtain ⟨n⟩ := no.padLE (n := l+m) (by omega)
  refine ⟨Fin (l+m),_,by rw [Fintype.card_fin]; omega,⟨{
    dst i s := if a : P s then y.dst i ⟨s,a⟩ else n.dst i ⟨s,a⟩
    amount i s := if a : P s then y.amount i ⟨s,a⟩ else n.amount i ⟨s,a⟩
    dst_easy i := .by_cases h
      ((y.dst_easy i).congr fun s => by rw [dif_pos s.property])
      ((n.dst_easy i).congr fun s => by rw [dif_neg s.property])
    amount_easy i := .by_cases h
      ((y.amount_easy i).congr fun s => by rw [dif_pos s.property])
      ((n.amount_easy i).congr fun s => by rw [dif_neg s.property])
    small i s := ?_
    spec s := ?_
  }⟩⟩
  · split
    · exact (y.mono (k' := k+l+m+1) (by omega)).small i _
    · exact (n.mono (k' := k+l+m+1) (by omega)).small i _
  · by_cases a : P s
    · simp only [a, ↓reduceDIte]
      exact y.spec ⟨s,a⟩
    · simp only [a, ↓reduceDIte]
      exact n.spec ⟨s,a⟩
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    {q' : σ → C → ℤ} (g : c.Emits w S l q) (i : c.Emits w S m q') :
    c.Emits w S (k+l+m+1) (fun s => if P s then q s else q' s) :=
  by_cases h
    ((g.pull Subtype.val).congr fun s _ => by rw [if_pos s.property])
    ((i.pull Subtype.val).congr fun s _ => by rw [if_neg s.property])
theorem neg (h : c.Emits w S k q) :
    c.Emits w S ((k+2)*(k+3)) (fun s => -q s) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk : k ≤ (k+2)*(k+3) := (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount i s
    dst_easy i := (r.mono hk).dst_easy i
    amount_easy i := (r.amount_easy i).neg k (r.small i)
    small i s := by rw [Int.natAbs_neg]; exact (r.mono hk).small i s
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩
theorem bound_two (h : c.Emits w S k q) (s : σ) (a : C) :
    (q s a).natAbs ≤ 2^(k+k) := by
  rw [pow_add]
  exact (h.bound s a).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
public def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))
theorem eval (h : c.Emits w S k q) {d : σ → C} (hd : c.Easy w S l d) :
    Digits w S (evalCost c.len k l) (fun s => q s (d s)) := by
  have hb := h.bound_two
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  simp_rw [r.apply]
  refine (Digits.sum _ (fun i _ =>
    Digits.ite (hd.eq (r.dst_easy i)) (r.amount_easy i) (Digits.const (k:=0) 0))
    (k+k) ?_).mono ?_
  · intro s; exact (r.apply s (d s)) ▸ hb s (d s)
  · exact Nat.mul_le_mul_right _ (by simpa)
public def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)
theorem test_zero (h : c.Emits w S k q) :
    Test w S (zeroCost c.len k) (fun s => q s = 0) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have h := r.emits hI
  refine ((Test.all fun i => (h.eval (r.dst_easy i)).eq
    (.const (k:=0) 0) (k+k) (fun _ => h.bound_two ..) (fun _ => Nat.zero_le _)).mono
    (Nat.mul_le_mul_right _ (by simpa))).congr ?_
  simp [funext_iff]
  intro s
  refine ⟨fun g c => ?_, fun g _ => g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn (g i)
end Codec.Emits
variable {α β : Type} {c : Codec C} {a : Codec α} {b : Codec β}
private theorem get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0
      (fun s : {x : Option α // x.isSome} => s.val.get s.property) :=
  ((Codec.Easy.id _).pull Subtype.val).get _
private theorem isSome_test (a : Codec α) :
    Test w a.option.src 0 (fun x => x.isSome) := (Codec.Easy.id _).isSome.test
theorem Digits.optionElim {f : α → ℤ} (h : Digits w a.src k f) (d : ℤ) :
    Digits w a.option.src (k+1) (fun x => x.elim d f) := by
  refine (Digits.by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (Digits.const d).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Codec.Emits.optionElim {f : α → C → ℤ} (h : c.Emits w a.src k f) :
    c.Emits w a.option.src (k+1) (fun x => x.elim 0 f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ _
    · cases h
    · rfl
  · refine zero.congr ?_
    rintro ⟨(_|x),h⟩ _
    · rfl
    · exact (h rfl).elim
theorem Codec.Easy.optionMap {f : α → β} (h : b.Easy w a.src k f) :
    b.option.Easy w a.option.src (k+1) (Option.map f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.some.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (const none).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Bit.sumElim {f : α → Bool} {g : β → Bool}
    (h : Bit w a.src k f) (i : Bit w b.src l g) :
    Bit w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun s => s.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · rfl
    · cases h
  · have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight := by
      rcases s with ⟨(x|y),h⟩
      · exact (h rfl).elim
      · rfl
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · exact (h rfl).elim
    · rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 515: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
variable {s : Scale}
namespace Starter
variable (A : Starter s)
public abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
public abbrev Guess (n : Index s) := A.Field n × A.Vec
variable (n : Index s)
public abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)
public def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩
public def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)
public def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0
private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt
private theorem codec_fast : (A.codec n).Fast (width s) (s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  exact (Nat.le_trans (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (((10 ^ 200) * 10 ^ 25)) + 1) + 1 + block s * (3 * fuel s + 1 + 1)) 1 { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 5 } 5 1 (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (((10 ^ 200) * 10 ^ 25)) + 1) + 1) (block s * (3 * fuel s + 1 + 1)) { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (((10 ^ 200) * 10 ^ 25)) + 1)) 1 { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (fuel s) (Nat.card (Slots n) * (s.B (((10 ^ 200) * 10 ^ 25)) + 1)) { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (Nat.card (Slots n)) (s.B (((10 ^ 200) * 10 ^ 25)) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 2 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 25))) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 25))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (block s * (3 * fuel s + 1 + 1)) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_mul s true (block s) (3 * fuel s + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 5 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.R_add s true (3 * fuel s + 1) 1 { n := 0, b := (10 ^ 200), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (3 * fuel s) 1 { n := 0, b := (10 ^ 200), t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 (fuel s) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 5 } { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 167) * ((10 ^ 200) * 10 ^ 168) + 1) * ((10 ^ 200) * 10 ^ 25)), t := 0, c := 6 } { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 5) * 10 ^ 100)))))
private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst
private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i
private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i
private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2
private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    exact (Nat.le_trans (BoundCore.R_add s true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1) + Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1)) 1 { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 10 } 10 1 (BoundCore.R_add s true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1)) (Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1)) { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } 1 9 (BoundCore.R_trans true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1)) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 170) * ((10 ^ 200) * 10 ^ 170) + 1) * ((10 ^ 200) * 10 ^ 20)), t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_mul s true (Nat.card (Slots n)) ((amountFuel s + 2) * (0 + 2) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 6 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))) (BoundCore.R_add s true ((amountFuel s + 2) * (0 + 2) + 1) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 5 } 5 1 (BoundCore.R_add s true ((amountFuel s + 2) * (0 + 2)) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 4 } 4 1 (BoundCore.R_mul s true (amountFuel s + 2) (0 + 2) { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_add s true (amountFuel s) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 170) * ((10 ^ 200) * 10 ^ 170) + 1) * ((10 ^ 200) * 10 ^ 20)), t := 0, c := 6 } { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (Nat.card (Slots n)) (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 9 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))) (BoundCore.R_add s true (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1)) 1 { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 8 } 8 1 (BoundCore.R_mul s true (Nat.card (Slots n)) (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 8 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))) (BoundCore.R_add s true (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (0 + (A.publicCodec.len + 3) * (0 + 0 + 3)) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 6 } 6 1 (BoundCore.R_add s true 0 ((A.publicCodec.len + 3) * (0 + 0 + 3)) { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 0 } 0 6 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 0 })) (BoundCore.R_mul s true (A.publicCodec.len + 3) (0 + 0 + 3) { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true A.publicCodec.len 3 { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_trans true A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (public_fast A).len_le (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 10)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + 0) 3 { n := 0, b := 0, t := 0, c := 0 } 0 3 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 11 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180)))))
  · simp only [z, Subtype.ext_iff]; rfl
private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (fun g => A.Ordered g.2) := by
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  rw [Nat.card_fin, Codec.len_option]
  exact (Nat.le_trans (BoundCore.R_mul s true (block s) (block s * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 13 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.R_add s true (block s * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1)) 1 { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 12 } 12 1 (BoundCore.R_mul s true (block s) (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 12 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.R_add s true (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1) 1 { n := 0, b := (10 ^ 200), t := 0, c := 11 } 11 1 (BoundCore.R_add s true (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 10 } 10 1 (BoundCore.R_add s true 0 ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) { n := 0, b := (10 ^ 200), t := 0, c := 0 } 0 10 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 })) (BoundCore.R_add s true ((1 + A.data.row.len + 3) * (0 + 0 + 3)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 9 } 9 1 (BoundCore.R_mul s true (1 + A.data.row.len + 3) (0 + 0 + 3) { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (1 + A.data.row.len) 3 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true 1 A.data.row.len { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true A.data.row.len (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) A.data.row_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + 0) 3 { n := 0, b := 0, t := 0, c := 0 } 0 3 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 175)) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 13 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180)))))
private theorem test_pure :
    Test (width s) (A.codec n).src (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    exact (Nat.le_trans (BoundCore.R_mul s true (block s) (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 8 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.R_add s true (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) + 1) 1 { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2)) 1 { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 6 } 6 1 (BoundCore.R_add s true 0 ((1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2)) { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 0 } 0 6 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 0 })) (BoundCore.R_mul s true (1 + A.data.key.len) ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 3 } (BoundCore.R_add s true 1 A.data.key.len { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true A.data.key.len (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) A.data.key_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_add s true ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0) 2 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true ((1 + A.data.row.len) * 0 + (fuel s + 1)) 0 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 0 (BoundCore.R_add s true ((1 + A.data.row.len) * 0) (fuel s + 1) { n := 0, b := (10 ^ 200), t := 0, c := 0 } 0 2 (BoundCore.R_mul s true (1 + A.data.row.len) 0 { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 0 } (BoundCore.R_add s true 1 A.data.row.len { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true A.data.row.len (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) A.data.row_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_add s true (fuel s) 1 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 }))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 2) * (10 ^ 200)), t := 0, c := 8 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180)))))
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)
private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (((10 ^ 200) * 10 ^ 60))) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (((10 ^ 200) * 10 ^ 50)))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (fuel s + 2) (fuel s + 3) { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 2 } (BoundCore.R_add s true (fuel s) 2 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (fuel s) 3 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 4 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))
      · exact A.data.exp_easy.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]; exact (Nat.le_trans (BoundCore.R_trans true (A.exp r).natAbs (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (A.data.exp_small r) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))
      · rw [extra]; exact (Nat.le_trans (BoundCore.R_trans true (A.exp r).natAbs (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (A.data.exp_small r) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))
    · rw [Fintype.card_option, Fintype.card_bool]
      exact (Nat.le_trans (BoundCore.R_add s true 2 1 { n := 0, b := 0, t := 0, c := 2 } 2 1 (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50)))))
  exact (A.data.charge_emits.sumElim hextra).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s) (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60))))))
private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  exact (Nat.le_trans (BoundCore.R_mul s true (block s) (0 + (s.B (((10 ^ 200) * 10 ^ 60)) + 1)) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.R_add s true 0 (s.B (((10 ^ 200) * 10 ^ 60)) + 1) { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 0 } 0 2 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 0 })) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 60))) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 145) * ((10 ^ 200) * 10 ^ 145) + 1) * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180)))))
theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)
private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.le_trans (BoundCore.R_mul s true (Nat.card (Slots n)) (amountFuel s) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 170) * ((10 ^ 200) * 10 ^ 170) + 1) * ((10 ^ 200) * 10 ^ 20)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180)))))
private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (((10 ^ 200) ^ 5)))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (by exact (Nat.le_trans (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) ((s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + 2) * (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + 3)) { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 180)), t := 0, c := 1 } 1 4 (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 180)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 180)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + 2) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + 3) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 2 } (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) 2 { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) 3 { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 180)), t := 0, c := 5 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))))))
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  exact (Nat.le_trans (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 1) + 1)) 1 { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 54 } 54 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 1) + 1) { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } 1 53 (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 1)) 1 { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 52 } 52 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 1) { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } 1 51 (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)))) 1 { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 50 } 50 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (Codec.Emits.zeroCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)))) { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } 1 49 (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 180))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 180))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 180), t := 0, c := 1 } { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) ((s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) * (Codec.Emits.evalCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 2) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } { n := 0, b := (((4 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 49 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.R_add s true ((s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) * (Codec.Emits.evalCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 2)) 1 { n := 0, b := (((4 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 48 } 48 1 (BoundCore.R_mul s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) (Codec.Emits.evalCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) + 2) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 3 } { n := 0, b := (((3 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 16 } (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) 2 { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (Codec.Emits.evalCost A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)))) 2 { n := 0, b := (((3 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 15 } 15 1 (BoundCore.R_mul s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) ((s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) * (A.publicCodec.len * (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 3)) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } { n := 0, b := (((2 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 15 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.R_mul s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) (A.publicCodec.len * (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 3) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 3 } { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 5 } (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) 2 { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (A.publicCodec.len * (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) 3 { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (A.publicCodec.len * (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2)) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 3 } 3 1 (BoundCore.R_mul s true A.publicCodec.len (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + 2) { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 3 } (BoundCore.R_trans true A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (public_fast A).len_le (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 10)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190)) + s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) 2 { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 190))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 190))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 190), t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((((10 ^ 200) * 10 ^ 190) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((3 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((3 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((4 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((4 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((5 * ((10 ^ 200) * 10 ^ 190)) * ((10 ^ 200) * 10 ^ 190) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 55 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 5))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 5)))))
private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10 ^ 200) ^ 5)) + block s * (2 * (0 + (fuel s + 1) + 6)) + 0) 1 { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (((10 ^ 200) ^ 5)) + block s * (2 * (0 + (fuel s + 1) + 6))) 0 { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 2 } 2 0 (BoundCore.R_add s true (s.B (((10 ^ 200) ^ 5))) (block s * (2 * (0 + (fuel s + 1) + 6))) { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) ^ 5))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 5))) (BoundCore.R_trans true (block s * (2 * (0 + (fuel s + 1) + 6))) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 6 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.R_mul s true (block s) (2 * (0 + (fuel s + 1) + 6)) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 6 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 150), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 150))) (BoundCore.R_mul s true 2 (0 + (fuel s + 1) + 6) { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 3 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_add s true (0 + (fuel s + 1)) 6 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true 0 (fuel s + 1) { n := 0, b := (10 ^ 200), t := 0, c := 0 } 0 2 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 })) (BoundCore.R_add s true (fuel s) 1 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 175) * ((10 ^ 200) * 10 ^ 175) + 1) * (10 ^ 200)), t := 0, c := 6 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 5) * 10 ^ 100)))))
private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp
theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => if_neg i.property),
    add_zero]
  exact Finset.sum_congr rfl fun i _ => if_pos i.property
private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => if_neg ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)
theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (((10 ^ 200) ^ 7))) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (by exact (Nat.le_trans (BoundCore.R_add s true (width s) 10 { n := 0, b := 1000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000)) (BoundCore.R_trans true 10 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 }) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.R_of_eq true 10 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 }) (BoundCore.v_lit s 10)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 10 } { n := 0, b := 1000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000, t := 0, c := 2 } { n := 0, b := 10000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 10000) (BoundCore.v s { n := 0, b := 10000, t := 0, c := 1 }) (BoundCore.v_B s 10000))))),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact (Nat.le_trans (BoundCore.R_pow s true (terminals n + s.B ((((10 ^ 200) ^ 5) * 10 ^ 100)) + 6) 4 { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 3 } (BoundCore.R_add s true (terminals n + s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) 6 { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (terminals n) (s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (terminals n) (BoundCore.v s { n := 0, b := ((((10 ^ 200) * 10 ^ 165) * ((10 ^ 200) * 10 ^ 165) + 1) * ((10 ^ 200) * 10 ^ 30)), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.R_mul s true (↑n + 1) (tape s) { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 } (BoundCore.R_add s true (↑n) 1 { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (↑n) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (Nat.le_of_lt n.isLt) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 160)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 160), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 30))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 30)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) * 10 ^ 165) * ((10 ^ 200) * 10 ^ 165) + 1) * ((10 ^ 200) * 10 ^ 30)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 5) * 10 ^ 100))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 5) * 10 ^ 100)))) (BoundCore.R_trans true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (4 * (((10 ^ 200) ^ 5) * 10 ^ 100)), t := 0, c := 81 } { n := 0, b := ((10 ^ 200) ^ 7), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 7))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 7), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 7)))))
end Starter
public structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S
namespace Stage
theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (((10 ^ 200) ^ 7)) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩
variable {A : Starter s} (E : Stage A)
public abbrev kit (n : Index s) := E.C.kit n
public abbrev gate := E.C.costGate
public def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)
public def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      ((2:ℝ) ^ A.temperature p * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)
theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by exact (Nat.le_trans (BoundCore.R_add s true (volume s) 2 { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } 1 1 (BoundCore.R_mul s true s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 2 } { n := 1, b := ((((10 ^ 101) - 5) * ((10 ^ 200) * 10 ^ 199)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false (volume s) (s.B 1) { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.R_mul s false s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99))))) (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))))))
public abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)
public def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
public def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)
public def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)
public def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)
theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv
theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

-- === MOD 516: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
variable {s : Scale}
public def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩
namespace Starter
variable (A : Starter s)
public abbrev Worker := A.Key × Index s
public def worker (j : A.Job) : A.Worker := (j.key, j.index)
public def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter
namespace Stage
variable {A : Starter s} (E : Stage A)
public abbrev Tile := Σ n, (E.kit n).R
public abbrev Color := Σ n, (E.kit n).K
public def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
public def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm
public def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst
public def position (t : E.Tile) := (E.label t).map Prod.snd
theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]
public def Anchor (t : E.Tile) := E.position t = some (first s)
public abbrev Raw := (A.Key × E.Tile) × A.Packet
public def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
public abbrev Row := {r // E.Allowed r}
public def key (r : E.Row) := r.val.1.1
public def tile (r : E.Row) := r.val.1.2
public def packet (r : E.Row) := r.val.2
public def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
public def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => if_neg h⟩
public def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)
theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl
theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this
private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl
theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    have hrows := Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e
    cases v; cases w; simp_all
variable {n : Index s}
private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => if_neg fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), if_pos ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => if_neg fun e => hc (hu c e)
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all
public abbrev Query (s : Scale) := Fin (tape s) × Bool
public abbrev Token (s : Scale) := Index s × Query s
public def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
public def address (t : E.Tile) := addressEmb _ (E.slot t)
public def vote (z a : Bool) : ℤ := if z = a then 1 else 0
public def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)
public def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum (M := ℤ) h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum (M := ℤ) h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    rw [Multiset.map_tab]
    change (Multiset.map (fun r => E.token r (k, b, z)) (Multiset.tab fun i => E.decorate j (f i))).sum = _
    rw [Multiset.map_tab, Multiset.sum_tab]
    apply Finset.sum_congr rfl
    intro a _
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
public def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp
public def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)
public def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)
public def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide
public abbrev roots := Jobs.total (fun r => E.root (E.tile r))
public abbrev Balanced := Bal (E.socket ∘ E.tile)
variable {V : Type} [Fintype V]
theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp
theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal
theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]
public abbrev Local := Socket E.Color ⊕ Token s
public def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)
public def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0
theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
  refine and_congr Iff.rfl (forall_congr' fun q => ?_)
  change (∑ i, E.token (g i) q) ≤ 0 ↔ (Multiset.map (fun r => E.token r q) (Multiset.tab g)).sum ≤ 0
  rw [Multiset.map_tab, Multiset.sum_tab]
theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end

-- === MOD 517: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
private lemma total_eq {X M : Type} [AddCommMonoid M] (q : X → M) (m : Multiset X) :
    Jobs.total q m = (m.map q).sum := rfl
private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  change ((Multiset.tab f).map q).sum c = ((Multiset.tab f).map (fun r => q r c)).sum
  simp [Multiset.sum_tab, Finset.sum_apply]
private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [total_eq, Multiset.map_tab, Multiset.sum_tab, Finset.sum_add_distrib, Finset.mul_sum]
namespace Stage
variable {s : Scale} {A : Starter s} (E : Stage A)
public def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0
public def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0
public def fee (t : E.Tile) := (E.kit t.1).charge t.2
public def score (t : E.Tile) := (E.kit t.1).wt t.2
public def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot
public abbrev aggregate := Jobs.aggregate E.emit
variable (p : A.Profile) (v : Jobs.Choices E.State p)
theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)
theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))
theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl
theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl
local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance
public abbrev Small := Option E.C.D
public abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)
public def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))
public def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit
public def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))
public def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0
public abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2
theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact (Nat.le_trans (BoundCore.R_mul s true (volume s) (s.B 1) { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.R_mul s true s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 99))))) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := ((((10 ^ 101) - 5) * ((10 ^ 200) * 10 ^ 199)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1), t := 0, c := 1 } { n := 1, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B (peak - gap / 10)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B (peak - gap / 10)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)))))))
public def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat
theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl
private lemma fiber_eq {X K : Type} (f : X → K) (m : Multiset X) (k : K) :
    Jobs.fiber f m k = m.filter (fun x => f x = k) := by
  simp only [Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  induction m using Multiset.induction_on with
  | empty => simp [total_eq, fiber_eq]
  | cons r m ih =>
    simp only [total_eq, fiber_eq, Multiset.map_cons, Multiset.sum_cons,
      Multiset.filter_cons, perWorker] at ih ⊢
    by_cases h : E.tag r = w <;> simp [h, Ne.symm, eq_comm, ih]
private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  induction m using Multiset.induction_on with
  | empty => simp [roots, total_eq, fiber_eq]
  | cons r m ih =>
    simp only [roots, total_eq, fiber_eq, Multiset.map_cons, Multiset.sum_cons,
      Multiset.filter_cons, perKey, postAt_apply] at ih ⊢
    by_cases hw : E.tag r = w
    · rw [if_pos hw, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, if_pos (by simp [← hw, tag])]
      linarith
    · rw [if_neg hw, zero_add]
      by_cases hk : w.1 = E.key r
      · rw [if_pos hk]
        linarith [E.root_nonneg (E.tile r)]
      · rw [if_neg hk, zero_add]
        exact ih
theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))
theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]
private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, total_eq, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all
theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩
theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl
theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩
theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]
theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩
theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _
open Codec
public abbrev w (s : Scale) := s.B 30000
public abbrev budget (s : Scale) := s.B (((10 ^ 200) ^ 3))
public abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec
public abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed
public abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))
public abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))
public abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))
private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (Nat.clog 2 (Nat.card X) + 3) 3 { n := 0, b := 20000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (Nat.clog 2 (Nat.card X)) 3 { n := 0, b := 20000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (Nat.clog 2 (Nat.card X)) (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) hlen (BoundCore.R_of_eq true (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 20000, t := 0, c := 6 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)))))
private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.le_trans (BoundCore.L_mul s true (packetLimit s) (2 ^ s.B 10100) { n := 0, b := 10100, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (packetLimit s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 10100, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 160))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) } { n := 0, b := 10100, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (s.B 10100) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 10100, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B 10100) (BoundCore.v s { n := 0, b := 10100, t := 0, c := 1 }) (BoundCore.v_B s 10100)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 10100, t := 0, c := 2 } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000)))))
private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))
private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  exact (Nat.le_trans (BoundCore.R_trans true (tiny E.Tile).len (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (tile_fast E).len_le (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (Nat.le_max_right 4 (w s)) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)))))
private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (Nat.le_trans (BoundCore.R_add s true (Nat.card E.C.D) 1 { n := 0, b := 1, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (Nat.card E.C.D) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) E.C.dim (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 2 } { n := 0, b := 2, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))))
private theorem query_card : Fintype.card (Query s) ≤ s.B (((10 ^ 200) * 10 ^ 40)) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (Nat.le_trans (BoundCore.R_mul s true (tape s) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 30))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 30))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 30), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 40), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 40))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 40), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 40)))))
private theorem widen : width s ≤ w s := by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000)) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000))))
private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 160))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 160))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 160) } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))))))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact (Nat.le_trans (BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 2 })) (small_card E) (BoundCore.R_of_eq true (s.B 2) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 2 })) (BoundCore.L_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := 2 } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))))))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Fintype.card (Query s)) (s.B (((10 ^ 200) * 10 ^ 40))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((10 ^ 200) * 10 ^ 40) })) query_card (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 40))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((10 ^ 200) * 10 ^ 40) })) (BoundCore.L_B s ((10 ^ 200) * 10 ^ 40)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((10 ^ 200) * 10 ^ 40) } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))))))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.B (((10 ^ 200) * 10 ^ 10)) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5))) 5 { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true 3 (s.B (((10 ^ 200) * 10 ^ 10)) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 10))) (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5) { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 10))) (BoundCore.R_trans true (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 61 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_add s true (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5))) 5 { n := 0, b := (10 ^ 200), t := 0, c := 60 } 60 1 (BoundCore.R_mul s true 3 (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 20 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B 21000) (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 19 (BoundCore.R_trans true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1))) 5 { n := 0, b := (10 ^ 200), t := 0, c := 18 } 18 1 (BoundCore.R_mul s true 3 (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 6 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (fuel s) (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 5 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (fuel s + s.B 21000 + 1) (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) { n := 0, b := (10 ^ 200), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (fuel s + s.B 21000) 1 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B 21000) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 19 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_add s true (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1))) 5 { n := 0, b := 21000, t := 0, c := 18 } 18 1 (BoundCore.R_mul s true 3 (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 21000, t := 0, c := 6 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B 21000 + s.B 21000 + 1) (s.B 21000 + s.B 21000 + 1) { n := 0, b := 21000, t := 0, c := 3 } 3 3 (BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 { n := 0, b := 21000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B 21000) (s.B 21000) { n := 0, b := 21000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 { n := 0, b := 21000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B 21000) (s.B 21000) { n := 0, b := 21000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 19 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 61 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 7 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))))))
private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + 0 + 1 + (0 + (0 + 0 + 1) + 1)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (fuel s + 0 + 1) (0 + (0 + 0 + 1) + 1) { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s + 0) 1 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_add s true (fuel s) 0 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 0 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (0 + (0 + 0 + 1) + 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_add s true (0 + (0 + 0 + 1)) 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 (0 + 0 + 1) { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_add s true (0 + 0) 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 4 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))))))
private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (((10 ^ 200) * 10 ^ 25)) + 1 + (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1)) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (((10 ^ 200) * 10 ^ 25)) + 1) (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 } 3 4 (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (((10 ^ 200) * 10 ^ 25))) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s + s.B 21000 + 1) (s.B (((10 ^ 200) * 10 ^ 25))) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s + s.B 21000 + 1) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_add s true (fuel s + s.B 21000) 1 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B 21000) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 25)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + 1 + 1 + A.packetCodec.len * (0 + 2)) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (0 + 1 + 1) (A.packetCodec.len * (0 + 2)) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (0 + 1 + 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_add s true (0 + 1) 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true A.packetCodec.len (0 + 2) { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_trans true A.packetCodec.len (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (Starter.packet_fast A).len_le (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 25))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 25)))) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 25), t := 0, c := 8 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3)))))
private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst
private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd
private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd
private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor
private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f
private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f
private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 50))) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (1 + amountFuel s + 0) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (1 + amountFuel s) 0 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 2 } 2 0 (BoundCore.R_add s true 1 (amountFuel s) { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20)))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))
private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 100))) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (((10 ^ 200) * 10 ^ 70)) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (((10 ^ 200) * 10 ^ 60)) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (Nat.le_trans (BoundCore.L_mul s true a.natAbs (E.post r A.hot).natAbs { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 } 0 2 (BoundCore.R_trans true a.natAbs (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 })) (BoundCore.R_trans true a.natAbs 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) this (BoundCore.L_lit_hi s 1 0 (Eq.refl true))) (BoundCore.R_two true (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 }) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 }))) (BoundCore.R_trans true (E.post r A.hot).natAbs (2 ^ (s.B (((10 ^ 200) * 10 ^ 50)) + s.B (((10 ^ 200) * 10 ^ 50)))) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 })) (Emits.bound_two (post_emits E) r A.hot) (BoundCore.L_pow s true 2 (s.B (((10 ^ 200) * 10 ^ 50)) + s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 50))) (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (((10 ^ 200) * 10 ^ 60))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60))))))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (((10 ^ 200) * 10 ^ 70)) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact (Nat.le_trans (BoundCore.R_trans true ((E.fee (E.tile r) d).natAbs + (a * E.post r A.hot).natAbs) (Nat.pow 2 ((BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 })) (BoundCore.L_add (E.fee (E.tile r) d).natAbs (a * E.post r A.hot).natAbs (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_trans true (E.fee (E.tile r) d).natAbs (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 })) (BoundCore.R_trans true (E.fee (E.tile r) d).natAbs (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (hf (E.tile r)) (BoundCore.L_pow s true 2 (s.B 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (a * E.post r A.hot).natAbs (2 ^ s.B (((10 ^ 200) * 10 ^ 60))) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 })) (hm r) (BoundCore.L_pow s true 2 (s.B (((10 ^ 200) * 10 ^ 60))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }).add 1) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) 1 { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } 1 1 (Nat.le_refl (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (((10 ^ 200) * 10 ^ 70))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 70))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 70))))))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact (Nat.le_trans (BoundCore.R_mul s true (s.B (((10 ^ 200) * 10 ^ 70)) + 2) (1 + (s.B (((10 ^ 200) * 10 ^ 60)) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0 + 3 * (s.B (((10 ^ 200) * 10 ^ 60)) + 2)) + 2) { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 2 } { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 16 } (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 70))) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 70))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 70))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + (s.B (((10 ^ 200) * 10 ^ 60)) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0 + 3 * (s.B (((10 ^ 200) * 10 ^ 60)) + 2))) 2 { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 15 } 15 1 (BoundCore.R_add s true 1 ((s.B (((10 ^ 200) * 10 ^ 60)) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0 + 3 * (s.B (((10 ^ 200) * 10 ^ 60)) + 2))) { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 1 } 1 14 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B (((10 ^ 200) * 10 ^ 60)) + 2) (0 + Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0 + 3 * (s.B (((10 ^ 200) * 10 ^ 60)) + 2)) { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 7 } (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 60))) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0) (3 * (s.B (((10 ^ 200) * 10 ^ 60)) + 2)) { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } 1 6 (BoundCore.R_trans true (0 + Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0) (BoundCore.v s { n := 0, b := ((300000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 12 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_add s true 0 (Emits.evalCost A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 50))) 0) { n := 0, b := ((300000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 0 } 0 12 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((300000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((300000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 0 })) (BoundCore.R_mul s true (s.B (((10 ^ 200) * 10 ^ 50))) ((s.B (((10 ^ 200) * 10 ^ 50)) + s.B (((10 ^ 200) * 10 ^ 50)) + 2) * (A.publicCodec.len * (0 + s.B (((10 ^ 200) * 10 ^ 50)) + 2) + s.B (((10 ^ 200) * 10 ^ 50)) + 3)) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } { n := 0, b := ((200000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 12 } (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))) (BoundCore.R_mul s true (s.B (((10 ^ 200) * 10 ^ 50)) + s.B (((10 ^ 200) * 10 ^ 50)) + 2) (A.publicCodec.len * (0 + s.B (((10 ^ 200) * 10 ^ 50)) + 2) + s.B (((10 ^ 200) * 10 ^ 50)) + 3) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 3 } { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 4 } (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 50)) + s.B (((10 ^ 200) * 10 ^ 50))) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 50))) (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (A.publicCodec.len * (0 + s.B (((10 ^ 200) * 10 ^ 50)) + 2) + s.B (((10 ^ 200) * 10 ^ 50))) 3 { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (A.publicCodec.len * (0 + s.B (((10 ^ 200) * 10 ^ 50)) + 2)) (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 2 } 2 1 (BoundCore.R_mul s true A.publicCodec.len (0 + s.B (((10 ^ 200) * 10 ^ 50)) + 2) { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 } (BoundCore.R_trans true A.publicCodec.len (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (Starter.public_fast A).len_le (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 10))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 10)))) (BoundCore.R_add s true (0 + s.B (((10 ^ 200) * 10 ^ 50))) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 } 0 1 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 0 })) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((100000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((300000000000000000000 * (10 ^ 20) + 1) * ((10 ^ 200) * 10 ^ 10)), t := 0, c := 12 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true 3 (s.B (((10 ^ 200) * 10 ^ 60)) + 2) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 60))) 2 { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (2 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10000000002 * ((10 ^ 200) * 10 ^ 60)), t := 0, c := 32 } { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 100))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 100)))))
private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 100))) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by exact (Nat.le_trans (BoundCore.L_pow s true 2 (s.B (((10 ^ 200) * 10 ^ 70))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 70))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 70)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (((10 ^ 200) * 10 ^ 100))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 100))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 100)))))))
  · rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (small_card E) (BoundCore.R_of_eq true (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 2, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 100))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 100)))))
private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide
private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 50))) E.ballot := by
  refine .dense ?_ ?_ (by exact (Nat.le_trans (BoundCore.R_trans true (Fintype.card (Query s)) (s.B (((10 ^ 200) * 10 ^ 40))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 40), t := 0, c := 1 }) query_card (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 40))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 40), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 40)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 40), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact (Nat.le_trans (BoundCore.R_add s true (tiny E.Tile).len 1 { n := 0, b := 21000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (tiny E.Tile).len (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (tile_fast E).len_le (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 2 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (Nat.le_max_right 4 (w s)) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)))))
    · rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50)))))
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide
private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 50))) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all
private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 60))) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact (Nat.le_trans (BoundCore.R_add s true (4 * (1 + 1)) (s.B (((10 ^ 200) * 10 ^ 50))) { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (4 * (1 + 1)) (BoundCore.v s { n := 0, b := 0, t := 0, c := 8 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.R_mul s true 4 (1 + 1) { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit s 4)) (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 8 } { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60)))))
private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (((10 ^ 200) * 10 ^ 60))) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all
private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 50))) (s.B (((10 ^ 200) * 10 ^ 100)) + (1 + s.B (((10 ^ 200) * 10 ^ 60)))) { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 50))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 50))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 50), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 100))) (1 + s.B (((10 ^ 200) * 10 ^ 60))) { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 100))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 100))) (BoundCore.R_trans true (1 + s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.R_add s true 1 (s.B (((10 ^ 200) * 10 ^ 60))) { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 60))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 60)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 60), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))))))
private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (((10 ^ 200) * 10 ^ 20))) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card X) (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) hc (BoundCore.R_of_eq true (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 2, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200) + 0) 1 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200)) 0 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 0 (BoundCore.R_add s true (s.L * (0 + 2)) (s.B (10 ^ 200)) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.L * (0 + 2)) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_mul s true s.L (0 + 2) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20)))))
private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.le_trans (BoundCore.R_trans true A.cap (s.N * s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) A.small.cap (BoundCore.L_mul s true s.N (s.B (peak + 10 ^ 20)) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true (s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((((10 ^ 200) ^ 2) * 10 ^ 90) * (((10 ^ 200) ^ 2) * 10 ^ 90) + 1) * (10 ^ 20)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((((10 ^ 200) ^ 2) * 10 ^ 90) * (((10 ^ 200) ^ 2) * 10 ^ 90) + 1) * (10 ^ 20)) })) (BoundCore.L_B s (((((10 ^ 200) ^ 2) * 10 ^ 90) * (((10 ^ 200) ^ 2) * 10 ^ 90) + 1) * (10 ^ 20)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((((10 ^ 200) ^ 2) * 10 ^ 90) * (((10 ^ 200) ^ 2) * 10 ^ 90) + 1) * (10 ^ 20)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.le_trans (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact (Nat.le_trans (BoundCore.L_mul s true 3 (s.N * s.B (peak - gap)) { n := 0, b := 1000000, t := 0, c := 1 } 1 2 (BoundCore.R_trans true 3 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_lit_hi s 3 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_mul s true s.N (s.B (peak - gap)) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true (s.B (peak - gap)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (peak - gap)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)) })) (BoundCore.L_B s (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 100)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact (Nat.le_trans (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))))))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (Nat.le_trans (BoundCore.R_add s true 2 1 { n := 0, b := 0, t := 0, c := 2 } 2 1 (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 2, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))))
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (((10 ^ 200) * 10 ^ 20))) (s.B (((10 ^ 200) * 10 ^ 20)) + 0) { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B (((10 ^ 200) * 10 ^ 20))) { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20)))) (BoundCore.R_add s true (s.B (((10 ^ 200) * 10 ^ 20))) 0 { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 } 1 0 (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 20))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 20))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 0 })))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 20), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))))))
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by exact (Nat.le_trans (BoundCore.L_pow s true 2 (s.B (((10 ^ 200) * 10 ^ 70))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 70))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 70)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 70), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (((10 ^ 200) ^ 3))) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3)))))))
    exp_easy := he.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10 ^ 200) * 10 ^ 100))) (BoundCore.v s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) * 10 ^ 100))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * 10 ^ 100), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))))))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩
end Stage
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end

-- === MOD 518: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
variable {I V : Type}
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dif_pos hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)
namespace Parent
variable {M : ℕ}
public abbrev Label (M : ℕ) := Fin M × Port
public def depth (c : Label M) : ℕ := c.1.val
public def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)
public def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)
variable {G : Map V} {root : V → Bool} {p : V → Label M}
public inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)
theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl
theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e
theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩
theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm
theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)
theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)
theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)
theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))
  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩
public abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2
public def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2
public instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance
theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]
theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)
theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))
public def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0
public def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i
variable {s wt : V → ℕ}
theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl
theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)
theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, if_pos hc] at single
  exact single.trans (Nat.le_add_left ..)
theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v
public def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0
public def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i
theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (if_pos e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])
variable {n : V → ℕ}
theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v
theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega
theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, if_neg hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, if_pos hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega
theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er
  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt
public abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u
theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)
variable {t u : ℕ}
public def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
public def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i
public def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2
public def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)
theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩
theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2
theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))
public def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v
public def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩
end Parent
end Separator
theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 519: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorProgress ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
variable {V I : Type}
public structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v
theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _
theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]; exact Relation.ReflTransGen.refl
variable [DecidableEq I] [Fintype V]
public def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0
public def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0
variable {G : Map V} {n p : V → I}
theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩
theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => if_neg (not_exists.mp hn d)
  omega
variable [Fintype I]
public def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j
public def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i
public structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i
variable {f : I → I} {Q : ℕ}
theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi
theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y
    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩
theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [if_pos hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]
theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)
theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp
theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]
theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]
theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1
theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl
theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add
  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp
theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [if_pos ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [if_neg ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega
omit [DecidableEq I] in
private theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]
theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]
  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)
theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp
theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [if_neg e, add_zero]
    split <;> omega
theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [if_neg hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, if_neg hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le
  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega
private theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega
theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)
  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 520: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorDecision ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
public abbrev Trial := Fin 1024
variable {M : ℕ}
public def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
section histogram
variable (w : Fin M → ℕ)
public def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0
theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega
theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega
theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => if_neg (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi
theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => if_pos (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega
public def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose
theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩
theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega
end histogram
public def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]
public abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)
theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
public def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
public def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j
public def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)
theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)
variable {G p Q} {f : Fin M → Fin M}
theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]
theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega
theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)
theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 521: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorBlock ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
namespace Block
variable {M : ℕ} {V A : Type}
public def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩
theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]
variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩
section aggregate
variable {B : ℕ} (S : SumScheme M B)
public def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)
public def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)
theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩
variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i
theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate
public structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop
variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
public def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s
public def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0
public def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)
public abbrev Label (A St : Type) := A × (St → S.alphabet)
public def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))
public def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)
variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]
theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s
variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dif_pos e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dif_neg e]
    exact h₀ok i
variable (S)
theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v
end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 522: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorRound ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Round
open Function Finset
variable {M : ℕ}
public abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
public def volOf (a : Header M) : ℕ := a.2.1.val
public def degOf (a : Header M) : ℕ := a.2.2.1.val
public def targetsOf (a : Header M) := a.2.2.2
public def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a
public abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)
public abbrev Stat := Option DartStat
public abbrev less (k : Trial) : DartStat := some (.inl k)
public abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
public abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))
public def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j
open Classical in
public def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0
public def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1
public def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)
public abbrev total := Block.tot (system M Q) G p (h ∘ p)
theorem totalVol (i) : total G p Q h i none = vol p i := rfl
open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl
theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]
theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl
theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [if_pos]; rfl
  · exact fun _ _ e => by rw [if_neg]; exact e
theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [if_neg]; exact fun e => hj e.1
theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl
theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
public abbrev sums (M : ℕ) := Parent.sumScheme M 4
public abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat
public def merge (r : Label M) : Fin M := r.1.1
public def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)
variable {G p}
public def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)
variable {n : V → Fin M}
theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)
theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩
theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]
public def expn := 1028 + 30 * 3074
theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)
end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 523: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
public abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}
public def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)
public def key (r : Label M t) := r.1 (Fin.last t)
variable {V : Type} [Fintype V]
public def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)
variable (G : Map V) (n : V → Fin M)
theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by
    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK
public def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2
theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)
end Separator
open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD 524: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
public structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)
public structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ
variable {σ α β I : Type}
public structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)
public structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x
public structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P
public structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))
namespace Budget
variable (b : Budget) {n m : ℕ}
theorem pow' (n : ℕ) {k} (hk : k ≤ 32) : b.fuel n ^ k ≤ b.fuel (n+1) :=
  le_trans (Nat.pow_le_pow_right (by have := b.big n; omega) hk) (b.pow n)
theorem jump (n) : 4096 * b.fuel n ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (b.big n)
  _ ≤ _ := b.pow' n (by decide)
theorem mono : Monotone b.fuel :=
  monotone_nat_of_le_succ fun n => by have := b.jump n; omega
theorem base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)
theorem left (n m) : b.fuel n ≤ b.fuel (max n m) := b.mono (le_max_left ..)
theorem right (n m) : b.fuel m ≤ b.fuel (max n m) := b.mono (le_max_right ..)
theorem add_two (n m) :
    b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m + 1) := by
  have := b.jump (max n m)
  have := b.left n m
  have := b.right n m
  have := b.big n
  omega
theorem add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l) + 1) := by
  have := b.jump (max n (max m l))
  have := b.left n (max m l)
  have := b.right n (max m l)
  have := b.left m l
  have := b.right m l
  have := b.big n
  omega
theorem square (n) : 4096 * b.fuel n ≤ b.fuel n ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (b.big n)
theorem repeat_cost {n k l} (hk : k ≤ b.fuel n) (hl : l ≤ b.fuel n ^ 2) :
    k * l ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ (2+1) := by rw [pow_succ, mul_comm _ (b.fuel n)]; exact Nat.mul_le_mul hk hl
  _ ≤ _ := b.pow' n (by decide)
theorem repeats (n) {k} (hk : k ≤ b.fuel 0) :
    k * (b.fuel n + 1) ≤ b.fuel (n+1) :=
  b.repeat_cost (hk.trans (b.base n)) (by have := b.big n; have := b.square n; omega)
end Budget
variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}
namespace Recognize
theorem mono (h : Recognize b n c) (le : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono le)⟩
theorem prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) :=
  ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩
theorem array [Finite I] (h : Recognize b n c) (hI : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats _ hI)⟩
end Recognize
variable {P Q : σ → Prop}
namespace Query
theorem const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩
theorem mono (h : Query S n P) (le : n ≤ m) : Query S m P :=
  ⟨h.test.mono (S.b.mono le)⟩
theorem congr (h : Query S n P) (he : ∀ s, P s ↔ Q s) : Query S n Q :=
  ⟨h.test.congr he⟩
theorem not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩
theorem and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩
theorem or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩
theorem imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp g.test).mono (S.b.add_two ..)⟩
variable [Finite I] {R : I → σ → Prop}
theorem all (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∀ i, R i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
theorem ex (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∃ i, R i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
end Query
namespace Access
variable {x y : σ → α}
theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.mono le), h.easy.mono (S.b.mono le)⟩
theorem prod {z : σ → β} (h : Access S n c x) (g : Access S m d z) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s, z s)) := by
  have add := S.b.add_two n m
  exact ⟨by rw [Codec.len_prod]; exact (Nat.add_le_add h.len g.len).trans (by omega),
    (h.easy.mono (by omega)).prod (g.easy.mono (by omega))⟩
theorem fst {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n c (fun s => (z s).1) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.fst⟩
theorem snd {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n d (fun s => (z s).2) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.snd⟩
theorem get [Finite I] {z : σ → I → α}
    (h : Access S n (Codec.pi fun _ : I => c) z) (i : I) :
    Access S n c (fun s => z s i) := by
  refine ⟨le_trans ?_ h.len, h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i, j⟩) (fun _ _ he => congrArg (fun z => z.2) he)
theorem eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  refine ⟨(h.easy.eq g.easy).mono (S.b.repeat_cost (h.len.trans (S.b.left n m)) ?_)⟩
  have := S.b.left n m
  have := S.b.right n m
  have := S.b.big n
  have := S.b.square (max n m)
  omega
theorem eq_const (h : Access S n c x) (a : α) :
    Query S (n+1) (fun s => x s = a) := by
  refine ⟨(h.easy.eq_const a).mono (S.b.repeat_cost h.len ?_)⟩
  have := S.b.big n
  have := S.b.square n
  omega
theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.mono (by omega)), (Codec.Easy.ite h.test g.easy f.easy).mono (S.b.add_three ..)⟩
end Access
namespace Amount
variable {x y : σ → ℕ}
theorem const (k : ℕ) (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S 0 (fun _ => k) :=
  ⟨fun _ => hk, .const _⟩
theorem tiny (k : ℕ) (hk : k ≤ 4096 := by decide) : Amount S 0 (fun _ => k) :=
  const k ((hk.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)
theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.mono le)),
    h.digits.mono (S.b.mono le)⟩
theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (max n (max m l) + 1) (fun s => if P s then x s else y s) := by
  refine ⟨fun s => ?_, ?_⟩
  · split
    · exact (g.mono (by omega)).bound s
    · exact (f.mono (by omega)).bound s
  · exact ((Digits.ite h.test g.digits f.digits).mono (S.b.add_three ..)).congr
      (fun s => by cases Decidable.em (P s) <;> simp [*])
end Amount
public class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)
variable [Numeric]
theorem Access.val {k} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) :=
  Numeric.val h
namespace Amount
variable {x y : σ → ℕ}
theorem scale (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) :=
  Numeric.scale h hk
theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) :=
  Numeric.add (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) :=
  Numeric.lt (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) :=
  Numeric.le (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s = y s) :=
  Numeric.eq (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
end Amount
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 525: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
public abbrev port := Codec.fin 4
public structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)
theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)
theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le
public abbrev label (M : ℕ) := (Codec.fin M).prod port
public abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)
public abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))
public abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
public abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))
public abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)
public abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)
variable [Numeric]
theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))
  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)
theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩
theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)
theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)
theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩
theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val
theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))
theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))
theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)
theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))
theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))
  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)
theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps
end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 526: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Graded
namespace Separator.Fast
variable [Numeric]
theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _
    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel
variable (s : Scale)
public abbrev base := (10:ℕ)^24
public def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (Nat.le_trans (BoundCore.R_of_eq true 4096 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4096 }) (BoundCore.v_lit s 4096)) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4096 } { n := 0, b := 1000000000000000000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := 1000000000000000000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000000000000000000))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]
omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]
public abbrev Q := s.B ((((10 ^ 200) ^ 4) * 10 ^ 102))
public abbrev depth := ((((10 ^ 200) ^ 4) * 10 ^ 105)) * s.T
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (Nat.le_trans (BoundCore.R_mul s true 2 s.mesoShrink { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B (2 * gap)) (BoundCore.v s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 1 }) (BoundCore.v_B s (2 * (((10 ^ 200) ^ 4) * 10 ^ 100))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * 10 ^ 100)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 102), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 4) * 10 ^ 102))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * 10 ^ 102), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 4) * 10 ^ 102)))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (Nat.le_trans (BoundCore.L_mul s true 4 (Q s) { n := 0, b := 0, t := 1, c := 1 } 1 (((10 ^ 200) ^ 4) * 10 ^ 102) (BoundCore.R_trans true 4 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 })) (BoundCore.L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 102))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 102) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 102)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((((10 ^ 200) ^ 2) * 10 ^ 51) * (((10 ^ 200) ^ 2) * 10 ^ 51) + 1) } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 105) } (Eq.refl true)))) (BoundCore.L_pow s false 2 (depth s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 105) } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false ((((10 ^ 200) ^ 4) * 10 ^ 105)) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * 10 ^ 105) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq false (((10 ^ 200) ^ 4) * 10 ^ 105) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * 10 ^ 105) }) (BoundCore.v_lit s _)) (BoundCore.R_of_eq false s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by
    have h1 : 1025 ^ (4096 * depth s) ≤ 2 ^ (45056 * depth s) := by
      calc 1025 ^ (4096 * depth s) ≤ (2 ^ 11) ^ (4096 * depth s) :=
            Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (45056 * depth s) := by rw [← Nat.pow_mul, ← Nat.mul_assoc]
    have h2 : Q s * 4 + 1 ≤ 2 ^ (depth s + 1) := by
      have hp : 1 ≤ 4 * Q s := Nat.mul_pos (by decide) (s.B_pos _)
      calc Q s * 4 + 1 = 4 * Q s + 1 := by omega
        _ ≤ 4 * Q s * 2 := by omega
        _ ≤ 2 ^ depth s * 2 := Nat.mul_le_mul_right 2 hb
        _ = 2 ^ (depth s + 1) := (Nat.pow_succ ..).symm
    have h3 : 45056 * depth s + (depth s + 1) ≤ ((10 ^ 200) ^ 4 * 10 ^ 150) * s.T := by
      have ht : 1 ≤ s.T := s.T_pos
      have hd : 1 ≤ depth s := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))) s.T_pos
      have hc : 45058 * ((10 ^ 200) ^ 4 * 10 ^ 105) ≤ (10 ^ 200) ^ 4 * 10 ^ 150 := by
        have h45 : 45058 ≤ 10 ^ 45 :=
          Nat.le_trans (show 45058 ≤ 10 ^ 5 by rw [show (10 : ℕ) ^ 5 = 100000 by rfl]; omega)
            (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 45))
        rw [show (10 : ℕ) ^ 150 = 10 ^ 105 * 10 ^ 45 by rw [← Nat.pow_add], ← Nat.mul_assoc]
        calc 45058 * ((10 ^ 200) ^ 4 * 10 ^ 105)
            = ((10 ^ 200) ^ 4 * 10 ^ 105) * 45058 := Nat.mul_comm _ _
          _ ≤ ((10 ^ 200) ^ 4 * 10 ^ 105) * 10 ^ 45 := Nat.mul_le_mul_left _ h45
      calc 45056 * depth s + (depth s + 1)
          ≤ 45058 * depth s := by omega
        _ = (45058 * ((10 ^ 200) ^ 4 * 10 ^ 105)) * s.T := by unfold depth; simp only [Nat.mul_assoc]
        _ ≤ ((10 ^ 200) ^ 4 * 10 ^ 150) * s.T := Nat.mul_le_mul_right _ hc
    calc 1025 ^ (4096 * depth s) * (Q s * 4 + 1)
        ≤ 2 ^ (45056 * depth s) * 2 ^ (depth s + 1) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (45056 * depth s + (depth s + 1)) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ (((10 ^ 200) ^ 4 * 10 ^ 150) * s.T) := Nat.pow_le_pow_right (by decide) h3
      _ = s.mesoSize := (s.B_eq _).symm
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (base * 32 ^ 34)) (BoundCore.v s { n := 0, b := ((14965776766268445882405732 * (10 ^ 26) + 68701473812127674924007424) * (10 ^ 24)), t := 0, c := 1 }) (BoundCore.v_B s ((14965776766268445882405732 * (10 ^ 26) + 68701473812127674924007424) * (10 ^ 24)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((14965776766268445882405732 * (10 ^ 26) + 68701473812127674924007424) * (10 ^ 24)), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100)))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.R_trans true (4 * s.mesoNames + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 3 })) (BoundCore.L_add (4 * s.mesoNames) 1 (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 2 }) (BoundCore.L_mul s true 4 s.mesoNames { n := 0, b := 100000000000000000000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true 4 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 1 })) (BoundCore.L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 100000000000000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (s.B (10 ^ 20)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 100000000000000000000, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 1 }) (BoundCore.v_B s 100000000000000000000)))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 2 })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 100000000000000000000, t := 0, c := 2 } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 3 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 2 }) 1 { n := 0, b := 100000000000000000000, t := 0, c := 2 } 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 100000000000000000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 100000000000000000000, t := 0, c := 3 } { n := 0, b := 1000000000000000000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B base) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000000000000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := 1000000000000000000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000000000000000000)))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.L_mul s true 1024 (Q s) { n := 0, b := 0, t := 1, c := 1 } 1 (((10 ^ 200) ^ 4) * 10 ^ 102) (BoundCore.R_trans true 1024 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 })) (BoundCore.L_lit_hi s 1024 10 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 10 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 4) * 10 ^ 102))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 102) })) (BoundCore.L_B s (((10 ^ 200) ^ 4) * 10 ^ 102)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((((10 ^ 200) ^ 2) * 10 ^ 51) * (((10 ^ 200) ^ 2) * 10 ^ 51) + 1) } { n := 0, b := 1000000000000000000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B base) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000000000000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := 1000000000000000000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000000000000000000)))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.R_add s true (4096 * depth s) 1 { n := 0, b := 0, t := 1, c := (4096 * (((10 ^ 200) ^ 4) * 10 ^ 105)) } (4096 * (((10 ^ 200) ^ 4) * 10 ^ 105)) 1 (BoundCore.R_mul s true 4096 (depth s) { n := 0, b := 0, t := 0, c := 4096 } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * 10 ^ 105) } (BoundCore.R_of_eq true 4096 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4096 }) (BoundCore.v_lit s 4096)) (BoundCore.R_mul s true ((((10 ^ 200) ^ 4) * 10 ^ 105)) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * 10 ^ 105) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (((10 ^ 200) ^ 4) * 10 ^ 105) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * 10 ^ 105) }) (BoundCore.v_lit s _)) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((4096 * (((10 ^ 200) ^ 2) * 10 ^ 51)) * (((10 ^ 200) ^ 2) * 10 ^ 54) + 1) } { n := 0, b := 1000000000000000000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := 1000000000000000000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000000000000000000))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩
end Separator.Fast
theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 527: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)
theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits
theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩
  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 528: OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD 529: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open Classical
variable {X Z : Type}
public def ind (P : Prop) : ℂ := if P then 1 else 0
@[simp]  theorem ind_true : ind True = 1 := by simp [ind]
@[simp]  theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]
theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]
theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm
theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm
public def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')
public structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'
public def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok
public structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)
public instance {X : Type} {L : Layout Tensor.Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Tensor.Plane} {ε : ℝ} {R : ℕ} (A : Amplifier L Y r w W ε R) : Fintype A.U := A.finU
public instance {X : Type} {L : Layout Tensor.Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Tensor.Plane} {ε : ℝ} {R : ℕ} (A : Amplifier L Y r w W ε R) : Fintype A.H := A.finH
public instance {X : Type} {L : Layout Tensor.Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Tensor.Plane} {ε : ℝ} {R : ℕ} (A : Amplifier L Y r w W ε R) : Nonempty A.H := A.nonemptyH
public def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)
public def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end

-- === MOD 530: OAI.NumberTheory.Transcendence.Tensor.Robust.Routes ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}
public def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c
namespace Pays
theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h
theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc
theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h
variable [Finite X]
theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm
theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm
theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k
theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h
theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf
theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp
omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)
theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm
end Pays
namespace CanRoute
theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ
variable {A : Type} {N : Layout Plane A}
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1
end CanRoute
theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]
namespace Amplifier
variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]
end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end

-- === MOD 531: OAI.NumberTheory.Transcendence.Tensor.Robust.Labels ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}
public structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f
public def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩
public def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩
public structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane
public instance (t : Label) : Fintype t.A := t.fin
public instance (t : Label) : AddCommGroup t.A := t.add
namespace Label
variable (t : Label)
public abbrev Index := t.A × t.A × t.A
public def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A
public def tensor : t.Index → ℂ := triple t.A ℂ
public def cost : ℝ := perim3 t.x t.y t.z * bits t.A
end Label
public structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label
public instance (B : Book) : Fintype B.I := B.fin
namespace Book
variable (b : Book)
public abbrev Index := ∀ i, (b.lab i).Index
public def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout
public def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor
public def cost : ℝ := ∑ i, (b.lab i).cost
theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero
public def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)
namespace Representable
theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩
theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }
theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }
theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩
theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩
theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]
theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }
end Representable
public def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])
theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl
public def Similar (x y : b.Index) : Prop := x - y ∈ b.diag
theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy
theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩
end Book
public abbrev Cell (R : ℕ) := Fin R × Fin R
namespace Label
variable (t : Label)
public def u : Plane := t.y - t.x
public def v : Plane := t.z - t.y
public def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)
theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr
public def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z
public def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]
public def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)
end Label
namespace Book
variable (b : Book)
public abbrev Copies (R : ℕ) := b.I → Cell R
public abbrev Tiles (R : ℕ) := Fin R × b.Copies R
public def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z
theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]
open Filter
theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)
public def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2
theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))
theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e
theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm
theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh
end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end

-- === MOD 532: OAI.NumberTheory.Transcendence.Tensor.Robust.Grid ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
variable {R : ℕ}
public inductive Leg
  | a | b | c
public inductive Side
  | h | v | d
public inductive Tag
  | h | v | upper | lower
  deriving DecidableEq
public instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide
public abbrev Point := ℕ × ℕ
public def shift (p : Point) : Point := (p.1, p.2 + 1)
public def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)
public def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)
public abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }
public def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩
public def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)
public def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a
public def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a
theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl
public def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d
public abbrev Line (R : ℕ) := Fin R × Tag
namespace Line
public def side (p : Line R) := p.2.side
public def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val
public def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)
theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega
public def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)
public def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ
theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl
theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
public def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val
theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega
end Line
public def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val
theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega
variable {A : Type}
public def origin [NeZero R] : Cell R := (0, 0)
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl
public abbrev Tri (A : Type) := A × A × A
public def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2
public def diag (x : A) : Tri A := (x, x, x)
theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl
theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl
public def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2
theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)
theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)
theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩
public abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A
public abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A
public abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)
public def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)
public def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2
variable [AddCommGroup A] [NeZero R]
public def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))
public def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  (∀ d, Diagonal (a.1 d)) ∧
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)
namespace Valid
variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}
theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel
theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m
theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j
theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm
theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl
theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]
end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end
end

-- === MOD 533: OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec ===
section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹
public instance {W : Wires Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (B : BlockDiscount W δ p η) : Fintype B.H := B.finH
public instance {W : Wires Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (B : BlockDiscount W δ p η) : Nonempty B.H := B.nonemptyH
public instance {W : Wires Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (B : BlockDiscount W δ p η) : Fintype B.I := B.finI
public instance {W : Wires Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (B : BlockDiscount W δ p η) : Nonempty B.I := B.nonemptyI
public class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD 534: OAI.NumberTheory.Transcendence.Tensor.Robust.Table ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {ι : Type}
public def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c
namespace DivBy
variable {z w : ℂ} {d e : ℤ}
theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩
theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩
theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩
theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩
theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩
theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp
theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))
theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))
end DivBy
public structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ
namespace Table
variable {I J X K : Type}
public def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x
public def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x
public def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)
public def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)
public def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)
theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _
section
variable [Fintype K] [DecidableEq K] [Fintype J]
theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm
theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm
theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _ _
end
variable [Fintype I] [Fintype J]
theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
end Table
namespace Table
variable {I J X : Type}
public def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j
theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]
public def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)
variable [Fintype I] [Fintype J]
private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n
variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]
theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd
end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end

-- === MOD 535: OAI.NumberTheory.Transcendence.Tensor.Robust.TablePush ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table
variable {I J X Z : Type}
public def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)
section
variable [Fintype J] {T : Table I J X} {r : X → X → Prop}
theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _
theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i
end
section
variable [Fintype X]
public def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d
variable {T : Table I J X}
theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _
variable [Fintype J]
theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]
variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}
theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)
end
public def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d
section
variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)
theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring
theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring
theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring
theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg
theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]
end
end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end
end

-- === MOD 536: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifyPrice ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}
namespace Table
theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)
theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)
theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])
theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr
variable [Fintype I] [Fintype J]
public structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β
public def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))
public def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))
variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}
theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf
theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)
theorem Controlled.ready (h : T.Controlled r) : T.Ready L P r := by
  intro U _ _ _ Z _ _ _ _ _ _ hk _ _ _ hp
  exact ⟨_, hp, fun i z =>
    ((h.power U).push_arch hk i z).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (add_nonneg (bits_nonneg _) (bits_nonneg _)))⟩
end Table
open Filter
private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]
variable [BlockObstruction]
theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  ·
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he
omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring
theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]
theorem robustPrice (ha : HasAmplifiers)
    (tp : ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w},
      IsTarget L Y w → TP L Y w) :
    RobustPrice := by
  constructor
  intro X _ L Y w hY u v g h hg hh hgap
  filter_upwards [not_ready_of_discount hY (tp hY) (ha hY)
    (fun _ _ hx hy => .inr ⟨hx, hy⟩) hg hh hgap] with n hno
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, herr⟩
  refine hno Z D hZ hD ?_ ?_ (Table.Controlled.ready ?_)
  · intro x
    obtain ⟨c, hc⟩ := hdZ x
    exact ⟨c, by rw [hc, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x
  · obtain ⟨C, fin, code, m, hc, hm⟩ := Table.splitTable_controlled _ _ _ _
      (-↑(u * n)) (v * n) (hY.pow n).zero_or_one herr
    refine ⟨C, fin, code, m, ?_, hm⟩
    intro x y he i
    rcases hc x y he with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · exact .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end

-- === MOD 537: OAI.NumberTheory.Transcendence.Tensor.Robust.Final ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label
open Grid
variable (t : Label) {R : ℕ}
theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]
theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity
public def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v
public def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z
public def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)
variable (o : Plane)
theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module
public def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)
theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring
public def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))
theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module
theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module
public def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖
theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))
public def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A
public abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A
public def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)
public def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout
public def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A
public def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)
public def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)
theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]
theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _
variable (f : Side → Plane)
theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i
theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl
theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl
theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl
theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]
theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d
public def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)
theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))
public def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)
theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd
public def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A
theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))
theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]
private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]
public def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖
theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring
public def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)
theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)
open Filter
theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]
theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)
end Robust.Label
open Robust
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid
theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies
theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD 538: OAI.NumberTheory.Transcendence.Tensor.Tropical.Block ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Filter
variable {S : Type}
public def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP
open Classical
section Budget
variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]
lemma budget_price {v} (hv : IsPrice Tx v)
    (hd : ∀ a b, distOf v a b = dist (p a) (p b)) :
    v (budget hp hP).traj ≤ P := by
  refine (budget hp hP).price_le hv hP.le ?_
  rintro ⟨⟨a, b⟩, _⟩
  change distOf v a b ≤ dist (p a) (p b) / P * P
  rw [div_mul_cancel₀ _ hP.ne', hd]
variable [Nonempty S] [PriceGeometry]
lemma dist_le_budget {w : Traj S .strict → ℝ} (hw : IsPrice Tx w) (a b : S) :
    distOf w a b ≤
      w (budget hp hP).asStrict.traj / P * dist (p a) (p b) := by
  by_cases e : a = b
  · subst b
    rw [hw.wireLaws.self, dist_self, mul_zero]
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (budget hp hP).asStrict.price_letter_le hw ⟨⟨a, b⟩, e⟩
variable [MetricResults]
lemma budget_tx {I : Type} [Fintype I] (b : Basket S .strict I)
    (h : ∀ i, ∃ (r : Raw S) (c : ℝ), r.obj = b.letter i ∧
      TP (r.lay.map p) r.val c ∧ c / P ≤ b.weight i) :
    Tx b.traj (budget hp hP).asStrict.traj := by
  apply b.stable.compare (Basket.stable _)
  intro w hw
  refine b.price_le hw (hw.nonneg tx_compatible _) (fun i => ?_)
  obtain ⟨r, c, he, ht, hc⟩ := h i
  rw [← he, ← valOf_raw (w := w)]
  refine (hw.val_tp hp (div_nonneg (hw.nonneg tx_compatible _) hP.le)
    (dist_le_budget hp hP hw) r.ne_zero ht).trans ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hc (hw.nonneg tx_compatible _)
include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g
end Budget
lemma Avail.zero {X : Type} {L : Layout S X} {A : Set (Obj S)} {k : ℕ}
    (h : A.Nonempty) : Avail A L k 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r, hx, _, Layout.pure_const _ 0, fun _ => by rw [norm_zero]; exact B_nn _, by simp⟩
lemma Raw.exists_one {r : Raw S} (h : r.obj.Allowed .mod) : ∃ x, r.val x = 1 :=
  let ⟨x, hx⟩ := r.exists_ne
  ⟨x, (Obj.allowed_obj.mp h rfl x).resolve_left hx⟩
lemma Sim.trim_powers {A : Set (Obj S)} {p h k n N : ℕ} {r t : Raw S}
    (hs : Sim .mod A p h k t.lay t.val)
    (hr : r.obj.Allowed .mod) (he : t.obj = r.obj ^ N) (hle : n ≤ N) :
    Sim .mod A p h k (r.power n).lay (r.power n).val := by
  let u := r.power (N-n)
  let s := r.power n
  obtain ⟨x, hx⟩ := Raw.exists_one (r := u)
    (by rw [Raw.power_obj]; exact hr.pow _)
  have he' : t.obj = (s.prod u).obj := by
    unfold s u
    rw [he, Raw.prod_obj, Raw.power_obj, Raw.power_obj, ← pow_add, Nat.add_sub_of_le hle]
  have hf : s.lay.Local (s.prod u).lay (fun y => (y, x)) :=
    s.lay.local_id.prod (s.lay.local_const u.lay x)
  exact ((hs.iso he').pull hf).congr (fun y => show s.val y * u.val x = _ by rw [hx, mul_one])
namespace Discount
public structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x
variable {W : Wires Plane} (M : Model S W)
public abbrev target := (Raw.wires W).map M.f
lemma allowed : (target M).obj.Allowed .mod :=
  (Raw.wires_allowed W).map _
lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]
variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)
public abbrev block := Raw.pi (fun _ : D.H => target M)
public abbrev letter (i : {i // D.z i ≠ 0}) :=
  Raw.of (block M D).lay (D.z i) i.property
lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i
variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]
include M in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)
omit [PriceGeometry] [MetricResults] in
lemma norm_one_sub (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ((2:ℝ) ^ n)⁻¹ < ‖1 - (2:ℂ) ^ n * d‖ := by
  have h : 2 ≤ (2:ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
  refine (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h)).trans_le ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt d 0 with hd | hd
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_comm, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr hd)
  · refine le_trans ?_ (neg_le_abs _)
    have := h.trans (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
    linarith only [this]
include M D in
lemma delta_le (hq : 0 < q) : δ ≤ W.cost := by
  obtain ⟨J, hJ, h⟩ := D.expansion 1
  obtain ⟨x, hx⟩ := Raw.exists_one (Raw.wires_allowed W)
  obtain ⟨d, hd⟩ := h (fun _ _ => x)
  change W.tensor ℂ x = 1 at hx
  simp only [hx, Finset.prod_const_one, Fintype.prod_unique, mul_one] at hd
  have hne : ∑ f ∈ J, D.z (f default) (fun _ => x) ≠ 0 := by
    intro he
    rw [he, sub_zero] at hd
    exact (norm_one_sub _ (Nat.mul_pos hq Fintype.card_pos) d).not_ge hd
  obtain ⟨f, hf, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have g := hJ f hf
  rw [Fintype.sum_unique, Nat.cast_one, mul_one] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((price_nonneg M D _ (fun he => hz (congrFun he _))).trans g)
    (Nat.cast_pos.mpr Fintype.card_pos))
variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)
public def alphabet : Basket S .strict {i // D.z i ≠ 0} where
  letter i := (letter M D i).obj
  allowed _ := Obj.allowed_strict _
  weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
  pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP
lemma alphabet_tx :
    Tx (alphabet M D hδ hP).traj (budget M.inj hP).asStrict.traj := by
  apply budget_tx
  intro i
  exact ⟨_, _, rfl, letter_tp M D i,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP.le⟩
lemma word_avail (n k : ℕ)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (f : Fin k → D.I)
    (hf : ∑ i, D.price (f i) ≤ (W.cost-δ) * k * Fintype.card D.H) :
    Avail ((alphabet M D hδ hP).traj.atN n) ((block M D).lay.pow k) 0
      (tpi fun i => D.z (f i)) := by
  by_cases hz : ∀ i, D.z (f i) ≠ 0
  swap
  · push_neg at hz
    obtain ⟨i, hi⟩ := hz
    have e : (tpi fun i => D.z (f i)) = 0 :=
      funext fun _ => Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _)
    rw [e]
    exact .zero (Traj.nonempty _ _)
  let g (i) : {j // D.z j ≠ 0} := ⟨f i, hz i⟩
  refine ⟨Raw.pi (fun i => letter M D (g i)), ?_, Realizes.refl _ _⟩
  rw [Raw.pi_obj]
  refine (alphabet M D hδ hP).menu_mono ?_
    ((alphabet M D hδ hP).word_mem Finset.univ g)
  simp only [alphabet, g, ← Finset.sum_div, div_le_iff₀ hP, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hf, hsize]
lemma play (n k e : ℕ) (hn : n ≤ k * Fintype.card D.H)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (hc : Nat.card (Fin k → D.I) ≤ 2 ^ e) :
    Play .mod (q * n) e 0 ((ray .mod (target M).obj).atN n)
      ((alphabet M D hδ hP).traj.atN n) := by
  have he : ((block M D).power k).obj = (target M).obj ^ (k * Fintype.card D.H) := by
    rw [Raw.power_obj, block, Raw.pi_obj, Finset.prod_const, Finset.card_univ, ← pow_mul,
      mul_comm]
  rw [ray_atN (allowed M), ← Raw.power_obj]
  refine Play.singleton (Sim.trim_powers ?_ (allowed M) he hn)
  obtain ⟨J, hJ, h⟩ := D.expansion k
  refine ⟨J, inferInstance, (fun f => tpi fun i => D.z (f.val i)),
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc,
    (fun f => word_avail M D hδ hP n k hsize f (hJ f f.property)), ?_⟩
  intro x
  obtain ⟨z, hz⟩ := h x
  rw [J.sum_subtype (p := (· ∈ J)) (fun _ => Iff.rfl), mul_assoc] at hz
  exact Close.mono ⟨(z:GaussianInt), by rw [map_intCast]; exact hz⟩
    (Nat.mul_le_mul_left q hn)
lemma run (d : ℕ) (hd : 0 < d) (he : η = (4 * d : ℝ)⁻¹) :
    Run .mod q d (ray .mod (target M).obj).atN (alphabet M D hδ hP).traj.atN := by
  let N := Fintype.card D.H
  have hN : 0 < N := Fintype.card_pos
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 * d),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((N * (W.cost-δ/2)) / (δ/4)))] with n hn hnd hndelta
  let k := n / N + 1
  have hle : n ≤ k * N := by
    rw [show k * N=n / N * N + N by dsimp [k]; rw [add_mul, one_mul]]
    exact (Nat.lt_div_mul_add hN).le
  have hge : k * N ≤ n + N := by
    dsimp [k]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rw [zero_mul]
  apply play M D hδ hP n k _ hle
  · have l : (n : ℝ) ≤ (k:ℝ) * N := by exact_mod_cast hle
    have g : (k:ℝ) * N ≤ n + (N:ℝ) := by exact_mod_cast hge
    rw [div_le_iff₀ (by positivity)] at hndelta
    linarith only [hndelta, mul_le_mul_of_nonneg_right l hδ.le,
      mul_le_mul_of_nonneg_right g hP.le]
  · subst η
    apply card_small_of_rate d n hd hnd
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) D.card_le _).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc
      _ = (4 * (d:ℝ))⁻¹ * (k * N) := by rw [mul_assoc, mul_comm (k:ℝ)]
      _ ≤ (4 * (d:ℝ))⁻¹ * (2 * (n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast show k * N ≤ 2 * n by omega
      _ = _ := by field_simp; ring
include hδ in
lemma tx (h : ∀ q η, 0 < η → Nonempty (BlockDiscount W δ q η)) :
    Tx (ray .mod (target M).obj) (budget M.inj hP).traj := by
  intro q d hd
  have hpos : 0 < d * 2 := by omega
  obtain ⟨E⟩ := h (q + 1) _ (by positivity : 0 < (4 * ((d * 2 : ℕ):ℝ))⁻¹)
  exact (run M E hδ hP _ hpos rfl).compose (alphabet M E hδ hP).traj.bound
    (fun q => (alphabet_tx M E hδ hP q _ hpos).of_strict)
end Discount
open Discount
theorem obstruction [PriceGeometry] [MetricResults]
    (plane : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → Plane),
      (wireFamily .mod).good (fun a b => dist (p a) (p b))) : BlockObstruction where
  forbid W δ hδ h := by
    obtain ⟨S, _, _, p, f, hp, hr⟩ := finite_sites _ (endpoints_finite W)
    let M : Model S W := ⟨p, hp, f, hr⟩
    obtain ⟨D⟩ := h 1 1 one_pos
    have hP : 0 < W.cost-δ/2 := by linarith only [delta_le M D Nat.one_pos, hδ]
    obtain ⟨v, hv, he⟩ := plane S M.p
    have hd a b : distOf v a b = dist (M.p a) (M.p b) := congrFun (congrFun he a) b
    have eq : v (ray .mod (target M).obj) = W.cost := by
      rw [target, hv.wires_map, Wires.cost]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [hd, M.eq _ (src_mem W i), M.eq _ (dst_mem W i)])
    have g := (hv.mono (tx M hδ hP h)).trans (budget_price M.inj hP hv hd)
    rw [eq] at g
    linarith only [g, hδ]
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

-- === MOD 539: OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
namespace Square
open WireGeometry Diagonal Crossing Filter
public abbrev S := Fin 4
public abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))
public abbrev cross := pair 0 2 1 3
public abbrev horiz := pair 0 1 2 3
public abbrev vert := pair 1 2 0 3
lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)
lemma pair_pow {a b c d w} : (pair a b c d 1).obj ^ w = (pair a b c d w).obj := by
  have e : (Fin w → Label 1) ≃ Label w :=
    Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv _ _ e]
lemma pair_price {v} (hv : IsPrice Tx v) (a b c d : S) :
    v (ray .mod (pair a b c d 1).obj) = distOf v a b + distOf v c d := by
  rw [pair, Raw.prod_obj, ray_mul (Raw.edge_allowed _ _) (Raw.edge_allowed _ _), hv.mul]
  rfl
public def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos
public abbrev boundary (u v) := (horiz u).prod (vert v)
lemma boundary_of_mem {w x} (h : x ∈ sides.traj.atN w) :
    ∃ u v, u + v ≤ w ∧ x = (boundary u v).obj := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p false, p true, ?_, ?_⟩
  · simp [Basket.cost, sides] at hp
    rw [add_comm]
    exact_mod_cast hp
  · rw [Basket.pack, Fintype.prod_bool, mul_comm]
    exact congrArg₂ (· * ·) pair_pow pair_pow
lemma tx [PriceGeometry]
    (h : ∀ v : Traj S .mod → ℝ, IsPrice Tx v → ¬ NonTree (distOf v)) :
    Tx (ray .mod (cross 1).obj) sides.traj := by
  refine (stable_ray pair_allowed).compare sides.stable (fun v hv => ?_)
  have hx : distOf v 0 2 + distOf v 1 3 ≤
      max (distOf v 0 1 + distOf v 2 3) (distOf v 0 3 + distOf v 2 1) :=
    le_of_not_gt fun g => h v hv ⟨_, _, _, _, g⟩
  rw [pair_price hv]
  rw [hv.wireLaws.comm 2 1, add_comm (distOf v 0 3),
    ← pair_price hv 0 1, ← pair_price hv 1 2] at hx
  have g (i) := sides.price_letter_le hv i
  have he (i) : sides.weight i = 1 := rfl
  simp only [he, one_mul] at g
  exact hx.trans (max_le (g false) (g true))
public def entry (z : GaussianInt) : Bool → Bool → ℤ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re
lemma entry_mul (z w : GaussianInt) (i j : Bool) :
    entry (z * w) i j = ∑ b, entry z i b * entry w b j := by
  rw [Fintype.sum_bool]
  cases i <;> cases j <;> simp only [entry, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
public abbrev Path := Bool × Bool × Bool
public def entryProd (a b c d : GaussianInt) (p : Path) : ℤ :=
  entry a false p.1 * entry b p.1 p.2.1 * entry c p.2.1 p.2.2 * entry d p.2.2 false
lemma re_prod (a b c d : GaussianInt) :
    (a * b * c * d).re = ∑ p, entryProd a b c d p := by
  change entry (a * b * c * d) false false = _
  simp only [mul_assoc, entry_mul, Fintype.sum_prod_type, Finset.mul_sum, entryProd]
lemma entry_le {z : GaussianInt} {k : ℕ} (h : ‖GaussianInt.toComplex z‖ ≤ B k) (i j : Bool) :
    |entry z i j| ≤ 2 ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [GaussianInt.re_toComplex, B] at hr
  rw [GaussianInt.im_toComplex, B] at hi
  cases i <;> cases j <;> simp only [entry, abs_neg] <;>
    [exact_mod_cast hr; exact_mod_cast hi; exact_mod_cast hi; exact_mod_cast hr]
lemma scaled_re {a b c d : GaussianInt} {a' b' c' d' : ℂ} {k : ℕ}
    (ha : 2 ^ k * a' = GaussianInt.toComplex a) (hb : 2 ^ k * b' = GaussianInt.toComplex b)
    (hc : 2 ^ k * c' = GaussianInt.toComplex c) (hd : 2 ^ k * d' = GaussianInt.toComplex d) :
    (a'*b'*c'*d').re = ∑ p, (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * (entryProd a b c d p : ℝ) := by
  have eq : ((2 ^ (k * 4):ℝ):ℂ) * (a'*b'*c'*d') = GaussianInt.toComplex (a * b * c * d) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_ofNat,
      map_mul, map_mul, map_mul, ← ha, ← hb, ← hc, ← hd]
    ring
  have h := congrArg Complex.re eq
  rw [Complex.re_ofReal_mul, GaussianInt.re_toComplex, re_prod, Int.cast_sum] at h
  rw [← Finset.mul_sum, ← h, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]
variable {u v w : ℕ}
public abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))
public abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))
lemma diag_sum (g : (boundary u v).X → ℂ) :
    ∑ y, (boundary u v).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ ℂ y.1.1 * wire _ ℂ y.1.2 *
    (wire _ ℂ y.2.1 * wire _ ℂ y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]
public def amount (t : Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)
lemma real_tables (g : S → ((boundary u v).X × (cross w).X) → ℂ)
    (hg : ∀ s, ((boundary u v).lay.prod (cross w).lay).At s (g s))
    (hwidth : u + v ≤ w) {k C : ℕ} (hk : k * 4 ≤ C * w)
    (hd : ∀ s x, Dyadic k (g s x)) (hb : ∀ s x, ‖g s x‖ ≤ B k) :
    ∃ t : Path → Term w, (∀ p, (t p).Small C) ∧
      ∀ x, (∑ y, (boundary u v).val y * ∏ s, g s (y, x)).re = ∑ p, amount (t p) x := by
  choose z hz using hd
  let T (s : S) (r r' : Bool) : Table w u v := fun x i a =>
    entry (z s (diag i i a a, same x)) r r'
  have ht s r r' x i a : |T s r r' x i a| ≤ 2 ^ (C * w) := by
    refine entry_le ?_ _ _
    rw [← hz, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hb _ _) (B_nn k)).trans ?_
    exact le_trans (B_add k k).symm.le (B_mono (by omega))
  refine ⟨(fun p => ⟨u, v, hwidth, T 0 false p.1, T 1 p.1 p.2.1, T 2 p.2.1 p.2.2,
    T 3 p.2.2 false, -((k * 4 : ℕ):ℤ)⟩), fun p => ⟨?_, ht _ _ _, ht _ _ _, ht _ _ _, ht _ _ _⟩, ?_⟩
  · change |-((k * 4 : ℕ):ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast hk
  intro x
  rw [diag_sum]
  simp only [Complex.re_sum, Fin.prod_univ_four, amount, Term.contract,
    Int.cast_sum, Finset.mul_sum]
  symm
  change ∑ p : Path, ∑ i, ∑ j, ∑ a, ∑ b,
    (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * ((entryProd (z 0 (diag i i b b, same x.1.1))
      (z 1 (diag i i a a, same x.2.1)) (z 2 (diag j j a a, same x.1.2))
      (z 3 (diag j j b b, same x.2.2)) p : ℤ):ℝ) = _
  iterate 4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  refine (scaled_re ?_ ?_ ?_ ?_).symm
  all_goals
    rw [← hz]
    refine congrArg _ (hg _ _ _ ?_)
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod, Raw.of,
      Layout.wire]
lemma tables_of_piece {k C : ℕ} {G : (cross w).X → ℂ}
    (hk : 1 ≤ k) (hc : (roundCost S * k) * 4 ≤ C * w)
    (hb : ∀ x ∈ sides.traj.atN w, x.Bounded k)
    (hg : Avail (sides.traj.atN w) (cross w).lay k G) :
    ∃ (F : (cross w).X → ℂ) (t : Path → Term w), (∀ p, (t p).Small C) ∧
      (∀ x, Close .mod k (G x) (F x)) ∧
      (∀ x, (F x).re = ∑ p, amount (t p) x) := by
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨u, v, hwidth, eq⟩ := boundary_of_mem hr
  have hbk : (boundary u v).Bounded k :=
    Obj.bounded_obj.mp (hb _ (eq ▸ hr))
  obtain ⟨g, ha, hd, hb', he⟩ := (hg.source eq).round_factors hk hbk
  obtain ⟨t, ht, ht'⟩ := real_tables g ha hwidth hc hd hb'
  exact ⟨_, t, ht, he, ht'⟩
lemma close_real {x y : ℂ} {p : ℕ} (h : Close .mod p x y) :
    ∃ z : ℤ, |x.re-y.re - 2 ^ p * z| ≤ (B p)⁻¹ := by
  obtain ⟨a, ha⟩ := h
  have g := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, GaussianInt.re_toComplex] at g
  exact ⟨_, g⟩
lemma crossingRule (htx : Tx (ray .mod (cross 1).obj) sides.traj) : CrossingRule := by
  intro A D hD
  obtain ⟨L, hL⟩ := htx (A + 1) (D * 2) (by omega)
  obtain ⟨M, hM⟩ := sides.traj.bound
  let K := L + M + (A + 2)
  let C := 4 * (roundCost S * K)
  refine ⟨C, ?_⟩
  filter_upwards [hL, hM, eventually_ge_atTop (6 * D)] with w hL hM hw
  have hk : A * w + 1 + w / (D * 2) ≤ K * w := by
    unfold K
    rw [add_mul, add_mul A]
    have := Nat.div_le_self w (D * 2)
    omega
  have hc : (roundCost S * (K * w)) * 4 ≤ C * w := by
    unfold C
    rw [mul_comm, mul_assoc, mul_assoc]
  have hb : ∀ x ∈ sides.traj.atN w, x.Bounded (K * w) := fun x hx =>
    (hM x hx).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  have g := hL (cross w) (by unfold cross; rw [ray_atN pair_allowed, pair_pow]; exact Set.mem_singleton _)
  obtain ⟨I, _, G, hI, hG, he⟩ := g.mono (q := A * w + 1) (by rw [add_mul]; omega)
    le_rfl (Nat.mul_le_mul_right w (show L ≤ K by unfold K; omega))
  have hk1 : 1 ≤ K * w := Nat.mul_pos (by unfold K; omega) (by omega)
  choose F t hs hGF hF using fun i => tables_of_piece hk1 hc hb (hG i)
  let e := (Fintype.equivFin (I × Path)).symm
  refine ⟨_, (fun j => t (e j).1 (e j).2), ?_, (fun _ => hs _ _), ?_⟩
  · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, show Fintype.card Path = 2 ^ 3 by simp [Path]]
    refine (Nat.mul_le_mul_right _ hI).trans ?_
    rw [← pow_add, ← Nat.div_div_eq_div_mul]
    have := (Nat.le_div_iff_mul_le hD).mpr hw
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro x₁ x₂ x₃ x₄
    let x : (cross w).X := ((x₁, x₃), (x₂, x₄))
    have heq : ((cross w).val x).re = if x₁=x₃ ∧ x₂=x₄ then 1 else 0 := by
      change (wire _ ℂ x.1 * wire _ ℂ x.2).re = _
      by_cases h₁ : x₁=x₃ <;> by_cases h₂ : x₂=x₄ <;> simp [wire, x, h₁, h₂]
    have h := close_real ((he x).trans (.sum hI (fun i => (hGF i x).mono hk)))
    have he' : ∑ j, amount (t (e j).1 (e j).2) x = (∑ i, F i x).re := by
      rw [e.sum_comp (fun y => amount (t y.1 y.2) x), Fintype.sum_prod_type,
        Complex.re_sum]
      simp_rw [hF]
    rw [heq, ← he'] at h
    exact h
lemma nonTree [PriceGeometry] [NoCrossing] :
    ∃ d : Distance S, (wireFamily .mod).good d ∧ NonTree d := by
  by_contra! h
  exact NoCrossing.impossible (crossingRule (tx (fun v hv => h _ ⟨v, hv, rfl⟩)))
end Square
open WireGeometry Diagonal
theorem assemblyStepBlock [PriceGeometry] [MetricResults] [NoCrossing] :
    BlockObstruction := by
  obtain ⟨d, hd, hnt⟩ := Square.nonTree
  exact obstruction fun _ _ _ p => MetricResults.plane _ hd hnt p
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

-- === MOD 540: OAI.NumberTheory.Transcendence.Shared.Compound ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CauchyBinet
open Matrix Polynomial
variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M
theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)
theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
end OAI.NumberTheory.Transcendence.CauchyBinet
section
open Set (powersetCard)
variable {m n p R S : Type*} {k l : ℕ}
namespace OAI.NumberTheory.Transcendence
public def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)
public def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)
@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl
theorem enumSub_mem (I : powersetCard m k) (i : Fin k) :
    enumSub I i ∈ I :=
  (enumSubEquiv I i).property
@[simp]
theorem range_enumSub (I : powersetCard m k) : Set.range (enumSub I) = I := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact enumSub_mem I i
  · intro hx
    refine ⟨(enumSubEquiv I).symm ⟨x, hx⟩, ?_⟩
    rw [← coe_enumSubEquiv, Equiv.apply_symm_apply]
theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)
theorem sum_enumSub {M : Type*} [AddCommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∑ i, f (enumSub I i) = ∑ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).sum_comp (fun x => f x.val)).trans (Finset.sum_coe_sort _ _)
end OAI.NumberTheory.Transcendence
namespace Matrix
open OAI.NumberTheory.Transcendence
variable [CommRing R]
theorem cauchyBinet [Fintype m] (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det = ∑ I : powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det := by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl
public def compound (k : ℕ) (A : Matrix m n R) :
    Matrix (powersetCard m k) (powersetCard n k) R :=
  .of fun I J => (A.submatrix (enumSub I) (enumSub J)).det
theorem compound_apply (A : Matrix m n R)
    (I : powersetCard m k) (J : powersetCard n k) :
    A.compound k I J = (A.submatrix (enumSub I) (enumSub J)).det :=
  rfl
theorem compound_mul [Fintype n] (k : ℕ) (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).compound k = A.compound k * B.compound k := by
  ext I J
  exact cauchyBinet (A.submatrix (enumSub I) id) (B.submatrix id (enumSub J))
theorem compound_transpose (k : ℕ) (A : Matrix m n R) :
    A.transpose.compound k = (A.compound k).transpose := by
  ext I J
  exact det_transpose _
theorem compound_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (k : ℕ) (A : Matrix m n R) (f : F) :
    (A.map f).compound k = (A.compound k).map f := by
  ext I J
  exact ((f : R →+* S).map_det (A.submatrix _ _)).symm
theorem compound_diagonal [DecidableEq m] (k : ℕ) (d : m → R) :
    (diagonal d).compound k =
      diagonal (fun I => ∏ x ∈ I.val, d x) := by
  ext I J
  rw [compound_apply]
  by_cases h : I = J
  · subst J
    rw [diagonal_apply_eq, submatrix_diagonal d _ (enumSub I).injective, det_diagonal]
    exact prod_enumSub I d
  · rw [diagonal_apply_ne _ h]
    obtain ⟨x, hx, hx'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    obtain ⟨i, rfl⟩ : x ∈ Set.range (enumSub I) := range_enumSub I ▸ hx
    apply det_eq_zero_of_row_eq_zero i
    intro j
    exact diagonal_apply_ne _ (fun he => hx' (he.symm ▸ enumSub_mem J j))
@[simp]
theorem compound_one [DecidableEq m] (k : ℕ) :
    (1 : Matrix m m R).compound k = 1 := by
  simpa using compound_diagonal k (1 : m → R)
section square
variable [DecidableEq m] [Fintype m] {A : Matrix m m R}
theorem compound_isUnit (k : ℕ) (hA : IsUnit A) : IsUnit (A.compound k) := by
  apply IsUnit.of_mul_eq_one (A⁻¹.compound k)
  rw [← compound_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), compound_one]
theorem compound_isUnit_det (k : ℕ) (hA : IsUnit A.det) : IsUnit (A.compound k).det :=
  (isUnit_iff_isUnit_det _).mp (compound_isUnit k ((isUnit_iff_isUnit_det _).mpr hA))
theorem compound_inv (k : ℕ) (hA : IsUnit A.det) :
    (A⁻¹).compound k = (A.compound k)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← compound_mul, mul_nonsing_inv _ hA, compound_one]
end square
theorem jacobi_blocks [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A B : Matrix (m ⊕ n) (m ⊕ n) R) (h : A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B,
    fromBlocks_multiply, ← fromBlocks_one] at h
  have eq :
      A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix n n R) =
        fromBlocks (1 : Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks A, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · exact congrArg toBlocks₁₁ h
    · exact congrArg toBlocks₂₁ h
  apply_fun det at eq
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, one_mul]
    using eq
section Jacobi
variable [DecidableEq m] [Fintype m] (h : l + k = Fintype.card m)
public def _root_.OAI.NumberTheory.Transcendence.enumSubCompl (h : l + k = Fintype.card m)
    (I : powersetCard m k) : (Fin k ⊕ Fin l) ≃ m :=
  (Equiv.sumCongr (enumSubEquiv I)
      ((enumSubEquiv (Set.powersetCard.compl h I)).trans
        (Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_compl))).trans
    (Equiv.sumCompl (fun x => x ∈ I.val))
theorem det_submatrix_equivs [DecidableEq n] [Fintype n] (r c : n ≃ m)
    (A : Matrix m m R) :
    (A.submatrix r c).det = (Equiv.Perm.sign (c.symm.trans r) : ℤ) * A.det := by
  rw [← det_permute, ← det_submatrix_equiv_self c (A.submatrix _ id)]
  congr 1
  ext
  simp
theorem compound_inv_apply {A : Matrix m m R} (hA : IsUnit A.det)
    (I J : powersetCard m k) :
    (Equiv.Perm.sign ((enumSubCompl h I).symm.trans (enumSubCompl h J)) : ℤ) * A.det *
        (A⁻¹).compound k I J =
      A.compound l (Set.powersetCard.compl h J) (Set.powersetCard.compl h I) := by
  rw [← det_submatrix_equivs]
  exact jacobi_blocks _ ((A⁻¹).submatrix (enumSubCompl h I) (enumSubCompl h J)) (by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hA, submatrix_one _ (enumSubCompl h J).injective])
end Jacobi
theorem det_mul_expand_cols [Fintype n] [DecidableEq m] [Fintype m]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ x : m → n, (A.submatrix id x).det * ∏ i, B (x i) i := by
  simp only [det_apply', mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, submatrix_apply, id_eq, mul_assoc]
  rw [Finset.sum_comm]
section exteriorQuot
public def exteriorQuot (m : Type*) (k : ℕ) (R : Type*) [DecidableEq m] [CommRing R] :
    Matrix (powersetCard m k) (Fin k → m) R :=
  .of fun I x => ((1 : Matrix m m R).submatrix (enumSub I) x).det
variable [DecidableEq m]
theorem exteriorQuot_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) :
    (exteriorQuot m k R).map f = exteriorQuot m k S := by
  ext I x
  have e : (1 : Matrix m m R).map f = 1 :=
    Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)
  simp only [exteriorQuot, map_apply, of_apply]
  rw [← e]
  exact (f : R →+* S).map_det _
variable [Fintype m]
theorem exteriorQuot_right_inv :
    ∃ Q : Matrix (Fin k → m) (powersetCard m k) R, exteriorQuot m k R * Q = 1 := by
  refine ⟨(1 : Matrix (Fin k → m) (Fin k → m) R).submatrix (Equiv.refl _) (fun I => enumSub I), ?_⟩
  rw [Matrix.mul_submatrix_one]
  exact compound_one k
public def _milestoneProp_10 : Prop := ∀ {m R : Type 0} {k : ℕ} [CommRing R] [DecidableEq m] [Fintype m], Function.Surjective (exteriorQuot m k R).mulVec
theorem compound_times_exteriorQuot [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n R) :
    A.compound k * exteriorQuot n k R =
      exteriorQuot m k R * of (fun x y => ∏ i, A (x i) (y i)) := by
  ext I y
  calc
    _ = ((A * (1 : Matrix n n R)).submatrix (enumSub I) y).det :=
      (cauchyBinet (A.submatrix (enumSub I) id) ((1 : Matrix n n R).submatrix id y)).symm
    _ = (((1 : Matrix m m R) * A).submatrix (enumSub I) y).det := by rw [Matrix.mul_one, Matrix.one_mul]
    _ = _ := det_mul_expand_cols ((1 : Matrix m m R).submatrix (enumSub I) id) (A.submatrix id y)
end exteriorQuot
theorem compound_weight_eq {W : Type*} [AddCommMonoid W]
    {w : m → W} {v : n → W} {A : Matrix m n R}
    (h : ∀ i j, A i j ≠ 0 → w i = v j)
    (I : powersetCard m k) (J : powersetCard n k) (hne : A.compound k I J ≠ 0) :
    ∑ x ∈ I.val, w x = ∑ y ∈ J.val, v y := by
  rw [compound_apply, det_apply'] at hne
  obtain ⟨σ, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← sum_enumSub I, ← sum_enumSub J, ← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  apply h
  intro he
  apply hs
  rw [Finset.prod_eq_zero hi he, mul_zero]
end Matrix
end
end
end

namespace OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := Matrix._milestoneProp_10

def H2 : Prop := Matrix._milestoneProp_10 → ∃ M : ℕ, 1 ≤ M ∧ ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
