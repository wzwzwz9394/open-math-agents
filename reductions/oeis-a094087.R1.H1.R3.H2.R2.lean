import OMAReductions.R_oeis_a094087_R1_H1_R3

/-!
# OEIS A094087. One partial permutation and a sharp discharging bound

Credit: @billylubanski with Codex (GPT-6). Conjecture of Richard Bean,
formalized by Sudharsan Rajendiran. The initial reduction is by @Hiphex.
This is a second route through our R3 contraction step. Our previous
two-direction route R3.H2.R1 used simultaneous full matchings.

Here the only existence problem is H1. We first normalize by minimizing
size plus number of nonisolated centers. In a resulting hypothetical
small cover, seek one system of directed cycles on a SUBSET of the
centers, with total winding (r+1, -2r) in suitable coordinates. An
omitted center can pay for a (1,-1) move. There is no fixed bound on the
number of omissions. H2 and H3 are geometric questions about a given
system, independent of the upper bound on the cover size.

Write v for vertical moves, j for skips over a column, c for omitted
centers there. Lean proves column flux, the two endpoint charges for
each vertical move, and the resulting three-column inequality. Set
A = #unit moves + 2 * #diagonals. From size and total winding we prove
A+7 ≤ 2(r+1). Rank residues in H2 force either a local cost at each
positive skip or a stronger global inequality when A+10 < 2(r+1).
Replace v by v+c, j by max(j-c,0). An explicit local transfer to the
left and right bounds total skips by twice the vertical count plus
three times the omissions and the number of rigid columns. H3 controls
this last term. Summing yields a contradiction, so the requested
rectangle construction holds vacuously on its specified size band.

Geometry suggested for H2 and H3, still to formalize. Lift the arrows
to the plane. The private-neighbor property rules out proper crossings.
Track the r+1 ordered strands at a column in coordinate t=2x+y. Use
first arrival on a vertical chain and the source mark on a skip.
Over m columns the ranks shift by two. For cyclic gaps
G_i=5+t_(i-1)-t_i the sum is four. On rank i the change of t is
10-G_(i+1)-G_(i+2), so its cost is 2+G_(i+1)+G_(i+2) modulo three.
Adjacent-column service bounds suggest G_i=3j_i+b_i-u_i, charging u
to the nearby vertical moves and omitted centers. Use rank i-1 for a_i.

At a rigid column all three central skips are single, the three central
omission counts vanish and every unit of waste comes from a vertical
endpoint. The neighboring cuts then constrain G to a translate of
4e_0+e_1-e_k. The extremal residue sum seven should force two ranks
of cost zero with two and three skips over a period. Charging rigid
columns to those five skips is the proposed last geometric step.
-/

namespace OMA.R_oeis_a094087_R1_H1_R3_H2_R2

open Finset OMA.S_oeis_a094087

/-- Find the endpoint winding on a subset, in any isometric coordinate frame.
A diagonal advance is allowed for each omitted center. -/
def H1 : Prop :=
  ∀ (r m : ℕ) [NeZero m], 3 ≤ r → m = 5*r+1 →
  ∀ D : Finset (ZMod m × ZMod m),
    (∀ z, ∃ p ∈ D, p = z ∨ Adj p z) →
    (∀ p ∈ D, (∃ q ∈ D, Adj p q) →
      ∃ a b : ZMod m × ZMod m, a ≠ b ∧ Adj p a ∧ Adj p b ∧
        (∀ q ∈ D, q = a ∨ Adj q a → q = p) ∧
        (∀ q ∈ D, q = b ∨ Adj q b → q = p)) →
    D.card + 2 ≤ m*r + 3*r →
    ∃ ρ : Equiv.Perm (ZMod m × ZMod m), (∀ x y, Adj (ρ x) (ρ y) ↔ Adj x y) ∧
    ∃ (T : Finset (ZMod m × ZMod m)) (f g : ZMod m × ZMod m → ℕ),
    T ⊆ D.image ρ ∧
    (
    (∀ p ∈ T, (f p = 1 ∧ g p = 0) ∨ (f p = 0 ∧ g p = 1) ∨
      (f p = 1 ∧ g p = 1) ∨ (f p = 1 ∧ g p = 2) ∨ (f p = 2 ∧ g p = 1)) ∧
    Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (f p : ZMod m), p.2 - (g p : ZMod m))) ↑T ↑T ∧
    (∑ p ∈ T, f p) = m * (r+1) ∧ (∑ p ∈ T, g p) = m * (2*r)) ∧
    (∑ p ∈ T, if f p + g p = 2 then 1 else 0 : ℕ) ≤ (D.image ρ \ T).card

/-- Lift the ordered strands at each column and return their rank data.
The three arrays record cost, positive gap correction and negative correction.
The permutation σ selects the next gap in cyclic rank order. -/
def H2 : Prop :=
  ∀ (r m : ℕ) [NeZero m], 3 ≤ r → m = 5*r+1 →
  ∀ D : Finset (ZMod m × ZMod m),
    (∀ z, ∃ p ∈ D, p = z ∨ Adj p z) →
    (∀ p ∈ D, (∃ q ∈ D, Adj p q) →
      ∃ a b : ZMod m × ZMod m, a ≠ b ∧ Adj p a ∧ Adj p b ∧
        (∀ q ∈ D, q = a ∨ Adj q a → q = p) ∧
        (∀ q ∈ D, q = b ∨ Adj q b → q = p)) →
    ∀ (T : Finset (ZMod m × ZMod m)) (f g : ZMod m × ZMod m → ℕ),
    T ⊆ D →
    (
    (∀ p ∈ T, (f p = 1 ∧ g p = 0) ∨ (f p = 0 ∧ g p = 1) ∨
      (f p = 1 ∧ g p = 1) ∨ (f p = 1 ∧ g p = 2) ∨ (f p = 2 ∧ g p = 1)) ∧
    Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (f p : ZMod m), p.2 - (g p : ZMod m))) ↑T ↑T ∧
    (∑ p ∈ T, f p) = m * (r+1) ∧ (∑ p ∈ T, g p) = m * (2*r)) →
    let v := fun x : ZMod m => (∑ p ∈ T, if p.1 = x ∧ f p = 0 then 1 else 0 : ℕ);
    let j := fun x : ZMod m => (∑ p ∈ T, if p.1 + 1 = x ∧ f p = 2 then 1 else 0 : ℕ);
    let c := fun x : ZMod m => (∑ p ∈ D \ T, if p.1 = x then 1 else 0 : ℕ);
    let A := (∑ p ∈ T, if f p + g p = 1 then 1 else if f p + g p = 2 then 2 else 0 : ℕ);
    A+7 ≤ 2*(r+1) →
    ∀ x : ZMod m, ∃ (σ : Equiv.Perm (Fin (r+1))) (a b u : Fin (r+1) → ℕ),
        (∑ i, a i) = A ∧ (∑ i, b i) + 3*j x = 4 + ∑ i, u i ∧
        (∑ i, u i) ≤ v (x-1) + v x + v (x+1) + (c (x-1) + 3*c x + c (x+1)) ∧
        ∀ i, (a i + u i + u (σ i)) % 3 = (2 + b i + b (σ i)) % 3

/-- When the total cost is small, two ranks control the rigid columns.
The corrected jumps and vertical counts include the omitted centers. -/
def H3 : Prop :=
  ∀ (r m : ℕ) [NeZero m], 3 ≤ r → m = 5*r+1 →
  ∀ D : Finset (ZMod m × ZMod m),
    (∀ z, ∃ p ∈ D, p = z ∨ Adj p z) →
    (∀ p ∈ D, (∃ q ∈ D, Adj p q) →
      ∃ a b : ZMod m × ZMod m, a ≠ b ∧ Adj p a ∧ Adj p b ∧
        (∀ q ∈ D, q = a ∨ Adj q a → q = p) ∧
        (∀ q ∈ D, q = b ∨ Adj q b → q = p)) →
    ∀ (T : Finset (ZMod m × ZMod m)) (f g : ZMod m × ZMod m → ℕ),
    T ⊆ D →
    (
    (∀ p ∈ T, (f p = 1 ∧ g p = 0) ∨ (f p = 0 ∧ g p = 1) ∨
      (f p = 1 ∧ g p = 1) ∨ (f p = 1 ∧ g p = 2) ∨ (f p = 2 ∧ g p = 1)) ∧
    Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (f p : ZMod m), p.2 - (g p : ZMod m))) ↑T ↑T ∧
    (∑ p ∈ T, f p) = m * (r+1) ∧ (∑ p ∈ T, g p) = m * (2*r)) →
    let v := fun x : ZMod m => (∑ p ∈ T, if p.1 = x ∧ f p = 0 then 1 else 0 : ℕ);
    let j := fun x : ZMod m => (∑ p ∈ T, if p.1 + 1 = x ∧ f p = 2 then 1 else 0 : ℕ);
    let c := fun x : ZMod m => (∑ p ∈ D \ T, if p.1 = x then 1 else 0 : ℕ);
    let A := (∑ p ∈ T, if f p + g p = 1 then 1 else if f p + g p = 2 then 2 else 0 : ℕ);
    A+7 ≤ 2*(r+1) →
    let v' := fun y => v y + c y;
    let j' := fun y => j y - c y;
    let P := (∑ x : ZMod m,
      if 0 < j' (x-1) ∧ 0 < j' x ∧ 0 < j' (x+1) ∧
        v' (x-1) + v' x + v' (x+1) = 1 ∧
        v' (x-1-1) + v' (x+1+1) ≤ 1 then 1 else 0 : ℕ);
    P ≤ 5 ∧ (0 < P → 2*(r+1) ≤ A+7)

namespace StripeFlux
open Finset

theorem stripe_flow {m : ℕ} [NeZero m] (b : ℕ)
    (T : Finset (ZMod m × ZMod m)) (f g : ZMod m × ZMod m → ℕ)
    (hf : ∀ p ∈ T, f p ≤ 2)
    (hp : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (f p : ZMod m), p.2 - (g p : ZMod m))) ↑T ↑T)
    (hs : ∑ p ∈ T, f p = m * b) (x : ZMod m) :
    (∑ p ∈ T, if p.1 = x then 1 else 0 : ℕ) +
    (∑ p ∈ T, if p.1 + 1 = x ∧ f p = 2 then 1 else 0 : ℕ) =
    b + (∑ p ∈ T, if p.1 = x ∧ f p = 0 then 1 else 0 : ℕ) := by
  let u (y : ZMod m) (p : ZMod m × ZMod m) : ℕ :=
    (if p.1 = y ∧ f p ≠ 0 then 1 else 0) +
    (if p.1 + 1 = y ∧ f p = 2 then 1 else 0)
  have hstep (y : ZMod m) :
      ∑ p ∈ T, u y p = ∑ p ∈ T, u (y + 1) p := by
    have hperm :
        (∑ p ∈ T, if p.1 + (f p : ZMod m) = y + 1 then 1 else 0 : ℕ) =
          ∑ p ∈ T, if p.1 = y + 1 then 1 else 0 := by
      exact sum_nbij _ (fun _ h => hp.mapsTo h) hp.injOn hp.surjOn (fun _ _ => rfl)
    apply Nat.add_right_cancel (m := ∑ p ∈ T, if p.1 = y + 1 then 1 else 0)
    conv_rhs => rw [← hperm]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro p hpT
    have h := hf p hpT
    have htwo : p.1 + (2 : ZMod m) = p.1 + 1 + 1 := by
      rw [add_assoc, one_add_one_eq_two]
    rcases (show f p = 0 ∨ f p = 1 ∨ f p = 2 by omega) with h0 | h1 | h2
    · simp [u, h0]
    · simp [u, h1]
      omega
    · simp [u, h2, htwo]
      omega
  have hbase (n : ℕ) : ∑ p ∈ T, u (n : ZMod m) p = ∑ p ∈ T, u 0 p := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hstep, ih]
  have heq (y : ZMod m) : ∑ p ∈ T, u y p = ∑ p ∈ T, u x p := by
    simpa only [ZMod.natCast_zmod_val] using (hbase y.val).trans (hbase x.val).symm
  have hval : ∑ p ∈ T, u x p = b := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
    calc
      m * (∑ p ∈ T, u x p) = ∑ _y : ZMod m, ∑ p ∈ T, u x p := by
        simp [ZMod.card]
      _ = ∑ y : ZMod m, ∑ p ∈ T, u y p := sum_congr rfl (fun y _ => (heq y).symm)
      _ = ∑ p ∈ T, f p := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro p hpT
        have h := hf p hpT
        rcases (show f p = 0 ∨ f p = 1 ∨ f p = 2 by omega) with h0 | h1 | h2
        · simp [u, h0]
        · simp [u, h1]
        · simp [u, h2, sum_add_distrib]
      _ = m * b := hs
  rw [← hval, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p _
  by_cases h : f p = 0 <;> simp [u, h]

end StripeFlux

namespace StripeCover
open Finset OMA.S_oeis_a094087

private theorem stripe_slice {m : ℕ} [NeZero m]
    (A : Finset (ZMod m × ZMod m)) (x : ZMod m)
    (P : ZMod m × ZMod m → Prop) [DecidablePred P] :
    (∑ y : ZMod m, if (x,y) ∈ A ∧ P (x,y) then 1 else 0 : ℕ) =
    (∑ p ∈ A, if p.1 = x ∧ P p then 1 else 0 : ℕ) := by
  rw [← card_filter, ← card_filter]
  refine card_bij (fun y _ => (x,y)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨_, ha, hP⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ha, rfl, hP⟩
  · intro y _ z _ heq
    exact congrArg Prod.snd heq
  · rintro ⟨z,y⟩ h
    obtain ⟨ha, hz, hP⟩ := mem_filter.mp h
    change z = x at hz
    subst z
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, ha, hP⟩, rfl⟩

theorem stripe_cover {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (D T : Finset (ZMod m × ZMod m)) (f g : ZMod m × ZMod m → ℕ)
    (hd : ∀ v, ∃ p ∈ D, p = v ∨ Adj p v) (ht : T ⊆ D)
    (hv : ∀ p ∈ T, f p = 0 → g p = 1)
    (hp : Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (f p : ZMod m), p.2 - (g p : ZMod m))) ↑T ↑T)
    (x : ZMod m) :
    m + 2 * (∑ p ∈ T, if p.1 = x ∧ f p = 0 then 1 else 0 : ℕ) ≤
    (∑ p ∈ D, if p.1 = x - 1 then 1 else 0 : ℕ) +
    3 * (∑ p ∈ D, if p.1 = x then 1 else 0 : ℕ) +
    (∑ p ∈ D, if p.1 = x + 1 then 1 else 0 : ℕ) := by
  have hunit : (∑ _ : ZMod m, (1 : ℕ)) = m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp [ZMod.card]
  let a (z y : ZMod m) : ℕ := if (z,y) ∈ D then 1 else 0
  let d (y : ZMod m) : ℕ := if (x,y) ∈ T ∧ f (x,y) = 0 then 1 else 0
  have pair (y : ZMod m) : d y ≤ a x y ∧ d y ≤ a x (y-1) := by
    by_cases h : (x,y) ∈ T ∧ f (x,y) = 0
    · have hmem : (x + (f (x,y) : ZMod m), y - (g (x,y) : ZMod m)) ∈ T :=
        hp.1 h.1
      rw [hv _ h.1 h.2, h.2, Nat.cast_one, Nat.cast_zero, add_zero] at hmem
      simp [d, a, h, ht h.1, ht hmem]
    · simp [d, h]
  have unit (y : ZMod m) :
      1 ≤ a (x-1) y + a x (y-1) + a x y + a x (y+1) + a (x+1) y := by
    obtain ⟨⟨u,v⟩, hu, hh⟩ := hd (x,y)
    have hh' : a u v = 1 := by simp [a, hu]
    simp only [Adj, Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> omega
  have point (y : ZMod m) :
      1 + d y + d (y+1) ≤
      a (x-1) y + a x (y-1) + a x y + a x (y+1) + a (x+1) y := by
    have hy := pair y
    have hz := pair (y+1)
    rw [add_sub_cancel_right] at hz
    have h := unit y
    omega
  have total := sum_le_sum (s := univ) (fun y _ => point y)
  have ha : (∑ y, a x (y+1)) = ∑ y, a x y := Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (a x)
  have hb : (∑ y, a x (y-1)) = ∑ y, a x y := (Equiv.subRight 1).sum_comp (a x)
  have hc : (∑ y, d (y+1)) = ∑ y, d y := Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) d
  simp only [sum_add_distrib, hunit, ha, hb, hc] at total
  have cols (z : ZMod m) :
      (∑ y, a z y) = ∑ p ∈ D, if p.1 = z then 1 else 0 := by
    simpa only [and_true, a] using stripe_slice D z (fun _ => True)
  have vert : (∑ y, d y) = ∑ p ∈ T, if p.1 = x ∧ f p = 0 then 1 else 0 :=
    stripe_slice T x (fun p => f p = 0)
  rw [← vert, ← cols, ← cols, ← cols]
  omega

end StripeCover

namespace StripeNormalize

open Finset OMA.S_oeis_a094087

theorem stripe_normal {m : ℕ} [NeZero m] (hm : 5 ≤ m) (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ p ∈ D, p = v ∨ Adj p v) :
    ∃ E : Finset (ZMod m × ZMod m), E.card ≤ D.card ∧
      (∀ v, ∃ p ∈ E, p = v ∨ Adj p v) ∧
      (∀ p ∈ E, (∃ q ∈ E, Adj p q) →
        ∃ a b : ZMod m × ZMod m, a ≠ b ∧ Adj p a ∧ Adj p b ∧
          (∀ q ∈ E, q = a ∨ Adj q a → q = p) ∧
          (∀ q ∈ E, q = b ∨ Adj q b → q = p)) := by
  classical
  have flip : ∀ {x y : ZMod m × ZMod m}, Adj x y → Adj y x := by
    intro x y h
    rcases h with ⟨e, h | h⟩ | ⟨e, h | h⟩
    · exact Or.inl ⟨e.symm, Or.inr (eq_sub_iff_add_eq.mpr h.symm)⟩
    · exact Or.inl ⟨e.symm, Or.inl (sub_eq_iff_eq_add.mp h.symm)⟩
    · exact Or.inr ⟨e.symm, Or.inr (eq_sub_iff_add_eq.mpr h.symm)⟩
    · exact Or.inr ⟨e.symm, Or.inl (sub_eq_iff_eq_add.mp h.symm)⟩
  have one : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < m by omega), ZMod.val_zero] at hv
    exact Nat.one_ne_zero hv
  have irr : ∀ x : ZMod m × ZMod m, ¬ Adj x x := by
    intro x
    simp [Adj, eq_sub_iff_add_eq, one]
  let crowded (E : Finset (ZMod m × ZMod m)) :=
    E.filter (fun p => ∃ q ∈ E, Adj p q)
  let cost (E : Finset (ZMod m × ZMod m)) := E.card + (crowded E).card
  let feasible (n : ℕ) := ∃ E : Finset (ZMod m × ZMod m), E.card ≤ D.card ∧
    (∀ v, ∃ p ∈ E, p = v ∨ Adj p v) ∧ cost E = n
  have hex : ∃ n, feasible n := ⟨cost D, D, le_rfl, hd, rfl⟩
  obtain ⟨E, he, hc, hcost⟩ := Nat.find_spec hex
  refine ⟨E, he, hc, ?_⟩
  rintro p hp ⟨q, hq, hpq⟩
  let priv (v : ZMod m × ZMod m) := Adj p v ∧
    (∀ s ∈ E, s = v ∨ Adj s v → s = p)
  by_contra hbad
  obtain ⟨a, hne, honly, ha⟩ : ∃ a, a ≠ p ∧ (∀ v, priv v → v = a) ∧
      (a ∈ E ∨ priv a) := by
    by_cases h : ∃ v, priv v
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, ?_, ?_, Or.inr ha⟩
      · rintro rfl
        exact irr _ ha.1
      · intro v hv
        by_contra hvne
        exact hbad ⟨v, a, hvne, hv.1, ha.1, hv.2, ha.2⟩
    · refine ⟨q, ?_, fun v hv => (h ⟨v, hv⟩).elim, Or.inl hq⟩
      rintro rfl
      exact irr _ hpq
  let F := insert a (E.erase p)
  have hout : p ∉ F := by
    simp [F, Ne.symm hne]
  have keep : ∀ x ∈ E, x ≠ p → x ∈ F := by
    exact fun x hx hxp => mem_insert_of_mem (mem_erase.mpr ⟨hxp, hx⟩)
  have hF : ∀ v, ∃ s ∈ F, s = v ∨ Adj s v := by
    intro v
    by_cases h : ∃ s ∈ E, s ≠ p ∧ (s = v ∨ Adj s v)
    · obtain ⟨s, hs, hsp, hsv⟩ := h
      exact ⟨s, keep s hs hsp, hsv⟩
    have huniq : ∀ s ∈ E, s = v ∨ Adj s v → s = p := by
      intro s hs hsv
      by_contra hsp
      exact h ⟨s, hs, hsp, hsv⟩
    obtain ⟨s, hs, hsv⟩ := hc v
    have hsp := huniq s hs hsv
    subst s
    rcases hsv with rfl | hsv
    · have hqp := huniq q hq (Or.inr (flip hpq))
      subst q
      exact (irr _ hpq).elim
    · exact ⟨a, mem_insert_self _ _, Or.inl (honly v ⟨hsv, huniq⟩).symm⟩
  have old : ∀ x ∈ F, ∀ y ∈ F, Adj x y → x ∈ E := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxe
    · rcases ha with h | h
      · exact h
      · rcases mem_insert.mp hy with hyx | hye
        · subst y
          exact (irr _ hxy).elim
        · exact ((mem_erase.mp hye).1
            (h.2 y (mem_erase.mp hye).2 (Or.inr (flip hxy)))).elim
    · exact (mem_erase.mp hxe).2
  have hstrict : crowded F ⊂ crowded E := by
    constructor
    · intro x hx
      obtain ⟨hxf, y, hyf, hxy⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨old x hxf y hyf hxy, y, old y hyf x hxf (flip hxy), hxy⟩
    · intro hsub
      have hpc : p ∈ crowded E := mem_filter.mpr ⟨hp, q, hq, hpq⟩
      exact hout (mem_filter.mp (hsub hpc)).1
  have hcard : F.card ≤ E.card := by
    exact (card_insert_le a (E.erase p)).trans_eq (card_erase_add_one hp)
  have hmin : cost E ≤ cost F := hcost.le.trans
    (Nat.find_min' hex (show feasible (cost F) from ⟨F, hcard.trans he, hF, rfl⟩))
  exact (Nat.not_lt_of_ge hmin) (Nat.add_lt_add_of_le_of_lt hcard (card_lt_card hstrict))

end StripeNormalize

namespace TorusJumpDischarge
open Finset

variable {ι : Type} [Fintype ι] (s : Equiv.Perm ι) (v j c : ι → ℕ)

/- Exact loss when the omitted centers of a partial permutation are restored
    to the count. The column containing the center pays for both adjacent
    columns. -/
set_option maxHeartbeats 3000000 in
theorem repaired
    (ha : ∀ x, 0 < j x →
      3*j x + j (s.symm x) + j (s x) ≤ 4 + (v (s.symm x) + v x + v (s x)) +
        (c (s.symm x) + 3*c x + c (s x)))
    (hb : ∀ x, 0 < j x → 0 < v (s.symm x) + v x + v (s x) +
        (c (s.symm x) + 3*c x + c (s x))) :
    let v' := fun y => v y + c y
    let j' := fun y => j y - c y
    (∑ x, j x) ≤ 2*(∑ x, v x) + 3*(∑ x, c x) +
      ∑ x, if 0 < j' (s.symm x) ∧ 0 < j' x ∧ 0 < j' (s x) ∧
        v' (s.symm x) + v' x + v' (s x) = 1 ∧
        v' (s.symm (s.symm x)) + v' (s (s x)) ≤ 1 then 1 else 0 := by
  let rigid (a b c d e l j k : ℕ) : ℕ :=
    if 0 < l ∧ 0 < j ∧ 0 < k ∧ b+c+d = 1 ∧ a+e ≤ 1 then 1 else 0

  let right (b c d e l j k : ℕ) : ℕ :=
    if j = 0 then 0 else if k = 0 then c else if l = 0 then 0 else
      if 2 ≤ c ∨ 0 < e then j - (b+d) else 0

  let left (a b c d e l j k : ℕ) : ℕ :=
    if j = 0 ∨ k = 0 then 0 else if l = 0 then c else
      if c = 1 ∧ e = 0 ∧ 2 ≤ a then j - (b+d) else 0

  let valid (b c d l j k : ℕ) : Prop :=
    0 < j → 0 < b+c+d ∧ 3*j+l+k ≤ 4+b+c+d

  have basic {b c d l j k : ℕ} (h : valid b c d l j k) : j ≤ b+c+d := by
    by_cases hj : 0 < j
    · obtain ⟨_,_⟩ := h hj
      omega
    · omega

  have right_bound {a b c t l j : ℕ} (d : ℕ)
      (h : valid a b c t l j) :
      right a b c d t l j ≤ b ∧ (0 < j → 0 < right a b c d t l j →
        0 < l ∧ (2 ≤ b ∨ 0 < d) ∧ 3 * right a b c d t l j + 2*c ≤ b+2) := by
    have hb := basic h
    unfold right
    split
    · omega
    · have z := (h (by omega)).2
      split
      · omega
      split
      · omega
      split <;> omega

  have left_bound {c d e j k t : ℕ} (b f : ℕ)
      (h : valid c d e j k t) :
      left b c d e f j k t ≤ d ∧ (0 < j → 0 < left b c d e f j k t →
        0 < k ∧ 2 ≤ b ∧ c = 0 ∧ d = 1 ∧ left b c d e f j k t = 1) := by
    have hb := basic h
    unfold left
    split
    · omega
    · have z := (h (by omega)).2
      split
      · omega
      split <;> omega

  have pay_self {b c d l j k : ℕ} (a e : ℕ)
      (h : valid b c d l j k) :
      j ≤ b+d + rigid a b c d e l j k +
        right b c d e l j k + left a b c d e l j k := by
    have hb := basic h
    by_cases hj : j ≤ b + d
    · omega
    have h1 := (h (by omega)).2
    by_cases hk : k = 0
    · have hr : right b c d e l j k = c := by simp [right, hk, show j ≠ 0 by omega]
      omega
    by_cases hl : l = 0
    · have hr : left a b c d e l j k = c := by simp [left, hl, hk, show j ≠ 0 by omega]
      omega
    by_cases hr : 2 ≤ c ∨ 0 < e
    · have eq : right b c d e l j k = j - (b+d) := by
        simp [right, hr, hk, hl, show j ≠ 0 by omega]
      omega
    by_cases ha : 2 ≤ a
    · have eq : left a b c d e l j k = j - (b+d) := by
        simp [left, ha, hk, hl, show c = 1 by omega, show e = 0 by omega, show j ≠ 0 by omega]
      omega
    have eq : rigid a b c d e l j k = 1 := by
      unfold rigid
      split <;> omega
    omega

  have pay_incoming {b c d l j k u v : ℕ} (h : valid b c d l j k)
      (hj : 0 < j)
      (hu : 0 < u → 0 < l ∧ (2 ≤ b ∨ 0 < d) ∧ 3*u+2*c ≤ b+2)
      (hv : 0 < v → 0 < k ∧ 2 ≤ b ∧ c = 0 ∧ d = 1 ∧ v = 1)
      (hin : 0 < u+v) : j+u+v ≤ b+d := by
    have z := (h hj).2
    by_cases h1 : 0 < u <;> by_cases h2 : 0 < v
    · obtain ⟨_,_,_⟩ := hu h1
      obtain ⟨_,_,_,_,_⟩ := hv h2
      omega
    · obtain ⟨_,_,_⟩ := hu h1
      omega
    · obtain ⟨_,_,_,_,_⟩ := hv h2
      omega
    · omega

  have local_pay {a b c d e l j k t z : ℕ} (q : ℕ)
      (hl : valid a b c t l j) (h : valid b c d l j k) (hk : valid c d e j k z) :
      j + right a b c d t l j + left b c d e q j k z ≤
        b+d + rigid a b c d e l j k + right b c d e l j k + left a b c d e l j k := by
    obtain ⟨hr,hr'⟩ := right_bound d hl
    obtain ⟨hu,hu'⟩ := left_bound b q hk
    by_cases hj : 0 < j
    · by_cases hg : 0 < right a b c d t l j + left b c d e q j k z
      · have hpay := pay_incoming h hj (hr' hj) (hu' hj) hg
        omega
      · have hpay := pay_self a e h
        omega
    · omega

  let rigidCut (s : Equiv.Perm ι) (v j : ι → ℕ) (x : ι) : ℕ :=
    rigid (v (s.symm (s.symm x))) (v (s.symm x)) (v x) (v (s x)) (v (s (s x)))
      (j (s.symm x)) (j x) (j (s x))


  have jump_bound (s : Equiv.Perm ι) (v j : ι → ℕ)
      (h : ∀ x, valid (v (s.symm x)) (v x) (v (s x)) (j (s.symm x)) (j x) (j (s x))) :
      (∑ x, j x) ≤ 2 * (∑ x, v x) + ∑ x, rigidCut s v j x := by
    let R := fun x => right (v (s.symm x)) (v x) (v (s x)) (v (s (s x)))
      (j (s.symm x)) (j x) (j (s x))
    let L := fun x => left (v (s.symm (s.symm x))) (v (s.symm x)) (v x) (v (s x))
      (v (s (s x))) (j (s.symm x)) (j x) (j (s x))
    have hx (x : ι) : j x + R (s.symm x) + L (s x) ≤
        v (s.symm x) + v (s x) + rigidCut s v j x + R x + L x := by
      have hm := h (s.symm x)
      have hp := h (s x)
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hm hp
      simp only [L, R, rigidCut, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact local_pay (v (s (s (s x)))) hm (h x) hp
    have z := sum_le_sum (s := univ) (fun x _ => hx x)
    simp only [sum_add_distrib, Equiv.sum_comp s.symm R, Equiv.sum_comp s L,
      Equiv.sum_comp s.symm v, Equiv.sum_comp s v] at z
    omega

  let v' := fun y => v y + c y
  let j' := fun y => j y - c y
  have h (x : ι) :
      valid (v' (s.symm x)) (v' x) (v' (s x)) (j' (s.symm x)) (j' x) (j' (s x)) := by
    intro hpos
    dsimp [j'] at hpos
    dsimp [v', j']
    have hh := ha x (by omega)
    have hi := hb x (by omega)
    constructor <;> omega
  have p := jump_bound s v' j' h
  have q : (∑ x, j x) ≤ ∑ x, (j' x + c x) := by
    exact sum_le_sum fun x _ => by dsimp [j']; omega
  have hsum : (∑ x, v' x) = (∑ x, v x) + ∑ x, c x := sum_add_distrib
  rw [hsum] at p
  rw [sum_add_distrib] at q
  change (∑ x, j x) ≤ 2*(∑ x, v x) + 3*(∑ x, c x) + ∑ x, rigidCut s v' j' x
  omega

theorem rank_average {n J E A : ℕ}
    (h : ∃ (σ : Equiv.Perm (Fin n)) (a b c : Fin n → ℕ),
      (∑ i, a i) = A ∧ (∑ i, b i) + 3*J = 4 + ∑ i, c i ∧
      (∑ i, c i) ≤ E ∧
      ∀ i, (a i + c i + c (σ i)) % 3 = (2 + b i + b (σ i)) % 3) :
    2*n + 12*J ≤ A + 16 + 6*E := by
  obtain ⟨σ,a,b,c,ha,hb,hc,hr⟩ := h
  have h1 (i) : 2 ≤ a i + 2*b i + 2*b (σ i) + c i + c (σ i) := by
    have h2 := hr i
    omega
  have h3 := sum_le_sum (s := univ) (fun i _ => h1 i)
  simp only [sum_add_distrib, ← mul_sum, Equiv.sum_comp σ b,
    Equiv.sum_comp σ c, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  omega

theorem small_jump {m r K A J V Q τ P : ℕ}
    (hm : m = 5*r+1) (hK : K+2 ≤ m*r+3*r)
    (hj : J + K = m*(r+1) + V + τ)
    (ha : 2*A + m*(3*r+1) + 3*τ = 3*K + 3*Q)
    (hv : V + 2*Q ≤ A) (hq : Q ≤ τ)
    (hlock : P ≤ 5 ∧ (0 < P → 2*(r+1) ≤ A+7))
    (hjmp : J ≤ 2*V + 3*τ + P)
    (hbig : A+10 < 2*(r+1) → 2*J ≤ 3*V+5*τ) : False := by
  rw [mul_add, mul_one] at hj
  rw [mul_add, mul_one, mul_left_comm m 3] at ha
  by_cases h : A+10 < 2*(r+1)
  · have hp := hbig h
    omega
  obtain ⟨_,hl⟩ := hlock
  by_cases hp : 0 < P
  · have hpp := hl hp
    omega
  omega

theorem sum_big {A r : ℕ}
    (hi : A+10 < 2*(r+1))
    (ha : ∀ x, 2*(r+1) + 12*j x ≤ A + 16 + 6*
      (v (s.symm x) + v x + v (s x) + (c (s.symm x) + 3*c x + c (s x)))) :
    2*(∑ x, j x) ≤ 3*(∑ x, v x) + 5*(∑ x, c x) := by
  have hh (x : ι) : 2*j x ≤
      v (s.symm x) + v x + v (s x) + (c (s.symm x) + 3*c x + c (s x)) := by
    have hp := ha x
    omega
  have hz := sum_le_sum (s := univ) (fun i _ => hh i)
  simp only [sum_add_distrib, ← mul_sum, Equiv.sum_comp s v, Equiv.sum_comp s.symm v,
    Equiv.sum_comp s c, Equiv.sum_comp s.symm c] at hz
  omega

set_option maxHeartbeats 1400000 in
theorem obstruct {m r : ℕ} [NeZero m] (hm : m = 5*r+1)
    (D T : Finset (ZMod m × ZMod m)) (f g : ZMod m × ZMod m → ℕ)
    (hK : D.card + 2 ≤ m*r + 3*r)
    (ht : T ⊆ D)
    (hperm :
    (∀ p ∈ T, (f p = 1 ∧ g p = 0) ∨ (f p = 0 ∧ g p = 1) ∨
      (f p = 1 ∧ g p = 1) ∨ (f p = 1 ∧ g p = 2) ∨ (f p = 2 ∧ g p = 1)) ∧
    Set.BijOn (fun p : ZMod m × ZMod m =>
      (p.1 + (f p : ZMod m), p.2 - (g p : ZMod m))) ↑T ↑T ∧
    (∑ p ∈ T, f p) = m * (r+1) ∧ (∑ p ∈ T, g p) = m * (2*r))
    (hq :
    (∑ p ∈ T, if f p + g p = 2 then 1 else 0 : ℕ) ≤ (D \ T).card) :
  let v := fun x : ZMod m => (∑ p ∈ T, if p.1 = x ∧ f p = 0 then 1 else 0 : ℕ);
  let j := fun x : ZMod m => (∑ p ∈ T, if p.1 + 1 = x ∧ f p = 2 then 1 else 0 : ℕ);
  let c := fun x : ZMod m => (∑ p ∈ D \ T, if p.1 = x then 1 else 0 : ℕ);
  let A := (∑ p ∈ T, if f p + g p = 1 then 1 else if f p + g p = 2 then 2 else 0 : ℕ);
    (∀ x, 3*j x + j (x-1) + j (x+1) ≤
      4 + (v (x-1) + v x + v (x+1)) + (c (x-1) + 3*c x + c (x+1))) →
    (A+7 ≤ 2*(r+1) → (∀ x : ZMod m, ∃ (σ : Equiv.Perm (Fin (r+1))) (a b u : Fin (r+1) → ℕ),
        (∑ i, a i) = A ∧ (∑ i, b i) + 3*j x = 4 + ∑ i, u i ∧
        (∑ i, u i) ≤ v (x-1) + v x + v (x+1) + (c (x-1) + 3*c x + c (x+1)) ∧
        ∀ i, (a i + u i + u (σ i)) % 3 = (2 + b i + b (σ i)) % 3)) →
    (A+7 ≤ 2*(r+1) → (
    let v' := fun y => v y + c y;
    let j' := fun y => j y - c y;
    let P := (∑ x : ZMod m,
      if 0 < j' (x-1) ∧ 0 < j' x ∧ 0 < j' (x+1) ∧
        v' (x-1) + v' x + v' (x+1) = 1 ∧
        v' (x-1-1) + v' (x+1+1) ≤ 1 then 1 else 0 : ℕ);
    P ≤ 5 ∧ (0 < P → 2*(r+1) ≤ A+7))) → False := by
  intro v j c A hcol hcuts hlock
  obtain ⟨hstep,_,hs,htot⟩ := hperm
  let Q := (∑ p ∈ T, if f p + g p = 2 then 1 else 0 : ℕ)
  let τ := (D \ T).card
  have htau : τ + T.card = D.card := by
    change (D \ T).card + T.card = D.card
    exact Finset.card_sdiff_add_card_eq_card ht
  have hc : (∑ x, c x) = τ := by
    unfold c τ
    rw [sum_comm]
    simp
  have hv0 : (∑ x, v x) = ∑ p ∈ T, if f p = 0 then (1:ℕ) else 0 := by
    unfold v
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro p _
    by_cases h : f p = 0 <;> simp [h]
  have hj0 : (∑ x, j x) = ∑ p ∈ T, if f p = 2 then (1:ℕ) else 0 := by
    unfold j
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro p _
    by_cases h : f p = 2 <;> simp [h]
  have heach (p) (hp : p ∈ T) :
      (if f p = 2 then 1 else 0) + 1 = f p + (if f p = 0 then 1 else 0) := by
    have h := hstep p hp
    split_ifs <;> omega
  have hj : (∑ x, j x) + D.card = m*(r+1) + (∑ x, v x) + τ := by
    have t := sum_congr (s₁ := T) rfl heach
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at t
    omega
  have hsize (p) (hp : p ∈ T) :
      2*(if f p + g p = 1 then 1 else if f p + g p = 2 then 2 else 0) +
        (f p + g p) = 3 + 3*(if f p + g p = 2 then 1 else 0) := by
    have h := hstep p hp
    split_ifs <;> omega
  have ha : 2*A + m*(3*r+1) + 3*τ = 3*D.card + 3*Q := by
    have t := sum_congr (s₁ := T) rfl hsize
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at t
    have ee : m*(3*r+1) = m*(r+1) + m*(2*r) := by
      rw [← mul_add]
      congr 1
      omega
    unfold A Q
    omega
  have hv : (∑ x, v x) + 2*Q ≤ A := by
    rw [hv0]
    unfold Q A
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro p hp
    have h := hstep p hp
    split_ifs <;> omega
  let s : Equiv.Perm (ZMod m) := ⟨fun x => x+1, fun x => x-1,
    fun x => add_sub_cancel_right x 1, fun x => sub_add_cancel x 1⟩
  have hlow : A + 7 ≤ 2*(r+1) := by
    rw [mul_add, mul_one, mul_left_comm m 3] at ha
    change Q ≤ τ at hq
    omega
  have h1 (x) := rank_average (hcuts hlow x)
  have h2 (x : ZMod m) (hx : 0 < j x) :
      0 < v (x-1)+v x+v (x+1) + (c (x-1)+3*c x+c (x+1)) := by
    have hh := h1 x
    omega
  have h3 := repaired s v j c (fun x _ => hcol x) h2
  have h4 := sum_big s v j c (r := r) (A := A)
  rw [hc] at h3
  refine small_jump hm hK hj ha hv hq (hlock hlow) h3 ?_
  intro hb
  have hh := h4 hb h1
  rw [hc] at hh
  exact hh

end TorusJumpDischarge

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a094087_R1_H1_R3.H2 := by
  intro h1 h2 h3 r hr m _ D hd _ hsize
  have hm : m = 5*r+1 := rfl
  have hm5 : 5 ≤ m := by omega
  obtain ⟨U,hu,hud,huP⟩ := StripeNormalize.stripe_normal hm5 D hd
  obtain ⟨ρ,hρ,T,f,g,hT,hperm,hq⟩ := h1 r m hr hm U hud huP (by omega)
  let E := U.image ρ
  have hin (p) (hp : p ∈ U) : ρ p ∈ E := mem_image_of_mem ρ hp
  have hE : ∀ z, ∃ p ∈ E, p = z ∨ Adj p z := by
    intro z
    obtain ⟨a,rfl⟩ := ρ.surjective z
    obtain ⟨p,hp,hpa⟩ := hud a
    refine ⟨ρ p,hin p hp,?_⟩
    exact hpa.imp (congrArg ρ) (hρ p a).mpr
  have heP : ∀ p ∈ E, (∃ q ∈ E, Adj p q) →
      ∃ a b : ZMod m × ZMod m, a ≠ b ∧ Adj p a ∧ Adj p b ∧
        (∀ q ∈ E, q = a ∨ Adj q a → q = p) ∧
        (∀ q ∈ E, q = b ∨ Adj q b → q = p) := by
    rintro p hp ⟨q,hq0,hpq⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hq0
    obtain ⟨a,b,hn,ha,hb,hpa,hpb⟩ := huP i hi ⟨l,hl,(hρ i l).mp hpq⟩
    refine ⟨ρ a,ρ b,fun e => hn (ρ.injective e),(hρ i a).mpr ha,(hρ i b).mpr hb,?_,?_⟩
    · intro y hy hya
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact congrArg ρ (hpa w hw (hya.imp (fun h => ρ.injective h) (hρ w a).mp))
    · intro y hy hyb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact congrArg ρ (hpb w hw (hyb.imp (fun h => ρ.injective h) (hρ w b).mp))
  have hEk : E.card + 2 ≤ m*r + 3*r := by
    have hcard : E.card = U.card := card_image_of_injective U ρ.injective
    omega
  exfalso
  apply TorusJumpDischarge.obstruct hm E T f g hEk hT hperm hq
  · intro x
    obtain ⟨hstep,hp,hs,_⟩ := hperm
    have hf : ∀ p ∈ T, f p ≤ 2 := by
      intro p h
      have he := hstep p h
      omega
    have hv : ∀ p ∈ T, f p = 0 → g p = 1 := by
      intro p h
      have he := hstep p h
      omega
    have flow := StripeFlux.stripe_flow (r+1) T f g hf hp hs
    have cover := StripeCover.stripe_cover hm5 E T f g hE hT hv hp x
    have mass (y : ZMod m) :
        (∑ p ∈ E \ T, if p.1 = y then 1 else 0 : ℕ) +
        (∑ p ∈ T, if p.1 = y then 1 else 0 : ℕ) =
        (∑ p ∈ E, if p.1 = y then 1 else 0 : ℕ) :=
      sum_sdiff hT
    have a := flow (x-1)
    have b := flow x
    have c0 := flow (x+1)
    have d := mass (x-1)
    have e := mass x
    have h := mass (x+1)
    dsimp only
    omega
  · exact h2 r m hr hm E hE heP T f g hT hperm
  · exact h3 r m hr hm E hE heP T f g hT hperm

end OMA.R_oeis_a094087_R1_H1_R3_H2_R2
