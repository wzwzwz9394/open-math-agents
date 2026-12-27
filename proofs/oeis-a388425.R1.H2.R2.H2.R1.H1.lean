import OMAReductions.R_oeis_a388425_R1_H2_R2_H2_R1

-- Step oeis-a388425.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a388425.R1.H2.R2.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ t : ℕ, t ≤ 300 → (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j) - 1)/11 + 1) →     ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3)

-- Source: https://oeis.org/A388425 and https://oeis.org/A368558
-- Credit: Jason Yuen for the question, @max-otc for the formal statement,
-- @jh005479-sudo for R1 (periodic_digit_count and denominator_tripling),
-- @MBimrose for the reduction, and @vavo for the coprime-period idea
-- (root board note 2607711, https://lefttosolve.com/p/oeis-a388425).

/-!
# Consecutive Cantor grid counts

Every even number from 2 through 20,000,000 occurs. The construction
also gives the scaled and translated families at the end of the file.
The finite hypothesis follows without its exclusion.

* Write R(p) = (3^p-1)/2. For d dividing R(p) and e dividing R(q),
  with p and q coprime, the grid of denominator de in the Cantor set
  is exactly the union of the d and e grids. We prove this using
  remainders modulo 2de. On the rectangular array of ternary digits,
  every mixed difference vanishes. Each digit is 0 or 2, so the
  sequence has period p or period q. The two grids share the endpoints.
* Consequently the quantity A368558(d)/2 - 1 is additive for these
  products. Each row below gives this quantity and the divisor of R(p)
  by which to divide to obtain d. A base-B integer packs the counts of
  ternary words by residue. The bound B > 2^p prevents carries.
* Each set bit certifies an attainable quantity. At each stage we
  either skip a prime or select a row using that prime and combine it
  with rows on disjoint prime supports. The common period recorded for
  each stage is a multiple of every period used in that stage.

All 306 row checks and the final ten-million-bit equality use kernel
reduction. Neither a numerical search nor an external table is trusted.
-/

namespace CantorCounts

open OMA.S_oeis_a388425

/-- Removing the common factor two from the repunits makes the
denominators for two coprime lengths coprime too. -/
def rep (p : ℕ) := (3^p-1)/2

theorem rep_eq (p : ℕ) : 2*rep p+1 = 3^p := by
  have h : 3^p % 2 = 1 := by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ]; omega
  have hpos : 0 < (3:ℕ)^p := by positivity
  unfold rep
  omega

theorem twice (p : ℕ) : 3^p-1 = 2*rep p := by have := rep_eq p; omega

theorem extend (p q : ℕ) : rep p ∣ rep (p*q) := by
  have h : 1 ≡ 3^p [MOD 2*rep p] := by
    apply (Nat.modEq_iff_dvd' (by have := rep_eq p; omega)).mpr
    rw [twice]
  have z := h.pow q
  rw [one_pow,← pow_mul] at z
  have v := z.dvd'
  rw [twice] at v
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) v

theorem disjoint {p q : ℕ} (h : p.Coprime q) : (rep p).Coprime (rep q) := by
  have e := Nat.pow_sub_one_gcd_pow_sub_one 3 p q
  rw [h.gcd_eq_one, twice, twice, Nat.gcd_mul_left] at e
  change 2 * Nat.gcd (rep p) (rep q) = 2 at e
  show Nat.gcd (rep p) (rep q) = 1
  omega

structure Den (d p : ℕ) : Prop where
  pos : 0 < d
  per : 0 < p
  div : d ∣ rep p

variable {d e p q : ℕ}

theorem Den.three (hd : Den d p) : ¬ 3 ∣ d := by
  intro h
  have h1 := h.trans hd.div
  have h2 : 3 ∣ 3^p := dvd_pow_self _ hd.per.ne'
  rw [← rep_eq p] at h2
  omega

theorem Den.sep (hd : Den d p) (he : Den e q) (h : p.Coprime q) : d.Coprime e :=
  (disjoint h).of_dvd hd.div he.div

theorem Den.combine (hd : Den d p) (he : Den e q) (h : p.Coprime q) :
    Den (d*e) (p*q) := by
  refine ⟨Nat.mul_pos hd.pos he.pos,Nat.mul_pos hd.per he.per,?_⟩
  apply (hd.sep he h).mul_dvd_of_dvd_of_dvd
  · exact hd.div.trans (extend p q)
  · rw [mul_comm]; exact he.div.trans (extend q p)

theorem Den.coeff (hd : Den d p) : ∃ s, 0 < s ∧ d*s+1=3^p := by
  obtain ⟨s,h⟩ := hd.div
  have h1 : d*(2*s)+1=3^p := by rw [← rep_eq p,h];ring
  have h2 := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hd.per.ne'
  exact ⟨2*s,by by_contra! e;rw [show 2*s = 0 by omega] at h1;simp at h1;omega,h1⟩

end CantorCounts

namespace CantorCounts

/-- For a Cantor point i/D, the iterated remainders are obtained by
discarding digits 0 or 2. We keep the factor 2 in the modulus. -/
def walk (D i j : ℕ) := 3^j*i % (2*D)

variable {D i x : ℕ}

theorem step (hD : 0 < D) (hm : ¬ 3 ∣ D) (hx : x < D)
    (c : (x : ℝ)/D ∈ cantorSet) :
    let y := (3*x) % (2*D)
    y < D ∧ (y : ℝ)/D ∈ cantorSet ∧ (3*x = y ∨ 3*x = 2*D+y) := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast hD
  rw [cantorSet_eq_union_halves] at c
  dsimp only
  rcases c with ⟨v,hv,h⟩ | ⟨v,hv,h⟩
  · have e : 3*(x:ℝ) = v*D := by
      have t := (eq_div_iff dp.ne').mp h
      linarith
    have bound := mul_le_mul_of_nonneg_right (cantorSet_subset_unitInterval hv).2 dp.le
    have low : 3*x ≤ D := by exact_mod_cast (show 3*(x:ℝ) ≤ D by linarith)
    have u : 3*x < D := lt_of_le_of_ne low (fun h => hm ⟨x,h.symm⟩)
    rw [Nat.mod_eq_of_lt (show 3*x < 2*D by omega)]
    refine ⟨u,?_,Or.inl rfl⟩
    have r : ((3*x:ℕ):ℝ)/D = v := by
      rw [div_eq_iff dp.ne']; push_cast; exact e
    rw [r];exact hv
  · have e : 3*(x:ℝ) = 2*D+v*D := by
      have t := (eq_div_iff dp.ne').mp h
      linarith
    have g := mul_nonneg (cantorSet_subset_unitInterval hv).1 dp.le
    have b : 2*D ≤ 3*x := by exact_mod_cast (show 2*(D:ℝ) ≤ 3*x by linarith)
    rw [Nat.mod_eq_sub_mod b,Nat.mod_eq_of_lt (show 3*x-2*D < 2*D by omega)]
    refine ⟨by omega,?_,Or.inr (by omega)⟩
    have r : ((3*x-2*D:ℕ):ℝ)/D = v := by
      rw [div_eq_iff dp.ne',Nat.cast_sub b]; push_cast; linarith
    rw [r];exact hv

theorem walk_start (hi : i < D) : walk D i 0 = i := by
  unfold walk
  rw [pow_zero,one_mul,Nat.mod_eq_of_lt (by omega)]

theorem walk_next (D i k : ℕ) : walk D i (k+1) = (3*walk D i k) % (2*D) := by
  unfold walk
  rw [pow_succ', mul_assoc, Nat.mul_mod_mod]

theorem walk_ok (hm : ¬ 3 ∣ D) (hi : i < D) (hc : (i:ℝ)/D ∈ cantorSet) (k : ℕ) :
    walk D i k < D ∧ ((walk D i k : ℕ):ℝ)/D ∈ cantorSet := by
  induction k with
  | zero => rw [walk_start hi];exact ⟨hi,hc⟩
  | succ k ih =>
    rw [walk_next]
    have e := step (by omega) hm ih.1 ih.2
    exact ⟨e.1,e.2.1⟩

def mark (x : ℕ → ℕ) (k : ℕ) : ℤ := 3*(x k:ℤ)-x (k+1)

theorem marks (hm : ¬ 3 ∣ D) (hi : i < D) (hc : (i:ℝ)/D ∈ cantorSet) (k : ℕ) :
    mark (walk D i) k = 0 ∨ mark (walk D i) k = 2*(D:ℤ) := by
  have a := walk_ok hm hi hc k
  have e := (step (by omega) hm a.1 a.2).2.2
  unfold mark
  rw [walk_next]
  omega

/-- The two-step mixed difference is zero modulo 2D. Its two sums
are both strictly below 2D, so they are equal as natural numbers. -/
theorem rect {d e p q : ℕ} (hd : Den d p) (he : Den e q)
    (hb : ∀ k, walk (d*e) i k < d*e) (k : ℕ) :
    walk (d*e) i (k+p+q) + walk (d*e) i k =
      walk (d*e) i (k+p) + walk (d*e) i (k+q) := by
  obtain ⟨s,_,hs⟩ := hd.coeff
  obtain ⟨v,hv⟩ := he.div
  have hq : 3^q = 2*(e*v)+1 := by rw [← rep_eq q,hv]
  let L := 3^(k+p+q)*i+3^k*i
  let R := 3^(k+p)*i+3^(k+q)*i
  have eq : L = R + 2*(d*e)*(3^k*i*s*v) := by
    unfold L R
    simp only [pow_add, ← hs, hq]
    ring
  have same : L % (2*(d*e)) = R % (2*(d*e)) := by rw [eq,Nat.add_mul_mod_self_left]
  have a := hb (k+p+q)
  have b := hb k
  have c := hb (k+p)
  have f := hb (k+q)
  have l : walk (d*e) i (k+p+q)+walk (d*e) i k < 2*(d*e) := by omega
  have r : walk (d*e) i (k+p)+walk (d*e) i (k+q) < 2*(d*e) := by omega
  rw [← Nat.mod_eq_of_lt l, ← Nat.mod_eq_of_lt r]
  unfold walk
  rw [← Nat.add_mod, ← Nat.add_mod]
  exact same

end CantorCounts

namespace CantorCounts

open Function

variable {p q D i : ℕ} {x : ℕ → ℕ} {m : ℕ → ℤ}

def changeAt (m : ℕ → ℤ) (p k : ℕ) := m (k+p)-m k

theorem map_congr {g : ℕ → ℤ} {a u v : ℕ} (h : Periodic g a)
    (e : u ≡ v [MOD a]) : g u = g v := by
  rw [← h.map_mod_nat u, ← h.map_mod_nat v]
  exact congrArg g e

/-- A rectangular array with entries from two values and zero mixed
differences must be constant along one of the two directions. -/
theorem dichotomy (co : p.Coprime q) (marks : ∀ k, m k = 0 ∨ m k = 2*(D:ℤ))
    (square : ∀ k, m (k+p+q)+m k = m (k+p)+m (k+q)) :
    Periodic m p ∨ Periodic m q := by
  have e1 : Periodic (changeAt m p) q := by
    intro k
    unfold changeAt
    rw [show k+q+p = k+p+q by omega]
    have := square k
    omega
  have e2 : Periodic (changeAt m q) p := by
    intro k
    unfold changeAt
    have := square k
    omega
  by_contra! h
  obtain ⟨u,hu⟩ := not_forall.mp h.1
  obtain ⟨v,hv⟩ := not_forall.mp h.2
  obtain ⟨k,kv,ku⟩ := Nat.chineseRemainder co v u
  have a := map_congr e1 ku
  have b := map_congr e2 kv
  unfold changeAt at a b
  have c := square k
  have k0 := marks k
  have k1 := marks (k+p)
  have k2 := marks (k+q)
  have k3 := marks (k+p+q)
  omega

theorem mark_rect (h : ∀ k, x (k+p+q)+x k = x (k+p)+x (k+q)) (k : ℕ) :
    mark x (k+p+q)+mark x k = mark x (k+p)+mark x (k+q) := by
  have a := h k
  have b := h (k+1)
  rw [show k+1+p = k+p+1 by omega, show k+p+1+q = k+p+q+1 by omega,
    show k+1+q = k+q+1 by omega] at b
  unfold mark
  omega

/-- If the digits repeat, a difference of states would grow by a
factor of three at each step despite the common upper bound. -/
theorem returns (hb : ∀ k, x k < D) (h : Periodic (mark x) p) : x p = x 0 := by
  have step (k : ℕ) : x (k+p)+3^k*x 0 = x k+3^k*x p := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      have t := h k
      unfold mark at t
      rw [show k+1+p=k+p+1 by omega,pow_succ',mul_assoc,mul_assoc]
      omega
  have grow (k : ℕ) : k < 3^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  have hi := step D
  have hu := hb (D+p)
  have hv := hb D
  rcases lt_trichotomy (x p) (x 0) with a|a|a
  · have u := Nat.mul_le_mul_left (3^D) (show x p+1 ≤ x 0 from a)
    rw [mul_add,mul_one] at u
    have := grow D
    omega
  · exact a
  have u := Nat.mul_le_mul_left (3^D) (show x 0+1 ≤ x p from a)
  rw [mul_add,mul_one] at u
  have := grow D
  omega

variable {d e : ℕ}

theorem project (he : Den e q) (co : p.Coprime q)
    (h : walk (d*e) i p = i) : e ∣ i := by
  have b : i ≡ 3^p*i [MOD 2*(d*e)] := by
    unfold walk at h
    show i % (2*(d*e)) = 3^p*i % (2*(d*e))
    conv_lhs => rw [← h]
    rw [Nat.mod_mod]
  have a := b.dvd'
  rw [← Nat.sub_one_mul,twice,mul_assoc] at a
  have h1 : e ∣ rep p*i :=
    (dvd_mul_left e d).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) a)
  have g : e.Coprime (rep p) := (disjoint co).symm.coprime_dvd_left he.div
  exact g.dvd_of_dvd_mul_left h1

theorem separate (hd : Den d p) (he : Den e q) (co : p.Coprime q)
    (hi : i ≤ d*e) (hc : (i:ℝ)/(d*e:ℕ) ∈ cantorSet) : e ∣ i ∨ d ∣ i := by
  rcases hi.eq_or_lt with hi|hi
  · exact Or.inl (hi.symm ▸ dvd_mul_left e d)
  have hm := (hd.combine he co).three
  have hb (k : ℕ) := (walk_ok hm hi hc k).1
  have choice := dichotomy co (marks hm hi hc) (mark_rect (rect hd he hb))
  rcases choice with h|h
  · exact Or.inl (project he co ((returns hb h).trans (walk_start hi)))
  · have e' := (returns hb h).trans (walk_start hi)
    rw [mul_comm d e] at e'
    exact Or.inr (project hd co.symm e')

end CantorCounts

namespace CantorCounts
open OMA.S_oeis_a388425 Finset

noncomputable def grid (d : ℕ) : Finset ℕ := by
  classical
  exact (range (d+1)).filter (fun i => (i:ℝ)/d ∈ cantorSet)

theorem mem {i d : ℕ} : i ∈ grid d ↔ i ≤ d ∧ (i:ℝ)/d ∈ cantorSet := by
  classical
  simp [grid]

theorem size (d : ℕ) : (grid d).card = A368558 d := by
  rw [← Set.ncard_coe_finset, A368558]
  congr 1
  ext
  exact mem

theorem one_C : (1 : ℝ) ∈ cantorSet := by
  apply Set.mem_iInter.mpr
  intro k
  induction k with
  | zero => change (1:ℝ) ∈ Set.Icc (0:ℝ) 1; simp
  | succ k ih =>
    rw [preCantorSet_succ]
    right
    exact ⟨1,ih,by norm_num⟩

theorem endpoints {D : ℕ} (h : 0 < D) : 0 ∈ grid D ∧ D ∈ grid D := by
  have ne : (D:ℝ) ≠ 0 := by positivity
  exact ⟨mem.mpr ⟨by omega,by simpa using zero_mem_cantorSet⟩,
    mem.mpr ⟨le_rfl,by rw [div_self ne];exact one_C⟩⟩

theorem scale {d e i : ℕ} (he : 0 < e) :
    i ∈ (grid d).image (·*e) ↔ i ∈ grid (d*e) ∧ e ∣ i := by
  have eq (j : ℕ) : j*e ∈ grid (d*e) ↔ j ∈ grid d := by
    have e' : (e:ℝ) ≠ 0 := by positivity
    rw [mem,mem,Nat.mul_le_mul_right_iff he, Nat.cast_mul,Nat.cast_mul,
      mul_div_mul_right _ _ e']
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨(eq j).mpr hj,dvd_mul_left _ _⟩
  rintro ⟨h,j,rfl⟩
  rw [mul_comm e j] at h ⊢
  exact mem_image.mpr ⟨j,(eq j).mp h,rfl⟩

theorem additive {p q d e : ℕ} (hd : Den d p) (he : Den e q) (co : p.Coprime q) :
    A368558 (d*e) + 2 = A368558 d + A368558 e := by
  let s := (grid d).image (·*e)
  let t := (grid e).image (·*d)
  have hs (i : ℕ) : i ∈ s ↔ i ∈ grid (d*e) ∧ e ∣ i := scale he.pos
  have ht (i : ℕ) : i ∈ t ↔ i ∈ grid (d*e) ∧ d ∣ i := by
    rw [mul_comm d e]
    exact scale hd.pos
  have union : s ∪ t = grid (d*e) := by
    ext i
    rw [mem_union,hs,ht]
    constructor
    · rintro (h|h) <;> exact h.1
    intro h
    have z := mem.mp h
    exact (separate hd he co z.1 z.2).imp (fun a => ⟨h,a⟩) (fun a => ⟨h,a⟩)
  have pos := Nat.mul_pos hd.pos he.pos
  have both : s ∩ t = ({0,d*e} : Finset ℕ) := by
    ext i
    rw [mem_inter,hs,ht,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨hi,ei⟩,_,di⟩
      by_cases z : i = 0
      · exact Or.inl z
      exact Or.inr (le_antisymm (mem.mp hi).1
        (Nat.le_of_dvd (by omega) ((hd.sep he co).mul_dvd_of_dvd_of_dvd di ei)))
    obtain ⟨z,f⟩ := endpoints pos
    rintro (rfl|rfl)
    · exact ⟨⟨z,dvd_zero _⟩,z,dvd_zero _⟩
    exact ⟨⟨f,dvd_mul_left _ _⟩,f,dvd_mul_right _ _⟩
  have c := card_union_add_card_inter s t
  have ss : s.card = (grid d).card :=
    card_image_of_injective _ (fun _ _ a => Nat.eq_of_mul_eq_mul_right he.pos a)
  have tt : t.card = (grid e).card :=
    card_image_of_injective _ (fun _ _ a => Nat.eq_of_mul_eq_mul_right hd.pos a)
  have cnt : ({0,d*e} : Finset ℕ).card = 2 := by
    rw [card_pair (by omega : (0:ℕ) ≠ d*e)]
  rw [union,both,cnt,ss,tt,size,size,size] at c
  exact c

/-- The parameter c is half the count, minus one. -/
def Attains (p c : ℕ) := ∃ d, Den d p ∧ A368558 d = 2*(c+1)

theorem combine {p q a b : ℕ} (x : Attains p a) (y : Attains q b) (co : p.Coprime q) :
    Attains (p*q) (a+b) := by
  obtain ⟨d,hd,ha⟩ := x
  obtain ⟨e,he,hb⟩ := y
  refine ⟨d*e,hd.combine he co,?_⟩
  have := additive hd he co
  omega

theorem witness {p c : ℕ} (h : Attains p c) :
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(c+1) := by
  obtain ⟨d,hd,eq⟩ := h
  obtain ⟨s,_,hs⟩ := hd.coeff
  exact ⟨p,d,s,hd.per,hd.pos,hd.three,hs,eq⟩

end CantorCounts

namespace CantorCounts

open OMA.S_oeis_a388425 Finset

def words : ℕ → Finset ℕ :=
  Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))

theorem below {w k : ℕ} (hw : w ∈ words k) : w < 3^k := by
  induction k generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ k ih =>
    change w ∈ words k ∪ (words k).image (fun j => 2*3^k+j) at hw
    rw [pow_succ]
    rcases mem_union.mp hw with h|h
    · have := ih h;omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := ih hj
    omega

theorem double (k : ℕ) (g : ℕ → ℕ) :
    ∑ w ∈ words (k+1), g w =
      (∑ w ∈ words k, g w) + ∑ w ∈ words k, g (2*3^k+w) := by
  change ∑ w ∈ words k ∪ (words k).image (fun j => 2*3^k+j), g w = _
  have ne : Disjoint (words k) ((words k).image (fun j => 2*3^k+j)) := by
    rw [disjoint_left]
    intro i hi hm
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    have := below hi
    omega
  rw [sum_union ne, sum_image]
  intro i _ j _ h
  exact Nat.add_left_cancel h

theorem count (k : ℕ) : (words k).card = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have d := double k (fun _ => 1)
    simpa [ih, pow_succ, mul_two] using d

theorem even_word {w k : ℕ} (hw : w ∈ words k) : 2 ∣ w := by
  induction k generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ k ih =>
    change w ∈ words k ∪ (words k).image (fun j => 2*3^k+j) at hw
    rcases mem_union.mp hw with h|h
    · exact ih h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact dvd_add (dvd_mul_right _ _) (ih hj)

/-- Every word is even. Dividing the exponents by two halves the
size of every packed residue table. -/
def total (B k : ℕ) := ∑ w ∈ words k, B^(w/2)
def small (B s k : ℕ) := ∑ w ∈ words k, B^((w/2)%s)

theorem total_step (B k : ℕ) : total B (k+1) = total B k + total B k * B^(3^k) := by
  unfold total
  rw [double, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show (2*3^k+i)/2 = 3^k+i/2 by omega,pow_add,mul_comm]

/-- Count the multiples of s amongst the ternary words. -/
theorem count_formula {k d s : ℕ} (hk : 0 < k) (hd : 0 < d) (hs : 0 < s)
    (eq : d*s+1=3^k) :
    A368558 d = ((words k).filter (s ∣ ·)).card := by
  let indices := (range (d+1)).filter fun i => i*s ∈ words k
  have a : A368558 d = indices.card :=
    ParallelA388425.periodic_digit_count k d s hk hd eq
  have h : indices.image (·*s) = (words k).filter (s ∣ ·) := by
    ext w
    simp only [indices,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨i,⟨_,hi⟩,rfl⟩
      exact ⟨hi,dvd_mul_left _ _⟩
    rintro ⟨hw,i,rfl⟩
    rw [mul_comm s i] at hw ⊢
    have h1 := below hw
    have h2 : i ≤ d := Nat.le_of_mul_le_mul_right (by omega) hs
    exact ⟨i,⟨by omega,hw⟩,rfl⟩
  rw [← h,card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_right hs e),a]

theorem half_count {k d s : ℕ} (hk : 0 < k) (hd : 0 < d) (hs : 0 < s)
    (eq : d*(2*s)+1=3^k) :
    A368558 d = ((words k).filter (fun w => s ∣ w/2)).card := by
  rw [count_formula hk hd (by omega : 0 < 2*s) eq]
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  have e := Nat.mul_div_cancel' (even_word hi)
  constructor
  · intro h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by rwa [e])
  intro h
  rw [← e]
  exact Nat.mul_dvd_mul_left 2 h

theorem low {k s B : ℕ} (h : 2^k < B) :
    small B s k % B = ((words k).filter (fun w => s ∣ w/2)).card := by
  have b : 1 < B := lt_of_le_of_lt (by exact Nat.one_le_pow k 2 (by decide)) h
  have e (w : ℕ) : B^((w/2)%s) % B = if s ∣ w/2 then 1 else 0 := by
    by_cases a : s ∣ w/2
    · rw [if_pos a,Nat.mod_eq_zero_of_dvd a,pow_zero,Nat.mod_eq_of_lt b]
    · rw [if_neg a]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (mt Nat.dvd_of_mod_eq_zero a))
  have t : ((words k).filter (fun w => s ∣ w/2)).card < B :=
    (card_filter_le _ _).trans_lt ((count k).trans_lt h)
  unfold small
  rw [sum_nat_mod]
  simp_rw [e]
  rw [← card_filter,Nat.mod_eq_of_lt t]

end CantorCounts

namespace CantorCounts
open Finset

/-- Multiplication by a power of B rotates residue classes modulo B^s−1. -/
theorem cycle_pow {B s : ℕ} (hb : 0 < B) (i : ℕ) :
    B^i ≡ B^(i%s) [MOD B^s-1] := by
  have h : 1 ≡ B^s [MOD B^s-1] :=
    (Nat.modEq_iff_dvd' (show 1 ≤ B^s from Nat.one_le_pow s B hb)).mpr (dvd_refl _)
  have e := (h.pow (i/s)).mul_left (B^(i%s))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at e
  exact e.symm

theorem total_small {B s : ℕ} (hb : 0 < B) (k : ℕ) :
    total B k ≡ small B s k [MOD B^s-1] := by
  unfold total small Nat.ModEq
  rw [sum_nat_mod, sum_nat_mod (words k) (B^s-1) (fun w => B^((w/2)%s))]
  exact congrArg (· % (B^s-1)) (sum_congr rfl (fun w _ => cycle_pow hb (w/2)))

theorem small_bound {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    small (2^(k+1)) s k < (2^(k+1))^s-1 := by
  let B := 2^(k+1)
  have bp : 0 < B := by unfold B;positivity
  have bound : small B s k ≤ 2^k*B^(s-1) := by
    calc
      _ ≤ ∑ _w ∈ words k, B^(s-1) :=
        sum_le_sum fun w _ => Nat.pow_le_pow_right bp (by have := Nat.mod_lt (w/2) hs; omega)
      _ = _ := by rw [sum_const, count, smul_eq_mul]
  have e : B^s = 2*(2^k*B^(s-1)) := by
    have z : B = 2*2^k := pow_succ' 2 k
    calc
      B^s = B*B^(s-1) := by rw [← pow_succ',Nat.sub_add_cancel hs]
      _ = _ := by nth_rw 1 [z];ring
  have t : 1 < 2^k*B^(s-1) :=
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne').trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  change small B s k < B^s-1
  omega

/-- Replace high bits by a second copy aligned at the low end. -/
def fold (m x : ℕ) := Nat.add (Nat.land x (Nat.sub (Nat.shiftLeft 1 m) 1))
    (Nat.shiftRight x m)

theorem fold_eq (m x : ℕ) : fold m x ≡ x [MOD 2^m-1] := by
  change (x &&& ((1 <<< m)-1))+(x >>> m) ≡ x [MOD 2^m-1]
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have h : 1 ≡ 2^m [MOD 2^m-1] :=
    (Nat.modEq_iff_dvd' (show 1 ≤ 2^m from Nat.one_le_pow m 2 (by decide))).mpr (dvd_refl _)
  have eq := (h.mul_right (x/2^m)).add_left (x%2^m)
  rwa [one_mul,Nat.mod_add_div] at eq

def accumulate (h s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let v := accumulate h s k
    let r := Nat.mod (Nat.pow 3 k) s
    let m := Nat.mul h s
    let u := fold m (Nat.shiftLeft v (Nat.mul h r))
    Nat.mod (Nat.add v u) (Nat.sub (Nat.shiftLeft 1 m) 1)

theorem accum_step (h s k : ℕ) : accumulate h s (k+1) =
    (accumulate h s k + fold (h*s) (accumulate h s k <<< (h*((3^k)%s)))) %
      ((2^h)^s-1) := by
  rw [← pow_mul, ← one_mul (2^(h*s)), ← Nat.shiftLeft_eq]
  rfl

theorem accum_correct (h s k : ℕ) :
    accumulate h s k ≡ total (2^h) k [MOD (2^h)^s-1] := by
  induction k with
  | zero =>
    have e : total (2^h) 0 = 1 := by simp [total,words]
    rw [e];exact Nat.ModEq.refl _
  | succ k ih =>
    rw [accum_step, total_step]
    refine (Nat.mod_modEq _ _).trans (ih.add ?_)
    have e := fold_eq (h*s) (accumulate h s k <<< (h*((3^k)%s)))
    rw [pow_mul] at e
    refine e.trans ?_
    rw [Nat.shiftLeft_eq,pow_mul]
    exact ih.mul (cycle_pow (by positivity) _).symm

def computed (k s : ℕ) :=
  Nat.mod (accumulate (Nat.add k 1) s k) (Nat.shiftLeft 1 (Nat.add k 1))

theorem computed_ok {k d s : ℕ} (hk : 0 < k) (hd : 0 < d) (hs : 0 < s)
    (eq : d*(2*s)+1=3^k) : OMA.S_oeis_a388425.A368558 d = computed k s := by
  have upper := small_bound hk hs
  have b : 2^k < 2^(k+1) := by
    rw [pow_succ]
    have : 0 < 2^k := by positivity
    omega
  have u : accumulate (k+1) s k < (2^(k+1))^s-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [accum_step]
    exact Nat.mod_lt _ (by omega)
  have e := ((accum_correct (k+1) s k).trans
    (total_small (s:=s) (by positivity) k)).eq_of_lt_of_lt u upper
  rw [half_count hk hd hs eq,← low b]
  change _ = accumulate (k+1) s k % (1 <<< (k+1))
  rw [e,Nat.shiftLeft_eq,one_mul]

end CantorCounts

namespace CantorCounts
open OMA.S_oeis_a388425

/-- Every set bit certifies a grid with the indicated half-count (minus one)
and with period dividing p. -/
def Fits (p z : ℕ) : Prop := ∀ i, z.testBit i = true → Attains p i

theorem raisePeriod {p q z : ℕ} (h : Fits p z) (d : p ∣ q) (hq : 0 < q) :
    Fits q z := by
  intro i hi
  obtain ⟨a,ha,e⟩ := h i hi
  obtain ⟨b,rfl⟩ := d
  exact ⟨a,⟨ha.pos,hq,ha.div.trans (extend p b)⟩,e⟩

theorem join {p x y : ℕ} (a : Fits p x) (b : Fits p y) : Fits p (Nat.lor x y) := by
  intro i h
  change (x ||| y).testBit i = true at h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a i) (b i)

def lowBits (L z : ℕ) := Nat.land z (Nat.sub (Nat.shiftLeft 1 L) 1)

theorem trim {p z : ℕ} (L : ℕ) (h : Fits p z) : Fits p (lowBits L z) := by
  intro i hi
  change (z &&& ((1 <<< L)-1)).testBit i = true at hi
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  exact h i hi.1

/-- Each row lists the contribution w and a divisor s of the repunit (3^k-1)/2.
The denominator of the grid is (3^k-1)/(2*s). -/
abbrev Row := ℕ × ℕ

def verified (k : ℕ) (u : Row) : Bool :=
  let d := rep k / u.2
  decide (0 < k ∧ 0 < d ∧ d ∣ rep k ∧ 0 < u.2 ∧
    d*(2*u.2)+1=3^k ∧ computed k u.2 = 2*(u.1+1))

theorem sound {k : ℕ} {u : Row} (h : verified k u = true) :
    Attains k u.1 := by
  unfold verified at h
  dsimp only at h
  obtain ⟨hk,hd,dh,hs,e,hc⟩ := of_decide_eq_true h
  exact ⟨_,⟨hd,hk,dh⟩,(computed_ok hk hd hs e).trans hc⟩

theorem unit : Fits 1 1 := by
  intro i h
  change ((2:ℕ)^0).testBit i = true at h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  subst i
  exact sound (u:=(0,1)) (by decide +kernel)

def shifts (z : ℕ) : List Row → ℕ
  | [] => 0
  | u :: us => Nat.lor (Nat.shiftLeft z u.1) (shifts z us)

theorem addRows {k q p z : ℕ} {us : List Row} (ok : us.all (verified k) = true)
    (hz : Fits q z) (co : k.Coprime q) (dv : k*q ∣ p) (hp : 0 < p) :
    Fits p (shifts z us) := by
  induction us with
  | nil =>
    intro i h
    simp [shifts] at h
  | cons u us ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [shifts]
    refine join (raisePeriod ?_ dv hp) (ih ok.2)
    intro i h
    change (z <<< u.1).testBit i = true at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := combine (sound ok.1) (hz _ h.2) co
    rwa [Nat.add_sub_of_le h.1] at a

theorem interval {p z L : ℕ} (hits : Fits p z) (full : z = Nat.sub (Nat.shiftLeft 1 L) 1)
    (m : ℕ) (hm : 0 < m) (hl : m ≤ L) :
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*m := by
  have hi : z.testBit (m-1) = true := by
    rw [full]
    change ((1 <<< L)-1 : ℕ).testBit (m-1) = true
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have hx := witness (hits (m-1) hi)
  rwa [Nat.sub_add_cancel hm] at hx

theorem doubleN (n : ℕ) (hn : 0 < n) (j : ℕ) :
    A368558 (3^j*n) = 2^j*A368558 n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,ParallelA388425.denominator_tripling _ (by positivity),
      ih,pow_succ',mul_assoc]

end CantorCounts

namespace CantorCounts

def rows2_0 : List Row := [(1,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows2_0_ok : rows2_0.all (verified 2) = true := by decide +kernel

def rows3_0 : List Row := [(3,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows3_0_ok : rows3_0.all (verified 3) = true := by decide +kernel

def rows4_0 : List Row := [(2,4), (3,2), (7,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows4_0_ok : rows4_0.all (verified 4) = true := by decide +kernel

def rows5_0 : List Row := [(15,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows5_0_ok : rows5_0.all (verified 5) = true := by decide +kernel

def rows7_0 : List Row := [(63,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows7_0_ok : rows7_0.all (verified 7) = true := by decide +kernel

def rows8_0 : List Row := [(8,16), (9,20), (17,10), (18,8), (25,5), (35,4)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows8_0_ok : rows8_0.all (verified 8) = true := by decide +kernel

def rows9_0 : List Row := [(255,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows9_0_ok : rows9_0.all (verified 9) = true := by decide +kernel

def rows10_0 : List Row := [(10,44), (511,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows10_0_ok : rows10_0.all (verified 10) = true := by decide +kernel

def rows11_0 : List Row := [(44,23), (1023,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows11_0_ok : rows11_0.all (verified 11) = true := by decide +kernel

def rows13_0 : List Row := [(4095,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows13_0_ok : rows13_0.all (verified 13) = true := by decide +kernel

def rows14_0 : List Row := [(2079,4), (8191,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows14_0_ok : rows14_0.all (verified 14) = true := by decide +kernel

def rows16_0 : List Row := [(11,5576), (31,1394), (32,1312), (41,1930), (47,697), (49,680), (51,1544), (57,965), (72,544), (79,772), (122,272), (128,3280), (129,1640), (161,820)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows16_0_ok : rows16_0.all (verified 16) = true := by decide +kernel

def rows16_1 : List Row := [(177,410), (193,170), (223,193), (241,205), (320,160), (327,164), (369,85), (487,68), (647,82), (648,80), (919,41), (967,34), (1001,40), (1032,32)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows16_1_ok : rows16_1.all (verified 16) = true := by decide +kernel

def rows16_2 : List Row := [(1713,20), (1927,17), (2066,16), (3401,10), (4131,8), (6553,5), (8255,4), (16383,2), (32767,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows16_2_ok : rows16_2.all (verified 16) = true := by decide +kernel

def rows17_0 : List Row := [(34,1871), (65535,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows17_0_ok : rows17_0.all (verified 17) = true := by decide +kernel

def rows18_0 : List Row := [(27,6734)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows18_0_ok : rows18_0.all (verified 18) = true := by decide +kernel

def rows19_0 : List Row := [(152,1597), (262143,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows19_0_ok : rows19_0.all (verified 19) = true := by decide +kernel

def rows20_0 : List Row := [(8992,61), (131327,4)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows20_0_ok : rows20_0.all (verified 20) = true := by decide +kernel

def rows21_0 : List Row := [(2187,1093), (81648,13), (1048575,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows21_0_ok : rows21_0.all (verified 21) = true := by decide +kernel

def rows22_0 : List Row := [(176,7702), (1288,3851), (3796,661), (8085,268), (15741,134), (22814,92), (31417,67), (91180,23), (524799,4), (1048575,2), (2097151,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows22_0_ok : rows22_0.all (verified 22) = true := by decide +kernel

def rows23_0 : List Row := [(89240,47), (4194303,1)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows23_0_ok : rows23_0.all (verified 23) = true := by decide +kernel

def rows24_0 : List Row := [(1837,5986), (2823,12962), (3286,2870), (3813,4088), (23317,410), (30065,292), (98689,91), (153483,56), (163388,52), (524549,16), (599700,14), (648544,13), (841985,10), (1677721,5)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows24_0_ok : rows24_0.all (verified 24) = true := by decide +kernel

def rows24_1 : List Row := [(2098175,4), (4194303,2)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows24_1_ok : rows24_1.all (verified 24) = true := by decide +kernel

def rows25_0 : List Row := [(40,391151), (125,98461), (1740,8951), (151875,121), (1525200,11)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows25_0_ok : rows25_0.all (verified 25) = true := by decide +kernel

def rows27_0 : List Row := [(30,6214213)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows27_0_ok : rows27_0.all (verified 27) = true := by decide +kernel

def rows27_1 : List Row := [(135,1072669)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows27_1_ok : rows27_1.all (verified 27) = true := by decide +kernel

def rows27_2 : List Row := [(363,894781), (783,106717), (948,82513), (1605,47197), (8625,8209), (11637,5629), (19683,9841), (47412,1417), (114753,757), (154749,433), (615612,109), (5173011,13)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows27_2_ok : rows27_2.all (verified 27) = true := by decide +kernel

def rows28_0 : List Row := [(2410,126788), (2499,131944), (4797,63452), (5329,65972), (8449,478297), (8863,82465), (13566,21860), (14427,21880), (27993,10940), (70016,4372), (139967,2188), (139968,2186), (232393,580), (275632,547)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows28_0_ok : rows28_0.all (verified 28) = true := by decide +kernel

def rows28_1 : List Row := [(464745,290), (578571,232), (927277,145), (1157193,116), (2314105,58), (3393495,40), (4628197,29), (6719517,20)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows28_1_ok : rows28_1.all (verified 28) = true := by decide +kernel

def rows29_0 : List Row := [(116,1683683)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows29_0_ok : rows29_0.all (verified 29) = true := by decide +kernel

def rows29_1 : List Row := [(8845,28537), (4549752,59)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows29_1_ok : rows29_1.all (verified 29) = true := by decide +kernel

def rows30_0 : List Row := [(665670,806), (2071575,242), (3758809,143)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows30_0_ok : rows30_0.all (verified 30) = true := by decide +kernel

def rows31_0 : List Row := [(248,4404047)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows31_0_ok : rows31_0.all (verified 31) = true := by decide +kernel

def rows31_1 : List Row := [(10881,102673), (1573219,683)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows31_1_ok : rows31_1.all (verified 31) = true := by decide +kernel

def rows32_0 : List Row := [(16640,1049920)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_0_ok : rows32_0.all (verified 32) = true := by decide +kernel

def rows32_1 : List Row := [(19584,223040), (25992,209984)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_1_ok : rows32_1.all (verified 32) = true := by decide +kernel

def rows32_2 : List Row := [(33408,1266080)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_2_ok : rows32_2.all (verified 32) = true := by decide +kernel

def rows32_3 : List Row := [(33857,1345210)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_3_ok : rows32_3.all (verified 32) = true := by decide +kernel

def rows32_4 : List Row := [(34433,633040)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_4_ok : rows32_4.all (verified 32) = true := by decide +kernel

def rows32_5 : List Row := [(35847,1076168)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_5_ok : rows32_5.all (verified 32) = true := by decide +kernel

def rows32_6 : List Row := [(40130,253216), (40320,61760), (41921,158260), (47619,126608), (48896,44608), (51201,79130), (54567,269042), (58663,134521)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_6_ok : rows32_6.all (verified 32) = true := by decide +kernel

def rows32_7 : List Row := [(59975,63304), (63368,111520), (66321,131240), (70802,104992), (77185,39565), (99783,31652), (100232,30880), (104201,27880), (120906,22304), (122787,52496), (164519,15826), (167625,15440), (173817,32810), (176264,12352)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_7_ok : rows32_7.all (verified 32) = true := by decide +kernel

def rows32_8 : List Row := [(186633,13940), (212473,16405), (214667,11152), (226367,26248), (288871,7913), (301265,7720), (334169,6970), (369810,6176), (396944,5440), (408591,5576), (419840,13120), (419967,13124), (576873,3860), (632473,3485)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_8_ok : rows32_8.all (verified 32) = true := by decide +kernel

def rows32_9 : List Row := [(718451,3088), (796319,2788), (811872,2720), (839807,6562), (839808,6560), (906336,2624), (1031839,3281), (1038401,3280), (1129625,1930), (1421775,1544), (1542753,1640), (1582479,1394), (1613105,1360), (1812770,1312)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_9_ok : rows32_9.all (verified 32) = true := by decide +kernel

def rows32_10 : List Row := [(1972296,1088), (2236057,965), (2813471,772), (2935025,820), (3094831,697), (3176937,680), (3471651,656), (3949946,544), (5392881,410), (5626719,386), (6319745,340), (6821639,328), (6838272,320), (7895979,272)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows32_10_ok : rows32_10.all (verified 32) = true := by decide +kernel

def rows33_0 : List Row := [(83457,50063), (177147,88573), (1126953,3851)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows33_0_ok : rows33_0.all (verified 33) = true := by decide +kernel

def rows34_0 : List Row := [(46972,192713), (296974,34511), (1146174,7484), (2169489,4084), (2292314,3742), (4241007,2042), (7026525,1228)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows34_0_ok : rows34_0.all (verified 34) = true := by decide +kernel

def rows35_0 : List Row := [(135695,132253), (249985,77603), (1615110,12023), (2022503,8591)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows35_0_ok : rows35_0.all (verified 35) = true := by decide +kernel

def rows36_0 : List Row := [(103365,360620), (451400,275548), (520347,73112), (523030,71915), (554289,67340), (662161,55261)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows36_0_ok : rows36_0.all (verified 36) = true := by decide +kernel

def rows36_1 : List Row := [(733774,48545), (793231,45695), (902831,38836), (971988,36062), (1380496,26495), (1447305,27740), (1600497,21608), (1822834,18907), (1942912,18031), (1964655,18980), (2067563,26572), (2286297,13832), (2519295,39368), (2790549,14060)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows36_1_ok : rows36_1.all (verified 36) = true := by decide +kernel

def rows36_2 : List Row := [(3443955,10360), (3474333,9880), (3481986,10598), (3544840,9709), (3576687,9620), (3959185,9139), (3994198,8645), (6005568,9842), (6025252,9841), (6521559,5320), (6873033,5180), (6959319,4940), (6975495,5624), (7087570,6643)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows36_2_ok : rows36_2.all (verified 36) = true := by decide +kernel

def rows36_3 : List Row := [(7153951,4810), (7826917,4745), (7879576,5110)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows36_3_ok : rows36_3.all (verified 36) = true := by decide +kernel

def rows38_0 : List Row := [(873981,203834), (1516258,101917)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows38_0_ok : rows38_0.all (verified 38) = true := by decide +kernel

def rows39_0 : List Row := [(2897976,95329), (3235365,85189), (5197608,52897)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows39_0_ok : rows39_0.all (verified 39) = true := by decide +kernel

def rows40_0 : List Row := [(544842,1100440)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_0_ok : rows40_0.all (verified 40) = true := by decide +kernel

def rows40_1 : List Row := [(746047,3962255)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_1_ok : rows40_1.all (verified 40) = true := by decide +kernel

def rows40_2 : List Row := [(759872,2420968)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_2_ok : rows40_2.all (verified 40) = true := by decide +kernel

def rows40_3 : List Row := [(823161,687775)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_3_ok : rows40_3.all (verified 40) = true := by decide +kernel

def rows40_4 : List Row := [(873631,1210525)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_4_ok : rows40_4.all (verified 40) = true := by decide +kernel

def rows40_5 : List Row := [(979298,1143208)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_5_ok : rows40_5.all (verified 40) = true := by decide +kernel

def rows40_6 : List Row := [(1043383,550220)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_6_ok : rows40_6.all (verified 40) = true := by decide +kernel

def rows40_7 : List Row := [(1161495,500200)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_7_ok : rows40_7.all (verified 40) = true := by decide +kernel

def rows40_8 : List Row := [(1174696,496100)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_8_ok : rows40_8.all (verified 40) = true := by decide +kernel

def rows40_9 : List Row := [(1670654,1299100)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_9_ok : rows40_9.all (verified 40) = true := by decide +kernel

def rows40_10 : List Row := [(1755502,714505)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_10_ok : rows40_10.all (verified 40) = true := by decide +kernel

def rows40_11 : List Row := [(2009087,275110), (2188937,302621)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_11_ok : rows40_11.all (verified 40) = true := by decide +kernel

def rows40_12 : List Row := [(2302342,360205), (2597498,207856)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_12_ok : rows40_12.all (verified 40) = true := by decide +kernel

def rows40_13 : List Row := [(2701492,220088), (3505350,180400)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_13_ok : rows40_13.all (verified 40) = true := by decide +kernel

def rows40_14 : List Row := [(3775815,472400), (4431356,125050), (4462118,144082)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_14_ok : rows40_14.all (verified 40) = true := by decide +kernel

def rows40_15 : List Row := [(7070920,79376)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows40_15_ok : rows40_15.all (verified 40) = true := by decide +kernel

def rows41_0 : List Row := [(435420,2526913)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows41_0_ok : rows41_0.all (verified 41) = true := by decide +kernel

def rows42_0 : List Row := [(3799324,610987)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows42_0_ok : rows42_0.all (verified 42) = true := by decide +kernel

def rows44_0 : List Row := [(2370863,4563688)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_0_ok : rows44_0.all (verified 44) = true := by decide +kernel

def rows44_1 : List Row := [(2432228,3636161)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_1_ok : rows44_1.all (verified 44) = true := by decide +kernel

def rows44_2 : List Row := [(2440109,3685670)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_2_ok : rows44_2.all (verified 44) = true := by decide +kernel

def rows44_3 : List Row := [(2984509,2948536)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_3_ok : rows44_3.all (verified 44) = true := by decide +kernel

def rows44_4 : List Row := [(3552604,2530460)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_4_ok : rows44_4.all (verified 44) = true := by decide +kernel

def rows44_5 : List Row := [(3822314,2580170)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_5_ok : rows44_5.all (verified 44) = true := by decide +kernel

def rows44_6 : List Row := [(4797057,1842835)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_6_ok : rows44_6.all (verified 44) = true := by decide +kernel

def rows44_7 : List Row := [(8704762,1012184)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows44_7_ok : rows44_7.all (verified 44) = true := by decide +kernel

def rows45_0 : List Row := [(5286888,3452677)]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem rows45_0_ok : rows45_0.all (verified 45) = true := by decide +kernel

end CantorCounts

namespace CantorCounts
open OMA.S_oeis_a388425

-- Allowed common period 41
def z1 := lowBits 10000000 (Nat.lor 1 (shifts 1 rows41_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z1_ok : Fits 41 z1 := by
  exact trim _ (join (raisePeriod unit (by decide) (by decide))
    (addRows rows41_0_ok unit (by decide) (by decide) (by decide)))

-- Allowed common period 1271
def z2 := lowBits 10000000 (Nat.lor z1 (Nat.lor (shifts z1 rows31_0) (shifts z1 rows31_1)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z2_ok : Fits 1271 z2 := by
  exact trim _ (join (raisePeriod z1_ok (by decide) (by decide)) (join
    (addRows rows31_0_ok z1_ok (by decide) (by decide) (by decide))
    (addRows rows31_1_ok z1_ok (by decide) (by decide) (by decide))))

-- Allowed common period 36859
def z3 := lowBits 10000000 (Nat.lor z2 (Nat.lor (shifts z2 rows29_0) (shifts z2 rows29_1)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z3_ok : Fits 36859 z3 := by
  exact trim _ (join (raisePeriod z2_ok (by decide) (by decide)) (join
    (addRows rows29_0_ok z2_ok (by decide) (by decide) (by decide))
    (addRows rows29_1_ok z2_ok (by decide) (by decide) (by decide))))

-- Allowed common period 847757
def z4 := lowBits 10000000 (Nat.lor z3 (shifts z3 rows23_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z4_ok : Fits 847757 z4 := by
  exact trim _ (join (raisePeriod z3_ok (by decide) (by decide))
    (addRows rows23_0_ok z3_ok (by decide) (by decide) (by decide)))

-- Allowed common period 16107383
def z5 := lowBits 10000000 (Nat.lor z4 (shifts z4 rows19_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z5_ok : Fits 16107383 z5 := by
  exact trim _ (join (raisePeriod z4_ok (by decide) (by decide))
    (addRows rows19_0_ok z4_ok (by decide) (by decide) (by decide)))

-- Allowed common period 273825511
def z6 := lowBits 10000000 (Nat.lor z5 (shifts z5 rows17_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z6_ok : Fits 273825511 z6 := by
  exact trim _ (join (raisePeriod z5_ok (by decide) (by decide))
    (addRows rows17_0_ok z5_ok (by decide) (by decide) (by decide)))

-- Allowed common period 3559731643
def z7 := lowBits 10000000 (Nat.lor z6 (shifts z6 rows13_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z7_ok : Fits 3559731643 z7 := by
  exact trim _ (join (raisePeriod z6_ok (by decide) (by decide))
    (addRows rows13_0_ok z6_ok (by decide) (by decide) (by decide)))

-- Allowed common period 39157048073
def z8 := lowBits 10000000 (Nat.lor z7 (shifts z7 rows11_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z8_ok : Fits 39157048073 z8 := by
  exact trim _ (join (raisePeriod z7_ok (by decide) (by decide))
    (addRows rows11_0_ok z7_ok (by decide) (by decide) (by decide)))

-- Allowed common period 274099336511
def z9 := lowBits 10000000 (Nat.lor z8 (shifts z8 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z9_ok : Fits 274099336511 z9 := by
  exact trim _ (join (raisePeriod z8_ok (by decide) (by decide))
    (addRows rows7_0_ok z8_ok (by decide) (by decide) (by decide)))

-- Allowed common period 6852483412775
def z10 := lowBits 10000000 (Nat.lor (Nat.lor z9 (shifts z9 rows5_0)) (Nat.lor (shifts z9 rows25_0) (shifts z8 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z10_ok : Fits 6852483412775 z10 := by
  exact trim _ (join (join (raisePeriod z9_ok (by decide) (by decide))
    (addRows rows5_0_ok z9_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z9_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z8_ok (by decide) (by decide) (by decide))))

-- Allowed common period 978926201825
def z11 := lowBits 10000000 (Nat.lor z8 (Nat.lor (shifts z8 rows5_0) (shifts z8 rows25_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z11_ok : Fits 978926201825 z11 := by
  exact trim _ (join (raisePeriod z8_ok (by decide) (by decide)) (join
    (addRows rows5_0_ok z8_ok (by decide) (by decide) (by decide))
    (addRows rows25_0_ok z8_ok (by decide) (by decide) (by decide))))

-- Allowed common period 24918121501
def z12 := lowBits 10000000 (Nat.lor z7 (shifts z7 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z12_ok : Fits 24918121501 z12 := by
  exact trim _ (join (raisePeriod z7_ok (by decide) (by decide))
    (addRows rows7_0_ok z7_ok (by decide) (by decide) (by decide)))

-- Allowed common period 622953037525
def z13 := lowBits 10000000 (Nat.lor (Nat.lor z12 (shifts z12 rows5_0)) (Nat.lor (shifts z12 rows25_0) (shifts z7 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z13_ok : Fits 622953037525 z13 := by
  exact trim _ (join (join (raisePeriod z12_ok (by decide) (by decide))
    (addRows rows5_0_ok z12_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z12_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z7_ok (by decide) (by decide) (by decide))))

-- Allowed common period 3012080621
def z14 := lowBits 10000000 (Nat.lor z6 (shifts z6 rows11_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z14_ok : Fits 3012080621 z14 := by
  exact trim _ (join (raisePeriod z6_ok (by decide) (by decide))
    (addRows rows11_0_ok z6_ok (by decide) (by decide) (by decide)))

-- Allowed common period 21084564347
def z15 := lowBits 10000000 (Nat.lor z14 (shifts z14 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z15_ok : Fits 21084564347 z15 := by
  exact trim _ (join (raisePeriod z14_ok (by decide) (by decide))
    (addRows rows7_0_ok z14_ok (by decide) (by decide) (by decide)))

-- Allowed common period 527114108675
def z16 := lowBits 10000000 (Nat.lor (Nat.lor z15 (shifts z15 rows5_0)) (Nat.lor (shifts z15 rows25_0) (shifts z14 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z16_ok : Fits 527114108675 z16 := by
  exact trim _ (join (join (raisePeriod z15_ok (by decide) (by decide))
    (addRows rows5_0_ok z15_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z15_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z14_ok (by decide) (by decide) (by decide))))

-- Allowed common period 185017052144925
def z17 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor z10 (shifts z10 rows3_0)) (Nat.lor (shifts z10 rows9_0) (Nat.lor (shifts z11 rows21_0) (shifts z10 rows27_0)))) (Nat.lor (Nat.lor (shifts z10 rows27_1) (shifts z10 rows27_2)) (Nat.lor (shifts z13 rows33_0) (Nat.lor (shifts z16 rows39_0) (shifts z9 rows45_0)))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z17_ok : Fits 185017052144925 z17 := by
  exact trim _ (join (join (join (raisePeriod z10_ok (by decide) (by decide))
    (addRows rows3_0_ok z10_ok (by decide) (by decide) (by decide))) (join
    (addRows rows9_0_ok z10_ok (by decide) (by decide) (by decide)) (join
    (addRows rows21_0_ok z11_ok (by decide) (by decide) (by decide))
    (addRows rows27_0_ok z10_ok (by decide) (by decide) (by decide))))) (join (join
    (addRows rows27_1_ok z10_ok (by decide) (by decide) (by decide))
    (addRows rows27_2_ok z10_ok (by decide) (by decide) (by decide))) (join
    (addRows rows33_0_ok z13_ok (by decide) (by decide) (by decide)) (join
    (addRows rows39_0_ok z16_ok (by decide) (by decide) (by decide))
    (addRows rows45_0_ok z9_ok (by decide) (by decide) (by decide))))))

-- Allowed common period 7400682085797
def z18 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor z9 (shifts z9 rows3_0)) (Nat.lor (shifts z9 rows9_0) (shifts z8 rows21_0))) (Nat.lor (Nat.lor (shifts z9 rows27_0) (shifts z9 rows27_1)) (Nat.lor (shifts z9 rows27_2) (Nat.lor (shifts z12 rows33_0) (shifts z15 rows39_0)))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z18_ok : Fits 7400682085797 z18 := by
  exact trim _ (join (join (join (raisePeriod z9_ok (by decide) (by decide))
    (addRows rows3_0_ok z9_ok (by decide) (by decide) (by decide))) (join
    (addRows rows9_0_ok z9_ok (by decide) (by decide) (by decide))
    (addRows rows21_0_ok z8_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows27_0_ok z9_ok (by decide) (by decide) (by decide))
    (addRows rows27_1_ok z9_ok (by decide) (by decide) (by decide))) (join
    (addRows rows27_2_ok z9_ok (by decide) (by decide) (by decide)) (join
    (addRows rows33_0_ok z12_ok (by decide) (by decide) (by decide))
    (addRows rows39_0_ok z15_ok (by decide) (by decide) (by decide))))))

-- Allowed common period 88993291075
def z19 := lowBits 10000000 (Nat.lor z7 (Nat.lor (shifts z7 rows5_0) (shifts z7 rows25_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z19_ok : Fits 88993291075 z19 := by
  exact trim _ (join (raisePeriod z7_ok (by decide) (by decide)) (join
    (addRows rows5_0_ok z7_ok (by decide) (by decide) (by decide))
    (addRows rows25_0_ok z7_ok (by decide) (by decide) (by decide))))

-- Allowed common period 75302015525
def z20 := lowBits 10000000 (Nat.lor z14 (Nat.lor (shifts z14 rows5_0) (shifts z14 rows25_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z20_ok : Fits 75302015525 z20 := by
  exact trim _ (join (raisePeriod z14_ok (by decide) (by decide)) (join
    (addRows rows5_0_ok z14_ok (by decide) (by decide) (by decide))
    (addRows rows25_0_ok z14_ok (by decide) (by decide) (by decide))))

-- Allowed common period 26431007449275
def z21 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor z11 (shifts z11 rows3_0)) (Nat.lor (shifts z11 rows9_0) (shifts z11 rows27_0))) (Nat.lor (Nat.lor (shifts z11 rows27_1) (shifts z11 rows27_2)) (Nat.lor (shifts z19 rows33_0) (Nat.lor (shifts z20 rows39_0) (shifts z8 rows45_0)))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z21_ok : Fits 26431007449275 z21 := by
  exact trim _ (join (join (join (raisePeriod z11_ok (by decide) (by decide))
    (addRows rows3_0_ok z11_ok (by decide) (by decide) (by decide))) (join
    (addRows rows9_0_ok z11_ok (by decide) (by decide) (by decide))
    (addRows rows27_0_ok z11_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows27_1_ok z11_ok (by decide) (by decide) (by decide))
    (addRows rows27_2_ok z11_ok (by decide) (by decide) (by decide))) (join
    (addRows rows33_0_ok z19_ok (by decide) (by decide) (by decide)) (join
    (addRows rows39_0_ok z20_ok (by decide) (by decide) (by decide))
    (addRows rows45_0_ok z8_ok (by decide) (by decide) (by decide))))))

-- Allowed common period 1916778577
def z22 := lowBits 10000000 (Nat.lor z6 (shifts z6 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z22_ok : Fits 1916778577 z22 := by
  exact trim _ (join (raisePeriod z6_ok (by decide) (by decide))
    (addRows rows7_0_ok z6_ok (by decide) (by decide) (by decide)))

-- Allowed common period 47919464425
def z23 := lowBits 10000000 (Nat.lor (Nat.lor z22 (shifts z22 rows5_0)) (Nat.lor (shifts z22 rows25_0) (shifts z6 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z23_ok : Fits 47919464425 z23 := by
  exact trim _ (join (join (raisePeriod z22_ok (by decide) (by decide))
    (addRows rows5_0_ok z22_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z22_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z6_ok (by decide) (by decide) (by decide))))

-- Allowed common period 16819732013175
def z24 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor z13 (shifts z13 rows3_0)) (Nat.lor (shifts z13 rows9_0) (shifts z19 rows21_0))) (Nat.lor (Nat.lor (shifts z13 rows27_0) (shifts z13 rows27_1)) (Nat.lor (shifts z13 rows27_2) (Nat.lor (shifts z23 rows39_0) (shifts z12 rows45_0)))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z24_ok : Fits 16819732013175 z24 := by
  exact trim _ (join (join (join (raisePeriod z13_ok (by decide) (by decide))
    (addRows rows3_0_ok z13_ok (by decide) (by decide) (by decide))) (join
    (addRows rows9_0_ok z13_ok (by decide) (by decide) (by decide))
    (addRows rows21_0_ok z19_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows27_0_ok z13_ok (by decide) (by decide) (by decide))
    (addRows rows27_1_ok z13_ok (by decide) (by decide) (by decide))) (join
    (addRows rows27_2_ok z13_ok (by decide) (by decide) (by decide)) (join
    (addRows rows39_0_ok z23_ok (by decide) (by decide) (by decide))
    (addRows rows45_0_ok z12_ok (by decide) (by decide) (by decide))))))

-- Allowed common period 209395979
def z25 := lowBits 10000000 (Nat.lor z5 (shifts z5 rows13_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z25_ok : Fits 209395979 z25 := by
  exact trim _ (join (raisePeriod z5_ok (by decide) (by decide))
    (addRows rows13_0_ok z5_ok (by decide) (by decide) (by decide)))

-- Allowed common period 2303355769
def z26 := lowBits 10000000 (Nat.lor z25 (shifts z25 rows11_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z26_ok : Fits 2303355769 z26 := by
  exact trim _ (join (raisePeriod z25_ok (by decide) (by decide))
    (addRows rows11_0_ok z25_ok (by decide) (by decide) (by decide)))

-- Allowed common period 16123490383
def z27 := lowBits 10000000 (Nat.lor z26 (shifts z26 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z27_ok : Fits 16123490383 z27 := by
  exact trim _ (join (raisePeriod z26_ok (by decide) (by decide))
    (addRows rows7_0_ok z26_ok (by decide) (by decide) (by decide)))

-- Allowed common period 403087259575
def z28 := lowBits 10000000 (Nat.lor (Nat.lor z27 (shifts z27 rows5_0)) (Nat.lor (shifts z27 rows25_0) (shifts z26 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z28_ok : Fits 403087259575 z28 := by
  exact trim _ (join (join (raisePeriod z27_ok (by decide) (by decide))
    (addRows rows5_0_ok z27_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z27_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z26_ok (by decide) (by decide) (by decide))))

-- Allowed common period 57583894225
def z29 := lowBits 10000000 (Nat.lor z26 (Nat.lor (shifts z26 rows5_0) (shifts z26 rows25_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z29_ok : Fits 57583894225 z29 := by
  exact trim _ (join (raisePeriod z26_ok (by decide) (by decide)) (join
    (addRows rows5_0_ok z26_ok (by decide) (by decide) (by decide))
    (addRows rows25_0_ok z26_ok (by decide) (by decide) (by decide))))

-- Allowed common period 1465771853
def z30 := lowBits 10000000 (Nat.lor z25 (shifts z25 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z30_ok : Fits 1465771853 z30 := by
  exact trim _ (join (raisePeriod z25_ok (by decide) (by decide))
    (addRows rows7_0_ok z25_ok (by decide) (by decide) (by decide)))

-- Allowed common period 36644296325
def z31 := lowBits 10000000 (Nat.lor (Nat.lor z30 (shifts z30 rows5_0)) (Nat.lor (shifts z30 rows25_0) (shifts z25 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z31_ok : Fits 36644296325 z31 := by
  exact trim _ (join (join (raisePeriod z30_ok (by decide) (by decide))
    (addRows rows5_0_ok z30_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z30_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z25_ok (by decide) (by decide) (by decide))))

-- Allowed common period 177181213
def z32 := lowBits 10000000 (Nat.lor z5 (shifts z5 rows11_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z32_ok : Fits 177181213 z32 := by
  exact trim _ (join (raisePeriod z5_ok (by decide) (by decide))
    (addRows rows11_0_ok z5_ok (by decide) (by decide) (by decide)))

-- Allowed common period 1240268491
def z33 := lowBits 10000000 (Nat.lor z32 (shifts z32 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z33_ok : Fits 1240268491 z33 := by
  exact trim _ (join (raisePeriod z32_ok (by decide) (by decide))
    (addRows rows7_0_ok z32_ok (by decide) (by decide) (by decide)))

-- Allowed common period 31006712275
def z34 := lowBits 10000000 (Nat.lor (Nat.lor z33 (shifts z33 rows5_0)) (Nat.lor (shifts z33 rows25_0) (shifts z32 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z34_ok : Fits 31006712275 z34 := by
  exact trim _ (join (join (raisePeriod z33_ok (by decide) (by decide))
    (addRows rows5_0_ok z33_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z33_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z32_ok (by decide) (by decide) (by decide))))

-- Allowed common period 10883356008525
def z35 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor z28 (shifts z28 rows3_0)) (Nat.lor (shifts z28 rows9_0) (Nat.lor (shifts z29 rows21_0) (shifts z28 rows27_0)))) (Nat.lor (Nat.lor (shifts z28 rows27_1) (shifts z28 rows27_2)) (Nat.lor (shifts z31 rows33_0) (Nat.lor (shifts z34 rows39_0) (shifts z27 rows45_0)))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z35_ok : Fits 10883356008525 z35 := by
  exact trim _ (join (join (join (raisePeriod z28_ok (by decide) (by decide))
    (addRows rows3_0_ok z28_ok (by decide) (by decide) (by decide))) (join
    (addRows rows9_0_ok z28_ok (by decide) (by decide) (by decide)) (join
    (addRows rows21_0_ok z29_ok (by decide) (by decide) (by decide))
    (addRows rows27_0_ok z28_ok (by decide) (by decide) (by decide))))) (join (join
    (addRows rows27_1_ok z28_ok (by decide) (by decide) (by decide))
    (addRows rows27_2_ok z28_ok (by decide) (by decide) (by decide))) (join
    (addRows rows33_0_ok z31_ok (by decide) (by decide) (by decide)) (join
    (addRows rows39_0_ok z34_ok (by decide) (by decide) (by decide))
    (addRows rows45_0_ok z27_ok (by decide) (by decide) (by decide))))))

-- Allowed common period 14411869
def z36 := lowBits 10000000 (Nat.lor z4 (shifts z4 rows17_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z36_ok : Fits 14411869 z36 := by
  exact trim _ (join (raisePeriod z4_ok (by decide) (by decide))
    (addRows rows17_0_ok z4_ok (by decide) (by decide) (by decide)))

-- Allowed common period 187354297
def z37 := lowBits 10000000 (Nat.lor z36 (shifts z36 rows13_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z37_ok : Fits 187354297 z37 := by
  exact trim _ (join (raisePeriod z36_ok (by decide) (by decide))
    (addRows rows13_0_ok z36_ok (by decide) (by decide) (by decide)))

-- Allowed common period 2060897267
def z38 := lowBits 10000000 (Nat.lor z37 (shifts z37 rows11_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z38_ok : Fits 2060897267 z38 := by
  exact trim _ (join (raisePeriod z37_ok (by decide) (by decide))
    (addRows rows11_0_ok z37_ok (by decide) (by decide) (by decide)))

-- Allowed common period 14426280869
def z39 := lowBits 10000000 (Nat.lor z38 (shifts z38 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z39_ok : Fits 14426280869 z39 := by
  exact trim _ (join (raisePeriod z38_ok (by decide) (by decide))
    (addRows rows7_0_ok z38_ok (by decide) (by decide) (by decide)))

-- Allowed common period 360657021725
def z40 := lowBits 10000000 (Nat.lor (Nat.lor z39 (shifts z39 rows5_0)) (Nat.lor (shifts z39 rows25_0) (shifts z38 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z40_ok : Fits 360657021725 z40 := by
  exact trim _ (join (join (raisePeriod z39_ok (by decide) (by decide))
    (addRows rows5_0_ok z39_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z39_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z38_ok (by decide) (by decide) (by decide))))

-- Allowed common period 51522431675
def z41 := lowBits 10000000 (Nat.lor z38 (Nat.lor (shifts z38 rows5_0) (shifts z38 rows25_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z41_ok : Fits 51522431675 z41 := by
  exact trim _ (join (raisePeriod z38_ok (by decide) (by decide)) (join
    (addRows rows5_0_ok z38_ok (by decide) (by decide) (by decide))
    (addRows rows25_0_ok z38_ok (by decide) (by decide) (by decide))))

-- Allowed common period 1311480079
def z42 := lowBits 10000000 (Nat.lor z37 (shifts z37 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z42_ok : Fits 1311480079 z42 := by
  exact trim _ (join (raisePeriod z37_ok (by decide) (by decide))
    (addRows rows7_0_ok z37_ok (by decide) (by decide) (by decide)))

-- Allowed common period 32787001975
def z43 := lowBits 10000000 (Nat.lor (Nat.lor z42 (shifts z42 rows5_0)) (Nat.lor (shifts z42 rows25_0) (shifts z37 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z43_ok : Fits 32787001975 z43 := by
  exact trim _ (join (join (raisePeriod z42_ok (by decide) (by decide))
    (addRows rows5_0_ok z42_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z42_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z37_ok (by decide) (by decide) (by decide))))

-- Allowed common period 158530559
def z44 := lowBits 10000000 (Nat.lor z36 (shifts z36 rows11_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z44_ok : Fits 158530559 z44 := by
  exact trim _ (join (raisePeriod z36_ok (by decide) (by decide))
    (addRows rows11_0_ok z36_ok (by decide) (by decide) (by decide)))

-- Allowed common period 1109713913
def z45 := lowBits 10000000 (Nat.lor z44 (shifts z44 rows7_0))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z45_ok : Fits 1109713913 z45 := by
  exact trim _ (join (raisePeriod z44_ok (by decide) (by decide))
    (addRows rows7_0_ok z44_ok (by decide) (by decide) (by decide)))

-- Allowed common period 27742847825
def z46 := lowBits 10000000 (Nat.lor (Nat.lor z45 (shifts z45 rows5_0)) (Nat.lor (shifts z45 rows25_0) (shifts z44 rows35_0)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z46_ok : Fits 27742847825 z46 := by
  exact trim _ (join (join (raisePeriod z45_ok (by decide) (by decide))
    (addRows rows5_0_ok z45_ok (by decide) (by decide) (by decide))) (join
    (addRows rows25_0_ok z45_ok (by decide) (by decide) (by decide))
    (addRows rows35_0_ok z44_ok (by decide) (by decide) (by decide))))

-- Allowed common period 9737739586575
def z47 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor z40 (shifts z40 rows3_0)) (Nat.lor (shifts z40 rows9_0) (Nat.lor (shifts z41 rows21_0) (shifts z40 rows27_0)))) (Nat.lor (Nat.lor (shifts z40 rows27_1) (shifts z40 rows27_2)) (Nat.lor (shifts z43 rows33_0) (Nat.lor (shifts z46 rows39_0) (shifts z39 rows45_0)))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z47_ok : Fits 9737739586575 z47 := by
  exact trim _ (join (join (join (raisePeriod z40_ok (by decide) (by decide))
    (addRows rows3_0_ok z40_ok (by decide) (by decide) (by decide))) (join
    (addRows rows9_0_ok z40_ok (by decide) (by decide) (by decide)) (join
    (addRows rows21_0_ok z41_ok (by decide) (by decide) (by decide))
    (addRows rows27_0_ok z40_ok (by decide) (by decide) (by decide))))) (join (join
    (addRows rows27_1_ok z40_ok (by decide) (by decide) (by decide))
    (addRows rows27_2_ok z40_ok (by decide) (by decide) (by decide))) (join
    (addRows rows33_0_ok z43_ok (by decide) (by decide) (by decide)) (join
    (addRows rows39_0_ok z46_ok (by decide) (by decide) (by decide))
    (addRows rows45_0_ok z39_ok (by decide) (by decide) (by decide))))))

-- Allowed common period 5920545668637600
def z48 := lowBits 10000000 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor z17 (Nat.lor (shifts z17 rows2_0) (shifts z17 rows4_0))) (Nat.lor (Nat.lor (shifts z17 rows8_0) (shifts z18 rows10_0)) (Nat.lor (shifts z21 rows14_0) (shifts z17 rows16_0)))) (Nat.lor (Nat.lor (shifts z17 rows16_1) (Nat.lor (shifts z17 rows16_2) (shifts z10 rows18_0))) (Nat.lor (Nat.lor (shifts z18 rows20_0) (shifts z24 rows22_0)) (Nat.lor (shifts z10 rows24_0) (shifts z10 rows24_1))))) (Nat.lor (Nat.lor (Nat.lor (shifts z21 rows28_0) (Nat.lor (shifts z21 rows28_1) (shifts z9 rows30_0))) (Nat.lor (Nat.lor (shifts z17 rows32_0) (shifts z17 rows32_1)) (Nat.lor (shifts z17 rows32_2) (shifts z17 rows32_3)))) (Nat.lor (Nat.lor (Nat.lor (shifts z17 rows32_4) (shifts z17 rows32_5)) (Nat.lor (shifts z17 rows32_6) (shifts z17 rows32_7))) (Nat.lor (Nat.lor (shifts z17 rows32_8) (shifts z17 rows32_9)) (Nat.lor (shifts z17 rows32_10) (shifts z35 rows34_0)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (shifts z10 rows36_0) (Nat.lor (shifts z10 rows36_1) (shifts z10 rows36_2))) (Nat.lor (Nat.lor (shifts z10 rows36_3) (shifts z47 rows38_0)) (Nat.lor (shifts z18 rows40_0) (shifts z18 rows40_1)))) (Nat.lor (Nat.lor (Nat.lor (shifts z18 rows40_2) (shifts z18 rows40_3)) (Nat.lor (shifts z18 rows40_4) (shifts z18 rows40_5))) (Nat.lor (Nat.lor (shifts z18 rows40_6) (shifts z18 rows40_7)) (Nat.lor (shifts z18 rows40_8) (shifts z18 rows40_9))))) (Nat.lor (Nat.lor (Nat.lor (shifts z18 rows40_10) (Nat.lor (shifts z18 rows40_11) (shifts z18 rows40_12))) (Nat.lor (Nat.lor (shifts z18 rows40_13) (shifts z18 rows40_14)) (Nat.lor (shifts z18 rows40_15) (shifts z11 rows42_0)))) (Nat.lor (Nat.lor (Nat.lor (shifts z24 rows44_0) (shifts z24 rows44_1)) (Nat.lor (shifts z24 rows44_2) (shifts z24 rows44_3))) (Nat.lor (Nat.lor (shifts z24 rows44_4) (shifts z24 rows44_5)) (Nat.lor (shifts z24 rows44_6) (shifts z24 rows44_7)))))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem z48_ok : Fits 5920545668637600 z48 := by
  exact trim _ (join (join (join (join (join (raisePeriod z17_ok (by decide) (by decide)) (join
    (addRows rows2_0_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows4_0_ok z17_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows8_0_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows10_0_ok z18_ok (by decide) (by decide) (by decide))) (join
    (addRows rows14_0_ok z21_ok (by decide) (by decide) (by decide))
    (addRows rows16_0_ok z17_ok (by decide) (by decide) (by decide))))) (join (join
    (addRows rows16_1_ok z17_ok (by decide) (by decide) (by decide)) (join
    (addRows rows16_2_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows18_0_ok z10_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows20_0_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows22_0_ok z24_ok (by decide) (by decide) (by decide))) (join
    (addRows rows24_0_ok z10_ok (by decide) (by decide) (by decide))
    (addRows rows24_1_ok z10_ok (by decide) (by decide) (by decide)))))) (join (join (join
    (addRows rows28_0_ok z21_ok (by decide) (by decide) (by decide)) (join
    (addRows rows28_1_ok z21_ok (by decide) (by decide) (by decide))
    (addRows rows30_0_ok z9_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows32_0_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows32_1_ok z17_ok (by decide) (by decide) (by decide))) (join
    (addRows rows32_2_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows32_3_ok z17_ok (by decide) (by decide) (by decide))))) (join (join (join
    (addRows rows32_4_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows32_5_ok z17_ok (by decide) (by decide) (by decide))) (join
    (addRows rows32_6_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows32_7_ok z17_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows32_8_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows32_9_ok z17_ok (by decide) (by decide) (by decide))) (join
    (addRows rows32_10_ok z17_ok (by decide) (by decide) (by decide))
    (addRows rows34_0_ok z35_ok (by decide) (by decide) (by decide))))))) (join (join (join (join
    (addRows rows36_0_ok z10_ok (by decide) (by decide) (by decide)) (join
    (addRows rows36_1_ok z10_ok (by decide) (by decide) (by decide))
    (addRows rows36_2_ok z10_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows36_3_ok z10_ok (by decide) (by decide) (by decide))
    (addRows rows38_0_ok z47_ok (by decide) (by decide) (by decide))) (join
    (addRows rows40_0_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_1_ok z18_ok (by decide) (by decide) (by decide))))) (join (join (join
    (addRows rows40_2_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_3_ok z18_ok (by decide) (by decide) (by decide))) (join
    (addRows rows40_4_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_5_ok z18_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows40_6_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_7_ok z18_ok (by decide) (by decide) (by decide))) (join
    (addRows rows40_8_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_9_ok z18_ok (by decide) (by decide) (by decide)))))) (join (join (join
    (addRows rows40_10_ok z18_ok (by decide) (by decide) (by decide)) (join
    (addRows rows40_11_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_12_ok z18_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows40_13_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows40_14_ok z18_ok (by decide) (by decide) (by decide))) (join
    (addRows rows40_15_ok z18_ok (by decide) (by decide) (by decide))
    (addRows rows42_0_ok z11_ok (by decide) (by decide) (by decide))))) (join (join (join
    (addRows rows44_0_ok z24_ok (by decide) (by decide) (by decide))
    (addRows rows44_1_ok z24_ok (by decide) (by decide) (by decide))) (join
    (addRows rows44_2_ok z24_ok (by decide) (by decide) (by decide))
    (addRows rows44_3_ok z24_ok (by decide) (by decide) (by decide)))) (join (join
    (addRows rows44_4_ok z24_ok (by decide) (by decide) (by decide))
    (addRows rows44_5_ok z24_ok (by decide) (by decide) (by decide))) (join
    (addRows rows44_6_ok z24_ok (by decide) (by decide) (by decide))
    (addRows rows44_7_ok z24_ok (by decide) (by decide) (by decide))))))))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
theorem complete : z48 = Nat.sub (Nat.shiftLeft 1 10000000) 1 := by decide +kernel

theorem allSmall (m : ℕ) (hm : 0 < m) (hl : m ≤ 10000000) :
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*m :=
  interval z48_ok complete m hm hl

theorem allPeriods (i : ℕ) (hi : i < 10000000) : Attains 5920545668637600 i := by
  apply z48_ok
  rw [complete]
  have low (n : ℕ) (h : i < n) : ((1 <<< n)-1 : ℕ).testBit i = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact h
  exact low _ hi

end CantorCounts

namespace CantorCounts
open OMA.S_oeis_a388425

theorem rep_count {k : ℕ} (hk : 0 < k) : Den (rep k) k ∧ A368558 (rep k) = 2^k := by
  have e := rep_eq k
  have : 1 < (3:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  have pos : 0 < rep k := by omega
  refine ⟨⟨pos,hk,dvd_refl _⟩,?_⟩
  rw [half_count hk pos (by decide : 0 < 1) (by omega)]
  simp [count]

/-- The same consecutive block can be translated using any compatible
period, then scaled by an arbitrary power of two. -/
theorem translated {d k : ℕ} (h : Den d k) (co : k.Coprime 5920545668637600)
    (j i : ℕ) (hi : i < 10000000) :
    ∃ n : ℕ, 0 < n ∧ A368558 n = 2^j*(A368558 d + 2*i) := by
  obtain ⟨e,he,eq⟩ := allPeriods i hi
  have hp := Nat.mul_pos h.pos he.pos
  have ha := additive h he co
  refine ⟨3^j*(d*e),by positivity,?_⟩
  rw [doubleN _ hp]
  congr 1
  omega

theorem blocks (k : ℕ) (hk : 0 < k) (co : k.Coprime 5920545668637600)
    (j i : ℕ) (hi : i < 10000000) :
    ∃ n : ℕ, 0 < n ∧ A368558 n = 2^j*(2^k + 2*i) := by
  obtain ⟨h,e⟩ := rep_count hk
  rw [← e]
  exact translated h co j i hi

/-- In particular every positive even number whose odd part is at most
ten million occurs. -/
theorem scaled (m : ℕ) (hm : 0 < m) (hl : m ≤ 10000000) (j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ A368558 n = 2*(2^j*m) := by
  obtain ⟨k,q,s,_,hq,_,_,h⟩ := allSmall m hm hl
  refine ⟨3^j*q,by positivity,?_⟩
  rw [doubleN _ hq,h]
  ring

end CantorCounts

theorem OMA.solution : OMA.R_oeis_a388425_R1_H2_R2_H2_R1.H1 := by
  intro t ht _
  exact CantorCounts.allSmall (4*t+3) (by omega) (by omega)
