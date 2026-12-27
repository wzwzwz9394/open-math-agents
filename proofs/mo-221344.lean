import OMAStatements.S_mo_221344
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases

/-!
# Van Name’s fake Laver tables

In complementary coordinates the row operation deposits the second input into
the set bits of the first input minus one. This multiplies positive limiting
bit densities. For independent fair streams the two self-distributive terms
have densities 1/8 and 1/16 almost surely. Their finite-prefix agreement
probabilities are precisely the normalized counts in the question.

Problem by Joseph Van Name. Upstream statement by @MattGaiser.
-/

namespace FakeLaver
open Filter
open scoped Topology

abbrev Bits := ℕ → Bool

def ones (s : Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 => ones s n + (s n).toNat

def borrow (s : Bits) (i : ℕ) : Bool :=
  if ones s i = 0 then !(s i) else s i

def deposit (mask value : Bits) (i : ℕ) : Bool :=
  mask i && value (ones mask i)

def op (s t : Bits) := deposit (borrow s) t

def HasDensity (s : Bits) (p : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (ones s n : ℝ) / n) atTop (𝓝 p)

theorem ones_deposit (s t : Bits) (n : ℕ) :
    ones (deposit s t) n = ones t (ones s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones, ih, show ones s (n+1) = ones s n + (s n).toNat by rfl]
    cases hs : s n <;> simp [deposit, hs, ones]

theorem count_grows {s : Bits} {p : ℝ} (h : HasDensity s p) (hp : 0 < p) :
    Tendsto (ones s) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have lim := h.pos_mul_atTop hp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (ones s n : ℝ) / n * n = ones s n
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

theorem density_borrow {s : Bits} {p : ℝ} (hs : HasDensity s p) (hp : 0 < p) :
    HasDensity (borrow s) p := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((count_grows hs hp).eventually_ge_atTop 1)
  have same (n) (hn : k ≤ n) : (ones (borrow s) n:ℝ) - ones s n =
      (ones (borrow s) k:ℝ) - ones s k := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have pos := hk n hn
      simp only [ones, Nat.cast_add, borrow, if_neg (by omega : ones s n ≠ 0)]
      linarith
  let c : ℝ := ones (borrow s) k - (ones s k : ℝ)
  have plus := hs.add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at plus
  apply plus.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  change (ones s n:ℝ)/n + c/n = (ones (borrow s) n:ℝ)/n
  rw [←add_div]
  congr 1
  dsimp [c]
  linarith only [same n hn]

theorem density_deposit {s t : Bits} {p q : ℝ} (hs : HasDensity s p)
    (ht : HasDensity t q) (hp : 0 < p) : HasDensity (deposit s t) (p*q) := by
  have growth := count_grows hs hp
  have prod := hs.mul (ht.comp growth)
  apply prod.congr'
  filter_upwards [growth.eventually_ge_atTop 1] with n hn
  change (ones s n : ℝ)/n * ((ones t (ones s n):ℝ)/(ones s n)) =
    (ones (deposit s t) n:ℝ)/n
  rw [ones_deposit]
  have nz : (ones s n:ℝ) ≠ 0 := by exact_mod_cast (by omega : ones s n ≠ 0)
  field_simp

theorem density_op {s t : Bits} {p q : ℝ} (hs : HasDensity s p)
    (ht : HasDensity t q) (hp : 0 < p) : HasDensity (op s t) (p*q) :=
  density_deposit (density_borrow hs hp) ht hp

theorem fair_not_distributive (a b c : Bits) (ha : HasDensity a (1/2))
    (hb : HasDensity b (1/2)) (hc : HasDensity c (1/2)) :
    op a (op b c) ≠ op (op a b) (op a c) := by
  have left := density_op ha (density_op hb hc (by norm_num)) (by norm_num)
  have right := density_op (density_op ha hb (by norm_num))
    (density_op ha hc (by norm_num)) (by norm_num)
  intro e
  rw [e] at left
  have bad := tendsto_nhds_unique left right
  norm_num at bad

end FakeLaver

namespace FakeLaver

/-- The one-based table label of the low n bits in complementary coordinates. -/
def label (s : Bits) : ℕ → ℕ
  | 0 => 1
  | n+1 => label s n + (if s n then 0 else 2^n)

theorem label_bounds (s : Bits) (n : ℕ) : 1 ≤ label s n ∧ label s n ≤ 2^n := by
  induction n with
  | zero => simp [label,ones]
  | succ n ih =>
    have pos : 0 < 2^n := by positivity
    cases h : s n <;> simp only [label, h, Bool.false_eq_true, if_false, if_true, pow_succ] <;> omega

theorem ones_le (s : Bits) (n : ℕ) : ones s n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : s n <;> simp [ones,h] <;> omega

theorem full_iff (s : Bits) (n : ℕ) : label s n = 2^n ↔ ones s n = 0 := by
  induction n with
  | zero => simp [label,ones]
  | succ n ih =>
    have bounds := label_bounds s n
    have pos : 0 < 2^n := by positivity
    cases h : s n <;> simp [label,ones,pow_succ,h] <;> omega

theorem first_iff (s : Bits) (n : ℕ) : label s n = 1 ↔ ones s n = n := by
  induction n with
  | zero => simp [label,ones]
  | succ n ih =>
    have bounds := label_bounds s n
    have count := ones_le s n
    have pos : 0 < 2^n := by positivity
    cases h : s n <;> simp [label,ones,h] <;> omega

theorem label_ext {a b : Bits} {n : ℕ} (eq : ∀ i < n, a i = b i) :
    label a n = label b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [label, eq n (by omega), ih (fun i hi => eq i (by omega))]

theorem all_true {s : Bits} {n : ℕ} (e : label s n = 1) :
    ∀ i < n, s i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have bounds := label_bounds s n
    have pos : 0 < 2^n := by positivity
    cases h : s n <;> simp [label,h] at e
    · omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with lo|rfl
      · exact ih e i lo
      · exact h

theorem borrow_label (s : Bits) (n : ℕ) :
    label (borrow s) n = if label s n = 2^n then 1 else label s n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bounds := label_bounds s n
    have pos : 0 < 2^n := by positivity
    cases h : s n <;> by_cases f : label s n = 2^n <;>
      simp only [label, borrow, ←full_iff, ih, h, f, if_pos, if_neg, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, if_false, if_true, pow_succ] <;>
      (try split_ifs) <;> omega

def increment (s : Bits) (i : ℕ) : Bool :=
  if label s i = 1 then !(s i) else s i

theorem increment_label (s : Bits) (n : ℕ) :
    label (increment s) n = if label s n = 1 then 2^n else label s n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bounds := label_bounds s n
    have pos : 0 < 2^n := by positivity
    cases h : s n <;> by_cases f : label s n = 1 <;>
      simp only [label,increment,ih,h,f,if_pos,if_neg,Bool.not_false,Bool.not_true,
        Bool.false_eq_true, if_false, if_true, pow_succ] <;>
      (try split_ifs) <;> omega

theorem deposit_full (s t : Bits) (n : ℕ) :
    label (deposit s t) n = 2^n ↔ label t (ones s n) = 2^(ones s n) := by
  simp only [full_iff, ones_deposit]

theorem first_value {s t : Bits} {n : ℕ} (e : label t n = 1) :
    label (deposit s t) n = label s n := by
  apply label_ext
  intro i hi
  have q := all_true e (ones s i) (by have := ones_le s i; omega)
  simp [deposit,q]

theorem full_row {s t : Bits} {n : ℕ} (e : label s n = 2^n) :
    label (op s t) n = label t n := by
  have base : label (borrow s) n = 1 := by simp [borrow_label,e]
  apply label_ext
  intro i hi
  have all := all_true base
  have cnt : ∀ j ≤ n, ones (borrow s) j = j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => simp [ones, all _ (by omega : j < n), ih (by omega)]
  simp [op,deposit,all _ hi,cnt _ (by omega : i ≤ n)]

end FakeLaver

namespace FakeLaver
open OMA.S_mo_221344

private theorem op_ext_right {s a b : Bits} {n : ℕ} (eq : ∀ i < n, a i = b i) :
    label (op s a) n = label (op s b) n := by
  apply label_ext
  intro i hi
  simp [op,deposit,eq _ (lt_of_le_of_lt (ones_le _ _) hi)]

/-- At a lower-half row with y≥2 in the lower half, the preceding value
identifies the high bit required for the current output. -/
private theorem carry_rule (u v : Bits) (n : ℕ) (ux : u n = true) (vy : v n = true)
    (notFirst : 1 < label v n) :
    let prev := label (op u (increment v)) (n+1)
    (prev = 2*2^n ∨ prev < 2^n) ↔ op u v n = true := by
  let m := ones (borrow u) n
  have bounds := label_bounds (op u (increment v)) n
  have small := label_bounds v m
  have pos : 0 < 2^n := by positivity
  have endOfRun : label (op u (increment v)) n = 2^n ↔ label v m = 1 := by
    rw [op,deposit_full, increment_label]
    change (if label v m = 1 then 2^m else label v m - 1) = 2^m ↔ _
    split_ifs <;> omega
  let L := label (op u (increment v)) n
  change (L + (if borrow u n && increment v m then 0 else 2^n) = 2*2^n ∨
      L + (if borrow u n && increment v m then 0 else 2^n) < 2^n) ↔
      (borrow u n && v m) = true
  have le : L ≤ 2^n := bounds.2
  have lower : 1 ≤ L := bounds.1
  by_cases active : borrow u n = true
  · by_cases carry : label v m = 1
    · have e : L = 2^n := endOfRun.mpr carry
      cases bit : v m <;> simp [increment,active,carry,bit,e] <;> omega
    · have ne : L ≠ 2^n := fun e => carry (endOfRun.mp e)
      cases bit : v m <;> simp [increment,active,carry,bit] <;> omega
  · have zero : ones u n = 0 := by
      by_contra ne
      simp [borrow,ne,ux] at active
    have all : label (borrow u) n = 1 := by
      rw [borrow_label,if_pos ((full_iff u n).mpr zero)]
    have mn : m = n := (first_iff _ _).mp all
    have noEnd : L ≠ 2^n := by
      intro e
      have one : label v n = 1 := by simpa [mn] using endOfRun.mp e
      omega
    have off : borrow u n = false := Bool.eq_false_iff.mpr active
    simp [off] <;> omega

private theorem upper_iff (s : Bits) (n : ℕ) : 2^n < label s (n+1) ↔ s n = false := by
  obtain ⟨lo,hi⟩ := label_bounds s n
  cases bit : s n <;> simp [label,bit] <;> omega

theorem table_label (n : ℕ) (u v : Bits) :
    fakeTable n (label u n) (label v n) = label (op u v) n := by
  induction n generalizing u v with
  | zero => simp [fakeTable,label]
  | succ n ih =>
    let H := 2^n
    have hpos : 0 < H := by dsimp [H]; positivity
    suffices all : ∀ y : ℕ, ∀ u v : Bits, label v (n+1) = y →
        fakeTable (n+1) (label u (n+1)) y = label (op u v) (n+1) by
      exact all _ u v rfl
    intro y
    induction y using Nat.strong_induction_on with
    | h y prev =>
      intro u v hy
      let x := label u (n+1)
      have X := label_bounds u n
      have Y := label_bounds v n
      have X' := label_bounds u (n+1)
      have Y' := label_bounds v (n+1)
      have xdef : x = label u n + (if u n then 0 else H) := rfl
      have ydef : y = label v n + (if v n then 0 else H) := hy.symm
      change fakeTable (n+1) x y = _
      rw [fakeTable]
      change (if x = 2*H then y else if y ≤ 1 then x+1 else
        if H < x then fakeTable n (x-H) (if H < y then y-H else y)+H else
        if H < y then fakeTable (n+1) x (y-H) else
        let z := fakeTable (n+1) x (y-1)
        let w := fakeTable n x y
        if z=2*H ∨ z<H then w else w+H) = _
      by_cases full : x = 2*H
      · rw [if_pos full, full_row (show label u (n+1) = 2^(n+1) by
          change x = 2^(n+1); simpa [H,pow_succ,Nat.mul_comm] using full),hy]
      rw [if_neg full]
      by_cases first : y ≤ 1
      · have one : label v (n+1) = 1 := by omega
        rw [if_pos first,op,first_value one,borrow_label,if_neg (by
          change x ≠ 2^(n+1); simpa [H,pow_succ,Nat.mul_comm] using full)]
      rw [if_neg first]
      by_cases upper : H < x
      · have ub : u n = false := (upper_iff _ _).mp upper
        have ux : x - H = label u n := by simp [ub] at xdef; omega
        have nonempty : ones u n ≠ 0 := by
          intro e
          have f := (full_iff u n).mpr e
          simp [ub] at xdef
          omega
        have opbit : op u v n = false := by simp [op,deposit,borrow,nonempty,ub]
        have vv : (if H<y then y-H else y) = label v n := by
          cases bit : v n <;> simp [bit] at ydef <;> split_ifs <;> omega
        rw [if_pos upper,ux,vv,ih,label,opbit]; rfl
      rw [if_neg upper]
      have ub : u n = true := by
        cases bit : u n with
        | true => rfl
        | false => exact (upper ((upper_iff _ _).mpr bit)).elim
      have ux : x = label u n := by simpa [ub] using xdef
      by_cases highY : H < y
      · let v' : Bits := fun i => if i=n then true else v i
        have same (i) (hi : i < n) : v' i = v i := by simp [v', Nat.ne_of_lt hi]
        have vv : v n = false := (upper_iff _ _).mp (by change H < label v (n+1); rwa [hy])
        have low : label v' (n+1) = y-H := by
          rw [label, show v' n = true by simp [v'], label_ext same]
          simp [vv] at ydef
          simpa [ydef]
        have obit : op u v' n = op u v n := by
          unfold op deposit
          cases mask : borrow u n with
          | false => simp
          | true =>
            have m := ones_le (borrow u) n
            have lt : ones (borrow u) n < n := by
              by_contra! ng
              have one := (first_iff _ _).mpr (show ones (borrow u) n=n by omega)
              rw [borrow_label] at one
              split_ifs at one with hfull
              · have z := (full_iff _ _).mp hfull
                simp [borrow,z,ub] at mask
              · omega
            simp [same _ lt]
        rw [if_pos highY,prev (y-H) (by omega) u v' low, label, label,
          op_ext_right (s:=u) same,obit]
      · have vv : v n = true := by
          cases bit : v n with
          | true => rfl
          | false => exact (highY (hy ▸ (upper_iff _ _).mpr bit)).elim
        have yy : y = label v n := by simpa [vv] using ydef
        have ne : label v (n+1) ≠ 1 := by omega
        have low : label (increment v) (n+1) = y-1 := by rw [increment_label,if_neg ne,hy]
        rw [if_neg highY,prev (y-1) (by omega) u (increment v) low]
        have flag := carry_rule u v n ub vv (by omega)
        dsimp only at flag
        rw [show fakeTable n x y = label (op u v) n by rw [ux,yy,ih]]
        conv_rhs => rw [label]
        change (if _ then _ else _) = _
        by_cases on : op u v n = true
        · rw [if_pos (flag.mpr on),on]; simp
        · rw [if_neg (fun e => on (flag.mp e)), if_neg on]

end FakeLaver

namespace FakeLaver

theorem label_eq_iff (s t : Bits) (n : ℕ) :
    label s n = label t n ↔ ∀ i < n, s i = t i := by
  refine ⟨?_,label_ext⟩
  induction n with
  | zero => omega
  | succ n ih =>
    intro eq
    obtain ⟨a,b⟩ := label_bounds s n
    obtain ⟨c,d⟩ := label_bounds t n
    have bits : s n = t n := by
      cases u : s n <;> cases v : t n <;> simp [label,u,v] at eq ⊢ <;> omega
    have sub : label s n = label t n := by
      simpa only [label,bits,Nat.add_right_cancel_iff] using eq
    intro i hi
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with l|rfl
    · exact ih sub i l
    · exact bits

theorem label_surj (n x : ℕ) (hx : 1 ≤ x ∧ x ≤ 2^n) : ∃ s : Bits, label s n = x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => false,?_⟩
    simp [label] at *
    omega
  | succ n ih =>
    let H := 2^n
    by_cases low : x ≤ H
    · obtain ⟨v,hv⟩ := ih x ⟨hx.1,low⟩
      let s : Bits := fun i => if i=n then true else v i
      have e : label s n = label v n := label_ext (fun i hi => by simp [s,Nat.ne_of_lt hi])
      refine ⟨s,?_⟩
      rw [label,show s n = true by simp [s],e,hv]
      simp
    · have bound : 1 ≤ x-H ∧ x-H ≤ 2^n := by
        dsimp [H] at *
        rw [pow_succ] at hx
        omega
      obtain ⟨v,hv⟩ := ih (x-H) bound
      let s : Bits := fun i => if i=n then false else v i
      have e : label s n = label v n := label_ext (fun i hi => by simp [s,Nat.ne_of_lt hi])
      refine ⟨s,?_⟩
      rw [label,show s n = false by simp [s],e,hv]
      simp
      dsimp [H] at *
      omega

end FakeLaver

namespace FakeLaver
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section

abbrev Idx := Fin 3 × ℕ
abbrev Samples := Idx → Bool
abbrev coin : Measure Bool := uniformOn Set.univ
abbrev coins : Measure Samples := Measure.infinitePi (fun _ : Idx => coin)
def stream (w : Samples) (j : Fin 3) : Bits := fun i => w (j,i)

theorem coin_point (b : Bool) : coin {b} = 1/2 := by
  rw [uniformOn_univ]
  simp

theorem fair (j : Fin 3) : ∀ᵐ w ∂coins, HasDensity (stream w j) (1/2) := by
  let read : Bool → ℝ := fun b => (b.toNat : ℝ)
  let X := fun (i : ℕ) (w : Samples) => read (w (j,i))
  have mr : Measurable read := Measurable.of_discrete
  have ident (i) : IdentDistrib (X i) read coins coin := by
    have eval : IdentDistrib (fun w : Samples => w (j,i)) id coins coin :=
      ⟨(measurable_pi_apply _).aemeasurable,measurable_id.aemeasurable,
        by rw [Measure.map_id]; exact (measurePreserving_eval_infinitePi _ _).map_eq⟩
    exact eval.comp mr
  have indep := iIndepFun_infinitePi (P:=fun _ : Idx => coin) (X:=fun _ => read)
    (fun _ => mr)
  have ll := strong_law_ae_real X ((ident 0).integrable_iff.mpr Integrable.of_finite)
    (fun i k ne => indep.indepFun (show (j,i) ≠ (j,k) from fun e => ne (congrArg Prod.snd e)))
    (fun i => (ident i).trans (ident 0).symm)
  have mean : ∫ b, read b ∂coin = 1/2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    norm_num [read, Measure.real, coin_point, ENNReal.toReal_div]
  rw [(ident 0).integral_eq, mean] at ll
  filter_upwards [ll] with w hw
  apply hw.congr
  intro n
  have eq : ∑ i ∈ range n, X i w = (ones (stream w j) n:ℝ) := by
    induction n with
    | zero => simp [ones]
    | succ n ih => simp [sum_range_succ,ih,ones,X,stream,read]
  simp [eq]

end
end FakeLaver

namespace FakeLaver
open MeasureTheory ProbabilityTheory Filter Finset OMA.S_mo_221344
open scoped Topology ENNReal
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ

private def triple (n : ℕ) (w : Samples) : Triple :=
  (label (stream w 0) n,label (stream w 1) n,label (stream w 2) n)

private def box (n : ℕ) : Finset Triple :=
  let I := Icc 1 (2^n : ℕ)
  I ×ˢ (I ×ˢ I)

private def good (n : ℕ) : Finset Triple :=
  (box n).filter (fun t => fakeTable n t.1 (fakeTable n t.2.1 t.2.2) =
    fakeTable n (fakeTable n t.1 t.2.1) (fakeTable n t.1 t.2.2))

private def fiber (n : ℕ) (t : Triple) := {w : Samples | triple n w = t}
private def event (n : ℕ) := ⋃ t ∈ good n, fiber n t

private theorem triple_mem (n : ℕ) (w : Samples) : triple n w ∈ box n := by
  simp only [triple, box, mem_product,mem_Icc]
  exact ⟨label_bounds _ _,label_bounds _ _,label_bounds _ _⟩

private theorem triple_eq (n : ℕ) (w v : Samples) :
    triple n w = triple n v ↔ ∀ (j : Fin 3) (i : ℕ), i<n → w (j,i)=v (j,i) := by
  simp only [triple,Prod.mk.injEq,label_eq_iff,stream]
  constructor
  · rintro ⟨a,b,c⟩ j
    fin_cases j
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨h 0,h 1,h 2⟩

private theorem fiber_stats (n : ℕ) (t : Triple) (ht : t ∈ box n) :
    MeasurableSet (fiber n t) ∧ coins (fiber n t) = (1/8:ℝ≥0∞)^n := by
  classical
  obtain ⟨x,y,z⟩ := t
  simp only [box,mem_product,mem_Icc] at ht
  obtain ⟨a,ha⟩ := label_surj n x ht.1
  obtain ⟨b,hb⟩ := label_surj n y ht.2.1
  obtain ⟨c,hc⟩ := label_surj n z ht.2.2
  let w : Samples := fun p => if p.1=0 then a p.2 else if p.1=1 then b p.2 else c p.2
  have tw : triple n w = (x,y,z) := by
    have sa : stream w 0 = a := by funext i; simp [stream,w]
    have sb : stream w 1 = b := by funext i; simp [stream,w]
    have sc : stream w 2 = c := by funext i; simp [stream,w,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
    simp [triple,sa,sb,sc,ha,hb,hc]
  let I : Finset Idx := (univ : Finset (Fin 3)) ×ˢ range n
  have eq : fiber n (x,y,z) = Set.pi (I : Set Idx) (fun i => {w i}) := by
    ext v
    change (triple n v = (x,y,z)) ↔ _
    rw [←tw,triple_eq]
    constructor
    · intro e ⟨j,i⟩ hi
      exact e j i (by simpa [I] using hi)
    · intro e j i hi
      exact e (i:=(j,i)) (show (j,i) ∈ (I:Set Idx) by simpa [I] using hi)
  rw [eq]
  refine ⟨MeasurableSet.pi I.countable_toSet (fun i _ => measurableSet_singleton _),?_⟩
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [coin_point,prod_const,I,card_product,card_univ,Fintype.card_fin,card_range]
  rw [pow_mul]
  norm_num [←ENNReal.inv_pow]

private theorem event_iff (w : Samples) (n : ℕ) :
    w ∈ event n ↔ label (op (stream w 0) (op (stream w 1) (stream w 2))) n =
        label (op (op (stream w 0) (stream w 1)) (op (stream w 0) (stream w 2))) n := by
  have e : w ∈ event n ↔ triple n w ∈ good n := by
    simp only [event,Set.mem_iUnion,fiber,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t,ht,he⟩
      simpa [he] using ht
    · intro h
      exact ⟨_,h,rfl⟩
  rw [e,good,mem_filter,and_iff_right (triple_mem n w)]
  simp only [triple,table_label]

private theorem event_stats (n : ℕ) : MeasurableSet (event n) ∧
    coins (event n) = (count n : ℝ≥0∞) * (1/8:ℝ≥0∞)^n := by
  have stats (t) (ht : t ∈ good n) := fiber_stats n t (mem_filter.mp ht).1
  constructor
  · exact (good n).finite_toSet.measurableSet_biUnion (fun t ht => (stats t ht).1)
  · unfold event
    rw [measure_biUnion_finset (μ:=coins) (f:=fiber n) (s:=good n) (fun t _ u _ ne => Set.disjoint_left.mpr (fun w ht hu =>
      ne ((ht : triple n w=t).symm.trans hu))) (fun t ht => (stats t ht).1)]
    rw [sum_congr rfl (fun t ht => (stats t ht).2)]
    simp [sum_const,nsmul_eq_mul,show (good n).card = count n from rfl]

theorem solution : Tendsto density atTop (𝓝 0) := by
  have decreasing : Antitone event := by
    intro i j hij w hw
    have hj := (label_eq_iff _ _ _).mp ((event_iff w j).mp hw)
    exact (event_iff w i).mpr (label_ext (fun k hk => hj k (by omega)))
  have null : coins (⋂ n, event n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [fair 0,fair 1,fair 2] with w a b c
    intro all
    apply fair_not_distributive _ _ _ a b c
    funext i
    have h := (event_iff w (i+1)).mp (Set.mem_iInter.mp all (i+1))
    exact (label_eq_iff _ _ _).mp h i (by omega)
  have lim := tendsto_measure_iInter_atTop (μ:=coins) (fun n => (event_stats n).1.nullMeasurableSet)
    decreasing ⟨0,measure_ne_top _ _⟩
  rw [null] at lim
  have realLim := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp lim
  rw [ENNReal.toReal_zero] at realLim
  apply realLim.congr
  intro n
  change (coins (event n)).toReal = density n
  rw [(event_stats n).2]
  simp [density,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div,div_pow,div_eq_mul_inv]

end
end FakeLaver

theorem OMA.solution : type_of% @OMA.S_mo_221344.main := FakeLaver.solution
