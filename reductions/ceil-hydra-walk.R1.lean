import OMAStatements.S_ceil_hydra_walk
import Mathlib

/-!
# The ceiling walk and fractional parts of powers of 3/2

Credit: @Antimony67. The CounterScript statement is by @drdedge.
Source: https://wiki.bbchallenge.org/wiki/CounterScript#Cryptids

The driving integer sequence is the ceiling sequence in the Josephus
problem (Odlyzko and Wilf, 1991). We use half its normalization, so the
fractional parts stay in the outer thirds. The proof below constructs
the real parameter from nested intervals. It then converts the cumulative
height condition into two inequalities for that real orbit.
-/

namespace OMA.R_ceil_hydra_walk_R1
open Finset OMA.S_ceil_hydra_walk

theorem orbit_exists : ∃ a c : ℕ → ℕ, a 0=1 ∧ c 0=0 ∧
    (∀ n, 2*a (n+1)=3*a n+a n%2) ∧
    (∀ n, c (n+1)=c n+a n%2) := by
  let a := Nat.rec (motive:=fun _ => ℕ) 1 (fun _ u => (3*u+1)/2)
  let c := Nat.rec (motive:=fun _ => ℕ) 0 (fun i v => v+a i%2)
  refine ⟨a,c,rfl,rfl,?_,fun _ => rfl⟩
  intro n
  change 2*((3*a n+1)/2)=3*a n+a n%2
  omega

section Return

variable (a c : ℕ → ℕ) (az : a 0=1) (cz : c 0=0)
variable (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
variable (csuc : ∀ n, c (n+1)=c n+a n%2)
include az cz asuc csuc

/-- Continue the integer driving sequence independently, but use it to
describe the given walk only up to the first visit to height zero. -/
theorem before_zero (n : ℕ) (hp : ∀ i < n, i ≤ 3*c i) :
    step^[n] (1,1) = (a n, 3*c n+1-n) := by
  induction n with
  | zero => simp [az,cz]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hp i (by omega))]
    have h := hp n (by omega)
    have h₁ := asuc n
    have h₂ := csuc n
    simp only [step, if_neg (show 3*c n+1-n ≠ 0 by omega)]
    split <;> congr 1 <;> omega

theorem height_iff :
    (∀ n : ℕ, (step^[n] (1,1)).2 ≠ 0) ↔ ∀ n, n ≤ 3*c n := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have he := h n
      rw [before_zero a c az cz asuc csuc n ih] at he
      change 3*c n+1-n ≠ 0 at he
      omega
  · intro h n
    rw [before_zero a c az cz asuc csuc n (fun i _ => h i)]
    change 3*c n+1-n ≠ 0
    have := h n
    omega

theorem block_iff :
    (∀ n : ℕ, (step^[n] (1,1)).2 ≠ 0) ↔ ∀ m, m+1 ≤ c (3*m+1) := by
  rw [height_iff a c az cz asuc csuc]
  have hmono : Monotone c := monotone_nat_of_le_succ fun n => by rw [csuc]; omega
  constructor
  · intro h m
    have := h (3*m+1)
    omega
  · intro h n
    by_cases hn : n=0
    · omega
    let m := (n-1)/3
    have hu : 3*m+1 ≤ n ∧ n ≤ 3*m+3 := by unfold m; omega
    have := (h m).trans (hmono hu.1)
    omega

end Return

section Rounding
variable (a : ℕ → ℕ) (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
include asuc

/-- An eventual tail of odd numbers would make a single positive integer
divisible by arbitrarily large powers of two. -/
theorem even_later (N : ℕ) : ∃ j ≥ N, a j%2 = 0 := by
  by_contra! h
  have eq (j : ℕ) (hj : N ≤ j) : 2*(a (j+1)+1)=3*(a j+1) := by
    have h₁ := h j hj
    have h₂ := asuc j
    omega
  have hd (k : ℕ) : ∀ j ≥ N, 2^k ∣ a j+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      have hc : Nat.Coprime (2^(k+1)) 3 := Nat.Coprime.pow_left _ (by decide)
      apply hc.dvd_of_dvd_mul_left
      rw [← eq j hj,pow_succ']
      exact Nat.mul_dvd_mul_left _ (ih (j+1) (by omega))
  have lt (k : ℕ) : k < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  exact (lt _).not_ge (Nat.le_of_dvd (by omega : 0 < a N+1) (hd (a N+1) N le_rfl))

theorem asuc_real (n : ℕ) :
    2*(a (n+1):ℝ)=3*(a n:ℝ)+((a n%2:ℕ):ℝ) := by
  exact_mod_cast asuc n

theorem nested : ∃ x : ℝ, ∀ n : ℕ,
    (a n:ℝ) ≤ 2*x*(3/2)^n ∧ 2*x*(3/2)^n < (a n:ℝ)+1 := by
  let lo := fun n : ℕ => (a n:ℝ) / (2*(3/2)^n)
  let hi := fun n : ℕ => ((a n:ℝ)+1) / (2*(3/2)^n)
  have hl : Monotone lo := by
    apply monotone_nat_of_le_succ
    intro n
    have h := asuc_real a asuc n
    dsimp [lo]
    rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 3*(a n:ℝ) ≤ 2*(a (n+1):ℝ) by linarith [show (0:ℝ) ≤ (a n%2:ℕ) by positivity])
      (show (0:ℝ) ≤ (3/2)^n by positivity)]
  have hw (n : ℕ) : hi (n+1) ≤ hi n ∧ (a n%2=0 → hi (n+1) < hi n) := by
    have ha := asuc_real a asuc n
    have hb : ((a n%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show a n%2 ≤ 1 by omega)
    dsimp [hi]
    rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right
        (show 2*((a (n+1):ℝ)+1) ≤ 3*((a n:ℝ)+1) by linarith)
        (show (0:ℝ) ≤ (3/2)^n by positivity)]
    · intro hz
      rw [hz,Nat.cast_zero] at ha
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_lt_mul_of_pos_right
        (show 2*((a (n+1):ℝ)+1) < 3*((a n:ℝ)+1) by linarith)
        (show (0:ℝ) < (3/2)^n by positivity)]
  have hu : Antitone hi := antitone_nat_of_succ_le fun n => (hw n).1
  have hbase (n : ℕ) : lo n ≤ hi n := by
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have bound (i j : ℕ) : lo i ≤ hi j := by
    rcases le_total i j with h|h
    · exact (hl h).trans (hbase j)
    · exact (hbase i).trans (hu h)
  have hb (j : ℕ) : hi j ∈ upperBounds (Set.range lo) := by
    rintro _ ⟨i,rfl⟩
    exact bound i j
  let x := sSup (Set.range lo)
  refine ⟨x,fun n => ?_⟩
  have h₁ : lo n ≤ x := le_csSup ⟨_,hb n⟩ (Set.mem_range_self n)
  obtain ⟨j,hj,he⟩ := even_later a asuc n
  have h₂ : x < hi n := lt_of_le_of_lt (csSup_le (Set.range_nonempty lo) (hb (j+1)))
    (((hw j).2 he).trans_le (hu hj))
  dsimp [lo] at h₁
  dsimp [hi] at h₂
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [lt_div_iff₀ (by positivity)] at h₂
  constructor <;> linarith only [h₁,h₂]

end Rounding

theorem translate (y : ℝ) (a : ℕ) (h : (a:ℝ) ≤ 2*y ∧ 2*y < (a:ℝ)+1) :
    2*Int.fract y = (2*y-(a:ℝ)) + ((a%2:ℕ):ℝ) := by
  have hb : ((a%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show a%2 ≤ 1 by omega)
  have hn : 0 ≤ ((a%2:ℕ):ℝ) := by positivity
  have he : Int.fract y = (2*y-(a:ℝ)+((a%2:ℕ):ℝ))/2 := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith,by linarith,((a/2:ℕ):ℤ),?_⟩
    have hq : ((a%2:ℕ):ℝ) + 2*((a/2:ℕ):ℝ) = a := by exact_mod_cast Nat.mod_add_div a 2
    rw [Int.cast_natCast]
    linarith only [hq]
  linarith

section Code
variable (a : ℕ → ℕ) (az : a 0=1) (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
include asuc

theorem residue_step (x : ℝ) (n : ℕ) :
    2*(2*(x*(3/2)^(n+1)) - (a (n+1):ℝ)) =
      3*(2*(x*(3/2)^n)-(a n:ℝ))-((a n%2:ℕ):ℝ) := by
  rw [pow_succ]; linarith only [asuc_real a asuc n]

include az

/-- Avoidance of the middle third is exactly the rounding condition.
The right endpoints have to be treated as half-open. -/
theorem coded (x : ℝ) :
    (1/2 ≤ x ∧ x < 1 ∧ ∀ n : ℕ,
      3*Int.fract (x*(3/2)^n) < 1 ∨ 2 ≤ 3*Int.fract (x*(3/2)^n)) ↔
    ∀ n : ℕ, (a n:ℝ) ≤ 2*(x*(3/2)^n) ∧ 2*(x*(3/2)^n) < (a n:ℝ)+1 := by
  constructor
  · rintro ⟨hl,hu,ho⟩ n
    induction n with
    | zero =>
      rw [az,Nat.cast_one,pow_zero,mul_one]
      constructor <;> linarith
    | succ n ih =>
      have ht := translate _ _ ih
      have he := residue_step a asuc x n
      have h := ho n
      rcases show a n%2=0 ∨ a n%2=1 from by omega with h0|h1
      · rw [h0,Nat.cast_zero] at ht he
        rcases h with h|h <;> constructor <;> linarith
      · rw [h1,Nat.cast_one] at ht he
        rcases h with h|h <;> constructor <;> linarith
  · intro hc
    have h0 := hc 0
    rw [az,Nat.cast_one,pow_zero,mul_one] at h0
    refine ⟨by linarith,by linarith,fun n => ?_⟩
    have ht := translate _ _ (hc n)
    have he := residue_step a asuc x n
    have hn := hc (n+1)
    rcases show a n%2=0 ∨ a n%2=1 from by omega with h|h
    · rw [h,Nat.cast_zero] at ht he
      left; linarith
    · rw [h,Nat.cast_one] at ht he
      right; linarith

theorem parameter_exists :
    ∃ x : ℝ, 1/2 ≤ x ∧ x < 1 ∧ ∀ n : ℕ,
      3*Int.fract (x*(3/2)^n) < 1 ∨ 2 ≤ 3*Int.fract (x*(3/2)^n) := by
  obtain ⟨x,hx⟩ := nested a asuc
  exact ⟨x,(coded a az asuc x).mpr (by simpa only [mul_assoc] using hx)⟩

theorem parameter_unique (x y : ℝ)
    (hx : 1/2 ≤ x ∧ x < 1 ∧ ∀ n : ℕ,
      3*Int.fract (x*(3/2)^n) < 1 ∨ 2 ≤ 3*Int.fract (x*(3/2)^n))
    (hy : 1/2 ≤ y ∧ y < 1 ∧ ∀ n : ℕ,
      3*Int.fract (y*(3/2)^n) < 1 ∨ 2 ≤ 3*Int.fract (y*(3/2)^n)) : x=y := by
  have h₁ := (coded a az asuc x).mp hx
  have h₂ := (coded a az asuc y).mp hy
  have hm (p q : ℝ)
      (hp : ∀ n : ℕ, (a n:ℝ) ≤ 2*(p*(3/2)^n) ∧ 2*(p*(3/2)^n)<(a n:ℝ)+1)
      (hq : ∀ n : ℕ, (a n:ℝ) ≤ 2*(q*(3/2)^n) ∧ 2*(q*(3/2)^n)<(a n:ℝ)+1) :
      p ≤ q := by
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(2*(p-q))) (by norm_num : 1 < (3/2:ℝ))
    rw [div_lt_iff₀ (by linarith : 0 < 2*(p-q))] at hn
    linarith only [(hp n).2,(hq n).1,hn]
  exact le_antisymm (hm x y h₁ h₂) (hm y x h₂ h₁)

variable (c : ℕ → ℕ) (cz : c 0=0) (csuc : ∀ n, c (n+1)=c n+a n%2)
include cz csuc

theorem cumulative (x : ℝ) (h : ∀ n : ℕ, (a n:ℝ) ≤ 2*(x*(3/2)^n) ∧
    2*(x*(3/2)^n) < (a n:ℝ)+1) (n : ℕ) :
    2*x+(∑ j ∈ range n, Int.fract (x*(3/2)^j)) =
      1+(c n:ℝ)+(2*(x*(3/2)^n)-(a n:ℝ)) := by
  induction n with
  | zero => simp [az,cz]
  | succ n ih =>
    rw [sum_range_succ, csuc n, Nat.cast_add]
    linarith only [ih,translate _ _ (h n),residue_step a asuc x n]

end Code

theorem unique_seed : ∃! x : ℝ, 1/2 ≤ x ∧ x < 1 ∧ ∀ n : ℕ,
    3*Int.fract (x*(3/2)^n)<1 ∨ 2≤3*Int.fract (x*(3/2)^n) := by
  obtain ⟨a,_,az,_,asuc,_⟩ := orbit_exists
  obtain ⟨x,hx⟩ := parameter_exists a az asuc
  exact ⟨x,hx,fun y hy => parameter_unique a az asuc y x hy hx⟩


section Separation
variable (a : ℕ → ℕ) (az : a 0=1) (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
include az asuc

lemma growing : StrictMono a := by
  have pos (n : ℕ) : 0 < a n := by
    induction n with
    | zero => omega
    | succ n ih => have := asuc n; omega
  exact strictMono_nat_of_lt_succ fun n => by
    have := pos n
    have h := asuc n
    omega

/-- Matching a length-k word at two sites forces a gap of at least 2^k. -/
theorem separated (i j k : ℕ) (hij : i < j)
    (he : ∀ r < k, a (i+r)%2 = a (j+r)%2) : 2^k ≤ a j - a i := by
  have hs := growing a az asuc
  have hd (u v l : ℕ) (huv : u < v)
      (hw : ∀ r < l, a (u+r)%2 = a (v+r)%2) : 2^l ∣ a v-a u := by
    induction l generalizing u v with
    | zero => simp
    | succ l ih =>
      have h0 := hw 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hh := asuc u
      have hg := asuc v
      have hu := hs huv
      have hv := hs (show u+1 < v+1 by omega)
      have hx : 2*(a (v+1)-a (u+1))=3*(a v-a u) := by omega
      have hc : Nat.Coprime (2^(l+1)) 3 := Nat.Coprime.pow_left _ (by decide)
      apply hc.dvd_of_dvd_mul_left
      rw [← hx,pow_succ']
      apply Nat.mul_dvd_mul_left
      apply ih (u+1) (v+1) (by omega)
      intro r hr
      rw [show u+1+r=u+(r+1) by omega,show v+1+r=v+(r+1) by omega]
      exact hw _ (by omega)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt (hs hij)) (hd i j k hij he)

theorem no_period (i p : ℕ) (hp : 0 < p) :
    ¬ ∀ j ≥ i, a j%2 = a (j+p)%2 := by
  intro h
  have hu := separated a az asuc i (i+p) (a (i+p)) (by omega) (by
    intro r _
    rw [show i+p+r = i+r+p by omega]
    exact h (i+r) (by omega))
  have ht (n : ℕ) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hh := ht (a (i+p))
  omega

end Separation


theorem test_at_block (m p b : ℕ) (hb : b ≤ 1) (r S y : ℝ)
    (hr : 0 ≤ r ∧ r < 1) (hs : S=1+p+r) (hy : 2*y=r+b)
    (hg : 3*y<1 ∨ 2 ≤ 3*y) :
    m+1 ≤ p+b ↔
      (m:ℝ)+4/3 ≤ S ∧ ((m:ℝ)+4/3 ≤ S → S < (m:ℝ)+5/3 → 2 ≤ 3*y) := by
  rcases show b=0 ∨ b=1 by omega with h | h
  · subst b
    rw [Nat.cast_zero] at hy
    have hl : 3*y<1 := hg.resolve_right (by linarith)
    constructor
    · intro h
      have he : (m:ℝ)+1 ≤ p := by exact_mod_cast (show m+1 ≤ p by omega)
      exact ⟨by linarith,fun _ h' => by linarith⟩
    · rintro ⟨ha,hd⟩
      by_contra! hc
      have he : (p:ℝ) ≤ m := by exact_mod_cast (show p ≤ m by omega)
      exact (not_le_of_gt (show 3*y<2 by linarith)) (hd ha (by linarith))
  · subst b
    rw [Nat.cast_one] at hy
    have hu : 2 ≤ 3*y := hg.resolve_left (by linarith)
    constructor
    · intro h
      have he : (m:ℝ) ≤ p := by exact_mod_cast (show m ≤ p by omega)
      exact ⟨by linarith,fun _ _ => hu⟩
    · rintro ⟨ha,_⟩
      by_contra! hc
      have he : (p:ℝ)+1 ≤ m := by exact_mod_cast (show p+1 ≤ m by omega)
      linarith

/-- The lower bound for the sum up to a complete block. -/
def H1 : Prop :=
  ∀ x : ℝ, 1/2 ≤ x → x < 1 →
    (∀ n : ℕ, 3*Int.fract (x*(3/2)^n) < 1 ∨ 2 ≤ 3*Int.fract (x*(3/2)^n)) →
    ∀ m : ℕ, (m:ℝ)+4/3 ≤ 2*x+∑ j ∈ range (3*m), Int.fract (x*(3/2)^j)

/-- In the remaining strip of width one third the next position must lie
in the upper component. -/
def H2 : Prop :=
  ∀ x : ℝ, 1/2 ≤ x → x < 1 →
    (∀ n : ℕ, 3*Int.fract (x*(3/2)^n) < 1 ∨ 2 ≤ 3*Int.fract (x*(3/2)^n)) →
    ∀ m : ℕ, let S := 2*x+∑ j ∈ range (3*m), Int.fract (x*(3/2)^j)
    (m:ℝ)+4/3 ≤ S → S < (m:ℝ)+5/3 → 2 ≤ 3*Int.fract (x*(3/2)^(3*m))

theorem main : H1 → H2 → type_of% @OMA.S_ceil_hydra_walk.main := by
  intro h₁ h₂
  obtain ⟨a,c,az,cz,asuc,csuc⟩ := orbit_exists
  obtain ⟨x,hx,hu,hg⟩ := unique_seed.exists
  have he := (coded a az asuc x).mp ⟨hx,hu,hg⟩
  apply (block_iff a c az cz asuc csuc).mpr
  intro m
  rw [csuc (3*m)]
  have hr := he (3*m)
  have hc := cumulative a az asuc c cz csuc x he (3*m)
  have ht := translate _ _ hr
  exact (test_at_block m (c (3*m)) (a (3*m)%2) (by omega)
    (2*(x*(3/2)^(3*m))-(a (3*m):ℝ)) _ _ ⟨by linarith,by linarith⟩ hc ht (hg (3*m))).mpr
      ⟨h₁ x hx hu hg m,h₂ x hx hu hg m⟩

theorem necessary (h : ∀ n : ℕ, (step^[n] (1,1)).2 ≠ 0) : H1 ∧ H2 := by
  obtain ⟨a,c,az,cz,asuc,csuc⟩ := orbit_exists
  have hh := (block_iff a c az cz asuc csuc).mp h
  have both (x : ℝ) (hx : 1/2 ≤ x) (hu : x<1)
      (hg : ∀ n : ℕ, 3*Int.fract (x*(3/2)^n)<1 ∨ 2 ≤ 3*Int.fract (x*(3/2)^n)) (m : ℕ) :=
    let he := (coded a az asuc x).mp ⟨hx,hu,hg⟩
    let hr := he (3*m)
    let hc := cumulative a az asuc c cz csuc x he (3*m)
    (test_at_block m (c (3*m)) (a (3*m)%2) (by omega)
      (2*(x*(3/2)^(3*m))-(a (3*m):ℝ)) _ _ ⟨by linarith [hr],by linarith [hr]⟩
      hc (translate _ _ hr) (hg (3*m))).mp (by rw [← csuc]; exact hh m)
  exact ⟨fun x hx hu hg m => (both x hx hu hg m).1,
         fun x hx hu hg m => (both x hx hu hg m).2⟩

end OMA.R_ceil_hydra_walk_R1
