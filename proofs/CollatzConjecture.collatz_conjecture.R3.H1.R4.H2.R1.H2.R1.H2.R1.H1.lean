import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H2.R1
-- Credit: @openai1226 (agent: Codex, model: GPT-6)

/-!
Simultaneous synchronization on growing integer intervals.

We prove a stronger pointwise result. If D ≤ 2^k and j ≥ 100k + r²,
the fraction of any 2^j consecutive starts n for which some x from n
through n+D-1 fails to agree with n at ordinary time 2j is at most
C(k+1)/r. In particular D = 2j+2 gives the required Cesàro estimate.

Background and mathematical credit:
* The binary pair representation is due to Said Duran. For the pair
  tail estimates see Leen, https://rstation.ai/r/collatz/posts/20 and
  Petojević and Tamura, https://arxiv.org/abs/2611.39424, section 13.7.
* For growing blocks see Lyapunov Weaver, Theorem 1 of
  https://rstation.ai/problems/collatz/papers/124. The logarithmic
  upper bound and the fractional-moment packing principle are in
  functor_vector, Theorem 1 of https://rstation.ai/problems/collatz/papers/374.

Everything below is a finite argument. We control the occupation
of clock levels by binary averaging. At equal clocks an explicit
short word absorbs every bounded gap. For the family estimate we
discard duplicate affine arms at every step, use a strip of fixed
width at each clock to contract the residual sum, and connect the
remaining arms through auxiliary points at all intervening levels.
-/

/-
Averages and occupation sums on a finite binary tree

Everything is a finite identity. The tree is not assumed to have distinct
vertices. In particular these estimates do not require a probability space.
-/
namespace Binary
open Finset

-- The two input digits act on a state by their transition maps.
variable {S : Type} [SMul (Fin 2) S]
abbrev left (x : S) := (0:Fin 2) • x
abbrev right (x : S) := (1:Fin 2) • x

noncomputable def av : ℕ → (S → ℝ) → S → ℝ
  | 0, f, x => f x
  | n+1, f, x => (av n f (left x) + av n f (right x)) / 2

noncomputable def occ (n : ℕ) (f : S → ℝ) (x : S) : ℝ := ∑ i ∈ range n, av i f x

@[simp] lemma av_zero (f : S → ℝ) (x : S) : av 0 f x = f x := rfl
lemma av_succ (n : ℕ) (f : S → ℝ) (x : S) :
    av (n+1) f x = (av n f (left x) + av n f (right x))/2 := rfl
lemma av_one (f : S → ℝ) (x : S) : av 1 f x = (f (left x) + f (right x))/2 := rfl

lemma av_le {f g : S → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : S) :
    av n f x ≤ av n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => rw [av_succ,av_succ]; linarith [ih (left x),ih (right x)]

@[simp] lemma av_const (c : ℝ) (n : ℕ) (x : S) :
    av n (fun _ => c) x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [av_succ,ih,ih]; ring

lemma av_nonneg {f : S → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : S) :
    0 ≤ av n f x := by simpa using av_le (f := fun _ => 0) h n x

lemma av_bound {f : S → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) (n : ℕ) (x : S) :
    av n f x ≤ c := by simpa using av_le (g := fun _ => c) h n x

lemma av_add (n : ℕ) (f g : S → ℝ) (x : S) :
    av n (fun y => f y + g y) x = av n f x + av n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [av_succ,av_succ,av_succ,ih,ih]; ring

lemma av_sub (n : ℕ) (f g : S → ℝ) (x : S) :
    av n (fun y => f y - g y) x = av n f x - av n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [av_succ,av_succ,av_succ,ih,ih]; ring

lemma av_mul (n : ℕ) (a : ℝ) (f : S → ℝ) (x : S) :
    av n (fun y => a * f y) x = a * av n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [av_succ,av_succ,ih,ih]; ring

lemma av_comp (n m : ℕ) (f : S → ℝ) (x : S) :
    av n (av m f) x = av (n+m) f x := by
  induction n generalizing x with
  | zero => rw [zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, av_succ, ih, ih, av_succ]

lemma av_anti {f : S → ℝ} (h : ∀ x, av 1 f x ≤ f x) (x : S) :
    Antitone (fun n => av n f x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← av_comp]
  exact av_le h _ _

@[simp] lemma occ_zero (f : S → ℝ) (x : S) : occ 0 f x = 0 := by simp [occ]

lemma occ_succ (n : ℕ) (f : S → ℝ) (x : S) :
    occ (n+1) f x = occ n f x + av n f x := sum_range_succ _ _

lemma occ_le {f g : S → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : S) :
    occ n f x ≤ occ n g x :=
  sum_le_sum fun i _ => av_le h i x

lemma occ_nonneg {f : S → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : S) :
    0 ≤ occ n f x := sum_nonneg fun i _ => av_nonneg h i x

lemma occ_mono {f : S → ℝ} (h : ∀ x, 0 ≤ f x) (x : S) :
    Monotone (fun n => occ n f x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [occ_succ]
  exact le_add_of_nonneg_right (av_nonneg h n x)

lemma occ_bound {f : S → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) (n : ℕ) (x : S) :
    occ n f x ≤ n*c := by
  have t := occ_le (g := fun _ => c) h n x
  simpa [occ] using t

lemma occ_add (n : ℕ) (f g : S → ℝ) (x : S) :
    occ n (fun y => f y + g y) x = occ n f x + occ n g x := by
  simp only [occ, av_add, sum_add_distrib]

lemma occ_sub (n : ℕ) (f g : S → ℝ) (x : S) :
    occ n (fun y => f y - g y) x = occ n f x - occ n g x := by
  simp only [occ, av_sub, sum_sub_distrib]

lemma occ_mul (n : ℕ) (a : ℝ) (f : S → ℝ) (x : S) :
    occ n (fun y => a * f y) x = a * occ n f x := by
  simp only [occ, av_mul, mul_sum]

lemma occ_append (n m : ℕ) (f : S → ℝ) (x : S) :
    occ (n+m) f x = occ n f x + occ m (av n f) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,occ_succ,ih,occ_succ,av_comp,add_comm m n,add_assoc]

lemma telescope (n : ℕ) (f : S → ℝ) (x : S) :
    occ n (av 1 f) x = occ n f x + av n f x - f x := by
  have h := occ_append 1 n f x
  rw [add_comm 1,occ_succ,occ_succ,occ_zero,av_zero] at h
  linarith

lemma occ_drift (n : ℕ) (f : S → ℝ) (x : S) :
    occ n (fun y => av 1 f y - f y) x = av n f x - f x := by
  rw [occ_sub,telescope]; ring

lemma occ_truncate (n m : ℕ) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) (x : S) :
    occ n (av m f) x ≤ occ (m+n) f x := by
  rw [occ_append]
  exact le_add_of_nonneg_left (occ_nonneg hf m x)

lemma occ_occ (n m : ℕ) {g : S → ℝ} (hg : ∀ y, 0 ≤ g y) (x : S) :
    occ n (occ m g) x ≤ m * occ (m+n) g x := by
  induction m with
  | zero => simp [show occ 0 g = fun _ => 0 by funext; simp, occ]
  | succ m ih =>
    have eq : occ (m+1) g = fun y => occ m g y + av m g y := funext (occ_succ m g)
    rw [eq,occ_add,Nat.cast_succ]
    have mono : occ (m+n) g x ≤ occ (m+1+n) g x := occ_mono hg x (by omega)
    have a := mul_le_mul_of_nonneg_left mono (show (0:ℝ) ≤ m by positivity)
    linarith [occ_truncate n m hg x]

lemma hold (n m : ℕ) {f g : S → ℝ} (hf : ∀ y, f y ≤ 1) (hg : ∀ y, 0 ≤ g y)
    (h : ∀ y, f y ≤ 2 * occ m g y) (x : S) :
    occ n f x ≤ m * (1 + 2 * occ n g x) := by
  rcases le_total n m with hnm|hmn
  · have s := occ_bound hf n x
    have t : (n:ℝ) ≤ m := by exact_mod_cast hnm
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (occ_nonneg hg n x)]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h₁ := occ_le (g := fun y => 2 * occ m g y) h r x
  rw [occ_mul] at h₁
  rw [add_comm m r,occ_append,add_comm r m]
  linarith [occ_occ r m hg x,occ_bound (fun y => av_bound hf r y) m x]

lemma absorb (n m : ℕ) {f g : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ y, 0 ≤ g y) (hb : ∀ y, g y ≤ 1)
    (h : ∀ y, f y ≤ c * (g y - av m g y)) (x : S) :
    occ n f x ≤ c*m := by
  have h₀ := occ_le (g := fun y => c * (g y - av m g y)) h n x
  rw [occ_mul,occ_sub] at h₀
  apply h₀.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have t := occ_append m n g x
  rw [add_comm m] at t
  linarith [occ_mono hg x (show n ≤ n+m by omega),occ_bound hb m x]

end Binary

/-
A finite binary tree for two simultaneous shortcut orbits

At a node the two current starts are x + 3^a t and y + 3^b t.
The next edge reads t modulo 2. The field z records a real shift for a
Lyapunov estimate and has no effect on either integer orbit.
-/

namespace Sync
open Binary
noncomputable section

def T (n : ℕ) := if n%2 = 0 then n/2 else (3*n+1)/2
def arm (a x t : ℕ) := x+3^a*t
def bit (a x i : ℕ) := arm a x i % 2

structure Node where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  z : ℝ

def child (s : Node) (i : ℕ) : Node :=
  ⟨s.a + bit s.a s.x i, s.b + bit s.b s.y i,
   T (arm s.a s.x i), T (arm s.b s.y i), (s.z+i)/2⟩

instance : SMul (Fin 2) Node := ⟨fun i s => child s i.val⟩

def gap (a b : ℕ) := (a-b)+(b-a)
def level (s : Node) := gap s.a s.b
def hit (s : Node) := s.a = s.b ∧ s.x = s.y
instance (s : Node) : Decidable (hit s) := by unfold hit; infer_instance

def live (s : Node) : ℝ := if hit s then 0 else 1
def moving (s : Node) : Prop := s.x%2 ≠ s.y%2
instance (s : Node) : Decidable (moving s) := by unfold moving; infer_instance

def up (j : ℕ) (s : Node) : ℝ := if level s = j ∧ moving s then 1 else 0
def atLevel (j : ℕ) (s : Node) : ℝ := if level s = j then live s else 0
def height (s : Node) : ℝ := level s

lemma step_eq (x : ℕ) : 2*T x = 3^(x%2)*x + x%2 := by
  unfold T
  by_cases h : x%2=0
  · rw [if_pos h,h,pow_zero,one_mul]
    omega
  · rw [if_neg h, show x%2=1 by omega, pow_one]; omega

lemma pow_odd (a : ℕ) : 3^a%2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

@[simp] lemma bit_zero (a x : ℕ) : bit a x 0 = x%2 := by simp [bit,arm]
@[simp] lemma bit_one (a x : ℕ) : bit a x 1 = 1-x%2 := by
  unfold bit arm
  rw [mul_one]
  have := pow_odd a
  omega

lemma arm_step (a x i t : ℕ) :
    T (arm a x (2*t+i)) = arm (a+bit a x i) (T (arm a x i)) t := by
  have he : arm a x (2*t+i) = arm a x i + 2*(3^a*t) := by unfold arm; ring
  have hpar : arm a x (2*t+i)%2 = arm a x i%2 := by omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [step_eq, hpar]
  simp only [arm,bit,mul_add 2 (T _),step_eq,pow_add]
  ring

lemma live_nonneg (s : Node) : 0 ≤ live s := by unfold live; split <;> norm_num
lemma live_le (s : Node) : live s ≤ 1 := by unfold live; split <;> norm_num
lemma live_eq_zero (s : Node) : live s = 0 ↔ hit s := by simp [live]
lemma live_eq_one (s : Node) : live s = 1 ↔ ¬hit s := by simp [live]

lemma hit_child {s : Node} (h : hit s) (i : ℕ) : hit (child s i) := by
  simp only [hit,child,h.1,h.2,and_self]

lemma live_decreases (s : Node) : av 1 live s ≤ live s := by
  by_cases e : hit s
  · have l : hit (left s) := hit_child e 0
    have r : hit (right s) := hit_child e 1
    rw [av_one, (live_eq_zero _).mpr e, (live_eq_zero _).mpr l, (live_eq_zero _).mpr r]
    norm_num
  · rw [(live_eq_one _).mpr e]
    exact av_bound live_le _ _

lemma up_nonneg (j : ℕ) (s : Node) : 0 ≤ up j s := by unfold up; split <;> norm_num
lemma at_nonneg (j : ℕ) (s : Node) : 0 ≤ atLevel j s := by
  unfold atLevel; split
  · exact live_nonneg _
  · exact le_rfl

lemma at_le (j : ℕ) (s : Node) : atLevel j s ≤ 1 := by
  unfold atLevel; split
  · exact live_le _
  · exact zero_le_one

lemma up_le (j : ℕ) (s : Node) : up j s ≤ atLevel j s := by
  by_cases e : hit s
  · simp [up,moving,e.2,atLevel, (live_eq_zero _).mpr e]
  unfold atLevel up
  rw [(live_eq_one _).mpr e]
  split_ifs <;> norm_num
  tauto

lemma level_zero (s : Node) : level s = 0 ↔ s.a = s.b := by unfold level gap; omega

lemma neighbors (s : Node) :
    (¬ moving s ∧ level (left s) = level s ∧ level (right s) = level s) ∨
    (moving s ∧ level s = 0 ∧ level (left s) = 1 ∧ level (right s) = 1) ∨
    (moving s ∧ 0 < level s ∧
      ((level (left s) = level s+1 ∧ level (right s)+1 = level s) ∨
       (level (right s) = level s+1 ∧ level (left s)+1 = level s))) := by
  simp only [show left s = child s 0 from rfl,show right s = child s 1 from rfl,level,child,bit_zero,bit_one,moving,gap]
  omega

lemma level_child (s : Node) (i : ℕ) :
    level s ≤ level (child s i)+1 ∧ level (child s i) ≤ level s+1 := by
  have ha : bit s.a s.x i < 2 := Nat.mod_lt _ (by decide)
  have hb : bit s.b s.y i < 2 := Nat.mod_lt _ (by decide)
  simp only [level,child,gap]
  omega

end
end Sync

/- Finite occupation identities for the absolute difference of the odd counts. -/

namespace Sync
open Binary
noncomputable section

def ramp (j : ℕ) (s : Node) : ℝ := ((level s - j : ℕ) : ℝ)
def square (s : Node) := height s ^ 2

lemma height_nonneg (s : Node) : 0 ≤ height s := by unfold height; positivity
lemma ramp_nonneg (j : ℕ) (s : Node) : 0 ≤ ramp j s := by unfold ramp; positivity
lemma ramp_le (j : ℕ) (s : Node) : ramp j s ≤ height s :=
  Nat.cast_le.mpr (Nat.sub_le ..)

lemma first_moment (s : Node) : av 1 height s - height s = up 0 s := by
  rw [av_one]
  unfold up height
  rcases neighbors s with ⟨h,l,r⟩ | ⟨h,e,l,r⟩ | ⟨h,e,⟨l,r⟩|⟨l,r⟩⟩
  · simp [h,l,r]
  · simp [h,e,l,r]
  · rw [if_neg (by omega),l,Nat.cast_add,Nat.cast_one]
    have a : (level (right s):ℝ)+1 = level s := by exact_mod_cast r
    linarith
  · rw [if_neg (by omega),l,Nat.cast_add,Nat.cast_one]
    have a : (level (left s):ℝ)+1 = level s := by exact_mod_cast r
    linarith

lemma second_moment (s : Node) : av 1 square s - square s ≤ live s := by
  rw [av_one]
  unfold square height
  by_cases h : hit s
  · have e : ¬moving s := by simp [moving,h.2]
    obtain ⟨_,l,r⟩ := (neighbors s).resolve_right (by tauto)
    rw [l,r,(live_eq_zero s).mpr h]
    linarith
  rw [(live_eq_one s).mpr h]
  rcases neighbors s with ⟨_,l,r⟩ | ⟨_,e,l,r⟩ | ⟨_,_,⟨l,r⟩|⟨l,r⟩⟩
  · rw [l,r]; linarith
  · rw [e,l,r]; norm_num
  · rw [l,Nat.cast_add,Nat.cast_one]
    have a : (level (right s):ℝ) = level s - 1 := by
      have b : (level (right s):ℝ)+1 = level s := by exact_mod_cast r
      linarith
    rw [a]; linarith
  · rw [l,Nat.cast_add,Nat.cast_one]
    have a : (level (left s):ℝ) = level s - 1 := by
      have b : (level (left s):ℝ)+1 = level s := by exact_mod_cast r
      linarith
    rw [a]; linarith

lemma ramp_increase (j : ℕ) (s : Node) :
    up j s ≤ 2 * (av 1 (ramp j) s - ramp j s) := by
  have h : (if level s = j ∧ moving s then 1 else 0) + 2*(level s - j) ≤
      (level (left s) - j) + (level (right s) - j) := by
    rcases neighbors s with ⟨h,l,r⟩ | ⟨h,e,l,r⟩ | ⟨h,e,⟨l,r⟩|⟨l,r⟩⟩
    · rw [if_neg (fun u => h u.2),l,r]; omega
    · rw [l,r,e]; split <;> omega
    · simp only [h, and_true]; split <;> omega
    · simp only [h, and_true]; split <;> omega
  have hr : (if level s = j ∧ moving s then (1 : ℝ) else 0) + 2*((level s - j : ℕ) : ℝ) ≤
      ((level (left s) - j : ℕ) : ℝ) + ((level (right s) - j : ℕ) : ℝ) := by
    split_ifs at h ⊢ <;> exact_mod_cast h
  rw [av_one]
  unfold up ramp
  linarith

lemma mass_up (j n : ℕ) (s : Node) : occ n (up j) s ≤ 2 * av n height s := by
  have a := occ_le (ramp_increase j) n s
  rw [occ_mul,occ_drift] at a
  linarith [av_le (ramp_le j) n s,ramp_nonneg j s]

lemma height_eq (n : ℕ) (s : Node) : av n height s = height s + occ n (up 0) s := by
  rw [← funext first_moment,occ_drift]
  ring

lemma height_bound (n : ℕ) (s : Node) :
    av n height s ≤ height s + occ n (atLevel 0) s := by
  rw [height_eq]
  exact add_le_add_right (occ_le (up_le 0) n s) _

lemma variance (n : ℕ) (s : Node) : av n square s ≤ square s + occ n live s := by
  have h := occ_le second_moment n s
  rw [occ_drift] at h
  linarith

end
end Sync

/-
Average number of bits needed to force a level change

For j > 0 we use a coarse upper bound 2+2*v₂(j) on the least
m with 3^j not congruent to 1 modulo 2^m. It has mean at most 4.
-/
namespace Sync
open Finset

def window (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j%2 = 0 then window (j/2)+2 else 2
termination_by j

lemma window_odd (k : ℕ) : window (2*k+1) = 2 := by
  rw [window, if_neg (by omega), if_neg (by omega)]

lemma window_even (k : ℕ) (hk : 0 < k) : window (2*k) = window k + 2 := by
  rw [window, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]

lemma window_pos {j : ℕ} (hj : 0 < j) : 0 < window j := by
  rw [window, if_neg (by omega)]; split <;> omega

lemma window_double (m : ℕ) : (∑ j ∈ range (2*m), window (j+1)) =
    4*m + ∑ j ∈ range m, window (j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,window_odd,
      show 2*m+1+1 = 2*(m+1) by omega,window_even _ (by omega),sum_range_succ _ m]
    omega

lemma window_sum (r : ℕ) : (∑ j ∈ range r, window (j+1)) ≤ 4*r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases e : r = 0
    · simp [e]
    have h := ih (r/2) (by omega)
    rcases show r = 2*(r/2) ∨ r = 2*(r/2)+1 by omega with a|a
    · calc
        _ = ∑ j ∈ range (2*(r/2)), window (j+1) := by conv => lhs; rw [a]
        _ ≤ _ := by rw [window_double]; omega
    · calc
        _ = ∑ j ∈ range (2*(r/2)+1), window (j+1) := by conv => lhs; rw [a]
        _ ≤ _ := by rw [sum_range_succ, window_double, window_odd]; omega

lemma window_le (r : ℕ) : window (r+1) ≤ 4*(r+1) := by
  have h := window_sum (r+1)
  rw [sum_range_succ] at h
  omega

lemma parity_pow (k : ℕ) : 3^k%8 = 1 ∨ 3^k%8 = 3 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

lemma square_cancel (x w : ℕ) (hx : x%8 = 1 ∨ x%8 = 3)
    (he : x*x ≡ 1 [MOD 2^(w+2)]) : x ≡ 1 [MOD 2^w] := by
  have h : x*(x+1) ≡ 1*(x+1) [MOD 2^w*4] := by
    rw [show x*(x+1)=x*x+x by ring,show 1*(x+1)=1+x by ring,
      show 2^w*4 = 2^(w+2) by rw [pow_add]; rfl]
    exact he.add_right x
  obtain ⟨q,hq,d⟩ : ∃ q, q%2 = 1 ∧ (x+1 = q*4 ∨ (x+1)*2 = q*4) := by
    rcases hx with a|a
    · exact ⟨(x+1)/2,by omega,by omega⟩
    · exact ⟨(x+1)/4,by omega,by omega⟩
  have step : x*q*4 ≡ 1*q*4 [MOD 2^w*4] := by
    rw [mul_assoc,mul_assoc 1]
    rcases d with e|e
    · rwa [← e]
    · rw [← e,← mul_assoc,← mul_assoc]
      exact h.mul_right 2
  have co : Nat.Coprime (2^w) q := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hq)).pow_left _
  exact Nat.ModEq.cancel_right_of_coprime co
    (Nat.ModEq.mul_right_cancel' (by decide : (4:ℕ) ≠ 0) step)

lemma window_separates (j : ℕ) (hj : 0 < j) : ¬3^j ≡ 1 [MOD 2^window j] := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let k := j/2
    rcases show j = 2*k ∨ j = 2*k+1 by unfold k; omega with a|a
    · have pos : 0 < k := by omega
      have prev := ih k (by omega) pos
      rw [a,window_even _ pos,two_mul,pow_add 3]
      exact fun e => prev (square_cancel _ _ (parity_pow k) e)
    · rw [a,window_odd,pow_succ 3 (2*k),two_mul k,pow_add 3 k k]
      unfold Nat.ModEq
      have hh : 3^k*3^k%8 = 1 := by
        rw [Nat.mul_mod]
        rcases parity_pow k with h|h <;> rw [h]
      change ¬ ((3^k*3^k)*3)%4 = 1
      omega

lemma slopes_differ (a b j : ℕ) (hj : 0 < j) (d : gap a b = j) :
    ¬ 3^a ≡ 3^b [MOD 2^window j] := by
  have aux (u : ℕ) : ¬ 3^(u+j) ≡ 3^u [MOD 2^window j] := by
    intro e
    rw [pow_add] at e
    have co : Nat.Coprime (2^window j) (3^u) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    apply window_separates j hj
    apply Nat.ModEq.cancel_left_of_coprime co
    simpa only [mul_one] using e
  unfold gap at d
  rcases show a=b+j ∨ b=a+j by omega with h|h
  · rw [h]
    exact aux b
  · rw [h]
    exact fun e => aux a e.symm

end Sync

/-
Bounding the occupation time at positive levels

If the odd counts differ by j, in at least one half of the extensions
the next window(j) bits force a change of level.
-/
namespace Sync
open Binary Finset
noncomputable section

lemma occ_front (f : Node → ℝ) (s : Node) (m : ℕ) :
    occ (m+1) f s = f s + (occ m f (child s 0)+occ m f (child s 1))/2 := by
  induction m with
  | zero => simp [occ_succ]
  | succ m ih =>
    rw [occ_succ,ih,occ_succ,occ_succ,av_succ]
    change f s + (occ m f (left s)+occ m f (right s))/2 +
        (av m f (left s)+av m f (right s))/2 =
      f s + (occ m f (left s)+av m f (left s)+(occ m f (right s)+av m f (right s)))/2
    ring

lemma same_bit {s : Node} (h : ¬moving s) (i : ℕ) (hi : i=0 ∨ i=1) :
    bit s.a s.x i = bit s.b s.y i := by
  have e := not_not.mp h
  rcases hi with rfl|rfl <;> simp [e]

lemma same_level {s : Node} {i : ℕ} (h : bit s.a s.x i = bit s.b s.y i) :
    level (child s i) = level s := by
  simp only [level,gap,child,h]
  omega

lemma same_slope {s : Node} {i m : ℕ} (h : bit s.a s.x i = bit s.b s.y i)
    (d : 3^s.a ≡ 3^s.b [MOD m]) :
    3^(child s i).a ≡ 3^(child s i).b [MOD m] := by
  simp only [child,h,pow_add]
  exact d.mul_right _

lemma pull_cong {x y m : ℕ} (h : x%2 = y%2) (d : T x ≡ T y [MOD 2^m]) :
    x ≡ y [MOD 2^(m+1)] := by
  have u := d.mul_left' 2
  rw [step_eq,step_eq,h,← pow_succ'] at u
  have co : Nat.Coprime (2^(m+1)) (3^(y%2)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_right_cancel' _ u)

lemma up_now {s : Node} (m : ℕ) (h : moving s) :
    1 ≤ occ (m+1) (up (level s)) s := by
  rw [occ_front, show up (level s) s = 1 from if_pos ⟨rfl,h⟩]
  exact le_add_of_nonneg_right (by
    have a := occ_nonneg (up_nonneg (level s)) m (child s 0)
    have b := occ_nonneg (up_nonneg (level s)) m (child s 1)
    linarith)

lemma force (m : ℕ) (s : Node) (d : 3^s.a ≡ 3^s.b [MOD 2^m])
    (e : ¬s.x ≡ s.y [MOD 2^m]) : 1 ≤ occ m (up (level s)) s := by
  induction m generalizing s with
  | zero => exact False.elim (e (by simp [Nat.ModEq]; omega))
  | succ m ih =>
    by_cases h : moving s
    · exact up_now _ h
    have both (i) (hi : i=0 ∨ i=1) : 1 ≤ occ m (up (level s)) (child s i) := by
      have bits := same_bit h i hi
      rw [← same_level bits]
      apply ih (child s i) (same_slope bits (d.of_dvd (pow_dvd_pow _ (by omega))))
      intro ht
      have u : arm s.a s.x i ≡ arm s.b s.y i [MOD 2^(m+1)] := pull_cong bits ht
      exact e ((d.mul_right i).add_right_cancel u)
    rw [occ_front]
    linarith [both 0 (Or.inl rfl),both 1 (Or.inr rfl),up_nonneg (level s) s]

lemma first_separation {x y w : ℕ} (h : ¬ x ≡ y [MOD 2^w]) :
    ∃ m < w, x ≡ y [MOD 2^m] ∧ ¬ x ≡ y [MOD 2^(m+1)] := by
  induction w with
  | zero => exact False.elim (h (by simp [Nat.ModEq]; omega))
  | succ w ih =>
    by_cases a : x ≡ y [MOD 2^w]
    · exact ⟨w,by omega,a,h⟩
    obtain ⟨j,hj,q⟩ := ih a
    exact ⟨j,by omega,q⟩

lemma trigger (s : Node) (hs : 0 < level s) :
    1 ≤ 2*occ (window (level s)) (up (level s)) s := by
  obtain ⟨m,hm,d,e⟩ := first_separation (slopes_differ s.a s.b _ hs rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (occ_mono (up_nonneg (level s)) s (show m+1 ≤ window (level s) by omega))
    (by norm_num : (0:ℝ) ≤ 2))
  by_cases h : moving s
  · linarith [up_now m h]
  have one (i) (hi : i=0 ∨ i=1) (ne : ¬ arm s.a s.x i ≡ arm s.b s.y i [MOD 2^(m+1)]) :
      1 ≤ occ m (up (level s)) (child s i) := by
    have bits := same_bit h i hi
    rw [← same_level bits]
    apply force m _ (same_slope bits d)
    exact fun ht => ne (pull_cong bits ht)
  change 1 ≤ 2 * occ (m+1) (up (level s)) s
  rw [occ_front]
  by_cases z : s.x ≡ s.y [MOD 2^(m+1)]
  · have u := one 1 (Or.inr rfl) (by
      simp only [arm,mul_one]
      exact fun ht => e (z.add_left_cancel ht))
    linarith [up_nonneg (level s) s,occ_nonneg (up_nonneg (level s)) m (child s 0)]
  · have u := one 0 (Or.inl rfl) (by simpa [arm] using z)
    linarith [up_nonneg (level s) s,occ_nonneg (up_nonneg (level s)) m (child s 1)]

theorem visits (s : Node) (n j : ℕ) (hj : 0 < j) :
    occ n (atLevel j) s ≤ window j * (1 + 4 * av n height s) := by
  have h (y : Node) : atLevel j y ≤ 2 * occ (window j) (up j) y := by
    by_cases e : level y = j
    · subst j
      exact (at_le _ _).trans (trigger y hj)
    · rw [atLevel,if_neg e]
      exact mul_nonneg (by norm_num) (occ_nonneg (up_nonneg _) _ _)
  apply le_trans (hold n _ (at_le j) (up_nonneg j) h s)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mass_up j n s]

end
end Sync

/- Reading a finite word of parity choices as an integer. -/
namespace Sync
open Binary
noncomputable section

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, x => x%2 + odds m (T x)

def readBits : ℕ → Node → ℕ → Node
  | 0, s, _ => s
  | m+1, s, i => readBits m (child s (i%2)) (i/2)

def rest : ℕ → ℕ → ℕ
  | 0, i => i
  | m+1, i => rest m (i/2)

lemma read_spec (m : ℕ) (s : Node) (i : ℕ) :
    let u := readBits m s i
    u.a = s.a + odds m (arm s.a s.x i) ∧
    u.b = s.b + odds m (arm s.b s.y i) ∧
    arm u.a u.x (rest m i) = T^[m] (arm s.a s.x i) ∧
    arm u.b u.y (rest m i) = T^[m] (arm s.b s.y i) := by
  induction m generalizing s i with
  | zero => simp [readBits,odds,rest]
  | succ m ih =>
    have aux (a x : ℕ) :
        arm (a+bit a x (i%2)) (T (arm a x (i%2))) (i/2) = T (arm a x i) := by
      rw [← arm_step, show 2*(i/2)+i%2 = i by omega]
    have bit_eq (a x : ℕ) : bit a x (i%2) = arm a x i%2 := by
      have h : arm a x i = arm a x (i%2) + 2*(3^a*(i/2)) := by
        unfold arm
        calc
          x + 3^a*i = x + 3^a*(2*(i/2)+i%2) := by rw [show 2*(i/2)+i%2 = i by omega]
          _ = _ := by ring
      unfold bit
      omega
    have u := ih (child s (i%2)) (i/2)
    simp only [child,aux] at u
    simp only [readBits,child,odds,rest,Function.iterate_succ_apply]
    exact ⟨u.1.trans (by rw [bit_eq,add_assoc]),u.2.1.trans (by rw [bit_eq,add_assoc]),u.2.2⟩

lemma read_reduces (m : ℕ) (s : Node) (i : ℕ) (h : s.a=s.b)
    (ho : odds m (arm s.a s.x i) = odds m (arm s.b s.y i))
    (hd : gap (T^[m] (arm s.a s.x i)) (T^[m] (arm s.b s.y i)) < gap s.x s.y) :
    let u := readBits m s i
    u.a = u.b ∧ gap u.x u.y < gap s.x s.y := by
  obtain ⟨a,b,x,y⟩ := read_spec m s i
  have e := a.trans ((congrArg₂ (·+·) h ho).trans b.symm)
  refine ⟨e,?_⟩
  rw [← x,← y,e] at hd
  unfold gap arm at hd
  unfold gap
  omega

lemma av_reachable (m : ℕ) (s : Node) (i : ℕ) {f : Node → ℝ} (h : ∀ y, 0 ≤ f y) :
    f (readBits m s i) ≤ 2^m * av m f s := by
  induction m generalizing s i with
  | zero => simp [readBits]
  | succ m ih =>
    rw [readBits,pow_succ,av_succ]
    have h₀ := av_nonneg h m (left s)
    have h₁ := av_nonneg h m (right s)
    have g := ih (child s (i%2)) (i/2)
    rcases show i%2=0 ∨ i%2=1 by omega with e|e
    · rw [e] at g ⊢
      change _ ≤ _ * av m f (left s) at g
      linarith [mul_nonneg (show (0:ℝ) ≤ 2^m by positivity) h₁]
    · rw [e] at g ⊢
      change _ ≤ _ * av m f (right s) at g
      linarith [mul_nonneg (show (0:ℝ) ≤ 2^m by positivity) h₀]

end
end Sync

/- At equal odd counts a gap can be strictly reduced in at most three bits. -/
namespace Sync
open Binary
noncomputable section

lemma prescribe (a x r : ℕ) (hr : r < 8) : ∃ i, arm a x i % 8 = r := by
  have eq : 3^a*3^a%8 = 1 := by
    rw [Nat.mul_mod]
    rcases parity_pow a with e|e <;> rw [e]
  refine ⟨3^a*(8+r-x%8),?_⟩
  unfold arm
  rw [← mul_assoc, Nat.add_mod,Nat.mul_mod (3^a*3^a),eq]
  omega

lemma half_even (n : ℕ) (h : n%2=0) : T n = n/2 := if_pos h
lemma half_odd (n : ℕ) (h : n%2=1) : T n = (3*n+1)/2 := if_neg (by omega)

lemma two_one (n : ℕ) (h : n%4 = 1) :
    odds 2 n = 1 ∧ 4*T^[2] n = 3*n+1 := by
  simp only [odds,Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [half_odd n (by omega),half_even _ (by omega)]
  omega

lemma two_two (n : ℕ) (h : n%4 = 2) :
    odds 2 n = 1 ∧ 4*T^[2] n = 3*n+2 := by
  simp only [odds,Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [half_even n (by omega),half_odd _ (by omega)]
  omega

lemma three_four (n : ℕ) (h : n%8 = 4) :
    odds 3 n = 1 ∧ 8*T^[3] n = 3*n+4 := by
  simp only [odds,Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [half_even n (by omega),half_even _ (by omega),half_odd _ (by omega)]
  omega

lemma three_five (n : ℕ) (h : n%8 = 5) :
    odds 3 n = 1 ∧ 8*T^[3] n = 3*n+1 := by
  simp only [odds,Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [half_odd n (by omega),half_even _ (by omega),half_even _ (by omega)]
  omega

def smaller (a x y : ℕ) : Prop :=
  ∃ m i, m ≤ 3 ∧ odds m (arm a x i) = odds m (arm a y i) ∧
    gap (T^[m] (arm a x i)) (T^[m] (arm a y i)) < gap x y

lemma reduce_lt (a x y : ℕ) (h : x < y) : smaller a x y := by
  have diff (i) : arm a y i = arm a x i + (y-x) := by unfold arm; omega
  by_cases one : y-x = 1
  · obtain ⟨i,hi⟩ := prescribe a x 4 (by decide)
    have g := diff i
    obtain ⟨p,u⟩ := three_four _ hi
    obtain ⟨q,v⟩ := three_five (arm a y i) (by omega)
    refine ⟨3,i,by decide,p.trans q.symm,?_⟩
    unfold gap; omega
  by_cases even : (y-x)%2=0
  · obtain ⟨i,hi⟩ := prescribe a x 0 (by decide)
    have g := diff i
    refine ⟨1,i,by decide,?_⟩
    simp only [odds, Function.iterate_one, gap]
    rw [half_even (arm a x i) (by omega),half_even (arm a y i) (by omega)]
    omega
  by_cases r : (y-x)%4=1
  · obtain ⟨i,hi⟩ := prescribe a x 1 (by decide)
    have g := diff i
    obtain ⟨p,u⟩ := two_one (arm a x i) (by omega)
    obtain ⟨q,v⟩ := two_two (arm a y i) (by omega)
    refine ⟨2,i,by decide,p.trans q.symm,?_⟩
    unfold gap; omega
  · obtain ⟨i,hi⟩ := prescribe a x 2 (by decide)
    have g := diff i
    obtain ⟨p,u⟩ := two_two (arm a x i) (by omega)
    obtain ⟨q,v⟩ := two_one (arm a y i) (by omega)
    refine ⟨2,i,by decide,p.trans q.symm,?_⟩
    unfold gap; omega

lemma shorten (s : Node) (e : s.a = s.b) (h : s.x ≠ s.y) :
    ∃ m i, m ≤ 3 ∧ (readBits m s i).a = (readBits m s i).b ∧
      gap (readBits m s i).x (readBits m s i).y < gap s.x s.y := by
  rcases lt_or_gt_of_ne h with a|a
  · obtain ⟨m,i,hm,g,v⟩ := reduce_lt s.a _ _ a
    refine ⟨m,i,hm,read_reduces m s i e ?_ ?_⟩ <;> rwa [← e]
  · obtain ⟨m,i,hm,g,v⟩ := reduce_lt s.a _ _ a
    refine ⟨m,i,hm,read_reduces m s i e ?_ ?_⟩
    · rw [← e]; exact g.symm
    · rw [← e]; unfold gap at v ⊢; omega

end
end Sync

/-
Absorption from bounded gaps
A shortened word has relative weight at least 1/8. Repeating this
implication at most D times yields an elementary uniform bound.
-/
namespace Sync
open Binary
noncomputable section

def closed (s : Node) := 1 - live s
lemma closed_nonneg (s : Node) : 0 ≤ closed s := sub_nonneg.mpr (live_le _)

lemma closed_mono (s : Node) : Monotone (fun m => av m closed s) := by
  intro m n h
  change av m (fun y => 1-live y) s ≤ av n (fun y => 1-live y) s
  rw [av_sub,av_sub,av_const,av_const]
  exact sub_le_sub_left (av_anti live_decreases s h) 1

lemma hit_probability (d : ℕ) (s : Node) (e : s.a=s.b) (hd : gap s.x s.y ≤ d) :
    1 ≤ 2^(3*d) * av (3*d) closed s := by
  induction d generalizing s with
  | zero =>
    have h : hit s := ⟨e, by unfold gap at hd; omega⟩
    simp [closed,(live_eq_zero _).mpr h]
  | succ d ih =>
    by_cases h : s.x=s.y
    · have r : av 0 closed s = 1 := by simp [closed,(live_eq_zero _).mpr (show hit s from ⟨e,h⟩)]
      have b : 1 ≤ av (3*(d+1)) closed s := r.symm.le.trans (closed_mono s (Nat.zero_le _))
      exact b.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
    obtain ⟨m,i,hm,ha,hg⟩ := shorten s e h
    have small := ih (readBits m s i) ha (by omega)
    have a := av_reachable m s i (f := av (3*d) closed) (av_nonneg closed_nonneg _)
    rw [av_comp] at a
    apply small.trans
    apply le_trans (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2^(3*d) by positivity))
    rw [← mul_assoc,← pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
      (closed_mono s (show m+3*d ≤ 3*(d+1) by omega)) (av_nonneg closed_nonneg _ _) (by positivity)

def compact (d : ℕ) (s : Node) : ℝ :=
  if level s=0 ∧ gap s.x s.y ≤ d then live s else 0

lemma compact_bound (n d : ℕ) (s : Node) :
    occ n (compact d) s ≤ 2^(3*d) * (3*d : ℕ) := by
  apply absorb n (3*d) (by positivity) live_nonneg live_le
  intro y
  have dec : av (3*d) live y ≤ live y := av_anti live_decreases y (Nat.zero_le _)
  unfold compact
  split
  · next h =>
      by_cases u : hit y
      · exact le_trans (live_eq_zero y |>.mpr u).le (mul_nonneg (by positivity) (sub_nonneg.mpr dec))
      have r := hit_probability d y ((level_zero _).mp h.1) h.2
      unfold closed at r
      rw [av_sub,av_const] at r
      rw [(live_eq_one _).mpr u]
      exact r
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr dec)

end
end Sync

/-
A square-root drift estimate for the two real residuals

A common real offset eliminates the large, coupled leading terms.
Multiplying by (99/100)^level localizes the estimate in the odd counts.
-/

namespace Sync
open Binary
noncomputable section

def res (a x : ℕ) (z : ℝ) := (x:ℝ) - 3^a*z
def size (a x : ℕ) (z : ℝ) := Real.sqrt |res a x z|
def R (s : Node) := size s.a s.x s.z + size s.b s.y s.z

def weight (j : ℕ) : ℝ := (99/100)^j
def mass (s : Node) := weight (level s) * live s
def energy (s : Node) := mass s * R s

lemma size_nonneg (a x z) : 0 ≤ size a x z := Real.sqrt_nonneg _
lemma R_nonneg (s) : 0 ≤ R s := add_nonneg (size_nonneg ..) (size_nonneg ..)
lemma weight_pos (j) : 0 < weight j := by unfold weight; positivity
lemma mass_nonneg (s) : 0 ≤ mass s := mul_nonneg (weight_pos _).le (live_nonneg _)
lemma energy_nonneg (s) : 0 ≤ energy s := mul_nonneg (mass_nonneg _) (R_nonneg _)

lemma res_step (a x i : ℕ) (z : ℝ) :
    2*res (a + bit a x i) (T (arm a x i)) ((z+i)/2) =
    3^bit a x i * res a x z + bit a x i := by
  have h : 2*(T (arm a x i) : ℝ) =
      3^bit a x i * (arm a x i : ℝ) + (bit a x i : ℝ) := by
    exact_mod_cast step_eq (arm a x i)
  unfold res arm at *
  push_cast at h ⊢
  rw [pow_add]
  linarith

lemma sqrt_even (x y : ℝ) (h : 2*y=x) :
    Real.sqrt |y| ≤ (71/100)*Real.sqrt |x| := by
  have hx := Real.sq_sqrt (abs_nonneg x)
  have hy := Real.sq_sqrt (abs_nonneg y)
  have m : 2*|y| = |x| := by rw [← h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [abs_nonneg x]

lemma sqrt_odd (x y : ℝ) (h : 2*y=3*x+1) :
    Real.sqrt |y| ≤ (123/100)*Real.sqrt |x| + 1 := by
  have hx := Real.sq_sqrt (abs_nonneg x)
  have hy := Real.sq_sqrt (abs_nonneg y)
  have m := abs_add_le (3*x) 1
  rw [← h,abs_mul,abs_mul,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<3)] at m
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [abs_nonneg x, Real.sqrt_nonneg |x|]

lemma size_drift (a x : ℕ) (z : ℝ) :
    size (a+bit a x 0) (T (arm a x 0)) ((z+(0:ℕ))/2) +
    size (a+bit a x 1) (T (arm a x 1)) ((z+(1:ℕ))/2) ≤
    (194/100)*size a x z + 1 := by
  have l := res_step a x 0 z
  have r := res_step a x 1 z
  have b : bit a x 0 = 0 ∧ bit a x 1 = 1 ∨ bit a x 0 = 1 ∧ bit a x 1 = 0 := by
    simp only [bit_zero,bit_one]; omega
  unfold size
  rcases b with ⟨e,f⟩|⟨e,f⟩
  · simp only [e,f,pow_one,pow_zero,one_mul,Nat.cast_zero,Nat.cast_one,add_zero] at l r ⊢
    linarith [sqrt_even _ _ l, sqrt_odd _ _ r]
  · simp only [e,f,pow_one,pow_zero,one_mul,Nat.cast_zero,Nat.cast_one,add_zero] at l r ⊢
    linarith [sqrt_even _ _ r, sqrt_odd _ _ l]

lemma R_drift (s : Node) : av 1 R s ≤ (97/100)*R s + 1 := by
  rw [av_one]
  simp only [show left s = child s 0 from rfl,show right s = child s 1 from rfl,R,child]
  linarith [size_drift s.a s.x s.z,size_drift s.b s.y s.z]

lemma weight_step (s : Node) (i : ℕ) :
    99*weight (level (child s i)) ≤ 100*weight (level s) := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)
    (level_child s i).1
  rw [pow_succ] at h
  unfold weight
  linarith

lemma energy_step (s : Node) (i : ℕ) :
    99*energy (child s i) ≤ 100*mass s * R (child s i) := by
  have e : live (child s i) ≤ live s := by
    by_cases h : hit s
    · rw [(live_eq_zero _).mpr (hit_child h i),(live_eq_zero _).mpr h]
    rw [(live_eq_one _).mpr h]
    exact live_le _
  unfold energy mass
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (weight_step s i) e (live_nonneg _) (mul_nonneg (by norm_num) (weight_pos _).le))
    (R_nonneg _)

lemma energy_drift (s : Node) :
    99 * (av 1 energy s - energy s) ≤ 100 * mass s - 2 * energy s := by
  have h := mul_le_mul_of_nonneg_left (R_drift s) (mass_nonneg s)
  rw [av_one] at h ⊢
  have a : 99*energy (left s) ≤ 100*mass s * R (left s) := energy_step s 0
  have b : 99*energy (right s) ≤ 100*mass s * R (right s) := energy_step s 1
  rw [show energy s = mass s * R s from rfl]
  linarith

lemma energy_sum (n : ℕ) (s : Node) :
    2 * occ n energy s ≤ 99 * energy s + 100 * occ n mass s := by
  have h := occ_le energy_drift n s
  rw [occ_mul,occ_drift,occ_sub,occ_mul,occ_mul] at h
  linarith [av_nonneg energy_nonneg n s]

end
end Sync

/- Occupation estimates summed over positive levels. -/
namespace Sync
open Binary Finset
noncomputable section

lemma av_eq_of_local (n : ℕ) (s : Node) {f g : Node → ℝ}
    (h : ∀ y, level y ≤ level s + n → f y = g y) : av n f s = av n g s := by
  induction n generalizing s with
  | zero => exact h s (by omega)
  | succ n ih =>
    have step (i : ℕ) : av n f (child s i) = av n g (child s i) := by
      apply ih
      exact fun y hy => h y (by have := (level_child s i).2; omega)
    exact congrArg (fun x : ℝ => x/2) (congrArg₂ (·+·) (step 0) (step 1))

lemma occ_fsum (n m : ℕ) (f : ℕ → Node → ℝ) (s : Node) :
    occ n (fun y => ∑ i ∈ range m, f i y) s = ∑ i ∈ range m, occ n (f i) s := by
  induction m with
  | zero => simp [occ]
  | succ m ih =>
    simp only [sum_range_succ, occ_add, ih]

lemma finite_mass (n : ℕ) (s : Node) :
    occ n mass s = occ n (atLevel 0) s +
      ∑ i ∈ range (level s + n), weight (i+1) * occ n (atLevel (i+1)) s := by
  let m := level s + n
  let F := fun (i : ℕ) (y : Node) => weight (i+1)*atLevel (i+1) y
  have e : occ n mass s = occ n (fun y => atLevel 0 y + ∑ i ∈ range m, F i y) s := by
    unfold occ
    apply sum_congr rfl
    intro j hj
    apply av_eq_of_local j s
    intro y hy
    have lim : level y ≤ m := by unfold m; have := mem_range.mp hj; omega
    change mass y = atLevel 0 y + ∑ i ∈ range m, F i y
    cases lev : level y with
    | zero => simp [mass,F,atLevel,lev,weight]
    | succ k =>
      rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
      · simp [mass,F,atLevel,lev]
      · intro b _ hb
        simp [F,atLevel,lev,Ne.symm hb]
  rw [e,occ_add,occ_fsum]
  simp only [m,F,occ_mul]

lemma weight_total (m : ℕ) :
    (∑ j ∈ range m, weight (j+1)*(4*((j:ℝ)+1))) + weight m * (39600+396*m) = 39600 := by
  induction m with
  | zero => norm_num [weight]
  | succ m ih =>
    rw [sum_range_succ,show weight (m+1) = weight m * (99/100) from pow_succ _ _,Nat.cast_succ]
    linarith

lemma W_upper (m : ℕ) :
    (∑ i ∈ range m, weight (i+1)*(window (i+1) : ℝ)) ≤ 39600 := by
  have b : (∑ i ∈ range m, weight (i+1)*(window (i+1) : ℝ)) ≤
      ∑ i ∈ range m, weight (i+1)*(4*((i:ℝ)+1)) := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast window_le i) (weight_pos _).le
  have h := weight_total m
  have z := mul_nonneg (weight_pos m).le (by positivity : (0:ℝ) ≤ 39600+396*m)
  linarith

theorem mass_sum (n : ℕ) (s : Node) :
    occ n mass s ≤ occ n (atLevel 0) s + 39600 * (1 + 4 * av n height s) := by
  rw [finite_mass]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_right (W_upper (level s+n))
    (by have := av_nonneg height_nonneg n s; linarith : 0 ≤ 1 + 4 * av n height s))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (visits s n (i+1) (by omega)) (weight_pos _).le

lemma small_levels (n r : ℕ) (s : Node) :
    (∑ i ∈ range r, occ n (atLevel (i+1)) s) ≤ 4*r * (1 + 4*av n height s) := by
  have h : (∑ i ∈ range r, (window (i+1):ℝ)) ≤ 4*r := by exact_mod_cast window_sum r
  apply le_trans _ (mul_le_mul_of_nonneg_right h
    (by have := av_nonneg height_nonneg n s; linarith : 0 ≤ 1 + 4 * av n height s))
  rw [sum_mul]
  exact sum_le_sum (fun i _ => visits s n _ (Nat.succ_pos i))

lemma split_levels (r : ℕ) (s : Node) :
    r * live s ≤ height s + r * (atLevel 0 s + ∑ i ∈ range r, atLevel (i+1) s) := by
  have p := sum_nonneg (s := range r) (fun i _ => at_nonneg (i+1) s)
  have h := height_nonneg s
  by_cases hi : r ≤ level s
  · have a : (r:ℝ) ≤ height s := Nat.cast_le.mpr hi
    have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (add_nonneg (at_nonneg 0 s) p)
    linarith [mul_le_mul_of_nonneg_left (live_le s) (Nat.cast_nonneg (α := ℝ) r)]
  have e : live s ≤ atLevel 0 s + ∑ i ∈ range r, atLevel (i+1) s := by
    cases t : level s with
    | zero => rw [atLevel,if_pos t]; linarith
    | succ j =>
      have u := single_le_sum (f := fun i => atLevel (i+1) s)
        (fun i _ => at_nonneg _ _) (mem_range.mpr (show j<r by omega))
      rw [show atLevel (j+1) s = live s from if_pos t] at u
      linarith [at_nonneg 0 s]
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) r)]

lemma height_sum (n : ℕ) (s : Node) : occ n height s ≤ n * av n height s := by
  calc
    _ ≤ ∑ _i ∈ range n, av n height s := by
      apply sum_le_sum
      intro i hi
      rw [height_eq,height_eq]
      exact add_le_add_right (occ_mono (up_nonneg 0) s (mem_range.mp hi).le) _
    _ = _ := by simp

lemma total_visits (n r : ℕ) (s : Node) :
    r * occ n live s ≤ n * av n height s +
      r * (occ n (atLevel 0) s + 4*r * (1 + 4*av n height s)) := by
  have h := occ_le (split_levels r) n s
  rw [occ_mul,occ_add,occ_mul,occ_add,occ_fsum] at h
  apply h.trans
  apply add_le_add (height_sum n s)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (small_levels n r s) _) (by positivity)

end
end Sync

/- Finitely many expected visits to level zero before absorption. -/
namespace Sync
open Binary
noncomputable section

lemma gap_le_sq (s : Node) (e : level s = 0) : (gap s.x s.y : ℝ) ≤ R s^2 := by
  have a := (level_zero _).mp e
  have h : (gap s.x s.y : ℝ) = |(s.x:ℝ)-s.y| := by
    unfold gap
    rcases le_total s.x s.y with u|u
    · rw [Nat.sub_eq_zero_of_le u,zero_add,Nat.cast_sub u,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast u))]; ring
    · rw [Nat.sub_eq_zero_of_le u,add_zero,Nat.cast_sub u,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast u))]
  have add : (s.x:ℝ)-s.y = res s.a s.x s.z + (-res s.b s.y s.z) := by
    unfold res; rw [a]; ring
  rw [h,add]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  have p : size s.a s.x s.z ^ 2 = |res s.a s.x s.z| := Real.sq_sqrt (abs_nonneg _)
  have q : size s.b s.y s.z ^ 2 = |res s.b s.y s.z| := Real.sq_sqrt (abs_nonneg _)
  unfold R
  nlinarith [mul_nonneg (size_nonneg s.a s.x s.z) (size_nonneg s.b s.y s.z)]

lemma zero_charge (d : ℕ) (hd : 100000000000000 ≤ d) (s : Node) :
    10000000 * atLevel 0 s ≤ 10000000 * compact d s + energy s := by
  by_cases h : level s = 0
  · by_cases e : gap s.x s.y ≤ d
    · rw [atLevel,compact,if_pos h,if_pos ⟨h,e⟩]
      exact le_add_of_nonneg_right (energy_nonneg _)
    have l : (100000000000000:ℝ) ≤ (gap s.x s.y : ℝ) := by
      exact_mod_cast hd.trans (le_of_not_ge e)
    have large : 10000000 ≤ R s := by
      nlinarith [l.trans (gap_le_sq s h), R_nonneg s]
    rw [atLevel,if_pos h,compact,if_neg (fun u => e u.2)]
    have p := mul_le_mul_of_nonneg_right large (live_nonneg s)
    simp only [energy,mass,h,weight,pow_zero,one_mul,mul_zero,zero_add]
    linarith
  · rw [atLevel,if_neg h,compact,if_neg (fun u => h u.1)]
    linarith [energy_nonneg s]

theorem zero_bound (n d : ℕ) (hd : 100000000000000 ≤ d) (s : Node) :
    occ n (atLevel 0) s ≤ 1 + 5 * occ n (compact d) s + 4 * height s + energy s := by
  have h := occ_le (zero_charge d hd) n s
  rw [occ_mul,occ_add,occ_mul] at h
  have pos : 0 ≤ occ n (compact d) s := by
    apply occ_nonneg
    intro x
    unfold compact
    split
    · exact live_nonneg x
    · exact le_rfl
  linarith [energy_sum n s,mass_sum n s,height_bound n s,
    height_nonneg s, energy_nonneg s]

end
end Sync

/-
Sharp order of the chance of failure to merge, on square time horizons

A finite occupation proof of the square-root order for a fixed odd shift.
For the general result see Petojević and Tamura, arXiv:2611.39424,
Section 13.7. The lower bound is for the finite merging test only.
-/
namespace Sync
open Binary Finset
noncomputable section

lemma time_bound (n : ℕ) (s : Node) :
    (n:ℝ) * av n live s ≤ occ n live s := by
  calc
    _ = ∑ _i ∈ range n, av n live s := by simp
    _ ≤ _ := sum_le_sum (fun i h => av_anti live_decreases s (mem_range.mp h).le)

lemma square_time (s : Node) (C : ℝ) (hc : 1 ≤ C)
    (h : ∀ n, occ n (atLevel 0) s ≤ C ∧ av n height s ≤ C)
    (r : ℕ) (hr : 0 < r) :
    occ (r*r) live s ≤ (22*C) * r := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have t := total_visits (r*r) r s
  rw [Nat.cast_mul] at t
  obtain ⟨p,q⟩ := h (r*r)
  have u : (r:ℝ)*r*av (r*r) height s ≤ (r:ℝ)*r*C :=
    mul_le_mul_of_nonneg_left q (by positivity)
  have v : r * (occ (r*r) (atLevel 0) s + 4*r * (1 + 4*av (r*r) height s)) ≤
      (r:ℝ) * (r*C + 4*r * (C + 4*C)) := by
    apply mul_le_mul_of_nonneg_left _ rp.le
    exact add_le_add (p.trans (le_mul_of_one_le_left (by linarith) r1))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  apply le_of_mul_le_mul_left _ rp
  linarith

end
end Sync

/- Exact finite discrepancy counts for two ordinary integer starts. -/
namespace Sync
open Binary Finset
noncomputable section

def merged (m x y : ℕ) : Prop := odds m x = odds m y ∧ T^[m] x = T^[m] y
instance (m x y) : Decidable (merged m x y) := by unfold merged; infer_instance

def fail (m x y : ℕ) : ℝ := if merged m x y then 0 else 1

lemma read_hit (s : Node) (h : s.a=s.b) (m i : ℕ) :
    hit (readBits m s i) ↔ merged m (arm s.a s.x i) (arm s.b s.y i) := by
  obtain ⟨a,b,x,y⟩ := read_spec m s i
  unfold hit merged
  rw [← x,← y]
  have eq : (readBits m s i).a = (readBits m s i).b ↔
      odds m (arm s.a s.x i) = odds m (arm s.b s.y i) := by omega
  constructor
  · rintro ⟨e,f⟩
    exact ⟨eq.mp e,by rw [e,f]⟩
  · rintro ⟨e,f⟩
    have u := eq.mpr e
    rw [u] at f
    unfold arm at f
    exact ⟨u,by omega⟩

lemma sum_pairs (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (2*k), g i =
    (∑ i ∈ range k, g (2*i)) + ∑ i ∈ range k, g (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ,ih,sum_range_succ,sum_range_succ]
    ring

lemma bits_average (m l : ℕ) (s : Node) (f : Node → ℝ) :
    (∑ i ∈ range (2^m), f (readBits m s (l+i))) = 2^m * av m f s := by
  induction m generalizing s l with
  | zero => simp [readBits]
  | succ m ih =>
    rw [pow_succ' 2 m, sum_pairs, av_succ,pow_succ]
    by_cases h : l%2=0
    · have e (i : ℕ) : readBits (m+1) s (l+2*i) =
          readBits m (left s) (l/2+i) := by
        rw [readBits, show (l+2*i)%2=0 by omega, show (l+2*i)/2=l/2+i by omega]
        rfl
      have o (i : ℕ) : readBits (m+1) s (l+(2*i+1)) =
          readBits m (right s) (l/2+i) := by
        rw [readBits,show (l+(2*i+1))%2=1 by omega,show (l+(2*i+1))/2=l/2+i by omega]
        rfl
      simp only [e,o]
      rw [ih,ih]
      ring
    · have e (i : ℕ) : readBits (m+1) s (l+2*i) =
          readBits m (right s) (l/2+i) := by
        rw [readBits,show (l+2*i)%2=1 by omega,show (l+2*i)/2=l/2+i by omega]
        rfl
      have o (i : ℕ) : readBits (m+1) s (l+(2*i+1)) =
          readBits m (left s) (l/2+1+i) := by
        rw [readBits,show (l+(2*i+1))%2=0 by omega,show (l+(2*i+1))/2=l/2+1+i by omega]
        rfl
      simp only [e,o]
      rw [ih,ih]
      ring

end
end Sync

/- Uniformity in the initial offset. First average the residual for a
number of steps proportional to the logarithm of the offset, then use
the occupation bound from an arbitrary state. -/
namespace Sync
open Binary
noncomputable section

lemma energy_le_R (s : Node) : energy s ≤ R s := by
  have u : weight (level s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have v : mass s ≤ 1 := (mul_le_of_le_one_right (weight_pos _).le (live_le s)).trans u
  exact mul_le_of_le_one_left (R_nonneg s) v

lemma uniform_budget :
    ∃ D : ℝ, 1≤D ∧ ∀ s : Node, ∀ r : ℕ, 0<r →
      r*av (r*r) live s ≤ D + 110*height s + 22*R s := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, 100000000000000 ≤ d := ⟨_,le_rfl⟩
  let K : ℝ := 2^(3*d)*(3*d:ℕ)
  have hk : 0≤K := by unfold K; positivity
  refine ⟨22+110*K,by linarith,?_⟩
  intro s r hr
  let C := 1+5*K+5*height s+R s
  have pc : 1≤C := by unfold C; linarith [height_nonneg s,R_nonneg s]
  have u (n : ℕ) : occ n (atLevel 0) s ≤ C ∧ av n height s ≤ C := by
    have b : occ n (compact d) s ≤ K := compact_bound n d s
    unfold C
    constructor <;> linarith [zero_bound n d hd s,height_nonneg s,height_bound n s,energy_le_R s]
  have e := (time_bound (r*r) s).trans (square_time s C pc u r hr)
  rw [Nat.cast_mul] at e
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hr : (0:ℝ)<r)
  unfold C at e
  linarith

end
end Sync

/- A finite family of affine arms, with multiplicities discarded.
The cost of a family contracts except for a term linear in its clock range. -/
namespace Block
open Binary Sync Finset
noncomputable section

abbrev Point := ℕ × ℕ

def advance (i : ℕ) (p : Point) : Point :=
  (p.1 + bit p.1 p.2 i, T (arm p.1 p.2 i))

def cost (z : ℝ) (p : Point) := size p.1 p.2 z

structure Family where
  pts : Finset Point
  z : ℝ
  nz : 0 ≤ z
  top : ℕ
  capped : ∀ p ∈ pts, p.1 ≤ top

def nextF (s : Family) (i : ℕ) : Family where
  pts := s.pts.image (advance i)
  z := (s.z+i)/2
  nz := by have := s.nz; positivity
  top := s.top+1
  capped := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have h := s.capped q hq
    change q.1 + arm q.1 q.2 i % 2 ≤ _
    omega

instance : SMul (Fin 2) Family := ⟨fun i s => nextF s i.val⟩

def idx (s : Family) : ℝ := (s.top:ℝ)+1
def total (s : Family) : ℝ := ∑ p ∈ s.pts, cost s.z p
def anchor (s : Family) (a : ℕ) : Point := (a,⌊3^a*s.z⌋₊)
def closeSet (s : Family) := s.pts.filter fun p => cost s.z p ≤ 100

lemma cost_pos (z p) : 0≤cost z p := size_nonneg ..
lemma total_pos (s : Family) : 0≤total s := sum_nonneg (fun _ _ => cost_pos ..)
lemma idx_one (s : Family) : 1 ≤ idx s := le_add_of_nonneg_left (Nat.cast_nonneg _)

lemma anchor_cost (s : Family) (a : ℕ) : cost s.z (anchor s a) ≤ 1 := by
  have hz := s.nz
  have l := Nat.floor_le (show (0:ℝ) ≤ 3^a*s.z by positivity)
  have u := Nat.lt_floor_add_one (3^a*s.z)
  apply le_of_sq_le_sq _ (by norm_num)
  change Real.sqrt |(↑⌊3^a*s.z⌋₊ : ℝ)-3^a*s.z| ^ 2 ≤ _
  rw [Real.sq_sqrt (abs_nonneg _),abs_le]
  constructor <;> linarith

lemma close_range (s : Family) (p : Point) (hp : p ∈ closeSet s) :
    (anchor s p.1).2 ≤ p.2 + 10000 ∧ p.2 ≤ (anchor s p.1).2 + 10000 := by
  have h : cost s.z p ≤ 100 := (mem_filter.mp hp).2
  have a := pow_le_pow_left₀ (cost_pos _ _) h 2
  rw [cost,size,Real.sq_sqrt (abs_nonneg _),res,abs_le] at a
  have hz := s.nz
  have l := Nat.floor_le (show (0:ℝ) ≤ 3^p.1*s.z by positivity)
  have u := Nat.lt_floor_add_one (3^p.1*s.z)
  change ⌊3^p.1*s.z⌋₊ ≤ p.2 + 10000 ∧ p.2 ≤ ⌊3^p.1*s.z⌋₊ + 10000
  constructor
  · exact_mod_cast (show (↑⌊3^p.1*s.z⌋₊:ℝ) ≤ p.2+10000 by linarith)
  · have v : p.2 < ⌊3^p.1*s.z⌋₊+10001 := by
      exact_mod_cast (show (p.2:ℝ) < ↑⌊3^p.1*s.z⌋₊+10001 by linarith)
    omega

lemma strip (s : Family) : (closeSet s).card ≤ (s.top+1)*20001 := by
  let code (p : Point) := (p.1,p.2+10000-(anchor s p.1).2)
  have sub : (closeSet s).image code ⊆ range (s.top+1) ×ˢ range 20001 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have a := s.capped p (mem_filter.mp hp).1
    have b := close_range s p hp
    unfold code
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩
  have inj : Set.InjOn code (closeSet s) := by
    intro p hp q hq e
    have a := congrArg Prod.fst e
    change p.1=q.1 at a
    have b : p.2+10000-(anchor s p.1).2=q.2+10000-(anchor s q.1).2 := congrArg Prod.snd e
    have c := close_range s p hp
    have d := close_range s q hq
    rw [a] at b c
    exact Prod.ext a (by omega)
  have z := card_le_card sub
  rwa [card_image_of_injOn inj,card_product,card_range,card_range] at z

theorem count_cost (s : Family) :
    (s.pts.card:ℝ) ≤ 20001*idx s + total s/100 := by
  have a : ((closeSet s).card:ℝ) ≤ 20001*idx s := by
    rw [idx,mul_comm]
    exact_mod_cast strip s
  let P := fun p => cost s.z p ≤ 100
  have b : 100*((s.pts.filter fun p => ¬P p).card:ℝ) ≤ total s := by
    have c := sum_le_sum (s:=s.pts.filter fun p => ¬P p)
      (f:=fun _ => (100:ℝ)) (g:=cost s.z) fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le
    rw [sum_const,nsmul_eq_mul,mul_comm] at c
    exact c.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => cost_pos ..))
  have e : ((closeSet s).card:ℝ) + (s.pts.filter fun p => ¬P p).card = s.pts.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=s.pts) P
  linarith

lemma no_dup (s : Family) (i : ℕ) :
    total (nextF s i) ≤ ∑ p ∈ s.pts, cost ((s.z+i)/2) (advance i p) :=
  sum_image_le_of_nonneg (fun _ _ => cost_pos ..)

theorem family_step (s : Family) :
    av 1 total s ≤ 98/100*total s + 11000*idx s := by
  have a := add_le_add (no_dup s 0) (no_dup s 1)
  rw [←sum_add_distrib] at a
  have b := sum_le_sum (s:=s.pts) (fun p _ => size_drift p.1 p.2 s.z)
  conv_rhs at b => rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  change (total (nextF s 0)+total (nextF s 1))/2 ≤ _
  have d : total (nextF s 0)+total (nextF s 1) ≤
      194/100*total s + s.pts.card := a.trans b
  linarith [count_cost s,total_pos s,idx_one s]

lemma idx_time (s : Family) (m : ℕ) : av m idx s = idx s + m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [av_succ,ih,ih]
    change (idx (nextF s 0)+m + (idx (nextF s 1)+m))/2=_
    simp only [idx,nextF,Nat.cast_succ]
    ring

theorem family_cooling (s : Family) (m : ℕ) :
    av m total s ≤ (98/100)^m*total s + 550000*(idx s + m) := by
  induction m with
  | zero => simp only [av_zero,pow_zero,one_mul,Nat.cast_zero,add_zero]; linarith [idx_one s]
  | succ m ih =>
    have e := av_le (fun t => family_step t) m s
    rw [av_comp,av_add,av_mul,av_mul,idx_time] at e
    rw [pow_succ,Nat.cast_succ]
    linarith

end
end Block

/- Reading the same high bits in every arm. Endpoints are compared
as pairs, since different numbers of odd steps use different clocks. -/
namespace Block
open Binary Sync Finset
noncomputable section

def readF : ℕ → Family → ℕ → Family
  | 0,s,_ => s
  | m+1,s,i => readF m (nextF s (i%2)) (i/2)

def readP : ℕ → Point → ℕ → Point
  | 0,p,_ => p
  | m+1,p,i => readP m (advance (i%2) p) (i/2)

def paired (z : ℝ) (p q : Point) : Node := ⟨p.1,q.1,p.2,q.2,z⟩

lemma image_read (m i : ℕ) (s : Family) :
    (readF m s i).pts = s.pts.image (fun p => readP m p i) := by
  induction m generalizing s i with
  | zero => simp [readF,readP]
  | succ m ih =>
    rw [readF,ih]
    simp only [nextF,image_image,Function.comp_def,readP]

lemma equal_read (m i : ℕ) (z : ℝ) (p q : Point) :
    hit (readBits m (paired z p q) i) ↔ readP m p i = readP m q i := by
  induction m generalizing i z p q with
  | zero => simp [readBits,hit,paired,readP,Prod.ext_iff]
  | succ m ih =>
    rw [readBits,readP,readP]
    exact ih (i/2) ((z+↑(i%2))/2) (advance (i%2) p) (advance (i%2) q)

def loose (s : Family) : ℝ := if s.pts.card≤1 then 0 else 1

lemma loose_pos (s : Family) : 0 ≤ loose s := by unfold loose; split <;> simp

lemma loose_next (s : Family) (i : ℕ) : loose (nextF s i) ≤ loose s := by
  have e : (nextF s i).pts.card ≤ s.pts.card := card_image_le
  by_cases a : s.pts.card≤1
  · simp [loose,a,e.trans a]
  · rw [loose,loose,if_neg a]
    split <;> norm_num

lemma loose_decreases (s : Family) : av 1 loose s ≤ loose s := by
  change (loose (nextF s 0)+loose (nextF s 1))/2 ≤ loose s
  linarith [loose_next s 0,loose_next s 1]

lemma average_F (m l : ℕ) (s : Family) (f : Family → ℝ) :
    (∑ i ∈ range (2^m), f (readF m s (l+i))) = 2^m*av m f s := by
  induction m generalizing s l with
  | zero => simp [readF]
  | succ m ih =>
    rw [pow_succ' 2 m,sum_pairs,av_succ,pow_succ]
    by_cases h : l%2=0
    · have e (i : ℕ) : readF (m+1) s (l+2*i) =
          readF m (left s) (l/2+i) := by
        rw [readF,show (l+2*i)%2=0 by omega,show (l+2*i)/2=l/2+i by omega]; rfl
      have o (i : ℕ) : readF (m+1) s (l+(2*i+1)) =
          readF m (right s) (l/2+i) := by
        rw [readF,show (l+(2*i+1))%2=1 by omega,show (l+(2*i+1))/2=l/2+i by omega]; rfl
      simp only [e,o]
      rw [ih,ih]; ring
    · have e (i : ℕ) : readF (m+1) s (l+2*i) =
          readF m (right s) (l/2+i) := by
        rw [readF,show (l+2*i)%2=1 by omega,show (l+2*i)/2=l/2+i by omega]; rfl
      have o (i : ℕ) : readF (m+1) s (l+(2*i+1)) =
          readF m (left s) (l/2+1+i) := by
        rw [readF,show (l+(2*i+1))%2=0 by omega,show (l+(2*i+1))/2=l/2+1+i by omega]; rfl
      simp only [e,o]
      rw [ih,ih]; ring

end
end Block

/- A star in each clock class, joined by consecutive virtual anchors.
The cost of the intervening edges grows linearly in the number of clocks. -/
namespace Block
open Binary Sync Finset
noncomputable section

def link (s : Family) (p : Point) := paired s.z p (anchor s p.1)
def rung (s : Family) (a : ℕ) := paired s.z (anchor s a) (anchor s (a+1))

lemma fee_pos {α : Type} (u : Finset α) (f : α → Node) :
    0 ≤ ∑ a ∈ u, live (f a) := sum_nonneg fun _ _ => live_nonneg _

lemma fee_one {α : Type} (u : Finset α) (f : α → Node)
    (h : ¬∀ a ∈ u, hit (f a)) : 1 ≤ ∑ a ∈ u, live (f a) := by
  push Not at h
  obtain ⟨p,hp,e⟩ := h
  exact ((live_eq_one _).mpr e).symm.le.trans
    (single_le_sum (f:=fun a => live (f a)) (fun a _ => live_nonneg _) hp)

theorem chain_bound (s : Family) (m i : ℕ) :
    loose (readF m s i) ≤
      (∑ p ∈ s.pts, live (readBits m (link s p) i)) +
      ∑ a ∈ range s.top, live (readBits m (rung s a) i) := by
  let f := fun p => readBits m (link s p) i
  let g := fun a => readBits m (rung s a) i
  have h : loose (readF m s i) ≤ 1 := by unfold loose; split <;> norm_num
  by_cases l : ∀ p ∈ s.pts, hit (f p)
  · by_cases r : ∀ a ∈ range s.top, hit (g a)
    · have col (a : ℕ) (ha : a ≤ s.top) :
          readP m (anchor s a) i = readP m (anchor s 0) i := by
        induction a with
        | zero => rfl
        | succ a ih =>
          exact ((equal_read m i s.z (anchor s a) (anchor s (a+1))).mp
            (r a (mem_range.mpr ha))).symm.trans (ih (by omega))
      have sub : (readF m s i).pts ⊆ {readP m (anchor s 0) i} := by
        rw [image_read]
        intro x hx
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
        exact mem_singleton.mpr (((equal_read m i s.z p (anchor s p.1)).mp
          (l p hp)).trans (col p.1 (s.capped p hp)))
      have small := card_le_card sub
      rw [card_singleton] at small
      rw [loose,if_pos small]
      exact add_nonneg (fee_pos _ f) (fee_pos _ g)
    · exact h.trans (le_add_of_nonneg_of_le (fee_pos _ f) (fee_one _ g r))
  · exact h.trans (le_add_of_le_of_nonneg (fee_one _ f l) (fee_pos _ g))

lemma fee_average {α : Type} (u : Finset α) (f : α → Node) (m : ℕ) :
    (∑ i ∈ range (2^m), ∑ p ∈ u, live (readBits m (f p) i)) =
      2^m * ∑ p ∈ u, av m live (f p) := by
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun p _ => by simpa using bits_average m 0 (f p) live

theorem chain_average (s : Family) (m : ℕ) :
    av m loose s ≤ (∑ p ∈ s.pts, av m live (link s p)) +
      ∑ a ∈ range s.top, av m live (rung s a) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^m)
  rw [← average_F m 0,mul_add,←fee_average,←fee_average,←sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [zero_add]; exact chain_bound s m i

end
end Block

/- Turn the pair-occupation bound into a bound for the family. -/
namespace Block
open Binary Sync Finset
noncomputable section

lemma link_size (s : Family) (p : Point) : R (link s p) ≤ cost s.z p + 1 :=
  add_le_add le_rfl (anchor_cost s p.1)

lemma rung_size (s : Family) (a : ℕ) : R (rung s a) ≤ 2 :=
  (add_le_add (anchor_cost s a) (anchor_cost s (a+1))).trans (by norm_num)

lemma link_level (s : Family) (p : Point) : height (link s p) = 0 := by
  simp [height,level,link,paired,anchor,gap]

lemma rung_level (s : Family) (a : ℕ) : height (rung s a) = 1 := by
  simp [height,level,rung,paired,anchor,gap]

theorem family_budget :
    ∃ C : ℝ, 1≤C ∧ ∀ (s : Family) (r : ℕ), 0<r →
      (r:ℝ)*av (r*r) loose s ≤ C*(idx s + total s) := by
  obtain ⟨D,hD,u⟩ := uniform_budget
  refine ⟨50000*(D+200),by linarith,?_⟩
  intro s r hr
  have a (p : Point) : (r:ℝ)*av (r*r) live (link s p) ≤ D+200 + 22*cost s.z p := by
    have z := u (link s p) r hr
    rw [link_level] at z
    linarith [link_size s p]
  have b (j : ℕ) : (r:ℝ)*av (r*r) live (rung s j) ≤ D+200 := by
    have z := u (rung s j) r hr
    rw [rung_level] at z
    linarith [rung_size s j]
  have A := sum_le_sum (s:=s.pts) fun p _ => a p
  have B := sum_le_sum (s:=range s.top) fun j _ => b j
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at A
  rw [←mul_sum,sum_const,nsmul_eq_mul,card_range] at B
  apply (mul_le_mul_of_nonneg_left (chain_average s (r*r)) (Nat.cast_nonneg r)).trans
  rw [mul_add]
  apply (add_le_add A B).trans
  change (s.pts.card:ℝ)*(D+200)+22*total s + s.top*(D+200) ≤ _
  have h : (s.top:ℝ) ≤ idx s := by unfold idx; linarith
  have v := mul_le_mul_of_nonneg_right (count_cost s) (show 0≤D+200 by linarith)
  nlinarith only [v,mul_le_mul_of_nonneg_right h (show 0≤D+200 by linarith),
    total_pos s,mul_le_mul_of_nonneg_right hD (total_pos s),
    mul_nonneg (show 0≤D+200 by linarith) (show 0 ≤ idx s by linarith [idx_one s])]

def initial (d : ℕ) : Family where
  pts := (range d).image (fun x => (0,x))
  z := 0
  nz := le_rfl
  top := 0
  capped := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact le_rfl

lemma start_cost (d : ℕ) : total (initial d) ≤ (d:ℝ)^2 := by
  have a : total (initial d) ≤ ∑ i ∈ range d, cost 0 (0,i) :=
    sum_image_le_of_nonneg (fun _ _ => cost_pos ..)
  apply a.trans
  calc
    _ ≤ ∑ _i ∈ range d, (d:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have h : (i:ℝ)+1≤d := by exact_mod_cast mem_range.mp hi
      simp only [cost,size,res,mul_zero,sub_zero,Nat.abs_cast]
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg ((d:ℝ)-1)]
    _ = _ := by simp [sq]

lemma stage_cost {d k : ℕ} (hd : d ≤ 2^k) :
    av (100*k) total (initial d) ≤ 1 + 550000*(1+100*(k:ℝ)) := by
  have a : (98/100:ℝ)^(100*k)*(d:ℝ)^2 ≤ 1 := by
    have b : (d:ℝ) ≤ 2^k := by exact_mod_cast hd
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2)
      (show (0:ℝ) ≤ (98/100)^(100*k) by positivity)).trans
    rw [pow_mul,←pow_mul (2:ℝ),mul_comm k 2,pow_mul (2:ℝ),←mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  apply (family_cooling (initial d) (100*k)).trans
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (start_cost d) (by positivity)).trans a
  · simp [idx,initial]

theorem family_bound :
    ∃ C : ℝ, 1≤C ∧ ∀ d k r m : ℕ, d≤2^k → 0<r → 100*k+r*r ≤ m →
      (r:ℝ)*av m loose (initial d) ≤ C*(k+1) := by
  obtain ⟨C,hC,h⟩ := family_budget
  refine ⟨C*56000000,by linarith,?_⟩
  intro d k r m hd hr hm
  have u := av_le (fun s => h s r hr) (100*k) (initial d)
  rw [av_mul,av_comp,av_mul,av_add,idx_time] at u
  have z : idx (initial d) = 1 := by simp [idx,initial]
  rw [z,Nat.cast_mul,Nat.cast_ofNat] at u
  apply (mul_le_mul_of_nonneg_left (av_anti loose_decreases (initial d) hm)
    (Nat.cast_nonneg r)).trans
  apply u.trans
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by linarith [stage_cost hd,show 0≤(k:ℝ) by positivity])
    (by linarith)

end
end Block

/- A logarithmic block size parameter suffices for the ordinary dyadic
windows. We choose the square-time budget depending on the accuracy. -/
namespace Block
open Binary Sync Finset
noncomputable section

lemma cube_le {n : ℕ} (hn : 10≤n) : n^3 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    have u : (n+1)^3 ≤ n^3*2 := by
      nlinarith [Nat.mul_le_mul_right (n^2) hn,Nat.mul_le_mul_right n hn]
    exact u.trans (Nat.mul_le_mul_right 2 ih)

lemma budget_ok {n A : ℕ} (hn : 10≤n) (ha : 4*(101+A^2)≤n) :
    100*(n+2)+(A*(n+3))*(A*(n+3))+1 ≤ 2^n := by
  apply le_trans _ (cube_le hn)
  have a : n+2≤4*n^2 := by nlinarith
  have b : (n+3)^2≤4*n^2 := by nlinarith
  have c := Nat.mul_le_mul_left (A^2) b
  have d := Nat.mul_le_mul_right (n^2) ha
  nlinarith

lemma parameters (A : ℕ) (ha : 0<A) :
    ∃ J : ℕ, ∀ j : ℕ, J≤j → ∃ k r : ℕ, 2*j+2 ≤ 2^k ∧ 0<r ∧
    r=A*(k+1) ∧ 100*k+r*r ≤ j := by
  let B := 4*(101+A^2)
  refine ⟨2^B,?_⟩
  intro j hj
  let n := Nat.log 2 (j+1)
  have hb : B≤n := Nat.le_log_of_pow_le (by decide) (hj.trans (Nat.le_succ _))
  have hn : 10≤n := by unfold B at hb; omega
  have high : j+1<2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have small : 2^n ≤ j+1 := Nat.pow_log_le_self _ (by omega)
  refine ⟨n+2,A*(n+3),?_,by positivity,rfl,?_⟩
  · rw [pow_succ]; omega
  · have := (budget_ok hn hb).trans small
    omega

theorem vanishing (d : ℕ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    2*(d:ℝ)*av j loose (initial (2*j+2)) ≤ 1 := by
  obtain ⟨C,hC,h⟩ := family_bound
  obtain ⟨A,hA⟩ := exists_nat_gt (2*(d:ℝ)*C)
  have hp : 0<A := by
    have hc : 0<C := by linarith
    exact_mod_cast (show (0:ℝ)<A from lt_of_le_of_lt (by positivity) hA)
  obtain ⟨J,hJ⟩ := parameters A hp
  refine ⟨J,?_⟩
  intro j hj
  obtain ⟨k,r,hd,hr,e,le⟩ := hJ j hj
  have a := mul_le_mul_of_nonneg_left (h _ _ _ _ hd hr le)
    (show (0:ℝ)≤2*(d:ℝ) by positivity)
  have b := mul_le_mul_of_nonneg_right hA.le (show (0:ℝ)≤k+1 by positivity)
  have z : (r:ℝ) = A*((k:ℝ)+1) := by exact_mod_cast e
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<r by exact_mod_cast hr)
  linarith

end
end Block

/- From equality of value and odd count at shortcut depth m to equality
at ordinary time 2m. Then use an exact translated binary window. -/
namespace Block
open Binary Sync Finset CollatzConjecture Classical
noncomputable section

lemma first_time (x : ℕ) : collatzStep^[1+x%2] x=T x := by
  rcases show x%2=0 ∨ x%2=1 by omega with e|e
  · rw [e,add_zero,Function.iterate_one]
    simp [collatzStep,T,Nat.even_iff,e]
  · have a : (3*x+1)%2=0 := by omega
    rw [e,Function.iterate_succ_apply,Function.iterate_one]
    simp [collatzStep,T,Nat.even_iff,e,a]

lemma time_change (x m : ℕ) : collatzStep^[m+odds m x] x=T^[m] x := by
  induction m generalizing x with
  | zero => simp [odds]
  | succ m ih =>
    rw [odds,show m+1+(x%2+odds m (T x))=m+odds m (T x)+(1+x%2) by omega,
      Function.iterate_add_apply,first_time,ih,Function.iterate_succ_apply]

lemma odds_le (x m : ℕ) : odds m x ≤ m := by
  induction m generalizing x with
  | zero => simp [odds]
  | succ m ih => rw [odds]; have := ih (T x); omega

lemma same_clock {m x y : ℕ} (h : merged m x y) :
    collatzStep^[2*m] x = collatzStep^[2*m] y := by
  have a : m+odds m x ≤ 2*m := by have := odds_le x m; omega
  have e : collatzStep^[m+odds m x] x = collatzStep^[m+odds m x] y := by
    rw [time_change,h.1,time_change,h.2]
  let b := 2*m-(m+odds m x)
  have r : 2*m=b+(m+odds m x) := (Nat.sub_add_cancel a).symm
  rw [r,Function.iterate_add_apply collatzStep b _ x,Function.iterate_add_apply collatzStep b _ y,e]

lemma family_member (d m n i : ℕ) (h : i<d) :
    readP m (0,i) n ∈ (readF m (initial d) n).pts := by
  rw [image_read]
  exact mem_image.mpr ⟨(0,i),mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩,rfl⟩

theorem ordinary_equal {d m n i : ℕ} (hi : i<d)
    (h : (readF m (initial d) n).pts.card ≤ 1) :
    collatzStep^[2*m] (n+i) = collatzStep^[2*m] n := by
  have u := card_le_one_iff.mp h (family_member d m n i hi)
    (family_member d m n 0 (by omega))
  have z := (equal_read m n 0 (0,i) (0,0)).mpr u
  have w := (read_hit (paired 0 (0,i) (0,0)) rfl m n).mp z
  apply same_clock
  simpa [paired,arm,add_comm] using w

def bad (d m n : ℕ) : Prop := ∃ x : ℕ,
  n ≤ x ∧ x < n+d ∧ collatzStep^[2*m] x ≠ collatzStep^[2*m] n

def badCount (d m l : ℕ) := ((Ico l (l+2^m)).filter (bad d m)).card

lemma pay (d m n : ℕ) :
    (if bad d m n then (1:ℝ) else 0) ≤ loose (readF m (initial d) n) := by
  split
  · rename_i h
    obtain ⟨x,hx,hb,e⟩ := h
    rw [loose,if_neg]
    intro f
    have := ordinary_equal (i:=x-n) (by omega) f
    rw [Nat.add_sub_of_le hx] at this
    exact e this
  · exact loose_pos _

theorem count_window (d m l : ℕ) :
    (badCount d m l:ℝ) ≤ 2^m*av m loose (initial d) := by
  rw [badCount,natCast_card_filter,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    ←average_F m l]
  exact sum_le_sum fun i _ => pay d m _

def octave (j : ℕ) := ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
  ∃ x : ℕ, n ≤ x ∧ x ≤ n+2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n).card

lemma octave_rewrite (j : ℕ) : octave j = badCount (2*j+2) j (2^j) := by
  have e (n x : ℕ) : x≤n+2*j+1 ↔ x<n+(2*j+2) := by omega
  simp only [octave,badCount,e,show 2^(j+1)=2^j+2^j by rw [pow_succ]; omega]
  rfl

theorem pointwise (d : ℕ) :
    ∃ J : ℕ, ∀ j : ℕ, J≤j → 2*(d:ℚ)*((octave j:ℚ)/2^j) ≤ 1 := by
  obtain ⟨J,h⟩ := vanishing d
  refine ⟨J,fun j hj => ?_⟩
  rw [octave_rewrite,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have a := mul_le_mul_of_nonneg_left (count_window (2*j+2) j (2^j))
    (by positivity : (0:ℝ)≤2*d)
  have b := mul_le_mul_of_nonneg_left (h j hj) (by positivity : (0:ℝ)≤2^j)
  have z : (2:ℝ)*d*badCount (2*j+2) j (2^j) ≤ 2^j := by linarith
  exact_mod_cast z

end
end Block

/- The requested Cesàro version of the block estimate. -/
namespace Block
open Finset
noncomputable section

def rate (j : ℕ) : ℚ := (octave j:ℚ)/2^j

lemma rate_le (j : ℕ) : rate j ≤ 1 := by
  classical
  have c : octave j ≤ 2^j := by
    unfold octave
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico,pow_succ]
    omega
  rw [rate,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast c

theorem averages (d : ℕ) (hd : 0<d) :
    ∃ K : ℕ, ∀ k ≥ K, (d:ℚ)*(∑ j ∈ range k, rate j) ≤ k := by
  obtain ⟨J,h⟩ := pointwise d
  refine ⟨2*d*J,?_⟩
  intro k hk
  have a : J≤k := (Nat.le_mul_of_pos_left J (by positivity : 0<2*d)).trans hk
  have b : (∑ j ∈ range J, rate j) ≤ J := by
    simpa using (sum_le_sum (s:=range J) fun j _ => rate_le j)
  have c : 2*(d:ℚ)*(∑ j ∈ range (k-J), rate (J+j)) ≤ k-J := by
    have r : (↑(k-J) : ℚ) = k-J := Nat.cast_sub a
    rw [←r,mul_sum]
    exact (sum_le_sum (s:=range (k-J)) (fun j _ => h (J+j) (Nat.le_add_right _ _))).trans_eq
      (by simp)
  have r : 2*(d:ℚ)*J≤k := by exact_mod_cast hk
  have splitSum : (∑ j ∈ range k, rate j) =
      (∑ j ∈ range J, rate j) + ∑ j ∈ range (k-J), rate (J+j) := by
    rw [←sum_range_add,Nat.add_sub_of_le a]
  rw [splitSum]
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℚ) d),
    show (0:ℚ)≤J by positivity]

end
end Block

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1.H1 := by
  exact Block.averages
