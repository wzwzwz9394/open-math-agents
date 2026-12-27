import OMAStatements.S_oeis_a288510
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Credit: @Aryan-Poonacha
open OMA.S_oeis_a288510 Filter Topology List

inductive L where | a | b | c
open L

def chunk : L → List Bool
  | a => [false,true]
  | b => [false,false,true]
  | c => [false,false,false,true]

def S : L → List L
  | a => [b]
  | b => [c]
  | c => [a,a,b]

def E (w : List L) := w.flatMap chunk
def F (w : List L) := w.flatMap S
def P : ℕ → List L
  | 0 => []
  | n+1 => [b,a,a,b] ++ F (F (P n))

-- Only a short prefix of the unprocessed tail is needed. The first
-- three prefixes form a cycle, the fourth is present at iteration six.
inductive Safe : List Bool → Prop
  | x (w) : Safe (false::true::false::true::false::false::w)
  | y (w) : Safe (false::false::true::false::false::true::w)
  | z (w) : Safe (false::false::false::true::false::w)
  | init (w) : Safe (false::false::true::false::true::false::w)

theorem shift (u) {w} (h : Safe w) : ∃ v, Safe v ∧
    rewrite (true :: (E u ++ w)) = false :: false :: true :: (E (F u) ++ v) := by
  induction u with
  | nil =>
    cases h <;> simp [E, F, rewrite] <;> constructor
  | cons l u ih =>
    obtain ⟨v, hv, e⟩ := ih
    refine ⟨v,hv,?_⟩
    cases l <;> simp [E, F, S, chunk, rewrite] at e ⊢ <;> rw [e]

def front := [false,false,false,true]

theorem orbit (n) : ∃ w, Safe w ∧ word (2*n+6) = front ++ E (P n) ++ w := by
  induction n with
  | zero =>
    refine ⟨_, .init [true,false,false,true,true,true,true], ?_⟩
    simp [word, P, E, front, rewrite]
  | succ n ih =>
    obtain ⟨w,h,e⟩ := ih
    obtain ⟨z,hz,ez⟩ := shift (P n) h
    obtain ⟨v,hv,ev⟩ := shift (F (P n)) hz
    refine ⟨v,hv,?_⟩
    rw [show 2*(n+1)+6 = 2*n+6+1+1 by omega, word, word, e]
    simp only [front, cons_append, nil_append, rewrite, ez]
    simp [P,E,F,chunk] at ev ⊢
    rw [ev]

theorem grow (n) : P n <+: P (n+1) := by
  induction n with
  | zero => simp [P]
  | succ n h =>
    rw [P, P, prefix_append_right_inj]
    exact (h.flatMap S).flatMap S

theorem sizeF (u) : u.length ≤ (F u).length := by
  induction u with
  | nil => exact le_rfl
  | cons l u ih => cases l <;> simp [F, S] at * <;> omega

theorem big (n) : n ≤ (P n).length := by
  induction n with
  | zero => omega
  | succ n h =>
    have := sizeF (P n)
    have := sizeF (F (P n))
    rw [P, length_append]
    simp only [length_cons, length_nil]
    omega

theorem stable (n) : ∀ᶠ t : ℕ in atTop, front ++ E (P n) <+: word (2*t) := by
  apply eventually_atTop.mpr
  refine ⟨n+3, fun t ht => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 2*(n+3+k) = 2*(n+k)+6 by omega]
  obtain ⟨w,_,e⟩ := orbit (n+k)
  rw [e]
  apply prefix_append_of_prefix
  rw [prefix_append_right_inj]
  apply IsPrefix.flatMap
  clear ht e
  induction k with
  | zero => exact prefix_rfl
  | succ k ih => exact ih.trans (grow _)

-- Group four substitutions. Every full block grows by at least three.
def tile : L → List L
  | a => [b,b,c]
  | b => [c,c,a,a,b]
  | c => [a,a,b,a,a,b,b,b,c]

theorem more (n) : P (n+2) = P 2 ++ (P n).flatMap tile := by
  have e (v) : F (F (F (F v))) = v.flatMap tile := by
    induction v with
    | nil => rfl
    | cons l u ih => cases l <;> simp [F,S,tile] at * <;> exact ih
  rw [P, P, ← e]
  simp [P, F, S]

theorem cut (u : List L) (i : ℕ) : ∃ v, v <+: u ∧ ∃ l k,
    (u.flatMap tile).take i = v.flatMap tile ++ (tile l).take k := by
  induction u generalizing i with
  | nil => exact ⟨[],prefix_rfl,a,0,by simp⟩
  | cons l u ih =>
    rw [flatMap_cons]
    by_cases h : i ≤ (tile l).length
    · exact ⟨[],nil_prefix,l,i,take_append_of_le_length h⟩
    obtain ⟨v,hv,r,k,e⟩ := ih (i-(tile l).length)
    exact ⟨l::v,cons_prefix_cons.mpr ⟨rfl,hv⟩,r,k,by
      rw [take_append, take_of_length_le (by omega), e, flatMap_cons, append_assoc]⟩

theorem factor {u n} (h : u <+: P n) : ∃ v, v <+: P n ∧ ∃ l k,
    u = (P 2).take u.length ++ (v.flatMap tile ++ (tile l).take k) := by
  have e := prefix_iff_eq_take.mp ((h.trans (grow _)).trans (grow _))
  rw [more, take_append] at e
  obtain ⟨v,hv,l,k,d⟩ := cut (P n) (u.length-(P 2).length)
  exact ⟨v,hv,l,k,by rw [d] at e; exact e⟩

noncomputable def W (f : L → ℝ) (u : List L) := (u.map f).sum

theorem addW (f u v) : W f (u++v) = W f u + W f v := by simp [W]

theorem smallW {f} (hf : ∀ i, |f i| ≤ (2:ℝ)) (u : List L) : |W f u| ≤ 2*u.length := by
  induction u with
  | nil => simp [W]
  | cons l u ih =>
    rw [show W f (l::u) = f l + W f u by simp [W], length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith [hf l])

noncomputable def contract (f : L → ℝ) (l : L) := 2/5 * W f (tile l)

def zeroMean (r : ℝ) (f : L → ℝ) := (r^2-1)*f a + r*f b + f c = 0

variable {r : ℝ}

-- On the plane of zero-mean weights, four substitutions amplify
-- the largest absolute weight by at most 5/2, strictly less than three.
theorem shrink (hr : r^3=r+2) (lo : 15213/10000 ≤ r) (hi : r ≤ 15214/10000)
    (f) (hz : zeroMean r f) (hf : ∀ l, |f l| ≤ 2) :
    zeroMean r (contract f) ∧ ∀ l, |contract f l| ≤ 2 := by
  unfold zeroMean at *
  constructor
  · simp [contract,W,tile]
    linear_combination 2/5*(r^2+2*r)*hz - 2/5*((r+2)*f a+f b)*hr
  have s : |13*f a + 15*f b + 10*f c| ≤ 2 := by
    have x : |13-10*(r^2-1)| ≤ 1/2 := by rw [abs_le]; constructor <;> nlinarith
    have y : |15-10*r| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
    rw [show 13*f a + 15*f b + 10*f c = (13-10*(r^2-1))*f a + (15-10*r)*f b by linarith]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    nlinarith [hf a, hf b, abs_nonneg (f a), abs_nonneg (f b)]
  have x := hf a
  have y := hf b
  have z := hf c
  rw [abs_le] at x y z s
  intro l
  rw [abs_le]
  cases l <;> simp [contract,W,tile] <;> constructor <;> linarith only [x,y,z,s]

theorem liftW (f u) : W f (u.flatMap tile) = 5/2 * W (contract f) u := by
  induction u with
  | nil => simp [W]
  | cons l u ih =>
    rw [flatMap_cons,addW,ih]
    simp [W, contract]
    ring

theorem estimate (hr : r^3=r+2) (lo : 15213/10000 ≤ r) (hi : r ≤ 15214/10000)
    (q : ℕ) (f) (hz : zeroMean r f) (hf : ∀ l, |f l| ≤ 2) :
    ∃ C : ℝ, ∀ n u, u <+: P n → |W f u| ≤ 2*(5/6)^q*u.length+C := by
  induction q generalizing f with
  | zero => exact ⟨0, fun _ u _ => by simpa using smallW hf u⟩
  | succ q ih =>
    obtain ⟨z,h⟩ := shrink hr lo hi f hz hf
    obtain ⟨C,H⟩ := ih _ z h
    refine ⟨5/2*C+42, fun n u hu => ?_⟩
    obtain ⟨v,hv,l,k,e⟩ := factor hu
    have le (w : List L) : 3*w.length ≤ (w.flatMap tile).length := by
      induction w with
      | nil => simp
      | cons x w i =>
        have : 3 ≤ (tile x).length := by cases x <;> decide
        rw [flatMap_cons, length_append, length_cons]
        omega
    have g : 3*v.length ≤ u.length := by
      have := congrArg List.length e
      simp only [length_append] at this
      have := le v
      omega
    have a₀ : ((P 2).take u.length).length ≤ 12 := (length_take_le' ..).trans (by decide)
    have b₀ : ((tile l).take k).length ≤ 9 := (length_take_le' ..).trans (by cases l <;> decide)
    have x := smallW hf ((P 2).take u.length)
    have y := smallW hf ((tile l).take k)
    have b₁ := H n v hv
    rw [abs_le] at x y b₁ ⊢
    have d : (3:ℝ)*v.length ≤ u.length := by exact_mod_cast g
    have := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (5/6:ℝ)^q)
    have a₁ : (((P 2).take u.length).length:ℝ) ≤ 12 := by exact_mod_cast a₀
    have b₂ : (((tile l).take k).length:ℝ) ≤ 9 := by exact_mod_cast b₀
    have e' := congrArg (W f) e
    rw [addW, addW, liftW] at e'
    rw [pow_succ]
    constructor <;> linarith only [e',x,y,b₁,this,a₁,b₂]

theorem converge (hr : r^3=r+2) (lo : 15213/10000 ≤ r) (hi : r ≤ 15214/10000)
    (f) (hz : zeroMean r f) (hf : ∀ l, |f l| ≤ 2) (p : ℕ → ℕ) (m : ℝ)
    (H : ∀ n, 4 ≤ n → ∃ u, u <+: P n ∧ u.length ≤ n ∧ |(p n:ℝ)-m*n-W f u| ≤ 16) :
    Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 m) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/4) (by norm_num : (5/6:ℝ)<1)
  obtain ⟨C,hC⟩ := estimate hr lo hi q f hz hf
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+16)/(ε/2))
  refine ⟨N+4, fun n hn => ?_⟩
  obtain ⟨u,hu,le,e⟩ := H n (by omega)
  have h := hC n u hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h₁ : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N≤n)
  have h₂ : (u.length:ℝ) ≤ n := by exact_mod_cast le
  have h₃ := (div_lt_iff₀ (by positivity : 0<ε/2)).mp hN
  rw [Real.dist_eq,div_sub' hn'.ne',abs_div,abs_of_pos hn',div_lt_iff₀ hn']
  rw [abs_le] at h e
  rw [abs_lt]
  constructor <;> linarith only [e,h,h₃,mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (5/6:ℝ)^q),mul_lt_mul_of_pos_right hq hn']

theorem root : ∃ r : ℝ, 15213/10000 ≤ r ∧ r ≤ 15214/10000 ∧ r^3=r+2 := by
  let f (x : ℝ) := x^3-x-2
  have h : (0:ℝ) ∈ f '' Set.Icc (15213/10000) (15214/10000) :=
    intermediate_value_Icc (by norm_num) (show ContinuousOn f _ from by fun_prop)
      (by constructor <;> norm_num [f])
  obtain ⟨x,hx,e⟩ := h
  exact ⟨x,hx.1,hx.2,by dsimp [f] at e; linarith⟩

theorem hit {w u : List Bool} {d : Bool} (h : u <+: w) (e : ∃ y, u = y ++ [d]) :
    IsPosition d w (u.count d) u.length := by
  obtain ⟨y,rfl⟩ := e
  obtain ⟨t,rfl⟩ := h
  refine ⟨by simp, by simp, ?_⟩
  rw [take_left]

theorem countE (u) : (E u).count true = u.length ∧ 2*u.length ≤ (E u).length := by
  induction u with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons l u h => cases l <;> simp [E, chunk] at * <;> omega

-- The initial block absorbs the excess length of the final partial tile.
theorem upper {u n} (h : u <+: P n) (g : 0 < u.length) :
    10*(E u).length + 1 ≤ 39*u.length := by
  obtain ⟨v,_,l,k,e⟩ := factor h
  have A (i : Fin 13) (hi : 0 < i.val) :
      10*(E ((P 2).take i.val)).length + 9 ≤ 39*((P 2).take i.val).length := by
    revert hi i
    decide +kernel
  have B (w : List L) : 10*(E (w.flatMap tile)).length ≤ 39*(w.flatMap tile).length := by
    induction w with
    | nil => exact le_rfl
    | cons x w ih =>
      have : 10*(E (tile x)).length ≤ 39*(tile x).length := by cases x <;> decide
      rw [flatMap_cons, show E (tile x ++ w.flatMap tile) = E (tile x) ++ E (w.flatMap tile) by simp [E],
          length_append,length_append]
      omega
  have C : 10*(E ((tile l).take k)).length ≤ 39*((tile l).take k).length + 8 := by
    have d : ∀ i : Fin 10, 10*(E ((tile l).take i.val)).length ≤ 39*((tile l).take i.val).length + 8 := by
      cases l <;> decide +kernel
    by_cases hk : k ≤ 9
    · exact d ⟨k,by omega⟩
    have le : (tile l).length ≤ 9 := by cases l <;> decide
    rw [take_of_length_le (le.trans (by omega))]
    simpa only [take_of_length_le le] using d ⟨9,by decide⟩
  have a₀ : 10*(E ((P 2).take u.length)).length + 9 ≤ 39*((P 2).take u.length).length := by
    by_cases q : u.length ≤ 12
    · exact A ⟨_,by omega⟩ g
    rw [take_of_length_le (by change 12 ≤ _; omega)]
    decide +kernel
  have add (x y) : (E (x++y)).length = (E x).length + (E y).length := by simp [E]
  have z := B v
  rw [e, add, add, length_append, length_append]
  omega

def initial (n : ℕ) := (P n).take (n-1)
def pos (n : ℕ) := (front ++ E (initial n)).length

theorem len (n) : (initial n).length = n-1 := by
  simp [initial, Nat.min_eq_left (show n-1 ≤ (P n).length by have := big n; omega)]

theorem actual (n) (hn : 1 ≤ n) : ∀ᶠ t : ℕ in atTop, IsPosition true (word (2*t)) n (pos n) := by
  have last (v : List L) : ∃ y, front ++ E v = y ++ [true] := by
    induction v using reverseRecOn with
    | nil => exact ⟨[false,false,false],rfl⟩
    | append_singleton v l _ =>
      rw [← getLast?_eq_some_iff]
      cases l <;> simp [E,chunk]
  filter_upwards [stable n] with t h
  have le : front ++ E (initial n) <+: front ++ E (P n) :=
    (prefix_append_right_inj _).mpr ((take_prefix ..).flatMap _)
  have d := hit (le.trans h) (last _)
  have e : (front ++ E (initial n)).count true = n := by
    rw [count_append,(countE _).1,len]
    change 1 + (n-1) = n
    omega
  rw [e] at d
  exact d

theorem OMA.solution : type_of% @OMA.S_oeis_a288510.main := by
  obtain ⟨r,lo,hi,hr⟩ := root
  let m := r/(r-1)
  have hp : 0 < r-1 := by linarith
  have hm : m*(r-1)=r := div_mul_cancel₀ _ hp.ne'
  have hl : 291/100 < m := by apply (lt_div_iff₀ hp).mpr; linarith
  have hu : m < 292/100 := by apply (div_lt_iff₀ hp).mpr; linarith
  refine ⟨pos,actual,m,hl.le,hu,?_,?_⟩
  · let f (l) := ((chunk l).length:ℝ) - m
    have z : zeroMean r f := by
      simp [zeroMean, f, chunk]
      apply (mul_eq_zero.mp (show ((r^2-1)*(2-m) + r*(3-m)+(4-m))*(r-1)=0 by
        linear_combination hr - (r+r^2)*hm)).resolve_right hp.ne'
    have hf : ∀ l, |f l| ≤ 2 := by
      intro l
      rw [abs_le]
      cases l <;> simp [f,chunk] <;> constructor <;> linarith
    have d (u : List L) : W f u = (E u).length - m*u.length := by
      induction u with
      | nil => simp [E,W]
      | cons l u ih =>
        rw [show W f (l::u) = f l + W f u by simp [W], ih]
        simp [E, f]
        ring
    apply converge hr lo hi f z hf
    intro n hn
    refine ⟨initial n,take_prefix ..,by rw [len]; omega,?_⟩
    rw [d,len, Nat.cast_sub (by omega : 1 ≤ n)]
    unfold pos
    rw [length_append,Nat.cast_add,show front.length = 4 by rfl,abs_le]
    push_cast
    constructor <;> linarith
  · intro n hn
    have g : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have h := upper (u:=initial n) (n:=n) (take_prefix ..) (by rw [len]; omega)
    have k := (countE (initial n)).2
    rw [len] at h k
    have d : pos n = 4+(E (initial n)).length := length_append
    have a : (2:ℝ)*n ≤ pos n := by exact_mod_cast (by omega : 2*n ≤ pos n)
    have b : (10:ℝ)*pos n ≤ 39*n := by exact_mod_cast (by omega : 10*pos n ≤ 39*n)
    have e := (le_div_iff₀ g).mpr a
    have t : (pos n:ℝ)/n ≤ 39/10 := (div_le_iff₀ g).mpr (by linarith)
    constructor <;> linarith
