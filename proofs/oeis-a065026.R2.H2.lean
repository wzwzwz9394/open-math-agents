import OMAReductions.R_oeis_a065026_R2

-- uses note #503114
-- uses note #512874
-- uses note #519107
-- uses note #580742
/-! The state recurrence and Binet representation are due to @wtho704.
The sharp error estimate and its uniform summation over distinct indices are proved below. -/



namespace Barker065026
open OMA.S_oeis_a065026 OMA.R_oeis_a065026_R2 Finset

def seed : List ℕ := [1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728]

def state : ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))

def s (k : ℕ) := (state k).1
def u (k : ℕ) := (state k).2.1
def v (k : ℕ) := (state k).2.2
def x (k : ℕ) := s k-v k
def y (k : ℕ) := x k+u k

def prefixSet : ℕ → Finset ℕ
  | 0 => seed.toFinset
  | k+1 => insert (y k) (insert (x k) (prefixSet k))

def b (n : ℕ) : ℕ :=
  if n<17 then (0::seed).getD n 0 else
    if (n-17)%2=0 then x ((n-17)/2) else y ((n-17)/2)

theorem bx (k : ℕ) : b (17+2*k)=x k := by simp [b,show ¬17+2*k<17 by omega]
theorem byval (k : ℕ) : b (18+2*k)=y k := by
  have nd : ¬18+2*k<17 := by omega
  have idx : (18+2*k-17)/2=k := by omega
  have mod : ¬(18+2*k-17)%2=0 := by omega
  simp [b,nd,idx,mod]

theorem bound (k) : 0<v k ∧ 2*v k<u k ∧ 3*u k<s k :=
  (envelope s u v prefixSet rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) k).1

theorem b_step (n : ℕ) (hn : 17 ≤ n) :
    (b (n+6):ℤ)+2*(b n:ℤ)=2*(b (n+4):ℤ)+4*(b (n+2):ℤ) := by
  let k := (n-17)/2
  have r := two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at r
  rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 17+2*k+6=17+2*(k+3) by omega,show 17+2*k+4=17+2*(k+2) by omega,
      show 17+2*k+2=17+2*(k+1) by omega,bx,bx,bx,bx]; exact_mod_cast r.1
  · rw [h,show 18+2*k+6=18+2*(k+3) by omega,show 18+2*k+4=18+2*(k+2) by omega,
      show 18+2*k+2=18+2*(k+1) by omega,byval,byval,byval,byval]; exact_mod_cast r.2

theorem strict_b : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n<17
  · exact (by decide : ∀ i : Fin 17, b i.val < b (i.val+1)) ⟨n,hn⟩
  let k := (n-17)/2
  have q := bound k
  rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 17+2*k+1=18+2*k by omega,bx,byval]; dsimp only [y]; omega
  · rw [h,show 18+2*k+1=17+2*(k+1) by omega,byval,bx]
    change s k-v k+u k < s k+(s k-v k)+(s k-v k+u k)-u k
    omega

theorem no_middle {z : ℕ} {i : ℕ} (lo : b i<z) (hi : z<b (i+1)) (n : ℕ) : b n≠z := by
  rcases Nat.lt_or_ge i n with h|h
  · have d := strict_b.monotone (show i+1 ≤ n by omega); omega
  · have d := strict_b.monotone h; omega

end Barker065026

namespace Barker065026
open Polynomial Set
def poly {K : Type*} [Ring K] (z : K) := z^3-2*z^2-4*z+2

def numer {K : Type*} [Ring K] (z : K) := 53932*z^2+57968*z-35792

def unitAt {K : Type*} [Ring K] (z : K) := z^2-3*z+1

theorem three_roots : ∃ L M N : ℝ, (3 < L ∧ L < 31/10) ∧ (-8/5 < M ∧ M < -3/2) ∧
    (2/5 < N ∧ N < 9/20) ∧ poly L=0 ∧ poly M=0 ∧ poly N=0 := by
  have c : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,sL,hL⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 31/10) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly 3) (poly (31/10)) by constructor <;> norm_num [poly])
  obtain ⟨M,sM,hM⟩ := intermediate_value_Ioo (by norm_num : (-8/5:ℝ) ≤ -3/2) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-8/5)) (poly (-3/2)) by constructor <;> norm_num [poly])
  obtain ⟨N,sN,hN⟩ := intermediate_value_Ioo' (by norm_num : (2/5:ℝ) ≤ 9/20) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (9/20)) (poly (2/5)) by constructor <;> norm_num [poly])
  exact ⟨L,M,N,sL,sM,sN,hL,hM,hN⟩

end Barker065026


namespace Barker065026
open Filter Topology

structure Roots where
  L : ℝ
  M : ℝ
  N : ℝ
  large : 3<L ∧ L<31/10
  negative : -8/5<M ∧ M< -3/2
  small : 2/5<N ∧ N<9/20
  rootL : poly L=0
  rootM : poly M=0
  rootN : poly N=0

noncomputable def roots : Roots :=
  let L := Classical.choose three_roots
  let M := Classical.choose (Classical.choose_spec three_roots)
  let h := Classical.choose_spec (Classical.choose_spec three_roots)
  let hh := Classical.choose_spec h
  ⟨L,M,Classical.choose h,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

def traceP (L M N : ℝ) (k : ℕ) := L^k+M^k+N^k

theorem trace_initial (g : Roots) : traceP g.L g.M g.N 1=2 ∧ traceP g.L g.M g.N 2=12 := by
  obtain ⟨L,M,N,la,ne,sm,hl,hm,hn⟩ := g
  dsimp only [poly] at hl hm hn
  have divided (a b : ℝ) (h : a≠b) (ha : a^3-2*a^2-4*a+2=0) (hb : b^3-2*b^2-4*b+2=0) :
      a^2+a*b+b^2-2*a-2*b-4=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2-2*a-2*b-4)=0 by linear_combination ha-hb)).resolve_left
    exact sub_ne_zero.mpr h
  have d1 := divided L M (by linarith) hl hm
  have d2 := divided L N (by linarith) hl hn
  have sum : L+M+N-2=0 :=
    (mul_eq_zero.mp (show (M-N)*(L+M+N-2)=0 by linear_combination d1-d2)).resolve_left (by linarith)
  constructor
  · simpa [traceP] using (show L+M+N=2 by linarith)
  · change L^2+M^2+N^2=12
    linear_combination 2*d1+(N-L-M+2)*sum

theorem power_law (a : ℝ) (h : poly a=0) (k : ℕ) : a^(k+3)+2*a^k=2*a^(k+2)+4*a^(k+1) := by
  simp only [pow_add]
  unfold poly at h
  linear_combination a^k*h

noncomputable def amp (e : Bool) (t : ℝ) : ℝ :=
  if e then (68036*t^2+73624*t-43864)/47 else numer t/47

theorem amp_factor (g : Roots) (e : Bool) :
    amp e g.L=(numer g.L/47)*(unitAt g.L)^e.toNat := by
  cases e <;> simp [amp,numer,unitAt]
  have h := g.rootL; unfold poly at h
  linear_combination -(53932*g.L+4036)/47*h

def value (e : Bool) (k : ℕ) : ℕ := if e then y k else x k

theorem value_law (e : Bool) (k : ℕ) :
    (value e (k+3):ℝ)+2*(value e k:ℝ)=2*(value e (k+2):ℝ)+4*(value e (k+1):ℝ) := by
  have h := OMA.R_oeis_a065026_R2.two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at h
  cases e
  · exact_mod_cast h.1
  · exact_mod_cast h.2

noncomputable def formula (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  amp e g.L*g.L^k+amp e g.M*g.M^k+amp e g.N*g.N^k

theorem formula_law (g : Roots) (e : Bool) (k : ℕ) :
    formula g e (k+3)+2*formula g e k=2*formula g e (k+2)+4*formula g e (k+1) := by
  unfold formula
  linear_combination amp e g.L*power_law _ g.rootL k+amp e g.M*power_law _ g.rootM k
    +amp e g.N*power_law _ g.rootN k

theorem formula_start (g : Roots) (e : Bool) (k : Fin 3) : formula g e k=(value e k:ℝ) := by
  let T := traceP g.L g.M g.N
  have h0 : T 0=3 := by simp [T,traceP]; norm_num
  obtain ⟨h1,h2⟩ := trace_initial g
  change T 1=2 at h1
  change T 2=12 at h2
  have law (j : ℕ) : T (j+3)+2*T j=2*T (j+2)+4*T (j+1) := by
    dsimp [T,traceP]
    linarith [power_law _ g.rootL j,power_law _ g.rootM j,power_law _ g.rootN j]
  have h3 : T 3=26 := by linarith [law 0]
  have h4 : T 4=96 := by linarith [law 1]
  dsimp only [T,traceP] at h0 h1 h2 h3 h4
  cases e <;> fin_cases k <;> norm_num [formula,amp,numer,value,x,y,u,v,s,state] <;>
    first | linear_combination (53932*h2+57968*h1-35792*h0)/47
          | linear_combination (53932*h3+57968*h2-35792*h1)/47
          | linear_combination (53932*h4+57968*h3-35792*h2)/47
          | linear_combination (68036*h2+73624*h1-43864*h0)/47
          | linear_combination (68036*h3+73624*h2-43864*h1)/47
          | linear_combination (68036*h4+73624*h3-43864*h2)/47

theorem binet (g : Roots) (e : Bool) (k : ℕ) : (value e k:ℝ)=formula g e k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<3
    · exact (formula_start g e ⟨k,small⟩).symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [Nat.add_comm 3 d]
    have a := value_law e d
    rw [ih d (by omega),ih (d+1) (by omega),ih (d+2) (by omega)] at a
    linarith [formula_law g e d]

theorem asymptotic_parity (g : Roots) (e : Bool) :
    Tendsto (fun k => (value e k:ℝ)/g.L^k) atTop (𝓝 (amp e g.L)) := by
  have lp := g.large
  have mp := g.negative
  have np := g.small
  have pos : 0<g.L := by linarith
  have away (t : ℝ) (ht : -g.L<t ∧ t<g.L) :
      Tendsto (fun k : ℕ => (t/g.L)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> first | exact (lt_div_iff₀ pos).mpr (by linarith) | exact (div_lt_iff₀ pos).mpr (by linarith))
  have hm := (away g.M (by constructor <;> linarith)).const_mul (amp e g.M)
  have hn := (away g.N (by constructor <;> linarith)).const_mul (amp e g.N)
  have all := (tendsto_const_nhds (x:=amp e g.L)).add hm |>.add hn
  simp only [mul_zero,add_zero] at all
  apply all.congr'
  apply Filter.Eventually.of_forall
  intro k; dsimp only; rw [binet g e k]
  dsimp [formula]; rw [div_pow,div_pow]
  field_simp [ne_of_gt pos]

end Barker065026


namespace Barker065026
open Finset Set

theorem precise_roots : ∃ g : Roots, ((3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧ ((-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.M ∧ g.M < (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧ ((428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.N ∧ g.N < (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  have cont : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,hL,pL⟩ := intermediate_value_Ioo (by norm_num : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  obtain ⟨M,hM,pM⟩ := intermediate_value_Ioo (by norm_num : (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  obtain ⟨N,hN,pN⟩ := intermediate_value_Ioo' (by norm_num : (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  exact ⟨⟨L,M,N,⟨by linarith [hL.1],by linarith [hL.2]⟩,
    ⟨by linarith [hM.1],by linarith [hM.2]⟩,⟨by linarith [hN.1],by linarith [hN.2]⟩,
    pL,pM,pN⟩,hL,hM,hN⟩

theorem amp_bound_L (g : Roots) (h : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((13973700594789869576895299420135260819877574520080800812759295519033252 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ amp false g.L ∧ amp false g.L ≤ (13973700594789869576895299420135260819877574520080800812759295519033255 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧
    ((17688036030715298557573963060378915482591017909828255613624391570899053 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ amp true g.L ∧ amp true g.L ≤ (17688036030715298557573963060378915482591017909828255613624391570899056 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) l.le 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ g.L) u.le 2
  norm_num [amp,numer] at * <;> constructor <;> constructor <;> linarith

theorem amp_bound_M (g : Roots) (h : (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.M ∧ g.M < (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((-2 / 1 : ℝ) ≤ amp false g.M ∧ amp false g.M ≤ (2 / 1 : ℝ)) ∧
    ((-14 / 1 : ℝ) ≤ amp true g.M ∧ amp true g.M ≤ (14 / 1 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -(-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (neg_le_neg u.le) 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ -g.M) (neg_le_neg l.le) 2
  simp only [neg_sq] at low high
  norm_num [amp,numer] at * <;> constructor <;> constructor <;> linarith

theorem amp_bound_N (g : Roots) (h : (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.N ∧ g.N < (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((-24 / 1 : ℝ) ≤ amp false g.N ∧ amp false g.N ≤ (24 / 1 : ℝ)) ∧
    ((-3 / 1 : ℝ) ≤ amp true g.N ∧ amp true g.N ≤ (3 / 1 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) l.le 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ g.N) u.le 2
  norm_num [amp,numer] at * <;> constructor <;> constructor <;> linarith

end Barker065026


namespace Barker065026
open Finset

def Accurate (g : Roots) : Prop :=
  (∀ e, 13000 ≤ amp e g.L ∧ |amp e g.M|+|amp e g.N| ≤ 27) ∧
  |g.M/g.L| ≤ 1/2 ∧ |g.N/g.L| ≤ 1/2

theorem accurate_of_sharp (g : Roots)
    (lc : 13000 ≤ amp false g.L ∧ 13000 ≤ amp true g.L)
    (mc : |amp false g.M| ≤ 2 ∧ |amp true g.M| ≤ 14)
    (nc : |amp false g.N| ≤ 24 ∧ |amp true g.N| ≤ 3)
    (m : -(g.L/2) ≤ g.M) : Accurate g := by
  have l := g.large; have ne := g.negative; have sm := g.small
  have lp : 0<g.L := by linarith
  refine ⟨?_,?_,?_⟩
  · intro e; cases e <;> constructor <;> linarith [lc.1,lc.2,mc.1,mc.2,nc.1,nc.2]
  · rw [abs_div,abs_of_neg (by linarith : g.M<0),abs_of_pos lp,div_le_iff₀ lp]; linarith
  · rw [abs_div,abs_of_pos (by linarith : 0<g.N),abs_of_pos lp,div_le_iff₀ lp]; linarith

noncomputable def levelLog (g : Roots) (z : ℝ) : ℝ := Real.log z / Real.log g.L
noncomputable def error (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  levelLog g (value e k) - k - levelLog g (amp e g.L)

theorem half_le_log (g : Roots) : 1 ≤ Real.log g.L := by
  apply (Real.le_log_iff_exp_le (by linarith [g.large.1])).mpr
  linarith [Real.exp_one_lt_three,g.large.1]

theorem fractional_error (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) :
    |(value e k:ℝ)/(amp e g.L*g.L^k)-1| ≤ (27/13000:ℝ)*(1/2:ℝ)^k := by
  have l := g.large
  have lp : 0<g.L := by linarith
  have al := (acc.1 e).1
  have ap : 0<amp e g.L := by linarith
  have t1 := pow_le_pow_left₀ (abs_nonneg _) acc.2.1 k
  have t2 := pow_le_pow_left₀ (abs_nonneg _) acc.2.2 k
  have ident : (value e k:ℝ)/(amp e g.L*g.L^k)-1 =
      (amp e g.M*(g.M/g.L)^k+amp e g.N*(g.N/g.L)^k)/amp e g.L := by
    rw [binet g e k]; unfold formula; rw [div_pow,div_pow]
    field_simp [lp.ne',ap.ne']; ring
  rw [ident,abs_div,abs_of_pos ap,div_le_iff₀ ap]
  calc _ ≤ |amp e g.M*(g.M/g.L)^k|+|amp e g.N*(g.N/g.L)^k| := abs_add_le _ _
       _ ≤ (|amp e g.M|+|amp e g.N|)*(1/2:ℝ)^k := by
         simp only [abs_mul,abs_pow,add_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left t1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left t2 (abs_nonneg _))
       _ ≤ 27*(1/2:ℝ)^k := mul_le_mul_of_nonneg_right (acc.1 e).2 (by positivity)
       _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr al) (show 0 ≤ (1/2:ℝ)^k by positivity)]

theorem near_log {z : ℝ} (hz : 100/101 ≤ z) :
    |Real.log z| ≤ (101/100)*|z-1| := by
  have pos : 0<z := by linarith
  have a := le_abs_self (z-1)
  have b := neg_le_abs (z-1)
  apply abs_le.mpr
  constructor
  · have upper : 1/z ≤ (101/100)*|z-1|+1 := by
      apply (div_le_iff₀ pos).mpr
      nlinarith [mul_nonneg (abs_nonneg (z-1)) (show 0 ≤ (101/100)*z-1 by linarith)]
    have low := Real.one_sub_inv_le_log_of_pos pos
    rw [←one_div] at low
    linarith
  · linarith [Real.log_le_sub_one_of_pos pos,abs_nonneg (z-1)]

theorem level_error (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) :
    |error g e k| ≤ (1/450:ℝ)*(1/2:ℝ)^k := by
  have ll := half_le_log g
  have lp : 0<g.L := by linarith [g.large.1]
  have ap : 0<amp e g.L := by linarith [(acc.1 e).1]
  let z := (value e k:ℝ)/(amp e g.L*g.L^k)
  have frac : |z-1| ≤ (27/13000:ℝ)*(1/2:ℝ)^k := fractional_error g acc e k
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
  have near : 100/101 ≤ z := by linarith [(abs_le.mp frac).1]
  have zh : 0<z := by linarith
  have vp : 0<(value e k : ℝ) := (div_pos_iff_of_pos_right (mul_pos ap (pow_pos lp k))).mp zh
  have ident : error g e k = Real.log z / Real.log g.L := by
    dsimp [error,levelLog,z]
    rw [Real.log_div vp.ne' (mul_pos ap (pow_pos lp k)).ne',Real.log_mul ap.ne' (pow_pos lp k).ne',Real.log_pow]
    field_simp [(show 0<Real.log g.L by linarith).ne']; ring
  rw [ident,abs_div,abs_of_pos (by linarith : 0<Real.log g.L),div_le_iff₀ (by linarith : 0<Real.log g.L)]
  have h := near_log near
  nlinarith [mul_nonneg (sub_nonneg.mpr ll) (show 0 ≤ (1/2:ℝ)^k by positivity),
    (show 0 ≤ (1/2:ℝ)^k by positivity)]

end Barker065026


namespace Barker065026
open Finset

theorem sum_half (s : Finset ℕ) (K : ℕ) (hs : ∀ k ∈ s, K ≤ k) :
    ∑ k ∈ s, (1/2:ℝ)^k ≤ 2*(1/2:ℝ)^K := by
  let m := s.sup id+1
  have subset : s ⊆ Ico K m := by
    intro k hk
    have h : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hs k hk,by dsimp [m]; omega⟩
  calc
    _ ≤ ∑ k ∈ Ico K m, (1/2:ℝ)^k := sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)
    _ ≤ (1/2:ℝ)^K/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

theorem sum_error (g : Roots) (acc : Accurate g) (e : Bool) (s : Finset ℕ) (K : ℕ)
    (hs : ∀ k ∈ s, K ≤ k) :
    |∑ k ∈ s, error g e k| ≤ (1/225:ℝ)*(1/2:ℝ)^K := by
  calc _ ≤ ∑ k ∈ s, |error g e k| := by simpa only [Real.norm_eq_abs] using norm_sum_le s (fun k => error g e k)
       _ ≤ ∑ k ∈ s, (1/450:ℝ)*(1/2:ℝ)^k := sum_le_sum (fun k _ => level_error g acc e k)
       _ = (1/450:ℝ)*∑ k ∈ s,(1/2:ℝ)^k := (mul_sum ..).symm
       _ ≤ _ := by linarith [sum_half s K hs]

theorem level_value_pos (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) : 0 < value e k := by
  have l := g.large; have lp : 0<g.L := by linarith
  have ap := (acc.1 e).1
  have pos : 0<amp e g.L*g.L^k := mul_pos (by linarith) (pow_pos lp k)
  have fr := (abs_le.mp (fractional_error g acc e k)).1
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
  have q : 0<(value e k : ℝ)/(amp e g.L*g.L^k) := by linarith
  exact_mod_cast (div_pos_iff_of_pos_right pos).mp q

theorem log_product (g : Roots) (c : ℕ → ℕ) (s : Finset ℕ) (hp : ∀ k ∈ s, 0 < c k) :
    levelLog g (∏ k ∈ s,c k : ℕ) = ∑ k ∈ s,levelLog g (c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [levelLog]
  | @insert a s fresh ih =>
    have h := fun k (hk : k ∈ s) => hp k (mem_insert_of_mem hk)
    have h1 : 0<(c a : ℝ) := by exact_mod_cast hp a (mem_insert_self ..)
    have h2 : 0<((∏ k ∈ s,c k : ℕ):ℝ) := by exact_mod_cast Finset.prod_pos h
    rw [prod_insert fresh,Nat.cast_mul,sum_insert fresh]
    change Real.log ((c a:ℝ)*(∏ k ∈ s,c k : ℕ))/Real.log g.L=_
    rw [Real.log_mul h1.ne' h2.ne',add_div]
    exact congrArg (levelLog g (c a)+·) (ih h)

theorem log_from_hit (g : Roots) (acc : Accurate g) (pre odd even : Finset ℕ)
    (hp : ∀ a∈pre,0<a) (o : Bool) (t : ℕ)
    (hit : (∏a∈pre,a)*(∏k∈odd,value false k)*(∏k∈even,value true k)=value o t) :
    (∑a∈pre,levelLog g a)+(odd.card:ℝ)*levelLog g (amp false g.L)+
    (even.card:ℝ)*levelLog g (amp true g.L)-levelLog g (amp o g.L)+
    (∑k∈odd,error g false k)+(∑k∈even,error g true k)-error g o t =
    (t:ℝ)-(∑k∈odd,(k:ℝ))-(∑k∈even,(k:ℝ)) := by
  have po := fun e k => level_value_pos g acc e k
  have p1 : (∏a∈pre,a : ℕ) ≠ 0 := (prod_pos hp).ne'
  have p2 : (∏k∈odd,value false k : ℕ) ≠ 0 := (prod_pos (fun k _ => po false k)).ne'
  have p3 : (∏k∈even,value true k : ℕ) ≠ 0 := (prod_pos (fun k _ => po true k)).ne'
  have mulLog (v w : ℕ) (hv : v≠0) (hw : w≠0) :
      levelLog g (v*w : ℕ)=levelLog g v+levelLog g w := by
    simp [levelLog,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hv) (Nat.cast_ne_zero.mpr hw),add_div]
  have eq := congrArg (fun z : ℕ => levelLog g z) hit
  rw [mulLog _ _ (mul_ne_zero p1 p2) p3,mulLog _ _ p1 p2,log_product g (fun k => k) pre hp,
    log_product g _ odd (fun k _ => po false k),log_product g _ even (fun k _ => po true k)] at eq
  dsimp only [error]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

theorem uniform_phase (g : Roots) (acc : Accurate g) (pre odd even : Finset ℕ)
    (hp : ∀ a∈pre,0<a) (o : Bool) (t K : ℕ) (ho : ∀ k∈odd,K≤k) (he : ∀ k∈even,K≤k)
    (ht : K≤t)
    (hit : (∏a∈pre,a)*(∏k∈odd,value false k)*(∏k∈even,value true k)=value o t) :
    ∃ j : ℤ, |(∑a∈pre,levelLog g a)+(odd.card:ℝ)*levelLog g (amp false g.L)+
      (even.card:ℝ)*levelLog g (amp true g.L)-levelLog g (amp o g.L)-(j:ℝ)| ≤
      (1/90:ℝ)*(1/2:ℝ)^K := by
  refine ⟨(t:ℤ)-(∑k∈odd,(k:ℤ))-(∑k∈even,(k:ℤ)),?_⟩
  push_cast
  have eq := log_from_hit g acc pre odd even hp o t hit
  have h1 := abs_le.mp (sum_error g acc false odd K ho)
  have h2 := abs_le.mp (sum_error g acc true even K he)
  have h3 := abs_le.mp (level_error g acc o t)
  have h4 := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) ht
  apply abs_le.mpr; constructor <;> linarith

end Barker065026
namespace Barker065026
open Finset

theorem calibrated : ∃ g : Roots, Accurate g ∧ ((3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  obtain ⟨g,l,m,n⟩ := precise_roots
  have h1 := amp_bound_L g l
  have h2 := amp_bound_M g m
  have h3 := amp_bound_N g n
  refine ⟨g,accurate_of_sharp g ?_ ?_ ?_ ?_,l⟩
  · constructor <;> linarith [h1.1.1,h1.2.1]
  · exact ⟨abs_le.mpr (by simpa using h2.1),abs_le.mpr (by simpa using h2.2)⟩
  · exact ⟨abs_le.mpr (by simpa using h3.1),abs_le.mpr (by simpa using h3.2)⟩
  · linarith [l.1,m.1]

end Barker065026
open Barker065026 Finset

theorem OMA.solution : OMA.R_oeis_a065026_R2.H2 := by
  obtain ⟨g,acc,root⟩ := calibrated
  refine ⟨g.L,⟨g.large.1,g.large.2,g.rootL⟩,?_⟩
  intro lg A B K t q o e ht ho he hit
  change B*(∏i∈o,value false i)*(∏i∈e,value true i)=value q t at hit
  have pos : 0<B := by
    by_contra! small
    have bz : B=0 := by omega
    have vpos := level_value_pos g acc q t
    simp [bz] at hit; omega
  have hh : (∏a∈({B} : Finset ℕ),a)*(∏i∈o,value false i)*(∏i∈e,value true i)=value q t := by simpa using hit
  obtain ⟨j,hj⟩ := uniform_phase g acc {B} o e (by simpa) q t K ho he ht hh
  refine ⟨j,?_⟩
  change |levelLog g B+(o.card:ℝ)*levelLog g (amp false g.L)+(e.card:ℝ)*levelLog g (amp true g.L)-
    levelLog g (amp q g.L)-(j:ℝ)| ≤ (1/90:ℝ)*(1/2:ℝ)^K
  simpa using hj
