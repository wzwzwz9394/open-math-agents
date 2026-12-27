import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2
import Mathlib

/-!
Elementary two-window rough-number and prime bounds for Erdős 542 (`t ≥ 20`).

The two-window and §3.5 exponential-decay strategy is motivated by He and Yang
(Zenodo 10.5281/zenodo.25392123). All prime and rough-number estimates are
proved independently here from elementary methods with no appeal to the prime
number theorem or external numerical tables:
- The witness uses 530 constant cells followed by an exponential tail.
- Grouped Diamond-Erdős factorial weights for M = 3618 are kernel-certified through 400000.
- The Mertens constant is identified via the real Euler product and explicit Abel summation.
- The two windows use first moments of rough reciprocal sums and comparison curves with explicit primitives.
-/
open ArithmeticFunction (vonMangoldt)
section
/- The decreasing envelope. Heights are millionths and widths are hundredths.
   Arguments of stair and area are distances from the current left endpoint. -/
noncomputable section
open Finset Real
namespace H2Proof

def rate : ℝ := 83391/50000
def ht (n:ℕ) : ℝ := (n:ℝ)/1000000
def amp : ℝ := ht 49207
def rho : ℝ := 27797/50000
def budget : ℝ := 1230533739209/2084775000000

def sorted : List ℕ → ℕ → Bool
  | [],u => decide (49207 ≤ u)
  | h::t,u => decide (h ≤ u) && sorted t h

def stair : List ℕ → ℝ → ℝ
  | [],x => amp*exp (-(rate*x))
  | h::t,x => if x < 1/100 then ht h else stair t (x-1/100)

def area : List ℕ → ℝ → ℝ
  | [],x => amp/rate*(1-exp (-(rate*x)))
  | h::t,x => if x < 1/100 then ht h*x else ht h/100+area t (x-1/100)

lemma ht_mono {a b:ℕ} (h : a ≤ b) : ht a ≤ ht b := by
  unfold ht
  gcongr

lemma ht_pos (a:ℕ) : 0 ≤ ht a := by unfold ht; positivity
lemma rate_pos : 0 < rate := by unfold rate; norm_num
lemma amp_pos : 0 < amp := by unfold amp ht; norm_num

lemma stair_bounds {t : List ℕ} {u:ℕ} (ok : sorted t u = true) {x:ℝ} (hx : 0 ≤ x) :
    0 ≤ stair t x ∧ stair t x ≤ ht u := by
  induction t generalizing x u with
  | nil =>
    simp only [sorted,decide_eq_true_eq] at ok
    rw [stair]
    have h : exp (-(rate*x)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg rate_pos.le hx))
    exact ⟨mul_nonneg amp_pos.le (exp_pos _).le,(mul_le_of_le_one_right amp_pos.le h).trans (ht_mono ok)⟩
  | cons a t ih =>
    simp only [sorted,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [stair]
    split
    · exact ⟨ht_pos _,ht_mono ok.1⟩
    · have hi := ih ok.2 (show 0 ≤ x-1/100 by linarith)
      exact ⟨hi.1,hi.2.trans (ht_mono ok.1)⟩

lemma area_zero (t : List ℕ) : area t 0 = 0 := by
  cases t <;> norm_num [area]

lemma area_cap (t : List ℕ) (x:ℝ) :
    area t x ≤ ht t.sum/100+amp/rate := by
  induction t generalizing x with
  | nil =>
    have h := mul_nonneg (div_nonneg amp_pos.le rate_pos.le) (exp_pos (-(rate*x))).le
    simp only [area,List.sum_nil,ht,Nat.cast_zero,zero_div,zero_add]
    linarith
  | cons a t ih =>
    have he : ht (a::t).sum = ht a+ht t.sum := by simp [ht,add_div]
    rw [area,he]
    split
    · rename_i h
      linarith [mul_le_mul_of_nonneg_left h.le (ht_pos a),ht_pos t.sum,
        div_nonneg amp_pos.le rate_pos.le]
    · linarith [ih (x-1/100)]

lemma stair_pair {t : List ℕ} {u:ℕ} (ok : sorted t u = true) {x y:ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    stair t y ≤ stair t x ∧ stair t y*(y-x) ≤ area t y-area t x := by
  induction t generalizing x y u with
  | nil =>
    have hr := rate_pos
    have ha := amp_pos
    simp only [stair,area]
    constructor
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hxy hr.le))) ha.le
    · have h := mul_le_mul_of_nonneg_left (add_one_le_exp (rate*(y-x)))
        (mul_nonneg (div_nonneg ha.le hr.le) (exp_pos (-(rate*y))).le)
      rw [mul_assoc (amp/rate) (exp _) (exp _),← exp_add,
        show -(rate*y)+rate*(y-x) = -(rate*x) by ring] at h
      field_simp at h ⊢
      linarith
  | cons a t ih =>
    simp only [sorted,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [stair,area]
    by_cases hy : y < 1/100
    · rw [if_pos hy,if_pos hy,if_pos (lt_of_le_of_lt hxy hy),if_pos (lt_of_le_of_lt hxy hy)]
      exact ⟨le_rfl,by linarith⟩
    rw [if_neg hy,if_neg hy]
    have hy' : 0 ≤ y-1/100 := by linarith
    by_cases h : x < 1/100
    · rw [if_pos h,if_pos h]
      have h1 := (stair_bounds ok.2 hy').2
      have h2 := (ih ok.2 le_rfl hy').2
      rw [area_zero,sub_zero,sub_zero] at h2
      exact ⟨h1,by linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.le)]⟩
    rw [if_neg h,if_neg h]
    have hi := ih ok.2 (show 0 ≤ x-1/100 by linarith) (sub_le_sub_right hxy (1/100))
    exact ⟨hi.1,by linarith [hi.2]⟩

lemma stair_sum {t : List ℕ} {u:ℕ} (ok : sorted t u = true)
    (k:ℕ) (x : Fin (k+1) → ℝ) (mono : StrictMono x) (x0 : x 0 = 1) :
    (∑ i : Fin k,stair t (x i.succ-1)*(x i.succ-x i.castSucc)) ≤
      ht t.sum/100+amp/rate := by
  let F (i : Fin (k+1)) := area t (x i-1)
  have hz : F 0 = 0 := by simp [F,x0,area_zero]
  have h1 := Fin.sum_univ_castSucc F
  have h2 := Fin.sum_univ_succ F
  calc
    _ ≤ ∑ i : Fin k,(F i.succ-F i.castSucc) := by
      apply sum_le_sum
      intro i _
      have ha : 1 ≤ x i.castSucc := by rw [← x0]; exact mono.monotone (Fin.zero_le _)
      have hb := mono (Fin.castSucc_lt_succ (i := i))
      simpa only [sub_sub_sub_cancel_right] using
        (stair_pair ok (sub_nonneg.mpr ha) (sub_le_sub_right hb.le 1)).2
    _ = F (Fin.last k) := by rw [sum_sub_distrib]; linarith
    _ ≤ _ := area_cap t _

end H2Proof
end
end

section
noncomputable section
open Finset Real
namespace H2Proof

set_option maxRecDepth 4000 in
def grid : List ℕ :=
  [ 875177,860834,847652,835446,824065,813386,803304,793090,774615,756708,739317,722398,
    705911,689825,674111,658747,643710,628983,614550,600398,586514,572887,559508,546366,
    533454,520764,508289,496024,483960,472093,460418,448929,437622,426492,415534,404744,
    394119,383653,373345,363190,353185,343324,333608,324031,314593,305286,296111,287065,
    278144,269346,260668,252109,243665,235334,227114,219003,210998,203098,195300,187603,
    180004,172503,165095,157781,150559,143425,136381,129421,122547,115756,109048,102418,
    95869,89395,82999,76729,76729,76729,76729,76729,76729,76729,76729,76729,
    76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,
    76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,
    76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,
    76729,76729,76729,76729,76729,76729,76729,76729,76729,76729,56978,56978,
    56978,56978,56978,56978,56978,56978,56978,56977,56976,56973,56969,56964,
    56958,56951,56943,56935,56925,56914,56903,56891,56878,56864,56849,56834,
    56818,56801,56784,56766,56747,56727,56707,56687,56666,56644,56622,56599,
    56576,56552,56528,56503,56478,56452,56426,56399,56372,56345,56317,56289,
    56261,56232,56203,56173,56143,56113,56083,56052,56021,55990,55958,55926,
    55894,55862,55829,55796,55763,55730,55701,55701,55701,55701,55701,55701,
    55701,55701,55701,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,49436,
    49436,49436,49436,49436,49436,49436,49435,49435,49435,49434,49434,49433,
    49433,49432,49431,49431,49430,49430,49429,49429,49428,49428,49427,49427,
    49427,49426,49426,49425,49425,49424,49424,49424,49423,49423,49423,49422,
    49422,49422,49421,49421,49421,49420,49420,49420,49420,49419,49419,49419,
    49419,49418,49418,49418,49418,49418,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,49417,
    49417,49417 ]

set_option maxRecDepth 4000 in
private def grid_data_pf : PLift (sorted grid 875177 = true ∧ grid.sum = 56074396 ∧ grid.length = 530) :=
  ⟨by decide +kernel⟩

lemma grid_data : sorted grid 875177 = true ∧ grid.sum = 56074396 ∧ grid.length = 530 :=
  grid_data_pf.down

def envelope (s:ℝ) : ℝ := stair grid (s-1)

lemma profile_valid :
    0 < rho ∧ budget < 1 ∧ (313/1000:ℝ) ≤ log 4*rho*(1-budget) ∧
    (∀ s:ℝ,1 ≤ s → 0 ≤ envelope s) ∧
    (∀ a b:ℝ,1 ≤ a → a ≤ b → envelope b ≤ envelope a) ∧
    envelope 1 ≤ 1 ∧
    (∀ (k:ℕ) (x : Fin (k+1) → ℝ),StrictMono x → x 0 = 1 →
      (∑ i : Fin k,envelope (x i.succ)*(x i.succ-x i.castSucc)) ≤ budget) := by
  obtain ⟨ok,tot,_⟩ := grid_data
  refine ⟨by norm_num [rho],by norm_num [budget], ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    unfold rho budget
    linarith [log_two_gt_d9]
  · exact fun _ hs => (stair_bounds ok (sub_nonneg.mpr hs)).1
  · exact fun _ _ ha hab => (stair_pair ok (sub_nonneg.mpr ha) (sub_le_sub_right hab 1)).1
  · exact (stair_bounds ok (sub_nonneg.mpr (le_refl (1:ℝ)))).2.trans (by norm_num [ht])
  · intro k x hx x0
    apply (stair_sum ok k x hx x0).trans
    rw [tot]
    norm_num [ht,budget,rate,amp]

lemma stair_tail (l : List ℕ) {x:ℝ} (hx : (l.length:ℝ)/100 ≤ x) :
    stair l x = amp*exp (-(rate*(x-l.length/100))) := by
  induction l generalizing x with
  | nil => simp [stair]
  | cons a l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hx ⊢
    rw [stair,if_neg (show ¬ x < 1/100 by linarith [(Nat.cast_nonneg (α := ℝ) l.length)]),
      ih (by linarith)]
    ring_nf

lemma stair_cell (l : List ℕ) {j:ℕ} (hj : j < l.length) {x:ℝ}
    (hx : (j:ℝ)/100 ≤ x) (hy : x < ((j:ℝ)+1)/100) :
    stair l x = ht l[j] := by
  induction l generalizing j x with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simp only [Nat.cast_zero,zero_add] at hy; rw [stair,if_pos hy]; rfl
    | succ j =>
      push_cast at hx hy
      have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
      rw [stair,if_neg (show ¬ x < 1/100 by linarith [Nat.cast_nonneg (α := ℝ) j])]
      exact ih hj' (by linarith) (by linarith)

lemma envelope_tail {s:ℝ} (hs : 63/10 ≤ s) :
    envelope s = amp*exp (-(rate*(s-63/10))) := by
  have hl := grid_data.2.2
  rw [envelope,stair_tail grid (by rw [hl]; push_cast; linarith),hl]
  push_cast
  ring_nf

lemma cell_at {s:ℝ} (hs : 1 ≤ s) (hu : s < 63/10) :
    ∃ j:ℕ, ∃ hj : j < grid.length,
      1+(j:ℝ)/100 ≤ s ∧ s < 1+((j:ℝ)+1)/100 ∧ envelope s = ht grid[j] := by
  let j := ⌊100*(s-1)⌋₊
  have ha : (j:ℝ) ≤ 100*(s-1) := Nat.floor_le (by linarith)
  have hb : 100*(s-1) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < grid.length := by
    rw [grid_data.2.2]
    exact_mod_cast (show (j:ℝ) < 530 by linarith)
  exact ⟨j,hj,by linarith,by linarith,stair_cell _ hj (by linarith) (by linarith)⟩

set_option maxHeartbeats 800000 in
lemma exp_at_cut : 365802/10 ≤ exp (rate*(63/10)) := by
  have h : (166074:ℝ)/100000 ≤ exp (507266/1000000) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 507266/1000000) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show rate*(63/10) = (10:ℕ)*(1:ℝ)+507266/1000000 by norm_num [rate],
    exp_add,exp_nat_mul]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10) h
    (by norm_num) (by positivity))
  norm_num

end H2Proof
end
end

section
noncomputable section
open Finset Real
namespace H2Proof

def den (n:ℕ) : ℝ := ∏ p ∈ (Icc 1 n).filter Nat.Prime,(1-(1:ℝ)/p)
def rough (n m:ℕ) : Prop := 2 ≤ m ∧ ∀ p:ℕ,p.Prime → p ∣ m → n < p

open scoped Classical in
def mass (n:ℕ) (z:ℝ) : ℝ :=
  ∑ m ∈ (Ioc ⌊exp z/4⌋₊ ⌊exp z⌋₊).filter (rough n),(1:ℝ)/m

def D (n:ℕ) (z:ℝ) := mass n z/(log 4*den n)-1
def U (n:ℕ) (z:ℝ) := z*den n/(3/5)
def major (u:ℝ) := 1800*exp (-(9/5*u))

lemma log4_bounds : 1.38629436 < log 4 ∧ log 4 < 1.38629437 := by
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

lemma den_pos (n:ℕ) : 0 < den n := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

lemma den_le (n:ℕ) : den n ≤ 1 := by
  exact prod_le_one (fun p hp => by
    have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h.le))
    (fun p _ => sub_le_self _ (by positivity))

lemma den_step {n:ℕ} (hp : (n+1).Prime) :
    den (n+1) = (1-1/((n:ℝ)+1))*den n := by
  have e : (Icc 1 (n+1)).filter Nat.Prime = insert (n+1) ((Icc 1 n).filter Nat.Prime) := by
    ext i
    simp only [mem_insert,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      rcases eq_or_lt_of_le h2 with h|h
      · exact .inl h
      · exact .inr ⟨⟨h1,by omega⟩,h3⟩
    · rintro (rfl|⟨⟨h1,h2⟩,h3⟩)
      · exact ⟨⟨by omega,le_rfl⟩,hp⟩
      · exact ⟨⟨h1,by omega⟩,h3⟩
  rw [den,e,prod_insert (by simp),Nat.cast_add,Nat.cast_one]; rfl

lemma flat {n:ℕ} (hp : ¬(n+1).Prime) :
    den (n+1) = den n ∧ ∀ z,mass (n+1) z = mass n z := by
  classical
  have e : (Icc 1 (n+1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext i
    simp only [mem_filter,mem_Icc]
    have ne (h : i.Prime) : i ≠ n+1 := by rintro rfl; contradiction
    constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨h1,by have := ne h3; omega⟩,h3⟩
  refine ⟨by rw [den,e]; rfl, ?_⟩
  intro z
  have he : rough (n+1) = rough n := by
    funext m
    apply propext
    constructor
    · exact fun h => ⟨h.1,fun p a b => Nat.lt_trans (Nat.lt_succ_self _) (h.2 p a b)⟩
    · intro h
      refine ⟨h.1,fun p a b => ?_⟩
      have := h.2 p a b
      have : p ≠ n+1 := by rintro rfl; contradiction
      omega
  simp only [mass,he]

lemma mem_win (m:ℕ) (z:ℝ) :
    m ∈ Ioc ⌊exp z/4⌋₊ ⌊exp z⌋₊ ↔ exp z/4 < m ∧ (m:ℝ) ≤ exp z := by
  rw [mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity)]

lemma mem_shift {p m:ℕ} (hp : p.Prime) (z:ℝ) :
    m ∈ Ioc ⌊exp (z-log p)/4⌋₊ ⌊exp (z-log p)⌋₊ ↔
      p*m ∈ Ioc ⌊exp z/4⌋₊ ⌊exp z⌋₊ := by
  have h : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [mem_win,mem_win,exp_sub,exp_log h,Nat.cast_mul,
    div_right_comm,div_lt_iff₀ h,le_div_iff₀ h,mul_comm (m:ℝ)]

lemma mass_step {n:ℕ} (hp : (n+1).Prime) {z:ℝ} (hz : log 4 ≤ z-log (n+1:ℕ)) :
    mass n z = mass (n+1) z+mass n (z-log (n+1:ℕ))/((n:ℝ)+1) := by
  classical
  let p := n+1
  let S (k:ℕ) (x:ℝ) := (Ioc ⌊exp x/4⌋₊ ⌊exp x⌋₊).filter (rough k)
  have ha : (S n z).filter (fun m => ¬ p ∣ m) = S (n+1) z := by
    ext m
    simp only [S,mem_filter,rough]
    constructor
    · rintro ⟨⟨hm,h2,h⟩,hn⟩
      refine ⟨hm,h2,fun q hq hd => ?_⟩
      have h' := h q hq hd
      have hne : q ≠ p := by rintro rfl; contradiction
      dsimp [p] at hne
      omega
    · rintro ⟨hm,h2,h⟩
      exact ⟨⟨hm,h2,fun q hq hd => Nat.lt_trans (Nat.lt_succ_self _) (h q hq hd)⟩,
        fun hd => lt_irrefl _ (h p hp hd)⟩
  have hb : (S n z).filter (fun m => p ∣ m) = (S n (z-log p)).image (p * ·) := by
    ext m
    simp only [S,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨hm,_,h⟩,d,rfl⟩
      have hw := (mem_shift hp z).mpr hm
      have h1 : 4 ≤ exp (z-log p) := (log_le_iff_le_exp (by norm_num)).mp hz
      have h2 : (1:ℝ) < d := by linarith [(mem_win _ _).mp hw |>.1]
      exact ⟨d, ⟨hw,by exact_mod_cast h2,
        fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p)⟩,rfl⟩
    · rintro ⟨d, ⟨hd,h2,h⟩,rfl⟩
      refine ⟨⟨(mem_shift hp z).mp hd,h2.trans (Nat.le_mul_of_pos_left d hp.pos),
        fun q hq hqd => ?_⟩,dvd_mul_right _ _⟩
      rcases hq.dvd_mul.mp hqd with hqp|hqd
      · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        exact he.symm ▸ Nat.lt_succ_self n
      · exact h q hq hqd
  change (∑ m ∈ S n z,(1:ℝ)/m) = (∑ m ∈ S (n+1) z,(1:ℝ)/m) +
    (∑ m ∈ S n (z-log p),(1:ℝ)/m)/((n:ℝ)+1)
  rw [← sum_filter_add_sum_filter_not (S n z) (fun m => p ∣ m),ha,hb,
    sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),add_comm,div_eq_mul_inv,sum_mul]
  congr 1
  apply sum_congr rfl
  intro m _
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]

end H2Proof
end
end

section
noncomputable section
open Finset Real
namespace H2Proof

lemma D_step {n:ℕ} (hp : (n+1).Prime) {z:ℝ} (hz : log 4 ≤ z-log (n+1:ℕ)) :
    (n:ℝ)*D (n+1) z = ((n:ℝ)+1)*D n z-D n (z-log (n+1:ℕ)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hp.one_lt; omega)
  have hl : 0 < log 4 := by linarith [log4_bounds.1]
  have hd := den_pos n
  unfold D
  rw [mass_step hp hz,den_step hp,show 1-1/((n:ℝ)+1) = n/((n:ℝ)+1) by field_simp; ring]
  field_simp
  ring

lemma exp_18 : exp (9/5) < 6055/1000 := by
  have h : 1221/1000 ≤ exp (1/5) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5) 4)
    norm_num [sum_range_succ,Nat.factorial]
  rw [show (9:ℝ)/5 = (1+1)-1/5 by norm_num,exp_sub,div_lt_iff₀ (exp_pos _),exp_add]
  have := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6055/1000)
  nlinarith [exp_one_lt_d9,exp_pos 1]

lemma major_pos (u:ℝ) : 0 < major u := by unfold major; positivity

lemma major_anti {u v:ℝ} (h : u ≤ v) : major v ≤ major u := by
  unfold major
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact exp_le_exp.mpr (by linarith)

lemma major_mul (u v:ℝ) :
    major (u-v) = exp (9/5*v)*major u := by
  unfold major
  rw [show -(9/5*(u-v)) = 9/5*v + -(9/5*u) by ring,exp_add]
  ring

lemma contract {r u v w:ℝ} (hr : 0 < r) (hu : 98/25 < u)
    (hv : r*v = (r+1)*u) (hw : v-1 ≤ w) :
    (r+1)*major v+major w ≤ r*major u := by
  have ht := add_one_le_exp (9/5*(v-u))
  have h : r+1+exp (9/5) ≤ r*exp (9/5*(v-u)) := by
    nlinarith [exp_18,mul_le_mul_of_nonneg_left ht hr.le]
  calc
    _ ≤ (r+1)*major v+major (v-1) := by gcongr; exact major_anti hw
    _ = (r+1+exp (9/5))*major v := by rw [major_mul v 1,mul_one]; ring
    _ ≤ (r*exp (9/5*(v-u)))*major v := mul_le_mul_of_nonneg_right h (major_pos _).le
    _ = _ := by rw [mul_assoc,← major_mul,sub_sub_cancel]

def PreBound : Prop := ∀ n:ℕ,5 ≤ n → (n+1).Prime → log (n+1:ℕ)*den n ≤ 3/5
def BaseBound : Prop := ∀ z:ℝ,0 < z → |D 5 z| ≤ major (U 5 z)
def SmallBound : Prop := ∀ n:ℕ,5 ≤ n → ∀ z:ℝ,0 < z →
  U n z ≤ 98/25 → |D n z| ≤ major (U n z)

lemma decay (pre : PreBound) (base : BaseBound) (small : SmallBound)
    (m:ℕ) (hm : 5 ≤ m) (z:ℝ) (hz : 0 < z) : |D m z| ≤ major (U m z) := by
  induction m,hm using Nat.le_induction generalizing z with
  | base => exact base _ hz
  | succ n hn ih =>
    by_cases hp : (n+1).Prime
    · by_cases hu : U (n+1) z ≤ 98/25
      · exact small _ (by omega) _ hz hu
      have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hv : (n:ℝ)*U n z = ((n:ℝ)+1)*U (n+1) z := by
        unfold U
        rw [den_step hp]
        field_simp
        ring
      have hu' : 98/25 < U (n+1) z := lt_of_not_ge hu
      have hv' : 98/25 < U n z := by nlinarith
      have hw : U n z-1 ≤ U n (z-log (n+1:ℕ)) := by
        unfold U
        linarith [pre n hn hp]
      have hs : log 4 ≤ z-log (n+1:ℕ) := by
        by_contra! h
        have ht := mul_le_mul_of_nonneg_right h.le (den_pos n).le
        have he := mul_le_of_le_one_right (by linarith [log4_bounds.1] : 0 ≤ log 4) (den_le n)
        unfold U at hw hv'
        linarith [log4_bounds.2]
      have hs' : 0 < z-log (n+1:ℕ) := by linarith [log4_bounds.1]
      apply le_of_mul_le_mul_left _ hn'
      conv_lhs => rw [← abs_of_pos hn',← abs_mul,D_step hp hs]
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_of_pos (by linarith : (0:ℝ) < n+1)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih z hz) (by positivity)) (ih _ hs')).trans
        (contract hn' hu' hv hw)
    · simp only [D,U,(flat hp).1,(flat hp).2]
      exact ih z hz

lemma tail_amplitude :
    1800*exp (-(rate*(63/10)))+3/100*exp (-(20*(63/10-1))) ≤ amp := by
  have h : 1000000 ≤ exp (20*(63/10-1)) := by
    calc
      _ ≤ (2:ℝ)^20 := by norm_num
      _ ≤ exp 1^20 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
      _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; norm_num
  rw [exp_neg,exp_neg,← one_div,← one_div]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by norm_num) exp_at_cut) (by norm_num : (0:ℝ) ≤ 1800))
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h)
    (by norm_num : (0:ℝ) ≤ 3/100))) ?_
  norm_num [amp,ht,one_div]

lemma tail_cost {s:ℝ} (hs : 63/10 ≤ s) :
    1800*exp (-(rate*s))+3/100*exp (-(20*(s-1))) ≤ envelope s := by
  rw [envelope_tail hs]
  apply le_trans _ (mul_le_mul_of_nonneg_right tail_amplitude (exp_pos _).le)
  rw [add_mul,mul_assoc,← exp_add,mul_assoc (3/100:ℝ),← exp_add,
    show -(rate*(63/10)) + -(rate*(s-63/10)) = -(rate*s) by ring]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  unfold rate
  linarith

lemma tail_windows (pre : PreBound) (base : BaseBound) (small : SmallBound)
    {n:ℕ} (hn : 5 ≤ n) {t s:ℝ} (ht : 20 ≤ t) (hp : rho ≤ t*den n) (hs : 63/10 ≤ s) :
    D n (s*t) ≤ envelope s-3/100*exp (-(20*(s-1))) ∧
    -(2*envelope s) ≤ D n (s*t+log 4) := by
  have hs0 : 0 < s := by linarith
  have hz : 0 < s*t := mul_pos hs0 (by linarith)
  have hl : 0 < log 4 := by linarith [log4_bounds.1]
  have h (z:ℝ) (h : s*t ≤ z) : |D n z| ≤ 1800*exp (-(rate*s)) := by
    apply (decay pre base small n hn z (hz.trans_le h)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    unfold rate U
    unfold rho at hp
    linarith [mul_le_mul_of_nonneg_left hp hs0.le,mul_le_mul_of_nonneg_right h (den_pos n).le]
  have h1 := (abs_le.mp (h _ le_rfl)).2
  have h2 := (abs_le.mp (h _ (le_add_of_nonneg_right hl.le))).1
  have h3 := tail_cost hs
  constructor <;> linarith [exp_pos (-(20*(s-1))),exp_pos (-(rate*s))]

end H2Proof
end
end

section

noncomputable section
open Finset Real MeasureTheory
namespace H2Proof

def accum (w : ℕ → ℝ) (x:ℝ) := ∑ i ∈ Icc 0 ⌊x⌋₊,w i
def weighted (w : ℕ → ℝ) (x y:ℝ) := ∑ i ∈ Ioc ⌊x⌋₊ ⌊y⌋₊,(i:ℝ)⁻¹*w i

/-- Abel summation with an affine lower bound,retaining both endpoints. -/
lemma abel_lower (w : ℕ → ℝ) {a b c e:ℝ} (ha : 0 < a) (hab : a ≤ b)
    (lo : ∀ x ∈ Set.Icc a b,c*x-e ≤ accum w x) :
    c*(log b-log a)+(accum w b+e)/b-(accum w a+e)/a ≤ weighted w a b := by
  have ht (x:ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha.trans_le hx.1
  have hd (x:ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun t : ℝ => t⁻¹) (-(x^2)⁻¹) x := hasDerivAt_inv (ht x hx).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc a b) :=
      ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero _ (ht x hx).ne').neg
    exact hc.integrableOn_Icc.congr_fun (fun x hx => (hd x hx).deriv.symm) measurableSet_Icc
  let f := fun t : ℝ => -c*log t-e*t⁻¹
  let g := fun t : ℝ => -c*t⁻¹-e*(-(t^2)⁻¹)
  have hg : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (ht x hx).ne')).sub
      (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero _ (ht x hx).ne').neg)
  have hf (x:ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt f (g x) x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ((hasDerivAt_log (ht x hx).ne').const_mul (-c)).sub ((hd x hx).const_mul e)
  have he : (∫ t in Set.Ioc a b,g t) = f b-f a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab]))
  have key : (∫ x in Set.Ioc a b,deriv (fun t : ℝ => t⁻¹) x*accum w x) ≤ f b-f a := by
    rw [← he]
    refine setIntegral_mono_on
      ((integrableOn_mul_sum_Icc w (m := 0) ha.le hi).mono_set Set.Ioc_subset_Icc_self)
      (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
    intro x hx
    have hx' := Set.Ioc_subset_Icc_self hx
    have hx0 := ht x hx'
    rw [(hd x hx').deriv]
    calc
      _ ≤ -(x^2)⁻¹*(c*x-e) :=
        mul_le_mul_of_nonpos_left (lo x hx') (neg_nonpos.mpr (by positivity))
      _ = g x := by unfold g; field_simp; ring
  have heq : weighted w a b = b⁻¹*accum w b-a⁻¹*accum w a -
      ∫ x in Set.Ioc a b,deriv (fun t : ℝ => t⁻¹) x*accum w x :=
    sum_mul_eq_sub_sub_integral_mul w ha.le hab (fun x hx => (hd x hx).differentiableAt) hi
  rw [heq,div_eq_mul_inv,div_eq_mul_inv]
  unfold f at key
  linarith

lemma abel_upper (w : ℕ → ℝ) {a b c e:ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hi : ∀ x ∈ Set.Icc a b,accum w x ≤ c*x+e) :
    weighted w a b ≤ c*(log b-log a)+(accum w b-e)/b-(accum w a-e)/a := by
  have aux (x:ℝ) : accum (-w) x = -accum w x := by simp [accum]
  have h := abel_lower (-w) (c := -c) (e := e) ha hab (fun x hx => by rw [aux]; linarith [hi x hx])
  have hw : weighted (-w) a b = -weighted w a b := by simp [weighted]
  rw [aux,aux,hw] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end H2Proof
end
end

section
noncomputable section
open Finset Real
namespace H2Proof

def ind (n i:ℕ) := if n < i then (1:ℝ) else 0

lemma accum_one (x:ℝ) : accum (ind 1) x = ((⌊x⌋₊-1:ℕ):ℝ) := by
  rw [accum]
  simp only [ind,← sum_filter]
  have h : (Icc 0 ⌊x⌋₊).filter (fun i => 1 < i) = Ioc 1 ⌊x⌋₊ := by
    ext; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
  rw [h,sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]

lemma accum_one_bounds {x:ℝ} (hx : 0 ≤ x) :
    x-2 ≤ accum (ind 1) x ∧ accum (ind 1) x ≤ x := by
  rw [accum_one]
  refine ⟨?_,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hx)⟩
  have h : (⌊x⌋₊:ℝ) ≤ ((⌊x⌋₊-1:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : ⌊x⌋₊ ≤ ⌊x⌋₊-1+1)
  linarith [Nat.lt_floor_add_one x]

lemma mass_one (z:ℝ) :
    mass 1 z = weighted (ind 1) (exp z/4) (exp z) := by
  classical
  rw [mass,sum_filter,weighted]
  apply sum_congr rfl
  intro i _
  have h : rough 1 i ↔ 1 < i := ⟨fun h => h.1,fun h => ⟨h,fun _ hp _ => hp.one_lt⟩⟩
  simp [ind,h,one_div]

lemma rough_mass_pos (n:ℕ) (z:ℝ) : 0 ≤ mass n z := by
  unfold mass
  exact sum_nonneg fun _ _ => by positivity

lemma rough_mass_le (n:ℕ) (z:ℝ) : mass n z ≤ mass 1 z := by
  classical
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,h.1,fun _ hp _ => hp.one_lt⟩

lemma mass_one_err (z:ℝ) :
    |mass 1 z-log 4| ≤ 8/exp z := by
  have ha : 0 < exp z/4 := by positivity
  have hab : exp z/4 ≤ exp z := by linarith [exp_pos z]
  have hl := abel_lower (ind 1) (c := 1) (e := 2) ha hab
    (fun x hx => by simpa using (accum_one_bounds (ha.le.trans hx.1)).1)
  have hu := abel_upper (ind 1) (c := 1) (e := 0) ha hab
    (fun x hx => by simpa using (accum_one_bounds (ha.le.trans hx.1)).2)
  have ha' := accum_one_bounds ha.le
  have hb := accum_one_bounds (exp_pos z).le
  rw [log_div (exp_pos z).ne' (by norm_num)] at hl hu
  rw [mass_one,abs_le]
  have hz := exp_pos z
  field_simp at hl hu ⊢
  constructor <;> linarith

def Discrepancy (n:ℕ) (c:ℝ) : Prop :=
  ∀ z:ℝ, |mass n z-log 4*den n| ≤ c/exp z

lemma discrepancy_step {n:ℕ} {c:ℝ} (hp : (n+1).Prime)
    (hc : 4*((n:ℝ)+1)*log 4+8 ≤ 2*c) (h : Discrepancy n c) :
    Discrepancy (n+1) (2*c) := by
  intro z
  have hpn : 0 < (n:ℝ)+1 := by positivity
  have hlog : 0 < log 4 := by linarith [log4_bounds.1]
  by_cases hz : log 4 ≤ z-log (n+1:ℕ)
  · have h1 := h z
    have h2 := div_le_div_of_nonneg_right (h (z-log (n+1:ℕ))) hpn.le
    have eq : mass (n+1) z-log 4*den (n+1) =
        (mass n z-log 4*den n) -
        ((mass n (z-log (n+1:ℕ))-log 4*den n)/((n:ℝ)+1)) := by
      rw [den_step hp,mass_step hp hz]
      ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos hpn]
    apply (add_le_add h1 h2).trans
    rw [exp_sub,exp_log (by positivity),Nat.cast_add,Nat.cast_one]
    have hz0 := exp_pos z
    field_simp
    linarith
  · have hlt : exp z ≤ 4*((n:ℝ)+1) := by
      rw [← exp_log (by positivity : (0:ℝ)<4),← exp_log hpn,← exp_add,exp_le_exp]
      push_cast at hz
      linarith
    have hle : log 4+8/exp z ≤ 2*c/exp z := by
      have := mul_le_mul_of_nonneg_right hlt hlog.le
      have hz0 := exp_pos z
      field_simp
      linarith
    have hm := (rough_mass_le (n+1) z).trans
      (sub_le_iff_le_add'.mp (abs_le.mp (mass_one_err z)).2)
    have hd := mul_le_of_le_one_right hlog.le (den_le (n+1))
    have hd' := mul_pos hlog (den_pos (n+1))
    rw [abs_le]
    constructor <;> linarith [rough_mass_pos (n+1) z,show 0 < 8/exp z by positivity]

lemma den_one : den 1 = 1 := by
  rw [den,show (Icc 1 1).filter Nat.Prime = ∅ by decide,prod_empty]

lemma den_five : den 5 = 4/15 := by
  rw [den_step (n:=4) (by decide),(flat (n:=3) (by decide)).1,den_step (n:=2) (by decide),
    den_step (n:=1) (by decide),den_one]
  norm_num

lemma five_err : Discrepancy 5 96 := by
  have h1 : Discrepancy 1 12 := by
    intro z
    rw [den_one,mul_one]
    exact (mass_one_err z).trans (div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le)
  have h2 : Discrepancy 2 24 := by
    convert discrepancy_step (n:=1) (by decide) (by norm_num; linarith [log4_bounds.2]) h1 using 1
    norm_num
  have h3 : Discrepancy 3 48 := by
    convert discrepancy_step (n:=2) (by decide) (by norm_num; linarith [log4_bounds.2]) h2 using 1
    norm_num
  have h4 : Discrepancy 4 48 := by
    intro z
    rw [(flat (n:=3) (by decide)).1,(flat (n:=3) (by decide)).2]
    exact h3 z
  convert discrepancy_step (n:=4) (by decide) (by norm_num; linarith [log4_bounds.2]) h4 using 1
  norm_num

theorem base_bound : BaseBound := by
  intro z hz
  have h : 0 < log 4*den 5 := mul_pos (by linarith [log4_bounds.1]) (den_pos _)
  rw [D,div_sub_one h.ne',abs_div,abs_of_pos h,div_le_iff₀ h]
  apply (five_err z).trans
  rw [major,U,den_five,div_eq_mul_inv,← exp_neg]
  have he : exp (-z) ≤ exp (-(9/5*(z*(4/15)/(3/5)))) := by rw [exp_le_exp]; linarith
  have hp := exp_pos (-(9/5*(z*(4/15)/(3/5))))
  linarith [mul_le_mul_of_nonneg_left log4_bounds.1.le hp.le]

end H2Proof
end
end

section
noncomputable section
open Finset Real Chebyshev
namespace H2Proof

def LT : ℝ := 158348247/160000000
def UT : ℝ := 161706601/160000000

def PsiBounds : Prop :=
  (∀ x:ℝ,0 ≤ x → psi x ≤ 112/100*x) ∧
  (∀ x:ℝ,exp 20 ≤ x → LT*x ≤ psi x ∧ psi x ≤ UT*x)

lemma exp_10_low : 21900 ≤ exp 10 := by
  rw [show (10:ℝ) = (10:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10)

lemma exp_20_low : 480000000 ≤ exp 20 := by
  rw [show (20:ℝ) = (20:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 20)

/-- Mathlib's three-term prime-power bound eliminates the sum over exponents. -/
lemma theta_interval (cheb : PsiBounds) {x:ℝ} (hx : exp 20 ≤ x) :
    (LT-12/100000)*x ≤ theta x ∧ theta x ≤ UT*x := by
  refine ⟨?_,(theta_le_psi x).trans (cheb.2 x hx).2⟩
  have hx0 := (exp_pos 20).trans_le hx
  have ht : 20 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have h (a:ℝ) (c:ℝ) (hc : 0 < c) (hl : c ≤ exp (log x*(1-a))) :
      psi (x^a) ≤ 112/100*(x/c) := by
    apply (cheb.1 _ (rpow_nonneg hx0.le a)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [le_div_iff₀ hc,rpow_def_of_pos hx0]
    exact (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans_eq
      (by rw [← exp_add,show log x*a+log x*(1-a) = log x by ring,exp_log hx0])
  have h2 := h 2⁻¹ 21900 (by norm_num)
    (exp_10_low.trans (exp_le_exp.mpr (by linarith)))
  have he : 100000 ≤ exp 12 := by
    rw [show (12:ℝ) = 10+1+1 by norm_num,exp_add,exp_add]
    exact le_trans (by norm_num) (mul_le_mul
      (mul_le_mul exp_10_low exp_one_gt_d9.le (by norm_num) (by positivity))
      exp_one_gt_d9.le (by norm_num) (by positivity))
  have h3 := h 3⁻¹ 100000 (by norm_num) (he.trans (exp_le_exp.mpr (by linarith)))
  have h5 := h 5⁻¹ 100000 (by norm_num) (he.trans (exp_le_exp.mpr (by linarith)))
  linarith [psi_sub_theta_le_psi_add_psi_add_psi x,(cheb.2 x hx).1]

def primeWeight (p:ℕ) := if p.Prime then log p else 0

lemma prime_accum (x:ℝ) : accum primeWeight x = theta x := by
  simp only [theta_eq_sum_Icc,sum_filter,accum,primeWeight]

lemma prime_weighted (ch : PsiBounds) {x y:ℝ} (hx : exp 20 ≤ x) (hxy : x ≤ y) :
    (LT-12/100000)*(log y-log x)+(LT-12/100000)-UT ≤
       weighted primeWeight x y := by
  have hx0 := (exp_pos _).trans_le hx
  have h := abel_lower primeWeight (c := LT-12/100000) (e := 0) hx0 hxy
    (fun u hu => by rw [sub_zero,prime_accum]; exact (theta_interval ch (hx.trans hu.1)).1)
  rw [prime_accum,prime_accum,add_zero,add_zero] at h
  linarith [(le_div_iff₀ (hx0.trans_le hxy)).mpr (theta_interval ch (hx.trans hxy)).1,
    (div_le_iff₀ hx0).mpr (theta_interval ch hx).2]

lemma prime_window (ch : PsiBounds) {t:ℝ} (ht : 20 ≤ t) :
    (126/100:ℝ) ≤ t*(∑ p ∈ (Ioc ⌊exp t⌋₊ ⌊4*exp t⌋₊).filter Nat.Prime,(1:ℝ)/p) := by
  have hx : exp 20 ≤ exp t := exp_le_exp.mpr ht
  have hxy : exp t ≤ 4*exp t := by linarith [exp_pos t]
  let S := (Ioc ⌊exp t⌋₊ ⌊4*exp t⌋₊).filter Nat.Prime
  let R := ∑ p ∈ S,(1:ℝ)/p
  have h : weighted primeWeight (exp t) (4*exp t) ≤ (t+log 4)*R := by
    unfold weighted
    have e : ∑ p ∈ Ioc ⌊exp t⌋₊ ⌊4*exp t⌋₊,(p:ℝ)⁻¹*primeWeight p =
        ∑ p ∈ S,(p:ℝ)⁻¹*log p := by
      simp only [S,sum_filter,primeWeight,mul_ite,mul_zero]
    rw [e]
    unfold R
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    have hpp : (0:ℝ)<p := by exact_mod_cast hp2.pos
    have hpl := (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 4*exp t)).mp (mem_Ioc.mp hp1).2
    have hl := log_le_log hpp hpl
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
    rw [one_div,mul_comm (t+log 4)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h' := (prime_weighted ch hx hxy).trans h
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h'
  have hr : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have hs : 1.35 ≤ (t+log 4)*R := by
    unfold LT UT at h'
    linarith [log4_bounds.1]
  change _ ≤ t*R
  linarith [mul_le_mul_of_nonneg_right ht hr,mul_le_mul_of_nonneg_right log4_bounds.2.le hr]

end H2Proof
end
end

section
noncomputable section
open Finset Real
namespace H2Proof

lemma den_anti : Antitone den := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases hp : (n+1).Prime
  · rw [den_step hp]
    exact mul_le_of_le_one_left (den_pos n).le (sub_le_self _ (by positivity))
  · exact (flat hp).1.le

lemma mass_anti {k n:ℕ} (h : k ≤ n) (z:ℝ) : mass n z ≤ mass k z := by
  classical
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro m hm
  obtain ⟨hm,h2,hr⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm,h2,fun p hp hd => h.trans_lt (hr p hp hd)⟩

lemma mass_empty {n:ℕ} {z:ℝ} (h : exp z < (n:ℝ)+1) : mass n z = 0 := by
  classical
  apply sum_eq_zero
  intro m hm
  obtain ⟨hm,h2,hr⟩ := mem_filter.mp hm
  have hpm := hr m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  have hmn : (n:ℝ)+1 ≤ m := by
    exact_mod_cast (show n+1 ≤ m from hpm.trans_le (Nat.minFac_le (by omega : 0 < m)))
  linarith [(mem_win m z).mp hm |>.2]

lemma flat_discr {n:ℕ} {c:ℝ} (hp : ¬(n+1).Prime) (h : Discrepancy n c) :
    Discrepancy (n+1) c := by
  intro z
  rw [(flat hp).1,(flat hp).2]
  exact h z

set_option maxHeartbeats 1500000 in
lemma den_small : 0.15 < den 13 ∧ den 13 ≤ 0.192 ∧
    0.10 < den 23 ∧ den 23 ≤ 0.164 ∧ 0.08 < den 53 ∧ den 53 ≤ 0.137 := by
  simp only [den_step (n:=52) (by decide),
    (flat (n:=51) (by decide)).1,
    (flat (n:=50) (by decide)).1,
    (flat (n:=49) (by decide)).1,
    (flat (n:=48) (by decide)).1,
    (flat (n:=47) (by decide)).1,
    den_step (n:=46) (by decide),
    (flat (n:=45) (by decide)).1,
    (flat (n:=44) (by decide)).1,
    (flat (n:=43) (by decide)).1,
    den_step (n:=42) (by decide),
    (flat (n:=41) (by decide)).1,
    den_step (n:=40) (by decide),
    (flat (n:=39) (by decide)).1,
    (flat (n:=38) (by decide)).1,
    (flat (n:=37) (by decide)).1,
    den_step (n:=36) (by decide),
    (flat (n:=35) (by decide)).1,
    (flat (n:=34) (by decide)).1,
    (flat (n:=33) (by decide)).1,
    (flat (n:=32) (by decide)).1,
    (flat (n:=31) (by decide)).1,
    den_step (n:=30) (by decide),
    (flat (n:=29) (by decide)).1,
    den_step (n:=28) (by decide),
    (flat (n:=27) (by decide)).1,
    (flat (n:=26) (by decide)).1,
    (flat (n:=25) (by decide)).1,
    (flat (n:=24) (by decide)).1,
    (flat (n:=23) (by decide)).1,
    den_step (n:=22) (by decide),
    (flat (n:=21) (by decide)).1,
    (flat (n:=20) (by decide)).1,
    (flat (n:=19) (by decide)).1,
    den_step (n:=18) (by decide),
    (flat (n:=17) (by decide)).1,
    den_step (n:=16) (by decide),
    (flat (n:=15) (by decide)).1,
    (flat (n:=14) (by decide)).1,
    (flat (n:=13) (by decide)).1,
    den_step (n:=12) (by decide),
    (flat (n:=11) (by decide)).1,
    den_step (n:=10) (by decide),
    (flat (n:=9) (by decide)).1,
    (flat (n:=8) (by decide)).1,
    (flat (n:=7) (by decide)).1,
    den_step (n:=6) (by decide),
    (flat (n:=5) (by decide)).1,den_five]
  norm_num

set_option maxHeartbeats 1500000 in
lemma small_discr : Discrepancy 13 768 ∧ Discrepancy 23 6144 ∧ Discrepancy 53 786432 := by
  have h5 := five_err
  have h6 := flat_discr (n:=5) (by decide) h5
  have h7 : Discrepancy 7 192 := by
    convert discrepancy_step (n:=6) (by decide) (by norm_num; linarith [log4_bounds.2]) h6 using 1
    norm_num
  have h8 := flat_discr (n:=7) (by decide) h7
  have h9 := flat_discr (n:=8) (by decide) h8
  have h10 := flat_discr (n:=9) (by decide) h9
  have h11 : Discrepancy 11 384 := by
    convert discrepancy_step (n:=10) (by decide) (by norm_num; linarith [log4_bounds.2]) h10 using 1
    norm_num
  have h12 := flat_discr (n:=11) (by decide) h11
  have h13 : Discrepancy 13 768 := by
    convert discrepancy_step (n:=12) (by decide) (by norm_num; linarith [log4_bounds.2]) h12 using 1
    norm_num
  have h14 := flat_discr (n:=13) (by decide) h13
  have h15 := flat_discr (n:=14) (by decide) h14
  have h16 := flat_discr (n:=15) (by decide) h15
  have h17 : Discrepancy 17 1536 := by
    convert discrepancy_step (n:=16) (by decide) (by norm_num; linarith [log4_bounds.2]) h16 using 1
    norm_num
  have h18 := flat_discr (n:=17) (by decide) h17
  have h19 : Discrepancy 19 3072 := by
    convert discrepancy_step (n:=18) (by decide) (by norm_num; linarith [log4_bounds.2]) h18 using 1
    norm_num
  have h20 := flat_discr (n:=19) (by decide) h19
  have h21 := flat_discr (n:=20) (by decide) h20
  have h22 := flat_discr (n:=21) (by decide) h21
  have h23 : Discrepancy 23 6144 := by
    convert discrepancy_step (n:=22) (by decide) (by norm_num; linarith [log4_bounds.2]) h22 using 1
    norm_num
  have h24 := flat_discr (n:=23) (by decide) h23
  have h25 := flat_discr (n:=24) (by decide) h24
  have h26 := flat_discr (n:=25) (by decide) h25
  have h27 := flat_discr (n:=26) (by decide) h26
  have h28 := flat_discr (n:=27) (by decide) h27
  have h29 : Discrepancy 29 12288 := by
    convert discrepancy_step (n:=28) (by decide) (by norm_num; linarith [log4_bounds.2]) h28 using 1
    norm_num
  have h30 := flat_discr (n:=29) (by decide) h29
  have h31 : Discrepancy 31 24576 := by
    convert discrepancy_step (n:=30) (by decide) (by norm_num; linarith [log4_bounds.2]) h30 using 1
    norm_num
  have h32 := flat_discr (n:=31) (by decide) h31
  have h33 := flat_discr (n:=32) (by decide) h32
  have h34 := flat_discr (n:=33) (by decide) h33
  have h35 := flat_discr (n:=34) (by decide) h34
  have h36 := flat_discr (n:=35) (by decide) h35
  have h37 : Discrepancy 37 49152 := by
    convert discrepancy_step (n:=36) (by decide) (by norm_num; linarith [log4_bounds.2]) h36 using 1
    norm_num
  have h38 := flat_discr (n:=37) (by decide) h37
  have h39 := flat_discr (n:=38) (by decide) h38
  have h40 := flat_discr (n:=39) (by decide) h39
  have h41 : Discrepancy 41 98304 := by
    convert discrepancy_step (n:=40) (by decide) (by norm_num; linarith [log4_bounds.2]) h40 using 1
    norm_num
  have h42 := flat_discr (n:=41) (by decide) h41
  have h43 : Discrepancy 43 196608 := by
    convert discrepancy_step (n:=42) (by decide) (by norm_num; linarith [log4_bounds.2]) h42 using 1
    norm_num
  have h44 := flat_discr (n:=43) (by decide) h43
  have h45 := flat_discr (n:=44) (by decide) h44
  have h46 := flat_discr (n:=45) (by decide) h45
  have h47 : Discrepancy 47 393216 := by
    convert discrepancy_step (n:=46) (by decide) (by norm_num; linarith [log4_bounds.2]) h46 using 1
    norm_num
  have h48 := flat_discr (n:=47) (by decide) h47
  have h49 := flat_discr (n:=48) (by decide) h48
  have h50 := flat_discr (n:=49) (by decide) h49
  have h51 := flat_discr (n:=50) (by decide) h50
  have h52 := flat_discr (n:=51) (by decide) h51
  have h53 : Discrepancy 53 786432 := by
    convert discrepancy_step (n:=52) (by decide) (by norm_num; linarith [log4_bounds.2]) h52 using 1
    norm_num
  exact ⟨h13,h23,h53⟩

lemma exp_lower_nat (k:ℕ) {z:ℝ} (h : (k:ℝ) ≤ z) : (2.718:ℝ)^k ≤ exp z := by
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith [exp_one_gt_d9] : 2.718 ≤ exp 1) k).trans
  rw [← exp_nat_mul,mul_one]
  exact exp_le_exp.mpr h

lemma exp_upper_nat (k:ℕ) : exp (k:ℝ) ≤ (2.719:ℝ)^k := by
  simpa only [← exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.719) k

lemma major_lower {u a:ℝ} (_ha : 0 ≤ a) (h : a*exp (9/5*u) ≤ 1800) : a ≤ major u := by
  rw [major,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact h

lemma exp_slice {u a:ℝ} (k:ℕ) (ha : 0 ≤ a) {r:ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hu : 9/5*u ≤ k+r) (hc : a*(2.719^k*(1-r)⁻¹) ≤ 1800) : a ≤ major u := by
  apply major_lower ha
  apply le_trans _ hc
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hu).trans ?_) ha
  rw [exp_add]
  exact mul_le_mul (exp_upper_nat _) (by simpa only [one_div] using exp_bound_div_one_sub_of_interval hr hr1)
    (exp_pos _).le (by positivity)

lemma major_low {u:ℝ} (hu : u ≤ 11/5) : 32 ≤ major u := by
  apply exp_slice 4 (r := 0) <;> norm_num
  linarith
lemma major_mid {u:ℝ} (hu : u ≤ 29/10) : 8 ≤ major u := by
  apply exp_slice 5 (r := 22/100) <;> norm_num
  linarith
lemma major_high {u:ℝ} (hu : u ≤ 98/25) : 3/2 ≤ major u := by
  apply exp_slice 7 (r := 56/1000) <;> norm_num
  linarith

lemma small_apply {n:ℕ} {z c:ℝ} (hc : 1 ≤ c) (h : c ≤ major (U n z))
    (hb : mass n z ≤ (c+1)*(log 4*den n)) : |D n z| ≤ major (U n z) := by
  have h0 := mul_pos (show 0 < log 4 by linarith [log4_bounds.1]) (den_pos n)
  rw [D,abs_le]
  constructor
  · linarith [div_nonneg (rough_mass_pos n z) h0.le]
  · linarith [(div_le_iff₀ h0).mpr hb]

lemma mass_aux {n k:ℕ} {D0 d r C X z c:ℝ}
    (hk : k ≤ n) (he : Discrepancy k C) (hd : den k ≤ d) (hr : r ≤ den n)
    (hX : X ≤ exp z) (hx : 0 < X) (hC : 0 ≤ C) (hD : D0 ≤ log 4) (hc : 1 ≤ c)
    (hu : c ≤ major (U n z))
    (hr' : 0 ≤ (c+1)*r-d) (test : C/X ≤ D0*((c+1)*r-d)) :
    |D n z| ≤ major (U n z) := by
  apply small_apply hc hu
  have hlo : 0 < log 4 := by linarith [log4_bounds.1]
  have h1 := (abs_le.mp (he z)).2
  have h2 := (div_le_div_of_nonneg_left hC hx hX).trans
    (test.trans (mul_le_mul_of_nonneg_right hD hr'))
  linarith [mass_anti hk z,mul_le_mul_of_nonneg_left hd hlo.le,
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (c+1)*log 4)]

lemma z_from_u {n:ℕ} {z l r a:ℝ} (hz : 0 < z) (hr : den n ≤ r)
    (hu : l < U n z) (hr' : 0 < r) (he : a*r ≤ l*(3/5)) : a ≤ z := by
  unfold U at hu
  apply le_of_mul_le_mul_right _ hr'
  linarith [mul_le_mul_of_nonneg_left hr hz.le]

lemma one_err : Discrepancy 1 8 := by
  intro z
  rw [den_one,mul_one]
  exact mass_one_err z

lemma den_level {k n:ℕ} {r:ℝ} (h : den n ≤ r) (ht : r < den k) : k ≤ n := by
  by_contra! e
  exact (den_anti e.le).not_gt (h.trans_lt ht)

set_option maxHeartbeats 1500000 in
theorem small_sieve (n:ℕ) (hn : 5 ≤ n) (hden : 0.06 ≤ den n)
    (z:ℝ) (hz : 0 < z) (hu : U n z ≤ 98/25) : |D n z| ≤ major (U n z) := by
  have h1 : 1 ≤ n := by omega
  have hd : den n ≤ 4/15 := (den_anti hn).trans_eq den_five
  have hl : 1.386 ≤ log 4 := by linarith [log4_bounds.1]
  by_cases h : U n z ≤ 11/5
  · by_cases hz6 : 6 ≤ exp z
    · apply mass_aux h1 one_err den_one.le hden hz6 (by norm_num) (by norm_num)
        hl (by norm_num) (major_low h) <;> norm_num
    · apply small_apply (by norm_num) (major_low h)
      have he : (5:ℝ) ≤ n := by exact_mod_cast hn
      rw [mass_empty (by linarith)]
      exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (den_pos n).le)
  have h0 := lt_of_not_ge h
  by_cases hm : U n z ≤ 29/10
  · by_cases h15 : 0.15 ≤ den n
    · have hx := exp_lower_nat 4 (z_from_u hz hd h0 (by norm_num) (by norm_num))
      apply mass_aux h1 one_err den_one.le h15 hx (by norm_num) (by norm_num)
        hl (by norm_num) (major_mid hm) <;> norm_num
    · have hx := exp_lower_nat 8 (z_from_u hz (le_of_not_ge h15) h0 (by norm_num) (by norm_num))
      apply mass_aux hn five_err den_five.le hden hx (by norm_num) (by norm_num)
        hl (by norm_num) (major_mid hm) <;> norm_num
  have h29 := lt_of_not_ge hm
  obtain ⟨h13a,h13b,h23a,h23b,h53a,h53b⟩ := den_small
  obtain ⟨e13,e23,e53⟩ := small_discr
  rcases le_total 0.15 (den n) with h15|h15
  · have hz6 : 6.52 ≤ z := z_from_u hz hd h29 (by norm_num) (by norm_num)
    have h : 640 ≤ exp z := by
      have he : 1.65 ≤ exp (0.52) := by
        apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.52) 3)
        norm_num [sum_range_succ,Nat.factorial]
      apply le_trans _ (exp_le_exp.mpr (by linarith : (6:ℝ)+0.52 ≤ z))
      rw [exp_add]
      apply le_trans _ (mul_le_mul (exp_lower_nat 6 (by norm_num : ((6:ℕ):ℝ) ≤ 6)) he
        (by norm_num) (by positivity))
      norm_num
    apply mass_aux hn five_err den_five.le h15 h (by norm_num) (by norm_num)
      hl (by norm_num) (major_high hu) <;> norm_num
  rcases le_total 0.10 (den n) with h10|h10
  · have hx := exp_lower_nat 11 (z_from_u hz h15 h29 (by norm_num) (by norm_num))
    apply mass_aux (den_level h15 h13a) e13 h13b h10 hx (by norm_num) (by norm_num)
      hl (by norm_num) (major_high hu) <;> norm_num
  rcases le_total 0.08 (den n) with h8|h8
  · have hx := exp_lower_nat 17 (z_from_u hz h10 h29 (by norm_num) (by norm_num))
    apply mass_aux (den_level h10 h23a) e23 h23b h8 hx (by norm_num) (by norm_num)
      hl (by norm_num) (major_high hu) <;> norm_num
  have hx := exp_lower_nat 21 (z_from_u hz h8 h29 (by norm_num) (by norm_num))
  apply mass_aux (den_level h8 h53a) e53 h53b hden hx (by norm_num) (by norm_num)
    hl (by norm_num) (major_high hu) <;> norm_num

end H2Proof
end
end

section
noncomputable section
open Finset Real Chebyshev
namespace H2Proof

def freeOf (n m:ℕ) := ∀ p:ℕ,p.Prime → p ∣ m → n < p
open scoped Classical in
def points (n K:ℕ) := (Icc 1 K).filter (freeOf n)
def total (n K:ℕ) := ∑ m ∈ points n K,(1:ℝ)/m

lemma free_factor {n m k:ℕ} (h : freeOf n m) (hd : k ∣ m) : freeOf n k :=
  fun p hp hd' => h p hp (hd'.trans hd)

lemma free_gt {n k:ℕ} (h : freeOf n k) (hk : 2 ≤ k) : n < k :=
  (h k.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd k)).trans_le
    (Nat.minFac_le (by omega))

lemma loss (n K:ℕ) : total n K*den (n+1) ≤ total (n+1) K*den n := by
  classical
  by_cases hp : (n+1).Prime
  · let bad := points n K \ points (n+1) K
    have hsub : points (n+1) K ⊆ points n K := by
      intro i hi
      obtain ⟨hm,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hm,fun p hp hd => Nat.lt_trans (Nat.lt_succ_self _) (h p hp hd)⟩
    have bad_dvd (i:ℕ) (hi : i ∈ bad) : n+1 ∣ i := by
      obtain ⟨hm,he⟩ := mem_sdiff.mp hi
      obtain ⟨hi',hr⟩ := mem_filter.mp hm
      by_contra h
      apply he
      refine mem_filter.mpr ⟨hi',fun p hp hd => ?_⟩
      have := hr p hp hd
      have hne : p ≠ n+1 := by rintro rfl; contradiction
      omega
    have hbad : bad ⊆ (points n K).image ((n+1)*·) := by
      intro i hi
      obtain ⟨h,hr⟩ := mem_filter.mp (mem_sdiff.mp hi).1
      obtain ⟨d,rfl⟩ := bad_dvd i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      have h3 := dvd_mul_left d (n+1)
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos h3 h1,(Nat.le_of_dvd h1 h3).trans h2⟩,free_factor hr h3⟩,rfl⟩
    have hl : total n K-total (n+1) K ≤ (1/((n:ℝ)+1))*total n K := by
      unfold total
      rw [← sum_sdiff_eq_sub hsub]
      apply (sum_le_sum_of_subset_of_nonneg hbad (fun _ _ _ => by positivity)).trans
      rw [sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) e),mul_sum]
      apply sum_le_sum
      intro i _
      simp [one_div,mul_comm]
    rw [den_step hp,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (den_pos n).le
    linarith
  · rw [(flat hp).1]
    have he : points n K = points (n+1) K := by
      ext i
      simp only [points,mem_filter,freeOf]
      refine and_congr_right fun _ => ⟨fun h p hpp hd => ?_,fun h p hpp hd => ?_⟩
      · have := h p hpp hd
        have hne : p ≠ n+1 := by rintro rfl; contradiction
        omega
      · exact Nat.lt_trans (Nat.lt_succ_self _) (h p hpp hd)
    simp only [total,he,le_refl]

lemma total_bound (n K:ℕ) :
    total n K*den (max n K) ≤ den n := by
  classical
  have ha : Monotone fun i => total i K/den i :=
    monotone_nat_of_le_succ fun i => (div_le_div_iff₀ (den_pos i) (den_pos _)).mpr (loss i K)
  have h := (div_le_div_iff₀ (den_pos _) (den_pos _)).mp (ha (le_max_left n K))
  have he : total (max n K) K ≤ 1 := by
    have hh : points (max n K) K ⊆ {1} := by
      intro i hi
      obtain ⟨hm,hr⟩ := mem_filter.mp hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      rw [mem_singleton]
      by_contra hn
      exact (not_lt.mpr (h2.trans (le_max_right n K))) (free_gt hr (by omega))
    exact (sum_le_sum_of_subset_of_nonneg hh (f := fun m : ℕ => (1:ℝ)/m)
      (fun _ _ _ => by positivity)).trans (by simp)
  exact h.trans (mul_le_of_le_one_left (den_pos _).le he)

def ChebGlobal : Prop := (∀ x:ℝ,0 ≤ x → psi x ≤ 112/100*x) ∧
  (∀ x:ℝ,3333 ≤ x → 90/100*x ≤ psi x)
def ProductBounds : Prop := 0.06 ≤ den 10000 ∧ PreBound ∧
  (∀ x:ℝ,10000 ≤ x → 0.52 ≤ log x*den ⌊x⌋₊ ∧ log x*den ⌊x⌋₊ ≤ 0.60) ∧
  (∀ t:ℝ,20 ≤ t → rho ≤ t*den ⌊exp t⌋₊ ∧ t*den ⌊exp t⌋₊ ≤ 70887/125000)

lemma short_weight (ch : ChebGlobal) {x y:ℝ} (hx : 3333 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 4*x) :
    weighted vonMangoldt x y ≤ 1.28*log 4 := by
  have hx0 : 0 < x := by linarith
  have hac (t:ℝ) : accum vonMangoldt t = psi t := (psi_eq_sum_Icc t).symm
  have h := abel_upper vonMangoldt (c:=112/100) (e:=0) hx0 hxy
    (by intro t ht; rw [hac,add_zero]; exact ch.1 t (hx0.le.trans ht.1))
  rw [hac,hac,sub_zero,sub_zero] at h
  have hl := log_le_log (hx0.trans_le hxy) hy
  rw [log_mul (by norm_num) hx0.ne'] at hl
  linarith [log4_bounds.1,(div_le_iff₀ (hx0.trans_le hxy)).mpr (ch.1 y (hx0.le.trans hxy)),
    (le_div_iff₀ hx0).mpr (ch.2 x hx)]

open scoped Classical in
def window (n:ℕ) (z:ℝ) := (Ioc ⌊exp z/4⌋₊ ⌊exp z⌋₊).filter (rough n)

def factors (n m:ℕ) := m.divisors.filter (n < ·)
def piece (n:ℕ) (z:ℝ) (k:ℕ) :=
  Ioc ⌊max (n:ℝ) (exp z/k/4)⌋₊ ⌊exp z/k⌋₊

lemma piece_weight (ch : ChebGlobal) {n:ℕ} (hn : 10000 ≤ n) (z:ℝ) (k:ℕ) :
    (∑ d ∈ piece n z k,(d:ℝ)⁻¹*vonMangoldt d) ≤ 1.28*log 4 := by
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : max (n:ℝ) (exp z/k/4) ≤ exp z/k
  · exact short_weight ch (by linarith [le_max_left (n:ℝ) (exp z/k/4)]) h
      (by linarith [le_max_right (n:ℝ) (exp z/k/4)])
  · have he := Ioc_eq_empty_of_le (Nat.floor_mono (le_of_not_ge h))
    rw [piece,he,sum_empty]
    linarith [log4_bounds.1]

set_option maxHeartbeats 1200000 in
lemma key_window (ch : ChebGlobal) {n:ℕ} (hn : 10000 ≤ n) {z:ℝ} :
    max (log n) (z-log 4)*mass n z ≤
      total n ⌊exp z/n⌋₊*(1.28*log 4) := by
  classical
  let Λ := vonMangoldt
  let A : Finset (Σ _:ℕ,ℕ) := (window n z).sigma (factors n)
  let B : Finset (Σ _:ℕ,ℕ) := (points n ⌊exp z/n⌋₊).sigma (piece n z)
  let f : (Σ _:ℕ,ℕ) → (Σ _:ℕ,ℕ) := fun ⟨m,d⟩ => ⟨m/d,d⟩
  let w : (Σ _:ℕ,ℕ) → ℝ := fun ⟨k,d⟩ => (1:ℝ)/k*((d:ℝ)⁻¹*Λ d)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have recover (i : Σ _:ℕ,ℕ) (hi : i ∈ A) : (f i).1*(f i).2 = i.1 :=
    Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hi).2).1).1
  have hf : Set.InjOn f A := by
    intro i hi j hj h
    have e := recover i hi
    rw [h,recover j hj] at e
    have hh := congrArg (fun t : Σ _:ℕ,ℕ => t.2) h
    have : i.2 = j.2 := by simpa [f] using hh
    exact Sigma.ext e.symm (heq_of_eq this)
  have sub : A.image f ⊆ B := by
    intro i hi
    obtain ⟨⟨m,d⟩,hm,rfl⟩ := mem_image.mp hi
    have hm' := mem_sigma.mp hm
    change m ∈ window n z ∧ d ∈ factors n m at hm'
    obtain ⟨hw,hd⟩ := hm'
    obtain ⟨h1,h2,hr⟩ := mem_filter.mp hw
    obtain ⟨hdv,hnd⟩ := mem_filter.mp hd
    obtain ⟨hdm,_⟩ := Nat.mem_divisors.mp hdv
    obtain ⟨k,rfl⟩ := hdm
    have hd0 : 0 < d := by omega
    have hk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_mul_left k d) (by omega : 0 < d*k)
    have hk0 : (0:ℝ) < k := by positivity
    have hnd' : (n:ℝ) < d := by exact_mod_cast hnd
    obtain ⟨hl,hu⟩ := (mem_win _ _).mp h1
    rw [Nat.cast_mul] at hl hu
    simp only [f,Nat.mul_div_cancel_left _ hd0]
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, ?_⟩,free_factor hr (dvd_mul_left _ _)⟩, ?_⟩
    · rw [Nat.le_floor_iff (by positivity),le_div_iff₀ hn0]
      nlinarith
    · rw [piece,mem_Ioc,Nat.floor_lt (by positivity),max_lt_iff,Nat.le_floor_iff (by positivity),
        div_right_comm,div_lt_iff₀ hk0,le_div_iff₀ hk0]
      exact ⟨⟨hnd',hl⟩,hu⟩
  calc
    _ ≤ ∑ i ∈ A,w (f i) := by
      rw [mass,mul_sum,sum_sigma]
      apply sum_le_sum
      intro m hm
      obtain ⟨hw,h2,hr⟩ := mem_filter.mp hm
      have lm : max (log n) (z-log 4) ≤ log m := by
        have h' := log_le_log (by positivity : (0:ℝ)<exp z/4) ((mem_win _ _).mp hw).1.le
        rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h'
        exact max_le (log_le_log hn0 (by exact_mod_cast (free_gt hr h2).le)) h'
      apply (mul_le_mul_of_nonneg_right lm (by positivity : 0 ≤ (1:ℝ)/m)).trans
      have he : log m = ∑ d ∈ factors n m,Λ d := by
        rw [← ArithmeticFunction.vonMangoldt_sum]
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd he
        obtain ⟨hdm,_⟩ := Nat.mem_divisors.mp hd
        have hdp := Nat.pos_of_dvd_of_pos hdm (by omega : 0 < m)
        have hle : d ≤ n := le_of_not_gt (fun h => he (mem_filter.mpr ⟨hd,h⟩))
        have he1 : d = 1 := by
          by_contra ne
          exact hle.not_gt (free_gt (free_factor hr hdm) (by omega))
        rw [he1]
        exact ArithmeticFunction.vonMangoldt_apply_one
      rw [he,sum_mul]
      apply sum_le_sum
      intro d hd
      have e := recover ⟨m,d⟩ (mem_sigma.mpr ⟨hm,hd⟩)
      have em : (m/d:ℕ)*d = m := e
      have ec : ((m/d:ℕ):ℝ)*d = m := by exact_mod_cast em
      simp only [w,f,one_div]
      conv_lhs => rw [← ec,mul_inv]
      exact le_of_eq (by ring)
    _ = ∑ i ∈ A.image f,w i := (sum_image hf).symm
    _ ≤ ∑ i ∈ B,w i := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg))
    _ ≤ _ := by
      rw [sum_sigma,total,sum_mul]
      apply sum_le_sum
      intro k hk
      simp only [w,← mul_sum]
      exact mul_le_mul_of_nonneg_left (piece_weight ch hn z k) (by positivity)


lemma total_scaled (pr : ProductBounds) {n:ℕ} (hn : 10000 ≤ n) (z:ℝ) :
    total n ⌊exp z/n⌋₊*0.52 ≤ den n*max (log n) (z-log 4) := by
  let Y := max (n:ℝ) (exp z/n)
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hy : 10000 ≤ Y := hn'.trans (le_max_left _ _)
  have hy0 : 0 ≤ log Y := log_nonneg (by linarith)
  have e : ⌊Y⌋₊ = max n ⌊exp z/n⌋₊ := by
    rcases le_total (n:ℝ) (exp z/n) with h|h
    · rw [show Y = exp z/n from max_eq_right h,max_eq_right (Nat.le_floor h)]
    · have hh := Nat.floor_mono h
      rw [Nat.floor_natCast] at hh
      rw [show Y = (n:ℝ) from max_eq_left h,Nat.floor_natCast,max_eq_left hh]
  have hl : log Y ≤ max (log n) (z-log 4) := by
    rcases le_total (n:ℝ) (exp z/n) with h|h
    · rw [show Y = exp z/n from max_eq_right h,log_div (exp_pos _).ne' hn0.ne',log_exp]
      exact le_trans (sub_le_sub_left (log_le_log (by norm_num) (by linarith)) z) (le_max_right _ _)
    · rw [show Y = (n:ℝ) from max_eq_left h]
      exact le_max_left _ _
  have ht : 0 ≤ total n ⌊exp z/n⌋₊ := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ total n ⌊exp z/n⌋₊*(log Y*den ⌊Y⌋₊) :=
      mul_le_mul_of_nonneg_left (pr.2.2.1 Y hy).1 ht
    _ = total n ⌊exp z/n⌋₊*den (max n ⌊exp z/n⌋₊)*log Y := by rw [e]; ring
    _ ≤ den n*log Y := mul_le_mul_of_nonneg_right (total_bound _ _) hy0
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (den_pos n).le

lemma large_sieve (ch : ChebGlobal) (pr : ProductBounds) {n:ℕ} (hn : 10000 ≤ n)
    {z:ℝ} (hu : U n z ≤ 98/25) : |D n z| ≤ major (U n z) := by
  apply small_apply (by norm_num) (major_high hu)
  have hm : 0 < max (log n) (z-log 4) :=
    lt_of_lt_of_le (log_pos (by exact_mod_cast (by omega : 1 < n))) (le_max_left _ _)
  have hl : 0 < log 4 := by linarith [log4_bounds.1]
  apply le_of_mul_le_mul_left _ hm
  have h := key_window ch hn (z:=z)
  have h' := mul_le_mul_of_nonneg_right (total_scaled pr hn z) hl.le
  have h'' := mul_pos (mul_pos hm (den_pos n)) hl
  linarith

theorem small_bound (ch : ChebGlobal) (pr : ProductBounds) : SmallBound := by
  intro n hn z hz hu
  rcases le_total n 10000 with h|h
  · exact small_sieve n hn (pr.1.trans (den_anti h)) z hz hu
  · exact large_sieve ch pr h hu

end H2Proof
end
end

section
namespace H2Proof

-- Each entry of the two error tables occupies 16 bits.
def plusData : ℕ := 0x8597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978597859785978596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685968596859685978597859785978597859785978597859885988598859885988599859985998599859a859a859a859a859b859b859b859c859c859c859d859d859d859e859e859e859f859f85a085a085a185a185a185a285a285a385a385a485a485a585a585a685a785a785a885a885a985a985a985aa85aa85aa85aa85aa85a985a985a985a885a885a785a685a685a585a485a385a285a0859f859e859c859b859985978596859485928590858e858c858a8587858585838580857d857b8578857585738570856d856a856785648561855d855a855785538550854d854985468542853f853b853885348530852d852985258522851e851a851785138510850c85098505850284fe84fb84f884f484f184ee84eb84e984e684e384e184de84dc84da84d884d784d584d484d384d284d184b284d484f58516853785588579859985b985d985f98618863786568674869286b086ce86eb870887248740875c8777879287ad87c787e187fa8813882b8843885a88718887889d88b288c688da88ee89018913892489358945895489638971897e898a899589a089aa89b289ba89c189c789cc89d089d389d489d589d489d389d089cb89c689bf89b789ad89a289958987897789668953893e8927890f88f488d888ba889988778852882b880287d787a887788745870f86d6869a865e862185e385a5856685265e695ee85f685fe9606c60ef617561fc6284630e6399642664b4654465d6666966fe6794682d68c769636a006aa06b416be56c8a6d316ddb6e866f346fe370957149720072b87373743074f075b37677773f780978d679a57a787b4d7c257d007dde7ebf7fa4808b817682648356844c8544864187418846894e8a5a8b6a8c7f8d988eb58fd790fd92289358948d95c79707984b99959ae59c3b9d979ef8a060a1cea343a4bfa642a7cca95daaf6ac96ae3fafefb1a9b36bb536b555b555b555b555b555b555b555
def minusData : ℕ := 0x850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685068506850685058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585058505850585068506850685068506850685068507850785078507850785088508850885088509850985098509850a850a850a850b850b850b850c850c850c850d850d850e850e850e850f850f85108510851185118512851285138513851485148515851585168516851785178518851885188518851985188518851885188517851785168516851585148514851385128510850f850e850d850b850a8508850685058503850184ff84fd84fb84f984f684f484f184ef84ec84ea84e784e484e284df84dc84d984d684d384d084cc84c984c684c284bf84bc84b884b584b184ae84aa84a784a3849f849c849884948491848d848984868482847f847b847784748471846d846a846684638460845d845a845784548452844f844d844b8449844784458443844284418440843f842084428463848484a584c684e78507852785478566858685a585c385e28600861e863b86588675869186ae86c986e586ff871a8734874e87678780879887b087c787de87f4880a881f88348848885b886e8880889288a388b388c288d188df88ec88f88904890e89188921892989308936893b893f894289448945894589438940893c893789308928891f8914890788f988ea88d988c688b2889b88838869884d882f880f87ed87c987a3877a874f872186f186be86898650861585da859d8560852284e484a55dea5e685ee75f675fe9606d60f1617761ff62886312639e642c64bb654c65df6673670867a0683968d469716a106ab16b536bf76c9e6d466df16e9d6f4c6ffd70b07165721d72d773947452751475d7769e77677832790179d27aa67b7d7c577d347e147ef77fde80c781b482a583998490858c868b878d8894899f8aae8bc18cd88df48f1490399163929193c494fd963b977e98c69a149b689cc29e219f87a0f4a267a3e1a561a6e9a878aa0fabadad53af02b0b9b278b441b460b460b460b460b460b460b460
def htData : ℕ := 0xc1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c1090c10a0c10a0c10a0c10a0c10a0c10b0c10b0c10b0c10b0c10c0c10c0c10c0c10c0c10d0c10d0c10d0c10e0c10e0c10e0c10f0c10f0c10f0c1100c1100c1100c1110c1110c1120c1120c1130c1130c1130c1140c1140c1150c1150c1160c1160c1170c1170c1180c1190c1190c11a0c11a0c11b0c11b0c11b0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0c11c0d9950d9950d9950d9950d9950d9950d9950d9950d9950d9b20d9d30d9f40da150da360da560da760da960dab60dad50daf40db130db310db4f0db6d0db8b0dba80dbc50dbe10dbfd0dc190dc340dc4f0dc6a0dc840dc9e0dcb70dcd00dce80dd000dd170dd2e0dd440dd5a0dd6f0dd830dd970ddab0ddbe0ddd00dde10ddf20de020de110de200de2e0de3b0de470de520de5d0de670de6f0de770de7e0de840de890de8d0de900de910de920de920de920de920de920de920de920de920de9212bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb912bb91443715d331767d190121a9f81c42c1deb31f98d214bd2304124c1f26855284e72a1d72bf242dcd32fae43195a338363577b3772a397463b7d13d8cd3fa3c41c2243e8046159484af4a8864cce14f1bf5172853d1c563a158ab65b2615daa56038762d086572e681fc6ad766d9a1706827341d76278791987c1817f23c823ce8563e889948bdd78f3129294e96096998f79d27ea0d3ba493fa86a1ac577b05deb47f5b8be4bd1d7c1a02c41e8c694ac9301cbf76cef24d22a2d5aa9
def entry (d i:ℕ) := (d >>> (16*i)) % 65536
def height (i:ℕ) := (htData >>> (20*i)) % 1048576
def left (i:ℕ) := max 2000000000 ((100+i)*20000000-138629437)

def inc (d i:ℕ) := entry d i-(if i = 0 then 0 else entry d (i-1))
def cost (d:ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cost d i+entry d i*20000000+inc d i*18048400

def recOK (d seed i:ℕ) : Bool :=
  decide ((seed+(if i < 100 then 0 else 18505))*2000000000+cost d (i+1-100)
    ≤ entry d i*left i)

def peakFrom (i:ℕ) : ℕ → ℕ
  | 0 => entry minusData i
  | j+1 => max (peakFrom i j) (entry minusData (i+j+1))

def numerator (i:ℕ) :=
  let a := left i
  let b := 100+i
  let c := if 6000000000 ≤ a then 5644 else 5680
  (max (c*a) 20000000000000*b+max (c*b) 1000000*a)*2500000
def denom (i:ℕ) := left i*(100+i)*27797
def floorMass (i:ℕ) := if i < 130 then 500000 else 548000

def dominates (i:ℕ) : Bool :=
  decide ((numerator i+entry plusData i*denom i)*12214027581^i +
    30000*10000000000^i*denom i ≤ (height i+1000000)*denom i*12214027581^i) &&
  decide ((1000000+peakFrom i 8)*70887 ≤ 2*height i*70887+floorMass i*125000)

def cellOK (i:ℕ) := recOK plusData 46421 i && recOK minusData 46176 i &&
  (decide (530 ≤ i) || dominates i)

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => scan f i && f i

lemma scan_sound {f : ℕ → Bool} {k:ℕ} (ok : scan f k = true) {i:ℕ} (hi : i < k) :
    f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at ok
    by_cases h : i = k
    · subst i; exact ok.2
    · exact ih ok.1 (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def checked_pf : PLift (scan cellOK 538 = true) := ⟨by decide +kernel⟩

lemma checked : scan cellOK 538 = true := checked_pf.down

theorem errors_replay {i:ℕ} (hi : i < 538) :
    recOK plusData 46421 i = true ∧ recOK minusData 46176 i = true := by
  have h := scan_sound checked hi
  simp only [cellOK,Bool.and_eq_true] at h
  exact h.1

theorem dominates_replay {i:ℕ} (hi : i < 530) : dominates i = true := by
  have h := scan_sound checked (show i < 538 by omega)
  simp only [cellOK,Bool.and_eq_true,decide_eq_false (Nat.not_le_of_lt hi),Bool.false_or] at h
  exact h.2

end H2Proof
end

section

namespace H2Proof

/-- A bit vector with one bit set every p positions,starting at zero. -/
def train (p:ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let x := train p k; x ||| (x <<< (p <<< k))

lemma train_spec {p:ℕ} (hp : 0 < p) (k i:ℕ) :
    (train p k).testBit i = true ↔ p ∣ i ∧ i < p*2^k := by
  induction k generalizing i with
  | zero =>
    rw [train,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,Nat.mul_one]
    exact ⟨fun h => h.symm ▸ ⟨Nat.dvd_zero p,hp⟩,fun ⟨h,e⟩ =>
      Nat.eq_zero_of_dvd_of_lt h e⟩
  | succ k ih =>
    rw [train,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.shiftLeft_eq,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,ih,pow_succ,← Nat.mul_assoc]
    have d : p ∣ p*2^k := Nat.dvd_mul_right _ _
    by_cases h : p*2^k ≤ i
    · rw [Nat.dvd_sub_iff_left h d]
      omega
    · omega

def pulseMask (N p:ℕ) := train p ((N/p).log2+1) <<< (2*p)

lemma pulse_spec {N p i:ℕ} (hp : 0 < p) (hi : i ≤ N) :
    (pulseMask N p).testBit i = true ↔ p ∣ i ∧ p < i := by
  rw [pulseMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,train_spec hp]
  have h : i < p*2^((N/p).log2+1) := by
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt hi (Nat.lt_mul_of_div_lt Nat.lt_log2_self hp)
  have d : p ∣ 2*p := Nat.dvd_mul_left _ _
  constructor
  · rintro ⟨he,hd,hlt⟩
    exact ⟨(Nat.dvd_sub_iff_left he d).mp hd,by omega⟩
  · rintro ⟨hd,hp'⟩
    have h2 : 2*p ≤ i := by
      obtain ⟨r,rfl⟩ := hd
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left p (by
        by_contra! e
        have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl|rfl <;> simp at hp')
    exact ⟨h2,Nat.dvd_sub hd d,by omega⟩

end H2Proof
end

section

noncomputable section
open Finset Real
namespace H2Proof

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private def same_table_pf : PLift (grid = List.ofFn (fun i : Fin 530 => height i.val)) := ⟨by decide +kernel⟩

lemma same_table : grid = List.ofFn (fun i : Fin 530 => height i.val) := same_table_pf.down

lemma height_exact (i:ℕ) (hi : i < grid.length) : grid[i] = height i := by
  simp only [same_table,List.getElem_ofFn]

lemma denom_pos (i:ℕ) : 0 < (denom i:ℝ) := by
  have h : 0 < left i := (by decide : 0 < 2000000000).trans_le (le_max_left _ _)
  exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos h (by omega)) (by decide))

lemma exp_fifth : 12214027581/10000000000 ≤ exp (1/5) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5) 10)
  norm_num [sum_range_succ,Nat.factorial]

lemma pad_at {i:ℕ} {s:ℝ} (hs : 1+(i:ℝ)/100 ≤ s) :
    exp (-(20*(s-1)))*(12214027581:ℝ)^i ≤ (10000000000:ℝ)^i := by
  have h := pow_le_pow_left₀ (by norm_num) exp_fifth i
  rw [div_pow,← exp_nat_mul] at h
  have h' := h.trans (exp_le_exp.mpr (by linarith : (i:ℝ)*(1/5) ≤ 20*(s-1)))
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact (div_le_iff₀ (by positivity)).mp h'

def cellTop (i:ℕ) := (numerator i:ℝ)/denom i+entry plusData i
def cellBottom (i:ℕ) := (floorMass i:ℝ)*125000/70887-peakFrom i 8

lemma cell_top_le {i:ℕ} (hi : i < 530) {s:ℝ} (hs : 1+(i:ℝ)/100 ≤ s) :
    cellTop i+30000*exp (-(20*(s-1))) ≤ height i+(1000000:ℝ) := by
  have h := dominates_replay hi
  simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi' : ((numerator i:ℝ)+(entry plusData i:ℝ)*denom i)*12214027581^i +
      30000*10000000000^i*(denom i:ℝ) ≤ ((height i:ℝ)+1000000)*denom i*12214027581^i := by
    exact_mod_cast h.1
  have hd := denom_pos i
  have hp := mul_le_mul_of_nonneg_right (pad_at hs) hd.le
  unfold cellTop
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (12214027581:ℝ)^i by positivity)
  linarith

lemma cell_bottom_le {i:ℕ} (hi : i < 530) :
    1000000-2*(height i:ℝ) ≤ cellBottom i := by
  have h := dominates_replay hi
  simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
  have h' : ((1000000:ℝ)+peakFrom i 8)*70887 ≤
      2*(height i:ℝ)*70887+(floorMass i:ℝ)*125000 := by exact_mod_cast h.2
  unfold cellBottom
  linarith

lemma peakFrom_le (i j k:ℕ) (hj : j ≤ k) : entry minusData (i+j) ≤ peakFrom i k := by
  induction k with
  | zero => have h : j = 0 := by omega
            simp [peakFrom,h]
  | succ k ih =>
    rw [peakFrom]
    by_cases h : j = k+1
    · rw [h,← Nat.add_assoc]
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

lemma cost_sum (d n:ℕ) : cost d n =
    (∑ i ∈ range n,entry d i)*20000000+(∑ i ∈ range n,inc d i)*18048400 := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost,ih,sum_range_succ,sum_range_succ]; ring

lemma recurrence (d seed i:ℕ) (h : recOK d seed i = true) :
    (seed:ℝ)+(if i < 100 then 0 else 18505) +
      (∑ j ∈ range (i+1-100),(entry d j:ℝ))/100 +
      (45121/5000000:ℝ)*(∑ j ∈ range (i+1-100),(inc d j:ℝ)) ≤
      (entry d i:ℝ)*((left i:ℝ)/2000000000) := by
  rw [recOK,decide_eq_true_eq,cost_sum] at h
  have e := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at e
  rw [show i+1-100 = i-99 by omega]
  split <;> rename_i hi <;> simp only [hi,if_true,if_false] at e <;> linarith

/-- The finite-window estimate in units of one millionth of the normalizer.
    The heights here are the two independent error envelopes,before taking
    the decreasing majorant and before reserving the exponential term. -/
def LocalEstimate : Prop :=
  ∀ t:ℝ,20 ≤ t → ∀ i:ℕ,i < 530 → ∀ s:ℝ,
    1+(i:ℝ)/100 ≤ s → s < 1+((i:ℝ)+1)/100 →
    (D ⌊exp t⌋₊ (s*t)+1)*1000000 ≤ cellTop i ∧
    cellBottom i ≤ (D ⌊exp t⌋₊ (s*t+log 4)+1)*1000000

lemma both_windows (ch : ChebGlobal) (pr : ProductBounds) (localEst : LocalEstimate)
    {s t:ℝ} (ht : 20 ≤ t) (hs : 1 ≤ s) :
    D ⌊exp t⌋₊ (s*t) ≤ envelope s-3/100*exp (-(20*(s-1))) ∧
    -(2*envelope s) ≤ D ⌊exp t⌋₊ (s*t+log 4) := by
  by_cases hu : s < 63/10
  · obtain ⟨i,hi,ha,hb,e⟩ := cell_at hs hu
    have hi' := hi
    rw [grid_data.2.2] at hi'
    obtain ⟨h1,h2⟩ := localEst t ht i hi' s ha hb
    rw [e,height_exact i hi,H2Proof.ht]
    constructor
    · linarith [cell_top_le hi' ha]
    · linarith [cell_bottom_le hi']
  have hn : 5 ≤ ⌊exp t⌋₊ := Nat.le_floor (by
    push_cast
    linarith [exp_20_low,exp_le_exp.mpr ht])
  exact tail_windows pr.2.1 base_bound (small_bound ch pr) hn ht (pr.2.2.2 t ht).1 (le_of_not_gt hu)

open scoped Classical in
lemma mass_eq (t z:ℝ) :
    mass ⌊exp t⌋₊ z =
      ∑ m ∈ (Ioc ⌊exp z/4⌋₊ ⌊exp z⌋₊).filter
        (fun m => 2 ≤ m ∧ ∀ p:ℕ,p.Prime → p ∣ m → exp t < (p:ℝ)),(1:ℝ)/m := by
  classical
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [mem_filter,rough,Nat.floor_lt (exp_pos _).le]

end H2Proof
end
end

section
namespace H2Proof
def L : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (i+1) (L i)
def testL : ℕ → Bool
  | 0 => true
  | i+1 => testL i && decide (L (i+1) ≤ 2^((i+1)*8/5))

lemma testL_sound {m:ℕ} (h : testL m = true) (n:ℕ) (hn : n ≤ m) :
    L n ≤ 2^(n*8/5) := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n; decide
  | succ m ih =>
    rw [testL,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases h1 : n = m+1
    · subst n; exact h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private def small_lcm_pf : PLift (testL 2000 = true) := ⟨by decide +kernel⟩

lemma small_lcm : testL 2000 = true := small_lcm_pf.down
end H2Proof
end

section
open Finset
namespace H2Proof

/- The period-30 Chebyshev step uses a factorial argument and strong induction on
   the floor, so the finite certificate ends at 2000. -/

lemma atanh_series_bounds {u:ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m:ℕ) :
    let S := 2 * ∑ t ∈ range (m+1),u^(2*t+1)/(2*(t:ℝ)+1)
    S ≤ Real.log ((1+u)/(1-u)) ∧
    Real.log ((1+u)/(1-u)) ≤ S+2*u^(2*m+3)/((2*(m:ℝ)+3)*(1-u^2)) := by
  intro S
  have habs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have h1u_pos : 0 < 1-u := by linarith
  have h1pu_pos : 0 < 1+u := by linarith
  have h1u2_pos : 0 < 1-u^2 := by nlinarith
  let f : ℕ → ℝ := fun k ↦ 2*(1/(2*(k:ℝ)+1))*u^(2*k+1)
  have hf_nn (k:ℕ) : 0 ≤ f k := by positivity
  have hsum : HasSum f (Real.log ((1+u)/(1-u))) := by
    rw [Real.log_div h1pu_pos.ne' h1u_pos.ne']
    exact Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hS_eq : ∑ k ∈ range (m+1),f k = S := by
    simp only [S,f,mul_sum]
    refine sum_congr rfl fun k _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [← hS_eq]
    exact hsum.summable.sum_le_tsum (range (m+1)) (fun k _ ↦ hf_nn k) |>
      fun h ↦ h.trans_eq hsum.tsum_eq
  · have hshift : HasSum (fun j ↦ f (j+(m+1)))
        (Real.log ((1+u)/(1-u))-S) := by
      rw [← hS_eq]
      exact (hasSum_nat_add_iff' (m+1)).mpr hsum
    have hu2_lt : u^2 < 1 := by nlinarith
    have hgeom : HasSum (fun j : ℕ ↦ (2*u^(2*m+3)/(2*(m:ℝ)+3))*(u^2)^j)
        (2*u^(2*m+3)/((2*(m:ℝ)+3)*(1-u^2))) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2_lt).mul_left
        (2*u^(2*m+3)/(2*(m:ℝ)+3))
      have heq : 2*u^(2*m+3)/(2*(m:ℝ)+3)*(1-u^2)⁻¹ =
          2*u^(2*m+3)/((2*(m:ℝ)+3)*(1-u^2)) := by
        rw [div_mul_eq_div_div,← div_eq_mul_inv]
      rwa [heq] at hg
    have hdom (j:ℕ) : f (j+(m+1)) ≤
        (2*u^(2*m+3)/(2*(m:ℝ)+3))*(u^2)^j := by
      have hpow : u^(2*(j+(m+1))+1) = u^(2*m+3)*(u^2)^j := by
        rw [← pow_mul,← pow_add]; congr 1; omega
      have hden : (2*(m:ℝ)+3) ≤ 2*((j+(m+1):ℕ):ℝ)+1 := by push_cast; linarith
      have hinv : 1/(2*((j+(m+1):ℕ):ℝ)+1) ≤ 1/(2*(m:ℝ)+3) :=
        one_div_le_one_div_of_le (by positivity) hden
      dsimp only [f]
      rw [hpow]
      calc
        2*(1/(2*((j+(m+1):ℕ):ℝ)+1))*(u^(2*m+3)*(u^2)^j)
          ≤ 2*(1/(2*(m:ℝ)+3))*(u^(2*m+3)*(u^2)^j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num))
              (by positivity)
        _ = 2*u^(2*m+3)/(2*(m:ℝ)+3)*(u^2)^j := by ring
    have hle : Real.log ((1+u)/(1-u))-S ≤
        2*u^(2*m+3)/((2*(m:ℝ)+3)*(1-u^2)) := by
      rw [← hshift.tsum_eq,← hgeom.tsum_eq]
      exact hshift.summable.tsum_le_tsum hdom hgeom.summable
    linarith

/-- Specialization of `atanh_series_bounds` to `u = 1/(2q+1)` giving `(1+u)/(1-u) = (q+1)/q`
(equation (0.2)). -/
lemma log_succ_div_bounds {q:ℕ} (hq : 1 ≤ q) (m:ℕ) :
    let z : ℕ := 2*q+1
    let S : ℝ := ∑ t ∈ range (m+1),2/(((2*t+1)*z^(2*t+1):ℕ):ℝ)
    S ≤ Real.log (((q+1:ℕ):ℝ)/(q:ℝ)) ∧
    Real.log (((q+1:ℕ):ℝ)/(q:ℝ)) ≤
      S+2/(((2*m+3)*z^(2*m+1)*(z^2-1):ℕ):ℝ) := by
  intro z S
  have hz_pos : (0:ℝ) < (z:ℝ) := by positivity
  have hq_pos : (0:ℝ) < (q:ℝ) := Nat.cast_pos.mpr hq
  have hu0 : (0:ℝ) ≤ 1/(z:ℝ) := by positivity
  have hu1 : (1:ℝ)/(z:ℝ) < 1 := by
    rw [div_lt_one hz_pos]; exact_mod_cast (show 1 < z by omega)
  obtain ⟨hlo,hhi⟩ := atanh_series_bounds hu0 hu1 m
  have hrat : (1+1/(z:ℝ))/(1-1/(z:ℝ)) = ((q+1:ℕ):ℝ)/(q:ℝ) := by
    have hz_eq : (z:ℝ) = 2*(q:ℝ)+1 := by simp [z]
    have h1 : (z:ℝ)-1 ≠ 0 := by linarith
    field_simp
    rw [hz_eq]; push_cast; ring
  have hS : 2 * ∑ t ∈ range (m+1),(1/(z:ℝ))^(2*t+1)/(2*(t:ℝ)+1) = S := by
    simp only [S,mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [one_div_pow]; push_cast; field_simp
  have hrem : 2*(1/(z:ℝ))^(2*m+3) /
      ((2*(m:ℝ)+3)*(1-(1/(z:ℝ))^2)) =
      2/(((2*m+3)*z^(2*m+1)*(z^2-1):ℕ):ℝ) := by
    have hz2 : 1 ≤ z^2 := by dsimp only [z]; nlinarith
    rw [one_div_pow,one_div_pow]
    have hcast : (((2*m+3)*z^(2*m+1)*(z^2-1):ℕ):ℝ) =
        (2*(m:ℝ)+3)*(z:ℝ)^(2*m+1)*((z:ℝ)^2-1) := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hz2]; push_cast; ring
    rw [hcast]
    have hz2_pos : (0:ℝ) < (z:ℝ)^2-1 := by
      have : (3:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show 3 ≤ z by omega)
      nlinarith
    have hpow_eq : (z:ℝ)^(2*m+3) = (z:ℝ)^(2*m+1)*(z:ℝ)^2 := by
      rw [← pow_add]
    field_simp
    rw [hpow_eq]; ring
  rw [hrat,hS] at hlo hhi
  rw [hrem] at hhi
  exact ⟨hlo,hhi⟩


noncomputable def psiFn (x:ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,vonMangoldt n

/-- Factorial log-sum `T(x) = ∑_{1 ≤ m ≤ x} log m = log(⌊x⌋₊!)`. -/
noncomputable def logFactFn (x:ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊,Real.log (m:ℝ)

/-- Positive part of logarithm `log⁺ x = max 0 (log x)`. -/
noncomputable def logPos (x:ℝ) : ℝ :=
  max 0 (Real.log x)

lemma logFactFn_eq_log_factorial (x:ℝ) :
    logFactFn x = Real.log (Nat.factorial ⌊x⌋₊:ℝ) := by
  unfold logFactFn
  generalize ⌊x⌋₊ = N
  induction N with
  | zero => simp
  | succ k ih =>
    have hsp : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext m; simp only [mem_Icc,mem_insert]; omega
    rw [hsp,sum_insert (by simp),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Classical divisor identity `T(y) = ∑_{1 ≤ n ≤ y} Λ(n)*⌊y/n⌋₊` for `y ≥ 0`. -/
lemma logFactFn_eq_sum_vonMangoldt {y:ℝ} (_hy : 0 ≤ y) :
    logFactFn y = ∑ n ∈ Icc 1 ⌊y⌋₊,
      vonMangoldt n*((⌊y⌋₊/n:ℕ):ℝ) := by
  unfold logFactFn
  set N := ⌊y⌋₊
  calc
    ∑ m ∈ Icc 1 N,Real.log (m:ℝ)
      = ∑ m ∈ Icc 1 N, ∑ n ∈ Nat.divisors m,vonMangoldt n :=
        sum_congr rfl fun m _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
          if n ∣ m then vonMangoldt n else 0 := by
        refine sum_congr rfl fun m hm ↦ ?_
        obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
        rw [← sum_filter]
        congr 1; ext n
        simp only [Nat.mem_divisors,mem_filter,mem_Icc]
        exact ⟨fun ⟨hd,_⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hm1,(Nat.le_of_dvd hm1 hd).trans hmN⟩,hd⟩,
          fun ⟨_,hd⟩ ↦ ⟨hd,by omega⟩⟩
    _ = ∑ n ∈ Icc 1 N,vonMangoldt n*((N/n:ℕ):ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn1,_⟩ := mem_Icc.mp hn
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        congr 2
        have hbij : ((Icc 1 N).filter (fun m ↦ n ∣ m)).card = (Icc 1 (N/n)).card :=
          card_nbij' (fun m ↦ m/n) (fun k ↦ n*k)
            (fun m hm ↦ by
              obtain ⟨hmI,hd⟩ := mem_filter.mp (mem_coe.mp hm)
              obtain ⟨hm1,hmN⟩ := mem_Icc.mp hmI
              obtain ⟨k,rfl⟩ := hd
              have hk1 : 1 ≤ k := by
                rcases Nat.eq_zero_or_pos k with rfl | h
                · simp at hm1
                · exact h
              refine mem_coe.mpr (mem_Icc.mpr ⟨?_,Nat.div_le_div_right hmN⟩)
              dsimp only; rwa [Nat.mul_div_cancel_left k hn1])
            (fun k hk ↦ by
              obtain ⟨hk1,hkN⟩ := mem_Icc.mp (mem_coe.mp hk)
              exact mem_coe.mpr (mem_filter.mpr
                ⟨mem_Icc.mpr ⟨Nat.mul_pos hn1 hk1,
                  (Nat.mul_le_mul_left n hkN).trans (Nat.mul_div_le N n)⟩,dvd_mul_right n k⟩))
            (fun m hm ↦ Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hm)).2)
            (fun k _ ↦ Nat.mul_div_cancel_left k hn1)
        rw [hbij,Nat.card_Icc,Nat.add_sub_cancel]

lemma floor_div_nat_eq {x:ℝ} (hx : 0 ≤ x) (d:ℕ) :
    ⌊x/(d:ℝ)⌋₊ = ⌊x⌋₊/d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0:ℝ) < (d:ℝ) := Nat.cast_pos.mpr hd
    refine le_antisymm ?_ ?_
    · refine (Nat.le_div_iff_mul_le hd).mpr ?_
      refine Nat.le_floor ?_
      have h := Nat.floor_le (div_nonneg hx hd_pos.le)
      rw [le_div_iff₀ hd_pos] at h
      exact_mod_cast h
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ hd_pos]
      have h1 : ((⌊x⌋₊/d:ℕ):ℝ)*(d:ℝ) ≤ (⌊x⌋₊:ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
      exact h1.trans (Nat.floor_le hx)

/-- **Lemma 3.1 (Stirling bracket for `T(y)`)**: for all `y > 0`,
`-(1/2) log⁺ y ≤ T(y)-(y log y-y) ≤ (1/2) log⁺ y+1`. -/
lemma stirling_logFact_bounds {y:ℝ} (hy : 0 < y) :
    -(1/2:ℝ)*logPos y ≤ logFactFn y-(y*Real.log y-y) ∧
    logFactFn y-(y*Real.log y-y) ≤ (1/2:ℝ)*logPos y+1 := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT : logFactFn y = 0 := by simp [logFactFn,hfl]
    have hlog : Real.log y < 0 := Real.log_neg hy hy1
    have hlp : logPos y = 0 := max_eq_left hlog.le
    rw [hT,hlp,mul_zero,mul_zero,zero_add,zero_sub]
    refine ⟨by nlinarith, ?_⟩
    have hexp := Real.add_one_le_exp (-Real.log y)
    rw [Real.exp_neg,Real.exp_log hy] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hy.le
    rw [mul_inv_cancel₀ hy.ne'] at hmul
    nlinarith
  · push Not at hy1
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hlp : logPos y = Real.log y := max_eq_right hlog_nn
    rw [hlp,logFactFn_eq_log_factorial]
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy1)
    have hN_pos : (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr hN1
    have hNy : (N:ℝ) ≤ y := Nat.floor_le hy.le
    have hyN1 : y < (N:ℝ)+1 := Nat.lt_floor_add_one y
    have hf_inc {a b:ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
        a*Real.log a-a ≤ b*Real.log b-b ∧
        (b*Real.log b-b)-(a*Real.log a-a) ≤ (b-a)*Real.log b := by
      have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have h1 : Real.log (a/b) ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1
      have hmb := mul_le_mul_of_nonneg_left h1 hb_pos.le
      have heb : b*(a/b-1) = a-b := by field_simp
      rw [heb] at hmb
      have hdiff_ab : (0:ℝ) ≤ (b-a)*Real.log a :=
        mul_nonneg (by linarith) (Real.log_nonneg ha)
      refine ⟨by linarith, ?_⟩
      have h2 : Real.log (b/a) ≤ b/a-1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h2
      have hma := mul_le_mul_of_nonneg_left h2 ha_pos.le
      have hea : a*(b/a-1) = b-a := by field_simp
      rw [hea] at hma
      nlinarith
    refine ⟨?_, ?_⟩
    · -- Lower bound from Stirling.le_factorial_stirling
      have hst := Stirling.le_factorial_stirling N
      have hpi : (2:ℝ) < 2*Real.pi := by linarith [Real.two_le_pi]
      have hlog_st := Real.log_le_log (by positivity) hst
      rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
        Real.log_pow,Real.log_div hN_pos.ne' (Real.exp_pos 1).ne',Real.log_exp,
        Real.log_mul (by positivity) hN_pos.ne'] at hlog_st
      have hgap : (y*Real.log y-y)-((N:ℝ)*Real.log (N:ℝ)-(N:ℝ)) ≤ Real.log y :=
        (hf_inc (by exact_mod_cast hN1) hNy).2.trans
          (mul_le_of_le_one_left hlog_nn (by linarith))
      have hyN_le : y/(N:ℝ) ≤ 2 := by
        rw [div_le_iff₀ hN_pos]
        have : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
        linarith
      have hlog_yn : Real.log y-Real.log (N:ℝ) ≤ Real.log (2*Real.pi) := by
        rw [← Real.log_div hy.ne' hN_pos.ne']
        exact Real.log_le_log (div_pos hy hN_pos) (hyN_le.trans hpi.le)
      linarith
    · -- Upper bound by induction on N using log_succ_div_bounds m 0
      have hN_ub : ∀ m:ℕ,1 ≤ m →
          Real.log (Nat.factorial m:ℝ) ≤
            (m:ℝ)*Real.log (m:ℝ)-(m:ℝ)+(1/2:ℝ)*Real.log (m:ℝ)+1 := by
        intro m hm
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction k with
        | zero => simp
        | succ j ih =>
          set n := 1+j
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr hn1
          have hstep := (log_succ_div_bounds hn1 0).1
          simp only [range_one,sum_singleton,Nat.mul_zero,zero_add,pow_one,one_mul] at hstep
          have hz_pos : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
          have hmul :=
            mul_le_mul_of_nonneg_left hstep (show (0:ℝ) ≤ (n:ℝ)+1/2 by positivity)
          have hlhs : ((n:ℝ)+1/2)*(2/((2*n+1:ℕ):ℝ)) = 1 := by
            push_cast; field_simp
          rw [hlhs,Real.log_div (by positivity) hn_pos.ne'] at hmul
          have hfac : Real.log (Nat.factorial (n+1):ℝ) =
              Real.log (Nat.factorial n:ℝ)+Real.log ((n+1:ℕ):ℝ) := by
            rw [Nat.factorial_succ,Nat.cast_mul,
              Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
              add_comm]
          change Real.log (Nat.factorial (n+1):ℝ) ≤
            ((n+1:ℕ):ℝ)*Real.log ((n+1:ℕ):ℝ)-((n+1:ℕ):ℝ) +
              (1/2:ℝ)*Real.log ((n+1:ℕ):ℝ)+1
          rw [hfac]
          have hcast : ((n+1:ℕ):ℝ) = (n:ℝ)+1 := by push_cast; rfl
          have hmul' : 1 ≤ ((n:ℝ)+1/2)*(Real.log ((n:ℝ)+1)-Real.log (n:ℝ)) := by
            rwa [hcast] at hmul
          rw [hcast]; linarith
      have h1 := hN_ub N hN1
      have h2 := (hf_inc (by exact_mod_cast hN1) hNy).1
      have h3 : Real.log (N:ℝ) ≤ Real.log y := Real.log_le_log hN_pos hNy
      linarith

lemma psi_eq (x:ℝ) : psiFn x = Chebyshev.psi x := by
  rw [psiFn,Chebyshev.psi,show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]]

set_option maxHeartbeats 2200000 in
lemma psi_step {y:ℝ} (hy : 1 ≤ y) :
    Chebyshev.psi y-Chebyshev.psi (y/6) ≤ 0.9214*y+2.5*Real.log y+2 ∧
    0.9212*y-2.5*Real.log y-3 ≤ Chebyshev.psi y := by
  rw [← psi_eq,← psi_eq]
  let g30 (m:ℕ) : ℤ := (m:ℤ)-(m/2:ℕ)-(m/3:ℕ)-(m/5:ℕ)+(m/30:ℕ)
  have hg30_per (m:ℕ) : g30 (m+30) = g30 m := by
    simp only [g30]
    have h2 : (m+30)/2 = m/2+15 := by omega
    have h3 : (m+30)/3 = m/3+10 := by omega
    have h5 : (m+30)/5 = m/5+6 := by omega
    have h30 : (m+30)/30 = m/30+1 := by omega
    rw [h2,h3,h5,h30]; push_cast; ring
  have hg30_mod (m:ℕ) : g30 m = g30 (m % 30) := by
    have hrec : ∀ q r:ℕ,g30 (r+30*q) = g30 r := by
      intro q r; induction q with
      | zero => simp
      | succ k ih => rw [show r+30*(k+1) = (r+30*k)+30 by omega,hg30_per,ih]
    conv_lhs => rw [← Nat.div_add_mod m 30,add_comm]
    exact hrec (m/30) (m % 30)
  have hg30_nn (m:ℕ) : 0 ≤ g30 m ∧ g30 m ≤ 1 := by
    rw [hg30_mod]
    have hlt : m % 30 < 30 := Nat.mod_lt m (by decide)
    have hchk : ∀ r : Fin 30,0 ≤ g30 r.1 ∧ g30 r.1 ≤ 1 := by decide
    exact hchk ⟨m % 30,hlt⟩
  have hg30_one {m:ℕ} (h1 : 1 ≤ m) (h5 : m ≤ 5) : g30 m = 1 := by
    have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  let U : ℝ := logFactFn y-logFactFn (y/2)-logFactFn (y/3) -
    logFactFn (y/5)+logFactFn (y/30)
  have hsum_d (d:ℕ) (hd : 1 ≤ d) :
      logFactFn (y/(d:ℝ)) =
        ∑ n ∈ Icc 1 ⌊y⌋₊,
          vonMangoldt n*((⌊y⌋₊/n/d:ℕ):ℝ) := by
    rw [logFactFn_eq_sum_vonMangoldt (by positivity),floor_div_nat_eq hy0.le d]
    have hsub : Icc 1 (⌊y⌋₊/d) ⊆ Icc 1 ⌊y⌋₊ := Icc_subset_Icc_right (Nat.div_le_self _ d)
    rw [sum_subset hsub (fun n hn hnot ↦ by
      have hgt : ⌊y⌋₊/d < n := by
        simp only [mem_Icc] at hn hnot; omega
      have h0 : ⌊y⌋₊/d/n = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hgt)
      rw [h0,Nat.cast_zero,mul_zero])]
    refine sum_congr rfl fun n _ ↦ by
      rw [Nat.div_div_eq_div_mul,mul_comm d n,← Nat.div_div_eq_div_mul]
  have hU_eq : U = ∑ n ∈ Icc 1 ⌊y⌋₊,
      vonMangoldt n*(g30 (⌊y⌋₊/n):ℝ) := by
    simp only [U]
    rw [logFactFn_eq_sum_vonMangoldt hy0.le,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,hsum_d 2 (by decide),
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,hsum_d 3 (by decide),
      show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,hsum_d 5 (by decide),
      show (30:ℝ) = ((30:ℕ):ℝ) by norm_num,hsum_d 30 (by decide)]
    simp only [← sum_sub_distrib,← sum_add_distrib,g30]
    refine sum_congr rfl fun n _ ↦ by
      simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]; ring
  have hpsi_le_U : psiFn y-psiFn (y/6) ≤ U := by
    rw [hU_eq]; unfold psiFn
    have hsub6 : Icc 1 ⌊y/6⌋₊ ⊆ Icc 1 ⌊y⌋₊ :=
      Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    rw [← sum_sdiff hsub6,add_sub_cancel_right]
    calc
      ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊y/6⌋₊,vonMangoldt n
        = ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊y/6⌋₊,
            vonMangoldt n*(g30 (⌊y⌋₊/n):ℝ) := by
          refine sum_congr rfl fun n hn ↦ ?_
          obtain ⟨hn1,hn2⟩ := mem_sdiff.mp hn
          obtain ⟨h1n,hny⟩ := mem_Icc.mp hn1
          have hgt6 : ⌊y⌋₊/6 < n := by
            have hfl6 : ⌊y/6⌋₊ = ⌊y⌋₊/6 := by
              simpa using floor_div_nat_eq hy0.le 6
            rw [hfl6,mem_Icc] at hn2; omega
          have hq1 : 1 ≤ ⌊y⌋₊/n := (Nat.le_div_iff_mul_le h1n).mpr (by omega)
          have hq5 : ⌊y⌋₊/n ≤ 5 := by
            by_contra! h6
            have : 6*n ≤ ⌊y⌋₊ := (Nat.le_div_iff_mul_le h1n).mp h6
            have : n ≤ ⌊y⌋₊/6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
            omega
          rw [hg30_one hq1 hq5,Int.cast_one,mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun n _ _ ↦
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (by exact_mod_cast (hg30_nn (⌊y⌋₊/n)).1)
  -- Bound U from above using Lemma 3.1
  have hlp_le (d:ℝ) (hd : 1 ≤ d) : logPos (y/d) ≤ Real.log y :=
    max_le (Real.log_nonneg hy)
      (Real.log_le_log (div_pos hy0 (by linarith)) (div_le_self hy0.le hd))
  have h1 := (stirling_logFact_bounds hy0).2
  have h2 := (stirling_logFact_bounds (show 0 < y/2 by positivity)).1
  have h3 := (stirling_logFact_bounds (show 0 < y/3 by positivity)).1
  have h5 := (stirling_logFact_bounds (show 0 < y/5 by positivity)).1
  have h30 := (stirling_logFact_bounds (show 0 < y/30 by positivity)).2
  let c30 : ℝ := (1/2)*Real.log 2+(1/3)*Real.log 3 +
    (1/5)*Real.log 5-(1/30)*Real.log 30
  have hmain_id : (y*Real.log y-y) -
      (y/2*Real.log (y/2)-y/2) -
      (y/3*Real.log (y/3)-y/3) -
      (y/5*Real.log (y/5)-y/5) +
      (y/30*Real.log (y/30)-y/30) = c30*y := by
    rw [Real.log_div hy0.ne' (by norm_num),Real.log_div hy0.ne' (by norm_num),
      Real.log_div hy0.ne' (by norm_num),Real.log_div hy0.ne' (by norm_num)]
    simp only [c30]; ring

  have hU_le : U ≤ psiFn y := by
    rw [hU_eq,psiFn]
    exact sum_le_sum fun n _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (by exact_mod_cast (hg30_nn (⌊y⌋₊/n)).2)
  have hc : 0.9212 ≤ c30 ∧ c30 ≤ 0.9214 := by
    have hlog30 : Real.log 30 = Real.log 2+Real.log 3+Real.log 5 := by
      rw [show (30:ℝ) = 2*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    have stepLog (k:ℕ) (hk : 1 ≤ k) := log_succ_div_bounds hk 4
    have a := stepLog 1 (by decide)
    have b := stepLog 2 (by decide)
    have c := stepLog 4 (by decide)
    norm_num [sum_range_succ,Real.log_div,show Real.log 4 = 2*Real.log 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num] at a b c
    simp only [c30,hlog30]
    constructor <;> linarith only [a,b,c]
  have hlp1 : logPos y = Real.log y := max_eq_right (Real.log_nonneg hy)
  have h1' := (stirling_logFact_bounds hy0).1
  have h2' := (stirling_logFact_bounds (show 0 < y/2 by positivity)).2
  have h3' := (stirling_logFact_bounds (show 0 < y/3 by positivity)).2
  have h5' := (stirling_logFact_bounds (show 0 < y/5 by positivity)).2
  have h30' := (stirling_logFact_bounds (show 0 < y/30 by positivity)).1
  refine ⟨hpsi_le_U.trans ?_,le_trans ?_ hU_le⟩
  · dsimp only [U]
    linarith only [h1,h2,h3,h5,h30,hmain_id,hlp1,mul_le_mul_of_nonneg_right hc.2 hy0.le,
      hlp_le 2 (by norm_num),hlp_le 3 (by norm_num),hlp_le 5 (by norm_num),hlp_le 30 (by norm_num)]
  · dsimp only [U]
    linarith only [h1',h2',h3',h5',h30',hmain_id,hlp1,mul_le_mul_of_nonneg_right hc.1 hy0.le,
      hlp_le 2 (by norm_num),hlp_le 3 (by norm_num),hlp_le 5 (by norm_num),hlp_le 30 (by norm_num)]



lemma L_eq (n:ℕ) : L n = Nat.lcmUpto n := by
  induction n with
  | zero => simp [L,Nat.lcmUpto]
  | succ n ih =>
    rw [L,ih,Nat.lcmUpto,Nat.lcmUpto]
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i; simp only [mem_Icc,mem_insert]; omega
    rw [e,Finset.lcm_insert]
    rfl

lemma small_psi {x:ℝ} (hx : 0 ≤ x) (hu : ⌊x⌋₊ ≤ 2000) :
    Chebyshev.psi x ≤ 112/100*x := by
  let n := ⌊x⌋₊
  have h := testL_sound small_lcm n hu
  rw [L_eq] at h
  have hm : (Nat.lcmUpto n:ℝ) ≤ (2:ℝ)^(n*8/5) := by exact_mod_cast h
  have ha := Real.log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos n)) hm
  rw [Real.log_pow] at ha
  have hb : ((n*8/5:ℕ):ℝ)*5 ≤ (n:ℝ)*8 := by exact_mod_cast Nat.div_mul_le_self (n*8) 5
  have hc : (n:ℝ) ≤ x := Nat.floor_le hx
  rw [Chebyshev.psi_eq_psi_coe_floor,Chebyshev.psi_eq_log_lcmUpto]
  change Real.log (Nat.lcmUpto n) ≤ _
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) (n*8/5))]

lemma cheap_log {x:ℝ} (hx : 2000 ≤ x) : Real.log x ≤ 7+x/2000 := by
  have hl : Real.log 2000 ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) (exp_lower_nat 8 (by norm_num))
  have hx' : 0 < x := by linarith
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < x/2000)
  rw [Real.log_div hx'.ne' (by norm_num)] at he
  linarith

lemma psi_all (x:ℝ) (hx : 0 ≤ x) : Chebyshev.psi x ≤ 112/100*x := by
  induction h : ⌊x⌋₊ using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : n ≤ 2000
    · exact small_psi hx (h.trans_le he)
    have h₀ : 2000 ≤ x := by
      apply le_trans _ (Nat.floor_le hx)
      exact_mod_cast (by omega : 2000 ≤ ⌊x⌋₊)
    have hlt : ⌊x/6⌋₊ < n := by
      apply (Nat.floor_lt (by positivity)).mpr
      have h₁ := Nat.lt_floor_add_one x
      rw [h] at h₁
      linarith
    have hrec := ih _ hlt (x/6) (by positivity) rfl
    have step := (psi_step (y:=x) (by linarith)).1
    linarith [cheap_log h₀]

theorem global_cheb : ChebGlobal := by
  refine ⟨psi_all,fun x hx => ?_⟩
  linarith [(psi_step (y:=x) (by linarith)).2,cheap_log (x:=x) (by linarith)]

end H2Proof
end

section
open Finset
namespace H2Proof.DE

-- Lane encoding,pulse trains and masked comparison adapted from @longvvy,
-- Erdos542.erdos_542.variants.only_two.R3.H1. The DE application below
-- works with two lists of signed periods and sparse jumps.

def B : ℕ := 2^64
lemma bp : 1 < B := by decide

def enc (n:ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n,f i*B^(n-1-i)

lemma enc_succ (n:ℕ) (f : ℕ → ℕ) :
    enc (n+1) f = enc n f*B+f n := by
  unfold enc
  rw [sum_range_succ,sum_mul]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc,← pow_succ,show n-1-i+1=n-i by have := mem_range.mp hi; omega]

lemma enc_add (m n:ℕ) (f : ℕ → ℕ) :
    enc (m+n) f = enc m f*B^n+enc n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [← Nat.add_assoc,enc_succ,ih,enc_succ,pow_succ]
    ring

lemma enc_lt {n:ℕ} {f : ℕ → ℕ} (h : ∀ i < n,f i < B) :
    enc n f < B^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_succ,pow_succ]
    have := Nat.mul_le_mul_right B (ih fun i hi => h i (by omega))
    rw [Nat.succ_mul] at this
    have := h n (by omega)
    omega

lemma enc_eq {n:ℕ} {f g : ℕ → ℕ} (h : ∀ i < n,f i = g i) :
    enc n f = enc n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma enc_zero {n:ℕ} {f : ℕ → ℕ} (h : ∀ i < n,f i = 0) :
    enc n f = 0 :=
  sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi),zero_mul]

def ramp (p:ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    fun i f x => let y := f x; y+(y <<< (p <<< i))

def train (p r c i:ℕ) : ℕ := if i % p = r then c else 0

lemma shiftB (x n:ℕ) : x <<< (64*n) = x*B^n := by
  rw [Nat.shiftLeft_eq,pow_mul]; rfl

lemma ramp_eq {p r c:ℕ} (hr : r < p) (k:ℕ) :
    ramp (64*p) k (c <<< (64*(p-1-r))) = enc (p*2^k) (train p r c) := by
  induction k with
  | zero =>
    change c <<< _ = _
    rw [shiftB,pow_zero,mul_one,enc,sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [train,Nat.mod_eq_of_lt hr]
    intro i hi ne
    simp [train,Nat.mod_eq_of_lt (mem_range.mp hi),ne]
  | succ k ih =>
    simp only [ramp] at ih ⊢
    rw [ih,Nat.shiftLeft_eq (64*p),Nat.mul_assoc,shiftB,pow_succ,Nat.mul_two,Nat.mul_add,
      enc_add,Nat.add_comm]
    congr 1
    apply enc_eq
    intro i _
    simp [train,Nat.add_mod]

def pulse (l h p b c:ℕ) :=
  if c == 0 then 0 else
  let r := (b+p-1-l%p)%p
  let k := Nat.log2 (h/p)+1
  ramp (64*p) k (c <<< (64*(p-1-r))) >>> (64*(p*2^k-h))

lemma pulse_eq (l h p b c:ℕ) (hp : 0 < p) (hb : 1 ≤ b) (_hb' : b ≤ p)
    (hc : c < B) :
    pulse l h p b c = enc h (fun i => if (l+i+1)%p = b%p then c else 0) := by
  unfold pulse
  split
  · rename_i e
    simp [beq_iff_eq.mp e,enc]
  let r := (b+p-1-l%p)%p
  let k := Nat.log2 (h/p)+1
  have hr : r < p := Nat.mod_lt _ hp
  have len : h ≤ p*2^k := by
    rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_log2_self))
  dsimp only
  rw [ramp_eq hr,Nat.shiftRight_eq_div_pow,pow_mul]
  change enc (p*2^k) _/B^(p*2^k-h) = _
  conv => lhs; arg 1; arg 1; rw [← Nat.add_sub_of_le len]
  rw [enc_add,Nat.mul_comm (enc h _),Nat.mul_add_div (by have := bp; positivity),Nat.div_eq_of_lt,add_zero]
  · apply enc_eq
    intro i _
    have he : (l+i+1)%p = b%p ↔ i%p = r := by
      have h₁ := Nat.mod_lt l hp
      have e : l%p+1+(b+p-1-l%p) = b+p := by omega
      rw [show (l+i+1)%p = (l%p+1+i)%p by
        rw [show l+i+1=l+1+i by omega,Nat.add_mod (l+1),Nat.add_mod (l%p+1),Nat.mod_add_mod l p 1]]
      unfold r
      change Nat.ModEq p _ _ ↔ Nat.ModEq p _ _
      constructor
      · intro z
        apply Nat.ModEq.add_left_cancel' (l%p+1)
        rw [e]
        exact z.trans (by simp [Nat.ModEq])
      · intro z
        exact (z.add_left (l%p+1)).trans (by rw [e]; simp [Nat.ModEq])
    simp [train,he]
  · apply enc_lt
    intro i _
    unfold train
    split <;> have := bp <;> omega

def pref (f : ℕ → ℕ) (i:ℕ) := ∑ j ∈ range (i+1),f j

lemma enc_pref (n:ℕ) (f : ℕ → ℕ) (h : ∑ j ∈ range n,f j < B-1) :
    enc n f*B/(B-1) = enc n (pref f) := by
  have eq : enc n f*B = (B-1)*enc n (pref f) + ∑ j ∈ range n,f j := by
    clear h
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc_succ,enc_succ,add_mul,ih,pref,sum_range_succ]
      have e : B = B-1+1 := by have := bp; omega
      generalize B-1 = c at *
      rw [e]; ring
  rw [eq,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,add_zero]

def M : ℕ := 2^63
def ones (h:ℕ) := ((1 <<< (64*h))-1)/(B-1)

lemma enc_const (n c:ℕ) : enc n (fun _ => c) = c*ones n := by
  have e : B^n = (B-1)*enc n (fun _ => 1)+1 := by
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc_succ,pow_succ,ih]
      have eq : B = B-1+1 := by have := bp; omega
      generalize B-1 = k at *
      rw [eq]; ring
  rw [ones,shiftB,one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by have := bp; omega)]
  simp [enc,mul_sum]

lemma top_bit (n:ℕ) (f : ℕ → ℕ) (hf : ∀ i < n,f i < B) (i:ℕ) (hi : i < n) :
    (enc n f).testBit (63+64*(n-1-i)) = (f i).testBit 63 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [enc_succ,Nat.add_sub_cancel]
    have e := hf n (by omega)
    by_cases h : i = n
    · subst i
      have he : (enc n f*B+f n) % 2^64 = f n := by
        change _ % B = _
        rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e]
      have H := congrArg (fun x : ℕ => x.testBit 63) he
      rw [Nat.testBit_mod_two_pow] at H
      simpa using H
    · rw [show 63+64*(n-i) = 63+64*(n-1-i)+64 by omega,← Nat.testBit_div_two_pow]
      change ((_+_)/B).testBit _ = _
      rw [Nat.mul_comm,Nat.mul_add_div (by decide : 0 < B),Nat.div_eq_of_lt e,add_zero]
      exact ih (fun j hj => hf j (by omega)) (by omega)

def maskCheck (n c x y:ℕ) :=
  let mask := M*ones n
  ((mask+c*ones n+y-x) &&& mask) == mask

lemma mask_spec {n c:ℕ} {f g : ℕ → ℕ} (hc : c ≤ M/2)
    (hf : ∀ i < n,f i < M/2) (hg : ∀ i < n,g i < M/2)
    (ok : maskCheck n c (enc n f) (enc n g) = true) :
    ∀ i < n,f i ≤ c+g i := by
  let z (i:ℕ) := M+c+g i-f i
  have eq : M*ones n+c*ones n+enc n g-enc n f = enc n z := by
    apply Nat.sub_eq_of_eq_add
    rw [← enc_const,← enc_const]
    simp only [enc,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := hf i (mem_range.mp hi)
    rw [← add_mul,← add_mul,← add_mul]
    congr 1
    unfold z
    omega
  intro i hi
  unfold maskCheck at ok
  dsimp only at ok
  rw [beq_iff_eq,eq,← enc_const] at ok
  have bit := congrArg (fun x : ℕ => x.testBit (63+64*(n-1-i))) ok
  have hz : ∀ j < n,z j < B := by
    intro j hj
    have := hg j hj
    unfold z
    unfold M B at *
    omega
  rw [Nat.testBit_and,top_bit n z hz i hi,
    top_bit n (fun _ => M) (by intros; decide) i hi] at bit
  have mb : M.testBit 63 = true := by decide
  rw [mb,Bool.and_true,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at bit
  by_contra! h
  have he : z i < 2^63 := by unfold z M; omega
  rw [Nat.div_eq_of_lt he] at bit
  contradiction

end H2Proof.DE
end

section
open Finset
namespace H2Proof.DE

def rows (l h:ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => pulse l h (d+1) (d+1) 1+rows l h ds

def ticks (t:ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (if t % (d+1) = 0 then 1 else 0)+ticks t ds

def counts (t:ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => t/(d+1)+counts t ds

def tracks (l h:ℕ) (ds : List ℕ) :=
  counts l ds*ones h+rows l h ds*B/(B-1)

lemma enc_plus (n:ℕ) (f g : ℕ → ℕ) :
    enc n f+enc n g = enc n (fun i => f i+g i) := by
  simp only [enc,add_mul,sum_add_distrib]

lemma enc_scale (n c:ℕ) (f : ℕ → ℕ) :
    c*enc n f = enc n (fun i => c*f i) := by
  simp only [enc,mul_sum,mul_assoc]

lemma rows_eq (l h:ℕ) (ds : List ℕ) :
    rows l h ds = enc h (fun i => ticks (l+i+1) ds) := by
  induction ds with
  | nil => simp [rows,ticks,enc]
  | cons d ds ih =>
    rw [rows,ih,pulse_eq _ _ _ _ _ (by omega) (by omega) le_rfl bp,Nat.mod_self,enc_plus]
    rfl

lemma counts_next (l:ℕ) (ds : List ℕ) :
    counts (l+1) ds = counts l ds+ticks (l+1) ds := by
  induction ds with
  | nil => simp [counts,ticks]
  | cons d ds ih =>
    rw [counts,counts,ticks,ih]
    have h : (l+1)/(d+1) = l/(d+1)+(if (l+1)%(d+1) = 0 then 1 else 0) := by
      rw [Nat.succ_div]
      simp only [Nat.dvd_iff_mod_eq_zero]
    rw [h]; omega

lemma counts_sum (l h:ℕ) (ds : List ℕ) :
    counts (l+h) ds = counts l ds + ∑ j ∈ range h,ticks (l+j+1) ds := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc,counts_next,ih,sum_range_succ,Nat.add_assoc]

lemma counts_bound (t:ℕ) (ds : List ℕ) : counts t ds ≤ ds.length*t := by
  induction ds with
  | nil => simp [counts]
  | cons d ds ih =>
    rw [counts,List.length_cons,Nat.succ_mul]
    have := Nat.div_le_self t (d+1)
    omega

lemma tracks_eq {l h:ℕ} (hl : l+h ≤ 400000) {ds : List ℕ} (hd : ds.length ≤ 2048) :
    tracks l h ds = enc h (fun i => counts (l+i+1) ds) := by
  have hh : ∑ j ∈ range h,ticks (l+j+1) ds < B-1 := by
    have hb := (counts_bound (l+h) ds).trans (Nat.mul_le_mul hd hl)
    rw [counts_sum] at hb
    unfold B
    omega
  rw [tracks,rows_eq,enc_pref _ _ hh,← enc_const,enc_plus]
  apply enc_eq
  intro i _
  exact (counts_sum l (i+1) ds).symm

def jumps (t:ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,c)::ws => (if m ≤ t then c else 0)+jumps t ws

def packedJumps (l h:ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,c)::ws => c*ones (min h (l+h+1-m))+packedJumps l h ws

lemma enc_jump (l h m c:ℕ) : c*ones (min h (l+h+1-m)) =
    enc h (fun i => if m ≤ l+i+1 then c else 0) := by
  let a := h-min h (l+h+1-m)
  let b := min h (l+h+1-m)
  have ha : a+b=h := by unfold a b; omega
  rw [← enc_const]
  conv_rhs => arg 1; rw [← ha]
  rw [enc_add,enc_zero (n:=a) (f:=fun i => if m ≤ l+i+1 then c else 0) (by
    intro i hi
    exact if_neg (by unfold a at hi; omega)),zero_mul,zero_add]
  apply enc_eq
  intro i hi
  exact (if_pos (by unfold a b at *; omega)).symm

lemma packed_eq (l h:ℕ) (ws : List (ℕ × ℕ)) :
    packedJumps l h ws = enc h (fun i => jumps (l+i+1) ws) := by
  induction ws with
  | nil => simp [packedJumps,jumps,enc]
  | cons x ws ih =>
    rcases x with ⟨m,c⟩
    rw [packedJumps,enc_jump,ih,enc_plus]
    rfl

lemma jumps_le (t u:ℕ) (h : t ≤ u) (ws : List (ℕ × ℕ)) : jumps t ws ≤ jumps u ws := by
  induction ws with
  | nil => exact le_rfl
  | cons x ws ih =>
    rcases x with ⟨m,c⟩
    rw [jumps,jumps]
    split_ifs <;> omega

def unitDE : ℕ := 1073741824
structure System where
  d : ℕ
  low : ℕ
  high : ℕ
  pos : List ℕ
  neg : List ℕ
  down : List (ℕ × ℕ)
  up : List (ℕ × ℕ)

def systemOK (a : System) := a.pos.length ≤ 2048 ∧ a.neg.length ≤ 2048 ∧
  a.low ≤ unitDE ∧ a.high ≤ unitDE ∧ jumps 400000 a.down ≤ 1000*unitDE ∧
  jumps 400000 a.up ≤ 1000*unitDE

def middle (a : System) (t:ℕ) :=
  unitDE+unitDE*counts t a.neg ≤ unitDE*counts t a.pos+a.low*counts t [a.d]+jumps t a.down ∧
  unitDE*counts t a.pos+a.high*counts t [a.d] ≤ unitDE+unitDE*counts t a.neg+jumps t a.up

def check (a : System) (l h:ℕ) :=
  let x := unitDE*tracks l h a.pos
  let y := unitDE*ones h+unitDE*tracks l h a.neg
  let z := tracks l h [a.d]
  maskCheck h 0 y (x+a.low*z+packedJumps l h a.down) &&
  maskCheck h 0 (x+a.high*z) (y+packedJumps l h a.up)

lemma check_sound {a : System} (ha : systemOK a) {l h:ℕ} (hl : l+h ≤ 400000)
    (ok : check a l h = true) {t:ℕ} (ht : l < t) (hu : t ≤ l+h) : middle a t := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ha
  have bounds (i:ℕ) (hi : i < h) :
      unitDE*counts (l+i+1) a.pos+a.low*counts (l+i+1) [a.d]+jumps (l+i+1) a.down < M/2 ∧
      unitDE*counts (l+i+1) a.pos+a.high*counts (l+i+1) [a.d] < M/2 ∧
      unitDE+unitDE*counts (l+i+1) a.neg+jumps (l+i+1) a.up < M/2 := by
    have he : l+i+1 ≤ 400000 := by omega
    have hp := (counts_bound _ a.pos).trans (Nat.mul_le_mul h1 he)
    have hn := (counts_bound _ a.neg).trans (Nat.mul_le_mul h2 he)
    have hs := (counts_bound _ [a.d]).trans (Nat.mul_le_mul (Nat.le_refl _) he)
    have hx := Nat.mul_le_mul h3 hs
    have hy := Nat.mul_le_mul h4 hs
    have hm := (jumps_le _ _ he a.down).trans h5
    have hn' := (jumps_le _ _ he a.up).trans h6
    simp only [List.length_cons,List.length_nil,zero_add,one_mul] at hx hy
    unfold unitDE M at *
    omega
  unfold check at ok
  dsimp only at ok
  rw [Bool.and_eq_true,tracks_eq hl h1,tracks_eq hl h2,
    tracks_eq hl (show [a.d].length ≤ 2048 by simp),← enc_const,packed_eq,packed_eq,
    enc_scale,enc_scale,enc_scale,enc_scale] at ok
  simp only [enc_plus] at ok
  let i := t-l-1
  have hi : i < h := by unfold i; omega
  have eq : t = l+i+1 := by unfold i; omega
  have lo := mask_spec (by decide : 0 ≤ M/2)
    (fun i hi => by have := (bounds i hi).2.2; omega)
    (fun i hi => (bounds i hi).1) ok.1 i hi
  have up := mask_spec (by decide : 0 ≤ M/2)
    (fun i hi => (bounds i hi).2.1)
    (fun i hi => (bounds i hi).2.2) ok.2 i hi
  rw [eq]
  simp only [Nat.zero_add] at lo up
  exact ⟨lo,up⟩
end H2Proof.DE
end

section
namespace H2Proof.DE
def pos3618part0 : List ℕ := [ 0,5,9,13,14,20,21,25,32,33,34,37,38,45,50,54,
    56,57,61,64,68,73,76,81,84,85,86,90,92,93,94,105,
    110,114,117,118,121,122,128,132,133,140,141,142,144,145,154,157,
    158,160,165,176,177,182,184,186,193,200,201,202,204,205,208,209,
    212,213,214,216,217,218,220,225,234,236,246,248,252,253,258,261,
    264,266,273,277,286,290,294,297,298,300,301,302,304,308,313,318,
    320,322,325,326 ]
def pos3618part100 : List ℕ := [ 328,329,333,334,338,340,345,354,357,361,364,370,376,380,381,385,
    389,390,392,393,394,397,402,406,410,412,414,416,421,426,436,444,
    445,446,450,452,453,457,461,465,468,470,472,477,480,481,484,488,
    492,496,500,501,504,509,510,513,514,516,518,525,526,532,534,536,
    537,541,542,544,545,550,552,553,558,561,564,565,569,572,578,580,
    582,585,588,590,596,610,613,621,622,625,628,632,633,634,648,654,
    661,666,668,670 ]
def pos3618part200 : List ℕ := [ 673,678,680,684,686,688,689,693,694,696,697,698,702,705,706,712,
    713,716,717,720,722,730,733,736,744,745,748,752,754,757,762,765,
    766,769,770,777,778,780,784,788,790,792,793,797,798,801,802,806,
    812,814,816,817,830,834,837,841,842,848,850,857,861,864,865,868,
    869,870,877,878,885,888,892,894,897,898,900,904,909,912,913,916,
    920,921,922,925,929,932,933,938,942,948,950,954,957,958,964,965,
    972,973,978,981 ]
def pos3618part300 : List ℕ := [ 984,988,992,994,997,1002,1005,1006,1010,1017,1026,1036,1040,1041,1042,1045,
    1046,1054,1056,1058,1066,1072,1076,1078,1080,1081,1093,1098,1100,1109,1110,1113,
    1114,1118,1120,1121,1125,1132,1134,1136,1137,1138,1140,1141,1144,1146,1148,1153,
    1154,1156,1158,1164,1166,1168,1173,1176,1185,1188,1189,1190,1194,1197,1198,1201,
    1202,1204,1206,1210,1213,1217,1218,1225,1226,1229,1233,1237,1240,1242,1246,1252,
    1253,1254,1256,1260,1261,1262,1266,1270,1272,1281,1284,1285,1289,1292,1293,1298,
    1301,1305,1312,1314 ]
def pos3618part400 : List ℕ := [ 1316,1317,1321,1325,1328,1329,1332,1336,1338,1342,1344,1345,1346,1348,1350,1353,
    1354,1356,1362,1364,1365,1370,1378,1381,1382,1384,1386,1388,1390,1392,1396,1400,
    1401,1402,1404,1409,1410,1414,1416,1417,1429,1436,1437,1440,1453,1456,1460,1464,
    1465,1468,1472,1476,1477,1481,1485,1496,1500,1501,1506,1508,1512,1513,1516,1517,
    1521,1526,1528,1534,1536,1537,1540,1545,1553,1554,1560,1562,1564,1568,1573,1576,
    1584,1588,1589,1590,1593,1602,1609,1617,1621,1622,1630,1632,1638,1640,1641,1642,
    1645,1648,1650,1653 ]
def pos3618part500 : List ℕ := [ 1654,1657,1660,1670,1672,1677,1678,1684,1686,1688,1690,1702,1705,1706,1710,1712,
    1713,1716,1717,1721,1725,1726,1730,1734,1738,1744,1750,1753,1756,1760,1761,1762,
    1764,1765,1768,1769,1773,1778,1780,1784,1792,1793,1794,1796,1798,1802,1805,1806,
    1813,1816,1818,1820,1821,1828,1829,1834,1836,1837,1838,1840,1842,1850,1852,1856,
    1857,1864,1869,1873,1881,1882,1890,1892,1893,1894,1896,1902,1905,1908,1913,1914,
    1918,1920,1922,1926,1928,1933,1936,1937,1938,1940,1941,1942,1944,1953,1956,1958,
    1960,1962,1965,1966 ]
def pos3618part600 : List ℕ := [ 1968,1973,1976,1980,1981,1982,1984,1990,1993,1994,2001,2004,2009,2017,2018,2020,
    2025,2029,2030,2032,2037,2040,2041,2044,2045,2046,2048,2050,2058,2061,2065,2070,
    2072,2076,2077,2089,2094,2097,2100,2101,2102,2104,2116,2118,2121,2122,2125,2126,
    2129,2137,2144,2146,2148,2154,2156,2158,2164,2166,2169,2170,2172,2173,2176,2180,
    2181,2182,2185,2188,2189,2190,2193,2194,2198,2200,2205,2209,2214,2216,2217,2218,
    2225,2226,2228,2230,2233,2244,2245,2248,2252,2256,2257,2261,2262,2270,2278,2282,
    2284,2290,2301,2304 ]
def pos3618part700 : List ℕ := [ 2305,2306,2314,2316,2318,2320,2322,2325,2326,2328,2334,2341,2345,2352,2358,2360,
    2361,2362,2368,2369,2373,2385,2390,2394,2401,2406,2412,2414,2417,2418,2425,2426,
    2428,2432,2433,2434,2441,2442,2445,2448,2452,2454,2457,2460,2461,2462,2468,2469,
    2470,2473,2477,2478,2480,2482,2486,2488,2489,2490,2494,2496,2497,2500,2506,2508,
    2512,2514,2516,2517,2518,2529,2532,2536,2544,2553,2557,2558,2560,2561,2562,2565,
    2566,2568,2570,2572,2576,2577,2580,2581,2586,2588,2589,2593,2598,2601,2602,2604,
    2605,2610,2613,2614 ]
def pos3618part800 : List ℕ := [ 2617,2621,2622,2626,2628,2630,2637,2640,2641,2642,2648,2650,2652,2653,2660,2668,
    2669,2680,2700,2704,2705,2720,2721,2722,2732,2733,2734,2742,2745,2746,2756,2758,
    2760,2761,2770,2772,2778,2784,2786,2797,2804,2806,2810,2812,2813,2814,2817,2822,
    2826,2830,2837,2838,2840,2844,2845,2853,2854,2857,2858,2862,2865,2866,2868,2869,
    2877,2880,2884,2885,2892,2893,2898,2900,2901,2905,2909,2910,2912,2917,2920,2922,
    2925,2928,2930,2932,2934,2940,2941,2946,2948,2950,2957,2958,2961,2964,2965,2972,
    2973,2976,2977,2980 ]
def pos3618part900 : List ℕ := [ 2981,2982,2985,2986,2989,2990,2992,2994,2997,3002,3004,3006,3009,3012,3016,3021,
    3026,3028,3029,3030,3034,3038,3042,3044,3045,3046,3052,3056,3061,3062,3064,3065,
    3070,3072,3076,3084,3085,3089,3090,3092,3093,3094,3096,3097,3098,3100,3101,3102,
    3105,3106,3112,3116,3117,3126,3130,3132,3133,3134,3138,3141,3142,3146,3148,3150,
    3152,3154,3157,3160,3161,3165,3172,3182,3188,3189,3192,3193,3196,3197,3198,3201,
    3204,3206,3209,3213,3214,3217,3222,3225,3226,3229,3232,3234,3237,3238,3240,3241,
    3246,3253,3254,3260 ]
def pos3618part1000 : List ℕ := [ 3262,3264,3268,3269,3272,3273,3276,3278,3280,3286,3289,3290,3292,3294,3304,3305,
    3308,3313,3314,3316,3317,3325,3326,3333,3336,3337,3340,3348,3350,3352,3353,3364,
    3368,3376,3378,3382,3384,3385,3386,3389,3393,3396,3397,3400,3402,3408,3409,3414,
    3417,3418,3420,3426,3430,3436,3438,3441,3442,3445,3452,3454,3457,3458,3465,3472,
    3481,3485,3486,3488,3492,3493,3496,3497,3502,3504,3505,3512,3517,3520,3522,3533,
    3541,3542,3544,3550,3553,3560,3562,3565,3568,3573,3577,3578,3586,3588,3594,3598,
    3600,3601,3602,3610 ]
def pos3618 : List ℕ := pos3618part0 ++ pos3618part100 ++ pos3618part200 ++ pos3618part300 ++ pos3618part400 ++ pos3618part500 ++ pos3618part600 ++ pos3618part700 ++ pos3618part800 ++ pos3618part900 ++ pos3618part1000
def neg3618part0 : List ℕ := [ 1,2,4,6,10,12,16,18,22,28,29,30,36,40,41,42,
    46,52,58,60,65,66,69,70,72,77,78,82,88,96,100,101,
    102,104,106,108,109,112,113,126,129,130,136,137,138,148,150,153,
    156,162,164,166,169,172,173,178,180,181,185,189,190,192,194,196,
    198,210,221,222,226,228,229,230,232,237,238,240,245,250,254,256,
    257,262,265,268,270,272,276,280,281,282,284,285,289,292,306,309,
    310,312,316,317 ]
def neg3618part100 : List ℕ := [ 321,330,336,344,346,348,352,353,356,358,365,366,369,372,373,378,
    382,384,388,396,398,400,401,405,408,409,417,418,420,425,428,429,
    430,432,433,434,437,438,441,442,448,454,456,460,462,464,466,469,
    473,478,482,486,490,493,497,498,502,505,508,517,520,522,529,533,
    540,546,554,556,560,562,568,570,573,576,581,586,589,592,594,597,
    598,600,601,605,606,608,609,612,614,616,617,618,626,630,637,640,
    641,642,644,645 ]
def neg3618part200 : List ℕ := [ 646,650,652,653,657,658,660,662,664,669,672,676,677,681,682,690,
    700,704,708,709,714,718,726,729,732,738,740,741,742,750,753,756,
    758,760,761,768,772,776,781,785,786,789,794,796,804,805,808,810,
    813,820,821,822,825,826,828,829,833,838,852,853,856,858,860,862,
    873,876,880,882,884,886,889,893,896,901,902,905,906,910,914,918,
    928,934,936,937,940,941,945,946,952,956,961,966,968,969,970,976,
    977,982,985,986 ]
def neg3618part300 : List ℕ := [ 990,993,996,1000,1001,1004,1008,1009,1012,1014,1018,1020,1021,1022,1029,1030,
    1032,1033,1037,1038,1044,1048,1050,1053,1060,1062,1064,1065,1068,1069,1073,1084,
    1085,1086,1089,1090,1092,1094,1096,1101,1102,1104,1105,1108,1112,1116,1117,1122,
    1128,1129,1130,1145,1150,1152,1157,1161,1162,1165,1170,1172,1177,1180,1181,1184,
    1186,1192,1193,1200,1208,1212,1216,1220,1221,1222,1228,1230,1234,1236,1238,1244,
    1245,1248,1257,1258,1264,1265,1269,1276,1278,1280,1282,1288,1290,1294,1296,1297,
    1300,1302,1306,1308 ]
def neg3618part400 : List ℕ := [ 1309,1310,1318,1320,1326,1333,1334,1337,1341,1352,1357,1360,1361,1366,1369,1372,
    1373,1377,1380,1389,1393,1397,1398,1405,1406,1408,1413,1418,1422,1425,1426,1428,
    1432,1433,1434,1438,1441,1442,1445,1446,1450,1452,1454,1458,1461,1462,1470,1473,
    1478,1480,1482,1486,1488,1489,1490,1492,1494,1497,1498,1504,1505,1509,1510,1514,
    1522,1525,1530,1532,1533,1541,1542,1544,1546,1548,1550,1552,1557,1558,1561,1566,
    1569,1570,1577,1578,1580,1581,1582,1585,1594,1596,1597,1598,1600,1604,1605,1606,
    1608,1612,1613,1614 ]
def neg3618part500 : List ℕ := [ 1618,1620,1625,1626,1629,1633,1634,1636,1644,1652,1656,1658,1661,1662,1666,1668,
    1669,1676,1685,1692,1694,1696,1697,1698,1701,1704,1708,1720,1722,1728,1729,1732,
    1737,1740,1741,1742,1746,1748,1752,1757,1758,1766,1770,1776,1777,1782,1785,1786,
    1788,1789,1797,1800,1801,1809,1810,1822,1825,1830,1832,1833,1841,1845,1846,1854,
    1860,1865,1866,1868,1870,1872,1876,1877,1878,1884,1885,1886,1888,1897,1900,1901,
    1904,1906,1909,1912,1917,1929,1930,1932,1945,1946,1948,1950,1954,1957,1964,1969,
    1972,1977,1978,1985 ]
def neg3618part600 : List ℕ := [ 1986,1989,1992,1996,1998,2000,2002,2005,2010,2012,2013,2014,2016,2021,2026,2028,
    2034,2036,2038,2052,2053,2054,2062,2064,2066,2068,2073,2080,2081,2082,2084,2085,
    2086,2088,2090,2092,2093,2098,2108,2109,2110,2112,2113,2117,2120,2128,2130,2133,
    2134,2136,2138,2140,2142,2145,2152,2153,2157,2160,2161,2162,2178,2184,2192,2197,
    2201,2202,2206,2210,2212,2220,2221,2229,2232,2234,2236,2237,2238,2241,2242,2246,
    2250,2254,2260,2264,2265,2266,2268,2269,2272,2273,2277,2280,2281,2286,2288,2289,
    2292,2293,2296,2297 ]
def neg3618part700 : List ℕ := [ 2300,2308,2309,2310,2313,2317,2329,2332,2333,2336,2337,2338,2340,2342,2344,2346,
    2350,2353,2354,2356,2364,2370,2372,2376,2377,2378,2380,2381,2382,2386,2388,2389,
    2392,2396,2397,2398,2404,2405,2408,2409,2410,2413,2416,2421,2422,2430,2436,2437,
    2440,2444,2446,2450,2453,2458,2464,2466,2472,2476,2481,2484,2485,2493,2502,2504,
    2505,2509,2513,2520,2521,2525,2530,2533,2538,2541,2542,2545,2548,2550,2552,2554,
    2556,2569,2578,2584,2585,2590,2592,2594,2597,2606,2608,2612,2616,2620,2625,2629,
    2632,2633,2634,2638 ]
def neg3618part800 : List ℕ := [ 2646,2656,2657,2658,2662,2664,2665,2666,2670,2673,2676,2677,2678,2682,2684,2685,
    2686,2688,2689,2692,2693,2696,2697,2698,2701,2702,2706,2709,2710,2712,2713,2714,
    2716,2718,2725,2728,2729,2730,2736,2738,2740,2741,2748,2750,2752,2754,2757,2764,
    2765,2766,2768,2769,2773,2776,2777,2781,2785,2788,2790,2793,2794,2796,2800,2801,
    2802,2805,2809,2818,2820,2821,2828,2829,2832,2833,2836,2842,2846,2848,2850,2856,
    2860,2864,2873,2876,2878,2881,2886,2894,2896,2902,2904,2908,2913,2914,2916,2918,
    2921,2926,2929,2936 ]
def neg3618part900 : List ℕ := [ 2937,2938,2944,2945,2952,2953,2954,2956,2962,2966,2968,2970,2984,2993,2998,3000,
    3001,3008,3010,3013,3017,3018,3020,3022,3025,3033,3036,3040,3048,3053,3054,3057,
    3058,3060,3066,3069,3073,3078,3080,3081,3082,3088,3108,3109,3110,3114,3118,3120,
    3121,3125,3128,3129,3136,3137,3144,3153,3156,3162,3164,3166,3168,3169,3170,3177,
    3180,3181,3186,3190,3200,3202,3205,3208,3216,3218,3220,3228,3236,3242,3244,3245,
    3250,3252,3256,3258,3261,3265,3270,3277,3281,3285,3288,3296,3297,3298,3300,3301,
    3306,3309,3310,3312 ]
def neg3618part1000 : List ℕ := [ 3318,3321,3322,3328,3330,3332,3334,3341,3342,3344,3345,3346,3354,3357,3358,3360,
    3362,3366,3369,3370,3372,3373,3377,3381,3388,3390,3394,3398,3404,3405,3406,3412,
    3413,3416,3421,3422,3425,3432,3433,3434,3440,3444,3448,3450,3453,3456,3460,3461,
    3462,3466,3468,3469,3470,3476,3477,3484,3489,3490,3494,3498,3501,3506,3510,3513,
    3514,3516,3521,3525,3526,3528,3529,3530,3532,3534,3537,3538,3540,3546,3552,3556,
    3557,3558,3561,3564,3566,3569,3570,3580,3582,3584,3585,3589,3592,3593,3596,3597,
    3604,3605,3606,3612 ]
def neg3618part1100 : List ℕ := [ 3613,3614,3616 ]
def neg3618 : List ℕ := neg3618part0 ++ neg3618part100 ++ neg3618part200 ++ neg3618part300 ++ neg3618part400 ++ neg3618part500 ++ neg3618part600 ++ neg3618part700 ++ neg3618part800 ++ neg3618part900 ++ neg3618part1000 ++ neg3618part1100
set_option maxRecDepth 16000 in
def sys3618 : System := ⟨3617,30582009,30582010,
  pos3618,neg3618,
  [ (3667,1043159815),(3669,1073741824),(4579,1073741824),(4602,1073741824),(4633,1073741824),(4713,1073741824),(4714,1073741824),(4758,1073741824),(4763,1073741824),(4765,1073741824),(4766,1073741824),(4771,1073741824),(4777,1073741824),(4778,1073741824),(4781,1073741824),(4843,1073741824),
    (4845,1073741824),(4846,1073741824),(4847,1073741824),(4849,1073741824),(4853,1073741824),(4857,1073741824),(4863,1073741824),(4885,1073741824),(8553,1043159815),(8557,1073741824),(8561,1073741824),(8572,1073741824),(11761,1043159815),(11763,1073741824),(14311,1073741824),(14373,1073741824),
    (14377,1073741824),(14382,1073741824),(14383,1073741824),(14394,1073741824),(14395,1073741824),(14513,1043159815),(14517,1073741824),(14527,1073741824),(14531,1073741824) ],
  [ (3618,30582010),(3619,1073741824),(3621,1073741824),(3633,1073741824),(3634,1073741824),(3638,1073741824),(3691,1073741824),(3730,1073741824),(3731,1073741824),(3733,1073741824),(3858,1073741824),(3926,1073741824),(3934,1073741824),(3945,1073741824),(4091,1073741824),(4093,1073741824),
    (4094,1073741824),(4099,1073741824),(6311,1073741824),(6323,1073741824),(6366,1073741824),(6367,1073741824),(6369,1073741824),(6986,1073741824),(6987,1073741824),(7013,1073741824),(7021,1073741824),(9932,30582010),(10295,1073741824),(10311,1073741824),(10313,1073741824),(10331,1073741824),
    (10333,1073741824),(13151,30582010),(13180,1073741824),(13183,1073741824),(13185,1073741824),(13187,1073741824),(15923,30582010),(15928,1073741824),(180569,302448626),(180570,1073741824),(182965,30582010),(182970,1073741824),(182990,1073741824),(182999,1073741824) ]⟩
set_option maxRecDepth 8000 in
private def sys3618_ok_pf : PLift (systemOK sys3618) := ⟨by
  unfold systemOK
  decide +kernel⟩

theorem sys3618_ok : systemOK sys3618 := sys3618_ok_pf.down
end H2Proof.DE
end

section
namespace H2Proof.DE

def Swept (i:ℕ) := ∀ t:ℕ,1 ≤ t → t ≤ 4096*i → middle sys3618 t

lemma swept0 : Swept 0 := by
  intro t ht h
  omega

lemma sweepNext {i:ℕ} (prev : Swept i) (hi : i < 97)
    (ok : check sys3618 (4096*i) 4096 = true) : Swept (Nat.succ i) := by
  intro t ht h
  rcases le_or_gt t (4096*i) with h'|h'
  · exact prev t ht h'
  exact check_sound sys3618_ok (by omega) ok h' (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept6_pf : PLift (Swept 6) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept0⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept12_pf : PLift (Swept 12) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept6_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept18_pf : PLift (Swept 18) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept12_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept24_pf : PLift (Swept 24) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept18_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept30_pf : PLift (Swept 30) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept24_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept36_pf : PLift (Swept 36) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept30_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept42_pf : PLift (Swept 42) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept36_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept48_pf : PLift (Swept 48) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept42_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept54_pf : PLift (Swept 54) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept48_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept60_pf : PLift (Swept 60) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept54_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept66_pf : PLift (Swept 66) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept60_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept72_pf : PLift (Swept 72) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept66_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept78_pf : PLift (Swept 78) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept72_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept84_pf : PLift (Swept 84) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept78_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept90_pf : PLift (Swept 90) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept84_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept96_pf : PLift (Swept 96) := ⟨by
  iterate 6 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept90_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def swept97_pf : PLift (Swept 97) := ⟨by
  iterate 1 refine sweepNext ?_ (by decide) (by decide +kernel)
  exact swept96_pf.down⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private def mid3618_tail_pf : PLift (check sys3618 397312 2688 = true) := ⟨by decide +kernel⟩

theorem mid3618 (t:ℕ) (ha : 1 ≤ t) (hb : t ≤ 400000) : middle sys3618 t := by
  rcases le_or_gt t 397312 with h|h
  · exact swept97_pf.down t ha h
  exact check_sound sys3618_ok (by decide) mid3618_tail_pf.down h hb

end H2Proof.DE
end

section
namespace H2Proof.DE

def scale : ℕ := 1152921504606846976

def logTerm (q k:ℕ) := (2*k+1)*(2*q+1)^(2*k+1)
def logStep (q:ℕ) : ℕ → ℕ
  | 0 => 2*scale/logTerm q 0
  | k+1 => logStep q k+2*scale/logTerm q (k+1)

def logLo : ℕ → ℕ
  | 0 => 0
  | i+1 => logLo i+logStep (i+1) 6

def logHi : ℕ → ℕ
  | 0 => 0
  | i+1 => logHi i+(logStep (i+1) 6+8 +
    2*scale/(15*(2*(i+1)+1)^13*((2*(i+1)+1)^2-1)))

def approx (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => f d/(d+1)+approx f ds

def balanced (a : System) :=
  let x := approx (fun _ => scale) a.pos
  let y := approx (fun _ => scale) a.neg
  (x+a.pos.length)*unitDE*(a.d+1)+a.low*scale ≤ y*unitDE*(a.d+1) ∧
  (y+a.neg.length)*unitDE*(a.d+1) ≤ x*unitDE*(a.d+1)+a.high*scale

def entropy (a : System) :=
  let p := approx logHi a.pos+a.pos.length
  let q := approx logLo a.neg
  let p' := approx logLo a.pos
  let q' := approx logHi a.neg+a.neg.length
  let D := unitDE*(a.d+1)
  100026*scale*D+100000*(p*D+a.high*logHi a.d) ≤ 100000*q*D ∧
  100000*q'*D ≤ 100027*scale*D+100000*(p'*D+a.low*logLo a.d)

def weightCost : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i,v)::xs => v*1000000000/(i*unitDE)+1+weightCost xs

def finalDown (a : System) (n:ℕ) :=
  (n+1,unitDE*(a.pos.length+1)+a.high-jumps n a.down) :: a.down
def finalUp (a : System) (n:ℕ) :=
  (n+1,unitDE*(a.neg.length-1)-jumps n a.up) :: a.up

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private def balance_ok_pf : PLift (balanced sys3618) := ⟨by unfold balanced; decide +kernel⟩

theorem balance_ok : balanced sys3618 := balance_ok_pf.down

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private def entropy_ok_pf : PLift (entropy sys3618) := ⟨by unfold entropy; decide +kernel⟩

theorem entropy_ok : entropy sys3618 := entropy_ok_pf.down

set_option maxRecDepth 12000 in
private def sizes_ok_pf : PLift (sys3618.pos.length = 1100 ∧ sys3618.neg.length = 1103 ∧
    sys3618.d = 3617 ∧ sys3618.low = 30582009 ∧ sys3618.high = 30582010) := ⟨by decide +kernel⟩

theorem sizes_ok : sys3618.pos.length = 1100 ∧ sys3618.neg.length = 1103 ∧
    sys3618.d = 3617 ∧ sys3618.low = 30582009 ∧ sys3618.high = 30582010 := sizes_ok_pf.down

set_option maxRecDepth 12000 in
private def cost_ok_pf : PLift (
    weightCost (finalDown sys3618 400000) ≤ 9190000 ∧
    weightCost (finalUp sys3618 400000) ≤ 9360000) := ⟨by decide +kernel⟩

theorem cost_ok :
    weightCost (finalDown sys3618 400000) ≤ 9190000 ∧
    weightCost (finalUp sys3618 400000) ≤ 9360000 := cost_ok_pf.down

end H2Proof.DE
end

section
open Finset Real
noncomputable section
namespace H2Proof.DE

lemma round_nat (a b:ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb),div_le_iff₀ (Nat.cast_pos.mpr hb)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a/b)) hb).le

lemma term_bounds (q k:ℕ) :
    let y := (scale:ℝ)*(2/(logTerm q k:ℝ))
    ((2*scale/logTerm q k:ℕ):ℝ) ≤ y ∧ y ≤ ((2*scale/logTerm q k:ℕ):ℝ)+1 := by
  have h := round_nat (2*scale) (logTerm q k) (by unfold logTerm; positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ),mul_div_assoc] at h
  exact h

lemma terms_bounds (q k:ℕ) :
    let y := (scale:ℝ)*(∑ j ∈ range (k+1),2/(logTerm q j:ℝ))
    (logStep q k:ℝ) ≤ y ∧ y ≤ (logStep q k:ℝ) + ↑(k+1:ℕ) := by
  induction k with
  | zero => simpa [logStep] using term_bounds q 0
  | succ k ih =>
    dsimp only
    rw [sum_range_succ,mul_add,logStep,Nat.cast_add,Nat.cast_add_one]
    exact ⟨add_le_add ih.1 (term_bounds q _).1,by linarith [ih.2,(term_bounds q (k+1)).2]⟩

lemma log_scaled (n:ℕ) :
    (logLo n:ℝ) ≤ (scale:ℝ)*log (↑(n+1:ℕ):ℝ) ∧
    (scale:ℝ)*log (↑(n+1:ℕ):ℝ) ≤ (logHi n:ℝ) := by
  induction n with
  | zero => simp [logLo,logHi]
  | succ n ih =>
    let q := n+1
    let r := 15*(2*q+1)^13*((2*q+1)^2-1)
    have hr : 0 < r := by
      have h : 1 < (2*q+1)^2 := by exact one_lt_pow₀ (by unfold q; omega) (by decide)
      unfold r
      exact Nat.mul_pos (by positivity) (by omega)
    let V := (∑ j ∈ range (6+1),(2:ℝ)/(logTerm q j:ℝ))
    have hl : V ≤ log (↑(q+1:ℕ)/ (q:ℝ)) ∧ log (↑(q+1:ℕ)/(q:ℝ)) ≤ V+2/r :=
      log_succ_div_bounds (q:=q) (Nat.succ_pos n) 6
    rw [log_div (by positivity) (by positivity)] at hl
    have hl1 := mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg (α:=ℝ) scale)
    have hl2 := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α:=ℝ) scale)
    have h := terms_bounds q 6
    have hr' := (round_nat (2*scale) r hr).2
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ),mul_div_assoc] at hr'
    rw [logLo,logHi]
    rw [Nat.cast_add (logLo n),Nat.cast_add (logHi n),Nat.cast_add (logStep (n+1) 6+8),Nat.cast_add (logStep (n+1) 6)]
    change (logLo n:ℝ)+logStep q 6 ≤ (scale:ℝ)*log (↑(q+1:ℕ):ℝ) ∧
      (scale:ℝ)*log (↑(q+1:ℕ):ℝ) ≤ (logHi n:ℝ) +
        ((logStep q 6:ℝ)+↑(8:ℕ)+↑(2*scale/r:ℕ))
    change (logLo n:ℝ) ≤ (scale:ℝ)*log (q:ℝ) ∧ _ at ih
    change (logStep q 6:ℝ) ≤ (scale:ℝ)*V ∧
      (scale:ℝ)*V ≤ (logStep q 6:ℝ) + ↑(6+1:ℕ) at h
    rw [show (↑(6+1:ℕ):ℝ) = 7 by norm_num] at h
    rw [show (↑(8:ℕ):ℝ) = 8 by norm_num]
    constructor <;> linarith

def R (f : ℕ → ℝ) (ds : List ℕ) := (ds.map f).sum

lemma approx_spec (l h : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : ∀ i,(l i:ℝ) ≤ scale*f i ∧ (scale:ℝ)*f i ≤ h i) (ds : List ℕ) :
    (approx l ds:ℝ) ≤ scale*R (fun i => f i/(↑(i+1:ℕ):ℝ)) ds ∧
    (scale:ℝ)*R (fun i => f i/(↑(i+1:ℕ):ℝ)) ds ≤ (approx h ds:ℝ)+ds.length := by
  induction ds with
  | nil => simp [R,approx]
  | cons d ds ih =>
    have h1 := (round_nat (l d) (d+1) (by omega)).1.trans
      (div_le_div_of_nonneg_right (hf d).1 (Nat.cast_nonneg _))
    have h2 := (div_le_div_of_nonneg_right (hf d).2 (Nat.cast_nonneg (d+1))).trans
      (round_nat (h d) (d+1) (by omega)).2
    rw [mul_div_assoc,Nat.cast_add_one] at h1 h2
    simp only [R,List.map_cons,List.sum_cons,approx,Nat.cast_add,List.length_cons,
      Nat.cast_one,mul_add] at ih ⊢
    constructor <;> linarith

def harm (ds : List ℕ) : ℝ := R (fun i => 1/(↑(i+1:ℕ):ℝ)) ds
def entropySum (ds : List ℕ) : ℝ :=
  R (fun i => log (↑(i+1:ℕ):ℝ)/(↑(i+1:ℕ):ℝ)) ds
def alpha (a : System) := (harm a.neg-harm a.pos) * ↑(a.d+1:ℕ)
def mainTerm (a : System) := entropySum a.neg-entropySum a.pos -
  alpha a*log (↑(a.d+1:ℕ):ℝ) / ↑(a.d+1:ℕ)

lemma harmonic_est (ds : List ℕ) :
    (approx (fun _ => scale) ds:ℝ) ≤ scale*harm ds ∧
    (scale:ℝ)*harm ds ≤ (approx (fun _ => scale) ds:ℝ)+ds.length :=
  approx_spec (fun _ => scale) (fun _ => scale) (fun _ => 1) (by simp) ds

lemma entropy_est (ds : List ℕ) :
    (approx logLo ds:ℝ) ≤ scale*entropySum ds ∧
    (scale:ℝ)*entropySum ds ≤ (approx logHi ds:ℝ)+ds.length :=
  approx_spec logLo logHi (fun i => log (↑(i+1:ℕ):ℝ)) log_scaled ds

lemma alpha_bound {a : System} (h : balanced a) :
    (a.low:ℝ) ≤ unitDE*alpha a ∧ (unitDE:ℝ)*alpha a ≤ a.high := by
  have h1 := (Nat.cast_le (α:=ℝ)).mpr h.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr h.2
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h1 h2
  have c : 0 ≤ (unitDE:ℝ)*((a.d:ℝ)+1) := by positivity
  have s : (0:ℝ) < scale := by norm_num [scale]
  obtain ⟨p,q⟩ := harmonic_est a.pos
  obtain ⟨r,t⟩ := harmonic_est a.neg
  unfold alpha
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · apply le_of_mul_le_mul_left _ s
    linarith only [h1,mul_le_mul_of_nonneg_right q c,mul_le_mul_of_nonneg_right r c]
  · apply le_of_mul_le_mul_left _ s
    linarith only [h2,mul_le_mul_of_nonneg_right p c,mul_le_mul_of_nonneg_right t c]

set_option maxHeartbeats 1200000 in
lemma main_bounds {a : System} (hb : balanced a) (he : entropy a) :
    100026/100000 ≤ mainTerm a ∧ mainTerm a ≤ 100027/100000 := by
  obtain ⟨ha,hb'⟩ := alpha_bound hb
  have h1 := (Nat.cast_le (α:=ℝ)).mpr he.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr he.2
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h1 h2
  obtain ⟨p,q⟩ := entropy_est a.pos
  obtain ⟨r,t⟩ := entropy_est a.neg
  have hs := log_scaled a.d
  rw [Nat.cast_add,Nat.cast_one] at hs
  have c : 0 < (unitDE:ℝ)*((a.d:ℝ)+1) := by unfold unitDE; positivity
  have s : (0:ℝ) < scale := by norm_num [scale]
  have h0 := (Nat.cast_nonneg (α:=ℝ) a.low).trans ha
  have hl := mul_le_mul ha hs.1 (Nat.cast_nonneg _) h0
  have hu := mul_le_mul hb' hs.2 ((Nat.cast_nonneg _).trans hs.1) (Nat.cast_nonneg _)
  unfold mainTerm
  rw [Nat.cast_add,Nat.cast_one]
  have hd : 0 < (a.d:ℝ)+1 := by positivity
  constructor
  · rw [le_sub_comm,div_le_iff₀ hd]
    apply le_of_mul_le_mul_left _ (mul_pos s (show (0:ℝ) < unitDE by norm_num [unitDE]))
    linarith only [h1,hu,mul_le_mul_of_nonneg_right q c.le,mul_le_mul_of_nonneg_right r c.le]
  · rw [sub_le_comm,le_div_iff₀ hd]
    apply le_of_mul_le_mul_left _ (mul_pos s (show (0:ℝ) < unitDE by norm_num [unitDE]))
    linarith only [h2,hl,mul_le_mul_of_nonneg_right p c.le,mul_le_mul_of_nonneg_right t c.le]

end H2Proof.DE
end
end

section

open Finset Real
noncomputable section
namespace H2Proof.DE

def G (a : System) (t:ℕ) := (counts t a.pos:ℝ)-counts t a.neg +
    alpha a * ↑(t/(a.d+1):ℕ)

lemma count_error (ds : List ℕ) (t:ℕ) :
    (counts t ds:ℝ) ≤ t*harm ds ∧ (t:ℝ)*harm ds ≤ counts t ds+(ds.length:ℝ) := by
  induction ds with
  | nil => simp [counts,harm,R]
  | cons i ds ih =>
    have h := round_nat t (i+1) (by omega)
    simp only [counts,harm,R,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih h ⊢
    simp only [mul_add,← mul_div_assoc,mul_one]
    constructor <;> linarith

lemma global_error {a : System} (ha : 0 ≤ alpha a) (t:ℕ) :
    -((a.pos.length:ℝ)+alpha a) ≤ G a t ∧ G a t ≤ a.neg.length := by
  have he : alpha a*((t:ℝ) / ↑(a.d+1:ℕ)) = t*harm a.neg-t*harm a.pos := by
    rw [alpha,mul_assoc,mul_div_cancel₀ _ (by positivity : (↑(a.d+1:ℕ):ℝ) ≠ 0)]
    ring
  obtain ⟨h1,h2⟩ := round_nat t (a.d+1) (by omega)
  obtain ⟨p,q⟩ := count_error a.pos t
  obtain ⟨r,s⟩ := count_error a.neg t
  unfold G
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 ha]

lemma middle_error {a : System} (hb : balanced a) {t:ℕ} (hm : middle a t) :
    -((jumps t a.down:ℝ)/unitDE) ≤ G a t-1 ∧
    G a t-1 ≤ (jumps t a.up:ℝ)/unitDE := by
  obtain ⟨l,u⟩ := alpha_bound hb
  have h1 := (Nat.cast_le (α:=ℝ)).mpr hm.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hm.2
  simp only [counts,Nat.add_zero,Nat.cast_add,Nat.cast_mul] at h1 h2
  have hp : (0:ℝ) < unitDE := by norm_num [unitDE]
  unfold G
  rw [← neg_div,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) (t/(a.d+1)))]
  · linarith only [h2,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (t/(a.d+1)))]

lemma extended {a : System} {N:ℕ} (hb : balanced a)
    (hm : ∀ t,1 ≤ t → t ≤ N → middle a t) (t:ℕ) (ht : 1 ≤ t) :
    -((jumps t (finalDown a N):ℝ)/unitDE) ≤ G a t-1 ∧
    G a t-1 ≤ (jumps t (finalUp a N):ℝ)/unitDE := by
  by_cases h : t ≤ N
  · simpa only [finalDown,finalUp,jumps,if_neg (not_le.mpr (Nat.lt_succ_of_le h)),
      zero_add] using middle_error hb (hm t ht h)
  have hl : N+1 ≤ t := by omega
  have hp : (0:ℝ) < unitDE := by norm_num [unitDE]
  have hu := (alpha_bound hb).2
  have ha : 0 ≤ alpha a :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (alpha_bound hb).1) hp
  have ld : unitDE*(a.pos.length+1)+a.high ≤ jumps t (finalDown a N) := by
    rw [finalDown,jumps,if_pos hl]
    have := jumps_le N t (by omega) a.down
    omega
  have up : unitDE*a.neg.length ≤ jumps t (finalUp a N)+unitDE := by
    rw [finalUp,jumps,if_pos hl]
    have := jumps_le N t (by omega) a.up
    have hv : unitDE*a.neg.length ≤ unitDE*(a.neg.length-1)+unitDE := by
      rw [Nat.mul_sub,Nat.mul_one]; omega
    omega
  have hd := (Nat.cast_le (α:=ℝ)).mpr ld
  have hq := (Nat.cast_le (α:=ℝ)).mpr up
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hd hq
  rw [← neg_div,div_le_iff₀ hp,le_div_iff₀ hp]
  obtain ⟨lo,hi⟩ := global_error ha t
  constructor
  · linarith [mul_le_mul_of_nonneg_right lo hp.le]
  · linarith [mul_le_mul_of_nonneg_right hi hp.le]

def jumpSum (ws : List (ℕ × ℕ)) (x:ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,vonMangoldt n *
    ((jumps (⌊x⌋₊/n) ws:ℝ)/unitDE)

def legal (ws : List (ℕ × ℕ)) := ws.all fun e => decide (0 < e.1)

lemma jumpSum_le {ws : List (ℕ × ℕ)} (hw : legal ws = true) {x:ℝ} (hx : 0 ≤ x) :
    jumpSum ws x ≤ (weightCost ws:ℝ)/1000000000*(1.12*x) := by
  induction ws with
  | nil => simp [jumpSum,jumps,weightCost]
  | cons a ws ih =>
    rcases a with ⟨j,w⟩
    have h : 0 < j ∧ legal ws = true := by simpa [legal] using hw
    have hj := h.1
    have hje : (0:ℝ) < j := by exact_mod_cast hj
    have eq : jumpSum ((j,w)::ws) x =
        w/(unitDE:ℝ)*psiFn (x/j)+jumpSum ws x := by
      unfold jumpSum psiFn
      have he : Icc 1 ⌊x/j⌋₊ = (Icc 1 ⌊x⌋₊).filter (fun n => j ≤ ⌊x⌋₊/n) := by
        rw [floor_div_nat_eq hx]
        ext n
        simp only [mem_filter,mem_Icc]
        constructor
        · rintro ⟨hn,hle⟩
          exact ⟨⟨hn,hle.trans (Nat.div_le_self _ _)⟩,(Nat.le_div_iff_mul_le hn).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj).mp hle)⟩
        · rintro ⟨⟨hn,_⟩,hle⟩
          exact ⟨hn,(Nat.le_div_iff_mul_le hj).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hn).mp hle)⟩
      rw [he,sum_filter,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [jumps]
      split <;> push_cast <;> ring
    have hψ := psi_all (x/j) (by positivity)
    rw [← psi_eq] at hψ
    have hp : (0:ℝ) < unitDE := by norm_num [unitDE]
    have hl := (round_nat (w*1000000000) (j*unitDE) (Nat.mul_pos hj (by decide))).2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hl
    have hcost : (w:ℝ)/unitDE*(1.12*(x/j)) ≤
        (((w*1000000000/(j*unitDE):ℕ):ℝ)+1)/1000000000*(1.12*x) := by
      calc
        _ = (w*1000000000/((j:ℝ)*unitDE))/1000000000*(1.12*x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by norm_num))
          (by positivity)
    rw [eq,weightCost,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_div,add_mul]
    have hψ' : psiFn (x/j) ≤ 1.12*(x/j) := by linarith
    exact add_le_add ((mul_le_mul_of_nonneg_left hψ' (by positivity)).trans hcost) (ih h.2)

end H2Proof.DE
end
end

section

open Finset Real
noncomputable section
namespace H2Proof.DE

def fac (x:ℝ) (d:ℕ) := logFactFn (x / ↑(d+1:ℕ))
def work (a : System) (x:ℝ) :=
  R (fac x) a.pos-R (fac x) a.neg+alpha a*fac x a.d
def factor (x:ℝ) (ds : List ℕ) :=
  (x*log x-x)*harm ds-x*entropySum ds

lemma fac_error {x:ℝ} (hx : 1 ≤ x) (d:ℕ) :
    let q := (↑(d+1:ℕ):ℝ)
    let y := (x*log x-x)*(1/q)-x*(log q/q)
    0-(log x)/2 ≤ fac x d-y ∧ fac x d-y ≤ log x/2+1 := by
  intro q y
  have hx0 : 0 < x := by linarith
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Nat.succ_pos d
  have hq0 : 0 < q := by linarith
  have he : y = x/q*log (x/q)-x/q := by
    rw [log_div hx0.ne' hq0.ne']
    unfold y
    ring
  have hl : logPos (x/q) ≤ log x := max_le (log_nonneg hx)
    (log_le_log (by positivity) (div_le_self hx0.le hq))
  rw [he]
  change 0-(log x)/2 ≤ logFactFn (x/q)-_ ∧ logFactFn (x/q)-_ ≤ _
  obtain ⟨h₁,h₂⟩ := stirling_logFact_bounds (by positivity : 0 < x/q)
  constructor <;> linarith

lemma fac_list {x:ℝ} (hx : 1 ≤ x) (ds : List ℕ) :
    -(log x)/2*ds.length ≤ R (fac x) ds-factor x ds ∧
    R (fac x) ds-factor x ds ≤ (log x/2+1)*ds.length := by
  induction ds with
  | nil => simp [factor,harm,entropySum,R]
  | cons d ds ih =>
    have e := fac_error hx d
    dsimp only at e
    simp only [factor,harm,entropySum,R,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add_one] at ih e ⊢
    constructor <;> linarith

lemma work_error {x:ℝ} (hx : 1 ≤ x) {a : System} (hp : a.pos.length = 1100)
    (hn : a.neg.length = 1103) (h0 : 0 ≤ alpha a) (h1 : alpha a ≤ 1) :
    -(1103*(1+log x)) ≤ work a x-x*mainTerm a ∧
    work a x-x*mainTerm a ≤ 1103*(1+log x) := by
  have hq : (0:ℝ) < ↑(a.d+1:ℕ) := by positivity
  have hz : harm a.pos-harm a.neg+alpha a*(1/↑(a.d+1:ℕ)) = 0 := by
    rw [alpha,mul_assoc,mul_one_div,div_self hq.ne']
    ring
  let y := (x*log x-x)*(1/↑(a.d+1:ℕ))-x*(log (↑(a.d+1:ℕ):ℝ) / ↑(a.d+1:ℕ))
  have he : x*mainTerm a = factor x a.pos-factor x a.neg+alpha a*y := by
    have := congrArg (fun b => (x*log x-x)*b) hz
    dsimp only [factor,mainTerm,y] at *
    simp only [div_eq_mul_inv] at *
    linarith
  have hl := log_nonneg hx
  have hL := fac_list hx a.pos
  have hR := fac_list hx a.neg
  rw [hp] at hL
  rw [hn] at hR
  have he' : -log x/2 ≤ alpha a*(fac x a.d-y) ∧
      alpha a*(fac x a.d-y) ≤ log x/2+1 := by
    have hm : -log x/2 ≤ fac x a.d-y ∧ fac x a.d-y ≤ log x/2+1 := by simpa only [zero_sub,neg_div] using fac_error hx a.d
    exact ⟨le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hm.1 h0),
      le_trans (mul_le_mul_of_nonneg_left hm.2 h0) (by nlinarith)⟩
  rw [work,he]
  constructor <;> linarith

lemma fac_sum {x:ℝ} (hx : 0 ≤ x) (d:ℕ) :
    fac x d = ∑ n ∈ Icc 1 ⌊x⌋₊,
      vonMangoldt n*((⌊x⌋₊/n/(d+1):ℕ):ℝ) := by
  rw [fac,logFactFn_eq_sum_vonMangoldt (by positivity),floor_div_nat_eq hx (d+1)]
  have hsub : Icc 1 (⌊x⌋₊/(d+1)) ⊆ Icc 1 ⌊x⌋₊ :=
    Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [sum_subset hsub (fun n hn hnot => by
    have hgt : ⌊x⌋₊/(d+1) < n := by simp only [mem_Icc] at hn hnot; omega
    rw [Nat.div_eq_zero_iff.mpr (Or.inr hgt),Nat.cast_zero,mul_zero])]
  exact sum_congr rfl fun n _ => by
    rw [Nat.div_div_eq_div_mul,mul_comm (d+1) n,← Nat.div_div_eq_div_mul]

lemma fac_list_sum {x:ℝ} (hx : 0 ≤ x) (ds : List ℕ) :
    R (fac x) ds = ∑ n ∈ Icc 1 ⌊x⌋₊,vonMangoldt n*(counts (⌊x⌋₊/n) ds:ℝ) := by
  induction ds with
  | nil => simp [R,counts]
  | cons d ds ih =>
    change fac x d+R (fac x) ds = _
    rw [fac_sum hx,ih,← sum_add_distrib]
    exact sum_congr rfl fun n _ => by simp [counts,mul_add]

lemma transform_error {a : System} {N:ℕ} (hb : balanced a)
    (hm : ∀ t,1 ≤ t → t ≤ N → middle a t) {x:ℝ} (hx : 0 ≤ x) :
    -jumpSum (finalDown a N) x ≤ work a x-Chebyshev.psi x ∧
      work a x-Chebyshev.psi x ≤ jumpSum (finalUp a N) x := by
  have eq : work a x-Chebyshev.psi x =
      ∑ n ∈ Icc 1 ⌊x⌋₊,vonMangoldt n*(G a (⌊x⌋₊/n)-1) := by
    rw [work,fac_list_sum hx,fac_list_sum hx,fac_sum hx,← psi_eq,psiFn,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold G
    ring
  rw [eq,jumpSum,jumpSum,← sum_neg_distrib]
  constructor <;> apply sum_le_sum <;> intro n hn
  · obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (extended hb hm _ ((Nat.le_div_iff_mul_le h1).mpr (by omega))).1
      ArithmeticFunction.vonMangoldt_nonneg
  · obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mul_le_mul_of_nonneg_left (extended hb hm _ ((Nat.le_div_iff_mul_le h1).mpr (by omega))).2
      ArithmeticFunction.vonMangoldt_nonneg

set_option maxRecDepth 12000 in
private def legal_ok_pf : PLift (legal (finalDown sys3618 400000) = true ∧ legal (finalUp sys3618 400000) = true) :=
  ⟨by decide +kernel⟩

lemma legal_ok : legal (finalDown sys3618 400000) = true ∧ legal (finalUp sys3618 400000) = true :=
  legal_ok_pf.down

lemma both_psi {x:ℝ} (hx : 1 ≤ x) :
    0.9897768*x-1103*(1+log x) ≤ Chebyshev.psi x ∧
    Chebyshev.psi x ≤ 1.0105628*x+1103*(1+log x) := by
  have hx' : 0 ≤ x := by linarith
  obtain ⟨hp,hn,hd,hl,hu⟩ := sizes_ok
  obtain ⟨ha,hb⟩ := alpha_bound balance_ok
  rw [hl,unitDE] at ha
  rw [hu,unitDE] at hb
  norm_num only [Nat.cast_ofNat] at ha hb
  have h := work_error hx hp hn (by linarith) (by linarith)
  have ht := transform_error balance_ok mid3618 hx'
  obtain ⟨h1,h2⟩ := main_bounds balance_ok entropy_ok
  have jm := jumpSum_le legal_ok.1 hx'
  have jp := jumpSum_le legal_ok.2 hx'
  have dm : (weightCost (finalDown sys3618 400000):ℝ) ≤ 9190000 := by exact_mod_cast cost_ok.1
  have dp : (weightCost (finalUp sys3618 400000):ℝ) ≤ 9360000 := by exact_mod_cast cost_ok.2
  have c := mul_le_mul_of_nonneg_right dm hx'
  have d := mul_le_mul_of_nonneg_right dp hx'
  constructor <;> linarith [mul_le_mul_of_nonneg_right h1 hx',mul_le_mul_of_nonneg_right h2 hx']

lemma specific_psi (x:ℝ) (hx : exp 20 ≤ x) : LT*x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ UT*x := by
  have h0 : 480000000 ≤ x := exp_20_low.trans hx
  have hx0 : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hx0 (exp_pos 20))
  rw [log_div hx0.ne' (exp_pos _).ne',log_exp] at hl
  have hut : x/exp 20 ≤ x/480000000 :=
    div_le_div_of_nonneg_left hx0.le (by norm_num) exp_20_low
  obtain ⟨h1,h2⟩ := both_psi (x:=x) (by linarith)
  unfold LT UT
  constructor <;> linarith

end H2Proof.DE
end
end

open H2Proof

theorem H2Proof.of_estimates (prod : ProductBounds) (localEst : LocalEstimate) :
    OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H2 := by
  obtain ⟨hp,hi,hm,hf,ha,h1,hs⟩ := profile_valid
  refine ⟨envelope,rho,budget,hp,hi,hm,hf,ha,h1,hs,?_⟩
  intro t ht
  refine ⟨(prod.2.2.2 t ht).1,prime_window ⟨global_cheb.1,DE.specific_psi⟩ ht, ?_⟩
  intro s hs
  have h := both_windows global_cheb prod localEst ht hs
  simp only [D,mass_eq,den] at h
  exact h

section
namespace H2Proof
def quickMask : ℕ → ℕ
  | 0 => pulseMask 200000 2
  | j+1 => quickMask j ||| (if (j+3) % 2 = 1 then pulseMask 200000 (j+3) else 0)

lemma quick_sound {i:ℕ} (hi : i ≤ 200000) (r:ℕ) :
    (quickMask r).testBit i = true → ∃ p,2 ≤ p ∧ p ∣ i ∧ p < i := by
  induction r with
  | zero =>
    rw [quickMask,pulse_spec (by decide) hi]
    exact fun h => ⟨2,by decide,h⟩
  | succ j ih =>
    rw [quickMask,Nat.testBit_or,Bool.or_eq_true]
    rintro (h|h)
    · exact ih h
    split at h
    · exact ⟨j+3,by omega,(pulse_spec (by omega : 0 < j+3) hi).mp h⟩
    · simp at h

lemma quick_full {i p:ℕ} (hi : i ≤ 200000) (hp : p.Prime) (hd : p ∣ i) (hlt : p < i)
    (r:ℕ) (hle : p ≤ r+2) : (quickMask r).testBit i = true := by
  have h2 := hp.two_le
  induction r with
  | zero =>
    have he : p = 2 := by omega
    subst p
    exact (pulse_spec (by decide : 0 < 2) hi).mpr ⟨hd,hlt⟩
  | succ j ih =>
    rw [quickMask,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : p = j+3
    · subst p
      have h := hp.eq_two_or_odd
      have ho : (j+3)%2 = 1 := by omega
      rw [if_pos ho]
      exact Or.inr ((pulse_spec hp.pos hi).mpr ⟨hd,hlt⟩)
    · exact Or.inl (ih (by omega))

theorem quick_spec {i:ℕ} (h2 : 2 ≤ i) (hi : i ≤ 200000) :
    (quickMask 445).testBit i = false ↔ i.Prime := by
  constructor
  · intro h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < i) hn
    rw [Nat.pow_two] at hs
    have hle : i.minFac ≤ 447 := by
      by_contra! he
      have := Nat.mul_le_mul (by omega : 448 ≤ i.minFac) (by omega : 448 ≤ i.minFac)
      omega
    have := quick_full hi (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
      ((Nat.not_prime_iff_minFac_lt h2).mp hn) 445 hle
    simp [h] at this
  · intro hp
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨p,hp2,hd,hlt⟩ := quick_sound hi _ h
    rcases (Nat.dvd_prime hp).mp hd with he|he <;> omega
def bitRange (a k:ℕ) := (quickMask 445 >>> (a+1)) % (2^k)

def dc (a mask v:ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => let w := dc a mask v k
           if mask.testBit k then w else w*(a+k)/(a+k+1)

def density (a k v:ℕ) := dc a (bitRange a k) v k

def numOK (a v k w l u:ℕ) := decide (
    a+k ≤ 131072 ∧ density a k v = w ∧
    (a+k)^32 ≤ 2^u ∧ u*6931472*(v+a) ≤ 600000000000*320000000 ∧
    (a+k ≤ 10000 ∨ (2^l ≤ a^32 ∧ 520000000000*320000000 ≤ l*6931471*w)) ∧
    (a = 10000 → 60000000000 ≤ v) ∧ (a < 10000 → a+k ≤ 10000))

abbrev Rows := List (ℕ × ℕ × ℕ × ℕ)
def verifyD (b z:ℕ) : ℕ → ℕ → Rows → Bool
  | a,v, [] => decide (a = b ∧ v = z)
  | a,v,(k,w,l,u)::xs => numOK a v k w l u && verifyD b z (a+k) w xs

def Chain (a v b z:ℕ) : Prop := ∃ xs : Rows,verifyD b z a v xs = true

lemma Chain.join {a v b w c z:ℕ} (h : Chain a v b w) (h' : Chain b w c z) : Chain a v c z := by
  obtain ⟨xs,h⟩ := h
  obtain ⟨ys,h'⟩ := h'
  use xs ++ ys
  induction xs generalizing a v with
  | nil =>
    simp only [verifyD,decide_eq_true_eq] at h
    rw [List.nil_append,h.1,h.2]
    exact h'
  | cons row xs ih =>
    rcases row with ⟨k,w,l,u⟩
    rw [verifyD,Bool.and_eq_true] at h
    rw [List.cons_append,verifyD,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain0 : PLift (Chain 5 266666666666 10000 60884691927) := ⟨by
  refine ⟨[(4,228571428570,74,103),
    (4,191808191806,101,121),
    (9,171024022414,118,144),
    (10,152852151385,142,161),
    (18,138704092631,160,181),
    (24,126047027212,180,199),
    (40,114770042023,198,219),
    (70,106053993306,218,241),
    (101,97792311456,240,261),
    (174,90933770333,260,283),
    (265,84859483047,282,304),
    (442,79178760563,303,326),
    (753,74046835184,325,349),
    (1379,69255697608,348,374),
    (2370,64872260406,373,399),
    (4096,61045405950,398,426),
    (236,60884691927,424,453)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain1 : PLift (Chain 10000 60884691927 18192 57192710386) := ⟨by
  refine ⟨[(4096,58715352554,425,454),
    (4096,57192710386,441,471)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain2 : PLift (Chain 18192 57192710386 26384 55119667925) := ⟨by
  refine ⟨[(4096,56035669166,452,484),
    (4096,55119667925,462,494)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain3 : PLift (Chain 26384 55119667925 34576 53692400423) := ⟨by
  refine ⟨[(4096,54360868276,469,502),
    (4096,53692400423,476,509)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain4 : PLift (Chain 34576 53692400423 42768 52617620089) := ⟨by
  refine ⟨[(4096,53134422767,482,515),
    (4096,52617620089,487,521)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain5 : PLift (Chain 42768 52617620089 50960 51785115611) := ⟨by
  refine ⟨[(4096,52184916886,492,526),
    (4096,51785115611,496,530)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain6 : PLift (Chain 50960 51785115611 59152 51071283769) := ⟨by
  refine ⟨[(4096,51417800327,500,534),
    (4096,51071283769,503,538)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain7 : PLift (Chain 59152 51071283769 67344 50486906332) := ⟨by
  refine ⟨[(4096,50773977550,507,542),
    (4096,50486906332,510,545)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain8 : PLift (Chain 67344 50486906332 75536 49971713638) := ⟨by
  refine ⟨[(4096,50219923173,513,548),
    (4096,49971713638,515,551)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain9 : PLift (Chain 75536 49971713638 83728 49515318217) := ⟨by
  refine ⟨[(4096,49739011406,518,554),
    (4096,49515318217,520,556)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain10 : PLift (Chain 83728 49515318217 91920 49117493784) := ⟨by
  refine ⟨[(4096,49309146772,523,559),
    (4096,49117493784,525,561)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain11 : PLift (Chain 91920 49117493784 100112 48749015595) := ⟨by
  refine ⟨[(4096,48921292566,527,563),
    (4096,48749015595,529,566)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain12 : PLift (Chain 100112 48749015595 108304 48420127633) := ⟨by
  refine ⟨[(4096,48580812582,531,568),
    (4096,48420127633,533,570)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain13 : PLift (Chain 108304 48420127633 116496 48119850021) := ⟨by
  refine ⟨[(4096,48265507412,535,572),
    (4096,48119850021,536,573)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain14 : PLift (Chain 116496 48119850021 124688 47840469394) := ⟨by
  refine ⟨[(4096,47980398819,538,575),
    (4096,47840469394,540,577)], ?_⟩
  decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def dChain15 : PLift (Chain 124688 47840469394 131072 47636967107) := ⟨by
  refine ⟨[(4096,47708898020,541,579),
    (2288,47636967107,543,580)], ?_⟩
  decide +kernel⟩

theorem smallChain : Chain 5 266666666666 131072 47636967107 :=
  (((((((((((((((dChain0.down).join dChain1.down).join dChain2.down).join dChain3.down).join dChain4.down).join dChain5.down).join dChain6.down).join dChain7.down).join dChain8.down).join dChain9.down).join dChain10.down).join dChain11.down).join dChain12.down).join dChain13.down).join dChain14.down).join dChain15.down
end H2Proof
end

section

noncomputable section
open Real Finset
namespace H2Proof

def Bracket (a v:ℕ) := (v:ℝ) ≤ 1000000000000*den a ∧
    1000000000000*den a ≤ (v:ℝ)+a

lemma dc_one {m y:ℕ} (hm : Bracket m y) (hp : (m+1).Prime) :
    Bracket (m+1) (y*m/(m+1)) := by
  let q := ((y*m/(m+1):ℕ):ℝ)
  have hh : q*((m:ℝ)+1) ≤ (y:ℝ)*m ∧ (y:ℝ)*m ≤ (q+1)*((m:ℝ)+1) := by
    unfold q
    constructor
    · exact_mod_cast Nat.div_mul_le_self (y*m) (m+1)
    · exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (y*m/(m+1))) (Nat.succ_pos _)).le
  have e : 1000000000000*den (m+1)*((m:ℝ)+1) = 1000000000000*den m*m := by
    rw [den_step hp]
    field_simp
    ring
  have h : (0:ℝ) < m+1 := by positivity
  unfold Bracket
  rw [Nat.cast_add_one]
  change q ≤ _ ∧ _ ≤ q+_
  constructor <;> apply le_of_mul_le_mul_right _ h
  · linarith [mul_le_mul_of_nonneg_right hm.1 (Nat.cast_nonneg m)]
  · linarith [mul_le_mul_of_nonneg_right hm.2 (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m]

lemma dc_spec {a k v:ℕ} (ha : 5 ≤ a) (hk : a+k ≤ 131072) (hv : Bracket a v) :
    Bracket (a+k) (density a k v) := by
  unfold density
  suffices h : ∀ i ≤ k,Bracket (a+i) (dc a (bitRange a k) v i) from h k le_rfl
  intro i hi
  induction i with
  | zero => simpa only [dc,Nat.add_zero] using hv
  | succ i ih =>
    have prev := ih (by omega)
    have hb : (bitRange a k).testBit i = false ↔ (a+i+1).Prime := by
      rw [bitRange,Nat.testBit_mod_two_pow,decide_eq_true (show i < k by omega),
        Bool.true_and,Nat.testBit_shiftRight,show a+1+i=a+i+1 by omega]
      exact quick_spec (by omega) (by omega)
    rw [dc,← Nat.add_assoc]
    split
    · rename_i e
      have hn : ¬(a+i+1).Prime := fun h => absurd (hb.mpr h) (by simp [e])
      unfold Bracket
      rw [(flat hn).1,Nat.cast_add_one]
      exact ⟨prev.1,by linarith [prev.2]⟩
    · rename_i e
      exact dc_one prev (hb.mp (by simpa using e))

def Band (n:ℕ) := log ((n:ℝ)+1)*den n ≤ 0.60 ∧
  (10000 ≤ n → 0.52 ≤ log n*den n) ∧ (n = 10000 → 0.06 ≤ den n)

lemma row_band {a v k w l u:ℕ} (ha : 5 ≤ a) (hv : Bracket a v)
    (h : numOK a v k w l u = true) :
    Bracket (a+k) w ∧ ∀ n:ℕ,a ≤ n → n < a+k → Band n := by
  rw [numOK,decide_eq_true_eq] at h
  obtain ⟨hs,hw,hu,hv',hl,he,hsmall⟩ := h
  have hx := dc_spec ha hs hv
  rw [hw] at hx
  refine ⟨hx,?_⟩
  intro n hn hnk
  have hnn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hna : (n:ℝ)+1 ≤ (↑(a+k:ℕ):ℝ) := by exact_mod_cast (by omega : n+1 ≤ a+k)
  refine ⟨?_,?_,?_⟩
  · have hp : ((n:ℝ)+1)^32 ≤ 2^u :=
      (pow_le_pow_left₀ (by positivity) hna 32).trans (by exact_mod_cast hu)
    have hd := log_le_log (by positivity) hp
    rw [log_pow,log_pow] at hd
    norm_num only [Nat.cast_ofNat] at hd
    have hd' : 320000000*log ((n:ℝ)+1) ≤ (u:ℝ)*6931472 := by
      linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) u),
        Nat.cast_nonneg (α:=ℝ) u]
    have hden : 1000000000000*den n ≤ (v:ℝ)+a :=
      le_trans (mul_le_mul_of_nonneg_left (den_anti hn) (by norm_num)) hv.2
    have hval : (u:ℝ)*6931472*((v:ℝ)+a) ≤ 600000000000*320000000 := by exact_mod_cast hv'
    have hprod := mul_le_mul hd' hden (mul_nonneg (by norm_num) (den_pos n).le) (by positivity)
    linarith
  · intro hn'
    rcases hl with hnk'|⟨hl',hl''⟩
    · omega
    have ha' : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hp : (2:ℝ)^l ≤ (n:ℝ)^32 := (show (2:ℝ)^l ≤ (a:ℝ)^32 by exact_mod_cast hl').trans
      (pow_le_pow_left₀ ha'.le (by exact_mod_cast hn) _)
    have hd := log_le_log (by positivity) hp
    rw [log_pow,log_pow] at hd
    norm_num only [Nat.cast_ofNat] at hd
    have hd' : (l:ℝ)*6931471 ≤ 320000000*log n := by
      linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) l),
        Nat.cast_nonneg (α:=ℝ) l]
    have hden : (w:ℝ) ≤ 1000000000000*den n :=
      hx.1.trans (mul_le_mul_of_nonneg_left (den_anti hnk.le) (by norm_num))
    have hval : (520000000000:ℝ)*320000000 ≤ (l:ℝ)*6931471*w := by exact_mod_cast hl''
    have hprod := mul_le_mul hd' hden (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (log_nonneg hnn))
    linarith
  · intro hn'
    have heq : a = n := by omega
    subst a
    have hval : (60000000000:ℝ) ≤ v := by exact_mod_cast he hn'
    linarith [hv.1]

lemma chain_band {a b v z:ℕ} (h : Chain a v b z) (ha : 5 ≤ a) (hv : Bracket a v)
    (n:ℕ) (hn : a ≤ n) (hn' : n < b) : Band n := by
  obtain ⟨xs,h⟩ := h
  induction xs generalizing a v with
  | nil => simp only [verifyD,decide_eq_true_eq] at h; omega
  | cons row xs ih =>
    rcases row with ⟨k,w,l,u⟩
    rw [verifyD,Bool.and_eq_true] at h
    obtain ⟨hw,hb⟩ := row_band ha hv h.1
    rcases lt_or_ge n (a+k) with hl|hl
    · exact hb _ hn hl
    · exact ih (by omega) hw hl h.2

theorem band_bound (n:ℕ) (hn : 5 ≤ n) (hn' : n < 131072) : Band n :=
  chain_band smallChain le_rfl (by norm_num [Bracket,den_five]) n hn hn'

end H2Proof
end
end

section

open Finset Real
namespace H2Proof

def harmonicScaled : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicScaled n+10000000000/(n+1)

lemma harmonicScaled_bound (n:ℕ) :
    (harmonicScaled n:ℝ) ≤ 10000000000*(harmonic n:ℝ) ∧
    10000000000*(harmonic n:ℝ) ≤ (harmonicScaled n:ℝ)+n := by
  induction n with
  | zero => simp [harmonicScaled,harmonic_zero]
  | succ n ih =>
    have h : ((10000000000/(n+1):ℕ):ℝ) ≤ 10000000000/(↑(n+1:ℕ):ℝ) ∧
        10000000000/(↑(n+1:ℕ):ℝ) ≤ ((10000000000/(n+1):ℕ):ℝ)+1 := by
      have hp : 0 < (↑(n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      rw [le_div_iff₀ hp,div_le_iff₀ hp]
      constructor
      · exact_mod_cast Nat.div_mul_le_self 10000000000 (n+1)
      · exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (10000000000/(n+1))) (Nat.succ_pos _)).le
    rw [harmonicScaled,harmonic_succ,Nat.cast_add,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
      mul_add,← div_eq_mul_inv]
    simp only [Nat.cast_add_one] at h ⊢
    constructor <;> linarith

set_option maxRecDepth 5000 in
private def harmonic_check_pf : PLift (
    75081900000 ≤ harmonicScaled 1023 ∧ harmonicScaled 1024 ≤ 75091800000) :=
  ⟨by decide +kernel⟩

lemma harmonic_check :
    75081900000 ≤ harmonicScaled 1023 ∧ harmonicScaled 1024 ≤ 75091800000 :=
  harmonic_check_pf.down

set_option maxRecDepth 6000 in
theorem gamma_bracket : 0.5767 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.57775 := by
  have hl := eulerMascheroniSeq_lt_eulerMascheroniConstant 1023
  have hu := eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  have hlog : log 1024 = 10*log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,log_pow]
    norm_num
  rw [eulerMascheroniSeq,show ((1023:ℕ):ℝ)+1 = 1024 by norm_num,hlog] at hl
  rw [eulerMascheroniSeq',if_neg (by decide),show ((1024:ℕ):ℝ)=1024 by norm_num,hlog] at hu
  have h1 : (75081900000:ℝ) ≤ harmonicScaled 1023 := by exact_mod_cast harmonic_check.1
  have h2 : (harmonicScaled 1024:ℝ) ≤ 75091800000 := by exact_mod_cast harmonic_check.2
  have h3 := (harmonicScaled_bound 1024).2
  norm_num only [Nat.cast_ofNat] at h3
  constructor
  · linarith [log_two_lt_d9,(harmonicScaled_bound 1023).1]
  · linarith [log_two_gt_d9]

end H2Proof
end

section
/- Explicit elementary Mertens inequalities proved via Abel summation
   with Mathlib's Chebyshev function and no finite tier oracle. -/
open Finset MeasureTheory Filter
open scoped Topology
namespace H2Proof
lemma psiFn_mono {x y:ℝ} (h : x ≤ y) : psiFn x ≤ psiFn y := by
  rw [psi_eq,psi_eq]
  exact Chebyshev.psi_mono h
lemma psiFn_nonneg (x:ℝ) : 0 ≤ psiFn x := by
  rw [psi_eq]
  exact Chebyshev.psi_nonneg x
noncomputable def mertensD (x:ℝ) : ℝ :=
  ∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime,(1-1/(p:ℝ))

lemma mertensD_pos (x:ℝ) : 0 < mertensD x :=
  prod_pos fun p hp ↦ by
    have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    rw [sub_pos,div_lt_one (by linarith)]; linarith
/- ### Reusable Abel summation wrappers -/

/- Abel summation on `(a,b]` (`0 ≤ a ≤ b`) for any sequence `c : ℕ → ℝ` with `c 0 = 0`. -/
lemma abel_sum_Ioc (c : ℕ → ℝ) (hc0 : c 0 = 0) {a b:ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_diff : ∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*c k =
      f b*(∑ k ∈ Icc 1 ⌊b⌋₊,c k)-f a*(∑ k ∈ Icc 1 ⌊a⌋₊,c k) -
        ∫ t in Set.Ioc a b,deriv f t * ∑ k ∈ Icc 1 ⌊t⌋₊,c k := by
  have hsum (m:ℕ) : ∑ k ∈ Icc 0 m,c k = ∑ k ∈ Icc 1 m,c k := by
    have : Icc 0 m = insert 0 (Icc 1 m) := by
      ext k; simp only [mem_Icc,mem_insert]; omega
    rw [this,sum_insert (by simp),hc0,zero_add]
  have h := _root_.sum_mul_eq_sub_sub_integral_mul c ha hab hf_diff hf_int
  simp_rw [hsum] at h
  exact h

/- Abel summation for Chebyshev's `ψ(t) = ∑_{1 ≤ n ≤ t} Λ(n)` on `(a,b]` (`0 ≤ a ≤ b`). -/
lemma abel_psi_Ioc {a b:ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_diff : ∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,vonMangoldt n*f n =
      f b*psiFn b-f a*psiFn a -
        ∫ t in Set.Ioc a b,deriv f t*psiFn t := by
  have h := abel_sum_Ioc (fun n ↦ vonMangoldt n)
    (by simp) ha hab hf_diff hf_int
  simp only [psiFn]
  rw [← h]
  exact sum_congr rfl fun n _ ↦ mul_comm _ _

/- `psiFn` is monotone on `ℝ`. -/
lemma psiFn_monotone : Monotone psiFn := fun _ _ h ↦ psiFn_mono h

/- ### Lemma 4.1: Explicit Mertens first theorem -/

/- Weighted von Mangoldt sum `L(x) = ∑_{1 ≤ n ≤ x} Λ(n)/n`. -/
noncomputable def vonMangoldtL (x:ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,vonMangoldt n/(n:ℝ)

lemma vonMangoldtL_monotone : Monotone vonMangoldtL := by
  intro x y hxy
  unfold vonMangoldtL
  by_cases hx : 0 ≤ x
  · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy))
      fun _ _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  · push Not at hx
    rw [Nat.floor_of_nonpos hx.le,show Icc 1 0 = ∅ by decide,sum_empty]
    exact sum_nonneg fun _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)

/- Exact integral `∫_{a}^{b} (1/t) dt = log(b/a)` for `0 < a ≤ b`. -/
private lemma setIntegral_inv_Ioc {a b:ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b,(1:ℝ)/t = Real.log (b/a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b,HasDerivAt Real.log ((1:ℝ)/t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    simpa only [one_div] using Real.hasDerivAt_log ht_pos.ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1:ℝ)/t) volume a b :=
    (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht;
      exact (lt_of_lt_of_le ha ht.1).ne').intervalIntegrable.congr
      fun t _ ↦ (one_div t).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']

/- **Lemma 4.1 (Explicit Mertens first theorem)** (eq. (4.1)). -/
set_option maxHeartbeats 6500000 in
lemma mertens_first_explicit {R:ℕ} (hR : 2 ≤ R) {X₁ αlo αhi:ℝ}
    (hX₁ : 49 ≤ X₁) (hαlt : αlo < αhi)
    (hpsi : ∀ y:ℝ,X₁/(R:ℝ) ≤ y → αlo*y ≤ psiFn y ∧ psiFn y ≤ αhi*y) :
    let αbar : ℝ := (αlo+αhi)/2
    let δ : ℝ := (αhi-αlo)/2
    let C₁ : ℝ := αhi/(2*(R:ℝ)) +
      αbar*(Real.log (R:ℝ)-(∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ))+1-1/(R:ℝ))-1
    let E₁ : ℝ := αhi/(2*(R:ℝ)) +
      δ*(Real.log (R:ℝ) + ∑ m ∈ Icc 2 R,(1:ℝ)/(m:ℝ)) +
      (Real.log X₁/2+1)/X₁
    ∀ x:ℝ,X₁ ≤ x → |vonMangoldtL x-Real.log x-C₁| ≤ E₁ := by
  intro αbar δ C₁ E₁ x hx
  have hx_pos : 0 < x := by linarith
  have hX₁_pos : 0 < X₁ := by linarith
  have hR_pos : (0:ℝ) < (R:ℝ) := by positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hxR_pos : 0 < x/(R:ℝ) := div_pos hx_pos hR_pos
  have hxR_le : x/(R:ℝ) ≤ x :=
    div_le_self hx_pos.le (by exact_mod_cast (show 1 ≤ R by omega))
  have hxR_ge : X₁/(R:ℝ) ≤ x/(R:ℝ) := div_le_div_of_nonneg_right hx hR_pos.le
  -- Fractional-part decomposition L(x) = T(x)/x+S₁/x+S₂/x
  let fr (n:ℕ) : ℝ := x/(n:ℝ)-(⌊x/(n:ℝ)⌋₊:ℝ)
  have hfr_bd {n:ℕ} (hn : 1 ≤ n) : 0 ≤ fr n ∧ fr n < 1 := by
    have hnn : 0 ≤ x/(n:ℝ) := div_nonneg hx_pos.le (Nat.cast_nonneg n)
    exact ⟨sub_nonneg.mpr (Nat.floor_le hnn),
      by linarith [Nat.lt_floor_add_one (x/(n:ℝ))]⟩
  let S₁ : ℝ := ∑ n ∈ Icc 1 ⌊x/(R:ℝ)⌋₊,vonMangoldt n*fr n
  let S₂ : ℝ := ∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,vonMangoldt n*fr n
  have hfl_le : ⌊x/(R:ℝ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hxR_le
  have hsplit_sum : logFactFn x+S₁+S₂ = x*vonMangoldtL x := by
    have hun : Icc 1 ⌊x⌋₊ = Icc 1 ⌊x/(R:ℝ)⌋₊ ∪ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊ := by
      ext n; simp only [mem_Icc,mem_union,mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 ⌊x/(R:ℝ)⌋₊) (Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊) :=
      disjoint_left.mpr fun n h1 h2 ↦ by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
    have hS12 : S₁+S₂ = ∑ n ∈ Icc 1 ⌊x⌋₊,vonMangoldt n*fr n := by
      rw [hun,sum_union hdisj]
    rw [add_assoc,hS12,logFactFn_eq_sum_vonMangoldt hx_pos.le,← sum_add_distrib,
      vonMangoldtL,mul_sum]
    refine sum_congr rfl fun n hn ↦ by
      have hn1 := (mem_Icc.mp hn).1
      have hn_pos : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr hn1
      have hfl : ⌊x/(n:ℝ)⌋₊ = ⌊x⌋₊/n := le_antisymm
        ((Nat.le_div_iff_mul_le hn1).mpr (Nat.le_floor (by
          have := (le_div_iff₀ hn_pos).mp (Nat.floor_le (div_nonneg hx_pos.le hn_pos.le))
          exact_mod_cast this)))
        (Nat.le_floor ((le_div_iff₀ hn_pos).mpr
          ((by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ n :
            ((⌊x⌋₊/n:ℕ):ℝ)*(n:ℝ) ≤ (⌊x⌋₊:ℝ)).trans (Nat.floor_le hx_pos.le))))
      have hne : (n:ℝ) ≠ 0 := hn_pos.ne'
      dsimp only [fr]; rw [hfl]; field_simp; ring
  have hL_eq : vonMangoldtL x = logFactFn x/x+S₁/x+S₂/x := by
    field_simp; linarith
  -- Part 1: Stirling remainder |T(x)/x-(log x-1)| ≤ (log X₁/2+1)/X₁
  have hpart1 : |logFactFn x/x-(Real.log x-1)| ≤ (Real.log X₁/2+1)/X₁ := by
    obtain ⟨htl,hth⟩ := stirling_logFact_bounds hx_pos
    rw [show logPos x = Real.log x from
      max_eq_right (Real.log_nonneg (by linarith))] at htl hth
    have hlo : Real.log x-1-(Real.log x/2+1)/x ≤ logFactFn x/x := by
      rw [le_div_iff₀ hx_pos]
      have : (Real.log x-1-(Real.log x/2+1)/x)*x =
          x*Real.log x-x-(1/2)*Real.log x-1 := by field_simp; ring
      linarith
    have hhi : logFactFn x/x ≤ Real.log x-1+(Real.log x/2+1)/x := by
      rw [div_le_iff₀ hx_pos]
      have : (Real.log x-1+(Real.log x/2+1)/x)*x =
          x*Real.log x-x+(1/2)*Real.log x+1 := by field_simp; ring
      linarith
    have hmono : (Real.log x/2+1)/x ≤ (Real.log X₁/2+1)/X₁ := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact le_rfl
      · let g (t:ℝ) : ℝ := (Real.log t/2+1)/t
        have hdg : ∀ t ∈ Set.Icc X₁ x,
            HasDerivAt g (-(Real.log t+1)/(2*t^2)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hX₁_pos ht.1
          have h1 : HasDerivAt (fun u ↦ Real.log u/2+1) (t⁻¹/2) t :=
            ((Real.hasDerivAt_log ht_pos.ne').div_const 2).add_const 1
          refine (h1.div (hasDerivAt_id' t) ht_pos.ne').congr_deriv ?_
          have : t ≠ 0 := ht_pos.ne'; field_simp; ring
        obtain ⟨c,hc,hslope⟩ := exists_deriv_eq_slope g hlt
          (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hc_pos : 0 < c := lt_of_lt_of_le hX₁_pos hc.1.le
        have hc_log : 0 < Real.log c := Real.log_pos (by linarith [hc.1])
        have hd_eq : (g x-g X₁)/(x-X₁) = -(Real.log c+1)/(2*c^2) :=
          hslope.symm.trans ((hdg c (Set.Ioo_subset_Icc_self hc)).deriv)
        have hd_neg : (g x-g X₁)/(x-X₁) ≤ 0 := by
          rw [hd_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hdiff_le : g x-g X₁ ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt).le
          rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
        dsimp only [g] at hdiff_le; linarith
    have hrem_nn : 0 ≤ (Real.log X₁/2+1)/X₁ := div_nonneg
      (by linarith [Real.log_pos (show (1:ℝ) < X₁ by linarith)]) hX₁_pos.le
    rw [abs_le]; exact ⟨by linarith,by linarith⟩
  -- Part 2: |S₁/x-αhi/(2 R)| ≤ αhi/(2 R)
  have hpart2 : |S₁/x-αhi/(2*(R:ℝ))| ≤ αhi/(2*(R:ℝ)) := by
    have hS1_nn : 0 ≤ S₁ := sum_nonneg fun n hn ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hfr_bd (mem_Icc.mp hn).1).1
    have hS1_le : S₁ ≤ αhi*(x/(R:ℝ)) := by
      calc
        S₁ ≤ ∑ n ∈ Icc 1 ⌊x/(R:ℝ)⌋₊,vonMangoldt n :=
            sum_le_sum fun n hn ↦ mul_le_of_le_one_right
              ArithmeticFunction.vonMangoldt_nonneg (hfr_bd (mem_Icc.mp hn).1).2.le
        _ = psiFn (x/(R:ℝ)) := rfl
        _ ≤ αhi*(x/(R:ℝ)) := (hpsi _ hxR_ge).2
    have h0 : 0 ≤ S₁/x := div_nonneg hS1_nn hx_pos.le
    have h1 : S₁/x ≤ αhi/(R:ℝ) := by
      rw [div_le_iff₀ hx_pos]
      have : αhi*(x/(R:ℝ)) = αhi/(R:ℝ)*x := by ring
      linarith
    have hmid : αhi/(2*(R:ℝ)) = (1/2:ℝ)*(αhi/(R:ℝ)) := by ring
    rw [abs_le]; constructor <;> linarith
  -- Part 3: exact S₂ identity via partition of (x/R,x]+Abel summation+summation by parts
  let rpsi (t:ℝ) : ℝ := psiFn t-αbar*t
  have hrpsi_bd {t:ℝ} (ht : x/(R:ℝ) ≤ t) : |rpsi t| ≤ δ*t := by
    obtain ⟨hl,hh⟩ := hpsi t (hxR_ge.trans ht)
    dsimp only [rpsi,αbar,δ]
    rw [abs_le]; constructor <;> linarith
  have hS2_decomp : S₂ = x*(∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,
        vonMangoldt n/(n:ℝ)) -
      ∑ m ∈ Icc 1 (R-1),
        (m:ℝ)*(psiFn (x/(m:ℝ))-psiFn (x/((m+1:ℕ):ℝ))) := by
    have hfloor_sum : ∀ K:ℕ,1 ≤ K →
        ∑ n ∈ Ioc ⌊x/((K:ℝ))⌋₊ ⌊x⌋₊,
          vonMangoldt n*(⌊x/(n:ℝ)⌋₊:ℝ) =
        ∑ m ∈ Icc 1 (K-1),
          (m:ℝ)*(psiFn (x/(m:ℝ))-psiFn (x/((m+1:ℕ):ℝ))) := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hk1 : 1 ≤ k := hk
          have hfl_step : ⌊x/((k+1:ℕ):ℝ)⌋₊ ≤ ⌊x/(k:ℝ)⌋₊ :=
            Nat.floor_mono (div_le_div_of_nonneg_left hx_pos.le (by positivity)
              (by exact_mod_cast Nat.le_succ k))
          have hfl_top : ⌊x/(k:ℝ)⌋₊ ≤ ⌊x⌋₊ :=
            Nat.floor_mono (div_le_self hx_pos.le (by exact_mod_cast hk1))
          have hun : Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x⌋₊ =
              Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊ ∪ Ioc ⌊x/(k:ℝ)⌋₊ ⌊x⌋₊ := by
            ext n; simp only [mem_Ioc,mem_union]; omega
          have hdisj : Disjoint (Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊)
              (Ioc ⌊x/(k:ℝ)⌋₊ ⌊x⌋₊) :=
            disjoint_left.mpr fun n h1 h2 ↦ by
              have := (mem_Ioc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
          rw [hun,sum_union hdisj,ih hk1]
          have hpiece : ∑ n ∈ Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊,
                vonMangoldt n*(⌊x/(n:ℝ)⌋₊:ℝ) =
              (k:ℝ)*(psiFn (x/(k:ℝ))-psiFn (x/((k+1:ℕ):ℝ))) := by
            have hfl_eq : ∀ n ∈ Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊,
                ⌊x/(n:ℝ)⌋₊ = k := by
              intro n hn
              obtain ⟨hgt,hle⟩ := mem_Ioc.mp hn
              have hn_pos : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr (by omega)
              have h1 : x/((k+1:ℕ):ℝ) < (n:ℝ) := Nat.lt_of_floor_lt hgt
              have h2 : (n:ℝ) ≤ x/(k:ℝ) :=
                (Nat.le_floor_iff (by positivity)).mp hle
              refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
              · rw [le_div_iff₀ hn_pos]
                have := (le_div_iff₀ (show (0:ℝ) < (k:ℝ) by positivity)).mp h2
                linarith
              · rw [div_lt_iff₀ hn_pos]
                have := (div_lt_iff₀ (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)).mp h1
                push_cast at this; linarith
            calc
              _ = ∑ n ∈ Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊,
                    (k:ℝ)*vonMangoldt n :=
                  sum_congr rfl fun n hn ↦ by rw [hfl_eq n hn,mul_comm]
              _ = (k:ℝ) * ∑ n ∈ Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊,
                    vonMangoldt n := by rw [← mul_sum]
              _ = (k:ℝ)*(psiFn (x/(k:ℝ))-psiFn (x/((k+1:ℕ):ℝ))) := by
                  congr 1; unfold psiFn
                  have hsub : Icc 1 ⌊x/((k+1:ℕ):ℝ)⌋₊ ⊆ Icc 1 ⌊x/(k:ℝ)⌋₊ :=
                    Icc_subset_Icc_right hfl_step
                  have hsdiff : Icc 1 ⌊x/(k:ℝ)⌋₊ \ Icc 1 ⌊x/((k+1:ℕ):ℝ)⌋₊ =
                      Ioc ⌊x/((k+1:ℕ):ℝ)⌋₊ ⌊x/(k:ℝ)⌋₊ := by
                    ext n; simp only [Finset.mem_sdiff,mem_Icc,mem_Ioc]; omega
                  rw [← sum_sdiff hsub,hsdiff]; ring
          rw [hpiece,Nat.add_sub_cancel]
          have hsp : Icc 1 k = insert k (Icc 1 (k-1)) := by
            ext m; simp only [mem_Icc,mem_insert]; omega
          rw [hsp,sum_insert (by simp only [mem_Icc]; omega)]
    have hS2_raw : S₂ = x*(∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,
          vonMangoldt n/(n:ℝ)) -
        ∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,
          vonMangoldt n*(⌊x/(n:ℝ)⌋₊:ℝ) := by
      simp only [S₂,fr,mul_sub,sum_sub_distrib,mul_sum]
      congr 1; refine sum_congr rfl fun n _ ↦ by ring
    rw [hS2_raw,hfloor_sum R (by omega)]
  -- Abel summation on L(x)-L(x/R)
  have habel_L : ∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,
        vonMangoldt n/(n:ℝ) =
      αbar*Real.log (R:ℝ)+rpsi x/x-(R:ℝ)*rpsi (x/(R:ℝ))/x +
        ∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2 := by
    have hderiv_inv : ∀ t ∈ Set.Icc (x/(R:ℝ)) x,
        HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t^2)⁻¹) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hxR_pos ht.1
      exact hasDerivAt_inv ht_pos.ne'
    have hdiff : ∀ t ∈ Set.Icc (x/(R:ℝ)) x,DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t :=
      fun t ht ↦ (hderiv_inv t ht).differentiableAt
    have hcont_d : ContinuousOn (fun t : ℝ ↦ -(t^2)⁻¹) (Set.Icc (x/(R:ℝ)) x) :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦
        pow_ne_zero 2 (lt_of_lt_of_le hxR_pos ht.1).ne').neg
    have hint : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc (x/(R:ℝ)) x) :=
      hcont_d.integrableOn_Icc.congr_fun
        (fun t ht ↦ ((hderiv_inv t ht).deriv).symm) measurableSet_Icc
    have hab := abel_psi_Ioc hxR_pos.le hxR_le hdiff hint
    have hsum_eq : ∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,
          vonMangoldt n/(n:ℝ) =
        ∑ n ∈ Ioc ⌊x/(R:ℝ)⌋₊ ⌊x⌋₊,vonMangoldt n*(n:ℝ)⁻¹ :=
      sum_congr rfl fun n _ ↦ div_eq_mul_inv _ _
    have hint_eq : ∫ t in Set.Ioc (x/(R:ℝ)) x,deriv (fun u : ℝ ↦ u⁻¹) t*psiFn t =
        -(∫ t in Set.Ioc (x/(R:ℝ)) x,psiFn t/t^2) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [(hderiv_inv t (Set.Ioc_subset_Icc_self ht)).deriv]; ring
    have hint_psi : IntegrableOn (fun t : ℝ ↦ psiFn t/t^2) (Set.Ioc (x/(R:ℝ)) x) := by
      have hdom_psi : IntegrableOn (fun t : ℝ ↦ psiFn x/t^2) (Set.Ioc (x/(R:ℝ)) x) :=
        (ContinuousOn.div continuousOn_const (continuousOn_pow 2)
          fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hxR_pos ht.1).ne').integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
      refine Integrable.mono' hdom_psi
        ((psiFn_monotone.measurable.div (continuous_pow 2).measurable).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (div_nonneg (psiFn_nonneg t) (sq_nonneg t))]
      exact div_le_div_of_nonneg_right (psiFn_mono ht.2) (sq_nonneg t)
    have hint_main : IntegrableOn (fun t : ℝ ↦ αbar*((1:ℝ)/t))
        (Set.Ioc (x/(R:ℝ)) x) :=
      ((ContinuousOn.div continuousOn_const continuousOn_id fun t ht ↦
        (lt_of_lt_of_le hxR_pos ht.1).ne').const_mul αbar).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_split : ∫ t in Set.Ioc (x/(R:ℝ)) x,psiFn t/t^2 =
        αbar*Real.log (R:ℝ) + ∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2 := by
      have hcongr : ∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2 =
          ∫ t in Set.Ioc (x/(R:ℝ)) x,(psiFn t/t^2-αbar*((1:ℝ)/t)) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hxR_pos ht.1
          dsimp only [rpsi]; field_simp
      rw [hcongr,integral_sub hint_psi hint_main,integral_const_mul,
        setIntegral_inv_Ioc hxR_pos hxR_le,
        show x/(x/(R:ℝ)) = (R:ℝ) by field_simp]
      ring
    rw [hsum_eq,hab,hint_eq,sub_neg_eq_add,hint_split]
    have hpx : psiFn x = αbar*x+rpsi x := by dsimp only [rpsi]; ring
    have hpxR : psiFn (x/(R:ℝ)) = αbar*(x/(R:ℝ))+rpsi (x/(R:ℝ)) := by
      dsimp only [rpsi]; ring
    rw [hpx,hpxR]; field_simp; ring
  -- Summation by parts on ∑_{m=1}^{R-1} m (ψ(x/m)-ψ(x/(m+1)))
  have hsbp : ∑ m ∈ Icc 1 (R-1),
        (m:ℝ)*(psiFn (x/(m:ℝ))-psiFn (x/((m+1:ℕ):ℝ))) =
      αbar*x*((∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ))-1+1/(R:ℝ)) +
        rpsi x+(∑ m ∈ Icc 2 R,rpsi (x/(m:ℝ)))-(R:ℝ)*rpsi (x/(R:ℝ)) := by
    have hgen : ∀ K:ℕ,1 ≤ K → ∀ a : ℕ → ℝ,
        ∑ m ∈ Icc 1 K,(m:ℝ)*(a m-a (m+1)) =
          (∑ m ∈ Icc 1 K,a m)-(K:ℝ)*a (K+1) := by
      intro K hK a
      induction K with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hsp : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
            ext m; simp only [mem_Icc,mem_insert]; omega
          rw [hsp,sum_insert (by simp),sum_insert (by simp),ih hk]; push_cast; ring
    have h1 := hgen (R-1) (by omega) (fun m ↦ psiFn (x/(m:ℝ)))
    have hR1 : R-1+1 = R := by omega
    rw [hR1] at h1
    rw [h1]
    have hsum_psi : ∑ m ∈ Icc 1 (R-1),psiFn (x/(m:ℝ)) =
        αbar*x*(∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ)) +
          rpsi x + ∑ m ∈ Icc 2 (R-1),rpsi (x/(m:ℝ)) := by
      have hdecomp : ∑ m ∈ Icc 1 (R-1),psiFn (x/(m:ℝ)) =
          (∑ m ∈ Icc 1 (R-1),αbar*x*((1:ℝ)/(m:ℝ))) +
            ∑ m ∈ Icc 1 (R-1),rpsi (x/(m:ℝ)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun m _ ↦ by dsimp only [rpsi]; ring
      have hsp1 : Icc 1 (R-1) = insert 1 (Icc 2 (R-1)) := by
        ext m; simp only [mem_Icc,mem_insert]; omega
      have h2split : ∑ m ∈ Icc 1 (R-1),rpsi (x/(m:ℝ)) =
          rpsi x + ∑ m ∈ Icc 2 (R-1),rpsi (x/(m:ℝ)) := by
        rw [hsp1,sum_insert (by simp),Nat.cast_one,div_one]
      rw [hdecomp,← mul_sum,h2split,add_assoc]
    have hspR : Icc 2 R = insert R (Icc 2 (R-1)) := by
      ext m; simp only [mem_Icc,mem_insert]; omega
    have hR_psi : psiFn (x/(R:ℝ)) = αbar*(x/(R:ℝ))+rpsi (x/(R:ℝ)) := by
      dsimp only [rpsi]; ring
    have hR_sub : ((R-1:ℕ):ℝ) = (R:ℝ)-1 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [hsum_psi,hspR,sum_insert (by simp only [mem_Icc]; omega),hR_psi,hR_sub]
    field_simp; ring
  have hS2_err : S₂/x -
        αbar*(Real.log (R:ℝ)-(∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ)) +
          1-1/(R:ℝ)) =
      (∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2) -
        (1/x) * ∑ m ∈ Icc 2 R,rpsi (x/(m:ℝ)) := by
    rw [hS2_decomp,habel_L,hsbp]; field_simp; ring
  have hpart3 : |S₂/x -
        αbar*(Real.log (R:ℝ)-(∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ)) +
          1-1/(R:ℝ))| ≤
      δ*(Real.log (R:ℝ) + ∑ m ∈ Icc 2 R,(1:ℝ)/(m:ℝ)) := by
    rw [hS2_err]
    have hint_bd : |∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2| ≤
        δ*Real.log (R:ℝ) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ δ*((1:ℝ)/t)) (Set.Ioc (x/(R:ℝ)) x) :=
        ((ContinuousOn.div continuousOn_const continuousOn_id fun t ht ↦
          (lt_of_lt_of_le hxR_pos ht.1).ne').const_mul δ).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have h1 : ‖∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2‖ ≤
          ∫ t in Set.Ioc (x/(R:ℝ)) x,δ*((1:ℝ)/t) :=
        norm_integral_le_of_norm_le hdom
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
            have ht_pos : 0 < t := lt_trans hxR_pos ht.1
            rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht_pos)]
            calc
              |rpsi t| / t^2 ≤ (δ*t)/t^2 :=
                  div_le_div_of_nonneg_right (hrpsi_bd ht.1.le) (sq_nonneg t)
              _ = δ*((1:ℝ)/t) := by field_simp)
      rw [Real.norm_eq_abs,integral_const_mul,setIntegral_inv_Ioc hxR_pos hxR_le,
        show x/(x/(R:ℝ)) = (R:ℝ) by field_simp] at h1
      exact h1
    have hsum_bd : |(1/x) * ∑ m ∈ Icc 2 R,rpsi (x/(m:ℝ))| ≤
        δ * ∑ m ∈ Icc 2 R,(1:ℝ)/(m:ℝ) := by
      rw [abs_mul,abs_of_pos (by positivity)]
      calc
        (1/x) * |∑ m ∈ Icc 2 R,rpsi (x/(m:ℝ))|
          ≤ (1/x) * ∑ m ∈ Icc 2 R, |rpsi (x/(m:ℝ))| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1/x) * ∑ m ∈ Icc 2 R,δ*(x/(m:ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ hrpsi_bd
              (div_le_div_of_nonneg_left hx_pos.le (by
                have := (mem_Icc.mp hm).1; positivity)
                (by exact_mod_cast (mem_Icc.mp hm).2))) (by positivity)
        _ = δ * ∑ m ∈ Icc 2 R,(1:ℝ)/(m:ℝ) := by
            rw [mul_sum,mul_sum]
            refine sum_congr rfl fun m _ ↦ by field_simp
    have htri := abs_sub (∫ t in Set.Ioc (x/(R:ℝ)) x,rpsi t/t^2)
      ((1/x) * ∑ m ∈ Icc 2 R,rpsi (x/(m:ℝ)))
    linarith
  -- Combine Parts 1,2,3
  have hcomb : vonMangoldtL x-Real.log x-C₁ =
      (logFactFn x/x-(Real.log x-1)) +
      (S₁/x-αhi/(2*(R:ℝ))) +
      (S₂/x-αbar*(Real.log (R:ℝ) -
        (∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ))+1-1/(R:ℝ))) := by
    rw [hL_eq]; dsimp only [C₁]; ring
  rw [hcomb]
  have ht1 := abs_add_le
    ((logFactFn x/x-(Real.log x-1))+(S₁/x-αhi/(2*(R:ℝ))))
    (S₂/x-αbar*(Real.log (R:ℝ) -
      (∑ m ∈ Icc 1 (R-1),(1:ℝ)/(m:ℝ))+1-1/(R:ℝ)))
  have ht2 := abs_add_le
    (logFactFn x/x-(Real.log x-1)) (S₁/x-αhi/(2*(R:ℝ)))
  dsimp only [E₁]; linarith

/- ### Lemma 4.2: Explicit Mertens second theorem -/

/- Elementary prime-count bound `|{p ≤ N : p prime}| ≤ N/2` for `N ≥ 8`. -/
private lemma card_primes_le_half {N:ℕ} (hN : 8 ≤ N) :
    (((Icc 2 N).filter Nat.Prime).card:ℝ) ≤ (N:ℝ)/2 := by
  by_cases hN10 : N ≤ 10
  · have : N = 8 ∨ N = 9 ∨ N = 10 := by omega
    rcases this with rfl | rfl | rfl
    · have : ((Icc 2 8).filter Nat.Prime).card = 4 := by decide
      rw [this]; norm_num
    · have : ((Icc 2 9).filter Nat.Prime).card = 4 := by decide
      rw [this]; norm_num
    · have : ((Icc 2 10).filter Nat.Prime).card = 4 := by decide
      rw [this]; norm_num
  · have hsub : (Icc 2 N).filter Nat.Prime ⊆
        ({2,3,5,7} : Finset ℕ) ∪ (range ((N-11)/2+1)).image (fun k ↦ 2*k+11) := by
      intro p hp
      obtain ⟨hpI,hpr⟩ := mem_filter.mp hp
      obtain ⟨hp2,hpN⟩ := mem_Icc.mp hpI
      by_cases hp10 : p ≤ 10
      · refine mem_union_left _ ?_
        have : p ∈ (Icc 2 10).filter Nat.Prime :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2,hp10⟩,hpr⟩
        have heq : (Icc 2 10).filter Nat.Prime = {2,3,5,7} := by decide
        rwa [heq] at this
      · refine mem_union_right _ ?_
        have hodd : p % 2 = 1 := by
          rcases hpr.eq_two_or_odd with rfl | h
          · omega
          · exact h
        exact mem_image.mpr ⟨(p-11)/2,mem_range.mpr (by omega),by omega⟩
    have hcard_nat : ((Icc 2 N).filter Nat.Prime).card ≤ 4+((N-11)/2+1) :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (by decide) (card_image_le.trans (by rw [card_range]))))
    have h2 : 2*(4+((N-11)/2+1)) ≤ N := by omega
    have h2' : (2:ℝ)*(((Icc 2 N).filter Nat.Prime).card:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hcard_nat).trans h2
    linarith

/- Prime-power harmonic tail `0 ≤ ∑_{y < n ≤ x} Λ(n)/(n log n) - ∑_{y < p ≤ x} 1/p ≤ 1 / √y`
for `64 ≤ y ≤ x`. -/
set_option maxHeartbeats 6500000 in
private lemma prime_power_harmonic_tail {y x:ℝ} (hy : 64 ≤ y) :
    0 ≤ (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ))) -
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) ∧
    (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ))) -
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) ≤
      1/Real.sqrt y := by
  have hy_pos : 0 < y := by linarith
  have hsq_ge : 8 ≤ Real.sqrt y := by
    have : Real.sqrt 64 = (8:ℝ) := by
      rw [show (64:ℝ) = (8:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hy
  set S : Finset ℕ := (Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)
  have hdiff_eq :
      (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ))) -
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) =
      ∑ n ∈ S,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) := by
    have h1 : ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
          vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) =
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
          vonMangoldt p/((p:ℝ)*Real.log (p:ℝ))) +
        ∑ n ∈ S,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) := by
      have hpp : ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
            vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) =
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter IsPrimePow,
            vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h,zero_div]
      rw [hpp]
      have hun : (Ioc ⌊y⌋₊ ⌊x⌋₊).filter IsPrimePow =
          (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime ∪ S := by
        ext n; simp only [S,mem_filter,mem_union]
        exact ⟨fun ⟨hI,hp⟩ ↦ by by_cases h : n.Prime; exacts [Or.inl ⟨hI,h⟩,Or.inr ⟨hI,hp,h⟩],
          fun h ↦ h.elim (fun ⟨hI,hpr⟩ ↦ ⟨hI,hpr.isPrimePow⟩) (fun ⟨hI,hp,_⟩ ↦ ⟨hI,hp⟩)⟩
      have hdisj : Disjoint ((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) S :=
        disjoint_left.mpr fun n h1 h2 ↦ (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
      rw [hun,sum_union hdisj]
    have hpr_eq : ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
          vonMangoldt p/((p:ℝ)*Real.log (p:ℝ)) =
        ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hpr := (mem_filter.mp hp).2
      have hlog_ne : Real.log (p:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp
    rw [h1,hpr_eq]; ring
  rw [hdiff_eq]
  refine ⟨sum_nonneg fun n _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)), ?_⟩
  -- Embed S into pairs (p,k) ∈ ((Icc 2 ⌊x⌋₊).filter Prime) ×ˢ (Icc 2 ⌊x⌋₊) with y < p^k
  let M : ℕ := ⌊x⌋₊
  let Pset : Finset ℕ := (Icc 2 M).filter Nat.Prime
  let Pairs : Finset (ℕ × ℕ) :=
    (Pset ×ˢ Icc 2 M).filter (fun pk ↦ ⌊y⌋₊ < pk.1^pk.2 ∧ pk.1^pk.2 ≤ M)
  have hsum_pairs : ∑ n ∈ S,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) ≤
      ∑ pk ∈ Pairs,(1:ℝ)/((pk.2:ℝ)*(pk.1:ℝ)^pk.2) := by
    have himg : S ⊆ Pairs.image (fun pk ↦ pk.1^pk.2) := by
      intro n hn
      obtain ⟨hnI,hpp,hnpr⟩ := mem_filter.mp hn
      obtain ⟨hny,hnx⟩ := mem_Ioc.mp hnI
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p,k,hpr,hk0,rfl⟩ := hpp
      have hk2 : 2 ≤ k := by
        by_cases hk1 : k = 1
        · subst hk1; rw [pow_one] at hnpr; exact (hnpr hpr).elim
        · omega
      have hpM : p ≤ M := (Nat.le_self_pow (by omega) p).trans hnx
      have hkM : k ≤ M := by
        have h1 : k ≤ 2^k := Nat.lt_two_pow_self.le
        have h2 : 2^k ≤ p^k := Nat.pow_le_pow_left hpr.two_le k
        exact (h1.trans h2).trans hnx
      exact mem_image.mpr ⟨(p,k),mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,hpM⟩,hpr⟩,
          mem_Icc.mpr ⟨hk2,hkM⟩⟩,hny,hnx⟩,rfl⟩
    have hinj : ∀ a ∈ Pairs, ∀ b ∈ Pairs,a.1^a.2 = b.1^b.2 → a = b := by
      intro ⟨p₁,k₁⟩ h1 ⟨p₂,k₂⟩ h2 heq
      have hp₁ : p₁.Prime := (mem_filter.mp (mem_product.mp (mem_filter.mp h1).1).1).2
      have hp₂ : p₂.Prime := (mem_filter.mp (mem_product.mp (mem_filter.mp h2).1).1).2
      have hk₁ : 1 ≤ k₁ :=
        le_trans (by decide) (mem_Icc.mp (mem_product.mp (mem_filter.mp h1).1).2).1
      have hk₂ : 1 ≤ k₂ :=
        le_trans (by decide) (mem_Icc.mp (mem_product.mp (mem_filter.mp h2).1).2).1
      have hdvd : p₁ ∣ p₂^k₂ := heq ▸ dvd_pow_self p₁ (by omega)
      have hpeq : p₁ = p₂ := ((hp₂.dvd_iff_eq hp₁.ne_one).mp (hp₁.dvd_of_dvd_pow hdvd)).symm
      subst hpeq
      exact Prod.ext rfl (Nat.pow_right_injective hp₁.two_le heq)
    calc
      ∑ n ∈ S,vonMangoldt n/((n:ℝ)*Real.log (n:ℝ))
        ≤ ∑ n ∈ Pairs.image (fun pk ↦ pk.1^pk.2),
            vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) :=
          sum_le_sum_of_subset_of_nonneg himg fun n _ _ ↦
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
      _ = ∑ pk ∈ Pairs,(1:ℝ)/((pk.2:ℝ)*(pk.1:ℝ)^pk.2) := by
          rw [sum_image hinj]
          refine sum_congr rfl fun ⟨p,k⟩ hpk ↦ ?_
          have hpr : p.Prime := (mem_filter.mp (mem_product.mp (mem_filter.mp hpk).1).1).2
          have hk2 : 2 ≤ k := (mem_Icc.mp (mem_product.mp (mem_filter.mp hpk).1).2).1
          have hlog_ne : Real.log (p:ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
          have hk_ne : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hpr,Nat.cast_pow,Real.log_pow]
          field_simp
  -- Geometric series bound ∑_{k=k₀}^M 1/(k*p^k) ≤ 1/(k₀*p^(k₀-1)*(p-1))
  have hgeom_tail {p k₀:ℕ} (hp : 2 ≤ p) (hk₀ : 1 ≤ k₀) (S' : Finset ℕ)
      (hS' : ∀ k ∈ S',k₀ ≤ k) :
      ∑ k ∈ S',(1:ℝ)/((k:ℝ)*(p:ℝ)^k) ≤
        1/((k₀:ℝ)*(p:ℝ)^(k₀-1)*((p:ℝ)-1)) := by
    have hp_pos : (0:ℝ) < (p:ℝ) := by positivity
    have hp1 : (0:ℝ) < (p:ℝ)-1 := by
      have : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
      linarith
    have hinv_lt : (1:ℝ)/(p:ℝ) < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (show 1 < p by omega)
    have hhs := (hasSum_geometric_of_lt_one (by positivity) hinv_lt).mul_left
      ((1:ℝ)/((k₀:ℝ)*(p:ℝ)^k₀))
    calc
      ∑ k ∈ S',(1:ℝ)/((k:ℝ)*(p:ℝ)^k)
        ≤ ∑ k ∈ S',((1:ℝ)/((k₀:ℝ)*(p:ℝ)^k₀))*((1:ℝ)/(p:ℝ))^(k-k₀) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hkk : k₀ ≤ k := hS' k hk
          have hpow : (p:ℝ)^k = (p:ℝ)^k₀*(p:ℝ)^(k-k₀) := by
            rw [← pow_add,show k₀+(k-k₀) = k by omega]
          rw [hpow,one_div_pow,one_div_mul_one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hkle : (k₀:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkk
          have : (k₀:ℝ)*(p:ℝ)^k₀*(p:ℝ)^(k-k₀) ≤
              (k:ℝ)*((p:ℝ)^k₀*(p:ℝ)^(k-k₀)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hkle (by positivity)
          exact this
      _ = ∑ j ∈ S'.image (fun k ↦ k-k₀),
            ((1:ℝ)/((k₀:ℝ)*(p:ℝ)^k₀))*((1:ℝ)/(p:ℝ))^j := by
          symm; refine sum_image fun a ha b hb h ↦ ?_
          have := hS' a ha; have := hS' b hb; omega
      _ ≤ (1:ℝ)/((k₀:ℝ)*(p:ℝ)^k₀)*(1-1/(p:ℝ))⁻¹ :=
          hhs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans_eq hhs.tsum_eq
      _ = 1/((k₀:ℝ)*(p:ℝ)^(k₀-1)*((p:ℝ)-1)) := by
          have hpk : (p:ℝ)^k₀ = (p:ℝ)^(k₀-1)*(p:ℝ) := by
            conv_lhs => rw [show k₀ = (k₀-1)+1 by omega,pow_succ]
          rw [hpk]; field_simp
  -- Split by p ≤ N := ⌊√y⌋₊ vs p > N
  set N : ℕ := ⌊Real.sqrt y⌋₊
  have hN8 : 8 ≤ N := Nat.le_floor hsq_ge
  have hN_pos : (0:ℝ) < (N:ℝ) := by positivity
  have hN_le : (N:ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hN_gt : (7/8:ℝ)*Real.sqrt y ≤ (N:ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt y); linarith
  have hgroup : ∑ pk ∈ Pairs,(1:ℝ)/((pk.2:ℝ)*(pk.1:ℝ)^pk.2) =
      ∑ p ∈ Pset,
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k) := by
    simp only [Pairs,sum_filter,sum_product]
  -- Small primes p ≤ N: each inner sum ≤ 2/(3 y),count ≤ N/2 ≤ √y/2
  have hsmall : ∑ p ∈ Pset.filter (fun p ↦ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k) ≤
      1/(3*Real.sqrt y) := by
    have hinner (p:ℕ) (hp : p ∈ Pset.filter (fun p ↦ p ≤ N)) :
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k) ≤ 2/(3*y) := by
      set Ks := (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M)
      rcases Ks.eq_empty_or_nonempty with hemp | hne
      · rw [hemp,sum_empty]; positivity
      · have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have hpN : p ≤ N := (mem_filter.mp hp).2
        set k₀ := Ks.min' hne
        have hk₀_mem : k₀ ∈ Ks := min'_mem Ks hne
        have hk₀_gt : y < (p:ℝ)^k₀ := by
          have := Nat.lt_of_floor_lt (mem_filter.mp hk₀_mem).2.1
          exact_mod_cast this
        have hk₀_ge3 : 3 ≤ k₀ := by
          have hk2 : 2 ≤ k₀ := (mem_Icc.mp (mem_filter.mp hk₀_mem).1).1
          by_contra! hlt
          have hk_eq : k₀ = 2 := by omega
          rw [hk_eq] at hk₀_gt
          have hple : (p:ℝ) ≤ Real.sqrt y :=
            (show (p:ℝ) ≤ (N:ℝ) by exact_mod_cast hpN).trans hN_le
          have hp2 : (p:ℝ)^2 ≤ y := by
            calc (p:ℝ)^2 ≤ (Real.sqrt y)^2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg p) hple 2
              _ = y := Real.sq_sqrt hy_pos.le
          linarith
        have hg := hgeom_tail hpr.two_le (show 1 ≤ k₀ by omega) Ks (fun k hk ↦ min'_le Ks k hk)
        refine hg.trans ?_
        have hden : (3:ℝ)*y ≤ (k₀:ℝ)*(p:ℝ)^(k₀-1)*((p:ℝ)-1)*2 := by
          have h2p : (p:ℝ) ≤ 2*((p:ℝ)-1) := by
            have : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpr.two_le
            linarith
          have hpk : (p:ℝ)^k₀ ≤ (p:ℝ)^(k₀-1)*(2*((p:ℝ)-1)) := by
            conv_lhs => rw [show k₀ = (k₀-1)+1 by omega,pow_succ]
            exact mul_le_mul_of_nonneg_left h2p (by positivity)
          have hk3 : (3:ℝ) ≤ (k₀:ℝ) := by exact_mod_cast hk₀_ge3
          have h1 : (3:ℝ)*y ≤ (k₀:ℝ)*(p:ℝ)^k₀ :=
            mul_le_mul hk3 hk₀_gt.le hy_pos.le (by positivity)
          have h2 : (k₀:ℝ)*(p:ℝ)^k₀ ≤
              (k₀:ℝ)*((p:ℝ)^(k₀-1)*(2*((p:ℝ)-1))) :=
            mul_le_mul_of_nonneg_left hpk (by positivity)
          linarith
        have hpos_r : (0:ℝ) < (k₀:ℝ)*(p:ℝ)^(k₀-1)*((p:ℝ)-1) := by
          have : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpr.two_le
          exact mul_pos (by positivity) (by linarith)
        rw [div_le_div_iff₀ hpos_r (by positivity)]; linarith
    have hsub_P : Pset.filter (fun p ↦ p ≤ N) ⊆ (Icc 2 N).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpP,hpN⟩ := mem_filter.mp hp
      obtain ⟨hpI,hpr⟩ := mem_filter.mp hpP
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1,hpN⟩,hpr⟩
    have hcard_le : ((Pset.filter (fun p ↦ p ≤ N)).card:ℝ) ≤ Real.sqrt y/2 :=
      (show ((Pset.filter (fun p ↦ p ≤ N)).card:ℝ) ≤ (((Icc 2 N).filter Nat.Prime).card:ℝ) by
        exact_mod_cast card_le_card hsub_P).trans
        ((card_primes_le_half hN8).trans (by linarith))
    calc
      _ ≤ ∑ _p ∈ Pset.filter (fun p ↦ p ≤ N),(2:ℝ)/(3*y) := sum_le_sum hinner
      _ = ((Pset.filter (fun p ↦ p ≤ N)).card:ℝ)*(2/(3*y)) := by
          rw [sum_const,nsmul_eq_mul]
      _ ≤ (Real.sqrt y/2)*(2/(3*y)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1/(3*Real.sqrt y) := by
          have hsq : Real.sqrt y*Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
          have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
          field_simp; linarith
  -- Large primes p > N: each inner sum ≤ 1/(2 p (p-1)),telescoping to ≤ 1/(2 N)
  have hlarge : ∑ p ∈ Pset.filter (fun p ↦ ¬ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k) ≤
      1/(2*(N:ℝ)) := by
    have hsub_L : Pset.filter (fun p ↦ ¬ p ≤ N) ⊆ Icc (N+1) M := fun p hp ↦ by
      obtain ⟨hpP,hgt⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp (mem_filter.mp hpP).1).2⟩
    have htele : ∀ K:ℕ,
        ∑ n ∈ Icc (N+1) (N+K),(1:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) ≤
          1/(2*(N:ℝ)) := by
      intro K
      suffices ∑ n ∈ Icc (N+1) (N+K),((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) =
          1/(N:ℝ)-1/((N+K:ℕ):ℝ) by
        have heq : ∑ n ∈ Icc (N+1) (N+K),(1:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) =
            (1/2:ℝ) * ∑ n ∈ Icc (N+1) (N+K),((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) := by
          rw [mul_sum]
          refine sum_congr rfl fun n hn ↦ ?_
          have hn2 : (2:ℝ) ≤ (n:ℝ) := by
            have := (mem_Icc.mp hn).1; exact_mod_cast (show 2 ≤ n by omega)
          have : (0:ℝ) < (n:ℝ)-1 := by linarith
          field_simp; ring
        rw [heq,this]
        have hnn : (0:ℝ) ≤ 1/((N+K:ℕ):ℝ) := by positivity
        have hmul : (1/2:ℝ)*(1/(N:ℝ)) = 1/(2*(N:ℝ)) := by ring
        linarith
      induction K with
      | zero =>
        simp only [Nat.add_zero,show Icc (N+1) N = ∅ from Icc_eq_empty (by omega),
          sum_empty,sub_self]
      | succ j ih =>
        have hsp : Icc (N+1) (N+(j+1)) = insert (N+j+1) (Icc (N+1) (N+j)) := by
          ext n; simp only [mem_Icc,mem_insert]; omega
        rw [hsp,sum_insert (by simp only [mem_Icc]; omega),ih]
        push_cast; ring
    calc
      _ ≤ ∑ p ∈ Pset.filter (fun p ↦ ¬ p ≤ N),(1:ℝ)/(2*(p:ℝ)*((p:ℝ)-1)) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
          have hg := hgeom_tail hpr.two_le (k₀ := 2) (by decide)
            ((Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M))
            (fun k hk ↦ (mem_Icc.mp (mem_filter.mp hk).1).1)
          simpa only [Nat.cast_ofNat,show 2-1 = 1 from rfl,pow_one,mul_assoc] using hg
      _ ≤ ∑ n ∈ Icc (N+1) M,(1:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) :=
          sum_le_sum_of_subset_of_nonneg hsub_L fun n hn _ ↦ by
            have : (2:ℝ) ≤ (n:ℝ) := by
              have := (mem_Icc.mp hn).1; exact_mod_cast (show 2 ≤ n by omega)
            exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
      _ ≤ 1/(2*(N:ℝ)) := by
          by_cases hNM : N ≤ M
          · obtain ⟨K,hMK⟩ := Nat.exists_eq_add_of_le hNM
            rw [hMK]; exact htele K
          · rw [Icc_eq_empty (by omega),sum_empty]; positivity
  -- Combine small+large: 1/(3 √y)+1/(2 N) ≤ (1/3+4/7)/√y = 19/(21 √y) ≤ 1/√y
  have h12 : 1/(2*(N:ℝ)) ≤ 4/(7*Real.sqrt y) := by
    have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsplit_P : ∑ p ∈ Pset,
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k) =
      (∑ p ∈ Pset.filter (fun p ↦ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k)) +
      (∑ p ∈ Pset.filter (fun p ↦ ¬ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p^k ∧ p^k ≤ M),
          (1:ℝ)/((k:ℝ)*(p:ℝ)^k)) :=
    (sum_filter_add_sum_filter_not Pset (fun p ↦ p ≤ N) _).symm
  have hcomb : 1/(3*Real.sqrt y)+4/(7*Real.sqrt y) ≤ 1/Real.sqrt y := by
    have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have : 1/(3*Real.sqrt y)+4/(7*Real.sqrt y) = (19/21:ℝ)*(1/Real.sqrt y) := by
      field_simp; ring
    rw [this]; exact mul_le_of_le_one_left (by positivity) (by norm_num)
  linarith

/- **Lemma 4.2 (Explicit Mertens second theorem)** (eq. (4.2),with the sharper prime-power term
`log X₁ / √X₁`). -/
set_option maxHeartbeats 6500000 in
lemma mertens_second_explicit {X₁ C₁ E₁:ℝ} (hX₁ : 64 ≤ X₁)
    (hL : ∀ t:ℝ,X₁ ≤ t → |vonMangoldtL t-Real.log t-C₁| ≤ E₁) :
    let E₂ : ℝ := 2*E₁+Real.log X₁/Real.sqrt X₁
    ∀ y x:ℝ,X₁ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) -
        Real.log (Real.log x/Real.log y)| ≤ E₂/Real.log y := by
  intro E₂ y x hy hyx
  have hlog64 : (4:ℝ) < Real.log 64 := by
    have : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ) = (2:ℝ)^(6:ℕ) by norm_num,Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hlogX₁ : 4 < Real.log X₁ := lt_of_lt_of_le hlog64 (Real.log_le_log (by norm_num) hX₁)
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogy : 4 < Real.log y := lt_of_lt_of_le hlogX₁ (Real.log_le_log (by linarith) hy)
  have hlogx : 4 < Real.log x := lt_of_lt_of_le hlogy (Real.log_le_log hy_pos hyx)
  -- Abel summation on ∑_{y < n ≤ x} Λ(n)/(n log n)
  let c (n:ℕ) : ℝ := vonMangoldt n/(n:ℝ)
  have hc0 : c 0 = 0 := by simp [c]
  let f (t:ℝ) : ℝ := (Real.log t)⁻¹
  have hdf : ∀ t ∈ Set.Icc y x,HasDerivAt f (-(t*(Real.log t)^2)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hy_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith [Real.log_le_log hy_pos ht.1]
    refine ((Real.hasDerivAt_log ht_pos.ne').inv hlt_pos.ne').congr_deriv ?_
    have : t ≠ 0 := ht_pos.ne'; have : Real.log t ≠ 0 := hlt_pos.ne'; field_simp
  have hcont_d : ContinuousOn (fun t : ℝ ↦ -(t*(Real.log t)^2)⁻¹) (Set.Icc y x) := by
    refine (ContinuousOn.inv₀ (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht ↦
      (lt_of_lt_of_le hy_pos ht.1).ne').pow 2)) fun t ht ↦ ?_).neg
    have ht_pos : 0 < t := lt_of_lt_of_le hy_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith [Real.log_le_log hy_pos ht.1]
    exact (mul_pos ht_pos (sq_pos_of_pos hlt_pos)).ne'
  have hint_d : IntegrableOn (deriv f) (Set.Icc y x) :=
    hcont_d.integrableOn_Icc.congr_fun (fun t ht ↦ ((hdf t ht).deriv).symm) measurableSet_Icc
  have hab := abel_sum_Ioc c hc0 hy_pos.le hyx (fun t ht ↦ (hdf t ht).differentiableAt) hint_d
  change ∑ k ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,f k*c k =
    f x*vonMangoldtL x-f y*vonMangoldtL y -
      ∫ t in Set.Ioc y x,deriv f t*vonMangoldtL t at hab
  -- Two exact elementary integrals on (y,x]
  have hint1 : ∫ t in Set.Ioc y x,(1:ℝ)/(t*Real.log t) =
      Real.log (Real.log x/Real.log y) := by
    rw [← intervalIntegral.integral_of_le hyx]
    have hder : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun u ↦ Real.log (Real.log u)) ((1:ℝ)/(t*Real.log t)) t := by
      intro t ht; rw [Set.uIcc_of_le hyx] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hy_pos ht.1
      have hlt_pos : 0 < Real.log t := by linarith [Real.log_le_log hy_pos ht.1]
      refine ((Real.hasDerivAt_log hlt_pos.ne').comp t
        (Real.hasDerivAt_log ht_pos.ne')).congr_deriv ?_
      have : t ≠ 0 := ht_pos.ne'; have : Real.log t ≠ 0 := hlt_pos.ne'; field_simp
    have hci : ContinuousOn (fun t : ℝ ↦ (1:ℝ)/(t*Real.log t)) (Set.uIcc y x) := by
      rw [Set.uIcc_of_le hyx]
      exact ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦
          (lt_of_lt_of_le hy_pos ht.1).ne'))
        fun t ht ↦ (mul_pos (lt_of_lt_of_le hy_pos ht.1)
          (by linarith [Real.log_le_log hy_pos ht.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci.intervalIntegrable,
      Real.log_div (by linarith) (by linarith)]
  have hint2 : ∫ t in Set.Ioc y x,(1:ℝ)/(t*(Real.log t)^2) =
      1/Real.log y-1/Real.log x := by
    rw [← intervalIntegral.integral_of_le hyx]
    have hder : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun u ↦ -f u) ((1:ℝ)/(t*(Real.log t)^2)) t := by
      intro t ht; rw [Set.uIcc_of_le hyx] at ht
      have h := (hdf t ht).neg; rw [neg_neg,← one_div] at h; exact h
    have hci : ContinuousOn (fun t : ℝ ↦ (1:ℝ)/(t*(Real.log t)^2)) (Set.uIcc y x) := by
      rw [Set.uIcc_of_le hyx]
      exact hcont_d.neg.congr fun t _ ↦ by simp [one_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci.intervalIntegrable]
    simp only [f,one_div]; ring
  -- Rewrite via L₁(t) = L(t)-log t-C₁
  let L₁ (t:ℝ) : ℝ := vonMangoldtL t-Real.log t-C₁
  have hint_w : IntegrableOn (fun t : ℝ ↦ (1:ℝ)/(t*(Real.log t)^2)) (Set.Ioc y x) :=
    (hcont_d.neg.congr fun t _ ↦ by simp [one_div]).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_L1 : IntegrableOn (fun t : ℝ ↦ L₁ t/(t*(Real.log t)^2)) (Set.Ioc y x) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ L₁ t/(t*(Real.log t)^2))
        (volume.restrict (Set.Ioc y x)) :=
      (((vonMangoldtL_monotone.measurable.sub Real.measurable_log).sub measurable_const).div
        (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
    refine (hint_w.const_mul E₁).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have ht_pos : 0 < t := lt_trans hy_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith [Real.log_lt_log hy_pos ht.1]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlt_pos)),
      mul_one_div]
    exact div_le_div_of_nonneg_right (hL t (hy.trans ht.1.le)) (by positivity)
  have hint_log : IntegrableOn (fun t : ℝ ↦ (1:ℝ)/(t*Real.log t)) (Set.Ioc y x) :=
    (ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦
        (lt_of_lt_of_le hy_pos ht.1).ne'))
      fun t ht ↦ (mul_pos (lt_of_lt_of_le hy_pos ht.1)
        (by linarith [Real.log_le_log hy_pos ht.1])).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hvm_err : |(∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
        vonMangoldt n/((n:ℝ)*Real.log (n:ℝ))) -
      Real.log (Real.log x/Real.log y)| ≤ 2*E₁/Real.log y := by
    have hsum_eq : ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
          vonMangoldt n/((n:ℝ)*Real.log (n:ℝ)) =
        ∑ k ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,f k*c k :=
      sum_congr rfl fun k _ ↦ by dsimp only [f,c]; ring
    have hint_eq : -(∫ t in Set.Ioc y x,deriv f t*vonMangoldtL t) =
        Real.log (Real.log x/Real.log y)+C₁*(1/Real.log y-1/Real.log x) +
          ∫ t in Set.Ioc y x,L₁ t/(t*(Real.log t)^2) := by
      rw [← integral_neg]
      have hcg : ∫ t in Set.Ioc y x, -(deriv f t*vonMangoldtL t) =
          ∫ t in Set.Ioc y x,
            ((1:ℝ)/(t*Real.log t)+C₁*((1:ℝ)/(t*(Real.log t)^2)) +
              L₁ t/(t*(Real.log t)^2)) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hy_pos ht.1
          have hlt_pos : 0 < Real.log t := by linarith [Real.log_lt_log hy_pos ht.1]
          rw [(hdf t (Set.Ioc_subset_Icc_self ht)).deriv]
          dsimp only [L₁]; field_simp; ring
      have h12 : IntegrableOn (fun t : ℝ ↦ (1:ℝ)/(t*Real.log t) +
          C₁*((1:ℝ)/(t*(Real.log t)^2))) (Set.Ioc y x) :=
        hint_log.add (hint_w.const_mul C₁)
      rw [hcg,integral_add h12 hint_L1,
        integral_add hint_log (hint_w.const_mul C₁),integral_const_mul,hint1,hint2]
    have halg : (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
          vonMangoldt n/((n:ℝ)*Real.log (n:ℝ))) -
        Real.log (Real.log x/Real.log y) =
        L₁ x/Real.log x-L₁ y/Real.log y +
          ∫ t in Set.Ioc y x,L₁ t/(t*(Real.log t)^2) := by
      rw [hsum_eq,hab,show f x*vonMangoldtL x-f y*vonMangoldtL y -
          (∫ t in Set.Ioc y x,deriv f t*vonMangoldtL t) =
          f x*vonMangoldtL x-f y*vonMangoldtL y +
          -(∫ t in Set.Ioc y x,deriv f t*vonMangoldtL t) by ring,hint_eq]
      have hLx : vonMangoldtL x = L₁ x+Real.log x+C₁ := by dsimp only [L₁]; ring
      have hLy : vonMangoldtL y = L₁ y+Real.log y+C₁ := by dsimp only [L₁]; ring
      rw [hLx,hLy]; dsimp only [f]; field_simp; ring
    have hb1 : |L₁ x/Real.log x| ≤ E₁/Real.log x := by
      rw [abs_div,abs_of_pos (show 0 < Real.log x by linarith)]
      exact div_le_div_of_nonneg_right (hL x (hy.trans hyx)) (by linarith)
    have hb2 : |L₁ y/Real.log y| ≤ E₁/Real.log y := by
      rw [abs_div,abs_of_pos (show 0 < Real.log y by linarith)]
      exact div_le_div_of_nonneg_right (hL y hy) (by linarith)
    have hb3 : |∫ t in Set.Ioc y x,L₁ t/(t*(Real.log t)^2)| ≤
        E₁*(1/Real.log y-1/Real.log x) := by
      have h := norm_integral_le_of_norm_le
        (f := fun t : ℝ ↦ L₁ t/(t*(Real.log t)^2)) (hint_w.const_mul E₁)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hy_pos ht.1
          have hlt_pos : 0 < Real.log t := by linarith [Real.log_lt_log hy_pos ht.1]
          rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlt_pos)),
            mul_one_div]
          exact div_le_div_of_nonneg_right (hL t (hy.trans ht.1.le)) (by positivity))
      rwa [Real.norm_eq_abs,integral_const_mul,hint2] at h
    rw [halg]
    have ht1 := abs_add_le (L₁ x/Real.log x-L₁ y/Real.log y)
      (∫ t in Set.Ioc y x,L₁ t/(t*(Real.log t)^2))
    have ht2 := abs_sub (L₁ x/Real.log x) (L₁ y/Real.log y)
    have hsimp : E₁/Real.log x+E₁/Real.log y+E₁*(1/Real.log y-1/Real.log x) =
        2*E₁/Real.log y := by ring
    linarith
  -- Bound prime-power tail 1 / √y ≤ (log X₁ / √X₁)/log y
  obtain ⟨hpp_nn,hpp_le⟩ := prime_power_harmonic_tail (hX₁.trans hy)
  have hpp_mono : 1/Real.sqrt y ≤ (Real.log X₁/Real.sqrt X₁)/Real.log y := by
    rw [le_div_iff₀ (by linarith),one_div_mul_eq_div]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · let g (t:ℝ) : ℝ := Real.log t/Real.sqrt t
      have hdg : ∀ t ∈ Set.Icc X₁ y,
          HasDerivAt g ((1-Real.log t/2)/(t*Real.sqrt t)) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have h := (Real.hasDerivAt_log ht_pos.ne').div (Real.hasDerivAt_sqrt ht_pos.ne') hsq_pos.ne'
        refine h.congr_deriv ?_
        have hsq : Real.sqrt t^2 = t := Real.sq_sqrt ht_pos.le
        have : t ≠ 0 := ht_pos.ne'; have : Real.sqrt t ≠ 0 := hsq_pos.ne'
        field_simp; rw [hsq]; ring
      obtain ⟨u,hu,hsl⟩ := exists_deriv_eq_slope g hlt
        (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      have hu_log : 4 < Real.log u :=
        lt_trans hlogX₁ (Real.log_lt_log (by linarith) hu.1)
      have hu_pos : 0 < u := by linarith [hu.1]
      have hd_eq : (g y-g X₁)/(y-X₁) = (1-Real.log u/2)/(u*Real.sqrt u) :=
        hsl.symm.trans (hdg u (Set.Ioo_subset_Icc_self hu)).deriv
      have hd_neg : (g y-g X₁)/(y-X₁) ≤ 0 := by
        rw [hd_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hdiff_le : g y-g X₁ ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt).le
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
      dsimp only [g] at hdiff_le; linarith
  have hfin : |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) -
        Real.log (Real.log x/Real.log y)| ≤
      2*E₁/Real.log y+(Real.log X₁/Real.sqrt X₁)/Real.log y := by
    rw [abs_le] at hvm_err ⊢
    exact ⟨by linarith,by linarith⟩
  have : 2*E₁/Real.log y+(Real.log X₁/Real.sqrt X₁)/Real.log y = E₂/Real.log y := by
    dsimp only [E₂]; ring
  linarith

/- ### Theorem 4.3(1): Explicit Mertens third theorem and pure real proof of `C_M = -γ` -/

/- Elementary logarithm inequality `0 ≤ -log(1-u)-u ≤ u^2/(2*(1-u))` on `[0,1)`. -/
private lemma neg_log_one_sub_sub_bounds {u:ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ -Real.log (1-u)-u ∧ -Real.log (1-u)-u ≤ u^2/(2*(1-u)) := by
  have h1u : 0 < 1-u := by linarith
  refine ⟨?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos h1u; linarith
  · rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp
    · let g (t:ℝ) : ℝ := t^2/(2*(1-t))-(-Real.log (1-t)-t)
      have hdg : ∀ t ∈ Set.Icc 0 u,HasDerivAt g (t^2/(2*(1-t)^2)) t := by
        intro t ht
        have h1t : 0 < 1-t := by linarith [ht.2]
        have h1 : HasDerivAt (fun s ↦ s^2/(2*(1-s)))
            ((2*t*(2*(1-t))-t^2*(-2))/(2*(1-t))^2) t := by
          have hn : HasDerivAt (fun s : ℝ ↦ s^2) (2*t) t := by
            simpa using (hasDerivAt_pow 2 t)
          have hd : HasDerivAt (fun s : ℝ ↦ 2*(1-s)) (-2) t := by
            simpa using ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul 2
          exact hn.div hd (by positivity)
        have h2 : HasDerivAt (fun s ↦ -Real.log (1-s)-s) ((1-t)⁻¹-1) t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ 1-s) (0-1) t :=
            (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
          have hl := hsub.log h1t.ne'
          refine (hl.neg.sub (hasDerivAt_id' t)).congr_deriv ?_
          have : 1-t ≠ 0 := h1t.ne'; field_simp; ring
        refine (h1.sub h2).congr_deriv ?_
        have : 1-t ≠ 0 := h1t.ne'; field_simp; ring
      obtain ⟨c,hc,hsl⟩ := exists_deriv_eq_slope g hpos
        (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      have hd_eq : (g u-g 0)/(u-0) = c^2/(2*(1-c)^2) :=
        hsl.symm.trans (hdg c (Set.Ioo_subset_Icc_self hc)).deriv
      have h1c : 0 < 1-c := by linarith [hc.2]
      have hnn : 0 ≤ (g u-g 0)/(u-0) := by rw [hd_eq]; positivity
      have hgu : 0 ≤ g u := by
        have hg0 : g 0 = 0 := by simp [g]
        have := mul_nonneg hnn hpos.le
        rw [sub_zero,div_mul_cancel₀ _ hpos.ne',hg0,sub_zero] at this
        exact this
      dsimp only [g] at hgu; linarith

/- Monotonicity of `u ↦ -log(1-u)-u` on `[0,1)`. -/
private lemma neg_log_one_sub_sub_mono {u v:ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    -Real.log (1-u)-u ≤ -Real.log (1-v)-v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · let g (t:ℝ) : ℝ := -Real.log (1-t)-t
    have hdg : ∀ t ∈ Set.Icc u v,HasDerivAt g (t/(1-t)) t := by
      intro t ht
      have h1t : 0 < 1-t := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ ↦ 1-s) (0-1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
      refine ((hsub.log h1t.ne').neg.sub (hasDerivAt_id' t)).congr_deriv ?_
      have : 1-t ≠ 0 := h1t.ne'; field_simp; ring
    obtain ⟨c,hc,hsl⟩ := exists_deriv_eq_slope g hlt
      (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have h1c : 0 < 1-c := by linarith [hc.2]
    have hc0 : 0 ≤ c := hu0.trans hc.1.le
    have hd_nn : 0 ≤ (g v-g u)/(v-u) := by
      rw [hsl.symm.trans (hdg c (Set.Ioo_subset_Icc_self hc)).deriv]; positivity
    have := mul_nonneg hd_nn (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
    dsimp only [g] at this; linarith

/- Euler's integral `∫_{0}^{∞} log u*exp(-u) du = -γ` from `Γ'(1) = -γ`. -/
private lemma integral_log_mul_exp_neg_Ioi :
    ∫ u : ℝ in Set.Ioi (0:ℝ),Real.log u*Real.exp (-u) = -Real.eulerMascheroniConstant := by
  have h1 : HasDerivAt Complex.Gamma (-Real.eulerMascheroniConstant : ℂ) 1 :=
    Complex.hasDerivAt_Gamma_one
  have h2 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have heq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0:ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have huniq : (∫ t : ℝ in Set.Ioi (0:ℝ),
        (t : ℂ)^((1 : ℂ)-1)*((Real.log t*Real.exp (-t):ℝ) : ℂ)) =
      (-Real.eulerMascheroniConstant : ℂ) := by
    have h2' : HasDerivAt Complex.Gamma _ 1 := h2.congr_of_eventuallyEq heq
    convert h2'.unique h1 using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; rfl
  have hsimp : (∫ t : ℝ in Set.Ioi (0:ℝ),
        (t : ℂ)^((1 : ℂ)-1)*((Real.log t*Real.exp (-t):ℝ) : ℂ)) =
      ((∫ t : ℝ in Set.Ioi (0:ℝ),Real.log t*Real.exp (-t):ℝ) : ℂ) := by
    have hc : (∫ t : ℝ in Set.Ioi (0:ℝ),
          (t : ℂ)^((1 : ℂ)-1)*((Real.log t*Real.exp (-t):ℝ) : ℂ)) =
        ∫ t : ℝ in Set.Ioi (0:ℝ),((Real.log t*Real.exp (-t):ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
    rw [hc]; exact integral_ofReal
  exact Complex.ofReal_injective (by rw [← hsimp,huniq,← Complex.ofReal_neg])

/- `log u*exp(-u)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun u : ℝ ↦ Real.log u*Real.exp (-u)) (Set.Ioi (0:ℝ)) := by
  have hun : Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) 1 ∪ Set.Ioi (1:ℝ) := by
    ext u; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
    exact ⟨fun h ↦ by by_cases h1 : u ≤ 1; exacts [Or.inl ⟨h,h1⟩,Or.inr (by linarith)],
      fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ by linarith)⟩
  rw [hun]
  refine IntegrableOn.union ?_ ?_
  · have hlog : IntegrableOn Real.log (Set.Ioc (0:ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    refine hlog.norm.mono'
      (Real.measurable_log.aestronglyMeasurable.mul (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
  · have hdom : IntegrableOn (fun u : ℝ ↦ 2*Real.exp (-(1/2:ℝ)*u)) (Set.Ioi (1:ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 1).const_mul 2
    refine hdom.mono'
      (Real.measurable_log.aestronglyMeasurable.mul (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    have hlu : 0 ≤ Real.log u := Real.log_nonneg (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hlu (Real.exp_pos _).le)]
    have h1 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have h2 : u/2 ≤ Real.exp (u/2) := (by linarith [Real.add_one_le_exp (u/2)])
    have h3 : u*Real.exp (-u) ≤ 2*Real.exp (-(1/2:ℝ)*u) := by
      have : Real.exp (-u) = Real.exp (-(1/2:ℝ)*u)*Real.exp (-(u/2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      have h4 : u*Real.exp (-(u/2)) ≤ 2 := by
        rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]; linarith
      nlinarith [Real.exp_pos (-(1/2:ℝ)*u)]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3

/- Pure real `σ → 1⁺` identification: if `log(D(y) log y) → C_M` as `y → ∞`,then
`C_M = -Real.eulerMascheroniConstant`. -/
set_option maxHeartbeats 6500000 in
private lemma mertens_constant_eq_neg_gamma {C_M:ℝ}
    (hlim : Tendsto (fun y : ℝ ↦ Real.log (mertensD y*Real.log y)) atTop (nhds C_M)) :
    C_M = -Real.eulerMascheroniConstant := by
  -- Convergent prime-square defect series S₂ = ∑_p (-log(1-1/p)-1/p)
  let g₂ (p : Nat.Primes) : ℝ := -Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹
  have hg₂_nn (p : Nat.Primes) : 0 ≤ g₂ p :=
    (neg_log_one_sub_sub_bounds (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))).1
  have hsum_g₂ : Summable g₂ := by
    have hdom : Summable (fun n : ℕ ↦ (1:ℝ)/(n:ℝ)^2) := by
      simp
    refine Summable.of_nonneg_of_le hg₂_nn (fun p ↦ ?_) (hdom.comp_injective Subtype.val_injective)
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.prop.two_le
    have hbd := (neg_log_one_sub_sub_bounds (u := (p:ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).2
    refine hbd.trans ?_
    have h1p : (1/2:ℝ) ≤ 1-(p:ℝ)⁻¹ := by
      have : (p:ℝ)⁻¹ ≤ 1/2 := by simpa only [one_div] using one_div_le_one_div_of_le two_pos hp2
      linarith
    have : ((p:ℝ)⁻¹)^2/(2*(1-(p:ℝ)⁻¹)) ≤ ((p:ℝ)⁻¹)^2/(2*(1/2)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    norm_num at this
    change ((p:ℝ)⁻¹)^2/(2*(1-(p:ℝ)⁻¹)) ≤ 1/(p:ℝ)^2
    simpa only [inv_pow,one_div] using this
  set S₂ : ℝ := ∑' p : Nat.Primes,g₂ p
  set B_M : ℝ := -C_M-S₂
  -- Truncated prime harmonic sum B(t) = ∑_{p ≤ t} 1/p = log(log t)+B_M+η(t) with η(t) → 0
  let B (t:ℝ) : ℝ := ∑ p ∈ (Icc 2 ⌊t⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)
  let η (t:ℝ) : ℝ := B t-Real.log (Real.log t)-B_M
  have hη_lim : Tendsto η atTop (nhds 0) := by
    -- Relate log(D(t) log t) = -∑_{p < t} (1/p+g₂(p))+log(log t)
    have hS2_trunc : Tendsto
        (fun t : ℝ ↦ ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,
          (-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹))
        atTop (nhds S₂) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hts := Metric.tendsto_nhds.mp hsum_g₂.hasSum
      obtain ⟨F,hF⟩ := eventually_atTop.mp (hts ε hε)
      let M : ℕ := F.sup (fun p : Nat.Primes ↦ (p:ℕ))+1
      refine ⟨(M:ℝ),fun t ht ↦ ?_⟩
      have hMt : M ≤ ⌈t⌉₊ := by simpa only [Nat.ceil_natCast] using Nat.ceil_mono ht
      let Ft : Finset Nat.Primes :=
        ((range ⌈t⌉₊).filter Nat.Prime).attach.map
          ⟨fun x ↦ ⟨x.1,(mem_filter.mp x.2).2⟩,fun a b h ↦
            Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hFsub : F ⊆ Ft := by
        intro p hp
        have hlt : (p:ℕ) < ⌈t⌉₊ :=
          lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := fun q : Nat.Primes ↦ (q:ℕ)) hp)) hMt
        have hmem : (p:ℕ) ∈ (range ⌈t⌉₊).filter Nat.Prime :=
          mem_filter.mpr ⟨mem_range.mpr hlt,p.prop⟩
        exact mem_map.mpr ⟨⟨p.1,hmem⟩,mem_attach _ _,Subtype.ext rfl⟩
      have heq_sum : ∑ p ∈ Ft,g₂ p =
          ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹) := by
        simp only [Ft,sum_map,g₂]
        exact sum_attach ((range ⌈t⌉₊).filter Nat.Prime)
          (fun n ↦ -Real.log (1-(n:ℝ)⁻¹)-(n:ℝ)⁻¹)
      rw [← heq_sum]
      exact hF Ft hFsub
    have hdiff_B : Tendsto
        (fun t : ℝ ↦ B t - ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,(1:ℝ)/(p:ℝ))
        atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (eventually_ge_atTop (2:ℝ) |>.mono fun _ _ ↦ norm_nonneg _)
          (eventually_ge_atTop (2:ℝ) |>.mono fun t ht ↦ show
            ‖B t - ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)‖ ≤ 1/t by
            have hsub : (range ⌈t⌉₊).filter Nat.Prime ⊆ (Icc 2 ⌊t⌋₊).filter Nat.Prime := by
              intro p hp
              obtain ⟨hpr,hprime⟩ := mem_filter.mp hp
              have hlt : (p:ℝ) < t := Nat.lt_ceil.mp (mem_range.mp hpr)
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,
                (Nat.le_floor_iff (by linarith)).mpr hlt.le⟩,hprime⟩
            dsimp only [B]
            rw [Real.norm_eq_abs,← sum_sdiff hsub,add_sub_cancel_right]
            have hsdiff_sub : ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime) ⊆
                {⌊t⌋₊} := by
              intro p hp
              obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
              obtain ⟨hpI,hprime⟩ := mem_filter.mp hp1
              have hge : t ≤ (p:ℝ) := by
                by_contra! hlt
                exact hp2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt),hprime⟩)
              have hle : (p:ℝ) ≤ t := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hpI).2
              have heq : (p:ℝ) = t := le_antisymm hle hge
              have : ⌊t⌋₊ = p := by rw [← heq,Nat.floor_natCast]
              exact mem_singleton.mpr this.symm
            rw [abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
            by_cases hmem : ⌊t⌋₊ ∈
                ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime)
            · have heq_s : ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime) =
                  {⌊t⌋₊} := Subset.antisymm hsdiff_sub (singleton_subset_iff.mpr hmem)
              obtain ⟨_,hp2⟩ := mem_sdiff.mp hmem
              have hprime := (mem_filter.mp (mem_sdiff.mp hmem).1).2
              have ht_le : t ≤ (⌊t⌋₊:ℝ) := by
                by_contra! hlt
                exact hp2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt),hprime⟩)
              rw [heq_s,sum_singleton]
              exact one_div_le_one_div_of_le (by linarith) ht_le
            · have hemp : ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime) = ∅ :=
                eq_empty_iff_forall_notMem.mpr fun p hp ↦
                  hmem ((mem_singleton.mp (hsdiff_sub hp)) ▸ hp)
              rw [hemp,sum_empty]; positivity)
          (tendsto_const_nhds.div_atTop tendsto_id)
    have hcomb := (hdiff_B.sub hlim).sub hS2_trunc
    have h0 : (0:ℝ)-C_M-S₂-B_M = 0 := by dsimp only [B_M]; ring
    rw [← h0]
    refine (hcomb.sub tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlogD : Real.log (mertensD t) =
        ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,Real.log (1-(p:ℝ)⁻¹) := by
      unfold mertensD
      rw [Real.log_prod fun p hp ↦ by
        have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have : (1:ℝ)/(p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith]
      exact sum_congr rfl fun p _ ↦ by simp [one_div]
    rw [Real.log_mul (mertensD_pos t).ne' hlog_pos.ne',hlogD]
    dsimp only [η]
    have hsum_alg : (∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) +
          (∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,Real.log (1-(p:ℝ)⁻¹)) +
          (∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹)) = 0 := by
      rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_eq_zero fun p _ ↦ by simp [one_div]; ring
    linarith
  -- Real Euler product identity (4.5) for σ > 1
  have heuler (σ:ℝ) (hσ : 1 < σ) :
      Real.log (∑' n:ℕ,(n:ℝ)^(-σ)) =
        (∑' p : Nat.Primes,(p:ℝ)^(-σ)) +
          ∑' p : Nat.Primes,(-Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)) := by
    let f : ℕ →*₀ ℝ :=
      { toFun := fun n ↦ (n:ℝ)^(-σ)
        map_zero' := by rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
        map_one' := by rw [Nat.cast_one]; exact Real.one_rpow _
        map_mul' := fun a b ↦ by
          rw [Nat.cast_mul]; exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) }
    have hsum_f : Summable (fun n : ℕ ↦ ‖f n‖) := by
      refine (Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦ ?_
      dsimp only [f,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),Real.rpow_neg
        (Nat.cast_nonneg n)]
    have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum_f
    have hzeta_pos : 0 < ∑' n:ℕ,f n := by
      have h1 : f 1 ≤ ∑' n:ℕ,f n :=
        hsum_f.of_norm.le_tsum 1 fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
      have hf1 : f 1 = 1 := f.map_one
      linarith
    have hlog_hs : HasSum (fun p : Nat.Primes ↦ -Real.log (1-(p:ℝ)^(-σ)))
        (Real.log (∑' n:ℕ,(n:ℝ)^(-σ))) := by
      have ht := (Real.continuousAt_log hzeta_pos.ne').tendsto.comp hprod
      refine ht.congr fun F ↦ ?_
      dsimp only [Function.comp_apply,f,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
      have hfac_pos (p : Nat.Primes) : 0 < 1-(p:ℝ)^(-σ) := by
        have : (p:ℝ)^(-σ) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
        linarith
      rw [Real.log_prod fun p _ ↦ inv_ne_zero (hfac_pos p).ne']
      exact sum_congr rfl fun p _ ↦ Real.log_inv _
    have hsum_p : Summable (fun p : Nat.Primes ↦ (p:ℝ)^(-σ)) :=
      hsum_f.of_norm.comp_injective Subtype.val_injective
    have hsum_g : Summable
        (fun p : Nat.Primes ↦ -Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)) := by
      refine Summable.of_nonneg_of_le
        (fun p ↦ (neg_log_one_sub_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith))).1)
        (fun p ↦ ?_) hsum_g₂
      have hle : (p:ℝ)^(-σ) ≤ (p:ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
      exact neg_log_one_sub_sub_mono (Real.rpow_nonneg (Nat.cast_nonneg _) _) hle
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))
    rw [← hlog_hs.tsum_eq,← hsum_p.tsum_add hsum_g]
    congr 1; ext p; ring
  -- Limit 1: log(∑_{n≥1} n^(-σ))-log(1/(σ-1)) → 0 as σ → 1⁺
  have hlim_lhs : Tendsto
      (fun σ : ℝ ↦ Real.log (∑' n:ℕ,(n:ℝ)^(-σ))-Real.log (1/(σ-1)))
      (𝓝[>] (1:ℝ)) (nhds 0) := by
    have hzeta_bd (σ:ℝ) (hσ : 1 < σ) :
        1/(σ-1) ≤ ∑' n:ℕ,(n:ℝ)^(-σ) ∧
        ∑' n:ℕ,(n:ℝ)^(-σ) ≤ σ/(σ-1) := by
      have hstep (k:ℕ) (hk : 1 ≤ k) :
          (((k+1:ℕ):ℝ)^(-σ)) ≤
            ((k:ℝ)^(1-σ)-((k+1:ℕ):ℝ)^(1-σ))/(σ-1) ∧
          ((k:ℝ)^(1-σ)-((k+1:ℕ):ℝ)^(1-σ))/(σ-1) ≤ (k:ℝ)^(-σ) := by
        let φ (t:ℝ) : ℝ := -t^(1-σ)/(σ-1)
        have hdφ : ∀ t ∈ Set.Icc (k:ℝ) ((k+1:ℕ):ℝ),HasDerivAt φ (t^(-σ)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (Nat.cast_pos.mpr hk) ht.1
          have h := ((Real.hasDerivAt_rpow_const (p := 1-σ) (Or.inl ht_pos.ne')).neg).div_const
            (σ-1)
          refine h.congr_deriv ?_
          have hsub : 1-σ-1 = -σ := by ring
          rw [hsub]; have : σ-1 ≠ 0 := by linarith
          field_simp; ring
        have hlt : (k:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self k
        obtain ⟨c,hc,hsl⟩ := exists_deriv_eq_slope φ hlt
          (fun t ht ↦ (hdφ t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdφ t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hdiff : ((k+1:ℕ):ℝ)-(k:ℝ) = 1 := by push_cast; ring
        have heq : ((k:ℝ)^(1-σ)-((k+1:ℕ):ℝ)^(1-σ))/(σ-1) = c^(-σ) := by
          have := hsl.symm.trans (hdφ c (Set.Ioo_subset_Icc_self hc)).deriv
          rw [hdiff,div_one] at this
          rw [← this]; dsimp only [φ]; ring
        rw [heq]
        have hk_pos : (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr hk
        have hc_pos : 0 < c := lt_trans hk_pos hc.1
        exact ⟨Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith),
          Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le (by linarith)⟩
      have htele (K:ℕ) :
          ∑ k ∈ Icc 1 K,((k:ℝ)^(1-σ)-((k+1:ℕ):ℝ)^(1-σ))/(σ-1) =
            (1-((K+1:ℕ):ℝ)^(1-σ))/(σ-1) := by
        induction K with
        | zero => simp
        | succ j ih =>
          have hsp : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
            ext k; simp only [mem_Icc,mem_insert]; omega
          rw [hsp,sum_insert (by simp),ih]; ring
      have hsum : Summable (fun n : ℕ ↦ (n:ℝ)^(-σ)) :=
        (Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦
          (Real.rpow_neg (Nat.cast_nonneg n) σ).symm
      have htend0 : Tendsto (fun K : ℕ ↦ ((K+1:ℕ):ℝ)^(1-σ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (show 0 < σ-1 by linarith)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) |>.congr
          fun K ↦ by simp only [Function.comp_apply]; congr 1; ring
      have htend_rhs : Tendsto
          (fun K : ℕ ↦ (1-((K+1:ℕ):ℝ)^(1-σ))/(σ-1))
          atTop (nhds (1/(σ-1))) := by
        simpa only [sub_zero] using (tendsto_const_nhds.sub htend0).div_const (σ-1)
      refine ⟨?_, ?_⟩
      · refine le_of_tendsto htend_rhs (Eventually.of_forall fun K ↦ ?_)
        rw [← htele K]
        calc
          _ ≤ ∑ k ∈ Icc 1 K,(k:ℝ)^(-σ) := sum_le_sum fun k hk ↦ (hstep k (mem_Icc.mp hk).1).2
          _ ≤ ∑' n:ℕ,(n:ℝ)^(-σ) :=
              hsum.sum_le_tsum _ fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
      · have hpart : ∀ N:ℕ, ∑ n ∈ range (N+2),(n:ℝ)^(-σ) ≤
            1+(1-((N+1:ℕ):ℝ)^(1-σ))/(σ-1) := by
          intro N
          have h1 : ∑ n ∈ range (N+2),(n:ℝ)^(-σ) =
              1 + ∑ k ∈ Icc 1 N,((k+1:ℕ):ℝ)^(-σ) := by
            induction N with
            | zero =>
              rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,
                Real.zero_rpow (by linarith),zero_add,Nat.cast_one,Real.one_rpow,
                show Icc 1 0 = ∅ by decide,sum_empty,add_zero]
            | succ j ih =>
              rw [show j+1+2 = (j+2)+1 by omega,sum_range_succ,ih]
              have hsp : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
                ext k; simp only [mem_Icc,mem_insert]; omega
              rw [hsp,sum_insert (by simp)]; ring
          rw [h1,← htele N]
          exact add_le_add_right (sum_le_sum fun k hk ↦ (hstep k (mem_Icc.mp hk).1).1) 1
        have hpart_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N+2),(n:ℝ)^(-σ))
            atTop (nhds (∑' n:ℕ,(n:ℝ)^(-σ))) :=
          (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
        have hle := le_of_tendsto_of_tendsto hpart_lim (tendsto_const_nhds.add htend_rhs)
          (Eventually.of_forall hpart)
        have : 1+1/(σ-1) = σ/(σ-1) := by
          have : σ-1 ≠ 0 := by linarith
          field_simp; ring
        linarith
    have hlogσ : Tendsto Real.log (𝓝[>] (1:ℝ)) (nhds 0) := by
      simpa using (Real.continuousAt_log (one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero'
      (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ by
        have hpos : 0 < 1/(σ-1) := div_pos one_pos (by linarith)
        exact sub_nonneg.mpr (Real.log_le_log hpos (hzeta_bd σ hσ).1))
      (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ by
        have hpos : 0 < 1/(σ-1) := div_pos one_pos (by linarith)
        have hsub : Real.log (σ/(σ-1))-Real.log (1/(σ-1)) = Real.log σ := by
          rw [← Real.log_div (by positivity) hpos.ne']
          have : σ-1 ≠ 0 := by linarith
          congr 1; field_simp
        linarith [Real.log_le_log (lt_of_lt_of_le hpos (hzeta_bd σ hσ).1) (hzeta_bd σ hσ).2])
      hlogσ
  -- Limit 2: ∑_p (-log(1-p^(-σ))-p^(-σ)) → S₂ as σ → 1⁺
  have hlim_s2 : Tendsto
      (fun σ : ℝ ↦ ∑' p : Nat.Primes,(-Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)))
      (𝓝[>] (1:ℝ)) (nhds S₂) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε/2 := half_pos hε
    obtain ⟨F,hF⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_g₂.hasSum (ε/2) hε2)
    have htail : ∑' p : Nat.Primes,(if p ∈ F then 0 else g₂ p) ≤ ε/2 := by
      have h1 : S₂ - ∑ p ∈ F,g₂ p = ∑' p : Nat.Primes,(if p ∈ F then 0 else g₂ p) := by
        have hsF : Summable (fun p : Nat.Primes ↦ if p ∈ F then g₂ p else 0) :=
          Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact hg₂_nn p; exact le_rfl])
            (fun p ↦ by split_ifs <;> [exact le_rfl; exact hg₂_nn p]) hsum_g₂
        have hsFc : Summable (fun p : Nat.Primes ↦ if p ∈ F then 0 else g₂ p) :=
          Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact le_rfl; exact hg₂_nn p])
            (fun p ↦ by split_ifs <;> [exact hg₂_nn p; exact le_rfl]) hsum_g₂
        have hadd : S₂ = (∑' p,if p ∈ F then g₂ p else 0) + ∑' p,if p ∈ F then 0 else g₂ p := by
          rw [← hsF.tsum_add hsFc]; refine tsum_congr fun p ↦ by split_ifs <;> ring
        rw [hadd,tsum_eq_sum (s := F) fun p hp ↦ if_neg hp]
        have : ∑ p ∈ F,(if p ∈ F then g₂ p else 0) = ∑ p ∈ F,g₂ p :=
          sum_congr rfl fun p hp ↦ if_pos hp
        rw [this]; ring
      rw [← h1]
      have hd := hF F Subset.rfl
      rw [Real.dist_eq,abs_lt] at hd
      linarith
    have hfin_cont : Tendsto
        (fun σ : ℝ ↦ ∑ p ∈ F,(-Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)))
        (𝓝[>] (1:ℝ)) (nhds (∑ p ∈ F,g₂ p)) := by
      have h1 : Tendsto
          (fun σ : ℝ ↦ ∑ p ∈ F,(-Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)))
          (nhds 1) (nhds (∑ p ∈ F,g₂ p)) := tendsto_finsetSum F fun p _ ↦ by
        have hp_pos : (0:ℝ) < (p:ℝ) := Nat.cast_pos.mpr p.prop.pos
        have h1p : (1:ℝ)-(p:ℝ)^(-(1:ℝ)) ≠ 0 := by
          rw [Real.rpow_neg_one]
          have : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
          linarith
        have hc : ContinuousAt
            (fun σ : ℝ ↦ -Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)) 1 := by
          have hr : ContinuousAt (fun σ : ℝ ↦ (p:ℝ)^(-σ)) 1 :=
            continuousAt_const.rpow continuousAt_neg (Or.inl hp_pos.ne')
          have hlg : ContinuousAt (fun σ : ℝ ↦ Real.log (1-(p:ℝ)^(-σ))) 1 :=
            ContinuousAt.comp (g := Real.log) (f := fun σ : ℝ ↦ 1-(p:ℝ)^(-σ))
              (Real.continuousAt_log h1p) (continuousAt_const.sub hr)
          exact hlg.neg.sub hr
        simpa only [g₂,Real.rpow_neg_one] using hc.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hfin_cont (ε/2) hε2]
      with σ (hσ : 1 < σ) hfd
    let hσ_fn (p : Nat.Primes) : ℝ := -Real.log (1-(p:ℝ)^(-σ))-(p:ℝ)^(-σ)
    have hle_p (p : Nat.Primes) : 0 ≤ hσ_fn p ∧ hσ_fn p ≤ g₂ p := by
      have h0 : 0 ≤ (p:ℝ)^(-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hle : (p:ℝ)^(-σ) ≤ (p:ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
      have hlt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
      exact ⟨(neg_log_one_sub_sub_bounds h0 (lt_of_le_of_lt hle hlt)).1,
        neg_log_one_sub_sub_mono h0 hle hlt⟩
    have hsum_h : Summable hσ_fn :=
      Summable.of_nonneg_of_le (fun p ↦ (hle_p p).1) (fun p ↦ (hle_p p).2) hsum_g₂
    have hdiff_le : (∑' p,hσ_fn p) ≤ S₂ := hsum_h.tsum_le_tsum (fun p ↦ (hle_p p).2) hsum_g₂
    have hdiff_ge : S₂-(∑' p,hσ_fn p) < ε := by
      have hgeF : ∑ p ∈ F,hσ_fn p ≤ ∑' p,hσ_fn p :=
        hsum_h.sum_le_tsum F fun p _ ↦ (hle_p p).1
      have hS2_le : S₂ ≤ (∑ p ∈ F,g₂ p)+ε/2 := by
        have hd := hF F Subset.rfl; rw [Real.dist_eq,abs_lt] at hd; linarith
      rw [Real.dist_eq,abs_lt] at hfd
      linarith
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  -- Tonelli identity: ∑_p p^(-σ) = (σ-1) * ∫_{2}^{∞} B(t) t^(-σ) dt for σ > 1
  have htonelli (σ:ℝ) (hσ : 1 < σ) :
      ∑' p : Nat.Primes,(p:ℝ)^(-σ) =
        (σ-1) * ∫ t in Set.Ioi (2:ℝ),B t*t^(-σ) := by
    have hσ1_pos : 0 < σ-1 := by linarith
    have hmeas_p (p : Nat.Primes) :
        Measurable (fun t : ℝ ↦
          ENNReal.ofReal ((if (p:ℝ) ≤ t then (1:ℝ)/(p:ℝ) else 0)*t^(-σ))) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · exact Measurable.ite (measurableSet_Ici) measurable_const measurable_const
      · exact measurable_id.pow_const (-σ)
    have hlint := lintegral_tsum (μ := volume.restrict (Set.Ioi (2:ℝ)))
      (fun p : Nat.Primes ↦ (hmeas_p p).aemeasurable)
    have hlhs_p (p : Nat.Primes) :
        ∫⁻ t in Set.Ioi (2:ℝ),
          ENNReal.ofReal ((if (p:ℝ) ≤ t then (1:ℝ)/(p:ℝ) else 0)*t^(-σ)) =
        ENNReal.ofReal ((p:ℝ)^(-σ)/(σ-1)) := by
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0:ℝ) < (p:ℝ) := by linarith
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ t^(-σ)) (Set.Ioi (p:ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hp_pos
      have hval : ∫ t in Set.Ioi (p:ℝ),((1:ℝ)/(p:ℝ))*t^(-σ) =
          (p:ℝ)^(-σ)/(σ-1) := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) hp_pos]
        have h1 : (p:ℝ)^(-σ+1) = (p:ℝ)^(-σ)*(p:ℝ) := by
          rw [Real.rpow_add hp_pos,Real.rpow_one]
        have : -σ+1 ≠ 0 := by linarith
        have : σ-1 ≠ 0 := by linarith
        rw [h1]; field_simp; ring
      have hof := ofReal_integral_eq_lintegral_ofReal
        (hint_rpow.const_mul ((1:ℝ)/(p:ℝ)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans hp_pos ht).le _))
      rw [← hval,hof]
      have hset : ∫⁻ t in Set.Ioi (2:ℝ),
            ENNReal.ofReal ((if (p:ℝ) ≤ t then (1:ℝ)/(p:ℝ) else 0)*t^(-σ)) =
          ∫⁻ t in Set.Ici (p:ℝ),ENNReal.ofReal (((1:ℝ)/(p:ℝ))*t^(-σ)) := by
        rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr_ae ?_
        have hne2 : ∀ᵐ t:ℝ,t ≠ (2:ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hne2] with t ht2
        by_cases h1 : (2:ℝ) < t <;> by_cases h2 : (p:ℝ) ≤ t
        · simp [h1,h2]
        · simp [h1,h2]
        · exfalso; exact ht2 (le_antisymm (not_lt.mp h1) (hp2.trans h2))
        · simp [h1,h2]
      rw [hset,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hpt_sum : ∀ t ∈ Set.Ioi (2:ℝ),
        (∑' p : Nat.Primes,
          ENNReal.ofReal ((if (p:ℝ) ≤ t then (1:ℝ)/(p:ℝ) else 0)*t^(-σ))) =
        ENNReal.ofReal (B t*t^(-σ)) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      let Ft : Finset Nat.Primes :=
        ((Icc 2 ⌊t⌋₊).filter Nat.Prime).attach.map
          ⟨fun x ↦ ⟨x.1,(mem_filter.mp x.2).2⟩,fun a b h ↦
            Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      rw [tsum_eq_sum (s := Ft) fun p hp ↦ by
        have hnot : ¬ (p:ℝ) ≤ t := fun hle ↦ hp (mem_map.mpr
          ⟨⟨p.1,mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.two_le,
            (Nat.le_floor_iff ht_pos.le).mpr hle⟩,p.prop⟩⟩,
           mem_attach _ _,Subtype.ext rfl⟩)
        simp [if_neg hnot]]
      have hsum_eq : ∑ p ∈ Ft,
            ENNReal.ofReal ((if (p:ℝ) ≤ t then (1:ℝ)/(p:ℝ) else 0)*t^(-σ)) =
          ENNReal.ofReal ((∑ p ∈ Ft,(1:ℝ)/(p:ℝ))*t^(-σ)) := by
        rw [sum_mul,ENNReal.ofReal_sum_of_nonneg fun p _ ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)]
        refine sum_congr rfl fun p hp ↦ ?_
        obtain ⟨⟨n,hn⟩,_,hnp⟩ := mem_map.mp hp
        have hpn : (p:ℕ) = n := congrArg Subtype.val hnp.symm
        have hle : (p:ℝ) ≤ t := by
          rw [hpn]; exact (Nat.le_floor_iff ht_pos.le).mp (mem_Icc.mp (mem_filter.mp hn).1).2
        rw [if_pos hle]
      rw [hsum_eq]; congr 2
      simp only [Ft,sum_map]
      exact sum_attach ((Icc 2 ⌊t⌋₊).filter Nat.Prime) (fun n ↦ (1:ℝ)/(n:ℝ))
    have hsum_p : Summable (fun p : Nat.Primes ↦ (p:ℝ)^(-σ)/(σ-1)) :=
      (((Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦
        (Real.rpow_neg (Nat.cast_nonneg n) σ).symm).comp_injective Subtype.val_injective).div_const
        (σ-1)
    have hrhs : ∑' p : Nat.Primes,ENNReal.ofReal ((p:ℝ)^(-σ)/(σ-1)) =
        ENNReal.ofReal ((∑' p : Nat.Primes,(p:ℝ)^(-σ))/(σ-1)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun p ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hσ1_pos.le) hsum_p,
        tsum_div_const]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt_sum] at hlint
    simp_rw [hlhs_p] at hlint
    rw [hrhs] at hlint
    have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B t*t^(-σ))
        (volume.restrict (Set.Ioi (2:ℝ))) := by
      have hBm : Monotone B := fun a b hab ↦ by
        by_cases ha : 0 ≤ a
        · exact sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hab)))
            fun _ _ _ ↦ by positivity
        · push Not at ha
          rw [show B a = 0 by simp [B,Nat.floor_of_nonpos ha.le]]
          exact sum_nonneg fun _ _ ↦ by positivity
      exact hBm.measurable.aestronglyMeasurable.mul
        (measurable_id.pow_const (-σ)).aestronglyMeasurable
    have hB_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (2:ℝ))] fun t : ℝ ↦ B t*t^(-σ) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (sum_nonneg fun _ _ ↦ by positivity)
          (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
    have hB_int : IntegrableOn (fun t : ℝ ↦ B t*t^(-σ)) (Set.Ioi (2:ℝ)) := by
      refine ⟨hB_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hB_nn,hlint]
      exact ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hB_int hB_nn] at hlint
    have heq_real : ∫ t in Set.Ioi (2:ℝ),B t*t^(-σ) =
        (∑' p : Nat.Primes,(p:ℝ)^(-σ))/(σ-1) :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hB_nn)
        (div_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hσ1_pos.le)).mp
        hlint
    rw [heq_real,mul_div_cancel₀ _ hσ1_pos.ne']
  -- Limit 3a: (σ-1) * ∫_{2}^{∞} log(log t) t^(-σ) dt-log(1/(σ-1)) → -γ as σ → 1⁺
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub_loglog (σ:ℝ) (hσ : 1 < σ) :
      IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t)*t^(-σ)) (Set.Ioi (2:ℝ)) ∧
      (σ-1)*(∫ t in Set.Ioi (2:ℝ),Real.log (Real.log t)*t^(-σ)) =
        (∫ u in Set.Ioi ((σ-1)*Real.log 2),Real.log u*Real.exp (-u)) +
          Real.exp (-((σ-1)*Real.log 2))*Real.log (1/(σ-1)) := by
    have hσ1 : 0 < σ-1 := by linarith
    set u₀ : ℝ := (σ-1)*Real.log 2
    have hu₀ : 0 < u₀ := mul_pos hσ1 hlog2_pos
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ (Real.log u+Real.log (1/(σ-1)))*Real.exp (-u)) (Set.Ioi u₀) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ Real.log u*Real.exp (-u)) (Set.Ioi u₀) :=
        integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi hu₀.le)
      have h2 : IntegrableOn (fun u : ℝ ↦ Real.log (1/(σ-1))*Real.exp (-u)) (Set.Ioi u₀) :=
        IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) u₀).const_mul
          (Real.log (1/(σ-1))))
          (fun u _ ↦ by rw [neg_one_mul]) measurableSet_Ioi
      exact IntegrableOn.congr_fun (h1.add h2)
        (fun u _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    let g (y:ℝ) : ℝ := Real.log y*Real.exp (-((σ-1)*y))
    have hfg : ∀ t ∈ Set.Ioi (2:ℝ),
        Real.log (Real.log t)*t^(-σ) = t⁻¹*g (Real.log t) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp only [g]
      rw [Real.rpow_def_of_pos ht_pos,show Real.log t*(-σ) =
        -Real.log t + -((σ-1)*Real.log t) by ring,Real.exp_add,Real.exp_neg,
        Real.exp_log ht_pos]
      ring
    have hint_t :
        IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t)*t^(-σ)) (Set.Ioi (2:ℝ)) := by
      refine (IntegrableOn.congr_fun ?_ (fun t ht ↦ (hfg t ht).symm) measurableSet_Ioi)
      rw [show (fun t : ℝ ↦ t⁻¹*g (Real.log t)) = (fun t : ℝ ↦ t⁻¹ • g (Real.log t)) from rfl,
        integrableOn_comp_log_Ioi g two_pos]
      -- g(y) = h((σ-1)*y) where h(u) = (log u+log(1/(σ-1)))*exp(-u)
      let h (u:ℝ) : ℝ := (Real.log u+Real.log (1/(σ-1)))*Real.exp (-u)
      have hgh : ∀ y ∈ Set.Ioi (Real.log 2),g y = h ((σ-1)*y) := by
        intro y hy
        have hy_pos : 0 < y := lt_trans hlog2_pos hy
        dsimp only [g,h]
        rw [Real.log_mul hσ1.ne' hy_pos.ne',one_div,Real.log_inv]; ring_nf
      refine IntegrableOn.congr_fun ?_ (fun y hy ↦ (hgh y hy).symm) measurableSet_Ioi
      have hmap : IntegrableOn (fun y : ℝ ↦ (σ-1) • h ((σ-1)*y)) (Set.Ioi (Real.log 2)) := by
        have himg : (fun y : ℝ ↦ (σ-1)*y) '' Set.Ioi (Real.log 2) = Set.Ioi u₀ := by
          ext u; simp only [Set.mem_image,Set.mem_Ioi,u₀]
          exact ⟨fun ⟨y,hy,hyu⟩ ↦ hyu ▸ mul_lt_mul_of_pos_left hy hσ1,
            fun hu ↦ ⟨u/(σ-1),(lt_div_iff₀ hσ1).mpr (by linarith),
              mul_div_cancel₀ u hσ1.ne'⟩⟩
        have hder : ∀ y ∈ Set.Ioi (Real.log 2),
            HasDerivWithinAt (fun z : ℝ ↦ (σ-1)*z) (σ-1) (Set.Ioi (Real.log 2)) y :=
          fun y _ ↦ by
            simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (σ-1)).hasDerivWithinAt
        have hinj : Set.InjOn (fun z : ℝ ↦ (σ-1)*z) (Set.Ioi (Real.log 2)) :=
          fun a _ b _ hab ↦ mul_left_cancel₀ hσ1.ne' hab
        rw [← himg,MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioi hder hinj] at hint_u
        simpa only [abs_of_pos hσ1] using hint_u
      exact IntegrableOn.congr_fun (hmap.const_mul (σ-1)⁻¹)
        (fun y _ ↦ by simp only [smul_eq_mul,inv_mul_cancel_left₀ hσ1.ne']) measurableSet_Ioi
    refine ⟨hint_t, ?_⟩
    have hval1 : ∫ t in Set.Ioi (2:ℝ),Real.log (Real.log t)*t^(-σ) =
        ∫ y in Set.Ioi (Real.log 2),g y := by
      rw [setIntegral_congr_fun measurableSet_Ioi hfg]
      exact integral_comp_log_Ioi g two_pos
    let h (u:ℝ) : ℝ := (Real.log u+Real.log (1/(σ-1)))*Real.exp (-u)
    have hval2 : ∫ y in Set.Ioi (Real.log 2),g y = (σ-1)⁻¹ * ∫ u in Set.Ioi u₀,h u := by
      have hgh : ∀ y ∈ Set.Ioi (Real.log 2),g y = h ((σ-1)*y) := by
        intro y hy
        have hy_pos : 0 < y := lt_trans hlog2_pos hy
        dsimp only [g,h]
        rw [Real.log_mul hσ1.ne' hy_pos.ne',one_div,Real.log_inv]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi hgh]
      simpa only [smul_eq_mul,u₀] using integral_comp_mul_left_Ioi h (Real.log 2) hσ1
    rw [hval1,hval2,mul_inv_cancel_left₀ hσ1.ne']
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.log u*Real.exp (-u)) (Set.Ioi u₀) :=
      integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi hu₀.le)
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.log (1/(σ-1))*Real.exp (-u)) (Set.Ioi u₀) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) u₀).const_mul
          (Real.log (1/(σ-1))))
        (fun u _ ↦ by rw [neg_one_mul]) measurableSet_Ioi
    have hsp : ∫ u in Set.Ioi u₀,h u =
        (∫ u in Set.Ioi u₀,Real.log u*Real.exp (-u)) +
          Real.log (1/(σ-1)) * ∫ u in Set.Ioi u₀,Real.exp (-u) := by
      have : ∫ u in Set.Ioi u₀,h u =
          ∫ u in Set.Ioi u₀,
            (Real.log u*Real.exp (-u)+Real.log (1/(σ-1))*Real.exp (-u)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [h]; ring
      rw [this,integral_add h1 h2,integral_const_mul]
    rw [hsp,integral_exp_neg_Ioi,mul_comm (Real.log _)]
  -- Limit 3: ∑_p p^(-σ)-log(1/(σ-1)) → B_M-γ as σ → 1⁺
  have hlim_s1 : Tendsto
      (fun σ : ℝ ↦ (∑' p : Nat.Primes,(p:ℝ)^(-σ))-Real.log (1/(σ-1)))
      (𝓝[>] (1:ℝ)) (nhds (B_M-Real.eulerMascheroniConstant)) := by
    -- (a) ∫_{u₀}^∞ log u exp(-u) du → -γ
    have hla : Tendsto
        (fun σ : ℝ ↦ ∫ u in Set.Ioi ((σ-1)*Real.log 2),Real.log u*Real.exp (-u))
        (𝓝[>] (1:ℝ)) (nhds (-Real.eulerMascheroniConstant)) := by
      rw [← integral_log_mul_exp_neg_Ioi]
      have hdiff_zero : Tendsto
          (fun σ : ℝ ↦ (∫ u in Set.Ioi ((σ-1)*Real.log 2),Real.log u*Real.exp (-u)) -
            ∫ u in Set.Ioi (0:ℝ),Real.log u*Real.exp (-u))
          (𝓝[>] (1:ℝ)) (nhds 0) := by
        have ht_small : ∀ᶠ σ : ℝ in 𝓝[>] (1:ℝ),1 < σ ∧ (σ-1)*Real.log 2 < 1 := by
          refine Filter.Eventually.and self_mem_nhdsWithin ?_
          have hc : Tendsto (fun σ : ℝ ↦ (σ-1)*Real.log 2) (𝓝[>] (1:ℝ)) (nhds 0) := by
            rw [show (0:ℝ) = ((1:ℝ)-1)*Real.log 2 by ring]
            exact (((continuous_id.sub continuous_const).mul
              continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
          exact hc.eventually (gt_mem_nhds zero_lt_one)
        have hdom_t : Tendsto
            (fun σ : ℝ ↦ ((σ-1)*Real.log 2) -
              ((σ-1)*Real.log 2)*Real.log ((σ-1)*Real.log 2))
            (𝓝[>] (1:ℝ)) (nhds 0) := by
          have hu : Tendsto (fun σ : ℝ ↦ (σ-1)*Real.log 2) (𝓝[>] (1:ℝ)) (𝓝[>] (0:ℝ)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by rw [show (0:ℝ) = ((1:ℝ)-1)*Real.log 2 by ring]
                  exact (((continuous_id.sub continuous_const).mul
                    continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds,
               Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦
                mul_pos (by linarith) hlog2_pos⟩
          have hmul : Tendsto (fun u : ℝ ↦ u-u*Real.log u) (𝓝[>] 0) (nhds 0) := by
            have h1 := (Real.continuous_mul_log.continuousAt (x := (0:ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
            simp only [zero_mul] at h1
            have h2 : Tendsto id (𝓝[>] (0:ℝ)) (nhds 0) :=
              continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
            simpa using h2.sub h1
          exact hmul.comp hu
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (ht_small.mono fun σ ⟨hσ,hu1⟩ ↦ ?_) hdom_t
        set u₀ := (σ-1)*Real.log 2
        have hu₀ : 0 < u₀ := mul_pos (by linarith) hlog2_pos
        have hun : Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) u₀ ∪ Set.Ioi u₀ := by
          ext u; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
          exact ⟨fun h ↦ by by_cases h' : u ≤ u₀; exacts [Or.inl ⟨h,h'⟩,Or.inr (by linarith)],
            fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_trans hu₀ h)⟩
        have hdisj : Disjoint (Set.Ioc (0:ℝ) u₀) (Set.Ioi u₀) :=
          Set.disjoint_left.mpr fun u h1 h2 ↦ not_lt.mpr h1.2 h2
        have hsp : ∫ u in Set.Ioi (0:ℝ),Real.log u*Real.exp (-u) =
            (∫ u in Set.Ioc (0:ℝ) u₀,Real.log u*Real.exp (-u)) +
              ∫ u in Set.Ioi u₀,Real.log u*Real.exp (-u) := by
          conv_lhs => rw [hun]
          exact setIntegral_union hdisj measurableSet_Ioi
            (integrableOn_log_mul_exp_neg.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi hu₀.le))
        rw [hsp,show ∀ a b:ℝ,b-(a+b) = -a from fun a b ↦ by ring,norm_neg]
        have hlog_int : IntegrableOn (fun u : ℝ ↦ -Real.log u) (Set.Ioc (0:ℝ) u₀) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀.le).mp
            intervalIntegral.intervalIntegrable_log').neg
        have hbd := norm_integral_le_of_norm_le
          (f := fun u : ℝ ↦ Real.log u*Real.exp (-u)) hlog_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
            have hlu_neg : Real.log u ≤ 0 := Real.log_nonpos hu.1.le (hu.2.trans hu1.le)
            rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos hlu_neg,abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (by linarith)
              (Real.exp_le_one_iff.mpr (by linarith [hu.1])))
        have hlog_val : ∫ u in Set.Ioc (0:ℝ) u₀, -Real.log u = u₀-u₀*Real.log u₀ := by
          rw [integral_neg,← intervalIntegral.integral_of_le hu₀.le,integral_log]
          simp only [zero_mul]; ring
        rwa [hlog_val] at hbd
      simpa only [zero_add,sub_add_cancel] using hdiff_zero.add
        (tendsto_const_nhds (x := ∫ u in Set.Ioi (0:ℝ),Real.log u*Real.exp (-u)))
    -- (b) (exp(-u₀)-1)*log(1/(σ-1)) → 0
    have hlb : Tendsto
        (fun σ : ℝ ↦ (Real.exp (-((σ-1)*Real.log 2))-1)*Real.log (1/(σ-1)))
        (𝓝[>] (1:ℝ)) (nhds 0) := by
      have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (1:ℝ),1 < σ ∧ σ-1 < 1 := by
        refine Filter.Eventually.and self_mem_nhdsWithin ?_
        have : Tendsto (fun σ : ℝ ↦ σ-1) (𝓝[>] (1:ℝ)) (nhds 0) := by
          rw [show (0:ℝ) = 1-1 by ring]
          exact ((continuous_id.sub continuous_const).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        exact this.eventually (gt_mem_nhds zero_lt_one)
      have hdom : Tendsto (fun σ : ℝ ↦ -Real.log 2*((σ-1)*Real.log (σ-1)))
          (𝓝[>] (1:ℝ)) (nhds 0) := by
        have ht : Tendsto (fun σ : ℝ ↦ σ-1) (𝓝[>] (1:ℝ)) (nhds 0) := by
          rw [show (0:ℝ) = 1-1 by ring]
          exact ((continuous_id.sub continuous_const).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        have h1 := Real.continuous_mul_log.continuousAt.tendsto.comp ht
        simpa using h1.const_mul (-Real.log 2)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hsmall.mono fun σ ⟨hσ,hlt1⟩ ↦ ?_) hdom
      have hσ1 : 0 < σ-1 := by linarith
      set u₀ := (σ-1)*Real.log 2
      have hu₀ : 0 < u₀ := mul_pos hσ1 hlog2_pos
      have hlog_pos : 0 < Real.log (1/(σ-1)) :=
        Real.log_pos (one_lt_div hσ1 |>.mpr hlt1)
      have hexp_abs : |Real.exp (-u₀)-1| ≤ u₀ := by
        rw [abs_le]
        exact ⟨by linarith [Real.add_one_le_exp (-u₀)],
          by linarith [Real.exp_le_one_iff.mpr (show -u₀ ≤ 0 by linarith)]⟩
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos hlog_pos]
      calc
        |Real.exp (-u₀)-1| * Real.log (1/(σ-1))
          ≤ u₀*Real.log (1/(σ-1)) := mul_le_mul_of_nonneg_right hexp_abs hlog_pos.le
        _ = -Real.log 2*((σ-1)*Real.log (σ-1)) := by
            dsimp only [u₀]; rw [one_div,Real.log_inv]; ring
    -- (c) (σ-1) * ∫_{2}^∞ B_M t^(-σ) dt = B_M*2^(1-σ) → B_M
    have hlc : Tendsto
        (fun σ : ℝ ↦ (σ-1) * ∫ t in Set.Ioi (2:ℝ),B_M*t^(-σ))
        (𝓝[>] (1:ℝ)) (nhds B_M) := by
      have hc : Tendsto (fun σ : ℝ ↦ B_M*(2:ℝ)^(-σ+1)) (𝓝[>] (1:ℝ)) (nhds B_M) := by
        have h1 : ContinuousAt (fun σ : ℝ ↦ B_M*(2:ℝ)^(-σ+1)) 1 :=
          continuousAt_const.mul
            (continuousAt_const.rpow (continuousAt_neg.add continuousAt_const) (Or.inl two_ne_zero))
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      refine hc.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ ?_)
      dsimp only
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) two_pos]
      have : 1-σ ≠ 0 := by linarith
      rw [show -σ+1 = 1-σ by ring]; field_simp; ring
    -- (d) (σ-1) * ∫_{2}^∞ η(t) t^(-σ) dt → 0
    have hld : Tendsto
        (fun σ : ℝ ↦ (σ-1) * ∫ t in Set.Ioi (2:ℝ),η t*t^(-σ))
        (𝓝[>] (1:ℝ)) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < ε/2 := half_pos hε
      obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hη_lim (ε/2) hε2)
      let T : ℝ := max 3 T₀
      have hT2 : 2 < T := by dsimp only [T]; linarith [le_max_left (3:ℝ) T₀]
      have hT_eps : ∀ t ≥ T, |η t| ≤ ε/2 := fun t ht ↦ by
        have := hT₀ t ((le_max_right 3 T₀).trans ht)
        rw [Real.dist_eq,sub_zero] at this; exact this.le
      -- Uniform bound K on |η(t)| for t ∈ (2,T]
      let K : ℝ := B T + |Real.log (Real.log 2)| + |Real.log (Real.log T)| + |B_M| + 1
      have hK_pos : 0 < K := by
        have hBT : 0 ≤ B T := sum_nonneg fun _ _ ↦ by positivity
        dsimp only [K]; positivity
      have hη_K : ∀ t ∈ Set.Ioc (2:ℝ) T, |η t| ≤ K := by
        intro t ht
        have hBt : 0 ≤ B t ∧ B t ≤ B T :=
          ⟨sum_nonneg fun _ _ ↦ by positivity,
           sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono ht.2)))
            fun _ _ _ ↦ by positivity⟩
        have hll_lo : Real.log (Real.log 2) ≤ Real.log (Real.log t) :=
          Real.log_le_log hlog2_pos (Real.log_le_log two_pos ht.1.le)
        have hll_hi : Real.log (Real.log t) ≤ Real.log (Real.log T) :=
          Real.log_le_log (Real.log_pos (by linarith [ht.1]))
            (Real.log_le_log (by linarith [ht.1]) ht.2)
        have hll_abs : |Real.log (Real.log t)| ≤
            |Real.log (Real.log 2)| + |Real.log (Real.log T)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (Real.log (Real.log 2)),
              abs_nonneg (Real.log (Real.log T))],
            by linarith [le_abs_self (Real.log (Real.log T)),abs_nonneg (Real.log (Real.log 2))]⟩
        dsimp only [η,K]
        have h1 := abs_sub (B t-Real.log (Real.log t)) B_M
        have h2 := abs_sub (B t) (Real.log (Real.log t))
        rw [abs_of_nonneg hBt.1] at h2
        linarith
      have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (1:ℝ),1 < σ ∧ (σ-1)*K*(T-2) < ε/2 := by
        refine Filter.Eventually.and self_mem_nhdsWithin ?_
        have hc : Tendsto (fun σ : ℝ ↦ (σ-1)*K*(T-2)) (𝓝[>] (1:ℝ)) (nhds 0) := by
          rw [show (0:ℝ) = (1-1)*K*(T-2) by ring]
          exact ((((continuous_id.sub continuous_const).mul continuous_const).mul
            continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact hc.eventually (gt_mem_nhds hε2)
      filter_upwards [hsmall] with σ ⟨hσ,hKT⟩
      have hσ1 : 0 < σ-1 := by linarith
      have hdom : IntegrableOn
          (fun t : ℝ ↦ (if t ≤ T then K else ε/2)*t^(-σ)) (Set.Ioi (2:ℝ)) := by
        have hun : Set.Ioi (2:ℝ) = Set.Ioc (2:ℝ) T ∪ Set.Ioi T := by
          ext t; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
          exact ⟨fun h ↦ by by_cases h' : t ≤ T; exacts [Or.inl ⟨h,h'⟩,Or.inr (by linarith)],
            fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_trans hT2 h)⟩
        rw [hun]
        refine IntegrableOn.union ?_ ?_
        · have hr : IntegrableOn (fun t : ℝ ↦ K*t^(-σ)) (Set.Ioc (2:ℝ) T) :=
            ((integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith) two_pos).mono_set
              Set.Ioc_subset_Ioi_self).const_mul K
          exact hr.congr_fun (fun t ht ↦ by dsimp only; rw [if_pos ht.2]) measurableSet_Ioc
        · have hr : IntegrableOn (fun t : ℝ ↦ (ε/2)*t^(-σ)) (Set.Ioi T) :=
            (integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith)
              (show (0:ℝ) < T by linarith)).const_mul (ε/2)
          exact hr.congr_fun
            (fun t ht ↦ by dsimp only; rw [if_neg (not_le.mpr ht)]) measurableSet_Ioi
      have hbd := norm_integral_le_of_norm_le
        (f := fun t : ℝ ↦ η t*t^(-σ)) hdom
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
          rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _)
          split_ifs with hle
          · exact hη_K t ⟨ht,hle⟩
          · exact hT_eps t (by linarith))
      have hval_dom : (σ-1) *
            ∫ t in Set.Ioi (2:ℝ),(if t ≤ T then K else ε/2)*t^(-σ) < ε := by
        have hun : Set.Ioi (2:ℝ) = Set.Ioc (2:ℝ) T ∪ Set.Ioi T := by
          ext t; simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
          exact ⟨fun h ↦ by by_cases h' : t ≤ T; exacts [Or.inl ⟨h,h'⟩,Or.inr (by linarith)],
            fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_trans hT2 h)⟩
        have hdisj : Disjoint (Set.Ioc (2:ℝ) T) (Set.Ioi T) :=
          Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2
        have hsp : ∫ t in Set.Ioi (2:ℝ),(if t ≤ T then K else ε/2)*t^(-σ) =
            (∫ t in Set.Ioc (2:ℝ) T,K*t^(-σ)) +
              ∫ t in Set.Ioi T,(ε/2)*t^(-σ) := by
          conv_lhs => rw [hun]
          rw [setIntegral_union hdisj measurableSet_Ioi
            (hdom.mono_set (by rw [hun]; exact Set.subset_union_left))
            (hdom.mono_set (by rw [hun]; exact Set.subset_union_right))]
          congr 1
          · exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [if_pos ht.2]
          · exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
              rw [if_neg (not_le.mpr ht)]
        have hi1 : ∫ t in Set.Ioc (2:ℝ) T,K*t^(-σ) ≤ K*(T-2) := by
          have hi1_int : IntegrableOn (fun t : ℝ ↦ K*t^(-σ)) (Set.Ioc (2:ℝ) T) :=
            ((integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith) two_pos).mono_set
              Set.Ioc_subset_Ioi_self).const_mul K
          have hi1_c : IntegrableOn (fun _ : ℝ ↦ K) (Set.Ioc (2:ℝ) T) :=
            integrableOn_const (hs := by simp)
          have := setIntegral_mono_on hi1_int hi1_c
            measurableSet_Ioc fun t ht ↦ mul_le_of_le_one_right hK_pos.le
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1])
                (show -σ ≤ 0 by linarith))
          simpa [Real.volume_Ioc,max_eq_left (sub_pos.mpr hT2).le,mul_comm] using this
        have hi2 : (σ-1) * ∫ t in Set.Ioi T,(ε/2)*t^(-σ) ≤ ε/2 := by
          rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < T)]
          have heq : (σ-1)*(ε/2*(-T^(-σ+1)/(-σ+1))) = (ε/2)*T^(1-σ) := by
            have : 1-σ ≠ 0 := by linarith
            rw [show -σ+1 = 1-σ by ring]; field_simp; ring
          rw [heq]
          exact mul_le_of_le_one_right hε2.le
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
        rw [hsp,mul_add]
        have hi1' : (σ-1) * ∫ t in Set.Ioc (2:ℝ) T,K*t^(-σ) ≤ (σ-1)*(K*(T-2)) :=
          mul_le_mul_of_nonneg_left hi1 hσ1.le
        linarith
      rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hσ1]
      rw [Real.norm_eq_abs] at hbd
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd hσ1.le) hval_dom
    have hsum4 := ((hla.add hlb).add hlc).add hld
    have htarget : -Real.eulerMascheroniConstant+0+B_M+0 =
        B_M-Real.eulerMascheroniConstant := by ring
    rw [htarget] at hsum4
    refine hsum4.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ ?_)
    obtain ⟨hint_ll,hval_ll⟩ := hsub_loglog σ hσ
    have hint_bm : IntegrableOn (fun t : ℝ ↦ B_M*t^(-σ)) (Set.Ioi (2:ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul B_M
    have hint_B : IntegrableOn (fun t : ℝ ↦ B t*t^(-σ)) (Set.Ioi (2:ℝ)) := by
      -- Already integrable since B(t) ≤ η(t)+log(log t)+B_M and bounded via Tonelli:
      have hBm : Monotone B := fun a b hab ↦ by
        by_cases ha : 0 ≤ a
        · exact sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hab)))
            fun _ _ _ ↦ by positivity
        · push Not at ha
          rw [show B a = 0 by simp [B,Nat.floor_of_nonpos ha.le]]
          exact sum_nonneg fun _ _ ↦ by positivity
      have hbound : ∃ C:ℝ,0 ≤ C ∧ ∀ t ∈ Set.Ioi (2:ℝ), |η t| ≤ C := by
        obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hη_lim 1 zero_lt_one)
        let T := max 3 T₀
        let C := B T + |Real.log (Real.log 2)| + |Real.log (Real.log T)| + |B_M| + 1
        have hBT_nn : 0 ≤ B T := sum_nonneg fun _ _ ↦ by positivity
        refine ⟨C,by positivity,fun t ht ↦ ?_⟩
        by_cases hle : t ≤ T
        · have hBt : 0 ≤ B t ∧ B t ≤ B T :=
            ⟨sum_nonneg fun _ _ ↦ by positivity,hBm hle⟩
          have h1 : Real.log (Real.log 2) ≤ Real.log (Real.log t) :=
            Real.log_le_log hlog2_pos (Real.log_le_log two_pos ht.le)
          have h2 : Real.log (Real.log t) ≤ Real.log (Real.log T) :=
            Real.log_le_log (Real.log_pos (by linarith [Set.mem_Ioi.mp ht]))
              (Real.log_le_log (by linarith [Set.mem_Ioi.mp ht]) hle)
          dsimp only [η,C]
          have ha1 := abs_sub (B t-Real.log (Real.log t)) B_M
          have ha2 := abs_sub (B t) (Real.log (Real.log t))
          have ha3 : |Real.log (Real.log t)| ≤
              |Real.log (Real.log 2)| + |Real.log (Real.log T)| := by
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (Real.log (Real.log 2)),
                abs_nonneg (Real.log (Real.log T))],
              by linarith [le_abs_self (Real.log (Real.log T)),
                abs_nonneg (Real.log (Real.log 2))]⟩
          rw [abs_of_nonneg hBt.1] at ha2; linarith
        · have hd := hT₀ t ((le_max_right 3 T₀).trans (by linarith))
          rw [Real.dist_eq,sub_zero] at hd
          have : 0 ≤ B T := sum_nonneg fun _ _ ↦ by positivity
          dsimp only [C]
          linarith [abs_nonneg (Real.log (Real.log 2)),abs_nonneg (Real.log (Real.log T)),
            abs_nonneg B_M]
      obtain ⟨C,_,hC⟩ := hbound
      have hint_η : IntegrableOn (fun t : ℝ ↦ η t*t^(-σ)) (Set.Ioi (2:ℝ)) :=
        ((integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith) two_pos).const_mul C).mono'
          (((hBm.measurable.aestronglyMeasurable.sub
            (Real.measurable_log.comp Real.measurable_log).aestronglyMeasurable).sub
            aestronglyMeasurable_const).mul (measurable_id.pow_const (-σ)).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
            have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
            rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
            exact mul_le_mul_of_nonneg_right (hC t ht) (Real.rpow_nonneg ht_pos.le _))
      exact IntegrableOn.congr_fun ((hint_ll.add hint_bm).add hint_η)
        (fun t _ ↦ by simp only [Pi.add_apply,η]; ring) measurableSet_Ioi
    have hint_η : IntegrableOn (fun t : ℝ ↦ η t*t^(-σ)) (Set.Ioi (2:ℝ)) :=
      IntegrableOn.congr_fun (hint_B.sub (hint_ll.add hint_bm))
        (fun t _ ↦ by simp only [Pi.sub_apply,Pi.add_apply,η]; ring) measurableSet_Ioi
    have hB_split : ∫ t in Set.Ioi (2:ℝ),B t*t^(-σ) =
        (∫ t in Set.Ioi (2:ℝ),Real.log (Real.log t)*t^(-σ)) +
        (∫ t in Set.Ioi (2:ℝ),B_M*t^(-σ)) +
        (∫ t in Set.Ioi (2:ℝ),η t*t^(-σ)) := by
      have : ∫ t in Set.Ioi (2:ℝ),B t*t^(-σ) =
          ∫ t in Set.Ioi (2:ℝ),
            (Real.log (Real.log t)*t^(-σ)+B_M*t^(-σ)+η t*t^(-σ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [η]; ring
      have h12 : IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t)*t^(-σ)+B_M*t^(-σ))
          (Set.Ioi (2:ℝ)) := hint_ll.add hint_bm
      rw [this,integral_add h12 hint_η,integral_add hint_ll hint_bm]
    dsimp only
    rw [htonelli σ hσ,hB_split,mul_add,mul_add,hval_ll]; ring
  -- Combine (4.5) and let σ → 1⁺: 0 = (B_M-γ)+S₂ = -C_M-γ
  have hrhs_lim : Tendsto
      (fun σ : ℝ ↦ Real.log (∑' n:ℕ,(n:ℝ)^(-σ))-Real.log (1/(σ-1)))
      (𝓝[>] (1:ℝ)) (nhds (B_M-Real.eulerMascheroniConstant+S₂)) :=
    (hlim_s1.add hlim_s2).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ by
      dsimp only; rw [heuler σ hσ]; ring)
  have hne : (𝓝[>] (1:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq0 : (0:ℝ) = B_M-Real.eulerMascheroniConstant+S₂ :=
    tendsto_nhds_unique hlim_lhs hrhs_lim
  dsimp only [B_M] at heq0; linarith

/- **Theorem 4.3(1) (Explicit Mertens third theorem)** (eq. (4.3)). -/
set_option maxHeartbeats 6500000 in
theorem mertens_third_explicit {X₁ E₂:ℝ} (hX₁ : 64 ≤ X₁) (hE₂ : 0 ≤ E₂)
    (hm2 : ∀ y x:ℝ,X₁ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) -
        Real.log (Real.log x/Real.log y)| ≤ E₂/Real.log y) :
    let E₃ : ℝ := E₂+3*Real.log X₁/(2*(X₁-1))
    (∀ y x:ℝ,X₁ ≤ y → y ≤ x →
      |Real.log ((mertensD x*Real.log x)/(mertensD y*Real.log y))| ≤ E₃/Real.log y) ∧
    (∀ y:ℝ,X₁ ≤ y →
      |Real.log (mertensD y*Real.log y)+Real.eulerMascheroniConstant| ≤ E₃/Real.log y) := by
  intro E₃
  have hlog64 : (4:ℝ) < Real.log 64 := by
    have : Real.log (64:ℝ) = 6*Real.log 2 := by
      rw [show (64:ℝ) = (2:ℝ)^(6:ℕ) by norm_num,Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hlogX₁ : 4 < Real.log X₁ := lt_of_lt_of_le hlog64 (Real.log_le_log (by norm_num) hX₁)
  have hE₃_nn : 0 ≤ E₃ := by
    dsimp only [E₃]; exact add_nonneg hE₂ (div_nonneg (by linarith) (by linarith))
  -- Part A: ratio inequality
  have hratio : ∀ y x:ℝ,X₁ ≤ y → y ≤ x →
      |Real.log ((mertensD x*Real.log x)/(mertensD y*Real.log y))| ≤ E₃/Real.log y := by
    intro y x hy hyx
    have hy_pos : 0 < y := by linarith
    have hx_pos : 0 < x := by linarith
    have hlogy : 4 < Real.log y := lt_of_lt_of_le hlogX₁ (Real.log_le_log (by linarith) hy)
    have hlogx : 4 < Real.log x := lt_of_lt_of_le hlogy (Real.log_le_log hy_pos hyx)
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · rw [div_self (mul_pos (mertensD_pos y) (by linarith)).ne',Real.log_one,abs_zero]
      exact div_nonneg hE₃_nn (by linarith)
    · -- Express -log(D(x)/D(y)) = ∑_{y ≤ p < x} (-log(1-1/p))
      set Pxy : Finset ℕ := (Ico ⌈y⌉₊ ⌈x⌉₊).filter Nat.Prime
      have hlogD : -Real.log (mertensD x/mertensD y) =
          ∑ p ∈ Pxy,(1:ℝ)/(p:ℝ) +
            ∑ p ∈ Pxy,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹) := by
        have hsub : (range ⌈y⌉₊).filter Nat.Prime ⊆ (range ⌈x⌉₊).filter Nat.Prime :=
          filter_subset_filter _ (range_mono (Nat.ceil_mono hyx))
        have hsdiff : ((range ⌈x⌉₊).filter Nat.Prime) \ ((range ⌈y⌉₊).filter Nat.Prime) = Pxy := by
          ext p; simp only [Pxy,Finset.mem_sdiff,mem_filter,mem_range,mem_Ico]
          exact ⟨fun ⟨⟨h1,hp⟩,h2⟩ ↦ ⟨⟨by by_contra! h; exact h2 ⟨h,hp⟩,h1⟩,hp⟩,
            fun ⟨⟨h1,h2⟩,hp⟩ ↦ ⟨⟨h2,hp⟩,fun ⟨h3,_⟩ ↦ by omega⟩⟩
        have hDx : mertensD x = mertensD y * ∏ p ∈ Pxy,(1-(1:ℝ)/(p:ℝ)) := by
          unfold mertensD
          rw [← prod_sdiff hsub,hsdiff,mul_comm]
        have hfac_pos : ∀ p ∈ Pxy,0 < 1-(1:ℝ)/(p:ℝ) := fun p hp ↦ by
          have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
          have : (1:ℝ)/(p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        rw [hDx,mul_div_cancel_left₀ _ (mertensD_pos y).ne',
          Real.log_prod fun p hp ↦ (hfac_pos p hp).ne',← sum_neg_distrib,← sum_add_distrib]
        exact sum_congr rfl fun p _ ↦ by simp [one_div]
      -- Endpoint shift |∑_{y ≤ p < x} 1/p - ∑_{y < p ≤ x} 1/p| ≤ 1/(y-1)
      have hshift : |(∑ p ∈ Pxy,(1:ℝ)/(p:ℝ)) -
          (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ))| ≤ 1/(y-1) := by
        set Qxy : Finset ℕ := (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime
        have hdiff1 : Pxy \ Qxy ⊆ {⌈y⌉₊} := by
          intro p hp
          obtain ⟨hpP,hpQ⟩ := mem_sdiff.mp hp
          obtain ⟨hpI,hpr⟩ := mem_filter.mp hpP
          obtain ⟨hp1,hp2⟩ := mem_Ico.mp hpI
          have hle_y : p ≤ ⌊y⌋₊ := by
            by_contra! hgt
            have hpx : p ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx_pos.le).mpr (Nat.lt_ceil.mp hp2).le
            exact hpQ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,hpx⟩,hpr⟩)
          have hge_y : y ≤ (p:ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hp1)
          have hle_y' : (p:ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp hle_y
          have : ⌈y⌉₊ ≤ p := Nat.ceil_le.mpr hge_y
          have : p = ⌈y⌉₊ := by
            have hcy : ⌈y⌉₊ = p := by rw [← le_antisymm hle_y' hge_y,Nat.ceil_natCast]
            exact hcy.symm
          exact mem_singleton.mpr this
        have hdiff2 : Qxy \ Pxy ⊆ {⌊x⌋₊} := by
          intro p hp
          obtain ⟨hpQ,hpP⟩ := mem_sdiff.mp hp
          obtain ⟨hpI,hpr⟩ := mem_filter.mp hpQ
          obtain ⟨hp1,hp2⟩ := mem_Ioc.mp hpI
          have hge_x : ⌈x⌉₊ ≤ p := by
            by_contra! hlt_c
            have hpy : ⌈y⌉₊ ≤ p := Nat.ceil_le.mpr (Nat.lt_of_floor_lt hp1).le
            exact hpP (mem_filter.mpr ⟨mem_Ico.mpr ⟨hpy,hlt_c⟩,hpr⟩)
          have hge_x' : x ≤ (p:ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hge_x)
          have hle_x' : (p:ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hp2
          have : ⌊x⌋₊ = p := by rw [← le_antisymm hle_x' hge_x',Nat.floor_natCast]
          exact mem_singleton.mpr this.symm
        have h1 : 0 ≤ ∑ p ∈ Pxy \ Qxy,(1:ℝ)/(p:ℝ) ∧
            ∑ p ∈ Pxy \ Qxy,(1:ℝ)/(p:ℝ) ≤ 1/(y-1) :=
          ⟨sum_nonneg fun _ _ ↦ by positivity,
           (sum_le_sum_of_subset_of_nonneg hdiff1 fun _ _ _ ↦ by positivity).trans
            (by rw [sum_singleton]
                exact one_div_le_one_div_of_le (by linarith)
                  (by linarith [Nat.le_ceil y]))⟩
        have h2 : 0 ≤ ∑ p ∈ Qxy \ Pxy,(1:ℝ)/(p:ℝ) ∧
            ∑ p ∈ Qxy \ Pxy,(1:ℝ)/(p:ℝ) ≤ 1/(y-1) :=
          ⟨sum_nonneg fun _ _ ↦ by positivity,
           (sum_le_sum_of_subset_of_nonneg hdiff2 fun _ _ _ ↦ by positivity).trans
            (by rw [sum_singleton]
                exact one_div_le_one_div_of_le (by linarith)
                  (by linarith [Nat.lt_floor_add_one x]))⟩
        have hsd : (∑ p ∈ Pxy,(1:ℝ)/(p:ℝ))-(∑ p ∈ Qxy,(1:ℝ)/(p:ℝ)) =
            (∑ p ∈ Pxy \ Qxy,(1:ℝ)/(p:ℝ))-(∑ p ∈ Qxy \ Pxy,(1:ℝ)/(p:ℝ)) := by
          have hP : ∑ p ∈ Pxy,(1:ℝ)/(p:ℝ) =
              (∑ p ∈ Pxy \ Qxy,(1:ℝ)/(p:ℝ)) + ∑ p ∈ Pxy ∩ Qxy,(1:ℝ)/(p:ℝ) := by
            rw [← sum_union (Finset.disjoint_sdiff_inter Pxy Qxy),sdiff_union_inter]
          have hQ : ∑ p ∈ Qxy,(1:ℝ)/(p:ℝ) =
              (∑ p ∈ Qxy \ Pxy,(1:ℝ)/(p:ℝ)) + ∑ p ∈ Qxy ∩ Pxy,(1:ℝ)/(p:ℝ) := by
            rw [← sum_union (Finset.disjoint_sdiff_inter Qxy Pxy),sdiff_union_inter]
          rw [hP,hQ,inter_comm]; ring
        rw [hsd,abs_le]; constructor <;> linarith
      -- Tail ∑_{y ≤ p < x} (-log(1-1/p)-1/p) ≤ 1/(2 (y-1))
      have hsq_tail : 0 ≤ ∑ p ∈ Pxy,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹) ∧
          ∑ p ∈ Pxy,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹) ≤ 1/(2*(y-1)) := by
        refine ⟨sum_nonneg fun p hp ↦
          (neg_log_one_sub_sub_bounds (by positivity)
            (inv_lt_one_of_one_lt₀ (by exact_mod_cast (mem_filter.mp hp).2.one_lt))).1, ?_⟩
        set M₀ : ℕ := ⌈y⌉₊
        have hM₀ : 2 ≤ M₀ := by
          have : (2:ℝ) ≤ (M₀:ℝ) := (by linarith : (2:ℝ) ≤ y).trans (Nat.le_ceil y)
          exact_mod_cast this
        have htele : ∀ K:ℕ,
            ∑ n ∈ Ico M₀ (M₀+K),(1:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) ≤
              1/(2*((M₀:ℝ)-1)) := by
          intro K
          have heq : ∑ n ∈ Ico M₀ (M₀+K),(1:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) =
              (1/2:ℝ) * ∑ n ∈ Ico M₀ (M₀+K),((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) := by
            rw [mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
            have hn2 : (2:ℝ) ≤ (n:ℝ) := by
              exact_mod_cast hM₀.trans (mem_Ico.mp hn).1
            have : (0:ℝ) < (n:ℝ)-1 := by linarith
            field_simp; ring
          have ht : ∑ n ∈ Ico M₀ (M₀+K),((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) =
              1/((M₀:ℝ)-1)-1/(((M₀+K:ℕ):ℝ)-1) := by
            clear heq
            induction K with
            | zero => simp
            | succ j ih =>
              rw [Nat.add_succ,sum_Ico_succ_top (by omega),ih]
              simp only [Nat.cast_succ,Nat.cast_add,add_sub_cancel_right]; ring
          rw [heq,ht]
          have : (0:ℝ) ≤ 1/(((M₀+K:ℕ):ℝ)-1) :=
            div_nonneg zero_le_one (by
              have : (2:ℝ) ≤ ((M₀+K:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ M₀+K by omega)
              linarith)
          have hM₀1 : (0:ℝ) < (M₀:ℝ)-1 := by
            have : (2:ℝ) ≤ (M₀:ℝ) := by exact_mod_cast hM₀
            linarith
          have : (1/2:ℝ)*(1/((M₀:ℝ)-1)) = 1/(2*((M₀:ℝ)-1)) := by
            rw [one_div_mul_one_div]
          linarith
        calc
          ∑ p ∈ Pxy,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹)
            ≤ ∑ p ∈ Pxy,(1:ℝ)/(2*(p:ℝ)*((p:ℝ)-1)) := by
              refine sum_le_sum fun p hp ↦ ?_
              have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
              have hb := (neg_log_one_sub_sub_bounds (u := (p:ℝ)⁻¹) (by positivity)
                (inv_lt_one_of_one_lt₀ (by linarith))).2
              have heq : ((p:ℝ)⁻¹)^2/(2*(1-(p:ℝ)⁻¹)) =
                  1/(2*(p:ℝ)*((p:ℝ)-1)) := by
                have : (p:ℝ)-1 ≠ 0 := by linarith
                have : 1-(p:ℝ)⁻¹ ≠ 0 := by
                  have : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                  linarith
                field_simp
              rwa [heq] at hb
          _ ≤ ∑ n ∈ Ico M₀ ⌈x⌉₊,(1:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ ↦ by
                have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hM₀.trans (mem_Ico.mp hn).1
                exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
          _ ≤ 1/(2*((M₀:ℝ)-1)) := by
              obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le (Nat.ceil_mono hyx)
              rw [hK]; exact htele K
          _ ≤ 1/(2*(y-1)) :=
              one_div_le_one_div_of_le (by linarith) (by linarith [Nat.le_ceil y])
      -- Monotonicity 3/(2 (y-1)) ≤ (3 log X₁/(2 (X₁-1)))/log y
      have hrem_mono : 3/(2*(y-1)) ≤ (3*Real.log X₁/(2*(X₁-1)))/Real.log y := by
        suffices Real.log y/(y-1) ≤ Real.log X₁/(X₁-1) by
          rw [le_div_iff₀ (by linarith)]
          have h1 : 3/(2*(y-1))*Real.log y = (3/2:ℝ)*(Real.log y/(y-1)) := by
            have : y-1 ≠ 0 := by linarith
            field_simp
          have h2 : 3*Real.log X₁/(2*(X₁-1)) =
              (3/2:ℝ)*(Real.log X₁/(X₁-1)) := by
            have : X₁-1 ≠ 0 := by linarith
            field_simp
          linarith
        rcases eq_or_lt_of_le hy with rfl | hlt_y
        · exact le_rfl
        · let g (t:ℝ) : ℝ := Real.log t/(t-1)
          have hdg : ∀ t ∈ Set.Icc X₁ y,
              HasDerivAt g (((t-1)/t-Real.log t)/(t-1)^2) t := by
            intro t ht
            have ht_pos : 0 < t := by linarith [ht.1]
            have ht1 : 0 < t-1 := by linarith [ht.1]
            refine ((Real.hasDerivAt_log ht_pos.ne').div
              ((hasDerivAt_id' t).sub_const 1) ht1.ne').congr_deriv ?_
            have : t ≠ 0 := ht_pos.ne'; have : t-1 ≠ 0 := ht1.ne'; field_simp
          obtain ⟨c,hc,hsl⟩ := exists_deriv_eq_slope g hlt_y
            (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦
              (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
          have hc_pos : 0 < c := by linarith [hc.1]
          have hc_log : 4 < Real.log c := lt_trans hlogX₁ (Real.log_lt_log (by linarith) hc.1)
          have h1 : (c-1)/c ≤ 1 := by rw [div_le_one hc_pos]; linarith
          have hd_neg : (g y-g X₁)/(y-X₁) ≤ 0 := by
            rw [hsl.symm.trans (hdg c (Set.Ioo_subset_Icc_self hc)).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
          have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt_y).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt_y).ne'] at this
          dsimp only [g] at this; linarith
      have halg : Real.log ((mertensD x*Real.log x)/(mertensD y*Real.log y)) =
          -((∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ)) -
              Real.log (Real.log x/Real.log y)) -
            ((∑ p ∈ Pxy,(1:ℝ)/(p:ℝ)) -
              (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,(1:ℝ)/(p:ℝ))) -
            (∑ p ∈ Pxy,(-Real.log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹)) := by
        have : (mertensD x*Real.log x)/(mertensD y*Real.log y) =
            (mertensD x/mertensD y)*(Real.log x/Real.log y) := by ring
        rw [this,Real.log_mul (div_pos (mertensD_pos x) (mertensD_pos y)).ne'
          (div_pos (by linarith) (by linarith)).ne']
        linarith [hlogD]
      have hm2_yx := hm2 y x hy hyx
      have h32 : 1/(y-1)+1/(2*(y-1)) = 3/(2*(y-1)) := by field_simp; ring
      have hE3_div : E₂/Real.log y+(3*Real.log X₁/(2*(X₁-1)))/Real.log y =
          E₃/Real.log y := by dsimp only [E₃]; ring
      rw [halg,abs_le]
      rw [abs_le] at hm2_yx hshift
      constructor <;> linarith [hsq_tail.1,hsq_tail.2]
  -- Part B: Cauchy completeness → C_M,then C_M = -γ
  refine ⟨hratio, ?_⟩
  let f (y:ℝ) : ℝ := Real.log (mertensD y*Real.log y)
  have hf_diff : ∀ y x:ℝ,X₁ ≤ y → y ≤ x → |f x-f y| ≤ E₃/Real.log y := by
    intro y x hy hyx
    have hy_pos : 0 < y := by linarith
    have hlogy : 0 < Real.log y := lt_trans (by norm_num : (0:ℝ) < 4)
      (lt_of_lt_of_le hlogX₁ (Real.log_le_log (by linarith) hy))
    have hlogx : 0 < Real.log x := lt_of_lt_of_le hlogy (Real.log_le_log hy_pos hyx)
    simpa only [f,Real.log_div (mul_pos (mertensD_pos x) hlogx).ne'
      (mul_pos (mertensD_pos y) hlogy).ne'] using hratio y x hy hyx
  have hcauchy : CauchySeq (fun n : ℕ ↦ f (X₁+(n:ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨Y,hY⟩ := eventually_atTop.mp
      ((tendsto_const_nhds (x := E₃).div_atTop Real.tendsto_log_atTop).eventually
        (gt_mem_nhds (half_pos hε)))
    let N : ℕ := ⌈max 0 (Y-X₁)⌉₊
    refine ⟨N,fun m hm n hn ↦ ?_⟩
    have hYN : Y ≤ X₁+(N:ℝ) := by
      have : Y-X₁ ≤ (N:ℝ) := (le_max_right 0 (Y-X₁)).trans (Nat.le_ceil _)
      linarith
    have hbd1 : |f (X₁+(m:ℝ))-f (X₁+(N:ℝ))| ≤ E₃/Real.log (X₁+(N:ℝ)) :=
      hf_diff _ _ (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (by linarith [show (N:ℝ) ≤ (m:ℝ) by exact_mod_cast hm])
    have hbd2 : |f (X₁+(n:ℝ))-f (X₁+(N:ℝ))| ≤ E₃/Real.log (X₁+(N:ℝ)) :=
      hf_diff _ _ (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (by linarith [show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn])
    have hlt : E₃/Real.log (X₁+(N:ℝ)) < ε/2 := hY _ hYN
    rw [Real.dist_eq]
    have htri := abs_sub (f (X₁+(m:ℝ))-f (X₁+(N:ℝ)))
      (f (X₁+(n:ℝ))-f (X₁+(N:ℝ)))
    rw [show f (X₁+(m:ℝ))-f (X₁+(N:ℝ))-(f (X₁+(n:ℝ))-f (X₁+(N:ℝ))) =
      f (X₁+(m:ℝ))-f (X₁+(n:ℝ)) by ring] at htri
    linarith
  obtain ⟨C_M,hCM_seq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_CM : ∀ y:ℝ,X₁ ≤ y → |f y-C_M| ≤ E₃/Real.log y := by
    intro y hy
    have hlim_abs : Tendsto (fun n : ℕ ↦ |f (X₁+(n:ℝ))-f y|) atTop (nhds |C_M-f y|) :=
      (hCM_seq.sub tendsto_const_nhds).abs
    have hle : |C_M-f y| ≤ E₃/Real.log y := by
      refine le_of_tendsto hlim_abs ?_
      filter_upwards [eventually_ge_atTop ⌈y-X₁⌉₊] with n hn
      have hyn : y ≤ X₁+(n:ℝ) := by
        have : y-X₁ ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        linarith
      exact hf_diff y (X₁+(n:ℝ)) hy hyn
    rwa [abs_sub_comm] at hle
  have hf_lim : Tendsto f atTop (nhds C_M) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨Y,hY⟩ := eventually_atTop.mp
      ((tendsto_const_nhds (x := E₃).div_atTop Real.tendsto_log_atTop).eventually
        (gt_mem_nhds hε))
    refine ⟨max X₁ Y,fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hf_CM y ((le_max_left X₁ Y).trans hy))
      (hY y ((le_max_right X₁ Y).trans hy))
  have hCM_eq : C_M = -Real.eulerMascheroniConstant := mertens_constant_eq_neg_gamma hf_lim
  intro y hy
  have h := hf_CM y hy
  rw [hCM_eq,sub_neg_eq_add] at h
  exact h
end H2Proof
end

section

noncomputable section
namespace H2Proof
open Real Finset

def Center (X E:ℝ) : Prop := ∃ c:ℝ, ∀ x:ℝ,X ≤ x → |vonMangoldtL x-log x-c| ≤ E

lemma centered {X a b E:ℝ} {r:ℕ} (hr : 2 ≤ r) (hX : 49 ≤ X) (hab : a < b)
    (h : ∀ y:ℝ,X/(r:ℝ) ≤ y → a*y ≤ psiFn y ∧ psiFn y ≤ b*y)
    (he : b/(2*(r:ℝ))+(b-a)/2*(log r + ∑ m ∈ Icc 2 r,(1:ℝ)/m) +
      (log X/2+1)/X ≤ E) : Center X E := by
  have ha := mertens_first_explicit hr hX hab h
  exact ⟨_,fun x hx => (ha x hx).trans he⟩

lemma sum_sixteen : (∑ m ∈ Icc (2:ℕ) 16,(1:ℝ)/m) ≤ 2.381 := by
  rw [show Icc 2 16 = ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16} : Finset ℕ) by decide]
  norm_num

def FinePsi := ∀ x:ℝ,1 ≤ x →
    0.9897768*x-1103*(1+log x) ≤ Chebyshev.psi x ∧
    Chebyshev.psi x ≤ 1.0105628*x+1103*(1+log x)

lemma high_center (h : FinePsi) : Center (exp 20) 0.0892 := by
  refine centered (r:=16) (a:=0.989) (b:=1.01134) (by decide) (by linarith [exp_20_low])
    (by norm_num) ?_ ?_
  · intro y hy
    norm_num only [Nat.cast_ofNat] at hy
    have hy0 : 30000000 ≤ y := by linarith [exp_20_low]
    have hy' : 0 < y := by linarith
    have he := log_le_sub_one_of_pos (div_pos hy' (exp_pos 20))
    rw [log_div hy'.ne' (exp_pos _).ne',log_exp] at he
    have hu := div_le_div_of_nonneg_left hy'.le (by norm_num) exp_20_low
    rw [psi_eq]
    obtain ⟨h1,h2⟩ := h y (by linarith)
    constructor <;> linarith
  · have hl : log 16 ≤ 2.773 := by
      rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_two_lt_d9]
    rw [log_exp]
    norm_num only [Nat.cast_ofNat]
    linarith [sum_sixteen,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20/2+1)
      (by norm_num) exp_20_low]

lemma log131 : log 131072 = 17*log 2 := by
  rw [show (131072:ℝ)=2^17 by norm_num,log_pow]
  norm_num

lemma low_center
    (h : ∀ y:ℝ,131072/3 ≤ y → 0.920*y ≤ psiFn y ∧ psiFn y ≤ 1.109*y) :
    Center 131072 0.3676 := by
  refine centered (r:=3) (a:=0.920) (b:=1.109) (by decide) (by norm_num)
    (by norm_num) (by simpa only [Nat.cast_ofNat] using h) ?_
  have hl : log 3 ≤ 1.1 := by
    rw [log_le_iff_le_exp (by norm_num)]
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.1) 7)
    norm_num [sum_range_succ,Nat.factorial]
  rw [show Icc 2 3 = ({2,3} : Finset ℕ) by decide,log131]
  norm_num
  linarith [log_two_lt_d9]

lemma product_log {X E c:ℝ} (hx : 64 ≤ X) (he : 0 ≤ E) (hc : 0 ≤ c)
    (h : Center X E)
    (hk : 2*E+log X / √X+3*log X/(2*(X-1)) ≤ c*log X)
    (y:ℝ) (hy : X ≤ y) :
    |log (mertensD y*log y)+eulerMascheroniConstant| ≤ c := by
  obtain ⟨a,h⟩ := h
  have h1 := mertens_second_explicit hx h
  have hp := log_pos (by linarith : 1 < X)
  have h2 := (mertens_third_explicit hx (E₂:=2*E+log X / √X)
    (by positivity) h1).2 y hy
  refine h2.trans ((div_le_iff₀ (log_pos (by linarith))).mpr ?_)
  exact hk.trans (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hy) hc)

lemma high_log (h : FinePsi) (y:ℝ) (hy : exp 20 ≤ y) :
    |log (mertensD y*log y)+eulerMascheroniConstant| ≤ 0.009 := by
  refine product_log (by linarith [exp_20_low]) (by norm_num) (by norm_num) (high_center h) ?_ y hy
  rw [log_exp]
  have he : (21900:ℝ) ≤ √(exp 20) := by
    rw [le_sqrt (by norm_num) (exp_pos _).le]
    rw [show (20:ℝ) = 10+10 by norm_num,exp_add]
    nlinarith [exp_10_low]
  have he' : (479999999:ℝ) ≤ exp 20-1 := by linarith [exp_20_low]
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20) (by norm_num) he,
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3*20) (by norm_num : (0:ℝ) < 2*479999999)
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))]

lemma low_log (h : Center 131072 0.3676) (y:ℝ) (hy : 131072 ≤ y) :
    |log (mertensD y*log y)+eulerMascheroniConstant| ≤ 0.0654 := by
  refine product_log (by norm_num) (by norm_num) (by norm_num) h ?_ y hy
  have he : (362:ℝ) ≤ √131072 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hl : log 131072 ≤ 12 := by linarith [log131,log_two_lt_d9]
  have hl' : 11.78 ≤ log 131072 := by linarith [log131,log_two_gt_d9]
  have hu := (div_le_div_of_nonneg_right hl (sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he)
  linarith

lemma unlog {x l u c:ℝ} (hx : 0 < x)
    (h : |log x+eulerMascheroniConstant| ≤ c)
    (hl : l*2.7182818286 ≤ exp (1-(0.57775+c)))
    (hu : 1 ≤ u*exp (0.5767-c)) (hl0 : 0 ≤ l) :
    l ≤ x ∧ x ≤ u := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have hl' : 1-(0.57775+c) ≤ log x+1 := by linarith [gamma_bracket.2]
  have hu' : log x+(0.5767-c) ≤ 0 := by linarith [gamma_bracket.1]
  have hl'' := hl.trans (exp_le_exp.mpr hl')
  have hu'' := exp_le_exp.mpr hu'
  rw [exp_add,exp_log hx] at hl''
  rw [exp_add,exp_log hx,exp_zero] at hu''
  exact ⟨le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left exp_one_lt_d9.le hl0).trans hl'')
    (exp_pos _),le_of_mul_le_mul_right (hu''.trans hu) (exp_pos _)⟩

lemma high_product (h : FinePsi) (y:ℝ) (hy : exp 20 ≤ y) :
    0.556 ≤ mertensD y*log y ∧ mertensD y*log y ≤ 70887/125000 := by
  refine unlog (mul_pos (mertensD_pos _) (log_pos (by linarith [exp_20_low])))
    (high_log h y hy) ?_ ?_ (by norm_num)
  · apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by norm_num) 8) (by norm_num))
    norm_num [sum_range_succ,Nat.factorial]

lemma low_product (h : Center 131072 0.3676) (y:ℝ) (hy : 131072 ≤ y) :
    0.525 ≤ mertensD y*log y ∧ mertensD y*log y ≤ 0.60 := by
  refine unlog (mul_pos (mertensD_pos _) (log_pos (by linarith)))
    (low_log h y hy) ?_ ?_ (by norm_num)
  · apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by norm_num) 8) (by norm_num))
    norm_num [sum_range_succ,Nat.factorial]

lemma strict_den (n:ℕ) : mertensD ((n:ℝ)+1) = den n := by
  rw [mertensD,den,← Nat.cast_add_one,Nat.ceil_natCast]
  apply prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_range,mem_Icc]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨⟨hp.pos,by omega⟩,hp⟩
  · rintro ⟨⟨_,h⟩,hp⟩
    exact ⟨by omega,hp⟩

lemma den_vs_mertens {y:ℝ} (hy : 1 < y) :
    mertensD ((↑⌊y⌋₊:ℝ)+1)*log ((↑⌊y⌋₊:ℝ)+1)-1/y ≤ log y*den ⌊y⌋₊ ∧
    log y*den ⌊y⌋₊ ≤ mertensD y*log y := by
  have hy' : 0 < y := by linarith
  rw [strict_den]
  constructor
  · have he := log_le_sub_one_of_pos (by positivity : 0 < ((↑⌊y⌋₊:ℝ)+1)/y)
    rw [log_div (by positivity) hy'.ne',add_div] at he
    have hb := div_le_one_of_le₀ (Nat.floor_le hy'.le) hy'.le
    have hc := mul_le_of_le_one_left (by positivity : 0 ≤ 1/y) (den_le ⌊y⌋₊)
    linarith [mul_le_mul_of_nonneg_right (show log ((↑⌊y⌋₊:ℝ)+1)-log y ≤ 1/y by linarith)
      (den_pos ⌊y⌋₊).le]
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (log_nonneg hy.le)
    rw [den,mertensD]
    apply prod_le_prod_of_subset_of_le_one
    · intro p hp
      obtain ⟨hl,hpr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp hl)).le⟩,hpr⟩
    · intro p hp
      have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp'.le)
    · intro p _ _
      exact sub_le_self _ (by positivity)

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset

lemma medium_center : Center 131072 0.3676 := by
  apply low_center
  intro y hy
  have hy0 : 0 < y := by linarith
  have hl := log_le_sub_one_of_pos (by positivity : 0 < y/131072)
  rw [log_div hy0.ne' (by norm_num),log131] at hl
  have hu := global_cheb.1 (y/6) (by positivity)
  obtain ⟨h1,h2⟩ := psi_step (y:=y) (by linarith)
  rw [psi_eq]
  constructor <;> linarith [log_two_lt_d9]

lemma pre_all (n:ℕ) (hn : 5 ≤ n) : log ((n:ℝ)+1)*den n ≤ 0.60 := by
  rcases lt_or_ge n 131072 with h|h
  · exact (band_bound _ hn h).1
  · have hy : (131072:ℝ) ≤ n := by exact_mod_cast h
    rw [mul_comm,← strict_den]
    exact (low_product medium_center _ (by linarith)).2

theorem products : ProductBounds := by
  refine ⟨(band_bound 10000 (by decide) (by decide)).2.2 rfl,?_,?_,?_⟩
  · intro n hn hp
    rw [Nat.cast_add_one]
    exact (pre_all n hn).trans (by norm_num)
  · intro x hx
    have hn : 10000 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    constructor
    · rcases lt_or_ge ⌊x⌋₊ 131072 with h|h
      · have h1 := (band_bound _ (by omega) h).2.1 hn
        exact h1.trans (mul_le_mul_of_nonneg_right
          (log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by linarith))) (den_pos _).le)
      · have h2 : (131072:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
        have h3 := (low_product medium_center (↑⌊x⌋₊+1) (by linarith)).1
        have h4 := (den_vs_mertens (y:=x) (by linarith)).1
        linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) hx]
    · exact (mul_le_mul_of_nonneg_right
        (log_le_log (by linarith) (Nat.lt_floor_add_one x).le) (den_pos _).le).trans
          (pre_all _ (by omega))
  · intro t ht
    have h1 := exp_le_exp.mpr ht
    have h2 := exp_20_low.trans h1
    have h3 := (high_product (fun x hx => DE.both_psi hx) ((↑⌊exp t⌋₊:ℝ)+1)
      (h1.trans (Nat.lt_floor_add_one _).le)).1
    have h4 := (high_product (fun x hx => DE.both_psi hx) _ h1).2
    obtain ⟨hl,hu⟩ := den_vs_mertens (y:=exp t) (by linarith)
    rw [log_exp] at hl hu h4
    refine ⟨?_,hu.trans h4⟩
    unfold rho
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) h2]

theorem from_local (h : LocalEstimate) :
    OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H2 :=
  of_estimates products h

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset Chebyshev

def K (w : ℕ → ℝ) (a b:ℝ) := weighted w (exp a) (exp b)

lemma K_join (w : ℕ → ℝ) {a b c:ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    K w a c = K w a b+K w b c := by
  have h : Ioc ⌊exp a⌋₊ ⌊exp c⌋₊ =
      Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ ∪ Ioc ⌊exp b⌋₊ ⌊exp c⌋₊ := by
    have h1 := Nat.floor_mono (exp_le_exp.mpr hab)
    have h2 := Nat.floor_mono (exp_le_exp.mpr hbc)
    ext i
    simp only [mem_union,mem_Ioc]
    omega
  rw [K,K,K,weighted,weighted,weighted,h,sum_union (by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (mem_Ioc.mp h2).1.not_ge (mem_Ioc.mp h1).2)]

lemma K_L {a b:ℝ} (hab : a ≤ b) :
    K vonMangoldt a b = vonMangoldtL (exp b)-vonMangoldtL (exp a) := by
  unfold K weighted vonMangoldtL
  have hs : Icc 1 ⌊exp a⌋₊ ⊆ Icc 1 ⌊exp b⌋₊ := Icc_subset_Icc_right (Nat.floor_mono (exp_le_exp.mpr hab))
  have he : Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ = Icc 1 ⌊exp b⌋₊ \ Icc 1 ⌊exp a⌋₊ := by
    ext i; simp only [mem_Ioc,mem_sdiff,mem_Icc]; omega
  rw [he,← sum_sdiff hs,add_sub_cancel_right]
  exact sum_congr rfl fun _ _ => by ring

lemma prime_gap (n:ℕ) : 0 ≤ vonMangoldt n-primeWeight n := by
  unfold primeWeight
  split
  · rename_i h
    rw [ArithmeticFunction.vonMangoldt_apply_prime h,sub_self]
  · rw [sub_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

lemma K_diff (a b:ℝ) :
    K vonMangoldt a b-K primeWeight a b = ∑ n ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊,(n:ℝ)⁻¹*(vonMangoldt n-primeWeight n) := by
  simp only [K,weighted,mul_sub,sum_sub_distrib]

lemma power_block (ch : PsiBounds) {a b:ℝ} (ha : 20 ≤ a) (hb : b ≤ a+log 4) :
    K vonMangoldt a b-K primeWeight a b ≤ 7/exp (a/2) := by
  have hmax : psi (exp b)-theta (exp b) ≤ 3.36*(2*exp (a/2)) := by
    have piece (u:ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
        psi (exp b^u) ≤ 1.12*(2*exp (a/2)) := by
      refine (ch.1 _ (rpow_nonneg (exp_pos _).le u)).trans ?_
      rw [show (112:ℝ)/100 = 1.12 by norm_num]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← exp_mul]
      have ht : b*u ≤ (a+log 4)/2 := by
        linarith [mul_le_mul_of_nonneg_right hb hu,
          mul_le_mul_of_nonneg_left hu' (by linarith [log4_bounds.1] : 0 ≤ a+log 4)]
      apply (exp_le_exp.mpr ht).trans_eq
      rw [add_div,exp_add,show log 4/2 = log 2 by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        ring,exp_log (by norm_num),mul_comm]
    linarith [psi_sub_theta_le_psi_add_psi_add_psi (exp b),
      piece 2⁻¹ (by norm_num) (by norm_num),piece 3⁻¹ (by norm_num) (by norm_num),
      piece 5⁻¹ (by norm_num) (by norm_num)]
  rw [K_diff]
  calc
    _ ≤ ∑ n ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊,(exp a)⁻¹*(vonMangoldt n-primeWeight n) := by
        apply sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_div] using one_div_le_one_div_of_le (exp_pos a) (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le) (prime_gap n)
    _ ≤ ∑ n ∈ Icc 0 ⌊exp b⌋₊,(exp a)⁻¹*(vonMangoldt n-primeWeight n) :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp h).2⟩)
        (fun i _ _ => mul_nonneg (by positivity) (prime_gap i))
    _ ≤ _ := by
        rw [← mul_sum,sum_sub_distrib]
        change (exp a)⁻¹*(accum vonMangoldt (exp b)-accum primeWeight (exp b)) ≤ _
        rw [prime_accum,show accum vonMangoldt (exp b) = psi (exp b) from (psi_eq_sum_Icc _).symm,
          inv_mul_le_iff₀ (exp_pos a),show exp a = exp (a/2)*exp (a/2) by
            rw [← exp_add,add_halves]]
        have heq : exp (a/2)*exp (a/2)*(7/exp (a/2)) = 7*exp (a/2) := by field_simp
        rw [heq]
        linarith [exp_pos (a/2)]

lemma power_tail (ch : PsiBounds) {a b:ℝ} (ha : 20 ≤ a) :
    K vonMangoldt a b-K primeWeight a b ≤ 14/exp (a/2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b-a)
  induction n generalizing a with
  | zero =>
    exact (power_block ch ha (by push_cast at hn; linarith [log4_bounds.1])).trans
      (div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le)
  | succ n ih =>
    by_cases h : b ≤ a+log 4
    · exact (power_block ch ha h).trans (div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le)
    have h1 : 0 ≤ log 4 := by linarith [log4_bounds.1]
    have h2 := ih (a:=a+log 4) (by linarith) (by push_cast at hn; linarith [log4_bounds.1])
    rw [add_div,exp_add,show log 4/2 = log 2 by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        ring,exp_log (by norm_num),div_mul_eq_div_div] at h2
    rw [K_join vonMangoldt (le_add_of_nonneg_right h1) (le_of_not_ge h),
        K_join primeWeight (le_add_of_nonneg_right h1) (le_of_not_ge h)]
    have h3 := power_block ch ha (show a+log 4 ≤ a+log 4 from le_rfl)
    rw [show 7/exp (a/2) = 14/exp (a/2)/2 by ring] at h3
    linarith

theorem K_long (ch : PsiBounds) (h : FinePsi) {a b:ℝ} (ha : 20 ≤ a) (hab : a ≤ b) :
    K vonMangoldt a b ≤ b-a+0.180484 ∧ b-a-0.180484 ≤ K primeWeight a b := by
  obtain ⟨c,hc⟩ := high_center h
  have h1 := abs_le.mp (hc _ (exp_le_exp.mpr ha))
  have h2 := abs_le.mp (hc _ (exp_le_exp.mpr (ha.trans hab)))
  rw [log_exp] at h1 h2
  have hd := power_tail (b:=b) ch ha
  have hv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 14) (by norm_num)
    (exp_10_low.trans (exp_le_exp.mpr (by linarith : 10 ≤ a/2)))
  rw [K_L hab] at hd ⊢
  constructor <;> linarith

theorem K_short (ch : PsiBounds) {a b:ℝ} (ha : 20 ≤ a) (hab : a ≤ b) (hb : b ≤ a+log 4) :
    K vonMangoldt a b ≤ b-a+46421/1000000*(log 4*rho) ∧
    b-a-46176/1000000*(log 4*rho) ≤ K primeWeight a b := by
  have hx := exp_le_exp.mpr ha
  have hy := exp_le_exp.mpr hab
  have ht := prime_weighted ch hx hy
  have he (x:ℝ) : accum vonMangoldt x = psi x := (psi_eq_sum_Icc x).symm
  have hu := abel_upper vonMangoldt (c:=UT) (e:=0) (exp_pos a) hy (by
    intro x h
    rw [he,add_zero]
    exact (ch.2 x (hx.trans h.1)).2)
  rw [he,he,log_exp,log_exp,sub_zero,sub_zero] at hu
  rw [log_exp,log_exp] at ht
  have h1 := (div_le_iff₀ (exp_pos b)).mpr (ch.2 _ (hx.trans hy)).2
  have h2 := (le_div_iff₀ (exp_pos a)).mpr (ch.2 _ hx).1
  unfold K rho
  unfold LT UT at *
  constructor <;> linarith [log4_bounds.1,log4_bounds.2]

end H2Proof
end
end

section
noncomputable section
namespace H2Proof
open Real Finset

/- The two comparison densities have explicit primitives. No existence
   or uniqueness theorem for the delay differential equation is needed. -/
def Ucurve (x:ℝ) :=
  if x < 1 then 0 else if x ≤ 2 then 1/x else if x ≤ 2.2 then 0.548
  else if x < 3 then 0.568 else 0.5644
def Lcurve (x:ℝ) :=
  if x < 1 then 0 else if x ≤ 2 then 1/x else if x < 2.3 then 0.5 else 0.548
def baseArea (x:ℝ) :=
  if x ≤ 1 then 0 else if x ≤ 2 then log x else log 2+0.5*(x-2)
def Uarea (x:ℝ) :=
  baseArea x+0.048*max (x-2) 0+0.020*max (x-2.2) 0-0.0036*max (x-3) 0
def Larea (x:ℝ) :=
  baseArea x+0.048*max (x-2.3) 0

lemma Uarea_zero {x:ℝ} (hx : x ≤ 1) : Uarea x = 0 := by
  unfold Uarea baseArea
  rw [if_pos hx,max_eq_right (by linarith : x-2 ≤ 0),
    max_eq_right (by linarith : x-2.2 ≤ 0),max_eq_right (by linarith : x-3 ≤ 0)]
  ring

lemma Larea_zero {x:ℝ} (hx : x ≤ 1) : Larea x = 0 := by
  unfold Larea baseArea
  rw [if_pos hx,max_eq_right (by linarith : x-2.3 ≤ 0)]
  ring

lemma Uarea_log {x:ℝ} (h1 : 1 < x) (hx : x ≤ 2) : Uarea x = log x := by
  unfold Uarea baseArea
  rw [if_neg h1.not_ge,if_pos hx,max_eq_right (by linarith : x-2 ≤ 0),
    max_eq_right (by linarith : x-2.2 ≤ 0),max_eq_right (by linarith : x-3 ≤ 0)]
  ring

lemma Larea_log {x:ℝ} (h1 : 1 < x) (hx : x ≤ 2) : Larea x = log x := by
  unfold Larea baseArea
  rw [if_neg h1.not_ge,if_pos hx,max_eq_right (by linarith : x-2.3 ≤ 0)]
  ring

lemma upper_line {x:ℝ} (hx : 0 < x) (h2 : x ≤ 2) :
    log x ≤ 0.568*(x+1)-1 := by
  have he : log 1.75 ≤ 0.56 := by
    rw [log_le_iff_le_exp (by norm_num)]
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [sum_range_succ,Nat.factorial]
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/1.75)
  rw [log_div hx.ne' (by norm_num),show x/1.75 = 4*x/7 by rw [div_eq_iff (by norm_num)]; ring] at h
  linarith

lemma lower_line {x:ℝ} (hx : 1 < x) : 2*(x-1)/(x+1) ≤ log x := by
  have h : 0 < x+1 := by linarith
  have hr : (x-1)/(x+1) < 1 := (div_lt_one h).mpr (by linarith)
  have hs := (atanh_series_bounds (u := (x-1)/(x+1)) (div_nonneg (by linarith) h.le) hr 0).1
  have he : (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    rw [div_eq_iff (by linarith : 1-(x-1)/(x+1) ≠ 0)]
    field_simp
    ring
  rw [he] at hs
  simpa [mul_div_assoc] using hs

lemma upper_after {x:ℝ} (hx : 2 < x) : 1+Uarea x ≤ (x+1)*0.5644 := by
  unfold Uarea baseArea
  rw [if_neg (by linarith : ¬ x ≤ 1),if_neg hx.not_ge,max_eq_left (by linarith : 0 ≤ x-2)]
  rcases le_total x 2.2 with h|h
  · rw [max_eq_right (by linarith : x-2.2 ≤ 0),max_eq_right (by linarith : x-3 ≤ 0)]
    linarith [log_two_lt_d9]
  rw [max_eq_left (by linarith : 0 ≤ x-2.2)]
  rcases le_total x 3 with h'|h'
  · rw [max_eq_right (by linarith : x-3 ≤ 0)]
    linarith [log_two_lt_d9]
  · rw [max_eq_left (by linarith : 0 ≤ x-3)]
    linarith [log_two_lt_d9]

lemma lower_after {x:ℝ} (hx : 2 < x) : (x+1)*0.548 ≤ 1+Larea x := by
  unfold Larea baseArea
  rw [if_neg (by linarith : ¬ x ≤ 1),if_neg hx.not_ge]
  linarith [le_max_left (x-2.3) (0:ℝ),log_two_gt_d9]

theorem supersolution {s:ℝ} (hs : 1 ≤ s) : 1+Uarea (s-1) ≤ s*Ucurve s := by
  rw [Ucurve,if_neg hs.not_gt]
  split
  · rename_i h
    rw [Uarea_zero (by linarith),mul_one_div,div_self (by linarith)]
    norm_num
  rename_i h
  split
  · rename_i h'
    rw [Uarea_log (by linarith) (by linarith)]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < s-1)]
  split
  · rename_i h'
    rw [Uarea_log (by linarith) (by linarith)]
    linarith [upper_line (by linarith : 0 < s-1) (by linarith)]
  · rename_i h3
    rcases eq_or_lt_of_le (le_of_not_gt h3) with h4|h4
    · rw [Uarea_log (by linarith) (by linarith),show s-1 = 2 by linarith]
      linarith [log_two_lt_d9]
    · linarith [upper_after (by linarith : 2 < s-1)]

theorem subsolution {s:ℝ} (hs : 1 ≤ s) : s*Lcurve s ≤ 1+Larea (s-1) := by
  rw [Lcurve,if_neg hs.not_gt]
  split
  · rename_i h
    rw [Larea_zero (by linarith),mul_one_div,div_self (by linarith)]
    norm_num
  rename_i h
  have he := lower_line (by linarith : 1 < s-1)
  have hh := (div_le_iff₀ (by linarith : 0 < (s-1)+1)).mp he
  split
  · rename_i h'
    rw [Larea_log (by linarith) (by linarith)]
    apply le_of_mul_le_mul_right _ (by linarith : 0 < s)
    nlinarith [mul_nonneg (by linarith : 0 ≤ s-2) (by linarith : 0 ≤ 3-s)]
  rename_i h'
  rcases le_or_gt s 3 with h3|h3
  · rw [Larea_log (by linarith) (by linarith)]
    apply le_of_mul_le_mul_right _ (by linarith : 0 < s)
    linarith [mul_nonneg (by linarith : 0 ≤ s-2.3) (by linarith : 0 ≤ 3-s)]
  · linarith [lower_after (by linarith : 2 < s-1)]

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real

lemma trap_log {x y:ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log y-log x ≤ (1/x+1/y)/2*(y-x) := by
  have hy := hx.trans_le hxy
  let r := (y-x)/(y+x)
  have h0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have h1 : r < 1 := (div_lt_one (by linarith : 0 < y+x)).mpr (by linarith)
  have h := (atanh_series_bounds h0 h1 0).2
  have he : (1+r)/(1-r) = y/x := by
    rw [div_eq_iff (by linarith)]
    unfold r
    field_simp
    ring
  rw [he,log_div hy.ne' hx.ne'] at h
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,
    Nat.cast_ofNat,mul_zero,zero_add,pow_one,div_one,Nat.mul_zero] at h
  have h2 : 0 < 1-r^2 := by nlinarith
  calc
    _ ≤ 2*r+2*r^3/(3*(1-r^2)) := by simpa using h
    _ ≤ 2*r/(1-r^2) := by
      field_simp
      nlinarith [pow_nonneg h0 3]
    _ = _ := by
      rw [div_eq_iff h2.ne']
      unfold r
      field_simp
      ring

lemma L_low {a b:ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    0.5*(b-a) ≤ Larea b-Larea a := by
  have hlog (y:ℝ) (hy : 1 ≤ y) (hy' : y ≤ 2) : Larea y = log y := by
    rcases hy.eq_or_lt with he|he
    · rw [← he,Larea_zero le_rfl,log_one]
    exact Larea_log he hy'
  rw [hlog a ha (by linarith),hlog b (by linarith) hb]
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hl := log_le_sub_one_of_pos (div_pos ha' hb')
  rw [log_div ha'.ne' hb'.ne'] at hl
  have h := (le_div_iff₀ hb').mp (show log a-log b+1 ≤ a/b by linarith)
  apply le_of_mul_le_mul_right _ hb'
  linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb)]

lemma L_high {a b:ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    0.5*(b-a) ≤ Larea b-Larea a ∧
    (2.3 ≤ a → 0.548*(b-a) ≤ Larea b-Larea a) := by
  have he (x:ℝ) (h : 2 ≤ x) :
      Larea x = log 2+0.5*(x-2)+0.048*max (x-2.3) 0 := by
    unfold Larea baseArea
    rw [if_neg (by linarith : ¬ x ≤ 1)]
    split
    · have h' : x = 2 := by linarith
      rw [h']; ring
    · rfl
  rw [he a ha,he b (ha.trans hab)]
  constructor
  · linarith [max_le_max (sub_le_sub_right hab (2.3:ℝ)) (le_refl (0:ℝ))]
  intro h
  rw [max_eq_left (by linarith : 0 ≤ b-2.3),max_eq_left (by linarith : 0 ≤ a-2.3)]
  linarith

lemma L_slope {a b:ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0.5*(b-a) ≤ Larea b-Larea a ∧
    (2.3 ≤ a → 0.548*(b-a) ≤ Larea b-Larea a) := by
  rcases le_total 2 a with h|h
  · exact L_high h hab
  refine ⟨?_,by intro; linarith⟩
  rcases le_total b 2 with h'|h'
  · exact L_low ha hab h'
  · linarith [L_low ha h le_rfl,(L_high le_rfl h').1]

lemma U_high {a b:ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Uarea b-Uarea a ≤ 0.568*(b-a) ∧
    (3 ≤ a → Uarea b-Uarea a ≤ 0.5644*(b-a)) := by
  have he (x:ℝ) (h : 2 ≤ x) :
      Uarea x = log 2+0.548*(x-2)+0.020*max (x-2.2) 0-0.0036*max (x-3) 0 := by
    unfold Uarea baseArea
    rw [if_neg (by linarith : ¬ x ≤ 1),max_eq_left (by linarith : 0 ≤ x-2)]
    split
    · have h' : x = 2 := by linarith
      rw [h']; ring
    · ring
  rw [he a ha,he b (ha.trans hab)]
  constructor
  · have h1 := max_le_max (sub_le_sub_right hab (3:ℝ)) (le_refl (0:ℝ))
    have h2 : max (b-2.2) 0 ≤ max (a-2.2) 0+(b-a) := max_le
      (by linarith [le_max_left (a-2.2) (0:ℝ)]) (by linarith [le_max_right (a-2.2) (0:ℝ)])
    linarith
  · intro h
    rw [max_eq_left (by linarith : 0 ≤ b-2.2),max_eq_left (by linarith : 0 ≤ a-2.2),
        max_eq_left (by linarith : 0 ≤ b-3),max_eq_left (by linarith : 0 ≤ a-3)]
    linarith

lemma U_trap {a b:ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    Uarea b-Uarea a ≤ (1/a+1/b)/2*(b-a) := by
  have hlog (y:ℝ) (hy : 1 ≤ y) (hy' : y ≤ 2) : Uarea y = log y := by
    rcases hy.eq_or_lt with he|he
    · rw [← he,Uarea_zero le_rfl,log_one]
    exact Uarea_log he hy'
  rw [hlog a ha (by linarith),hlog b (by linarith) hb]
  exact trap_log (by linarith) hab

theorem U_average {s h x y c:ℝ} (hx : 1 ≤ x) (hy : y ≤ s) (hxy : x ≤ y)
    (hh : 0 ≤ h) (hh' : h ≤ 0.07) (hz : x ≤ max 1 (s-h))
    (hc : c = 0.568 ∨ c = 0.5644 ∧ 3 ≤ x) :
    Uarea s-Uarea (s-h) ≤ (max c (1/x)+max c (1/y))/2*h := by
  have hs := hx.trans (hxy.trans hy)
  let a := max 1 (s-h)
  have ha : 1 ≤ a := le_max_left _ _
  have hab : a ≤ s := max_le hs (by linarith)
  have hlen : s-a ≤ h := by linarith [show s-h ≤ a from le_max_right _ _]
  have he : Uarea (s-h) = Uarea a := by
    rcases le_total (s-h) 1 with h1|h1
    · rw [Uarea_zero h1,show a=1 from max_eq_left h1,Uarea_zero le_rfl]
    rw [show a=s-h from max_eq_right h1]
  rw [he]
  rcases le_or_gt s 2 with h2|h2
  · apply (U_trap ha hab h2).trans
    exact mul_le_mul (div_le_div_of_nonneg_right (add_le_add
      ((one_div_le_one_div_of_le (by linarith) hz).trans (le_max_right _ _))
      ((one_div_le_one_div_of_le (by linarith) hy).trans (le_max_right _ _))) (by norm_num))
      hlen (by linarith) (by
        have h' : 0 ≤ c := by rcases hc with hc|⟨hc,_⟩ <;> linarith
        exact div_nonneg (add_nonneg (h'.trans (le_max_left _ _)) (h'.trans (le_max_left _ _))) (by norm_num))
  have hb : Uarea s-Uarea a ≤ c*h := by
    rcases hc with rfl|⟨rfl,hc⟩
    · rcases le_total 2 a with h3|h3
      · linarith [(U_high h3 hab).1]
      have hi : 1/a ≤ 0.568 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hl := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h3)
      linarith [U_trap ha h3 le_rfl,(U_high le_rfl h2.le).1]
    · have ha3 : 3 ≤ a := hc.trans hz
      linarith [(U_high (by linarith : 2 ≤ a) hab).2 ha3]
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left c (1/x),le_max_left c (1/y)]) hh)

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real

def ErrorEstimate : Prop :=
  ∀ t:ℝ,20 ≤ t → ∀ i:ℕ,i < 538 → ∀ s:ℝ,
    1+(i:ℝ)/100 ≤ s → s < 1+((i:ℝ)+1)/100 →
    let B := log 4*den ⌊exp t⌋₊
    (mass ⌊exp t⌋₊ (s*t)-(Uarea s-Uarea (s-log 4/t)))*1000000 ≤ B*entry plusData i ∧
    (Larea s-Larea (s-log 4/t)-mass ⌊exp t⌋₊ (s*t))*1000000 ≤ B*entry minusData i

def abscissa (i:ℕ) := (left i:ℝ)/2000000000
def origin (i:ℕ) := 1+(i:ℝ)/100
def level (i:ℕ) := if 6000000000 ≤ left i then 5644 else 5680

lemma abc (i:ℕ) :
    1 ≤ abscissa i ∧ abscissa i ≤ origin i ∧
    abscissa i ≤ max 1 (origin i-1.38629437/20) ∧
    ((level i:ℝ)/10000 = 0.568 ∨ (level i:ℝ)/10000 = 0.5644 ∧ 3 ≤ abscissa i) := by
  have h1 : 2000000000 ≤ left i := le_max_left _ _
  have h2 : left i ≤ (100+i)*20000000 := by unfold left; omega
  have h3 : left i = 2000000000 ∨ left i+138629437 ≤ (100+i)*20000000 := by unfold left; omega
  have h1' := Nat.cast_le (α:=ℝ) |>.mpr h1
  have h2' := Nat.cast_le (α:=ℝ) |>.mpr h2
  push_cast at h1' h2'
  unfold abscissa origin level
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rcases h3 with h|h
    · rw [h]
      exact le_trans (by norm_num) (le_max_left _ _)
    · have h' := Nat.cast_le (α:=ℝ) |>.mpr h
      push_cast at h'
      exact le_trans (by linarith) (le_max_right _ _)
  · split
    · rename_i h
      have h' := Nat.cast_le (α:=ℝ) |>.mpr h
      push_cast at h'
      exact Or.inr ⟨by norm_num,by linarith⟩
    · exact Or.inl (by norm_num)

lemma cap_upper (i:ℕ) :
    (max ((level i:ℝ)/10000) (1/abscissa i)+max ((level i:ℝ)/10000) (1/origin i))/2 *
      1000000 ≤ (numerator i:ℝ)/denom i*rho := by
  let a := left i
  let b := 100+i
  let c := level i
  let m := max (c*a) 20000000000000
  let n := max (c*b) 1000000
  have ha : 0 < (a:ℝ) := by
    change 0 < (left i:ℝ)
    have h := (abc i).1
    unfold abscissa at h
    linarith
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (by unfold b; omega)
  have h1 : max ((c:ℝ)/10000) (1/abscissa i) ≤ (m:ℝ)/((a:ℝ)*10000) := by
    have hm : (c:ℝ)*a ≤ m := by exact_mod_cast (le_max_left (c*a) 20000000000000)
    have hm' : (20000000000000:ℝ) ≤ m := by exact_mod_cast (le_max_right (c*a) 20000000000000)
    rw [le_div_iff₀ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
    apply max_le
    · linarith
    · change 1/((a:ℝ)/2000000000)*((a:ℝ)*10000) ≤ _
      field_simp
      linarith
  have h2 : max ((c:ℝ)/10000) (1/origin i) ≤ (n:ℝ)/((b:ℝ)*10000) := by
    have hn : (c:ℝ)*b ≤ n := by exact_mod_cast (le_max_left (c*b) 1000000)
    have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast (le_max_right (c*b) 1000000)
    have he : origin i = (b:ℝ)/100 := by unfold origin b; push_cast; ring
    rw [he,le_div_iff₀ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
    apply max_le
    · linarith
    · field_simp
      linarith
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq
  change _ = (↑((m*b+n*a)*2500000:ℕ):ℝ)/(↑(a*b*27797:ℕ):ℝ)*(27797/50000)
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

lemma avg_high {s t:ℝ} (ht : 20 ≤ t) {i:ℕ} (hs : 1+(i:ℝ)/100 ≤ s) :
    (Uarea s-Uarea (s-log 4/t))*1000000 ≤
      ((numerator i:ℝ)/denom i)*(log 4*den ⌊exp t⌋₊) := by
  have ht' : 0 < t := by linarith
  have hl : 0 < log 4 := by linarith [log4_bounds.1]
  have hu : log 4/t ≤ 1.38629437/20 :=
    (div_le_div_of_nonneg_right log4_bounds.2.le ht'.le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht)
  obtain ⟨a,b,c,d⟩ := abc i
  have hu' := U_average (s:=s) (h:=log 4/t) a hs b (div_nonneg hl.le ht'.le)
    (by linarith) (c.trans (max_le_max le_rfl (sub_le_sub hs hu))) d
  let P := (numerator i:ℝ)/denom i
  have hpr := (products.2.2.2 t ht).1
  have hc := mul_le_mul_of_nonneg_left hpr (div_nonneg (Nat.cast_nonneg (numerator i)) (denom_pos i).le : 0 ≤ P)
  have hprod := mul_le_mul_of_nonneg_right ((cap_upper i).trans hc) (div_nonneg hl.le ht'.le)
  have he : P*(t*den ⌊exp t⌋₊)*(log 4/t) = P*(log 4*den ⌊exp t⌋₊) := by field_simp
  rw [he] at hprod
  unfold origin P at hprod
  linarith [mul_le_mul_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 1000000)]

lemma avg_low {s t:ℝ} (ht : 20 ≤ t) {i:ℕ} (hs : 1+(i:ℝ)/100 ≤ s) :
    (floorMass i:ℝ)*125000/70887*(log 4*den ⌊exp t⌋₊) ≤
      (Larea (s+log 4/t)-Larea s)*1000000 := by
  have ht' : 0 < t := by linarith
  have h : 0 < log 4/t := div_pos (by linarith [log4_bounds.1]) ht'
  have h1 := L_slope (show 1 ≤ s by linarith [Nat.cast_nonneg (α:=ℝ) i])
    (le_add_of_nonneg_right h.le)
  have hl : (floorMass i:ℝ)*(log 4/t) ≤ (Larea (s+log 4/t)-Larea s)*1000000 := by
    unfold floorMass
    split
    · norm_num only [Nat.cast_ofNat]
      linarith [h1.1]
    · rename_i hi
      have hi' : (130:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt hi)
      norm_num only [Nat.cast_ofNat]
      linarith [h1.2 (by linarith)]
  have h2 := mul_le_mul_of_nonneg_right (products.2.2.2 t ht).2 h.le
  rw [show t*den ⌊exp t⌋₊*(log 4/t) = log 4*den ⌊exp t⌋₊ by field_simp] at h2
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (floorMass i))]

lemma transfer (h : ErrorEstimate) : LocalEstimate := by
  intro t ht i hi s hs hs'
  have ht' : 0 < t := by linarith
  have hp : 0 < log 4 := by linarith [log4_bounds.1]
  have hb := mul_pos hp (den_pos ⌊exp t⌋₊)
  have hq := div_pos hp ht'
  have hu : log 4/t ≤ 0.07 := (div_le_iff₀ ht').mpr (by linarith [log4_bounds.2])
  let j := ⌊(s+log 4/t-1)*100⌋₊
  have hj1 : (j:ℝ) ≤ (s+log 4/t-1)*100 :=
    Nat.floor_le (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hj2 : (s+log 4/t-1)*100 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hij : i ≤ j := Nat.le_floor (by linarith)
  have hj : j < i+8 := by
    exact_mod_cast (show (j:ℝ) < i+8 by linarith)
  have hupper := (h t ht i (by omega) s hs hs').1
  have hlower := (h t ht j (by omega) (s+log 4/t) (by linarith) (by linarith)).2
  rw [add_sub_cancel_right,add_mul,div_mul_cancel₀ _ ht'.ne'] at hlower
  have hpeak := peakFrom_le i (j-i) 8 (by omega)
  rw [Nat.add_sub_of_le hij] at hpeak
  have hpeak' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hpeak) hb.le
  simp only [D,sub_add_cancel,cellTop,cellBottom,div_mul_eq_mul_div]
  constructor
  · rw [div_le_iff₀ hb]
    linarith [avg_high ht hs]
  · rw [le_div_iff₀ hb]
    linarith [avg_low ht hs]

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset

def previous (d j:ℕ) := if j = 0 then 0 else entry d (j-1)

lemma variation (d n:ℕ) (L δ:ℝ) (W Q : ℕ → ℝ)
    (hQ : ∀ j,0 ≤ Q j ∧ Q j ≤ δ)
    (hW : ∀ j,W j ≤ L+Q j-Q (j+1)) :
    ∑ j ∈ range n,(entry d j:ℝ)*W j ≤
      L*(∑ j ∈ range n,(entry d j:ℝ))+δ*(∑ j ∈ range n,(inc d j:ℝ)) := by
  suffices aux : (∑ j ∈ range n,(entry d j:ℝ)*W j)+(previous d n:ℝ)*Q n ≤
      L*(∑ j ∈ range n,(entry d j:ℝ))+δ*(∑ j ∈ range n,(inc d j:ℝ)) from
    le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hQ n).1)) aux
  induction n with
  | zero => simp [previous]
  | succ n ih =>
    have he : entry d n ≤ previous d n+inc d n := by
      unfold inc previous
      omega
    have h1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr he) (hQ n).1
    rw [Nat.cast_add] at h1
    have h2 := mul_le_mul_of_nonneg_left (hQ n).2 (Nat.cast_nonneg (α:=ℝ) (inc d n))
    have h3 := mul_le_mul_of_nonneg_left (hW n) (Nat.cast_nonneg (α:=ℝ) (entry d n))
    rw [sum_range_succ,sum_range_succ,sum_range_succ,show previous d (n+1)=entry d n by simp [previous]]
    linarith

def edge (t z:ℝ) (j:ℕ) := max t (z-(1+j/100:ℝ)*t)

lemma edges {t:ℝ} (ht : 20 ≤ t) (z:ℝ) (j:ℕ) :
    edge t z (j+1) ≤ edge t z j ∧ edge t z j ≤ edge t z (j+1)+t/100 := by
  unfold edge
  rw [Nat.cast_add_one]
  constructor
  · exact max_le_max le_rfl (by linarith)
  · apply max_le
    · linarith [le_max_left t (z-(1+((j:ℝ)+1)/100)*t)]
    · linarith [le_max_right t (z-(1+((j:ℝ)+1)/100)*t)]

def stepCost (d n:ℕ) (t z:ℝ) := ∑ j ∈ range n,(entry d j:ℝ) *
    K vonMangoldt (edge t z (j+1)) (edge t z j)

lemma step_cost {t:ℝ} (ht : 20 ≤ t) (d n:ℕ) (z:ℝ) :
    stepCost d n t z ≤
      t*((∑ j ∈ range n,(entry d j:ℝ))/100 +
        45121/5000000*(∑ j ∈ range n,(inc d j:ℝ))) := by
  have hp : FinePsi := fun _ hx => DE.both_psi hx
  obtain ⟨c,hc⟩ := high_center hp
  let Q (j:ℕ) := vonMangoldtL (exp (edge t z j))-edge t z j-c+0.0892
  have hQ (j:ℕ) : 0 ≤ Q j ∧ Q j ≤ 0.180484 := by
    have hv := abs_le.mp (hc _ (exp_le_exp.mpr (ht.trans (show t ≤ edge t z j from le_max_left _ _))))
    rw [log_exp] at hv
    unfold Q
    constructor <;> linarith
  let W (j:ℕ) := K vonMangoldt (edge t z (j+1)) (edge t z j)
  have hW (j:ℕ) : W j ≤ t/100+Q j-Q (j+1) := by
    unfold Q W
    rw [K_L (edges ht z j).1]
    linarith [(edges ht z j).2]
  apply (variation d n (t/100) _ W Q hQ hW).trans
  have hsum : 0 ≤ ∑ j ∈ range n,(inc d j:ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_right ht hsum]

lemma budget_step {i d seed:ℕ} {t:ℝ} (ht : 20 ≤ t)
    (hh : recOK d seed i = true) (z:ℝ) :
    t*((seed:ℝ)+if i < 100 then 0 else 18505)+stepCost d (i+1-100) t z ≤
    (entry d i:ℝ)*((left i:ℝ)/2000000000*t) := by
  linarith [step_cost ht d (i+1-100) z,mul_le_mul_of_nonneg_left (recurrence d seed i hh)
    (show 0 ≤ t by linarith)]

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset MeasureTheory

def moment (F : ℝ → ℝ) (a x:ℝ) := x*F x - ∫ u in a..x,F u

/-- Uniform one-sided bounds for the first moment imply bounds for the
    original prefixes. The supremum need not be attained at a jump. -/
lemma prefix_bound {F : ℝ → ℝ} {a b C:ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable F volume a b) (hbd : BddAbove (F '' Set.Icc a b))
    (h : ∀ x ∈ Set.Icc a b,moment F a x ≤ a*C) : F b ≤ C := by
  let S := F '' Set.Icc a b
  let M := sSup S
  have hM (x:ℝ) (hx : x ∈ Set.Icc a b) : F x ≤ M := le_csSup hbd ⟨x,hx,rfl⟩
  apply (hM b ⟨hab,le_rfl⟩).trans
  by_contra! he
  have hpos : 0 < M-C := by linarith
  have hb := ha.trans_le hab
  have hl : M ≤ M-(a*(M-C))/b := by
    refine csSup_le ⟨F b,b,⟨hab,le_rfl⟩,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    have hx' := ha.trans_le hx.1
    have hi : IntervalIntegrable F volume a x :=
      hf.mono_set (by rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl hx.2)
    have hu : (∫ u in a..x,F u) ≤ (x-a)*M := by
      have hle := intervalIntegral.integral_mono_on hx.1 hi
        (intervalIntegrable_const (c:=M)) (fun y hy => hM y ⟨hy.1,hy.2.trans hx.2⟩)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using hle
    have hm := h x hx
    unfold moment at hm
    rw [le_sub_comm,div_le_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr (hM x hx))]
  linarith [div_pos (mul_pos ha hpos) hb]

open scoped Classical in
def segment (t a x:ℝ) :=
    ∑ m ∈ (Ioc ⌊exp a⌋₊ ⌊exp x⌋₊).filter (rough ⌊exp t⌋₊),(1:ℝ)/m

def above (t a x:ℝ) := segment t a x-(Uarea (x/t)-Uarea (a/t))
def below (t a x:ℝ) := Larea (x/t)-Larea (a/t)-segment t a x

def normal (t:ℝ) := log 4*den ⌊exp t⌋₊/1000000

def AtStep (t:ℝ) (i:ℕ) : Prop :=
  ∀ x:ℝ,origin i ≤ x/t → x/t < origin (i+1) →
  ∀ a:ℝ,t ≤ a → x-log 4 ≤ a → a ≤ x →
    above t a x ≤ normal t*entry plusData i ∧
    below t a x ≤ normal t*entry minusData i

def momentBound (t a x:ℝ) (i d seed:ℕ) (F : ℝ → ℝ) :=
  IntervalIntegrable F volume a x ∧ BddAbove (F '' Set.Icc a x) ∧
    ∀ y ∈ Set.Icc a x,moment F a y ≤ normal t *
      (t*((seed:ℝ)+if i < 100 then 0 else 18505)+stepCost d (i+1-100) t y)

def ConvolutionBound : Prop :=
  ∀ t:ℝ,20 ≤ t → ∀ i:ℕ,i < 538 →
  (∀ j,j < i → AtStep t j) →
  ∀ x:ℝ,origin i ≤ x/t → x/t < origin (i+1) →
  ∀ a:ℝ,t ≤ a → x-log 4 ≤ a → a ≤ x →
    momentBound t a x i plusData 46421 (above t a) ∧
    momentBound t a x i minusData 46176 (below t a)

lemma moment_step {t a x:ℝ} {i d seed:ℕ} {F : ℝ → ℝ}
    (ht : 20 ≤ t) (hx : origin i ≤ x/t) (ha : t ≤ a) (hb : x-log 4 ≤ a) (hc : a ≤ x)
    (h : momentBound t a x i d seed F) (hr : recOK d seed i = true) :
    F x ≤ normal t*entry d i := by
  have ht' : 0 < t := by linarith
  have hn : 0 < normal t := div_pos (mul_pos (by linarith [log4_bounds.1]) (den_pos _)) (by norm_num)
  have hleft : abscissa i*t ≤ a := by
    refine (le_div_iff₀ ht').mp ((abc i).2.2.1.trans (max_le
      ((le_div_iff₀ ht').mpr (by linarith)) ?_))
    rw [le_div_iff₀ ht']
    linarith [(le_div_iff₀ ht').mp hx,log4_bounds.2]
  refine prefix_bound (by linarith) hc h.1 h.2.1 ?_
  intro y hy
  have h1 := (h.2.2 _ hy).trans (mul_le_mul_of_nonneg_left (budget_step ht hr y) hn.le)
  unfold abscissa at hleft
  linarith [mul_le_mul_of_nonneg_left hleft (mul_nonneg hn.le (Nat.cast_nonneg (α:=ℝ) (entry d i)))]

theorem all_steps (h : ConvolutionBound) {t:ℝ} (ht : 20 ≤ t) (i:ℕ) (hi : i < 538) :
    AtStep t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro x hx hx' a ha hb hc
    obtain ⟨h1,h2⟩ := h t ht i hi (fun j hj => ih j hj (by omega)) x hx hx' a ha hb hc
    exact ⟨moment_step ht hx ha hb hc h1 (errors_replay hi).1,
      moment_step ht hx ha hb hc h2 (errors_replay hi).2⟩

lemma segment_clip (t x:ℝ) : segment t (max t (x-log 4)) x = mass ⌊exp t⌋₊ x := by
  classical
  unfold mass segment
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  rw [mem_filter,mem_filter,mem_win,mem_Ioc,Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le,
    (exp_strictMono.monotone.map_max),exp_sub,exp_log (by norm_num),max_lt_iff]
  constructor
  · exact fun ⟨⟨⟨_,hl⟩,hu⟩,hr⟩ => ⟨⟨hl,hu⟩,hr⟩
  · rintro ⟨⟨hl,hu⟩,hr⟩
    have ht := free_gt (n:=⌊exp t⌋₊) (k:=m) hr.2 hr.1
    exact ⟨⟨⟨Nat.lt_of_floor_lt ht,hl⟩,hu⟩,hr⟩

theorem estimates_of_convolution (h : ConvolutionBound) : ErrorEstimate := by
  intro t ht i hi s hs hs'
  have ht' : 0 < t := by linarith
  have he : s*t/t = s := mul_div_cancel_right₀ _ ht'.ne'
  have hx : t ≤ s*t := by
    have hh : 1 ≤ s := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith [mul_le_mul_of_nonneg_right hh ht'.le]
  have hh := all_steps h ht i hi (s*t) (by rw [he]; exact hs)
    (by rw [he,origin,Nat.cast_add_one]; exact hs') (max t (s*t-log 4))
    (le_max_left _ _) (le_max_right _ _) (max_le hx (by linarith [log4_bounds.1]))
  have hd : max t (s*t-log 4) /t = max 1 (s-log 4/t) := by
    rw [(show Monotone (fun x : ℝ => x/t) from fun _ _ h => div_le_div_of_nonneg_right h ht'.le).map_max]
    simp only [div_self ht'.ne',sub_div,he]
  have ha : Uarea (max 1 (s-log 4/t)) = Uarea (s-log 4/t) ∧
            Larea (max 1 (s-log 4/t)) = Larea (s-log 4/t) := by
    rcases le_total 1 (s-log 4/t) with h1|h1
    · rw [max_eq_right h1]; exact ⟨rfl,rfl⟩
    · rw [max_eq_left h1,Uarea_zero le_rfl,Larea_zero le_rfl,Uarea_zero h1,Larea_zero h1]
      exact ⟨rfl,rfl⟩
  simp only [above,below,segment_clip,he,hd,ha.1,ha.2,normal] at hh
  try dsimp only
  constructor <;> linarith

theorem from_convolution (h : ConvolutionBound) :
    OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H2 :=
  from_local (transfer (estimates_of_convolution h))
end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset MeasureTheory
open scoped Classical

def roughIoc (t a x:ℝ) := (Ioc ⌊exp a⌋₊ ⌊exp x⌋₊).filter (rough ⌊exp t⌋₊)

lemma mem_roughIoc {m:ℕ} {t a x:ℝ} :
    m ∈ roughIoc t a x ↔ (a < log m ∧ log m ≤ x) ∧ rough ⌊exp t⌋₊ m := by
  rw [roughIoc,mem_filter,mem_Ioc,Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le]
  apply and_congr_left
  intro hm
  have hp : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm.1)
  rw [lt_log_iff_exp_lt hp,log_le_iff_le_exp hp]

def atom (m:ℕ) (y:ℝ) := if log m ≤ y then (1:ℝ)/m else 0

lemma atom_mono (m:ℕ) : Monotone (atom m) := by
  intro a b h
  unfold atom
  split
  · rename_i ha
    rw [if_pos (ha.trans h)]
  · split <;> first | exact le_rfl | positivity

lemma segment_prefix {t a x y:ℝ} (h : y ≤ x) :
    segment t a y = ∑ m ∈ roughIoc t a x,atom m y := by
  have he : roughIoc t a y = (roughIoc t a x).filter (fun m : ℕ => log m ≤ y) := by
    ext m
    rw [mem_filter,mem_roughIoc,mem_roughIoc]
    exact ⟨fun ⟨⟨h1,h2⟩,hr⟩ => ⟨⟨⟨h1,h2.trans h⟩,hr⟩,h2⟩,
      fun ⟨⟨⟨h1,_⟩,hr⟩,h2⟩ => ⟨⟨h1,h2⟩,hr⟩⟩
  change ∑ m ∈ roughIoc t a y,(1:ℝ)/m = _
  rw [he,sum_filter]
  rfl

lemma segment_mono (t a:ℝ) : Monotone (segment t a) := by
  intro x y h
  rw [segment_prefix h,segment_prefix (le_refl y)]
  exact sum_le_sum fun m _ => atom_mono m h

lemma atom_integral {m:ℕ} {a x:ℝ} (ha : a < log m) (hx : log m ≤ x) :
    (∫ y in a..x,atom m y) = (x-log m)*(1/(m:ℝ)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (atom m) volume a (log m) from (atom_mono m).intervalIntegrable)
    (show IntervalIntegrable (atom m) volume (log m) x from (atom_mono m).intervalIntegrable)]
  have he : (∫ y in a..log m,atom m y) = ∫ _ in a..log m,(0:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le ha.le (fun y hy => if_neg hy.2.not_ge)
  have he' : (∫ y in log m..x,atom m y) = ∫ _ in log m..x,(1:ℝ)/m :=
    intervalIntegral.integral_congr_Ioo_of_le hx (fun y hy => if_pos hy.1.le)
  rw [he,he',intervalIntegral.integral_zero,zero_add,intervalIntegral.integral_const,smul_eq_mul]

lemma segment_moment (t:ℝ) {a x:ℝ} (hx : a ≤ x) :
    moment (segment t a) a x = ∑ m ∈ roughIoc t a x,log m/m := by
  have he : (∫ y in a..x,segment t a y) =
      ∫ y in a..x, ∑ m ∈ roughIoc t a x,atom m y :=
    intervalIntegral.integral_congr_Ioo_of_le hx (fun y hy => segment_prefix hy.2.le)
  unfold moment
  rw [he,intervalIntegral.integral_finsetSum (f:=atom) (s:=roughIoc t a x) (fun m _ => (atom_mono m).intervalIntegrable)]
  change x*(∑ m ∈ roughIoc t a x,(1:ℝ)/m)-_ = _
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  obtain ⟨⟨h1,h2⟩,_⟩ := mem_roughIoc.mp hm
  rw [atom_integral h1 h2]
  ring

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset
open scoped Classical

def siftWeight (t:ℝ) (m:ℕ) : ℝ :=
  if freeOf ⌊exp t⌋₊ m then vonMangoldt m else 0

lemma sift_le (t:ℝ) (m:ℕ) :
    primeWeight m ≤ siftWeight t m ∨ m ≤ ⌊exp t⌋₊ := by
  by_cases h : m ≤ ⌊exp t⌋₊
  · exact Or.inr h
  left
  by_cases hp : m.Prime
  · have hf : freeOf ⌊exp t⌋₊ m := by
      intro p h' hd
      have he := (Nat.prime_dvd_prime_iff_eq h' hp).mp hd
      rw [he]; exact lt_of_not_ge h
    rw [primeWeight,if_pos hp,siftWeight,if_pos hf,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [primeWeight,if_neg hp,siftWeight]
    split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

lemma sift_nonneg (t:ℝ) (m:ℕ) : 0 ≤ siftWeight t m ∧
    siftWeight t m ≤ vonMangoldt m := by
  unfold siftWeight
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

lemma rough_add {t:ℝ} {d k:ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    rough ⌊exp t⌋₊ (d*k) ↔ freeOf ⌊exp t⌋₊ d ∧ rough ⌊exp t⌋₊ k := by
  constructor
  · intro h
    exact ⟨free_factor h.2 (dvd_mul_right _ _),hk,free_factor h.2 (dvd_mul_left _ _)⟩
  rintro ⟨h1,_,h2⟩
  refine ⟨by nlinarith,fun p hp e => ?_⟩
  rcases hp.dvd_mul.mp e with e|e
  · exact h1 p hp e
  · exact h2 p hp e

lemma log_rough {t a x:ℝ} {m:ℕ} (hm : m ∈ roughIoc t a x) :
    log m/m = (m:ℝ)⁻¹*siftWeight t m +
      ∑ d ∈ Ioc ⌊exp t⌋₊ ⌊exp x⌋₊,
        if d ∣ m ∧ d < m then siftWeight t d/m else 0 := by
  have hr := (mem_roughIoc.mp hm).2
  have hx := (mem_Ioc.mp (mem_filter.mp hm).1).2
  have hum := free_gt hr.2 hr.1
  have hp : 0 < m := by linarith [hr.1]
  let A := (Ioc ⌊exp t⌋₊ ⌊exp x⌋₊).filter (fun d => d ∣ m ∧ d < m)
  have hsub : insert m A ⊆ m.divisors := by
    intro d hd
    apply Nat.mem_divisors.mpr
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨dvd_refl _,hp.ne'⟩
    · exact ⟨(mem_filter.mp hd).2.1,hp.ne'⟩
  have he : log m = ∑ d ∈ insert m A,siftWeight t d := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    have he : ∑ d ∈ insert m A,vonMangoldt d =
        ∑ d ∈ m.divisors,vonMangoldt d := by
      apply sum_subset hsub
      intro d hd hnot
      have hd' := (Nat.mem_divisors.mp hd).1
      have h1 := Nat.pos_of_dvd_of_pos hd' hp
      have h2 := Nat.le_of_dvd hp hd'
      by_cases he : d = 1
      · rw [he,ArithmeticFunction.vonMangoldt_apply_one]
      exfalso
      apply hnot
      rcases eq_or_lt_of_le h2 with h|h
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨free_gt (free_factor hr.2 hd') (by omega),h2.trans hx⟩,hd',h⟩))
    rw [← he]
    exact sum_congr rfl fun d hd => (if_pos (free_factor hr.2 (Nat.mem_divisors.mp (hsub hd)).1)).symm
  rw [he,sum_insert (by simp [A]),add_div,Finset.sum_div]
  rw [show (m:ℝ)⁻¹*siftWeight t m = siftWeight t m/m by ring]
  simp only [A,sum_filter]

lemma shifted_log {t a x:ℝ} (d:ℕ) (hd : 2 ≤ d) :
    (∑ m ∈ roughIoc t a x,if d ∣ m ∧ d < m then siftWeight t d/m else 0) =
      (d:ℝ)⁻¹*siftWeight t d*segment t (a-log d) (x-log d) := by
  by_cases hf : freeOf ⌊exp t⌋₊ d
  swap
  · simp [siftWeight,hf]
  rw [← sum_filter]
  let S := (roughIoc t a x).filter (fun m => d ∣ m ∧ d < m)
  have hd' : 0 < d := by omega
  have hlog {k:ℕ} (hk : 2 ≤ k) :
      d*k ∈ roughIoc t a x ↔ k ∈ roughIoc t (a-log d) (x-log d) := by
    rw [mem_roughIoc,mem_roughIoc,rough_add hd hk,Nat.cast_mul,
      log_mul (by positivity) (Nat.cast_pos.mpr (by omega : 0 < k)).ne',and_iff_right hf]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨by linarith,by linarith⟩,h3⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨by linarith,by linarith⟩,h3⟩
  have he : S = (roughIoc t (a-log d) (x-log d)).image (fun k => d*k) := by
    ext m
    constructor
    · intro h
      obtain ⟨hm,hdiv,hlt⟩ := mem_filter.mp h
      obtain ⟨k,rfl⟩ := hdiv
      have hk : 2 ≤ k := by
        by_contra! h
        rcases (by omega : k=0 ∨ k=1) with rfl|rfl <;> simp at hlt
      exact mem_image.mpr ⟨k,(hlog hk).mp hm,rfl⟩
    · intro hm
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      have h2 := (mem_roughIoc.mp hk).2.1
      exact mem_filter.mpr ⟨(hlog h2).mpr hk,dvd_mul_right _ _,by nlinarith⟩
  change (∑ m ∈ S,siftWeight t d/m) = _ * ∑ k ∈ roughIoc t (a-log d) (x-log d),(1:ℝ)/k
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd' h),mul_sum]
  exact sum_congr rfl fun k _ => by rw [Nat.cast_mul,div_eq_mul_inv,mul_inv]; ring

theorem discrete_conv {t a x:ℝ} (ht : 20 ≤ t) (ha : t ≤ a) (hx : a ≤ x) :
    moment (segment t a) a x = K (siftWeight t) a x +
      ∑ d ∈ Ioc ⌊exp t⌋₊ ⌊exp x⌋₊,(d:ℝ)⁻¹*siftWeight t d*segment t (a-log d) (x-log d) := by
  have h0 : 1 ≤ ⌊exp t⌋₊ := Nat.le_floor (by
    push_cast
    linarith [exp_20_low,exp_le_exp.mpr ht])
  rw [segment_moment t hx,sum_congr rfl (fun _ hm => log_rough hm),sum_add_distrib]
  congr 1
  · apply sum_subset (filter_subset _ _)
    intro m hm hnot
    have hm' := h0.trans_lt ((Nat.floor_mono (exp_le_exp.mpr ha)).trans_lt (mem_Ioc.mp hm).1)
    have hf : ¬freeOf ⌊exp t⌋₊ m := fun h => hnot (mem_filter.mpr ⟨hm,hm',h⟩)
    rw [siftWeight,if_neg hf,mul_zero]
  · rw [sum_comm]
    exact sum_congr rfl fun d hd => shifted_log d (h0.trans_lt (mem_Ioc.mp hd).1)

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset

theorem atom_compare (S : Finset ℕ) (w : ℕ → ℝ) (g G : ℝ → ℝ) (p : ℕ → ℝ)
    {a b m δ:ℝ} (hab : a ≤ b) (_hd : 0 ≤ δ)
    (hm : m ≤ g a) (hS : ∀ i ∈ S,a < p i ∧ p i ≤ b)
    (hg : ∀ x z:ℝ,a ≤ x → x ≤ z → z ≤ b →
      g x ≤ g z ∧ g x*(z-x) ≤ G z-G x ∧ G z-G x ≤ g z*(z-x))
    (hW : ∀ x ∈ Set.Icc a b,
      |(∑ i ∈ S.filter (fun i => x < p i),w i)-(b-x)| ≤ δ) :
    |(∑ i ∈ S,w i*(g (p i)-m))-(G b-G a-m*(b-a))| ≤ δ*(g b-m) := by
  induction S using Finset.strongInductionOn generalizing a m with
  | _ S ih =>
    by_cases h : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at hW ⊢
      have hw := (abs_le.mp (hW a ⟨le_rfl,hab⟩)).1
      simp only [filter_empty,sum_empty] at hw ⊢
      obtain ⟨h1,h2,h3⟩ := hg a b le_rfl hab le_rfl
      rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left
        (show b-a ≤ δ by linarith) (sub_nonneg.mpr (hm.trans h1)),
        mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hab),
        mul_nonneg _hd (sub_nonneg.mpr (hm.trans h1))]
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image p h
    let x := p i
    let T := S.filter fun j => x < p j
    have hax : a < x := (hS i hi).1
    have hxb : x ≤ b := (hS i hi).2
    have hsub : T ⊂ S := ⟨filter_subset _ _,fun h => (lt_irrefl x) (mem_filter.mp (h hi)).2⟩
    have ht : ∀ j ∈ T,x < p j ∧ p j ≤ b := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      exact ⟨hj',(hS j hj).2⟩
    have hW' : ∀ z ∈ Set.Icc x b,
        |(∑ j ∈ T.filter (fun j => z < p j),w j)-(b-z)| ≤ δ := by
      intro z hz
      have e : T.filter (fun j => z < p j) = S.filter (fun j => z < p j) := by
        ext j
        simp only [T,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hz.1.trans_lt h.2⟩,h.2⟩⟩
      rw [e]; exact hW _ ⟨hax.le.trans hz.1,hz.2⟩
    have hr := ih T hsub hxb (le_refl (g x)) ht
      (fun z v hz => hg z v (hax.le.trans hz)) hW'
    have hsum (z:ℝ) (hz : a ≤ z) (hz' : z < x) :
        |(∑ j ∈ S,w j)-(b-z)| ≤ δ := by
      have h := hW z ⟨hz,hz'.le.trans hxb⟩
      rw [filter_true_of_mem (fun j hj => hz'.trans_le (hmin j hj))] at h
      exact h
    have hl := (abs_le.mp (hsum a le_rfl hax)).1
    have hu : ∑ j ∈ S,w j ≤ b-x+δ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have h' := (abs_le.mp (hsum (max a (x-ε)) (le_max_left _ _)
        (max_lt hax (by linarith)))).2
      linarith [le_max_right a (x-ε)]
    have he :
        (∑ j ∈ S,w j*(g (p j)-m)) =
        (∑ j ∈ T,w j*(g (p j)-g x))+(∑ j ∈ S,w j)*(g x-m) := by
      rw [show T = S.filter (fun j => x < p j) from rfl,sum_filter,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      split
      · ring
      · rename_i hn
        rw [le_antisymm (le_of_not_gt hn) (hmin j hj)]
        ring
    have hg' := hg a x le_rfl hax.le hxb
    have hn := sub_nonneg.mpr (hm.trans hg'.1)
    rw [he,abs_le]
    rw [abs_le] at hr
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl hn,hg'.2.2]
    · linarith [mul_le_mul_of_nonneg_right hu hn,hg'.2.1,
        mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hax.le)]

end H2Proof
end
end

section

noncomputable section
open Real Finset
namespace H2Proof

def coreDensity (s:ℝ) := 1/min 2 s

lemma core_anti {s r:ℝ} (hs : 1 ≤ s) (hr : s ≤ r) : coreDensity r ≤ coreDensity s :=
  one_div_le_one_div_of_le (lt_min (by norm_num) (by linarith))
    (min_le_min le_rfl hr)

lemma core_low {r:ℝ} (hr : 1 ≤ r) (h : r ≤ 2) : baseArea r = log r := by
  unfold baseArea
  split
  · have he : r = 1 := by linarith
    rw [he,log_one]
  · rfl

lemma core_high {r:ℝ} (hr : 2 ≤ r) : baseArea r = log 2+0.5*(r-2) := by
  unfold baseArea
  rw [if_neg (by linarith : ¬ r ≤ 1)]
  split
  · have he : r = 2 := by linarith
    rw [he]; ring
  · rfl

lemma core_first {s r:ℝ} (hs : 1 ≤ s) (hr : s ≤ r) (h : r ≤ 2) :
    coreDensity r*(r-s) ≤ baseArea r-baseArea s ∧
    baseArea r-baseArea s ≤ coreDensity s*(r-s) := by
  have hs' : 0 < s := by linarith
  have hr' : 0 < r := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos hs' hr')
  have h2 := log_le_sub_one_of_pos (div_pos hr' hs')
  rw [log_div hs'.ne' hr'.ne'] at h1
  rw [log_div hr'.ne' hs'.ne'] at h2
  rw [core_low (hs.trans hr) h,core_low hs (hr.trans h),coreDensity,coreDensity,
    min_eq_right h,min_eq_right (hr.trans h)]
  constructor
  · rw [one_div,inv_mul_le_iff₀ hr']
    linarith [(le_div_iff₀ hr').mp (by linarith : log s-log r+1 ≤ s/r)]
  · rw [one_div,le_inv_mul_iff₀ hs']
    linarith [(le_div_iff₀ hs').mp (by linarith : log r-log s+1 ≤ r/s)]

lemma core_slope {s r:ℝ} (hs : 1 ≤ s) (hr : s ≤ r) :
    coreDensity r*(r-s) ≤ baseArea r-baseArea s ∧
    baseArea r-baseArea s ≤ coreDensity s*(r-s) := by
  rcases le_total r 2 with h|h
  · exact core_first hs hr h
  rw [core_high h,coreDensity,min_eq_left h]
  rcases le_total 2 s with h'|h'
  · rw [coreDensity,min_eq_left h',core_high h']
    constructor <;> linarith
  obtain ⟨h1,h2⟩ := core_first hs h' le_rfl
  have h3 := core_anti hs h'
  rw [core_high le_rfl,coreDensity,min_self] at h1
  rw [core_high le_rfl] at h2
  have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr h)
  rw [coreDensity,min_self] at h4
  constructor <;> linarith

lemma core_compare (S : Finset ℕ) (w p : ℕ → ℝ)
    {t v δ:ℝ} (ht : 0 < t) (hv : 2*t ≤ v) (hd : 0 ≤ δ)
    (hs : ∀ i ∈ S,t < p i ∧ p i ≤ v-t)
    (hw : ∀ x ∈ Set.Icc t (v-t),
      |(∑ i ∈ S.filter (fun i => x < p i),w i)-(v-t-x)| ≤ δ) :
    |(∑ i ∈ S,w i*coreDensity ((v-p i)/t))-t*baseArea ((v-t)/t)| ≤ δ := by
  let g (y:ℝ) := coreDensity ((v-y)/t)
  let G (y:ℝ) := -t*baseArea ((v-y)/t)
  have hg (x z:ℝ) (_ : t ≤ x) (hxz : x ≤ z) (hz : z ≤ v-t) :
      g x ≤ g z ∧ g x*(z-x) ≤ G z-G x ∧ G z-G x ≤ g z*(z-x) := by
    have h1 : 1 ≤ (v-z)/t := (le_div_iff₀ ht).mpr (by linarith)
    have h2 : (v-z)/t ≤ (v-x)/t := div_le_div_of_nonneg_right (by linarith) ht.le
    have h3 := core_slope h1 h2
    have e : ((v-x)/t-(v-z)/t)*t = z-x := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_right h3.1 ht.le
    have h5 := mul_le_mul_of_nonneg_right h3.2 ht.le
    rw [mul_assoc,e] at h4
    rw [mul_assoc _ (_-_),e] at h5
    refine ⟨core_anti h1 h2,?_⟩
    unfold g G
    constructor <;> linarith
  have hp : 0 ≤ g t := by
    have h1 : 1 ≤ (v-t)/t := (le_div_iff₀ ht).mpr (by linarith)
    exact div_nonneg (by norm_num) (le_min (by norm_num) (by linarith))
  have h := atom_compare S w g G p (by linarith : t ≤ v-t) hd hp hs hg hw
  have e : (v-(v-t))/t = 1 := by rw [sub_sub_cancel,div_self ht.ne']
  have e1 : G (v-t) = 0 := by unfold G; rw [e]; norm_num [baseArea]
  have e2 : g (v-t) = 1 := by unfold g; rw [e]; norm_num [coreDensity]
  rw [e1,e2] at h
  simpa only [sub_zero,zero_mul,mul_one,zero_sub,G,neg_mul,neg_neg,g] using h

end H2Proof
end
end

section
noncomputable section
namespace H2Proof
open Real Set Filter
open scoped Topology

def jumpAt (c x:ℝ) : ℝ := if c ≤ x then 1 else 0
def baseRight (x:ℝ) := if x < 1 then 0 else coreDensity x
def upperRight (x:ℝ) := baseRight x+0.048*jumpAt 2 x+0.020*jumpAt 2.2 x-0.0036*jumpAt 3 x
def lowerRight (x:ℝ) := baseRight x+0.048*jumpAt 2.3 x

lemma base_formula (x:ℝ) :
    baseArea x = log (max 1 (min 2 x))+0.5*max (x-2) 0 := by
  unfold baseArea
  split
  · rename_i h
    rw [min_eq_right (by linarith : x ≤ 2),max_eq_left h,max_eq_right (by linarith : x-2 ≤ 0),log_one]
    ring
  split
  · rename_i h
    rw [min_eq_right h,max_eq_right (by linarith : 1 ≤ x),max_eq_right (by linarith : x-2 ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : 2 ≤ x),max_eq_right (by norm_num : (1:ℝ) ≤ 2),
        max_eq_left (by linarith : 0 ≤ x-2)]

lemma base_continuous : Continuous baseArea := by
  simp_rw [show baseArea = fun x => log (max 1 (min 2 x))+0.5*max (x-2) 0 from funext base_formula]
  exact ((continuous_const.max (continuous_const.min continuous_id')).log
    (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)))).add
      (by fun_prop)

lemma high_continuous : Continuous Uarea := by
  unfold Uarea
  have := base_continuous
  fun_prop

lemma low_continuous : Continuous Larea := by
  unfold Larea
  have := base_continuous
  fun_prop

lemma right_step (c x:ℝ) :
    HasDerivWithinAt (fun y => max (y-c) 0) (jumpAt c x) (Ici x) x := by
  unfold jumpAt
  split
  · rename_i hc
    exact ((hasDerivAt_id' x).sub_const c).hasDerivWithinAt.congr_of_mem
      (fun z hz => max_eq_left (sub_nonneg.mpr (hc.trans hz))) self_mem_Ici
  · rename_i hc
    refine (hasDerivWithinAt_const x (Ici x) (0:ℝ)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hc))] with y hy
    exact max_eq_right (sub_nonpos.mpr (le_of_lt hy))

lemma base_right (x:ℝ) : HasDerivWithinAt baseArea (baseRight x) (Ici x) x := by
  unfold baseRight
  split
  · rename_i hx
    refine (hasDerivWithinAt_const x (Ici x) (0:ℝ)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with y hy
    exact if_pos (le_of_lt hy)
  rename_i hx
  rcases lt_or_ge x 2 with h|h
  · rw [coreDensity,min_eq_right h.le,one_div]
    refine (hasDerivAt_log (by linarith : x ≠ 0)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy hy'
    exact core_low ((le_of_not_gt hx).trans hy) (le_of_lt hy')
  · have hd : HasDerivAt (fun y : ℝ => log 2+0.5*(y-2)) (coreDensity x) x := by
      rw [coreDensity,min_eq_left h]
      exact ((((hasDerivAt_id' x).sub_const 2).const_mul (0.5:ℝ)).const_add (log 2)).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.congr_of_mem (fun y hy => core_high (h.trans hy)) self_mem_Ici

lemma high_right (x:ℝ) : HasDerivWithinAt Uarea (upperRight x) (Ici x) x :=
  (((base_right x).add ((right_step 2 x).const_mul 0.048)).add
    ((right_step 2.2 x).const_mul 0.020)).sub ((right_step 3 x).const_mul 0.0036)

lemma low_right (x:ℝ) : HasDerivWithinAt Larea (lowerRight x) (Ici x) x :=
  (base_right x).add ((right_step 2.3 x).const_mul 0.048)

lemma upper_ineq {s:ℝ} (hs : 1 ≤ s) : 1+Uarea (s-1) ≤ s*upperRight s := by
  refine (supersolution hs).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  unfold Ucurve upperRight baseRight jumpAt coreDensity
  rw [if_neg hs.not_gt,if_neg hs.not_gt]
  rcases lt_or_ge s 2 with h|h
  · rw [min_eq_right h.le,if_pos h.le,if_neg h.not_ge,if_neg (by linarith : ¬ 2.2 ≤ s),
        if_neg (by linarith : ¬ 3 ≤ s)]
    linarith
  rw [min_eq_left h,if_pos h]
  by_cases h' : s ≤ 2
  · rw [if_pos h',show s = 2 by linarith]
    norm_num
  rw [if_neg h']
  split_ifs <;> norm_num <;> linarith

lemma lower_ineq {s:ℝ} (hs : 1 ≤ s) : s*lowerRight s ≤ 1+Larea (s-1) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : (0:ℝ) ≤ s)) (subsolution hs)
  unfold Lcurve lowerRight baseRight jumpAt coreDensity
  rw [if_neg hs.not_gt,if_neg hs.not_gt]
  rcases le_or_gt s 2 with h|h
  · rw [min_eq_right h,if_pos h,if_neg (by linarith : ¬2.3 ≤ s)]
    linarith
  rw [min_eq_left h.le,if_neg h.not_ge]
  split_ifs <;> norm_num
  linarith

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset

def atoms (t x:ℝ) := Ioc ⌊exp t⌋₊ ⌊exp x⌋₊
def coeff (t:ℝ) (d:ℕ) := (d:ℝ)⁻¹*siftWeight t d
def drift (g : ℝ → ℝ) (t x v:ℝ) :=
  ∑ d ∈ atoms t x,coeff t d*g ((v-log d)/t)

lemma coeff_pos (t:ℝ) (d:ℕ) : 0 ≤ coeff t d :=
  mul_nonneg (by positivity) (sift_nonneg _ _).1

lemma atom_range {t x:ℝ} {d:ℕ} :
    d ∈ atoms t x ↔ (t < log d ∧ log d ≤ x) ∧ 0 < d := by
  rw [atoms,mem_Ioc,Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨h1,h2⟩
    have h := (exp_pos t).trans h1
    exact ⟨⟨(lt_log_iff_exp_lt h).mpr h1,(log_le_iff_le_exp h).mpr h2⟩,Nat.cast_pos.mp h⟩
  · rintro ⟨⟨h1,h2⟩,h⟩
    exact ⟨(lt_log_iff_exp_lt (Nat.cast_pos.mpr h)).mp h1,(log_le_iff_le_exp (Nat.cast_pos.mpr h)).mp h2⟩

lemma sift_long {t a b:ℝ} (ht : 20 ≤ t) (ha : t ≤ a) (h : a ≤ b) :
    |K (siftWeight t) a b-(b-a)| ≤ 0.180484 := by
  have hh := K_long ⟨global_cheb.1,DE.specific_psi⟩ (fun _ hx => DE.both_psi hx) (ht.trans ha) h
  have h1 : K primeWeight a b ≤ K (siftWeight t) a b := by
    unfold K weighted
    apply sum_le_sum
    intro d hd
    have hd' := (Nat.floor_mono (exp_le_exp.mpr ha)).trans_lt (mem_Ioc.mp hd).1
    exact mul_le_mul_of_nonneg_left ((sift_le t d).resolve_right hd'.not_ge) (by positivity)
  have h2 : K (siftWeight t) a b ≤ K vonMangoldt a b := by
    unfold K weighted
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (sift_nonneg t d).2 (by positivity)
  rw [abs_le]
  constructor <;> linarith

lemma drift_step {t v x c:ℝ} (ht : 20 ≤ t) (hv : v ≤ x) (hx : t ≤ x) (hc : 1 ≤ c) :
    |drift (jumpAt c) t x v-t*max (v/t-1-c) 0| ≤ 0.180484 := by
  let b := max t (v-c*t)
  have h0 : 0 < t := by linarith
  have hcx : b ≤ x := max_le hx (by nlinarith)
  have hb : t ≤ b := le_max_left _ _
  have he : (atoms t x).filter (fun d : ℕ => c ≤ (v-log d)/t) = atoms t b := by
    ext d
    rw [mem_filter,atom_range,atom_range,le_div_iff₀ h0]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
      exact ⟨⟨h1,le_trans (by linarith) (le_max_right t (v-c*t))⟩,h3⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      refine ⟨⟨⟨h1,h2.trans hcx⟩,h3⟩,?_⟩
      rcases le_max_iff.mp h2 with h|h <;> linarith
  have hlen : t*max (v/t-1-c) 0 = b-t := by
    have hvt : t*(v/t-1-c) = v-c*t-t := by field_simp; ring
    rw [mul_max_of_nonneg _ _ h0.le,hvt,mul_zero]
    unfold b
    rcases le_total t (v-c*t) with h|h
    · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ v-c*t-t)]
    · rw [max_eq_left h,max_eq_right (by linarith : v-c*t-t ≤ 0)]
      ring
  rw [drift,hlen]
  simp only [jumpAt,mul_ite,mul_one,mul_zero,← sum_filter,he]
  exact sift_long ht le_rfl hb

lemma drift_base {t v x:ℝ} (ht : 20 ≤ t) (hv : v ≤ x) (h2 : 2*t ≤ v) :
    |drift baseRight t x v-t*baseArea (v/t-1)| ≤ 0.180484 := by
  have h0 : 0 < t := by linarith
  have he : (atoms t x).filter (fun d : ℕ => ¬ (v-log d)/t < 1) = atoms t (v-t) := by
    ext d
    rw [mem_filter,atom_range,atom_range,not_lt,le_div_iff₀ h0]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
      exact ⟨⟨h1,by linarith⟩,h3⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,by linarith⟩,h3⟩,by linarith⟩
  have e : drift baseRight t x v =
      ∑ d ∈ atoms t (v-t),coeff t d*coreDensity ((v-log d)/t) := by
    rw [← he,sum_filter,drift]
    simp only [baseRight,mul_ite,mul_zero,ite_not]
  rw [e,show v/t-1 = (v-t)/t by field_simp]
  refine core_compare _ _ (fun d : ℕ => log d) h0 h2 (by norm_num)
    (fun d h => (atom_range.mp h).1) ?_
  intro y hy
  have he' : (atoms t (v-t)).filter (fun d : ℕ => y < log d) = atoms y (v-t) := by
    ext d
    rw [mem_filter,atom_range,atom_range]
    exact ⟨fun ⟨⟨⟨_,hu⟩,hp⟩,hl⟩ => ⟨⟨hl,hu⟩,hp⟩,
      fun ⟨⟨hl,hu⟩,hp⟩ => ⟨⟨⟨hy.1.trans_lt hl,hu⟩,hp⟩,hl⟩⟩
  rw [he']
  exact sift_long ht hy.1 hy.2

lemma drift_bound {t v x:ℝ} (ht : 20 ≤ t) (htv : t ≤ v) (hv : v ≤ x) :
    drift upperRight t x v ≤ t*Uarea (v/t-1)+(if v < 2*t then 0 else 1.14*0.180484) ∧
    t*Larea (v/t-1)-(if v < 2*t then 0 else 1.14*0.180484) ≤ drift lowerRight t x v := by
  have ht' : 0 < t := by linarith
  by_cases h : v < 2*t
  · have hlow : v/t-1 ≤ 1 := by rw [sub_le_iff_le_add,div_le_iff₀ ht']; linarith
    have he : ∀ d ∈ atoms t x,(v-log d)/t < 1 := by
      intro d hd
      rw [div_lt_iff₀ ht']
      linarith [(atom_range.mp hd).1.1]
    have hu : drift upperRight t x v = 0 := by
      apply sum_eq_zero
      intro d hd
      have h1 := he d hd
      unfold upperRight baseRight jumpAt
      split_ifs <;> norm_num <;> linarith
    have hl : drift lowerRight t x v = 0 := by
      apply sum_eq_zero
      intro d hd
      have h1 := he d hd
      unfold lowerRight baseRight jumpAt
      split_ifs <;> norm_num
      linarith
    rw [hu,hl,Larea_zero hlow,Uarea_zero hlow,if_pos h]
    norm_num
  have hb := abs_le.mp (drift_base ht hv (le_of_not_gt h))
  have hd (c:ℝ) (hc : 1 ≤ c) := abs_le.mp (drift_step ht hv (htv.trans hv) hc)
  have h1 := hd 2 (by norm_num)
  have h2 := hd 2.2 (by norm_num)
  have h3 := hd 3 (by norm_num)
  have h4 := hd 2.3 (by norm_num)
  have eu : drift upperRight t x v = drift baseRight t x v+0.048*drift (jumpAt 2) t x v +
      0.020*drift (jumpAt 2.2) t x v-0.0036*drift (jumpAt 3) t x v := by
    simp only [drift,upperRight,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have el : drift lowerRight t x v = drift baseRight t x v+0.048*drift (jumpAt 2.3) t x v := by
    simp only [drift,lowerRight,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eu,el,Uarea,Larea,if_neg h]
  constructor <;> linarith

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real MeasureTheory

def slab (G : ℝ → ℝ) (t a x:ℝ) := G (x/t)-G (a/t)
def shift (F : ℝ → ℝ → ℝ) (t b a x:ℝ) :=
  ∑ d ∈ atoms t b,coeff t d*F (a-log d) (x-log d)
def contrast (G : ℝ → ℝ) (t b a x:ℝ) :=
    (x-a)-moment (slab G t a) a x+shift (slab G t) t b a x
def derivContrast (g : ℝ → ℝ) (t b x:ℝ) :=
    1-x/t*g (x/t)+drift g t b x/t

lemma slab_cont {G : ℝ → ℝ} (h : Continuous G) (t a:ℝ) : Continuous (slab G t a) :=
    (h.comp (continuous_id'.div_const t)).sub continuous_const

lemma moment_cont {f : ℝ → ℝ} (h : Continuous f) (a:ℝ) : Continuous (moment f a) :=
  (continuous_id'.mul h).sub (continuous_iff_continuousAt.mpr fun x =>
    (h.integral_hasStrictDerivAt a x).hasDerivAt.continuousAt)

lemma shift_cont {F : ℝ → ℝ → ℝ} (h : ∀ a,Continuous (F a)) (t b a:ℝ) :
    Continuous (shift F t b a) := by
  unfold shift
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((h _).comp (continuous_id'.sub continuous_const))

lemma contrast_cont {G : ℝ → ℝ} (h : Continuous G) (t b a:ℝ) :
    Continuous (contrast G t b a) :=
  ((continuous_id'.sub continuous_const).sub (moment_cont (slab_cont h _ _) _)).add
      (shift_cont (slab_cont h _) _ _ _)

lemma moment_deriv {F : ℝ → ℝ} {p x:ℝ} (h : Continuous F)
    (hd : HasDerivWithinAt F p (Set.Ici x) x) (a:ℝ) :
    HasDerivWithinAt (moment F a) (x*p) (Set.Ici x) x := by
  have h1 := (hasDerivAt_id' x).hasDerivWithinAt.mul hd
  have h2 := (h.integral_hasStrictDerivAt a x).hasDerivAt.hasDerivWithinAt (s:=Set.Ici x)
  exact (h1.sub h2).congr_deriv (by ring)

def curveDeriv (G g : ℝ → ℝ) :=
  ∀ x,HasDerivWithinAt G (g x) (Set.Ici x) x

lemma shifted_deriv {G g : ℝ → ℝ} (hd : curveDeriv G g) {t:ℝ} (ht : 0 < t)
    (a x c:ℝ) : HasDerivWithinAt (fun v => slab G t a (v-c)) (g ((x-c)/t)/t) (Set.Ici x) x := by
  have h0 := ((hasDerivAt_id' x).sub_const c).div_const t
  have h1 : Set.MapsTo (fun v => (v-c)/t) (Set.Ici x) (Set.Ici ((x-c)/t)) :=
    fun _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) ht.le
  have h2 := (hd ((x-c)/t)).comp x h0.hasDerivWithinAt h1
  exact (h2.sub_const (G (a/t))).congr_deriv (by ring)

lemma contrast_deriv {G g : ℝ → ℝ} (hG : Continuous G) (hd : curveDeriv G g)
    {t:ℝ} (ht : 0 < t) (b a x:ℝ) :
    HasDerivWithinAt (contrast G t b a) (derivContrast g t b x) (Set.Ici x) x := by
  have h1 : HasDerivWithinAt (slab G t a) (g (x/t)/t) (Set.Ici x) x := by
    simpa only [sub_zero] using shifted_deriv hd ht a x 0
  have h2 : HasDerivWithinAt (shift (slab G t) t b a)
      (drift g t b x/t) (Set.Ici x) x := by
    rw [drift,Finset.sum_div]
    apply HasDerivWithinAt.fun_sum
    intro d hd'
    exact ((shifted_deriv hd ht (a-log d) x (log d)).const_mul (coeff t d)).congr_deriv (by ring)
  have h3 := ((hasDerivAt_id' x).sub_const a).hasDerivWithinAt.sub
    (moment_deriv (slab_cont hG t a) h1 a)
  exact (h3.add h2).congr_deriv (by unfold derivContrast; ring)

lemma contrast_start (G : ℝ → ℝ) (t b a:ℝ) : contrast G t b a a = 0 := by
  simp [contrast,shift,moment,slab]

lemma compare_right {f f' : ℝ → ℝ} {a b c:ℝ} (hab : a ≤ b)
    (hf : Continuous f) (h0 : f a = 0)
    (hd : ∀ x,HasDerivWithinAt f (f' x) (Set.Ici x) x)
    (hb : ∀ x ∈ Set.Ico a b,f' x ≤ c) : f b ≤ c*(b-a) := by
  have hl (x:ℝ) : HasDerivWithinAt (fun y => c*(y-a)) c (Set.Ici x) x :=
    (((hasDerivAt_id' x).sub_const a).const_mul c).hasDerivWithinAt.congr_deriv (mul_one _)
  exact image_le_of_deriv_right_le_deriv_boundary hf.continuousOn (fun x _ => hd x)
    (B:=fun y => c*(y-a)) (B':=fun _ => c) (by simp [h0]) (by fun_prop)
    (fun x _ => hl x) hb (show b ∈ Set.Icc a b from ⟨hab,le_rfl⟩)

def penalty (i:ℕ) := if i < 100 then (0:ℝ) else 18505

lemma contrast_step {t a b x:ℝ} {i:ℕ} (ht : 20 ≤ t)
    (ha : t ≤ a) (hab : a ≤ b) (hx : b ≤ x) (hw : x-log 4 ≤ a) (hi : x/t < origin (i+1)) :
    contrast Uarea t b a b ≤ normal t*(t*penalty i) ∧
    -contrast Larea t b a b ≤ normal t*(t*penalty i) := by
  let δ : ℝ := if i < 100 then 0 else 1.14*0.180484
  have ht' : 0 < t := by linarith
  have hl : 0 < log 4 := by linarith [log4_bounds.1]
  have hD : 0 ≤ δ := by unfold δ; split <;> norm_num
  have bound (v:ℝ) (hv : v ∈ Set.Ico a b) :
      derivContrast upperRight t b v ≤ δ/t ∧ -derivContrast lowerRight t b v ≤ δ/t := by
    have h1 := ha.trans hv.1
    have h2 : 1 ≤ v/t := (le_div_iff₀ ht').mpr (by linarith)
    have h3 : (if v < 2*t then 0 else (1.14:ℝ)*0.180484) ≤ δ := by
      split
      · exact hD
      rename_i h
      unfold δ
      split
      · rename_i h'
        have he : origin (i+1) ≤ 2 := by
          unfold origin
          push_cast
          linarith [show (i:ℝ) ≤ 99 by exact_mod_cast (by omega : i ≤ 99)]
        linarith [(div_lt_iff₀ ht').mp (hi.trans_le he),hv.2]
      · exact le_rfl
    obtain ⟨hu,hl⟩ := drift_bound ht h1 hv.2.le
    have hup := mul_le_mul_of_nonneg_left (upper_ineq h2) ht'.le
    have hlo := mul_le_mul_of_nonneg_left (lower_ineq h2) ht'.le
    unfold derivContrast
    constructor <;> apply le_of_mul_le_mul_right _ ht' <;>
      rw [div_mul_cancel₀ _ ht'.ne'] <;>
      linarith [div_mul_cancel₀ (drift upperRight t b v) ht'.ne',
        div_mul_cancel₀ (drift lowerRight t b v) ht'.ne']
  have h1 := compare_right hab (contrast_cont high_continuous t b a) (contrast_start _ _ _ _)
    (contrast_deriv high_continuous high_right ht' b a) (fun x hx => (bound x hx).1)
  have h2 := compare_right (f:=fun v => -contrast Larea t b a v)
    (f':=fun v => -derivContrast lowerRight t b v) hab (contrast_cont low_continuous t b a).neg
    (by rw [contrast_start,neg_zero]) (fun v => (contrast_deriv low_continuous low_right ht' b a v).neg)
    (fun x hx => (bound x hx).2)
  suffices h : δ/t*(b-a) ≤ normal t*(t*penalty i) from ⟨h1.trans h,h2.trans h⟩
  apply (mul_le_mul_of_nonneg_left (by linarith : b-a ≤ log 4) (div_nonneg hD ht'.le)).trans
  have hpr := (products.2.2.2 t ht).1
  unfold rho at hpr
  unfold normal penalty δ
  split
  · simp
  · have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.14*0.180484) (by norm_num) ht
    linarith [mul_le_mul_of_nonneg_left he hl.le,
      mul_le_mul_of_nonneg_left hpr hl.le,hl]

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Real Finset

lemma above_cut {t a x:ℝ} (_ht : 20 ≤ t) (ha : a ≤ t) :
    segment t a x = segment t t x := by
  have he : roughIoc t a x = roughIoc t t x := by
    ext m
    rw [mem_roughIoc,mem_roughIoc]
    apply and_congr_left
    intro h
    have hm := free_gt (n:=⌊exp t⌋₊) (k:=m) h.2 h.1
    have hx := (lt_log_iff_exp_lt (Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.1))).mpr
      (Nat.lt_of_floor_lt hm)
    exact ⟨fun e => ⟨hx,e.2⟩,fun e => ⟨ha.trans_lt hx,e.2⟩⟩
  change ∑ m ∈ roughIoc t a x,(1:ℝ)/m = ∑ m ∈ roughIoc t t x,(1:ℝ)/m
  rw [he]

lemma gap_cut {t a x:ℝ} (ht : 20 ≤ t) :
    above t a x = above t (max t a) x ∧ below t a x = below t (max t a) x := by
  rcases le_total t a with h|h
  · rw [max_eq_right h]
    exact ⟨rfl,rfl⟩
  have ht' : 0 < t := by linarith
  have he := (div_le_iff₀ ht').mpr (show a ≤ 1*t by simpa using h)
  simp only [above,below,max_eq_left h,above_cut ht h,Uarea_zero he,Larea_zero he,
    div_self ht'.ne',Uarea_zero le_rfl,Larea_zero le_rfl,and_self]

lemma gap_zero {t a x:ℝ} (ht : 20 ≤ t) (ha : a ≤ x) (hx : x ≤ t) :
    above t a x = 0 ∧ below t a x = 0 := by
  have ht' : 0 < t := by linarith
  have hx' := (div_le_iff₀ ht').mpr (show x ≤ 1*t by simpa using hx)
  have h0 : segment t t x = 0 := by
    unfold segment
    rw [Ioc_eq_empty_of_le (Nat.floor_mono (exp_le_exp.mpr hx))]
    simp
  rw [(gap_cut ht).1,(gap_cut ht).2,max_eq_left (ha.trans hx)]
  simp only [above,below,h0,Uarea_zero hx',Larea_zero hx',div_self ht'.ne',
    Uarea_zero le_rfl,Larea_zero le_rfl,sub_zero,and_self]

lemma atoms_sum (F : ℕ → ℝ) {a b c:ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ d ∈ atoms a c,F d = (∑ d ∈ atoms a b,F d) + ∑ d ∈ atoms b c,F d := by
  have h : atoms a c = atoms a b ∪ atoms b c := by
    ext m
    rw [mem_union,atom_range,atom_range,atom_range]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      rcases le_or_gt (log m) b with hl|hl
      · exact Or.inl ⟨⟨h1,hl⟩,h3⟩
      · exact Or.inr ⟨⟨hl,h2⟩,h3⟩
    · rintro (⟨⟨h1,h2⟩,h3⟩|⟨⟨h1,h2⟩,h3⟩)
      · exact ⟨⟨h1,h2.trans hbc⟩,h3⟩
      · exact ⟨⟨hab.trans_lt h1,h2⟩,h3⟩
  rw [h,sum_union (by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (atom_range.mp h2).1.1.not_ge (atom_range.mp h1).1.2)]

lemma normal_pos (t:ℝ) : 0 < normal t :=
  div_pos (mul_pos (by linarith [log4_bounds.1]) (den_pos _)) (by norm_num)

lemma edge_end {i:ℕ} {t b:ℝ} (ht : 20 ≤ t) (hb : b/t < origin (i+1)) :
    edge t b (i+1-100) = t := by
  have ht' : 0 < t := by linarith
  have he : origin (i+1) ≤ 1+origin (i+1-100) := by
    have h : i+1 ≤ 100+(i+1-100) := by omega
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    unfold origin
    rw [Nat.cast_add (100:ℕ),Nat.cast_ofNat] at h'
    linarith
  unfold edge
  rw [max_eq_left]
  have h := (div_le_iff₀ ht').mp (hb.le.trans he)
  unfold origin at h
  linarith

lemma edge_bounds {t b:ℝ} (ht : 20 ≤ t) {d j:ℕ}
    (hd : d ∈ atoms (edge t b (j+1)) (edge t b j)) :
    origin j ≤ (b-log d)/t ∧ (b-log d)/t < origin (j+1) := by
  have ht' : 0 < t := by linarith
  obtain ⟨h1,h2⟩ := (atom_range.mp hd).1
  unfold edge at h1 h2
  rw [max_lt_iff] at h1
  rw [le_div_iff₀ ht',div_lt_iff₀ ht']
  unfold origin
  rcases le_max_iff.mp h2 with h|h
  · linarith [h1.1]
  · constructor <;> linarith [h1.2]

lemma step_cover {s:ℕ} {t a b:ℝ} {i:ℕ} (ht : 20 ≤ t) (ha : t ≤ a)
    (hab : a ≤ b) (hb : b/t < origin (i+1)) (hw : b-log 4 ≤ a)
    (F : ℝ → ℝ → ℝ)
    (hzero : ∀ c z:ℝ,c ≤ z → z ≤ t → F c z = 0)
    (hstep : ∀ j:ℕ,j < i → ∀ z:ℝ,origin j ≤ z/t → z/t < origin (j+1) →
      ∀ c:ℝ,z-log 4 ≤ c → c ≤ z → F c z ≤ normal t*entry s j) :
    shift F t b a b ≤ normal t*stepCost s (i+1-100) t b := by
  let W (d:ℕ) := coeff t d*F (a-log d) (b-log d)
  have h0 : edge t b 0 ≤ b := by
    unfold edge
    apply max_le (ha.trans hab)
    norm_num
    linarith
  have he : shift F t b a b = ∑ d ∈ atoms t (edge t b 0),W d := by
    change ∑ d ∈ atoms t b,W d = _
    rw [atoms_sum W (show t ≤ edge t b 0 from le_max_left _ _) h0]
    have he' : ∑ d ∈ atoms (edge t b 0) b,W d = 0 := by
      apply sum_eq_zero
      intro d hd
      have hv := (atom_range.mp hd).1.1
      unfold edge at hv
      norm_num at hv
      have hv' := hv.2
      unfold W
      rw [hzero _ _ (by linarith) (by linarith),mul_zero]
    rw [he',add_zero]
  have hh (j:ℕ) (hj : j < i) :
      ∑ d ∈ atoms (edge t b (j+1)) (edge t b j),W d ≤ normal t *
        ((entry s j:ℝ)*K vonMangoldt (edge t b (j+1)) (edge t b j)) := by
    rw [K,weighted,mul_sum,mul_sum]
    apply sum_le_sum
    intro d hd
    have hz := edge_bounds (j:=j) (b:=b) ht hd
    have hc := hstep j hj _ hz.1 hz.2 (a-log d) (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hc (coeff_pos t d)
    have h2 := mul_le_mul_of_nonneg_left (sift_nonneg t d).2
      (show (0:ℝ) ≤ (d:ℝ)⁻¹ by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2
      (mul_nonneg (normal_pos t).le (Nat.cast_nonneg (α:=ℝ) (entry s j)))
    apply h1.trans
    exact h3.trans_eq (by ring)
  have hn (n:ℕ) (hn : n ≤ i) :
      (∑ d ∈ atoms t (edge t b 0),W d) ≤
      (∑ d ∈ atoms t (edge t b n),W d)+normal t*stepCost s n t b := by
    induction n with
    | zero => simp [stepCost]
    | succ n ih =>
      have h := ih (by omega)
      rw [atoms_sum W (show t ≤ edge t b (n+1) from le_max_left _ _) (edges ht b n).1] at h
      rw [stepCost,sum_range_succ]
      unfold stepCost at h
      linarith [hh n (by omega)]
  have h := hn (i+1-100) (by omega)
  rw [edge_end ht hb] at h
  rw [he]
  simpa only [atoms,Ioc_self,sum_empty,zero_add] using h

end H2Proof
end
end

section

noncomputable section
namespace H2Proof
open Finset Real MeasureTheory

lemma sift_short {t a b:ℝ} (ht : 20 ≤ t) (ha : t ≤ a) (hab : a ≤ b)
    (hw : b-log 4 ≤ a) :
    K (siftWeight t) a b-(b-a) ≤ normal t*(t*46421) ∧
    (b-a)-K (siftWeight t) a b ≤ normal t*(t*46176) := by
  have hh := K_short ⟨global_cheb.1,DE.specific_psi⟩ (ht.trans ha) hab (by linarith)
  have h1 : K primeWeight a b ≤ K (siftWeight t) a b := by
    unfold K weighted
    apply sum_le_sum
    intro d hd
    have hd' := (Nat.floor_mono (exp_le_exp.mpr ha)).trans_lt (mem_Ioc.mp hd).1
    exact mul_le_mul_of_nonneg_left ((sift_le t d).resolve_right hd'.not_ge) (by positivity)
  have h2 : K (siftWeight t) a b ≤ K vonMangoldt a b := by
    unfold K weighted
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (sift_nonneg t d).2 (by positivity)
  have hc := mul_le_mul_of_nonneg_left (products.2.2.2 t ht).1
    (show 0 ≤ log 4 by linarith [log4_bounds.1])
  unfold normal
  constructor <;> linarith

lemma shift_sub (f g : ℝ → ℝ → ℝ) (t b a y:ℝ) :
    shift (fun c x => f c x-g c x) t b a y = shift f t b a y-shift g t b a y := by
  simp only [shift,mul_sub,sum_sub_distrib]

lemma moment_sub {f g : ℝ → ℝ} {a b:ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    moment (fun u => f u-g u) a b = moment f a b-moment g a b := by
  rw [moment,moment,moment,intervalIntegral.integral_sub hf hg]
  ring

lemma signed_moments {t a b:ℝ} (ht : 20 ≤ t) (ha : t ≤ a) (hab : a ≤ b) :
    moment (above t a) a b =
      (K (siftWeight t) a b-(b-a))+contrast Uarea t b a b+shift (above t) t b a b ∧
    moment (below t a) a b =
      ((b-a)-K (siftWeight t) a b)-contrast Larea t b a b+shift (below t) t b a b := by
  have h : moment (segment t a) a b =
      K (siftWeight t) a b+shift (segment t) t b a b := discrete_conv ht ha hab
  have he : IntervalIntegrable (segment t a) volume a b := (segment_mono t a).intervalIntegrable
  have hu : above t = fun c x => segment t c x-slab Uarea t c x := rfl
  have hl : below t = fun c x => slab Larea t c x-segment t c x := rfl
  rw [hu,hl,moment_sub he ((slab_cont high_continuous t a).intervalIntegrable _ _),
    moment_sub ((slab_cont low_continuous t a).intervalIntegrable _ _) he,h,
    shift_sub,shift_sub,contrast,contrast]
  constructor <;> ring

lemma shift_steps {t a b:ℝ} {i:ℕ} (ht : 20 ≤ t)
    (ih : ∀ j,j < i → AtStep t j)
    (ha : t ≤ a) (hab : a ≤ b) (hb : b/t < origin (i+1)) (hw : b-log 4 ≤ a) :
    shift (above t) t b a b ≤ normal t*stepCost plusData (i+1-100) t b ∧
    shift (below t) t b a b ≤ normal t*stepCost minusData (i+1-100) t b := by
  have aux (j:ℕ) (hj : j < i) (z:ℝ) (hz : origin j ≤ z/t) (hz' : z/t < origin (j+1))
      (c:ℝ) (h1 : z-log 4 ≤ c) (h2 : c ≤ z) :
      above t c z ≤ normal t*entry plusData j ∧ below t c z ≤ normal t*entry minusData j := by
    rw [(gap_cut ht).1,(gap_cut ht).2]
    have h3 : 1 ≤ z/t := (abc j).1.trans ((abc j).2.1.trans hz)
    have h4 : t ≤ z := by linarith [(le_div_iff₀ (by linarith : 0 < t)).mp h3]
    exact ih j hj z hz hz' (max t c) (le_max_left _ _)
      (h1.trans (le_max_right _ _)) (max_le h4 h2)
  exact ⟨step_cover ht ha hab hb hw _ (fun _ _ h1 h2 => (gap_zero ht h1 h2).1)
      (fun j hj z hz hz' c h1 h2 => (aux j hj z hz hz' c h1 h2).1),
    step_cover ht ha hab hb hw _ (fun _ _ h1 h2 => (gap_zero ht h1 h2).2)
      (fun j hj z hz hz' c h1 h2 => (aux j hj z hz hz' c h1 h2).2)⟩

theorem convolution_bound : ConvolutionBound := by
  intro t ht i hi ih x hx hx' a ha hw hax
  have hp (b:ℝ) (hb : b ∈ Set.Icc a x) :
      moment (above t a) a b ≤ normal t *
        (t*(46421+penalty i)+stepCost plusData (i+1-100) t b) ∧
      moment (below t a) a b ≤ normal t *
        (t*(46176+penalty i)+stepCost minusData (i+1-100) t b) := by
    have hbw : b-log 4 ≤ a := by linarith [hb.2]
    have hb' := (div_le_div_of_nonneg_right hb.2 (by linarith : 0 ≤ t)).trans_lt hx'
    obtain ⟨h1,h2⟩ := signed_moments ht ha hb.1
    obtain ⟨c1,c2⟩ := contrast_step ht ha hb.1 hb.2 hw hx'
    obtain ⟨s1,s2⟩ := shift_steps ht ih ha hb.1 hb' hbw
    obtain ⟨p1,p2⟩ := sift_short ht ha hb.1 hbw
    constructor <;> linarith
  have hu := slab_cont high_continuous t a
  have hl := slab_cont low_continuous t a
  have hr : IntervalIntegrable (segment t a) volume a x := (segment_mono t a).intervalIntegrable
  constructor
  · refine ⟨hr.sub (hu.intervalIntegrable _ _),?_,?_⟩
    · obtain ⟨m,hm⟩ := (isCompact_Icc (a:=a) (b:=x)).bddBelow_image hu.continuousOn
      refine ⟨segment t a x-m,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact sub_le_sub (segment_mono t a hu.2) (hm ⟨u,hu,rfl⟩)
    · intro b hb
      simpa only [Nat.cast_ofNat,penalty] using (hp b hb).1
  · refine ⟨(hl.intervalIntegrable _ _).sub hr,?_,?_⟩
    · obtain ⟨m,hm⟩ := (isCompact_Icc (a:=a) (b:=x)).bddAbove_image hl.continuousOn
      refine ⟨m-segment t a a,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact sub_le_sub (hm ⟨u,hu,rfl⟩) (segment_mono t a hu.1)
    · intro b hb
      simpa only [Nat.cast_ofNat,penalty] using (hp b hb).2

end H2Proof
end

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H2 :=
  H2Proof.from_convolution H2Proof.convolution_bound

end
