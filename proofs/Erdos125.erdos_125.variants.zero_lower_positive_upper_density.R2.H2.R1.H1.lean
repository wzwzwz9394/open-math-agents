import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2_H2_R1

/-!
# Short differences of the base-three and base-four digit sets

We count near-collisions at a variable slope, transfer bounds from small
digit blocks to larger blocks, and average over a finite orbit segment.
The strategy is related to Nazarov, Peres and Shmerkin (arXiv:0905.3850).
We use phases in [0, log 4) with slope exp (-t). The nominal growth factor
ρ = 2 / √3 is strictly larger than one.

* The geometric scale and pair-count estimates lead to a uniform finite
  orbit average of E n bounded by C times ρ^n.
* We bound a shifted strip by four times the central strip via row and
  column counts. Splitting the digits then gives submultiplicativity up
  to the same factor four.
* Iterating over a sufficiently long block, arithmetic-geometric mean
  gives a uniform bound B times ρ^(2k).
* Short differences have identical high digits in both bases. At most
  k/2 + 2 low base-three digits suffice, so doubling the exponent in this
  last estimate still gives the required absolute constant.

The initial digit lemmas through good_card_pow are reproduced from
@justinehler's parent reduction (Git blob 5729b2cc2f7b63af02d9a166dce8db869ba9daa5).
-/
namespace Short125
noncomputable section
open Finset Real
open scoped Classical

def Good (b x : ℕ) : Prop := (Nat.digits b x).toFinset ⊆ {0, 1}

instance (b x : ℕ) : Decidable (Good b x) := by
  unfold Good
  infer_instance

def goodFin (b N : ℕ) : Finset ℕ := (Finset.range N).filter (Good b)

lemma good_zero (b : ℕ) : Good b 0 := by
  simp [Good]

lemma good_iff_div_mod {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    Good b x ↔ (x % b = 0 ∨ x % b = 1) ∧ Good b (x / b) := by
  by_cases hx : x = 0
  · subst hx
    simp [Good]
  · unfold Good
    rw [Nat.digits_def' (by omega) (by omega), List.toFinset_cons, Finset.insert_subset_iff]
    simp

lemma good_div_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k x : ℕ, Good b x → Good b (x / b ^ k)
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
    rw [_root_.pow_succ', ← Nat.div_div_eq_div_mul]
    exact good_div_pow hb k (x / b) ((good_iff_div_mod hb x).mp hx).2

lemma good_mod_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k x : ℕ, Good b x → Good b (x % b ^ k)
  | 0, x, _ => by
    simp only [pow_zero, Nat.mod_one]
    exact good_zero b
  | k + 1, x, hx => by
    have hstep := (good_iff_div_mod hb x).mp hx
    have hpow : b ^ (k + 1) = b * b ^ k := _root_.pow_succ' b k
    have hmod_mod : (x % b ^ (k + 1)) % b = x % b := by
      rw [hpow, mul_comm, Nat.mod_mul_left_mod]
    have hmod_div : (x % b ^ (k + 1)) / b = (x / b) % b ^ k := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [good_iff_div_mod hb, hmod_mod, hmod_div]
    exact ⟨hstep.1, good_mod_pow hb k (x / b) hstep.2⟩

lemma good_max_bound {b : ℕ} (hb : 2 ≤ b) :
    ∀ k x : ℕ, Good b x → x < b ^ k → (b - 1) * x < b ^ k
  | 0, x, _, hlt => by
    rw [pow_zero] at hlt
    have hx : x = 0 := by omega
    subst hx
    simp
  | k + 1, x, hx, hlt => by
    have hstep := (good_iff_div_mod hb x).mp hx
    have hdiv_lt : x / b < b ^ k := by
      rw [_root_.pow_succ'] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    have hih := good_max_bound hb k (x / b) hstep.2 hdiv_lt
    have hmod_le : x % b ≤ 1 := by omega
    have hdm : b * (x / b) + x % b = x := Nat.div_add_mod x b
    have hpow : b ^ (k + 1) = b * b ^ k := _root_.pow_succ' b k
    have hbm1 : (b - 1) + 1 = b := by omega
    have hih1 : (b - 1) * (x / b) + 1 ≤ b ^ k := by omega
    rw [hpow]
    nlinarith

lemma good_card_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, (goodFin b (b ^ k)).card = 2 ^ k
  | 0 => by
    have h0 : goodFin b (b ^ 0) = {0} := by
      ext x
      simp only [pow_zero, goodFin, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · intro h; subst h; exact ⟨by omega, good_zero b⟩
    rw [h0]
    simp
  | k + 1 => by
    have hbij : (goodFin b (b ^ (k + 1))).card =
        ((Finset.univ : Finset (Fin 2)) ×ˢ goodFin b (b ^ k)).card := by
      symm
      refine Finset.card_bij (fun (p : Fin 2 × ℕ) _ => b * p.2 + p.1.val) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
        rcases Finset.mem_filter.mp hp2 with ⟨h2lt, h2good⟩
        rw [Finset.mem_range] at h2lt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : p.1.val < b := by omega
          rw [_root_.pow_succ']
          nlinarith
        · rw [good_iff_div_mod hb]
          have h1 : p.1.val < b := by omega
          have hmod : (b * p.2 + p.1.val) % b = p.1.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          have hdiv : (b * p.2 + p.1.val) / b = p.2 := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
          rw [hmod, hdiv]
          exact ⟨by omega, h2good⟩
      · intro p hp q hq heq
        have hp1 : p.1.val < b := by omega
        have hq1 : q.1.val < b := by omega
        have hmod := congrArg (· % b) heq
        have hdiv := congrArg (· / b) heq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp1, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1] at hmod
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp1, add_zero,
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq1, add_zero] at hdiv
        exact Prod.ext (Fin.ext hmod) hdiv
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hylt, hygood⟩
        rw [Finset.mem_range] at hylt
        have hstep := (good_iff_div_mod hb y).mp hygood
        have hmod_lt : y % b < 2 := by omega
        refine ⟨(⟨y % b, hmod_lt⟩, y / b), ?_, Nat.div_add_mod y b⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hstep.2⟩⟩
        rw [_root_.pow_succ'] at hylt
        exact Nat.div_lt_of_lt_mul hylt
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, good_card_pow hb k, _root_.pow_succ']

def U (q k : ℕ) := goodFin q (q^k)
lemma cardU {q} (hq : 2 ≤ q) (n) : (U q n).card = 2^n := good_card_pow hq n
lemma u_mem {q k x} : x ∈ U q k ↔ x < q^k ∧ Good q x := by simp [U,goodFin]
lemma u_mod {q k x} (hq : 2 ≤ q) (i) (hx : x ∈ U q k) :
    x%q^i ∈ U q i := u_mem.mpr ⟨Nat.mod_lt _ (pow_pos (by omega) _),
      good_mod_pow hq _ _ (u_mem.mp hx).2⟩
lemma u_div {q k i x} (hq : 2 ≤ q) (hx : x ∈ U q (i+k)) :
    x/q^i ∈ U q k := by
  have : 0 < q := by omega
  exact u_mem.mpr ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [mul_comm,←pow_add]; exact (u_mem.mp hx).1), good_div_pow hq _ _ (u_mem.mp hx).2⟩
lemma sep {q n i x y} (hq : 3 ≤ q) (hx : x ∈ U q n) (hy : y ∈ U q n)
    (d : |(x:ℝ) - y| * 2 ≤ (q:ℝ)^i) : x/q^i = y/q^i := by
  have q0 : 0 < q := by omega
  have aux (z) (hz : z ∈ U q n) : 2*(z%q^i)<q^i :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ q - 1 by omega))
      (good_max_bound (by omega : 2 ≤ q) i _ (good_mod_pow (by omega) i _ (u_mem.mp hz).2)
        (Nat.mod_lt _ (by positivity)))
  have xy : x*2 ≤ q^i+y*2 := by exact_mod_cast
    (show (x:ℝ)*2 ≤ (q:ℝ)^i + y*2 by linarith [le_abs_self ((x:ℝ)-y)])
  have yx : y*2 ≤ q^i+x*2 := by exact_mod_cast
    (show (y:ℝ)*2 ≤ (q:ℝ)^i + x*2 by linarith [neg_le_abs ((x:ℝ)-y)])
  have a := Nat.div_add_mod x (q^i)
  have b := Nat.div_add_mod y (q^i)
  rcases lt_trichotomy (x/q^i) (y/q^i) with h|h|h
  · have hh := Nat.mul_le_mul_left (q^i) h
    rw [Nat.mul_succ] at hh
    linarith only [aux x hx,hh,a,b,yx,Nat.zero_le (y%q^i)]
  · exact h
  · have hh := Nat.mul_le_mul_left (q^i) h
    rw [Nat.mul_succ] at hh
    linarith only [aux y hy,hh,a,b,xy,Nat.zero_le (x%q^i)]

abbrev Pt := ℕ × ℕ
abbrev Quad := Pt × Pt
def P (n m : ℕ) := U 3 n ×ˢ U 4 m
lemma Pcard (n m) : (P n m).card = 2^n * 2^m := by
  rw [P,card_product,cardU (by decide),cardU (by decide)]

def mid (t : ℝ) (z : Pt) : ℝ := z.1 - exp (-t) * z.2
def tile (n m : ℕ) (t s : ℝ) :=
  ((P n m) ×ˢ (P n m)).filter fun z => |mid t z.1 - mid t z.2 - s| ≤ 1
def low (n m : ℕ) (z : Pt) : Pt := (z.1 % 3^n,z.2 % 4^m)
def high (n m : ℕ) (z : Pt) : Pt := (z.1 / 3^n,z.2 / 4^m)
lemma low_mem {z n' m'} (n m) (h : z ∈ P n' m') : low n m z ∈ P n m :=
  mem_product.mpr ⟨u_mod (by decide) _ (mem_product.mp h).1,u_mod (by decide) _ (mem_product.mp h).2⟩
lemma high_mem {z n' m' n m} (h : z ∈ P (n+n') (m+m')) : high n m z ∈ P n' m' :=
  mem_product.mpr ⟨u_div (by decide) (mem_product.mp h).1,u_div (by decide) (mem_product.mp h).2⟩
lemma split_inj {n m x y} (l : low n m x = low n m y) (h : high n m x = high n m y) : x = y := by
  obtain ⟨l1,l2⟩ := Prod.mk.inj l
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  ext
  · exact (Nat.div_add_mod x.1 (3^n)).symm.trans (by rw [l1,h1,Nat.div_add_mod])
  · exact (Nat.div_add_mod x.2 (4^m)).symm.trans (by rw [l2,h2,Nat.div_add_mod])

end
end Short125

namespace Short125
noncomputable section
open Finset Real
open scoped Classical

def OK (t : ℝ) : Prop := 0 ≤ t ∧ t < log 4
def len (n : ℕ) (t : ℝ) : ℕ := ⌊(n*log 3+t)/log 4⌋₊
def phase (n : ℕ) (t : ℝ) := n*log 3+t-len n t * log 4
def E (n : ℕ) (t : ℝ) : ℝ := ((tile n (len n t) t 0).card:ℝ) /
  ((2:ℝ)^n * 2^(len n t))
def ρ : ℝ := 2 / √3

lemma lg4 : 0 < log 4 := log_pos (by norm_num)
lemma lg3 : 0 < log 3 := log_pos (by norm_num)
lemma rho_big : 1 < ρ := (lt_div_iff₀ (by positivity : (0:ℝ)<√3)).mpr
  (by rw [one_mul]; exact (sqrt_lt' (by norm_num)).mpr (by norm_num))
lemma rho_pos : 0 < ρ := zero_lt_one.trans rho_big
lemma ok0 : OK 0 := ⟨le_rfl,lg4⟩
lemma energy_nn (n t) : 0 ≤ E n t := by unfold E; positivity
lemma ok_phase (n) {t} (ht : OK t) : OK (phase n t) := by
  have hx := add_nonneg (mul_nonneg (Nat.cast_nonneg n) lg3.le) ht.1
  have h := (le_div_iff₀ lg4).mp (Nat.floor_le (div_nonneg hx lg4.le))
  have g := (div_lt_iff₀ lg4).mp (Nat.lt_floor_add_one ((n*log 3+t)/log 4))
  change (len n t:ℝ)*log 4 ≤ _ at h
  change _ < ((len n t:ℝ)+1)*log 4 at g
  exact ⟨sub_nonneg.mpr h,by unfold phase; linarith⟩
lemma len_eq {n m : ℕ} {t : ℝ} (h : OK (n*log 3+t-m*log 4)) :
    len n t = m := Nat.floor_eq_iff (div_nonneg (by linarith [h.1,mul_nonneg (Nat.cast_nonneg m) lg4.le]) lg4.le) |>.mpr
    ⟨(le_div_iff₀ lg4).mpr (by linarith [h.1]),(div_lt_iff₀ lg4).mpr (by linarith [h.2])⟩
lemma len_add (n r : ℕ) {t} (ht : OK t) :
    len (n+r) t = len n t + len r (phase n t) := by
  apply len_eq
  convert ok_phase r (ok_phase n ht) using 1
  unfold phase
  push_cast
  ring
lemma phase_add (n r : ℕ) {t} (ht : OK t) :
    phase (n+r) t = phase r (phase n t) := by
  unfold phase
  rw [len_add n r ht]
  unfold phase
  push_cast
  ring
lemma phase0 (t) (ht : OK t) : phase 0 t = t := by
  rw [phase,len_eq (m:=0) (by simpa using ht)]
  simp
lemma scale (n : ℕ) (t) :
    (3:ℝ)^n * exp (-phase n t) = exp (-t)*4^len n t := by
  have h3 : (3:ℝ)^n = exp (n*log 3) := by rw [exp_nat_mul,exp_log (by norm_num)]
  have h4 : (4:ℝ)^len n t = exp (len n t*log 4) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [h3,h4,←exp_add,←exp_add]
  unfold phase
  congr 1;ring

lemma exp_range {t} (ht : OK t) : 1 / 4 ≤ exp (-t) ∧ exp (-t) ≤ 1 := by
  refine ⟨?_, exp_le_one_iff.mpr (by linarith [ht.1])⟩
  rw [one_div,← exp_log (by norm_num : (0:ℝ) < 4),← exp_neg]
  exact exp_le_exp.mpr (by linarith [ht.2])

lemma scale_bounds (n) {t} (ht : OK t) :
    (3:ℝ)^n ≤ 4 * 4^(len n t) ∧ (4:ℝ)^len n t ≤ 4 * 3^n := by
  have g := scale n t
  obtain ⟨l,u⟩ := exp_range ht
  obtain ⟨l',u'⟩ := exp_range (ok_phase n ht)
  constructor
  · linarith only [g,mul_le_mul_of_nonneg_left l' (show 0 ≤ (3:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_right u (show 0 ≤ (4:ℝ)^len n t by positivity)]
  · linarith only [g,mul_le_mul_of_nonneg_left u' (show 0 ≤ (3:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_right l (show 0 ≤ (4:ℝ)^len n t by positivity)]
lemma len_cases (n) {t} (ht : OK t) :
    len n t = len n 0 ∨ len n t = len n 0 + 1 := by
  have a := ok_phase n ok0
  have b := ok_phase n ht
  rcases lt_trichotomy (len n t) (len n 0) with h|h|h
  · have z := mul_le_mul_of_nonneg_right
      (show (len n t:ℝ)+1 ≤ len n 0 by exact_mod_cast h) lg4.le
    have g := a.1; have k := b.2; unfold phase at g k
    exfalso; linarith [ht.1]
  · exact .inl h
  · right; by_contra bad
    have z := mul_le_mul_of_nonneg_right
      (show (len n 0:ℝ)+2 ≤ len n t by exact_mod_cast (by omega : len n 0+2≤len n t)) lg4.le
    have g := a.2; have k := b.1; unfold phase at g k
    linarith [ht.2]

lemma rho_compare (n) {t} (ht : OK t) :
    (3:ℝ)^n * ρ^n ≤ 2 * (2^n * 2^(len n t)) ∧
    (2:ℝ)^n * 2^(len n t) ≤ 2 * (3^n * ρ^n) := by
  have h3 : (3:ℝ)^n * ρ^n = 2^n * (√3)^n := by
    rw [←mul_pow,←mul_pow,ρ,show (3:ℝ)*(2/√3)=2*√3 by
      field_simp; nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]]
  obtain ⟨g,h⟩ := scale_bounds n ht
  have a : (√3:ℝ)^n ≤ 2 * 2^(len n t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_right_comm,sq_sqrt (by norm_num),mul_pow,pow_right_comm (2:ℝ) (len n t)]
    norm_num; exact g
  have b : (2:ℝ)^len n t ≤ 2 * (√3)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_right_comm,mul_pow,pow_right_comm (√3:ℝ) n,sq_sqrt (by norm_num)]
    norm_num; exact h
  rw [h3]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2^n by positivity)],
    by linarith only [mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^n by positivity)]⟩

lemma near_card (n m j : ℕ) (S : Finset Quad) (h : ∀ z ∈ S,
    z ∈ P n m ×ˢ P n m ∧ |(z.1.1:ℝ)-z.2.1| ≤ 2*3^j ∧ |(z.1.2:ℝ)-z.2.2| ≤ 2*3^j) :
    (S.card:ℝ) ≤ 128 * (2^n * 2^m) * (3^j * ρ^j) := by
  let l := len j 0
  have hh (z : Quad) (hz : z ∈ S) : high (j+2) (l+2) z.1 = high (j+2) (l+2) z.2 := by
    obtain ⟨hp,hx,hy⟩ := h z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp ha
    obtain ⟨h3,h4⟩ := mem_product.mp hb
    have g : (3:ℝ)^j ≤ 4 * 4^l := (scale_bounds j ok0).1
    exact Prod.ext (sep (by decide) h1 h3 (by rw [pow_add]; push_cast; linarith [abs_nonneg ((z.1.1:ℝ)-z.2.1)]))
      (sep (by decide) h2 h4 (by rw [pow_add]; push_cast; linarith))
  have hi : S.card ≤ ((P n m) ×ˢ P (j+2) (l+2)).card := by
    refine card_le_card_of_injOn (fun z => (z.1,low (j+2) (l+2) z.2)) (fun z hz =>
      mem_product.mpr ⟨(mem_product.mp (h z hz).1).1,
        low_mem _ _ (mem_product.mp (h z hz).1).2⟩) ?_
    intro z hz w hw e
    obtain ⟨g,k⟩ := Prod.mk.inj e
    exact Prod.ext g (split_inj k ((hh z hz).symm.trans
      ((congrArg (high (j+2) (l+2)) g).trans (hh w hw))))
  rw [card_product,Pcard,Pcard] at hi
  have hlo : (S.card:ℝ) ≤ (2^n * 2^m) * (2^(j+2)*2^(l+2)) := by exact_mod_cast hi
  have hρ : (2:ℝ)^j * 2^l ≤ 2 * (3^j * ρ^j) := (rho_compare j ok0).2
  simp only [pow_add] at hlo
  linarith only [hlo,mul_le_mul_of_nonneg_left hρ (show (0:ℝ) ≤ 2^n*2^m by positivity),
    Nat.cast_nonneg (α:=ℝ) S.card]

/-
# A uniform finite orbit average for the base-three and base-four digit sets

A first return below any sufficiently small tolerance gives an arbitrarily
long orbit whose distinct points are separated by half the mean spacing.
-/

private lemma log_ratio_ne {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (z : ℤ) :
    (d:ℝ) * (n * log 3 / log 4) ≠ z := by
  intro hz
  have eq : (↑(d*n) : ℝ) * log 3 = z * log 4 := by
    rw [mul_div_assoc'] at hz
    rw [Nat.cast_mul, mul_assoc]; exact (div_eq_iff lg4.ne').mp hz
  have hz₀ : 0 ≤ z := by
    have : 0 ≤ (z : ℝ) := nonneg_of_mul_nonneg_left
      (eq ▸ mul_nonneg (Nat.cast_nonneg (d*n)) lg3.le) lg4
    exact_mod_cast this
  lift z to ℕ using hz₀
  push_cast at eq
  rw [← Nat.cast_mul] at eq
  have h := congrArg exp eq
  rw [exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num)] at h
  have h' : (3:ℕ)^(d*n) = 4^z := by exact_mod_cast h
  have hd' : (3:ℕ) ∣ 4^z := h' ▸ dvd_pow_self 3 (Nat.mul_pos hd hn).ne'
  have := Nat.prime_three.dvd_of_dvd_pow hd'
  norm_num at this

private lemma orbit_det {θ : ℝ} {d L : ℕ} {p z : ℤ} (hd : d < L)
    (h : |(L:ℝ)*θ-p| < |(d:ℝ)*θ-z|) :
    (1:ℝ) ≤ 2*L*|(d:ℝ)*θ-z| := by
  let a : ℤ := L*z-d*p
  have eq : (a : ℝ) = (d:ℝ)*(L*θ-p) - L*(d*θ-z) := by
    unfold a
    push_cast
    ring
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h1 : (d:ℝ)*|L*θ-p| < (L:ℝ)*|d*θ-z| :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (d:ℝ) ≤ L by exact_mod_cast hd.le) (abs_nonneg _))
      (mul_lt_mul_of_pos_left h hL)
  have ha : a ≠ 0 := by
    intro bad
    rw [bad,Int.cast_zero,eq_comm,sub_eq_zero] at eq
    apply h1.ne
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      abs_of_nonneg hL.le] using congrArg abs eq
  calc
    (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
    _ = |(d:ℝ)*(L*θ-p)-L*(d*θ-z)| := by rw [eq]
    _ ≤ |(d:ℝ)*(L*θ-p)| + |(L:ℝ)*(d*θ-z)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg d),abs_of_nonneg hL.le]
      linarith

def Spread (n L : ℕ) : Prop :=
  ∀ t : ℝ, ∀ i j : ℕ, i < j → j < L →
    log 4 ≤ 2 * L * |phase (j*n) t - phase (i*n) t|

lemma spread_exists {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    ∃ L : ℕ, B < L ∧ Spread n L := by
  let θ := (n:ℝ)*log 3/log 4
  let e := fun d : ℕ ↦ |(d:ℝ)*θ - round ((d:ℝ)*θ)|
  obtain ⟨b,hb,hmin⟩ := exists_min_image (Icc 1 B) e
    ⟨1,mem_Icc.mpr ⟨le_rfl,hB⟩⟩
  have he : 0 < e b := abs_pos.mpr (sub_ne_zero.mpr
    (log_ratio_ne hn (mem_Icc.mp hb).1 _))
  obtain ⟨N,hN⟩ := exists_nat_gt (1/e b)
  have hN' : 0 < N := by
    have : (0:ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have ret : ∃ d : ℕ, 0 < d ∧ e d < e b := by
    obtain ⟨d,hd,_,h⟩ := Real.exists_nat_abs_mul_sub_round_le θ hN'
    refine ⟨d,hd,h.trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ he).mp hN
    linarith
  let L := Nat.find ret
  have hL : 0 < L ∧ e L < e b := Nat.find_spec ret
  refine ⟨L, ?_, ?_⟩
  · by_contra! bad
    exact hL.2.not_ge (hmin L (mem_Icc.mpr ⟨hL.1,bad⟩))
  intro t i j hij hj
  let d := j-i
  let z : ℤ := (len (j*n) t : ℤ) - len (i*n) t
  have hd : d < L := by unfold d; omega
  have he' : e b ≤ e d := by
    by_contra! h
    exact hd.not_ge (Nat.find_min' ret ⟨by unfold d; omega,h⟩)
  have hdet := orbit_det (θ:=θ) (p:=round ((L:ℝ)*θ)) (z:=z) hd
    (hL.2.trans_le (he'.trans (round_le _ _)))
  have eq : phase (j*n) t - phase (i*n) t = ((d:ℝ)*θ-z)*log 4 := by
    unfold phase d θ z
    rw [Nat.cast_sub hij.le]
    push_cast
    field_simp [lg4.ne']
    ring
  rw [eq,abs_mul,abs_of_pos lg4,← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hdet lg4.le

/- Uniform occupancy of a narrow strip of slopes. -/

private lemma exp_diff {s t : ℝ} (hs : OK s) (ht : OK t) :
    |s-t| ≤ 4 * |exp (-s) - exp (-t)| := by
  have aux {a b : ℝ} (ha : OK a) (hle : b ≤ a) :
      a-b ≤ 4 * (exp (-b)-exp (-a)) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
    rw [← exp_add,show -a + (a-b) = -b by ring] at h
    have hlo := mul_le_mul_of_nonneg_right (exp_range ha).1 (sub_nonneg.mpr hle)
    linarith only [h,hlo]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [aux ht h, le_abs_self (exp (-s)-exp (-t))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [aux hs h, neg_le_abs (exp (-s)-exp (-t))]

private lemma strip_diff {s t w y : ℝ} (hs : OK s) (ht : OK t)
    (a : |w-exp (-s)*y| ≤ 1) (b : |w-exp (-t)*y| ≤ 1) :
    |s-t| * |y| ≤ 8 := by
  have h : |exp (-s)*y - exp (-t)*y| ≤ 2 := by
    rw [abs_le] at *
    constructor <;> linarith
  rw [← sub_mul,abs_mul] at h
  linarith only [mul_le_mul_of_nonneg_right (exp_diff hs ht) (abs_nonneg y),h]

private lemma pack {s : Finset ℕ} (f : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → 1 ≤ |f i - f j|)
    (b : ∀ i ∈ s, ∀ j ∈ s, f i - f j ≤ D) :
    (s.card : ℝ) ≤ D + 1 := by
  rcases s.eq_empty_or_nonempty with h0|h0
  · simpa [h0] using (show (0:ℝ) ≤ D+1 by linarith)
  obtain ⟨x,hx,hmin⟩ := s.exists_min_image f h0
  let code := fun i => ⌊f i - f x⌋₊
  have bounds (i) (hi : i ∈ s) : (code i : ℝ) ≤ f i - f x ∧ f i - f x < (code i : ℝ) + 1 :=
    ⟨Nat.floor_le (sub_nonneg.mpr (hmin i hi)),Nat.lt_floor_add_one _⟩
  have hcard : s.card ≤ (range (⌊D⌋₊+1)).card := by
    apply card_le_card_of_injOn code
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (b i hi x hx)))
    intro i hi j hj eq
    by_contra hne
    have h1 : 1 ≤ |f i-f j| := by
      rcases lt_or_gt_of_ne hne with hij|hij
      · exact h i hi j hj hij
      · rw [abs_sub_comm]; exact h j hj i hi hij
    have c := bounds i hi
    have d := bounds j hj
    rw [eq] at c
    have := abs_lt.mpr (show -(1:ℝ) < f i-f j ∧ f i-f j < 1 by constructor <;> linarith)
    exact h1.not_gt this
  rw [card_range] at hcard
  exact (show (s.card : ℝ) ≤ ⌊D⌋₊ + (1:ℝ) by exact_mod_cast hcard).trans
    (add_le_add_left (Nat.floor_le hD) _)

def stripConst : ℝ := 1 + 48 / log 4

lemma stripConst_pos : 0 < stripConst := by
  have := lg4; unfold stripConst; positivity

lemma strip_count {n L j : ℕ} {t w y : ℝ} (ht : OK t) (hs : Spread n L)
    (hj : (3:ℝ)^j ≤ L) (hy : j = 0 ∨ (3:ℝ)^j ≤ 3*|y|)
    (S : Finset ℕ) (h : ∀ i ∈ S,
      i < L ∧ |w-exp (-phase (i*n) t)*y| ≤ 1) :
    (S.card : ℝ) * 3^j ≤ L * stripConst := by
  let f := fun i => phase (i*n) t
  have sep : ∀ i ∈ S, ∀ l ∈ S, i < l →
      1 ≤ |2 * (L:ℝ) * f i / log 4 - 2 * (L:ℝ) * f l / log 4| := by
    intro i _ l hl hil
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos lg4,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*L),
      le_div_iff₀ lg4,one_mul,abs_sub_comm]
    exact hs t i l hil (h l hl).1
  have diam : ∀ i ∈ S, ∀ l ∈ S,
      2 * (L:ℝ) * f i / log 4 - 2 * (L:ℝ) * f l / log 4 ≤
      (2 * (L:ℝ) * 24) / (log 4 * 3^j) := by
    intro i hi l hl
    have d : |f i - f l| * 3^j ≤ 24 := by
      rcases hy with rfl|hy
      · rw [pow_zero,mul_one,abs_le]
        have a : OK (f i) := ok_phase _ ht
        have b : OK (f l) := ok_phase _ ht
        have := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
        constructor <;> linarith [a.1,a.2,b.1,b.2]
      · have e : |f i-f l| * |y| ≤ 8 :=
          strip_diff (ok_phase _ ht) (ok_phase _ ht) (h i hi).2 (h l hl).2
        linarith only [e,mul_le_mul_of_nonneg_left hy (abs_nonneg (f i-f l))]
    rw [← sub_div,← mul_sub,← div_div,le_div_iff₀ (by positivity : (0:ℝ)<3^j)]
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right lg4,mul_assoc (2*(L:ℝ)) (f i-f l)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans d
  have a := pack (fun i => 2 * (L:ℝ) * f i / log 4)
    (by have := lg4; positivity : 0 ≤ (2 * (L:ℝ) * 24) / (log 4 * 3^j)) sep diam
  refine (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 3^j)).trans ?_
  rw [add_mul,one_mul,← div_div,div_mul_cancel₀ _ (by positivity : (3:ℝ)^j ≠ 0)]
  unfold stripConst
  exact (add_le_add_right hj (2 * (L:ℝ) * 24 / log 4)).trans_eq (by ring)

/- Covered differences on ternary shells. -/

def dx125 (z : Quad) : ℝ := z.1.1 - (z.2.1:ℝ)
def dy125 (z : Quad) : ℝ := z.1.2 - (z.2.2:ℝ)

def shell125 (n m j : ℕ) : Finset Quad :=
  ((P n m) ×ˢ P n m).filter fun z => |dx125 z| ≤ 2*3^j ∧ |dy125 z| ≤ 3^j ∧
    (j = 0 ∨ (3:ℝ)^j ≤ 3 * |dy125 z|)

def hit125 (t : ℝ) (z : Quad) : ℝ :=
  if |dx125 z - exp (-t)*dy125 z| ≤ 1 then 1 else 0

lemma hit125_nn (t : ℝ) (z : Quad) : 0 ≤ hit125 t z := by
  unfold hit125; split <;> norm_num

lemma shell125_card (n m j : ℕ) :
    ((shell125 n m j).card:ℝ) ≤ 128 * (2^n * 2^m) * (3^j * ρ^j) := by
  refine near_card n m j _ ?_
  intro z hz
  obtain ⟨p,hx,hy,_⟩ := mem_filter.mp hz
  exact ⟨p,hx,hy.trans (by linarith [abs_nonneg (dy125 z)])⟩

private lemma shell125_hit {n m : ℕ} {t : ℝ} (ht : OK t) (hm : len n t = m)
    (z : Quad) (hz : z ∈ tile n m t 0) :
    ∃ j ∈ range (n+3), z ∈ shell125 n m j ∧ hit125 t z = 1 := by
  obtain ⟨h,hz⟩ := mem_filter.mp hz
  have hy : |dy125 z| ≤ (3:ℝ)^(n+2) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have b₁ : (z.1.2:ℝ) < (4:ℝ)^m := by
      exact_mod_cast (u_mem.mp (mem_product.mp h₁).2).1
    have b₂ : (z.2.2:ℝ) < (4:ℝ)^m := by
      exact_mod_cast (u_mem.mp (mem_product.mp h₂).2).1
    have b₃ := (scale_bounds n ht).2
    rw [hm] at b₃
    rw [dy125,abs_le,pow_add]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) z.1.2, Nat.cast_nonneg (α:=ℝ) z.2.2]
  have hstrip : |dx125 z-exp (-t)*dy125 z| ≤ 1 := by
    convert hz using 2
    unfold dx125 dy125 mid
    ring
  have ex : ∃ j : ℕ, |dy125 z| ≤ (3:ℝ)^j := ⟨_,hy⟩
  let j := Nat.find ex
  have hj : j ≤ n+2 := Nat.find_min' ex hy
  have hle : |dy125 z| ≤ (3:ℝ)^j := Nat.find_spec ex
  refine ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨h,?_,hle,?_⟩,if_pos hstrip⟩
  · have he : |exp (-t)*dy125 z| ≤ |dy125 z| := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (exp_range ht).2
    have h3 : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
    have t₁ := abs_sub_abs_le_abs_sub (dx125 z) (exp (-t)*dy125 z)
    linarith
  · by_cases hj0 : j = 0
    · exact .inl hj0
    right
    have hlt : (3:ℝ)^(j-1) < |dy125 z| := lt_of_not_ge
      (fun bad => (show j-1 < j by omega).not_ge (Nat.find_min' ex bad))
    rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),pow_succ]
    linarith

def band125 (n m : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ range (n+3), ∑ z ∈ shell125 n m j, hit125 t z) / (2^n*2^m)

lemma band125_nn (n m : ℕ) (t : ℝ) : 0 ≤ band125 n m t :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit125_nn _ _) (by positivity)

private lemma band125_upper {n m : ℕ} {t : ℝ} (ht : OK t) (hm : len n t = m) :
    E n t ≤ band125 n m t := by
  unfold E band125
  rw [hm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let R := range (n+3)
  let S := (P n m) ×ˢ P n m
  let f := fun j z => if z ∈ shell125 n m j then hit125 t z else 0
  have nn (j z) : 0 ≤ f j z := by unfold f; split; exact hit125_nn _ _; exact le_rfl
  calc
    ((tile n m t 0).card : ℝ) = ∑ _ ∈ tile n m t 0, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ tile n m t 0, ∑ j ∈ R, f j z := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨j,hj,hz',hone⟩ := shell125_hit ht hm z hz
      have hfj : f j z = 1 := by simp [f,hz',hone]
      exact hfj.ge.trans (single_le_sum (f:=fun l => f l z) (fun l _ => nn l z) hj)
    _ ≤ ∑ z ∈ S, ∑ j ∈ R, f j z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => sum_nonneg fun j _ => nn j z)
    _ = ∑ j ∈ range (n+3), ∑ z ∈ shell125 n m j, hit125 t z := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hsub : shell125 n m j ⊆ S := filter_subset _ _
      unfold f
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]

private lemma shell125_sum {n L j : ℕ} {t : ℝ} (ht : OK t) (hs : Spread n L)
    (hj : (3:ℝ)^j ≤ L) (m : ℕ) :
    (∑ i ∈ range L, ∑ z ∈ shell125 n m j, hit125 (phase (i*n) t) z) ≤
      128 * (2^n * 2^m) * (L * stripConst) * ρ^j := by
  have hc := stripConst_pos
  have h3 : (0:ℝ) < 3^j := by positivity
  rw [sum_comm]
  calc
    (∑ z ∈ shell125 n m j, ∑ i ∈ range L, hit125 (phase (i*n) t) z)
        ≤ ∑ _ ∈ shell125 n m j, L * stripConst / 3^j := by
      refine sum_le_sum fun z hz => ?_
      have hy := (mem_filter.mp hz).2.2.2
      unfold hit125
      rw [sum_boole,le_div_iff₀ h3]
      apply strip_count ht hs hj hy
      exact fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    _ = ((shell125 n m j).card:ℝ) * (L * stripConst / 3^j) := by simp
    _ ≤ 128 * (2^n * 2^m) * (3^j * ρ^j) * (L * stripConst / 3^j) :=
      mul_le_mul_of_nonneg_right (shell125_card n m j) (by positivity)
    _ = _ := by field_simp

private def aveFactor : ℝ := 128 * stripConst * (ρ^3/(ρ-1))

private lemma band125_sum {n L : ℕ} {t : ℝ} (ht : OK t) (hs : Spread n L)
    (hL : 3^(n+2) < L) (m : ℕ) :
    (∑ i ∈ range L, band125 n m (phase (i*n) t)) ≤ L * aveFactor * ρ^n := by
  have hρ := rho_pos
  have hc := stripConst_pos
  have h2 : 0 < (2:ℝ)^n * 2^m := by positivity
  have geo : ∑ j ∈ range (n+3), ρ^j ≤ (ρ^3/(ρ-1))*ρ^n := by
    rw [geom_sum_eq rho_big.ne',div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr rho_big.le)
    rw [pow_add,mul_comm (ρ^3)]
    linarith
  unfold band125
  rw [← sum_div, sum_comm, div_le_iff₀ h2]
  calc
    _ ≤ ∑ j ∈ range (n+3), 128 * (2^n * 2^m) * ((L:ℝ) * stripConst) * ρ^j := by
      apply sum_le_sum
      intro j hj
      have hle : j ≤ n+2 := by have := mem_range.mp hj; omega
      have hx : 3^j ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 3) hle).trans hL.le
      exact shell125_sum ht hs (by exact_mod_cast hx) m
    _ = (128 * (2^n * 2^m) * ((L:ℝ) * stripConst)) * ∑ j ∈ range (n+3), ρ^j :=
      (mul_sum _ _ _).symm
    _ ≤ (128 * (2^n * 2^m) * ((L:ℝ) * stripConst)) * ((ρ^3/(ρ-1))*ρ^n) :=
      mul_le_mul_of_nonneg_left geo (by positivity)
    _ = _ := by unfold aveFactor; ring

theorem average : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℝ, OK t →
      (∑ j ∈ range L, E n (phase (j*n) t)) ≤ L * C * ρ^n := by
  refine ⟨max 1 (2 * aveFactor),le_max_left _ _,?_⟩
  intro n hn
  obtain ⟨L,hL,hs⟩ := spread_exists (n:=n) (B:=3^(n+2)) (by omega) (by positivity)
  refine ⟨L,(Nat.zero_le _).trans_lt hL,?_⟩
  intro t ht
  let m := len n 0
  have upper (j : ℕ) : E n (phase (j*n) t) ≤
      band125 n m (phase (j*n) t) + band125 n (m+1) (phase (j*n) t) := by
    have hj := ok_phase (j*n) ht
    rcases len_cases n hj with h|h
    · exact (band125_upper hj h).trans (le_add_of_nonneg_right (band125_nn _ _ _))
    · exact (band125_upper hj h).trans (le_add_of_nonneg_left (band125_nn _ _ _))
  have hρ := rho_pos
  calc
    _ ≤ ∑ j ∈ range L, (band125 n m (phase (j*n) t) +
        band125 n (m+1) (phase (j*n) t)) := sum_le_sum fun j _ => upper j
    _ ≤ L * aveFactor * ρ^n + L * aveFactor * ρ^n := by
      rw [sum_add_distrib]
      exact add_le_add (band125_sum ht hs hL _) (band125_sum ht hs hL _)
    _ = L * (2 * aveFactor) * ρ^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)) (by positivity)

lemma fibres {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β) (N : ℕ)
    (ht : ∀ a ∈ s, f a ∈ t) (h : ∀ b ∈ t, (s.filter (fun a => f a = b)).card ≤ N) :
    s.card ≤ t.card * N := by
  rw [card_eq_sum_card_fiberwise (f:=f) ht]
  simpa using sum_le_sum h

lemma cover2 {α : Type} {s r t : Finset α} (h : ∀ a ∈ s, a ∈ r ∨ a ∈ t) :
    s.card ≤ r.card + t.card :=
  (card_le_card (show s ⊆ r ∪ t from fun a ha => mem_union.mpr (h a ha))).trans
    (card_union_le ..)

def out (S : Finset Quad) (u : Pt) := S.filter (fun z => z.1=u)
def inc (S : Finset Quad) (u : Pt) := S.filter (fun z => z.2=u)

lemma half_bound (n m : ℕ) (t a : ℝ) (S : Finset Quad) (h : ∀ z ∈ S,
    z ∈ P n m ×ˢ P n m ∧ a ≤ mid t z.1 - mid t z.2 ∧ mid t z.1 - mid t z.2 ≤ a+1) :
    S.card ≤ 2 * (tile n m t 0).card := by
  let D := tile n m t 0
  have hc (z) (hz : z ∈ S) :
      (out S z.1).card ≤ (out D z.1).card ∨ (inc S z.2).card ≤ (out D z.2).card := by
    have k : (inc S z.2).card ≤ (out D z.1).card := by
      refine card_le_card_of_injOn (fun w => (z.1,w.1)) ?_ ?_
      · intro w hw
        obtain ⟨hw,e⟩ := mem_filter.mp hw
        obtain ⟨g,l,r⟩ := h w hw
        obtain ⟨g',l',r'⟩ := h z hz
        rw [e] at l r
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨(mem_product.mp g').1,(mem_product.mp g).1⟩,abs_le.mpr
            ⟨by dsimp;linarith,by dsimp;linarith⟩⟩,rfl⟩
      · intro w hw v hv e
        exact Prod.ext (Prod.mk.inj e).2
          ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
    have l : (out S z.1).card ≤ (out D z.2).card := by
      refine card_le_card_of_injOn (fun w => (z.2,w.2)) ?_ ?_
      · intro w hw
        obtain ⟨hw,e⟩ := mem_filter.mp hw
        obtain ⟨g,l,r⟩ := h w hw
        obtain ⟨g',l',r'⟩ := h z hz
        rw [e] at l r
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨(mem_product.mp g').2,(mem_product.mp g).2⟩,abs_le.mpr
            ⟨by dsimp;linarith,by dsimp;linarith⟩⟩,rfl⟩
      · intro w hw v hv e
        exact Prod.ext ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) (Prod.mk.inj e).2
    omega
  let A := S.filter fun z => (out S z.1).card ≤ (out D z.1).card
  let B := S.filter fun z => (inc S z.2).card ≤ (out D z.2).card
  have ds : D.card = ∑ u ∈ P n m, (out D u).card :=
    (card_eq_sum_card_fiberwise (s:=D) (t:=P n m) (f:=Prod.fst) (fun _ h =>
      (mem_product.mp (mem_filter.mp h).1).1))
  have ac : A.card ≤ D.card := by
    rw [ds,card_eq_sum_card_fiberwise (s:=A) (t:=P n m) (f:=Prod.fst)
      (fun z h' => (mem_product.mp (h z (mem_filter.mp h').1).1).1)]
    apply sum_le_sum
    intro u _
    by_cases g : (out S u).card ≤ (out D u).card
    · exact (card_le_card (show out A u ⊆ out S u from filter_subset_filter _ (filter_subset ..))).trans g
    · have e : out A u = ∅ := eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨r,s⟩ := mem_filter.mp hz
        exact g (s ▸ (mem_filter.mp r).2)
      exact (show (out A u).card ≤ _ by rw [e,card_empty];exact Nat.zero_le _)
  have bc : B.card ≤ D.card := by
    rw [ds,card_eq_sum_card_fiberwise (s:=B) (t:=P n m) (f:=Prod.snd)
      (fun z h' => (mem_product.mp (h z (mem_filter.mp h').1).1).2)]
    apply sum_le_sum
    intro u _
    by_cases g : (inc S u).card ≤ (out D u).card
    · exact (card_le_card (show inc B u ⊆ inc S u from filter_subset_filter _ (filter_subset ..))).trans g
    · have e : inc B u = ∅ := eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨r,s⟩ := mem_filter.mp hz
        exact g (s ▸ (mem_filter.mp r).2)
      exact (show (inc B u).card ≤ _ by rw [e,card_empty];exact Nat.zero_le _)
  have ab : S.card ≤ A.card+B.card := cover2 (fun z hz =>
    (hc z hz).imp (fun k => mem_filter.mpr ⟨hz,k⟩) (fun k => mem_filter.mpr ⟨hz,k⟩))
  exact ab.trans ((add_le_add ac bc).trans_eq (two_mul D.card).symm)

lemma tile_bound (n m t s) : (tile n m t s).card ≤ 4 * (tile n m t 0).card := by
  let A (r : ℝ) := ((P n m) ×ˢ (P n m)).filter (fun z =>
    r ≤ mid t z.1 - mid t z.2 ∧ mid t z.1 - mid t z.2 ≤ r+1)
  have g (r) := half_bound n m t r (A r) (fun _ h => mem_filter.mp h)
  have h : (tile n m t s).card ≤ (A (s-1)).card + (A s).card := by
    apply cover2
    intro z hz
    obtain ⟨h,g⟩ := mem_filter.mp hz
    obtain ⟨l,u⟩ := abs_le.mp g
    rcases le_total (mid t z.1 - mid t z.2) s with e|e
    · exact .inl (mem_filter.mpr ⟨h,by linarith,by linarith⟩)
    · exact .inr (mem_filter.mpr ⟨h,e,by linarith⟩)
  linarith [g (s-1),g s]

lemma split_mid (n) (t) (z) :
    mid t z = mid t (low n (len n t) z) + (3:ℝ)^n * mid (phase n t) (high n (len n t) z) := by
  let m := len n t
  have a : (z.1:ℝ) = 3^n * (↑(z.1 / 3^n):ℝ) + ↑(z.1 % 3^n) := by
    exact_mod_cast (Nat.div_add_mod z.1 (3^n)).symm
  have b : (z.2:ℝ) = 4^m * (↑(z.2 / 4^m):ℝ) + ↑(z.2 % 4^m) := by
    exact_mod_cast (Nat.div_add_mod z.2 (4^m)).symm
  dsimp only [mid,low,high]
  dsimp [m] at b
  linarith only [a,congrArg (fun x => exp (-t)*x) b,
    congrArg (fun x => x * (↑(z.2/4^len n t):ℝ)) (scale n t)]

lemma mid_bounds {z n t} (ht : OK t) (h : z ∈ P n (len n t)) :
    -(3:ℝ)^n/3 ≤ mid t z ∧ mid t z ≤ 3^n/2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨lx,gx⟩ := u_mem.mp hx
  obtain ⟨ly,gy⟩ := u_mem.mp hy
  have a : 2*(z.1:ℝ) < 3^n := by exact_mod_cast good_max_bound (by decide : 2 ≤ 3) n _ gx lx
  have b : 3*(z.2:ℝ) < 4^len n t := by
    exact_mod_cast good_max_bound (by decide : 2 ≤ 4) _ _ gy ly
  have c := (scale n t).symm.trans_le (mul_le_of_le_one_right (by positivity)
    (exp_range (ok_phase n ht)).2)
  unfold mid
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left b.le (exp_pos (-t)).le,
      c,Nat.cast_nonneg (α:=ℝ) z.1],
    by linarith [show 0 ≤ exp (-t) * (z.2:ℝ) by positivity]⟩

def highQ (n m : ℕ) (z : Quad) : Quad := (high n m z.1,high n m z.2)
def lowQ (n m : ℕ) (z : Quad) : Quad := (low n m z.1,low n m z.2)
lemma splitQ {n m z w} (l : lowQ n m z = lowQ n m w) (h : highQ n m z = highQ n m w) :
    z = w := Prod.ext (split_inj (Prod.mk.inj l).1 (Prod.mk.inj h).1)
      (split_inj (Prod.mk.inj l).2 (Prod.mk.inj h).2)

lemma card_step {n t} (hn : 2 ≤ n) (ht : OK t) (r : ℕ) :
    (tile (n+r) (len (n+r) t) t 0).card ≤
      (tile r (len r (phase n t)) (phase n t) 0).card *
      (4 * (tile n (len n t) t 0).card) := by
  let m := len n t
  let v := phase n t
  rw [len_add n r ht]
  have aux (z : Quad) (hz : z ∈ tile (n+r) (m+len r v) t 0) :
      |mid t (low n m z.1) - mid t (low n m z.2) +
        (3:ℝ)^n * (mid v (high n m z.1)-mid v (high n m z.2))| ≤ 1 := by
    have h := (mem_filter.mp hz).2
    rw [sub_zero,split_mid n t z.1,split_mid n t z.2] at h
    convert h using 2
    dsimp [m,v]
    ring
  apply fibres _ _ (highQ n m)
  · intro z hz
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
    have l := mid_bounds ht (low_mem n m a)
    have u := mid_bounds ht (low_mem n m b)
    have p := pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) hn
    obtain ⟨g,k⟩ := abs_le.mp (aux z hz)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨high_mem a,high_mem b⟩,?_⟩
    change |mid v (high n m z.1)-mid v (high n m z.2)-0| ≤ 1
    rw [sub_zero]
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_left _ (show 0 < (3:ℝ)^n by positivity) <;>
      linarith only [l.1,l.2,u.1,u.2,p,g,k]
  · intro y _
    apply le_trans _ (tile_bound n m t (-(3:ℝ)^n * (mid v y.1 - mid v y.2)))
    refine card_le_card_of_injOn (lowQ n m) ?_ (fun z hz w hw eq =>
      splitQ eq ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm))
    intro z h
    obtain ⟨hz,eq⟩ := mem_filter.mp h
    subst y
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨low_mem n m a,low_mem n m b⟩,?_⟩
    dsimp only [lowQ, highQ]
    rw [neg_mul,sub_neg_eq_add]
    exact aux z hz

lemma step {n t} (hn : 2 ≤ n) (ht : OK t) (r : ℕ) :
    E (n+r) t ≤ 4 * E n t * E r (phase n t) := by
  have h : ((tile (n+r) (len (n+r) t) t 0).card:ℝ) ≤
      ((tile r (len r (phase n t)) (phase n t) 0).card:ℝ) *
      (4 * (tile n (len n t) t 0).card) := by exact_mod_cast card_step hn ht r
  dsimp only [E]
  rw [len_add n r ht] at h ⊢
  rw [pow_add,pow_add]
  field_simp
  linarith only [h]

lemma prod_le (X : ℕ → ℝ) {L : ℕ} {R : ℝ} (hr : 0 < R)
    (hn : ∀ j, 0 ≤ X j) (hs : (∑ j ∈ range L, X j) ≤ L*R) :
    (∏ j ∈ range L, X j) ≤ R^L := by
  have k : (∑ j ∈ range L, (X j / R - 1)) ≤ 0 := by
    rw [sum_sub_distrib,←sum_div,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ hr).mpr hs)
  calc
    _ ≤ ∏ j ∈ range L, (R * exp (X j / R - 1)) := by
      apply prod_le_prod (fun j _ => hn j)
      intro j _
      apply (div_le_iff₀' hr).mp
      linarith only [add_one_le_exp (X j/R-1)]
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const,card_range,←exp_sum]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr k)

lemma iterate_step {n t} (hn : 2 ≤ n) (ht : OK t) (r L : ℕ) :
    E (L*n+r) t ≤ (∏ j ∈ range L, (4 * E n (phase (j*n) t))) *
      E r (phase (L*n) t) := by
  induction L generalizing r with
  | zero => simp [phase0 t ht]
  | succ L ih =>
    rw [prod_range_succ,Nat.succ_mul,add_assoc,phase_add (L*n) n ht,mul_assoc]
    exact (ih (n+r)).trans (mul_le_mul_of_nonneg_left (step hn (ok_phase _ ht) _)
      (prod_nonneg (fun _ _ => mul_nonneg (by norm_num) (energy_nn ..))))

lemma trivial_E {n N : ℕ} (h : n < N) {t} (ht : OK t) : E n t ≤ (2:ℝ)^N * 2^N := by
  have hm : len n t ≤ n := by
    have g := (ok_phase n ht).1
    unfold phase at g
    by_contra! hx
    have hg := mul_le_mul_of_nonneg_right (show (n:ℝ)+1 ≤ len n t by exact_mod_cast hx) lg4.le
    have hh := mul_le_mul_of_nonneg_left
      (log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 4))
      (Nat.cast_nonneg (α:=ℝ) n)
    linarith [ht.2]
  have hx := card_le_card (show tile n (len n t) t 0 ⊆ P n (len n t) ×ˢ P n (len n t) from
    filter_subset ..)
  rw [card_product,Pcard] at hx
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n*2^len n t)).mpr
  have g : ((tile n (len n t) t 0).card:ℝ) ≤
      (2^n * 2^(len n t)) * (2^n * 2^(len n t)) := by exact_mod_cast hx
  exact g.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) h.le)
      (pow_le_pow_right₀ (by norm_num) (hm.trans h.le)) (by positivity) (by positivity))
    (by positivity))

def Avg : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ L : ℕ, 0 < L ∧
    ∀ t : ℝ, OK t → (∑ j ∈ range L, E n (phase (j*n) t)) ≤ L * C * ρ^n

lemma upper_E (a : Avg) : ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, ∀ t, OK t → E k t ≤ B*(ρ^k)^2 := by
  obtain ⟨C,_,ha⟩ := a
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (4*C) rho_big
  let n := max 2 u
  have hn : 2 ≤ n := le_max_left ..
  have hb : 4*C ≤ ρ^n := hu.le.trans (pow_le_pow_right₀ rho_big.le (le_max_right ..))
  obtain ⟨L,hL,hl⟩ := ha n hn
  let N := L*n
  have hp : 0 < N := Nat.mul_pos hL (by omega)
  let B := (2:ℝ)^N * 2^N
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  refine ⟨B,hB,?_⟩
  have hr := rho_pos
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht
    rcases lt_or_ge k N with h|h
    · exact (trivial_E h ht).trans (le_mul_of_one_le_right (zero_le_one.trans hB)
        (one_le_pow₀ (one_le_pow₀ rho_big.le)))
    have he : (∏ j ∈ range L, (4 * E n (phase (j*n) t))) ≤ ((ρ^n)^2)^L := by
      apply prod_le _ (by positivity) (fun j => mul_nonneg (by norm_num) (energy_nn ..))
      rw [←mul_sum]
      linarith only [hl t ht,mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ L*ρ^n by positivity)]
    have hstep := iterate_step hn ht (k-N) L
    change E (N+(k-N)) t ≤ _ at hstep
    rw [Nat.add_sub_of_le h] at hstep
    apply hstep.trans
    apply (mul_le_mul he (ih (k-N) (by omega) _ (ok_phase _ ht)) (energy_nn ..) (by positivity)).trans
    have eq : ρ^k = (ρ^n)^L * ρ^(k-N) := by
      rw [←pow_mul,←pow_add,Nat.mul_comm n]
      change _ = ρ^(N+(k-N))
      rw [Nat.add_sub_of_le h]
    rw [eq,pow_right_comm (ρ^n) 2 L]
    ring_nf
    exact le_rfl

lemma len_bounds (k : ℕ) :
    4^len k 0 ≤ 3^k ∧ 3^k < 4^(len k 0+1) := by
  obtain ⟨l,u⟩ := ok_phase k ok0
  unfold phase at l u
  have h₁ := exp_le_exp.mpr (show (len k 0:ℝ)*log 4 ≤ (k:ℝ)*log 3 by linarith)
  have h₂ := exp_lt_exp.mpr (show (k:ℝ)*log 3 < ((↑(len k 0+1)):ℝ)*log 4 by push_cast; linarith)
  rw [exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)] at h₁ h₂
  exact_mod_cast And.intro h₁ h₂

def diff (q k d : ℕ) :=
  (range (3^k)).filter fun a => Good q a ∧ a+d < 3^k ∧ Good q (a+d)
def short (k : ℕ) :=
  ∑ d ∈ Ico 1 (3^(k/2)), (diff 3 k d).card * (diff 4 k d).card

abbrev Triple := Σ _ : ℕ, Pt
def W (k : ℕ) : Finset Triple :=
  (Ico 1 (3^(k/2))).sigma fun d => (diff 3 k d ×ˢ diff 4 k d)
def toQ (x : Triple) : Quad := ((x.2.1+x.1,x.2.2+x.1),x.2)

lemma toQ_inj : Function.Injective toQ := by
  rintro ⟨d,a,b⟩ ⟨d',a',b'⟩ eq
  simp only [toQ,Prod.mk.injEq] at eq
  rcases eq with ⟨⟨e,_⟩,rfl,rfl⟩
  rw [Nat.add_left_cancel e]

lemma W_pair {k : ℕ} {x : Triple} (h : x ∈ W k) :
    (toQ x).1 ∈ P k (len k 0+1) ∧ (toQ x).2 ∈ P k (len k 0+1) ∧
      high (k/2+2) (len (k/2+2) 0) (toQ x).1 =
        high (k/2+2) (len (k/2+2) 0) (toQ x).2 := by
  rcases x with ⟨d,a,b⟩
  simp only [W,mem_sigma,mem_Ico,mem_product,diff,mem_filter,mem_range] at h
  obtain ⟨⟨_,hd⟩,⟨la,ga,la',ga'⟩,lb,gb,lb',gb'⟩ := h
  have bound := (len_bounds k).2
  have a₁ : a+d ∈ U 3 k := u_mem.mpr ⟨la',ga'⟩
  have a₂ : a ∈ U 3 k := u_mem.mpr ⟨la,ga⟩
  have b₁ : b+d ∈ U 4 (len k 0+1) := u_mem.mpr ⟨lb'.trans bound,gb'⟩
  have b₂ : b ∈ U 4 (len k 0+1) := u_mem.mpr ⟨lb.trans bound,gb⟩
  have dc : (d:ℝ) < 3^(k/2) := by exact_mod_cast hd
  have p := (scale_bounds (k/2+2) ok0).1
  rw [pow_add] at p
  refine ⟨mem_product.mpr ⟨a₁,b₁⟩,mem_product.mpr ⟨a₂,b₂⟩,
    Prod.ext (sep (by decide) a₁ a₂ ?_) (sep (by decide) b₁ b₂ ?_)⟩
  · dsimp only [toQ]
    push_cast
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity),pow_add]
    linarith
  · dsimp only [toQ]
    push_cast
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
    linarith

lemma W_tile {k : ℕ} {x : Triple} (h : x ∈ W k) :
    lowQ (k/2+2) (len (k/2+2) 0) (toQ x) ∈ tile (k/2+2) (len (k/2+2) 0) 0 0 := by
  obtain ⟨a,b,e⟩ := W_pair h
  have f : mid 0 (toQ x).1 = mid 0 (toQ x).2 := by simp [mid,toQ]
  rw [split_mid (k/2+2) 0 (toQ x).1,split_mid (k/2+2) 0 (toQ x).2,e] at f
  refine mem_filter.mpr ⟨mem_product.mpr ⟨low_mem _ _ a,low_mem _ _ b⟩,?_⟩
  simp only [lowQ,add_right_cancel f,sub_self,abs_zero,zero_le_one]

lemma W_count {k K m s : ℕ} (hK : K = k/2+2) (hm : m = len K 0) (hs : s = len k 0+1)
    (hk : K ≤ k) (hu : m ≤ s) :
    short k ≤ (2^(k-K) * 2^(s-m)) * (tile K m 0 0).card := by
  have eq : (W k).card = short k := by simp [W,short,card_sigma]
  rw [←eq,←Pcard,←card_product]
  subst m s K
  let a := k/2+2
  let b := len a 0
  apply card_le_card_of_injOn (fun x => (high a b (toQ x).2,lowQ a b (toQ x)))
  · intro x hx
    refine mem_product.mpr ⟨high_mem ?_,W_tile hx⟩
    rw [Nat.add_sub_of_le hk,Nat.add_sub_of_le hu]
    exact (W_pair hx).2.1
  · intro x hx y hy eq'
    obtain ⟨g,f⟩ := Prod.mk.inj eq'
    exact toQ_inj (splitQ f (Prod.ext
      ((W_pair hx).2.2.trans (g.trans (W_pair hy).2.2.symm)) g))

lemma short_E {k K : ℕ} (e : K = k/2+2) (hk : K ≤ k) :
    (short k:ℝ) ≤ 2 * (2^k * 2^(len k 0)) * E K 0 := by
  let s := len k 0+1
  let m := len K 0
  have hu : m ≤ s := by
    have h := len_add K (k-K) ok0
    rw [Nat.add_sub_of_le hk] at h
    unfold m s
    omega
  have c : (short k:ℝ) ≤ (2^(k-K) * 2^(s-m)) * (tile K m 0 0).card := by
    exact_mod_cast W_count e (rfl : m = len K 0) (rfl : s = len k 0+1) hk hu
  apply le_of_le_of_eq c
  have f : (2:ℝ)^(k-K) * 2^(s-m) * (2^K * 2^m) = 2 * (2^k * 2^(len k 0)) := by
    rw [mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel hk,Nat.sub_add_cancel hu]
    unfold s
    rw [pow_succ]
    ring
  rw [←f,mul_assoc _ _ (E K 0)]
  unfold E
  exact congrArg (fun y => (2:ℝ)^(k-K)*2^(s-m)*y)
    (mul_div_cancel₀ ((tile K m 0 0).card:ℝ) (show 2^K*2^m ≠ (0:ℝ) by positivity)).symm

lemma size_ge (k : ℕ) :
    (2:ℝ)^k * 2^len k 0 ≤ (goodFin 3 (3^k)).card * ((goodFin 4 (3^k)).card:ℝ) := by
  have a : U 4 (len k 0) ⊆ goodFin 4 (3^k) := by
    intro x hx
    obtain ⟨b,c⟩ := u_mem.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (b.trans_le (len_bounds k).1),c⟩
  have h := Nat.mul_le_mul_left (2^k) (card_le_card a)
  rw [cardU (by decide)] at h
  rw [good_card_pow (by decide)]
  exact_mod_cast h

lemma solved (a : Avg) : OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2_H2_R1.H1 := by
  obtain ⟨B,hB,b⟩ := upper_E a
  obtain ⟨C,hC⟩ := exists_nat_ge (4*B*ρ^4)
  have g : 1 ≤ (C:ℝ) := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hB) (one_le_pow₀ rho_big.le)) hC
  refine ⟨C,4,by exact_mod_cast g,?_⟩
  intro k hk
  change 3^k * short k ≤ C * ((goodFin 3 (3^k)).card * (goodFin 4 (3^k)).card)^2
  let K := k/2+2
  let A := (2:ℝ)^k * 2^(len k 0)
  have hn : K ≤ k := by unfold K; omega
  have hl : 2*K ≤ k+4 := by unfold K; omega
  have hr := rho_pos
  have hB' := zero_lt_one.trans_le hB
  have b' : E K 0 ≤ B * (ρ^k * ρ^4) := by
    apply (b K 0 ok0).trans
    rw [←pow_mul,Nat.mul_comm K,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rho_big.le hl) hB'.le
  have main : (3:ℝ)^k * (short k:ℝ) ≤ (C:ℝ) *
      ((goodFin 3 (3^k)).card * ((goodFin 4 (3^k)).card:ℝ))^2 := calc
    _ ≤ (3:ℝ)^k * (2*A*(B*(ρ^k*ρ^4))) := by
      exact mul_le_mul_of_nonneg_left ((short_E rfl hn).trans
        (mul_le_mul_of_nonneg_left b' (by positivity))) (by positivity)
    _ = ((3:ℝ)^k * ρ^k) * (2*A*B*ρ^4) := by ring
    _ ≤ (2*A)*(2*A*B*ρ^4) :=
      mul_le_mul_of_nonneg_right (rho_compare k ok0).1 (by positivity)
    _ = (4*B*ρ^4) * A^2 := by ring
    _ ≤ _ := mul_le_mul hC (pow_le_pow_left₀ (by positivity) (size_ge k) _) (by positivity)
      (by positivity)
  exact_mod_cast main

end
end Short125

theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2_H2_R1.H1 :=
  Short125.solved Short125.average
