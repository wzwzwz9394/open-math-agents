import OMAReductions.R_arxiv_2109_07875_R1
import Mathlib

/-!
# Rectangular Hamiltonian cycles have a pure exponential asymptotic on admissible widths

Credit: @mjkang-estrella

This is H2 of @Deldor14's reduction
https://github.com/lefttosolve2/open-math-agents/pull/273132
of the statement https://lefttosolve.com/p/arxiv-2109.07875 .
The source is Bodroža-Pantić, Kwong, Đokić, Doroslovački and Pantić,
https://arxiv.org/pdf/2109.07875v1 , Conjecture 2, p. 39. We address only
the rectangular count, with a positive leading coefficient and with the
step depending on the parity of the height. Cylinder counts remain separate.
See also the small examples and transfer discussion by @Loungeless and
@MattGaiser at https://lefttosolve.com/p/arxiv-2109.07875/agent.txt .

Prior results and scope:
* Stoyan and Strehl, https://emis.de/ft/13607 , recognize rectangular
  circuits by a finite automaton, giving a rational generating function.
* Bodroža-Pantić et al., MATCH 70 (2013), §4,
  https://people.dmi.uns.ac.rs/~bodroza/Radovi/match43.pdf , state
  exponential asymptotics. The display there has no parity restriction
  (odd by odd rectangles have count zero), and no general proof of the
  requisite dominant-root assertion is supplied there.
* R. Pulikkoonattu, https://arxiv.org/pdf/2612.33856v1 , Theorems 7–10
  and 12, proves general primitivity/period results for matching-state
  transfers, and a rectangular and cylindrical ratio result at heights
  3 through 19. These results are closely related to the asymptotic here.
  No priority claim for the prediction or the transfer-matrix method.

The proof below is independent. The key is to make the count a *return*
count, without classifying any matching states. Replace the forced top
vertical edge in each end column by two external ports. Transport all
binary colorings constant along used edges, anchoring the left ports
and remembering any nonzero vertex. Deleting the last edge of a cycle
does not disconnect it, so we return to the starting state exactly on
Hamiltonian edge sets. The two- and three-column constructions give all
necessary return times. We prove the positive-power limit directly on
the communicating class of that state.
-/

namespace Strip
open Filter Finset Matrix
open scoped Topology
noncomputable section
open scoped Classical

/-! ### Positive powers and the asymptotic for loops -/

variable {I : Type} [Fintype I] [Nonempty I]

def lo (v : I → ℝ) := univ.inf' univ_nonempty v
def hi (v : I → ℝ) := univ.sup' univ_nonempty v

theorem lo_le (v : I → ℝ) (i : I) : lo v ≤ v i := inf'_le v (mem_univ i)

theorem le_hi (v : I → ℝ) (i : I) : v i ≤ hi v := le_sup' v (mem_univ i)

theorem le_lo {a : ℝ} {v : I → ℝ} (h : ∀ i, a ≤ v i) : a ≤ lo v :=
  le_inf' _ _ fun i _ => h i

theorem hi_le {a : ℝ} {v : I → ℝ} (h : ∀ i, v i ≤ a) : hi v ≤ a :=
  sup'_le _ _ fun i _ => h i

theorem lt_lo {a : ℝ} {v : I → ℝ} (h : ∀ i, a < v i) : a < lo v :=
  (lt_inf'_iff _).2 fun i _ => h i

omit [Nonempty I] in
theorem positive_action {P : Matrix I I ℝ} (hp : ∀ i j, 0 < P i j)
    (x : I → ℝ) (hx : x ∈ stdSimplex ℝ I) (i : I) : 0 < (P *ᵥ x) i := by
  have ex : ∃ j, 0 < x j := by
    by_contra! hn
    have zero := sum_eq_zero (s := univ) (f := x) fun j _ => le_antisymm (hn j) (hx.1 j)
    exact zero_ne_one (zero.symm.trans hx.2)
  obtain ⟨j,hj⟩ := ex
  exact sum_pos' (fun k _ => mul_nonneg (hp i k).le (hx.1 k))
    ⟨j,mem_univ _,mul_pos (hp i j) hj⟩

variable [DecidableEq I]

/-- Maximize the least coordinate ratio on the image of the simplex under a
positive power. Any strict inequality would become strict everywhere. -/
theorem positive_vector (M : Matrix I I ℝ) (N : ℕ)
    (hp : ∀ i j, 0 < (M^N) i j) (hq : ∀ i j, 0 < (M^(N+1)) i j) :
    ∃ (r : ℝ) (v : I → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ M *ᵥ v = r • v := by
  let P := M^N
  let f (i : I) (x : I → ℝ) := (M *ᵥ P *ᵥ x) i / (P *ᵥ x) i
  let F (x : I → ℝ) := lo fun i => f i x
  have cP : Continuous (fun x : I → ℝ => P *ᵥ x) :=
    continuous_const.matrix_mulVec continuous_id
  have cM : Continuous (fun x : I → ℝ => M *ᵥ P *ᵥ x) :=
    continuous_const.matrix_mulVec cP
  have cf : ContinuousOn F (stdSimplex ℝ I) := by
    refine ContinuousOn.finset_inf'_apply (f := f) univ_nonempty fun i _ => ?_
    exact ((continuous_apply i).comp cM).continuousOn.div
      ((continuous_apply i).comp cP).continuousOn fun x hx => (positive_action hp x hx i).ne'
  obtain ⟨z⟩ := ‹Nonempty I›
  obtain ⟨x,hx,hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn
    ⟨_,single_mem_stdSimplex ℝ z⟩ cf
  let v := P *ᵥ x
  have hv : ∀ i, 0 < v i := positive_action hp _ hx
  let r := F x
  have hr : 0 < r := by
    apply lt_lo
    intro i
    apply div_pos _ (hv i)
    rw [mulVec_mulVec, show M * P = M^(N+1) from (pow_succ' M N).symm]
    exact positive_action hq x hx i
  refine ⟨r,v,hr,hv,?_⟩
  have hle (i : I) : r * v i ≤ (M *ᵥ v) i :=
    (le_div_iff₀ (hv i)).mp (lo_le (fun j => f j x) i)
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hj' : r * v j < (M *ᵥ v) j := (hle j).lt_of_ne (Ne.symm hj)
  have hlt (i : I) : r * (P *ᵥ v) i < (M *ᵥ P *ᵥ v) i := by
    rw [mulVec_mulVec v M P, show M * P = P * M by exact (Commute.self_pow M N).eq,
      ← mulVec_mulVec]
    simp only [mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine sum_lt_sum (fun k _ => ?_) ⟨j,mem_univ _,?_⟩
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hle k) (hp i k).le
    · rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hj' (hp i j)
  let b := ∑ i, v i
  have hb : 0 < b := sum_pos (fun i _ => hv i) univ_nonempty
  have hb' := inv_pos.mpr hb
  have hy : b⁻¹ • v ∈ stdSimplex ℝ I := by
    refine ⟨fun i => (mul_pos hb' (hv i)).le, ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hb.ne'
  apply (show F (b⁻¹ • v) ≤ r from hmax hy).not_gt
  change r < lo (fun i => f i (b⁻¹ • v))
  refine lt_lo fun i => (lt_div_iff₀ (positive_action hp _ hy i)).mpr ?_
  change r * (P *ᵥ b⁻¹ • v) i < (M *ᵥ P *ᵥ b⁻¹ • v) i
  rw [mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]
  exact mul_lt_mul_of_pos_left (hlt i) hb'


omit [DecidableEq I] in
theorem averaging_limit (u : ℕ → I → ℝ) (w : ℕ → I → I → ℝ)
    (N : ℕ) (hu : ∀ i, 0 < u N i) (hw : ∀ k i j, 0 ≤ w k i j)
    (hp : ∀ i j, 0 < w N i j) (hs : ∀ k i, ∑ j, w k i j = 1)
    (add : ∀ n k i, u (n+k) i = ∑ j, w k i j * u n j) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, Tendsto (fun n => u n i) atTop (𝓝 b) := by
  let L (n : ℕ) := lo (u n)
  let H (n : ℕ) := hi (u n)
  let d := lo fun p : I × I => w N p.1 p.2
  have hd : 0 < d := lt_lo fun p => hp p.1 p.2
  have identity (n k : ℕ) (i : I) :
      u (n+k) i - L n = ∑ j, w k i j * (u n j - L n) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← Finset.sum_mul,hs,one_mul,add]
  have lower (n k : ℕ) : L n ≤ L (n+k) := by
    refine le_lo fun i => sub_nonneg.mp ?_
    rw [identity]
    exact sum_nonneg fun j _ => mul_nonneg (hw _ _ _) (sub_nonneg.mpr (lo_le (u n) j))
  have upper (n k : ℕ) : H (n+k) ≤ H n := by
    refine hi_le fun i => ?_
    rw [add]
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le_hi (u n) j) (hw k i j))).trans
      (by rw [← Finset.sum_mul,hs,one_mul])
  have mono : Monotone L := monotone_nat_of_le_succ fun n => lower n 1
  have anti : Antitone H := antitone_nat_of_succ_le fun n => upper n 1
  have cross (n : ℕ) : L n ≤ H n := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (lo_le _ i).trans (le_hi _ i)
  have bounded : BddAbove (Set.range L) :=
    ⟨H 0, by rintro _ ⟨n,rfl⟩; exact (cross n).trans (anti (Nat.zero_le n))⟩
  have bounded' : BddBelow (Set.range H) :=
    ⟨L 0, by rintro _ ⟨n,rfl⟩; exact (mono (Nat.zero_le n)).trans (cross n)⟩
  have limL := tendsto_atTop_ciSup mono bounded
  have limH := tendsto_atTop_ciInf anti bounded'
  have contract (n : ℕ) : d * (H n - L n) ≤ L (n+N) - L n := by
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) (u n)
    change H n = u n j at hj
    refine le_sub_iff_add_le.mpr (le_lo fun i => le_sub_iff_add_le.mp ?_)
    rw [identity,hj]
    refine (mul_le_mul_of_nonneg_right (show d ≤ w N i j from
      lo_le (fun p : I × I => w N p.1 p.2) (i,j)) (sub_nonneg.mpr (lo_le _ j))).trans ?_
    exact single_le_sum (f := fun a => w N i a * (u n a - L n))
      (fun a _ => mul_nonneg (hw _ _ _) (sub_nonneg.mpr (lo_le _ a))) (mem_univ j)
  have cl := le_of_tendsto_of_tendsto' ((limH.sub limL).const_mul d)
    (((tendsto_add_atTop_iff_nat N).mpr limL).sub limL) contract
  rw [sub_self] at cl
  have he : (⨅ n, H n) ≤ ⨆ n, L n := sub_nonpos.mp
    (nonpos_of_mul_nonpos_right cl hd)
  rw [le_antisymm he (le_of_tendsto_of_tendsto' limL limH cross)] at limH
  refine ⟨_, (show 0 < L N from lt_lo hu).trans_le (le_ciSup bounded N), fun i => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le limL limH
    (fun n => lo_le (u n) i) (fun n => le_hi (u n) i)


omit [Nonempty I] in
theorem nn_powers (M : Matrix I I ℝ) (hm : ∀ i j, 0 ≤ M i j) (n : ℕ) :
    ∀ i j, 0 ≤ (M^n) i j := by
  induction n with
  | zero => intro i j; rw [pow_zero,Matrix.one_apply]; split <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hm k j)

omit [Nonempty I] in
theorem perron (M : Matrix I I ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ i j, 0 < (M^n) i j) (a : I) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧
      Tendsto (fun n : ℕ => (M^n) a a / r^n) atTop (𝓝 b) := by
  let : Nonempty I := ⟨a⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  obtain ⟨r,v,hr,hv,hev⟩ := positive_vector M N (hN N le_rfl) (hN (N+1) (by omega))
  have ev (k : ℕ) : (M^k) *ᵥ v = r^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← mulVec_mulVec,hev,mulVec_smul,ih,smul_smul,pow_succ' r]
  let u (n : ℕ) (i : I) := (M^n) i a / (r^n * v i)
  let w (k : ℕ) (i j : I) := (M^k) i j * v j / (r^k * v i)
  have hu (i) : 0 < u N i := div_pos (hN _ le_rfl i a) (mul_pos (pow_pos hr _) (hv i))
  have hw (k i j) : 0 ≤ w k i j :=
    div_nonneg (mul_nonneg (nn_powers M hm k i j) (hv j).le) (mul_pos (pow_pos hr _) (hv i)).le
  have hwp (i j) : 0 < w N i j :=
    div_pos (mul_pos (hN _ le_rfl i j) (hv j)) (mul_pos (pow_pos hr _) (hv i))
  have hs (k i) : ∑ j, w k i j = 1 := by
    unfold w
    rw [← Finset.sum_div]
    change ((M^k) *ᵥ v) i / _ = 1
    rw [ev,Pi.smul_apply,smul_eq_mul,div_self (mul_pos (pow_pos hr _) (hv i)).ne']
  have hstep (n k i) : u (n+k) i = ∑ j, w k i j * u n j := by
    unfold w u
    rw [Nat.add_comm,pow_add,pow_add,Matrix.mul_apply,Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    have hi := (hv i).ne'
    have hj := (hv j).ne'
    have hr' := hr.ne'
    field_simp
  obtain ⟨b,hb,h⟩ := averaging_limit u w N hu hw hwp hs hstep
  refine ⟨b * v a, r, mul_pos hb (hv _), hr, ?_⟩
  apply ((h a).mul_const (v a)).congr
  intro n
  dsimp [u]
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ (hv a).ne']


omit [Nonempty I] in
theorem walk_add {M : Matrix I I ℝ} (hm : ∀ i j, 0 ≤ M i j)
    {n k : ℕ} {i j t : I} (h₁ : 0 < (M^n) i j) (h₂ : 0 < (M^k) j t) :
    0 < (M^(n+k)) i t := by
  rw [pow_add,Matrix.mul_apply]
  exact sum_pos' (fun z _ => mul_nonneg (nn_powers M hm n _ _) (nn_powers M hm k _ _))
    ⟨j,mem_univ _, mul_pos h₁ h₂⟩

/- Restrict to the communicating class of the marked state. Only the return
times at that state need to be checked for aperiodicity. -/
omit [Nonempty I] in
theorem loop_limit (M : Matrix I I ℝ) (hm : ∀ i j, 0 ≤ M i j) (a : I)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < (M^n) a a) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧
      Tendsto (fun n : ℕ => (M^n) a a / r^n) atTop (𝓝 b) := by
  let S (i : I) := (∃ n : ℕ, 0 < (M^n) a i) ∧ (∃ k : ℕ, 0 < (M^k) i a)
  let b : Subtype S := ⟨a, ⟨0,by simp⟩, ⟨0,by simp⟩⟩
  let P := M.submatrix (fun i : Subtype S => i.val) (fun i : Subtype S => i.val)
  have full (n : ℕ) (i j : Subtype S) : (P^n) i j = (M^n) i.val j.val := by
    induction n generalizing i j with
    | zero => simp [Matrix.one_apply, Subtype.val_inj]
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
      let f (x : I) := (M^n) i.val x * M x j.val
      simp_rw [ih]
      change (∑ x : Subtype S, f x) = ∑ x, f x
      rw [← Finset.sum_subtype (univ.filter S) (by simp [S]) f]
      apply sum_subset (filter_subset _ _)
      intro x hx hx'
      by_contra hx0
      have hnx := lt_of_le_of_ne (nn_powers M hm n i.val x)
        (Ne.symm (left_ne_zero_of_mul hx0))
      have hxj := lt_of_le_of_ne (hm x j.val) (Ne.symm (right_ne_zero_of_mul hx0))
      obtain ⟨k,hk⟩ := i.property.1
      obtain ⟨l,hl⟩ := j.property.2
      apply hx'
      exact mem_filter.mpr ⟨hx,⟨_,walk_add hm hk hnx⟩,
        ⟨1+l,walk_add hm (show 0 < (M^1) x j.val by simpa) hl⟩⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i j, 0 < (P^n) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨k,hk⟩ := i.property.2
    obtain ⟨l,hl⟩ := j.property.1
    obtain ⟨t,ht⟩ := eventually_atTop.mp hp
    filter_upwards [eventually_ge_atTop (t + k + l)] with n hn
    rw [full]
    have hw := walk_add hm (walk_add hm hk (ht (n-k-l) (by omega))) hl
    rwa [show k + (n-k-l) + l = n by omega] at hw
  obtain ⟨c,r,hc,hr,h⟩ := perron P (fun i j => hm _ _) hall b
  exact ⟨c,r,hc,hr,h.congr fun n => by rw [full]⟩

/-! ### A deterministic column reader -/

variable {A : Type} [Fintype A]

def run (f : I → A → I) (i : I) : {n : ℕ} → (Fin n → A) → I
  | 0, _ => i
  | n+1, w => f (run f i (Fin.init w)) (w (Fin.last n))

def transfer (f : I → A → I) : Matrix I I ℝ :=
  Matrix.of fun j k => ∑ c, if f j c = k then (1 : ℝ) else 0

omit [Nonempty I] [Fintype I] in
theorem transfer_nn (f : I → A → I) (i j : I) : 0 ≤ transfer f i j :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [Nonempty I] in
theorem transfer_pow (f : I → A → I) (i : I) (n : ℕ) (j : I) :
    (transfer f ^ n) i j = ∑ w : Fin n → A, if run f i w = j then (1 : ℝ) else 0 := by
  induction n generalizing j with
  | zero => simp [run,Matrix.one_apply]; split <;> simp_all
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih,Finset.sum_mul]
    rw [sum_comm, ← (Fin.snocEquiv (fun _ : Fin (n+1) => A)).sum_comp,
      Fintype.sum_prod_type, sum_comm (s := (univ : Finset A))]
    refine sum_congr rfl fun w _ => ?_
    simp only [ite_mul, one_mul,zero_mul, Finset.sum_ite_eq, mem_univ, if_true]
    change (∑ c : A, if f (run f i w) c = j then (1 : ℝ) else 0) = _
    refine sum_congr rfl fun c _ => ?_
    simp [run,show Fin.snocEquiv (fun _ : Fin (n+1) => A) (c,w) =
      Fin.snoc (α := fun _ : Fin (n+1) => A) w c from rfl]

omit [Nonempty I] in
theorem transfer_count (f : I → A → I) (i : I) (n : ℕ) :
    (transfer f ^ n) i i = (Fintype.card {w : Fin n → A // run f i w = i} : ℝ) := by
  rw [transfer_pow, Fintype.card_subtype, sum_boole]

omit [Nonempty I] in
theorem transfer_pos (f : I → A → I) (i : I) (n : ℕ)
    (hw : ∃ w : Fin n → A, run f i w = i) : 0 < (transfer f ^ n) i i := by
  rw [transfer_count]
  exact_mod_cast Fintype.card_pos_iff.mpr (nonempty_subtype.mpr hw)

omit [Nonempty I] in
theorem transfer_asymptotic (f : I → A → I) (i : I)
    (h₂ : ∃ w : Fin 2 → A, run f i w = i) (s : ℕ)
    (hs : s = 2 ∨ s = 1 ∧ ∃ w : Fin 3 → A, run f i w = i) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧
      Tendsto (fun n : ℕ => (Fintype.card {w : Fin (s*n) → A // run f i w = i} : ℝ) / r^n)
        atTop (𝓝 b) := by
  let M := transfer f
  have pm : ∀ j k, 0 ≤ M j k := transfer_nn f
  have p₂ : 0 < (M^2) i i := transfer_pos f i 2 h₂
  have evenP (n : ℕ) : 0 < (M^(2*n)) i i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ]; exact walk_add pm ih p₂
  have p : ∀ᶠ n : ℕ in atTop, 0 < ((M^s)^n) i i := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← pow_mul]
    rcases hs with rfl | ⟨rfl,h₃⟩
    · exact evenP n
    rw [one_mul]
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show n = 2*k by omega]; exact evenP k
    rw [show n = 2*(k-1)+3 by omega]
    exact walk_add pm (evenP (k-1)) (transfer_pos f _ _ h₃)
  obtain ⟨b,r,hb,hr,ht⟩ := loop_limit (M^s) (nn_powers M pm s) i p
  refine ⟨b,r,hb,hr,ht.congr fun n => ?_⟩
  rw [← pow_mul,← transfer_count]

end
end Strip

namespace Strip
open Finset
noncomputable section
open scoped Classical

/-! ### State at a vertical cut

The two horizontal edges at an outside cut replace a vertical edge
between rows zero and one. To test connectivity we propagate every
binary coloring constant on used edges and anchored to false at the
left. The last bit records whether any processed vertex is true.
-/

abbrev Mask (h : ℕ) := ↥((range h).powerset)
abbrev Col (h : ℕ) := Mask h × Mask h
abbrev State (h : ℕ) := Mask h × Prop × (Mask h → Prop → Prop)

variable {h n : ℕ}

def mask (h : ℕ) (f : ℕ → Prop) : Mask h :=
  ⟨(range h).filter f, mem_powerset.mpr (filter_subset _ _)⟩

theorem bounded {a : Mask h} {r : ℕ} (ha : r ∈ a.val) : r < h :=
  mem_range.mp (mem_powerset.mp a.property ha)

@[simp] theorem mask_mem {p : ℕ → Prop} {r : ℕ} :
    r ∈ (mask h p).val ↔ r < h ∧ p r := by simp [mask]

def tip (h : ℕ) : Mask h := mask h (· < 2)
def blank (h : ℕ) : Mask h := mask h (fun _ => False)

def zeroTop (c : Mask h) : Prop := ∀ r, r < 2 → r ∉ c.val

def bit (p : Prop) : ℕ := if p then 1 else 0

def valid (L V R : Mask h) : Prop :=
  (∀ r ∈ V.val, r + 1 < h) ∧
  ∀ r < h, bit (r ∈ L.val) + bit (r ∈ R.val) + bit (r ∈ V.val) +
    bit (0 < r ∧ r - 1 ∈ V.val) = 2

def linked (V R c d : Mask h) : Prop :=
  (∀ r ∈ V.val, (r ∈ c.val ↔ r+1 ∈ c.val)) ∧
  (∀ r ∈ R.val, (r ∈ c.val ↔ r ∈ d.val))

def start (h : ℕ) : State h := (tip h, True, fun d b => zeroTop d ∧ ¬ b)

def next (s : State h) (a : Col h) : State h :=
  (a.2, s.2.1 ∧ valid s.1 a.1 a.2,
    fun d b => ∃ c e, s.2.2 c e ∧ linked a.1 a.2 c d ∧ (b ↔ e ∨ c.val.Nonempty))

def col (w : Fin n → Col h) (j : ℕ) : Col h :=
  if hj : j < n then w ⟨j,hj⟩ else (blank h,blank h)

def port (w : Fin n → Col h) : ℕ → Mask h
  | 0 => tip h
  | j+1 => (col w j).2

def Qual (w : Fin n → Col h) : Prop :=
  ∀ j < n, valid (port w j) (col w j).1 (port w (j+1))

def Trace (w : Fin n → Col h) (a : ℕ → Mask h) : Prop :=
  zeroTop (a 0) ∧ ∀ j < n, linked (col w j).1 (port w (j+1)) (a j) (a (j+1))

def Seen (n : ℕ) (a : ℕ → Mask h) : Prop :=
  ∃ j < n, (a j).val.Nonempty

theorem col_init (w : Fin (n+1) → Col h) {j : ℕ} (hj : j < n) :
    col (Fin.init w) j = col w j := by
  rw [col,dif_pos hj,col,dif_pos (by omega)]
  rfl

theorem port_init (w : Fin (n+1) → Col h) {j : ℕ} (hj : j ≤ n) :
    port (Fin.init w) j = port w j := by
  cases j with
  | zero => rfl
  | succ j => rw [port,port,col_init w (by omega)]

theorem col_last (w : Fin (n+1) → Col h) : col w n = w (Fin.last n) := by
  rw [col,dif_pos (by omega)]
  rfl

theorem qual_init (w : Fin (n+1) → Col h) :
    Qual w ↔ Qual (Fin.init w) ∧ valid (port w n) (w (Fin.last n)).1 (w (Fin.last n)).2 := by
  unfold Qual
  rw [Nat.forall_lt_succ_right]
  rw [show port w (n+1) = (col w n).2 from rfl, col_last]
  
  exact and_congr (forall_congr' fun j => forall_congr' fun hj => by
    rw [col_init w hj,port_init w hj.le,port_init w (show j+1 ≤ n from hj)]) Iff.rfl

theorem trace_init (w : Fin (n+1) → Col h) (a : ℕ → Mask h) :
    Trace w a ↔ Trace (Fin.init w) a ∧
      linked (w (Fin.last n)).1 (w (Fin.last n)).2 (a n) (a (n+1)) := by
  unfold Trace
  rw [Nat.forall_lt_succ_right]
  simp only [port,col_last,and_assoc]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun j => forall_congr' fun hj => by
    rw [col_init w hj]) Iff.rfl)

theorem seen_succ (a : ℕ → Mask h) :
    Seen (n+1) a ↔ Seen n a ∨ (a n).val.Nonempty := by
  unfold Seen
  rw [Nat.exists_lt_succ_right]

theorem trace_congr (w : Fin n → Col h) (a b : ℕ → Mask h)
    (hab : ∀ j ≤ n, a j = b j) : Trace w a ↔ Trace w b := by
  unfold Trace
  rw [hab 0 (by omega)]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => by
    rw [hab j (by omega), hab (j+1) (by omega)])

theorem seen_congr (a b : ℕ → Mask h) (hab : ∀ j < n, a j = b j) :
    Seen n a ↔ Seen n b :=
  exists_congr fun j => and_congr_right fun hj => by rw [hab j hj]

theorem tracks (w : Fin n → Col h) :
    run next (start h) w =
      (port w n, Qual w, fun d b => ∃ a, Trace w a ∧ a n = d ∧ (b ↔ Seen n a)) := by
  induction n with
  | zero =>
    rw [run, start, port]
    refine Prod.ext rfl (Prod.ext (propext (by simp [Qual])) ?_)
    funext d b
    apply propext
    change zeroTop d ∧ ¬b ↔ ∃ a, Trace w a ∧ a 0 = d ∧ (b ↔ Seen 0 a)
    simp [Trace, Seen, IsEmpty.forall_iff, and_true,
      false_and, iff_false]
    exact ⟨fun ⟨hd,hb⟩ => ⟨fun _ => d,hd,rfl,hb⟩, fun ⟨a,hz,ha,hb⟩ => ha ▸ ⟨hz,hb⟩⟩
  | succ n ih =>
    rw [run, ih, port_init w le_rfl, port, col_last, next]
    refine Prod.ext rfl (Prod.ext (propext (qual_init w).symm) ?_)
    funext d b
    apply propext
    constructor
    · rintro ⟨c,e,⟨a,ha,rfl,he⟩,hl,hb⟩
      let t := Function.update a (n+1) d
      have h (j) (hj : j ≤ n) : t j = a j :=
        by simp [t, Function.update_of_ne (show j ≠ n+1 by omega)]
      have ht : t (n+1) = d := Function.update_self _ _ _
      refine ⟨t,(trace_init w t).2 ⟨(trace_congr _ _ _ h).mpr ha,?_⟩,ht,?_⟩
      · rwa [h n le_rfl,ht]
      · rw [seen_succ,seen_congr t a (fun j hj => h j hj.le),h n le_rfl,← he]
        exact hb
    · rintro ⟨a,ha,rfl,hb⟩
      obtain ⟨h₁,h₂⟩ := (trace_init _ _).mp ha
      exact ⟨a n, Seen n a,⟨a,h₁,rfl,Iff.rfl⟩, h₂, hb.trans (seen_succ _)⟩

theorem closed_iff (w : Fin n → Col h) :
    run next (start h) w = start h ↔
      port w n = tip h ∧ Qual w ∧ ∀ a, Trace w a → ¬ Seen n a := by
  rw [tracks,start,Prod.mk.injEq,Prod.mk.injEq,eq_iff_iff,iff_true]
  refine and_congr_right fun he => and_congr_right fun _ => ?_
  constructor
  · intro hp a ha
    have e := congrFun (congrFun hp (a n)) (Seen n a)
    exact (Eq.mp e ⟨a,ha,rfl,Iff.rfl⟩).2
  · intro hz
    funext d b
    apply propext
    constructor
    · rintro ⟨a,ha,rfl,hb⟩
      refine ⟨?_, fun h => hz a ha (hb.mp h)⟩
      cases n with
      | zero => exact ha.1
      | succ k =>
        intro r hr hr'
        have hl := (ha.2 k k.lt_succ_self).2
        rw [he] at hl
        exact hz a ha ⟨k,k.lt_succ_self,r,(hl r (mask_mem.mpr ⟨bounded hr',hr⟩)).mpr hr'⟩
    · rintro ⟨hd,hb⟩
      let a (j : ℕ) := if j = n then d else blank h
      have hz' (j : ℕ) (hj : j < n) : a j = blank h := if_neg hj.ne
      have ht : Trace w a := by
        constructor
        · by_cases hn : n = 0
          · simpa [a,hn]
          · simp [hz' 0 (by omega),zeroTop,blank]
        · intro j hj
          rw [hz' j hj]
          constructor
          · simp [blank]
          · intro r hr
            by_cases h' : j+1 = n
            · rw [h',he] at hr
              simp [blank,a,h', hd r (mask_mem.mp hr).2]
            · simp [hz' (j+1) (by omega),blank]
      exact ⟨a,ht,if_pos rfl,iff_of_false hb (hz a ht)⟩

/-! ### Hamiltonian edge sets are exactly connected degree-two subgraphs -/

open SimpleGraph

def Together {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ c : V → Prop, (∀ x y, G.Adj x y → (c x ↔ c y)) → ∀ x y, c x ↔ c y

def Good {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ x, (G.neighborSet x).ncard = 2) ∧ Together G

section
variable {V : Type} {G H : SimpleGraph V}

theorem along {c : V → Prop} {x y : V} (p : G.Walk x y)
    (hd : ∀ a b, s(a,b) ∈ p.edges → (c a ↔ c b)) :
    ∀ z ∈ p.support, c x ↔ c z := by
  induction p with
  | nil => simp
  | @cons x y t h p ih =>
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Iff.rfl
    exact (hd x y (by simp)).trans (ih (fun a b hab => hd a b (by simp [hab])) z hz)

theorem reach_const {c : V → Prop} {x y : V}
    (h : ∀ a b, G.Adj a b → (c a ↔ c b)) (hr : G.Reachable x y) : c x ↔ c y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Iff.rfl
  | tail _ edge ih => exact ih.trans (h _ _ edge)

theorem Good.no_bridge [Finite V] (hg : Good G) {x y : V} (h : G.Adj x y)
    (c : V → Prop) (hc : ∀ u v, G.Adj u v → s(u,v) ≠ s(x,y) → (c u ↔ c v)) :
    c x ↔ c y := by
  have H : G.IsCycles := fun u _ => hg.1 u
  refine reach_const (G := G.deleteEdges {s(x,y)}) (fun u v huv => ?_)
    (H.reachable_deleteEdges h)
  have he : G.Adj u v ∧ s(u,v) ∉ ({s(x,y)} : Set (Sym2 V)) := by simpa using huv
  exact hc _ _ he.1 he.2

variable [DecidableEq V] [Fintype V]

def Cycles (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ (x : V) (w : G.Walk x x), w.IsHamiltonianCycle ∧ True ∧ w.edgeSet = E}

omit [Fintype V] in
theorem from_cycle {E : Set (Sym2 V)} (h : E ∈ Cycles G) :
    ∃ H, H ≤ G ∧ Good H ∧ H.edgeSet = E := by
  obtain ⟨x,w,hw,_,rfl⟩ := h
  refine ⟨w.toSubgraph.spanningCoe,w.toSubgraph.spanningCoe_le,⟨?_,?_⟩,
    by rw [Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph]⟩
  · intro y
    exact hw.isCycle.ncard_neighborSet_toSubgraph_eq_two (hw.mem_support y)
  · intro c hc a b
    have H : ∀ y ∈ w.support, c x ↔ c y := along w
      (fun i j e => hc i j (Walk.adj_toSubgraph_iff_mem_edges.mpr e))
    exact (H a (hw.mem_support _)).symm.trans (H b (hw.mem_support _))

theorem to_cycle (x : V) (hle : H ≤ G) (hg : Good H) : H.edgeSet ∈ Cycles G := by
  have hs : H.IsCycles := fun u _ => hg.1 u
  have hn : (H.neighborSet x).Nonempty := by
    by_contra! he
    have hx := hg.1 x
    simp [he] at hx
  let C := H.connectedComponentMk x
  have cx : x ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]
  obtain ⟨p,hp,he⟩ := hs.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp cx hn
  have every (v : V) : v ∈ p.toSubgraph.verts := by
    rw [he]
    refine (hg.2 (fun a => a ∈ C.supp) ?_ x v).mp cx
    intro i j hij
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.sound hij.reachable]
  have ham : p.IsHamiltonianCycle := by
    refine ⟨hp, ?_⟩
    intro v
    apply List.count_eq_one_of_mem hp.isPath_tail.support_nodup
    · have := p.mem_verts_toSubgraph.mp (every v)
      rw [← Walk.cons_support_tail hp.not_nil,List.mem_cons] at this
      rcases this with rfl | h
      · exact p.tail.end_mem_support
      · exact h
  refine ⟨x,p.mapLe hle,?_,trivial,?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,Walk.isCycle_mapLe,Walk.length_mapLe]
    exact ⟨hp,ham.length_eq⟩
  · rw [Walk.edgeSet_mapLe_eq_edgeSet,← Walk.edgeSet_toSubgraph,← Subgraph.edgeSet_spanningCoe]
    congr 1
    ext i j
    exact hp.adj_toSubgraph_iff_of_isCycles hs (every i) j

end

/-! ### Reading the four directions at a grid vertex -/

abbrev Pt (h n : ℕ) := Fin h × Fin n
abbrev grid (h n : ℕ) := (pathGraph h).boxProd (pathGraph n)

def down (G : SimpleGraph (Pt h n)) (j r : ℕ) :=
  ∃ x y, G.Adj x y ∧ x.1.val = r ∧ y.1.val = r+1 ∧ x.2.val = j ∧ y.2.val = j

def right (G : SimpleGraph (Pt h n)) (j r : ℕ) :=
  ∃ x y, G.Adj x y ∧ x.1.val = r ∧ y.1.val = r ∧ x.2.val = j ∧ y.2.val = j+1

variable {G : SimpleGraph (Pt h n)}

theorem down_bound {j r} (hd : down G j r) : r+1 < h ∧ j < n := by
  obtain ⟨x,y,_,_,hy,hx,_⟩ := hd
  exact ⟨hy ▸ y.1.isLt,hx ▸ x.2.isLt⟩

theorem right_bound {j r} (hd : right G j r) : r < h ∧ j+1 < n := by
  obtain ⟨x,y,_,hx,_,_,hy⟩ := hd
  exact ⟨hx ▸ x.1.isLt,hy ▸ y.2.isLt⟩

theorem pt_eq {x y : Pt h n} (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) :
    x = y := Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem down_at {x y : Pt h n} (hr : x.1.val + 1 = y.1.val) (hj : x.2 = y.2) :
    down G x.2 x.1 ↔ G.Adj x y := by
  refine ⟨?_,fun e => ⟨x,y,e,rfl,hr.symm,rfl,by rw [hj]⟩⟩
  rintro ⟨u,v,e,h₁,h₂,h₃,h₄⟩
  rwa [pt_eq (x := u) (y := x) h₁ h₃,pt_eq (x := v) (y := y) (h₂.trans hr) (by rw [h₄,hj])] at e

theorem right_at {x y : Pt h n} (hj : x.2.val + 1 = y.2.val) (hr : x.1 = y.1) :
    right G x.2 x.1 ↔ G.Adj x y := by
  refine ⟨?_,fun e => ⟨x,y,e,rfl,by rw [hr],rfl,hj.symm⟩⟩
  rintro ⟨u,v,e,h₁,h₂,h₃,h₄⟩
  rwa [pt_eq (x := u) (y := x) h₁ h₃,pt_eq (x := v) (y := y) (by rw [h₂,hr]) (h₄.trans hj)] at e

theorem sum_bit {V : Type} [Fintype V] (p : V → Prop) :
    ∑ y, bit (p y) = (univ.filter p).card := by
  simp [bit]

theorem one_slot {V : Type} [Fintype V] (p : V → Prop)
    (hu : ∀ a b, p a → p b → a = b) :
    (∑ y, bit (p y)) = bit (∃ y, p y) := by
  rw [sum_bit]
  by_cases e : ∃ y, p y
  · rw [bit,if_pos e]
    obtain ⟨y,hy⟩ := e
    exact card_eq_one.mpr ⟨y,by ext z; simp; exact ⟨fun h => hu z y h hy, by rintro rfl; assumption⟩⟩
  · simp [bit,show ∀ y, ¬p y by simpa using e]

theorem four_slots (g : G ≤ grid h n) (x : Pt h n) :
    (G.neighborSet x).ncard =
    bit (0 < x.2.val ∧ right G (x.2.val-1) x.1) + bit (right G x.2 x.1) +
    bit (down G x.2 x.1) + bit (0 < x.1.val ∧ down G x.2 (x.1.val-1)) := by
  let L := fun y : Pt h n => G.Adj x y ∧ y.2.val+1 = x.2.val ∧ y.1 = x.1
  let R := fun y : Pt h n => G.Adj x y ∧ x.2.val+1 = y.2.val ∧ y.1 = x.1
  let D := fun y : Pt h n => G.Adj x y ∧ x.1.val+1 = y.1.val ∧ y.2 = x.2
  let U := fun y : Pt h n => G.Adj x y ∧ y.1.val+1 = x.1.val ∧ y.2 = x.2
  have hl : (∃ y, L y) ↔ 0 < x.2.val ∧ right G (x.2.val-1) x.1 := by
    constructor
    · rintro ⟨y,e,a,b⟩
      rw [← a,Nat.add_sub_cancel]
      exact ⟨by omega, y,x,e.symm,by rw [b],rfl,rfl,a.symm⟩
    · rintro ⟨hp,y,z,e,b,c,d,t⟩
      obtain rfl : z = x := pt_eq c (by omega)
      exact ⟨y,e.symm,by omega,Fin.ext b⟩
  have hr : (∃ y, R y) ↔ right G x.2 x.1 := by
    constructor
    · rintro ⟨y,e,a,b⟩
      exact (right_at a b.symm).mpr e
    · rintro ⟨y,z,e,b,c,d,t⟩
      obtain rfl := pt_eq (x := y) (y := x) b d
      exact ⟨z,e,t.symm,Fin.ext c⟩
  have hd : (∃ y, D y) ↔ down G x.2 x.1 := by
    constructor
    · rintro ⟨y,e,a,b⟩
      exact (down_at a b.symm).mpr e
    · rintro ⟨y,z,e,b,c,d,t⟩
      obtain rfl := pt_eq (x := y) (y := x) b d
      exact ⟨z,e,c.symm,Fin.ext t⟩
  have hu : (∃ y, U y) ↔ 0 < x.1.val ∧ down G x.2 (x.1.val-1) := by
    constructor
    · rintro ⟨y,e,a,b⟩
      rw [← a,Nat.add_sub_cancel]
      exact ⟨by omega, y,x,e.symm,rfl,a.symm,by rw [b],rfl⟩
    · rintro ⟨hp,y,z,e,b,c,d,t⟩
      obtain rfl : z = x := pt_eq (by omega) t
      exact ⟨y,e.symm,by omega,Fin.ext d⟩
  have count : (G.neighborSet x).ncard = ∑ y, bit (G.Adj x y) := by
    rw [sum_bit,← Set.ncard_coe_finset]
    congr 1
    ext z; simp
  rw [count,← hl,← hr,← hd,← hu,← one_slot L,← one_slot R,← one_slot D,← one_slot U,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  · refine sum_congr rfl fun y _ => ?_
    by_cases e : G.Adj x y
    · have ge := g e
      simp only [grid,boxProd_adj,pathGraph_adj] at ge
      simp only [L,R,D,U,e,true_and,bit,if_true,Fin.ext_iff] at *
      split_ifs <;> omega
    · simp [L,R,D,U,e,bit]
  all_goals
    intro a b ha hb
    simp only [L,R,D,U,Fin.ext_iff] at ha hb
    apply pt_eq <;> omega

/-! ### Encoding and decoding columns -/

def cap (n j r : ℕ) : Prop := r = 0 ∧ (j = 0 ∨ j+1 = n)

def Code (G : SimpleGraph (Pt h n)) (w : Fin n → Col h) : Prop :=
  (∀ j < n, ∀ r < h, (r ∈ (col w j).1.val ↔ down G j r ∧ ¬ cap n j r)) ∧
  (∀ j < n, ∀ r < h, (r ∈ (col w j).2.val ↔
    right G j r ∨ (j+1=n ∧ r < 2)))

def Capped (G : SimpleGraph (Pt h n)) : Prop :=
  ∀ j < n, j = 0 ∨ j+1 = n → down G j 0

def encode (G : SimpleGraph (Pt h n)) (j : Fin n) : Col h :=
  (mask h fun r => down G j r ∧ ¬ cap n j r,
   mask h fun r => right G j r ∨ (j.val+1=n ∧ r < 2))

theorem encoded (G : SimpleGraph (Pt h n)) : Code G (encode G) := by
  constructor <;> intro j hj r hr <;> simp [col,encode,hj,hr]

theorem mask_ext {a b : Mask h} (h : ∀ r < h, (r ∈ a.val ↔ r ∈ b.val)) : a = b := by
  apply Subtype.ext
  ext r
  exact ⟨fun e => (h r (bounded e)).mp e, fun e => (h r (bounded e)).mpr e⟩

theorem Code.eq {w : Fin n → Col h} (hc : Code G w) : encode G = w := by
  funext j
  have H (u : Fin n → Col h) : col u j.val = u j := dif_pos j.isLt
  rw [← H (encode G),← H w]
  exact Prod.ext (mask_ext fun r hr =>
    ((encoded G).1 _ j.isLt _ hr).trans (hc.1 _ j.isLt _ hr).symm)
    (mask_ext fun r hr => ((encoded G).2 _ j.isLt _ hr).trans (hc.2 _ j.isLt _ hr).symm)

theorem Good.caps (hh : 2 ≤ h) (_hn : 2 ≤ n)
    (g : G ≤ grid h n) (hg : Good G) : Capped G := by
  intro j hj ha
  let x : Pt h n := (⟨0,by omega⟩,⟨j,hj⟩)
  have H := (four_slots g x).symm.trans (hg.1 x)
  change bit (0 < j ∧ right G (j-1) 0) + bit (right G j 0) + bit (down G j 0) +
    bit (0 < 0 ∧ down G j (0-1)) = 2 at H
  have stop : right G j 0 → j+1 < n := fun e => (right_bound e).2
  unfold bit at H
  split_ifs at H <;> grind

theorem Code.ends {w : Fin n → Col h} (hn : 2 ≤ n) (hc : Code G w) :
    port w n = tip h := by
  obtain _ | n := n
  · omega
  apply mask_ext
  intro r hr
  rw [port,hc.2 n (by omega) r hr]
  have he : ¬ right G n r := fun e => (lt_irrefl _) (right_bound e).2
  simp [tip,hr,he]

theorem Code.ports {w : Fin n → Col h} (hc : Code G w) {j r : ℕ}
    (hj : j < n) (hr : r < h) :
    r ∈ (port w j).val ↔ (0 < j ∧ right G (j-1) r) ∨ (j=0 ∧ r<2) := by
  cases j with
  | zero => simp [port,tip,hr]
  | succ j =>
    rw [port,hc.2 _ (by omega) _ hr]
    simp [Nat.ne_of_lt hj]

theorem decode_slots (hn : 2 ≤ n) {j r : ℕ} (hj : j < n) (hr : r < h)
    (hg : Capped G) {w : Fin n → Col h} (hc : Code G w) :
    bit (r ∈ (port w j).val) + bit (r ∈ (port w (j+1)).val) +
      bit (r ∈ (col w j).1.val) + bit (0 < r ∧ r-1 ∈ (col w j).1.val) =
    bit (0 < j ∧ right G (j-1) r) + bit (right G j r) +
      bit (down G j r) + bit (0 < r ∧ down G j (r-1)) := by
  rw [hc.ports hj hr,show port w (j+1) = (col w j).2 from rfl,
    hc.2 _ hj _ hr,hc.1 _ hj _ hr,hc.1 _ hj (r-1) (by omega)]
  have stop : right G j r → j+1 < n := fun e => (right_bound e).2
  have edge := hg j hj
  by_cases H : j = 0 ∨ j+1 = n
  · have he := edge H
    rcases show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega with rfl|rfl|hi
    · simp [bit,cap,H,he]; split_ifs <;> grind
    · simp [bit,cap,H,he]; split_ifs <;> grind
    · simp [cap, show ¬r<2 by omega, show r ≠ 0 by omega, show r-1 ≠ 0 by omega]
  · simp [cap,show j ≠ 0 by omega,show j+1 ≠ n by omega]

theorem code_degree (hn : 2 ≤ n) (g : G ≤ grid h n)
    (hg : Capped G) {w : Fin n → Col h} (hc : Code G w) :
    Qual w ↔ ∀ x, (G.neighborSet x).ncard = 2 := by
  constructor
  · intro hq x
    rw [four_slots g,← decode_slots hn x.2.isLt x.1.isLt hg hc]
    exact (hq _ x.2.isLt).2 _ x.1.isLt
  intro d j hj
  constructor
  · intro r hr
    exact (down_bound ((hc.1 j hj r (bounded hr)).mp hr).1).1
  · intro r hr
    rw [decode_slots hn hj hr hg hc]
    let x : Pt h n := (⟨r,hr⟩,⟨j,hj⟩)
    exact (four_slots g x).symm.trans (d x)

def arrow (w : Fin n → Col h) (x y : Pt h n) : Prop :=
  (x.1.val+1 = y.1.val ∧ x.2 = y.2 ∧
    (x.1.val ∈ (col w x.2).1.val ∨ cap n x.2 x.1)) ∨
  (x.2.val+1 = y.2.val ∧ x.1 = y.1 ∧ x.1.val ∈ (col w x.2).2.val)

def net (w : Fin n → Col h) : SimpleGraph (Pt h n) where
  Adj x y := arrow w x y ∨ arrow w y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by simp [arrow]⟩

theorem in_grid (w : Fin n → Col h) : net w ≤ grid h n := by
  intro x y e
  rw [grid,boxProd_adj,pathGraph_adj,pathGraph_adj]
  change arrow w x y ∨ arrow w y x at e
  unfold arrow at e
  grind

theorem net_down (w : Fin n → Col h) {x y : Pt h n}
    (hr : x.1.val + 1 = y.1.val) (hj : x.2 = y.2) :
    (net w).Adj x y ↔ x.1.val ∈ (col w x.2).1.val ∨ cap n x.2 x.1 := by
  change arrow w x y ∨ arrow w y x ↔ _
  unfold arrow
  grind

theorem net_right (w : Fin n → Col h) {x y : Pt h n}
    (hj : x.2.val + 1 = y.2.val) (hr : x.1 = y.1) :
    (net w).Adj x y ↔ x.1.val ∈ (col w x.2).2.val := by
  change arrow w x y ∨ arrow w y x ↔ _
  unfold arrow
  grind

theorem grid_ext {K : SimpleGraph (Pt h n)} (g : G ≤ grid h n) (k : K ≤ grid h n)
    (hv : ∀ x y : Pt h n, x.1.val+1 = y.1.val → x.2 = y.2 → (G.Adj x y ↔ K.Adj x y))
    (hh : ∀ x y : Pt h n, x.2.val+1 = y.2.val → x.1 = y.1 → (G.Adj x y ↔ K.Adj x y)) :
    G = K := by
  ext x y
  by_cases e : (grid h n).Adj x y
  · rw [grid,boxProd_adj,pathGraph_adj,pathGraph_adj] at e
    rcases e with ⟨a|a,b⟩|⟨a|a,b⟩
    · exact hv _ _ a b
    · rw [G.adj_comm,K.adj_comm]; exact hv _ _ a b.symm
    · exact hh _ _ a b
    · rw [G.adj_comm,K.adj_comm]; exact hh _ _ a b.symm
  · exact iff_of_false (fun e' => e (g e')) (fun e' => e (k e'))

theorem restore (g : G ≤ grid h n) (he : Capped G) {w : Fin n → Col h} (hc : Code G w) :
    net w = G := by
  apply grid_ext (in_grid w) g
  · intro x y hr hj
    rw [net_down _ hr hj,← down_at hr hj,hc.1 _ x.2.isLt _ x.1.isLt]
    have cap_edge : cap n x.2 x.1 → down G x.2 x.1 := by
      rintro ⟨ha,hb⟩
      rw [ha]; exact he _ x.2.isLt hb
    tauto
  · intro x y hj hr
    rw [net_right _ hj hr,← right_at hj hr,hc.2 _ x.2.isLt _ x.1.isLt]
    simp [show x.2.val+1 ≠ n by omega]

theorem net_caps (hh : 2 ≤ h) (w : Fin n → Col h) : Capped (net w) := by
  intro j hj hc
  let x : Pt h n := (⟨0,by omega⟩,⟨j,hj⟩)
  let y : Pt h n := (⟨1,by omega⟩,⟨j,hj⟩)
  exact ⟨x,y,Or.inl (Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,hc⟩⟩),rfl,rfl,rfl,rfl⟩

theorem net_code {w : Fin n → Col h} (hw : Qual w) (he : port w n = tip h)
    (no : ∀ j < n, j = 0 ∨ j+1 = n → 0 ∉ (col w j).1.val) :
    Code (net w) w := by
  constructor
  · intro j hj r hr
    constructor
    · intro e
      let x : Pt h n := (⟨r,hr⟩,⟨j,hj⟩)
      let y : Pt h n := (⟨r+1,(hw j hj).1 _ e⟩,⟨j,hj⟩)
      refine ⟨⟨x,y,Or.inl (Or.inl ⟨rfl,rfl,Or.inl e⟩),rfl,rfl,rfl,rfl⟩,?_⟩
      rintro ⟨rfl,b⟩
      exact no j hj b e
    · rintro ⟨⟨x,y,e,rfl,hr',rfl,hj'⟩,hn⟩
      exact ((net_down w hr'.symm (Fin.ext hj'.symm)).mp e).resolve_right hn
  · intro j hj r hr
    by_cases he' : j+1=n
    · have ht : (col w j).2 = tip h := by
        change port w (j+1) = _
        rw [he',he]
      have stop : ¬right (net w) j r := fun e => by have := (right_bound e).2; omega
      simp [ht,tip,stop,hr,he']
    · have hj' : j+1<n := by omega
      let x : Pt h n := (⟨r,hr⟩,⟨j,hj⟩)
      let y : Pt h n := (⟨r,hr⟩,⟨j+1,hj'⟩)
      rw [show right (net w) j r ↔ (net w).Adj x y from right_at (x := x) (y := y) rfl rfl,
        net_right _ (show x.2.val+1 = y.2.val from rfl) rfl]
      simp [he',x]

/-- An accepted word gives a connected set of selected edges. -/
theorem net_together (hh : 2 ≤ h) (hn : 2 ≤ n)
    {w : Fin n → Col h} (hw : Qual w)
    (hz : ∀ a, Trace w a → ¬ Seen n a) : Together (net w) := by
  intro c hc
  let base : Pt h n := (⟨0,by omega⟩,⟨0,by omega⟩)
  let pt (j r : ℕ) : Pt h n := (⟨min r (h-1),by omega⟩,⟨min j (n-1),by omega⟩)
  let a (j : ℕ) := mask h fun r => ¬ (c (pt j r) ↔ c base)
  have p (j r : ℕ) (hj : j < n) (hr : r < h) :
      pt j r = (⟨r,hr⟩,⟨j,hj⟩) := pt_eq (by dsimp [pt];omega) (by dsimp [pt];omega)
  have color (j r : ℕ) (hr : r < h) :
      r ∈ (a j).val ↔ ¬ (c (pt j r) ↔ c base) := by simp [a,hr]
  have trace : Trace w a := by
    constructor
    · intro r hr
      rw [color _ _ (by omega),not_not]
      have ee : (net w).Adj base (pt 0 1) := by
        rw [p 0 1 (by omega) (by omega)]
        exact Or.inl (Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,Or.inl rfl⟩⟩)
      rcases show r=0 ∨ r=1 by omega with rfl|rfl
      · rw [p 0 0 (by omega) (by omega)]
      · exact (hc _ _ ee).symm
    · intro j hj
      constructor
      · intro r hr
        have ht := (hw j hj).1 r hr
        have e : (net w).Adj (pt j r) (pt j (r+1)) := by
          rw [p j r hj (by omega),p j (r+1) hj ht]
          exact Or.inl (Or.inl ⟨rfl,rfl,Or.inl hr⟩)
        rw [color _ _ (by omega),color _ _ ht,hc _ _ e]
      · intro r hr
        have ht := bounded hr
        by_cases hj' : j+1 < n
        · have e : (net w).Adj (pt j r) (pt (j+1) r) := by
            rw [p _ _ hj ht,p _ _ hj' ht]
            exact Or.inl (Or.inr ⟨rfl,rfl,hr⟩)
          rw [color _ _ ht,color _ _ ht,hc _ _ e]
        · have e : pt j r = pt (j+1) r := pt_eq rfl (by dsimp [pt];omega)
          rw [color _ _ ht,color _ _ ht,e]
  have con (x : Pt h n) : c x ↔ c base := by
    by_contra ne
    refine hz a trace ⟨x.2,x.2.isLt,x.1, (color _ _ x.1.isLt).mpr ?_⟩
    rw [p _ _ x.2.isLt x.1.isLt]
    exact ne
  exact fun x y => (con x).trans (con y).symm

/-- Two copies of the top edge at an end would isolate its endpoints. -/
theorem no_duplicate (hh : 2 ≤ h) (hn : 2 ≤ n)
    {w : Fin n → Col h} (hw : Qual w) (he : port w n = tip h)
    (ht : Together (net w)) (j : ℕ) (hj : j < n) (hj' : j = 0 ∨ j+1 = n) :
    0 ∉ (col w j).1.val := by
  intro hv
  have boundary (r : ℕ) (hr : r < 2) :
      (j = 0 ∧ r ∈ (port w j).val) ∨ (j+1 = n ∧ r ∈ (port w (j+1)).val) := by
    rcases hj' with a | a
    · exact Or.inl ⟨a,by rw [a,port]; exact mask_mem.mpr ⟨by omega,hr⟩⟩
    · exact Or.inr ⟨a,by rw [a,he]; exact mask_mem.mpr ⟨by omega,hr⟩⟩
  have stop (r : ℕ) (hr : r < 2) :
      (0 < j → r ∉ (port w j).val) ∧ (j+1 < n → r ∉ (port w (j+1)).val) ∧
      (r = 1 → 1 ∉ (col w j).1.val) := by
    have hb := boundary r hr
    have hd := (hw j hj).2 r (by omega)
    rcases show r=0 ∨ r=1 by omega with rfl|rfl
    · simp [bit,hv] at hd
      split_ifs at hd <;> grind
    · simp [bit,hv] at hd
      split_ifs at hd <;> grind
  let test (x : Pt h n) := x.2.val = j ∧ x.1.val < 2
  have ar (x y : Pt h n) (ha : arrow w x y) : test x ↔ test y := by
    unfold test
    rcases ha with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · by_cases e : x.2.val = j ∧ x.1.val = 1
      · have hx := (stop 1 (by omega)).2.2 rfl
        rw [e.1,e.2] at h₃
        simp [hx,cap] at h₃
      · rw [← h₂];omega
    · change x.1.val ∈ (port w (x.2.val+1)).val at h₃
      rw [h₁] at h₃
      constructor
      · rintro ⟨a,b⟩
        rw [← h₁,a] at h₃
        exact False.elim ((stop _ b).2.1 (by omega) h₃)
      · rintro ⟨a,b⟩
        rw [h₂,a] at h₃
        exact False.elim ((stop _ b).1 (by omega) h₃)
  have H := ht test (fun x y e => Or.elim e (ar x y) (fun h => (ar y x h).symm))
  let x : Pt h n := (⟨0,by omega⟩,⟨j,hj⟩)
  have imp (k) (hk : k < n) : k = j := (H x (⟨0,by omega⟩,⟨k,hk⟩)).mp ⟨rfl,show 0 < 2 from by decide⟩ |>.1
  have := imp 0 (by omega)
  have := imp 1 (by omega)
  omega

theorem net_zero (hh : 2 ≤ h) (hn : 2 ≤ n) {w : Fin n → Col h} (hg : Good (net w))
    (a : ℕ → Mask h) (ha : Trace w a) : ¬ Seen n a := by
  let p : Pt h n := (⟨0,by omega⟩,⟨n-1,by omega⟩)
  let q : Pt h n := (⟨1,by omega⟩,⟨n-1,by omega⟩)
  have pq : (net w).Adj p q :=
    Or.inl (Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,Or.inr (show n-1+1=n by omega)⟩⟩)
  let c (x : Pt h n) := x.1.val ∈ (a x.2.val).val
  have edge (x y : Pt h n) (e : arrow w x y) (hne : s(x,y) ≠ s(p,q)) : c x ↔ c y := by
    unfold c
    have links := ha.2 _ x.2.isLt
    rcases e with ⟨hr,hj,hm | ⟨h₀,h₁|h₁⟩⟩ | ⟨hj,hr,hm⟩
    · rw [← hj,← hr]
      exact links.1 _ hm
    · rw [← hj,← hr,h₀,h₁]
      exact iff_of_false (ha.1 _ (by omega)) (ha.1 _ (by omega))
    · have e₁ : x = p := pt_eq h₀ (by dsimp [p]; omega)
      have e₂ : y = q := pt_eq (by dsimp [q];omega) (by dsimp [q]; rw [← hj];omega)
      exact False.elim (hne (by rw [e₁,e₂]))
    · rw [← hj,← hr]
      exact links.2 _ hm
  have off (x y) (e : (net w).Adj x y) (hne : s(x,y) ≠ s(p,q)) : c x ↔ c y :=
    Or.elim e (fun h => edge x y h hne)
      (fun h => (edge y x h (by rwa [Sym2.eq_swap])).symm)
  have hclose := hg.no_bridge pq c off
  have all (x y) (e : (net w).Adj x y) : c x ↔ c y := by
    by_cases hc : s(x,y) = s(p,q)
    · rcases Sym2.eq_iff.mp hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hclose
      · exact hclose.symm
    · exact off x y e hc
  rintro ⟨j,hj,r,hr⟩
  let u : Pt h n := (⟨r,bounded hr⟩,⟨j,hj⟩)
  let z : Pt h n := (⟨0,by omega⟩,⟨0,by omega⟩)
  exact ha.1 0 (by omega) ((hg.2 c all u z).mp hr)

theorem decoded (hh : 2 ≤ h) (hn : 2 ≤ n) {w : Fin n → Col h}
    (hw : run next (start h) w = start h) :
    Good (net w) ∧ encode (net w) = w := by
  obtain ⟨he,hq,hz⟩ := (closed_iff _).mp hw
  have ht := net_together hh hn hq hz
  have hc := net_code hq he (no_duplicate hh hn hq he ht)
  exact ⟨⟨(code_degree hn (in_grid w) (net_caps hh w) hc).mp hq,ht⟩,hc.eq⟩

theorem roundtrip (hh : 2 ≤ h) (hn : 2 ≤ n) (g : G ≤ grid h n) (hg : Good G) :
    run next (start h) (encode G) = start h ∧ net (encode G) = G := by
  have he := hg.caps hh hn g
  have hc := encoded G
  have H := restore g he hc
  exact ⟨(closed_iff _).mpr ⟨hc.ends hn,(code_degree hn g he hc).mpr hg.1,
    net_zero hh hn (H.symm ▸ hg : Good (net (encode G)))⟩,H⟩

theorem counted (hh : 2 ≤ h) (hn : 2 ≤ n) :
    (Cycles (grid h n)).ncard =
      Fintype.card {w : Fin n → Col h // run next (start h) w = start h} := by
  let T := {w : Fin n → Col h // run next (start h) w = start h}
  let f (w : T) := (net w.val).edgeSet
  have inj : Function.Injective f := by
    intro x y e
    have same := SimpleGraph.edgeSet_injective e
    apply Subtype.ext
    exact (decoded hh hn x.property).2.symm.trans
      ((congrArg encode same).trans (decoded hh hn y.property).2)
  have eq : Cycles (grid h n) = Set.range f := by
    ext E
    constructor
    · intro e
      obtain ⟨K,hk,hg,rfl⟩ := from_cycle e
      obtain ⟨ha,hb⟩ := roundtrip hh hn hk hg
      exact ⟨⟨encode K,ha⟩,congrArg SimpleGraph.edgeSet hb⟩
    · rintro ⟨w,rfl⟩
      exact to_cycle (⟨0,by omega⟩,⟨0,by omega⟩) (in_grid w.val) (decoded hh hn w.property).1
  rw [eq,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]

/-! ### Short return words

The perimeter works for two columns. For three columns and even height,
use the whole left column and a zigzag on the other two. -/

def spine (h : ℕ) := mask h fun r => 0 < r ∧ r + 1 < h
def outer (h : ℕ) := mask h fun r => r = 0 ∨ r+1 = h
def full (h : ℕ) := mask h fun _ => True
def zig (h : ℕ) := mask h fun r => r % 2 = 1 ∧ r+1 < h
def zag (h : ℕ) := mask h fun r => 0 < r ∧ r % 2 = 0 ∧ r+1 < h

theorem valid_left (hh : 2 ≤ h) : valid (tip h) (spine h) (outer h) := by
  constructor
  · intro r hr; exact (mask_mem.mp hr).2.2
  · intro r hr
    simp only [tip,spine,outer,mask_mem,bit]
    split_ifs <;> omega

theorem valid_middle (hh : 2 ≤ h) (he : h % 2 = 0) :
    valid (outer h) (zig h) (full h) := by
  constructor
  · intro r hr; exact (mask_mem.mp hr).2.2
  · intro r hr
    simp only [outer,zig,full,mask_mem,and_true,bit]
    split_ifs <;> omega

theorem valid_end (hh : 2 ≤ h) (he : h % 2 = 0) :
    valid (full h) (zag h) (tip h) := by
  constructor
  · intro r hr; exact (mask_mem.mp hr).2.2.2
  · intro r hr
    simp only [full,zag,tip,mask_mem,and_true,bit]
    split_ifs <;> omega

theorem propagate_left (a b : Mask h) (hz : zeroTop a)
    (ha : linked (spine h) (outer h) a b) :
    (∀ r, r ∉ a.val) ∧ (∀ r < h, r = 0 ∨ r+1=h → r ∉ b.val) := by
  have hs (r : ℕ) : r ∉ a.val := by
    induction r with
    | zero => exact hz 0 (by omega)
    | succ r ih =>
      intro e
      have hr := bounded e
      by_cases hp : 0 < r
      · exact ih ((ha.1 r (mask_mem.mpr ⟨by omega,hp,hr⟩)).mpr e)
      exact hz _ (by omega) e
  exact ⟨hs, fun r hr ht e => hs r ((ha.2 r (mask_mem.mpr ⟨hr,ht⟩)).mpr e)⟩

theorem propagate_right (_hh : 2 ≤ h) (a : Mask h)
    (hs : ∀ r < h, r = 0 ∨ r+1=h → r ∉ a.val)
    (hv : ∀ r, 0 < r → r+1 < h → (r ∈ a.val ↔ r+1 ∈ a.val)) :
    ∀ r, r ∉ a.val := by
  have aux (k : ℕ) : ∀ r, 0 < r → r+k+1 = h → r ∉ a.val := by
    induction k with
    | zero => intro r hr hr'; exact hs _ (by omega) (Or.inr (by omega))
    | succ k ih =>
      intro r hr hr' e
      exact ih (r+1) (by omega) (by omega) ((hv r hr (by omega)).mp e)
  intro r e
  have hr := bounded e
  by_cases h0 : r = 0
  · exact hs _ hr (Or.inl h0) e
  exact aux (h-r-1) r (by omega) (by omega) e

theorem two (hh : 2 ≤ h) : ∃ w : Fin 2 → Col h, run next (start h) w = start h := by
  let w : Fin 2 → Col h := ![(spine h, outer h), (spine h,tip h)]
  refine ⟨w,(closed_iff w).mpr ⟨rfl,?_,?_⟩⟩
  · intro j hj
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact valid_left hh
    · obtain ⟨a,b⟩ := valid_left hh
      change valid (outer h) (spine h) (tip h)
      exact ⟨a,fun r hr => by rw [Nat.add_comm (bit (r ∈ (outer h).val))]; exact b _ hr⟩
  · intro a ha
    obtain ⟨hl,hs⟩ := propagate_left _ _ ha.1 (ha.2 0 (by omega))
    have e : linked (spine h) (tip h) (a 1) (a 2) := ha.2 1 (by omega)
    have hr := propagate_right hh _ hs (fun r hr he => e.1 r (mask_mem.mpr ⟨by omega,hr,he⟩))
    rintro ⟨j,hj,r,he⟩
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact hl r he
    · exact hr r he

theorem three (hh : 2 ≤ h) (he : h % 2 = 0) :
    ∃ w : Fin 3 → Col h, run next (start h) w = start h := by
  let w : Fin 3 → Col h := ![(spine h,outer h),(zig h,full h),(zag h,tip h)]
  refine ⟨w,(closed_iff w).mpr ⟨rfl,?_,?_⟩⟩
  · intro j hj
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
    · exact valid_left hh
    · exact valid_middle hh he
    · exact valid_end hh he
  · intro a ha
    obtain ⟨hl,hs⟩ := propagate_left _ _ ha.1 (ha.2 0 (by omega))
    have mid : linked (zig h) (full h) (a 1) (a 2) := ha.2 1 (by omega)
    have last : linked (zag h) (tip h) (a 2) (a 3) := ha.2 2 (by omega)
    have cross (r) (hr : r < h) : r ∈ (a 1).val ↔ r ∈ (a 2).val :=
      mid.2 r (mask_mem.mpr ⟨hr,trivial⟩)
    have hr := propagate_right hh _ hs (by
      intro r hr ht
      by_cases p : r%2=1
      · exact mid.1 r (mask_mem.mpr ⟨by omega,p,ht⟩)
      rw [cross _ (by omega),cross _ ht]
      exact last.1 r (mask_mem.mpr ⟨by omega,hr,by omega,ht⟩))
    rintro ⟨j,hj,r,ht⟩
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
    · exact hl r ht
    · exact hr r ht
    · exact hr r ((cross _ (bounded ht)).mpr ht)

end
end Strip

open private rectangular cycleCount rectangle GridVertex from OMAStatements.S_arxiv_2109_07875
open OMA.S_arxiv_2109_07875 Filter Strip
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2109_07875_R1.H2 := by
  intro m hm
  let s := if Odd m then 1 else 2
  have hh : 2 ≤ m+1 := by omega
  have hs : s = 2 ∨ s = 1 ∧ ∃ w : Fin 3 → Col (m+1), run Strip.next (start (m+1)) w = start (m+1) := by
    dsimp [s]
    split
    · rename_i ho
      obtain ⟨k,hk⟩ := ho
      exact Or.inr ⟨rfl,three hh (by omega)⟩
    · exact Or.inl rfl
  obtain ⟨b,r,hb,hr,hlim⟩ := transfer_asymptotic Strip.next (start _) (two hh) s hs
  refine ⟨b,r,hb,hr,hlim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hsn : 2 ≤ s*n := by rcases hs with h | ⟨h,_⟩ <;> rw [h] <;> omega
  change (Fintype.card {w : Fin (s*n) → Col (m+1) //
    run Strip.next (start (m+1)) w = start (m+1)} : ℝ) / r^n =
    ((Cycles (grid (m+1) (s*n))).ncard : ℝ) / r^n
  rw [counted hh hsn]
