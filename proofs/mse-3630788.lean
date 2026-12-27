import OMAStatements.S_mse_3630788
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

-- Problem: Open questions in Probability
-- Upstream: formal-conjectures statements/mse-3630788.lean:0 (declaration OMA.S_mse_3630788.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://math.stackexchange.com/questions/3630788 (Guilherme takata, CC BY-SA)
-- Examples: binary and four-letter Chvátal–Sankoff constants, see
-- https://teorth.github.io/optimizationproblems/constants/31a.html
-- https://teorth.github.io/optimizationproblems/constants/31b.html
-- Background: Chvátal–Sankoff on the limit, Alexander (1994) on convergence
-- rates, Hauser–Martinez–Matzinger on large deviation block bounds.
-- Crux: cut on a deterministic antidiagonal, dropping at most one match.
-- Sum the tilted means over all shapes on this diagonal. Independence
-- allows iteration even though the optimal cut location is random.
-- Symmetrization and a cosh estimate control the price of this sum.

section
open OMA.S_mse_3630788 Filter Topology
namespace RandomMatches
open scoped Classical

variable {x y z : Word} {k i j : ℕ}

lemma boundA (h : Align x y k) : k ≤ x.length := by
  induction h <;> simp_all; omega

lemma best (x y : Word) : Align x y (Nat.findGreatest (Align x y) x.length) :=
  Nat.findGreatest_spec (Nat.zero_le _)
    (by induction x <;> (try induction y) <;> constructor <;> assumption)

lemma liftA (h : Align x y k) : (k : ℝ) ≤ score x y :=
  Nat.cast_le.2 (Nat.le_findGreatest (boundA h) h)

lemma flipA {x y k} : Align x y k → Align y x k
  | .nil => .nil
  | .left h => .right (flipA h)
  | .right h => .left (flipA h)
  | .keep h => .keep (flipA h)

lemma sym (x y : Word) : score x y = score y x :=
  le_antisymm (liftA (flipA (best _ _))) (liftA (flipA (best _ _)))

lemma joinA {x y k u v l} (g : Align u v l) : Align x y k → Align (x ++ u) (y ++ v) (l+k)
  | .nil => g
  | .left h => .left (joinA g h)
  | .right h => .right (joinA g h)
  | .keep h => .keep (joinA g h)

lemma joinScore (x y u v : Word) :
    score x y + score u v ≤ score (x ++ u) (y ++ v) := by
  simpa only [Nat.cast_add,score,add_comm] using liftA (joinA (best u v) (best x y))

inductive Change : Word → Word → Prop
  | now {a b : ℕ} {x : Word} : Change (a :: x) (b :: x)
  | later {a : ℕ} {x y : Word} : Change x y → Change (a :: x) (a :: y)

lemma dropA {x y z k} : Align x y k → Change x z → ∃ l, Align z y l ∧ k ≤ l+1
  | .left h, .now => ⟨_, .left h, by omega⟩
  | .left h, .later q => let ⟨l,a,b⟩ := dropA h q; ⟨l, .left a, b⟩
  | .right h, q => let ⟨l,a,b⟩ := dropA h q; ⟨l, .right a, b⟩
  | .keep h, .now => ⟨_, .left (.right h), le_rfl⟩
  | .keep h, .later q => let ⟨l,a,b⟩ := dropA h q; ⟨l+1, .keep a, by omega⟩
  | .nil, q => nomatch q

lemma oneLetter {t : ℝ} (ht : 0 < t) (h : Change x z) (y : Word) :
    t * score x y ≤ t * score z y + t := by
  obtain ⟨l,hl,e⟩ := dropA (best x y) h
  have : score x y ≤ l + 1 := by unfold score; exact_mod_cast e
  nlinarith [liftA hl]

lemma cut {x y k} : Align x y k → ∀ d ≤ x.length + y.length, ∃ i j u v : ℕ, i + j = d ∧ i ≤ x.length ∧
    j ≤ y.length ∧ Align (x.take i) (y.take j) u ∧ Align (x.drop i) (y.drop j) v ∧ k ≤ u+v+1
  | h, 0, _ => ⟨0,0,0,_,rfl,by simp,by simp,.nil,h,by omega⟩
  | .left h, d+1, hd =>
    let ⟨i,j,u,v,e,hx,hy,p,q,r⟩ := cut h d (by simp at hd; omega)
    ⟨i+1,j,u,v,by omega,Nat.succ_le_succ hx,hy,.left p,q,r⟩
  | .right h, d+1, hd =>
    let ⟨i,j,u,v,e,hx,hy,p,q,r⟩ := cut h d (by simp at hd; omega)
    ⟨i,j+1,u,v,by omega,hx,Nat.succ_le_succ hy,.right p,q,r⟩
  | .keep h, 1, _ => ⟨1,0,0,_,rfl,by simp,by simp,.left .nil,.right h,by omega⟩
  | .keep h, d+2, hd =>
    let ⟨i,j,u,v,e,hx,hy,p,q,r⟩ := cut h d (by simp at hd; omega)
    ⟨i+1,j+1,u+1,v,by omega,Nat.succ_le_succ hx,Nat.succ_le_succ hy,.keep p,q,by omega⟩
  | .nil, _+1, hd => by simp at hd

variable (K : ℕ)

lemma letter_le {f g : ℕ → ℝ} (h : ∀ a ∈ Finset.range (K+2), f a ≤ g a) :
    letter K f ≤ letter K g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

lemma letter_const (c : ℝ) : letter K (fun _ => c) = c := by
  unfold letter
  simp
  field_simp

lemma letter_add (f g : ℕ → ℝ) :
    letter K (fun a => f a + g a) = letter K f + letter K g := by
  simp only [letter,Finset.sum_add_distrib,add_div]

lemma letter_mul (c : ℝ) (f : ℕ → ℝ) :
    letter K (fun a => c*f a) = c*letter K f := by
  simp only [letter,← Finset.mul_sum,mul_div_assoc]

lemma avg_le (n : ℕ) {f g : Word → ℝ} (h : ∀ x : Word, x.length = n → f x ≤ g x) :
    avg K n f ≤ avg K n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact letter_le K fun a _ => ih fun x hx => h _ (by simp [hx])

lemma avg_const (n : ℕ) (c : ℝ) : avg K n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih,letter_const]

lemma avg_add (n : ℕ) (f g : Word → ℝ) :
    avg K n (fun x => f x + g x) = avg K n f + avg K n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih,letter_add]

lemma avg_mul (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    avg K n (fun x => c * f x) = c * avg K n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,ih,letter_mul]

lemma avg_rmul (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    avg K n (fun x => f x * c) = avg K n f * c := by
  simpa only [mul_comm c] using avg_mul K n c f

lemma avg_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → Word → ℝ) :
    avg K n (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, avg K n (f a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,avg_const]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,avg_add,ih]

lemma avg_swap (i j : ℕ) (f : Word → Word → ℝ) :
    avg K i (fun x => avg K j (f x)) = avg K j (fun y => avg K i (fun x => f x y)) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => simp only [avg,letter,div_eq_mul_inv,avg_rmul,avg_sum,ih]

lemma avg_concat (i j : ℕ) (f : Word → ℝ) :
    avg K (i+j) f = avg K i fun x => avg K j fun y => f (x ++ y) := by
  induction i generalizing f with
  | zero => rw [zero_add]; rfl
  | succ i ih => rw [Nat.succ_add, avg, avg]; simp only [ih, List.cons_append]

lemma mean_le (i j : ℕ) {f g : Word → Word → ℝ}
    (h : ∀ x y : Word, x.length = i → y.length = j → f x y ≤ g x y) :
    mean K i j f ≤ mean K i j g :=
  avg_le K i fun x hx => avg_le K j fun y hy => h x y hx hy

lemma mean_mul (i j : ℕ) (c : ℝ) (f : Word → Word → ℝ) :
    mean K i j (fun x y => c * f x y) = c * mean K i j f := by
  simp only [mean,avg_mul]

lemma pair_concat (i j u v : ℕ) (f : Word → Word → ℝ) :
    mean K (i+u) (j+v) f =
      mean K i j fun x y => mean K u v fun z w => f (x ++ z) (y ++ w) := by
  simp only [mean, avg_concat]
  exact congrArg (avg K i) (funext fun x => avg_swap K u j _)

lemma ind_prod (t : ℝ) (i j u v : ℕ) :
    mean K (i+u) (j+v) (fun x y => Real.exp (t * score (x.take i) (y.take j)) *
      Real.exp (t * score (x.drop i) (y.drop j))) ≤ moment K t i j * moment K t u v := by
  rw [pair_concat]
  trans mean K i j (fun x y => Real.exp (t * score x y) * moment K t u v)
  · exact mean_le K i j fun x y hx hy => by
      simp only [List.take_left' hx,List.take_left' hy,List.drop_left' hx,List.drop_left' hy]
      exact (mean_mul K _ _ _ _).le
  · simp only [moment,mean,avg_rmul,le_refl]

lemma super (i j u v : ℕ) :
    mean K i j score + mean K u v score ≤ mean K (i+u) (j+v) score := by
  rw [pair_concat]
  exact le_of_eq_of_le (by simp only [mean,avg_add,avg_const])
    (mean_le K _ _ fun x y _ _ => mean_le K _ _ fun z w _ _ => joinScore x y z w)

lemma sym_bound (i j : ℕ) : 2 * mean K i j score ≤ μ K (i+j) := by
  have e : mean K j i score = mean K i j score := by
    unfold mean
    rw [avg_swap]
    exact congrArg (avg K i) (funext fun x => congrArg (avg K j) (funext fun y => sym y x))
  have h := super K i j j i
  rw [e, Nat.add_comm j i, ← two_mul] at h
  exact h

lemma convex (n : ℕ) (f : Word → ℝ) :
    Real.exp (avg K n f) ≤ avg K n (fun x => Real.exp (f x)) := by
  let a := avg K n f
  calc
    _ = avg K n (fun x => Real.exp a * (f x + (-a+1))) := by
      rw [avg_mul,avg_add,avg_const]
      change Real.exp a = Real.exp a * (a + (-a + 1))
      ring
    _ ≤ _ := by
      apply avg_le K
      intro x _
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-a)) (Real.exp_pos a).le
      rwa [← Real.exp_add, show a + (f x-a) = f x by ring, sub_eq_add_neg, add_assoc] at h

lemma jensen (t : ℝ) (i j : ℕ) :
    Real.exp (t * mean K i j score) ≤ moment K t i j := by
  rw [← mean_mul]
  exact (convex K i _).trans (avg_le K i fun x _ => convex K j (fun y => t * score x y))

lemma moment_pos (t : ℝ) (i j : ℕ) : 0 < moment K t i j :=
  (Real.exp_pos _).trans_le (jensen K t i j)

lemma posZ (m : ℕ) (t : ℝ) : 0 < partition K m t :=
  Finset.sum_pos (fun _ _ => moment_pos K _ _ _) ⟨0, by simp⟩

lemma diff_avg {n : ℕ} {a b : Word → ℝ} {t : ℝ} (h : ∀ x, a x ≤ b x + t) :
    avg K n a ≤ avg K n b + t :=
  (avg_le K n fun x _ => h x).trans_eq (by rw [avg_add,avg_const])

lemma center {t : ℝ} (f : ℕ → ℝ) (h : ∀ a b, f a ≤ f b + t)
    {a : ℕ} (ha : a ∈ Finset.range (K+2)) :
    |f a - letter K f| ≤ radius K * t := by
  let s := Finset.range (K+2)
  have he : ∑ b ∈ s.erase a, (f a - f b) =
      ((K:ℝ)+2) * (f a - letter K f) := by
    have hz := Finset.sum_erase_add s (fun b => f a - f b) ha
    simp only [sub_self,add_zero] at hz
    rw [hz,Finset.sum_sub_distrib,Finset.sum_const]
    simp only [s,letter,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  have v : |∑ b ∈ s.erase a, (f a - f b)| ≤ ((K:ℝ)+1) * t := by
    calc
      _ ≤ ∑ b ∈ s.erase a, |f a - f b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ s.erase a, t := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_le]
        constructor <;> linarith [h a b,h b a]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (show a ∈ s from ha)]
        simp [s]
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (K:ℝ)+2)] at v
  unfold radius
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (K:ℝ)+2),mul_comm]
  exact v

lemma letter_exp {t : ℝ} (ht : 0 < t) (f : ℕ → ℝ) (h : ∀ a b, f a ≤ f b+t) :
    letter K (fun a => Real.exp (f a)) ≤
      Real.exp (letter K f + (radius K * t)^2/2) := by
  let r := radius K * t
  let u := letter K f
  have hr : 0 < r := by unfold r radius; positivity
  calc
    _ ≤ letter K (fun a => Real.exp u * (Real.cosh r + (Real.sinh r / r) * (f a + -u))) := by
      apply letter_le
      intro a ha
      have c : |(f a-u)/r| ≤ 1 := by
        rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
        exact center K f h ha
      have b := Real.exp_mul_le_cosh_add_mul_sinh c r
      rw [div_mul_cancel₀ _ hr.ne'] at b
      have z := mul_le_mul_of_nonneg_left b (Real.exp_pos u).le
      rw [← Real.exp_add,show u+(f a-u)=f a by ring] at z
      apply z.trans_eq
      ring
    _ = Real.exp u * Real.cosh r := by
      rw [letter_mul,letter_add,letter_const,letter_mul,letter_add,letter_const]
      change _ * (_ + _ * (u + -u)) = _
      ring
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq r) (Real.exp_pos _).le

lemma tilt (n : ℕ) {t : ℝ} (ht : 0 < t) (f : Word → ℝ)
    (h : ∀ x z, Change x z → f x ≤ f z + t) :
    avg K n (fun x => Real.exp (f x)) ≤ Real.exp (avg K n f + n * (radius K * t)^2/2) := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg,avg]
    refine (letter_le K fun a _ => ih (fun x => f (a :: x)) fun x z q => h _ _ (.later q)).trans
      ((letter_exp K ht _ fun a b => ?_).trans_eq ?_)
    · linarith [diff_avg K (n := n) fun x => h (a :: x) (b :: x) .now]
    · rw [letter_add, letter_const, Nat.cast_succ]
      ring_nf

lemma moment_upper {t : ℝ} (ht : 0 < t) (i j : ℕ) :
    moment K t i j ≤ Real.exp (t * mean K i j score + (i+j:ℝ)*(radius K * t)^2/2) := by
  refine (avg_le K i fun x _ => tilt K j ht (fun y => t * score x y) fun y z h => ?_).trans
    ((tilt K i ht _ fun x z h => ?_).trans_eq ?_)
  · simpa only [sym x y, sym x z] using oneLetter ht h x
  · linarith [diff_avg K (n := j) fun y => oneLetter ht h y]
  · simp only [avg_add, avg_const, mean, avg_mul]
    ring_nf

lemma log_upper (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (partition K m t) + t ≤
      t * (μ K (2*m) / 2 + 1) + m * (radius K * t)^2 + Real.log (2*(m:ℝ)+1) := by
  let B : ℝ := t * (μ K (2*m) / 2) + m * (radius K * t)^2
  have hz : partition K m t ≤ (2*(m:ℝ)+1) * Real.exp B := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (2*m+1), Real.exp B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h : i + (2*m-i) = 2*m := by simp at hi; omega
        have hu := sym_bound K i (2*m-i)
        rw [h] at hu
        apply (moment_upper K ht i (2*m-i)).trans
        rw [Real.exp_le_exp,← Nat.cast_add,h,Nat.cast_mul,Nat.cast_ofNat]
        unfold B
        nlinarith
      _ = _ := by simp
  have he := Real.log_le_log (posZ K m t) hz
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at he
  unfold B at he
  linarith

noncomputable def cell (t : ℝ) (u v i j : ℕ) (x y : Word) : ℝ :=
  if i ≤ u ∧ j ≤ v then Real.exp t * (Real.exp (t * score (x.take i) (y.take j)) *
    Real.exp (t * score (x.drop i) (y.drop j))) else 0

lemma pointwise {t : ℝ} (ht : 0 < t) (u v d : ℕ) (h : d ≤ u + v)
    (x y : Word) (hx : x.length = u) (hy : y.length = v) :
    Real.exp (t * score x y) ≤ ∑ i ∈ Finset.range (d+1), cell t u v i (d-i) x y := by
  obtain ⟨i,j,a,b,e,hi,hj,c,f,g⟩ := cut (best x y) d (by omega)
  have : score x y ≤ a + b + 1 := by unfold score; exact_mod_cast g
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => ?_) (Finset.mem_range.2 (show i < d+1 by omega)))
  · rw [show d-i=j by omega, cell, if_pos (by omega), ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith [liftA c, liftA f]
  · unfold cell
    split <;> positivity

lemma iter_bound (m : ℕ) {t : ℝ} (ht : 0 < t) (n u v : ℕ) (h : u+v=2*m*n) :
    moment K t u v ≤ (Real.exp t * partition K m t)^n := by
  induction n generalizing u v with
  | zero => simp_all [moment,mean,avg,score]
  | succ n ih =>
    rw [Nat.mul_succ] at h
    have := posZ K m t
    calc
      _ ≤ ∑ i ∈ Finset.range (2*m+1), mean K u v (cell t u v i (2*m-i)) :=
        (mean_le K u v (pointwise ht u v (2*m) (by omega))).trans_eq (by simp only [mean,avg_sum])
      _ ≤ ∑ i ∈ Finset.range (2*m+1),
          Real.exp t * (moment K t i (2*m-i) * (Real.exp t * partition K m t)^n) := by
        gcongr with i hi
        have := moment_pos K t i (2*m-i)
        unfold cell
        by_cases q : i ≤ u ∧ 2*m-i ≤ v
        · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le q
          simp only [if_pos q, mean_mul]
          gcongr
          exact (ind_prod K t i _ a b).trans
            (mul_le_mul_of_nonneg_left (ih a b (by simp at hi; omega)) this.le)
        · simp only [if_neg q, mean, avg_const]
          positivity
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, pow_succ']
        rfl

lemma subMean : Subadditive (fun n => -μ K n) := by
  intro i j
  rw [← neg_add,neg_le_neg_iff]
  exact super K i i j j

lemma lower : BddBelow (Set.range fun n : ℕ => -μ K n / n) := by
  refine ⟨-1, ?_⟩
  rintro z ⟨n,rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have b : μ K n ≤ mean K n n (fun _ _ => n) :=
    mean_le K n n fun x y hx _ => hx ▸ Nat.cast_le.2 (Nat.findGreatest_le _)
  simp only [mean, avg_const] at b
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

lemma upper_finite (m : ℕ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (m:ℝ) * t * (μ K n / n) ≤ Real.log (partition K m t) + t := by
  have e := (subMean K).apply_mul_add_le m n 0
  have hz : μ K 0 = 0 := by simp [μ,mean,avg,score]
  simp [hz] at e
  have b := (jensen K t (m*n) (m*n)).trans (iter_bound K m ht n (m*n) (m*n) (by ring))
  have p := Real.log_le_log (Real.exp_pos _) b
  rw [Real.log_exp,Real.log_pow,Real.log_mul (Real.exp_pos _).ne' (posZ K _ _).ne',
      Real.log_exp] at p
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  change t * μ K (m*n) ≤ _ at p
  linarith [mul_le_mul_of_nonneg_left e ht.le]

end RandomMatches

open RandomMatches

theorem OMA.solution : type_of% @OMA.S_mse_3630788.main := by
  intro K
  have lim : Tendsto (fun n : ℕ => μ K n / n) atTop (𝓝 (-(subMean K).lim)) := by
    simpa only [neg_div,neg_neg] using ((subMean K).tendsto_lim (lower K)).neg
  exact ⟨_, lim, fun n hn => by
    simpa only [neg_div,neg_neg] using neg_le_neg ((subMean K).lim_le_div (lower K) hn.ne'),
    fun m _ t ht => ⟨le_of_tendsto (lim.const_mul _)
      ((eventually_gt_atTop 0).mono fun _ hn => upper_finite K m ht hn), log_upper K m ht⟩⟩

end
