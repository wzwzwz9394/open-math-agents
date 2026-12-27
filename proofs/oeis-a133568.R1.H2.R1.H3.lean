import OMAReductions.R_oeis_a133568_R1_H2_R1

-- Algebraic transfer for the one-letter extension of a maximizing row.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300983 (generic specialization through lift_eval)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/301291 (transfer statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/175852 (extension reduction)
-- Credit: @qtyan0721, following @sunidhiashtekar and @Air-crypto.
-- H3 and the extension test are from #301291. The four markers and monomial
-- split follow @wzwzwz9394, parent note 2459812.

namespace Transfer

open OMA.S_oeis_a133568 Finset Filter MvPolynomial
variable {n m : ℕ}

abbrev Row (n : ℕ) := Fin n → ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def ev (r : Row n) : Poly n →+* ℚ := eval (fun i => (r i : ℚ))

/-- Avoid finitely many proper polynomial zero sets with positive integer inputs. -/
def gen (n : ℕ) : Filter (Row n) where
  sets := {s | ∃ p : Poly n, p ≠ 0 ∧ ∀ r, ev r p ≠ 0 → r ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨p,hp,h⟩ hst
    exact ⟨p,hp,fun r hr => hst (h r hr)⟩
  inter_sets := by
    rintro s t ⟨p,hp,h⟩ ⟨q,hq,g⟩
    refine ⟨p*q, mul_ne_zero hp hq, fun r hr => ?_⟩
    rw [map_mul] at hr
    exact ⟨h r (left_ne_zero_of_mul hr), g r (right_ne_zero_of_mul hr)⟩

theorem avoid {p : Poly n} (hp : p ≠ 0) : ∀ᶠ r in gen n, ev r p ≠ 0 :=
  ⟨p,hp,fun _ h => h⟩

instance gen_neBot : NeBot (gen n) := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨p,hp,h⟩
  apply hp
  let c : ℕ → ℚ := fun k => (k : ℚ)
  have hi : Function.Injective c := Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => Set.range c) (fun _ => Set.infinite_range_of_injective hi)
  intro x hx
  choose r hr using fun i => hx i (Set.mem_univ i)
  have he : (fun i => (r i : ℚ)) = x := funext hr
  rw [← he, map_zero]
  exact Classical.byContradiction fun hn => h r hn

theorem positive : ∀ᶠ r in gen n, ∀ i, 0 < r i := by
  apply eventually_all.mpr
  intro i
  filter_upwards [avoid (X_ne_zero (R := ℚ) i)] with r hr
  simp [ev] at hr
  exact Nat.pos_of_ne_zero hr

def bump (i : Fin n) (r : Row n) : Row n := fun j => r j + if j = i then 1 else 0

theorem bump_gen (i : Fin n) {P : Row n → Prop} (h : ∀ᶠ r in gen n, P r) :
    ∀ᶠ r in gen n, P (bump i r) := by
  obtain ⟨p,hp,h⟩ := h
  let d : Fin n → ℚ := fun j => if j = i then 1 else 0
  let q := bind₁ (fun j => X j + C (d j)) p
  have hq (x : Fin n → ℚ) : eval x q = eval (fun j => x j + d j) p := by
    change aeval x (bind₁ _ p) = aeval _ p
    rw [aeval_bind₁]
    simp
  have hn : q ≠ 0 := by
    intro h0
    apply hp
    apply MvPolynomial.funext_set (fun _ => Set.range (fun k : ℕ => (k : ℚ))) (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x _
    simpa [h0] using (hq (fun j => x j - d j)).symm
  filter_upwards [avoid hn] with r hr
  apply h
  unfold ev at *
  rw [hq] at hr
  simpa [bump, d] using hr

variable {r u : Row n} {f g : Row n → ℚ}

/-- The fraction is valid at the original row and wherever its guard is nonzero. -/
def Rep (r : Row n) (f : Row n → ℚ) : Prop :=
  ∃ p q : Poly n, ev r q ≠ 0 ∧ ∀ x, ev x q ≠ 0 → f x = ev x p / ev x q

theorem Rep.zero (r : Row n) : Rep r (fun _ => 0) :=
  ⟨0,1,by simp,fun _ _ => by simp⟩

theorem Rep.add (a : Rep r f) (b : Rep r g) : Rep r (fun x => f x + g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  refine ⟨p*t+s*q,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,fun x h => ?_⟩
  rw [map_mul] at h
  dsimp only
  rw [hf x (left_ne_zero_of_mul h), hg x (right_ne_zero_of_mul h), map_add, map_mul,
    map_mul, map_mul, div_add_div _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  ring

theorem Rep.sub (a : Rep r f) (b : Rep r g) : Rep r (fun x => f x - g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  refine ⟨p*t-s*q,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,fun x h => ?_⟩
  rw [map_mul] at h
  dsimp only
  rw [hf x (left_ne_zero_of_mul h), hg x (right_ne_zero_of_mul h), map_sub, map_mul,
    map_mul, map_mul, div_sub_div _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  ring

theorem Rep.mul (a : Rep r f) (b : Rep r g) : Rep r (fun x => f x * g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  refine ⟨p*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,fun x h => ?_⟩
  rw [map_mul] at h
  dsimp only
  rw [hf x (left_ne_zero_of_mul h), hg x (right_ne_zero_of_mul h), map_mul, map_mul,
    div_mul_div_comm]

theorem Rep.div (a : Rep r f) (b : Rep r g) (nz : g r ≠ 0) :
    Rep r (fun x => f x / g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  have hs : ev r s ≠ 0 := by
    intro he
    exact nz (by rw [hg r ht, he, zero_div])
  refine ⟨p*t*t,q*s*t,by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero hq hs) ht,
    fun x h => ?_⟩
  simp only [map_mul] at h
  have ht' := right_ne_zero_of_mul h
  have hq' := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  dsimp only
  rw [hf x hq', hg x ht']
  simp only [map_mul,mul_div_mul_right _ _ ht']
  rw [div_eq_mul_inv, inv_div, div_mul_div_comm]

/-- A pair that agrees generically also agrees at every common regular input. -/
theorem Rep.compare (a : Rep r f) (b : Rep u g) :
    (f =ᶠ[gen n] g ∧ (r = u → f r = g u)) ∨ (∀ᶠ x in gen n, f x ≠ g x) := by
  obtain ⟨p,q,hq,hf⟩ := a
  obtain ⟨s,t,ht,hg⟩ := b
  have hn : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  have hm : t ≠ 0 := fun e => ht (by rw [e,map_zero])
  have test (x : Row n) (h : ev x q ≠ 0) (k : ev x t ≠ 0) :
      f x = g x ↔ ev x (p*t-s*q) = 0 := by
    rw [hf x h, hg x k, div_eq_div_iff h k, map_sub, map_mul, map_mul, sub_eq_zero]
  by_cases he : p*t-s*q = 0
  · left
    constructor
    · filter_upwards [avoid hn, avoid hm] with x h k
      exact (test x h k).2 (by rw [he,map_zero])
    · rintro rfl
      exact (test r hq ht).2 (by rw [he,map_zero])
  · right
    filter_upwards [avoid hn, avoid hm, avoid he] with x h k e
    exact mt (test x h k).1 e

variable {s t : Finset (Fin n)} {a b : ℚ}

/-- An actual evaluation extended to generic inputs, retaining its exact support. -/
structure Realizes (r : Row n) (s : Finset (Fin n)) (a : ℚ) (f : Row n → ℚ) : Prop where
  frac : Rep r f
  here : f r = a
  valid : ∀ᶠ x in gen n, Evaluates x s (f x)
  used : s.Nonempty
  detects : ∀ i, ∀ᶠ x in gen n, f (bump i x) ≠ f x ↔ i ∈ s

theorem Realizes.nonzero (h : Realizes r s a f) : ∀ᶠ x in gen n, f x ≠ 0 := by
  rcases h.frac.compare (Rep.zero r) with ⟨he,_⟩ | hn
  · obtain ⟨i,hi⟩ := h.used
    have hz : ∀ᶠ x in gen n, f x = 0 := he
    obtain ⟨x,hx,hb,hd⟩ := (hz.and ((bump_gen i hz).and (h.detects i))).exists
    exact False.elim ((hd.mpr hi) (hb.trans hx.symm))
  · exact hn

theorem Realizes.separate (h : Realizes r s a f) (k : Realizes u t b g)
    (ne : s ≠ t ∨ (r = u ∧ a ≠ b)) : ∀ᶠ x in gen n, f x ≠ g x := by
  rcases h.frac.compare k.frac with ⟨he,h0⟩ | hn
  · exfalso
    rcases ne with hs | ⟨hr,hab⟩
    · apply hs
      ext i
      have eq : ∀ᶠ x in gen n, f x = g x := he
      obtain ⟨x,hx,hb,hf,hg⟩ :=
        (eq.and ((bump_gen i eq).and ((h.detects i).and (k.detects i)))).exists
      rw [← hf, ← hg, hb, hx]
    · exact hab (h.here.symm.trans ((h0 hr).trans k.here))
  · exact hn

theorem combine (op : ℚ → ℚ → ℚ) (hd : Disjoint s t)
    (h : Realizes r s a f) (k : Realizes r t b g)
    (frac : Rep r (fun x => op (f x) (g x)))
    (rule : ∀ {x : Row n} {v w : ℚ}, w ≠ 0 → Evaluates x s v → Evaluates x t w →
      Evaluates x (s ∪ t) (op v w))
    (cl : ∀ {v v' w}, w ≠ 0 → op v w = op v' w → v = v')
    (cr : ∀ {v w w'}, v ≠ 0 → op v w = op v w' → w = w') :
    Realizes r (s ∪ t) (op a b) (fun x => op (f x) (g x)) := by
  refine ⟨frac, by simp only [h.here, k.here], ?_, h.used.mono subset_union_left, ?_⟩
  · filter_upwards [h.valid, k.valid, k.nonzero] with x hf hg hn
    exact rule hn hf hg
  intro i
  filter_upwards [h.detects i, k.detects i, h.nonzero, k.nonzero] with x hf hg ha hb
  rw [mem_union]
  by_cases hi : i ∈ s
  · have e := not_ne_iff.mp (mt hg.mp (disjoint_left.mp hd hi))
    rw [e]
    exact iff_of_true (fun eq => hf.mpr hi (cl hb eq)) (Or.inl hi)
  have e := not_ne_iff.mp (mt hf.mp hi)
  rw [e, or_iff_right hi, ← hg]
  exact ⟨fun ne eq => ne (by rw [eq]), fun ne eq => ne (cr ha eq)⟩

theorem lift_eval (h : Evaluates r s a) : ∃ f, Realizes r s a f := by
  induction h with
  | input i =>
    refine ⟨fun x => (x i : ℚ), ⟨X i,1,by simp,fun x _ => by simp [ev]⟩, rfl,
      Eventually.of_forall (fun _ => Evaluates.input i), by simp, ?_⟩
    intro j
    apply Eventually.of_forall
    intro x
    by_cases hij : i = j
    · subst j
      simp [bump]
    · simp [bump,hij,Ne.symm hij]
  | add hd _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    exact ⟨_, combine (· + ·) hd hf hg (hf.frac.add hg.frac) (fun _ => Evaluates.add hd)
      (fun _ => add_right_cancel) (fun _ => add_left_cancel)⟩
  | sub hd _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    exact ⟨_, combine (· - ·) hd hf hg (hf.frac.sub hg.frac) (fun _ => Evaluates.sub hd)
      (fun _ => sub_left_inj.mp) (fun _ => sub_right_inj.mp)⟩
  | mul hd _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    exact ⟨_, combine (· * ·) hd hf hg (hf.frac.mul hg.frac) (fun _ => Evaluates.mul hd)
      (fun hn => mul_right_cancel₀ hn) (fun hn => mul_left_cancel₀ hn)⟩
  | div hd hn _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    refine ⟨_, combine (· / ·) hd hf hg (hf.frac.div hg.frac (by rw [hg.here]; exact hn))
      (fun nz => Evaluates.div hd nz) (fun nz => (div_left_inj' nz).mp) ?_⟩
    intro v w w' nz eq
    simp only [div_eq_mul_inv] at eq
    exact inv_injective (mul_left_cancel₀ nz eq)

end Transfer

-- At a maximizer, a rational output determines a generic expression.
namespace Transfer
open OMA.S_oeis_a133568 Finset Filter OMA.R_oeis_a133568_R1_H2_R1
variable {n : ℕ} {r v : Row n} {s t : Finset (Fin n)} {a b : ℚ}

def Values (r : Row n) := {q : ℚ | ∃ s, Evaluates r s q}

structure Peak (r : Row n) : Prop where
  pos : ∀ i, 0 < r i
  best : ∀ v : Row n, (∀ i, 0 < v i) → resultCount v ≤ resultCount r
  test : ∀ s t x y, Evaluates r s x → Evaluates r t y → s ∪ t = univ → x*y = 1 →
    ∃ i j p q, Disjoint i j ∧ Evaluates r i p ∧ Evaluates r j q ∧ q ≠ 0 ∧ x = p/q

/-- All representatives of a value at a maximizer agree generically.
The chosen outputs already exhaust the generic score. -/
theorem Peak.unique (p : Peak r) {f g : Row n → ℚ}
    (h : Realizes r s a f) (k : Realizes r t a g) : f =ᶠ[gen n] g := by
  classical
  let _ : Finite (Values r) := Set.finite_coe_iff.mpr (finite_results r)
  choose S hS using fun i : Values r => i.property
  choose F hF using fun i => lift_eval (hS i)
  have valid : ∀ᶠ x in gen n, ∀ i, Evaluates x (S i) (F i x) :=
    eventually_all.mpr fun i => (hF i).valid
  have inj : ∀ᶠ x in gen n, ∀ i j, F i x = F j x → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    exact ((hF i).separate (hF j) (.inr ⟨rfl,mt Subtype.ext e⟩)).mono
      fun _ hne he => (hne he).elim
  have onto : ∀ᶠ x in gen n, ∀ q ∈ Values x, ∃ i, F i x = q := by
    filter_upwards [positive, valid, inj] with x hx hv hi
    let _ : Finite (Values x) := Set.finite_coe_iff.mpr (finite_results x)
    let G : Values r → Values x := fun i => ⟨F i x,S i,hv i⟩
    have hG : Function.Injective G := fun _ _ e => hi _ _ (congrArg Subtype.val e)
    have hc : Nat.card (Values x) ≤ Nat.card (Values r) := by
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
      exact p.best x hx
    have hs := ((Nat.bijective_iff_injective_and_card G).mpr ⟨hG,le_antisymm (Nat.card_le_card_of_injective G hG) hc⟩).2
    intro q hq
    obtain ⟨i,he⟩ := hs ⟨q,hq⟩
    exact ⟨i,congrArg Subtype.val he⟩
  have liftOne {j z} (u : Realizes r j a z) :
      ∀ᶠ x in gen n, ∃ i : Values r, i.val = a ∧ F i x = z x := by
    have sep : ∀ᶠ x in gen n, ∀ i : Values r, F i x = z x → i.val = a := by
      refine eventually_all.mpr fun i => ?_
      by_cases e : i.val = a
      · exact Eventually.of_forall fun _ _ => e
      exact ((hF i).separate u (.inr ⟨rfl,e⟩)).mono fun _ hne he => (hne he).elim
    filter_upwards [onto,sep,u.valid] with x ho he hz
    obtain ⟨i,hi⟩ := ho _ ⟨_,hz⟩
    exact ⟨i,he i hi,hi⟩
  filter_upwards [liftOne h,liftOne k] with x hf hg
  obtain ⟨i,hi,ei⟩ := hf
  obtain ⟨j,hj,ej⟩ := hg
  have ij : i = j := Subtype.ext (hi.trans hj.symm)
  exact ei.symm.trans (by rw [ij]; exact ej)

theorem Peak.support (p : Peak r) (h : Evaluates r s a) (k : Evaluates r t a) : s = t := by
  obtain ⟨f,hf⟩ := lift_eval h
  obtain ⟨g,hg⟩ := lift_eval k
  by_contra e
  obtain ⟨x,hx,hy⟩ := ((p.unique hf hg).and (hf.separate hg (.inl e))).exists
  exact hy hx

theorem opp (h : Evaluates r s a) (ha : a < 0) :
    Evaluates r s (-a) := by
  induction h with
  | input i => exact False.elim ((Nat.cast_nonneg _) |>.not_gt ha)
  | @add s t x y d hx hy ix iy =>
    by_cases u : x < 0
    · rw [show -(x+y) = -x-y by ring]
      exact .sub d (ix u) hy
    · rw [show -(x+y) = -y-x by ring,union_comm]
      exact .sub d.symm (iy (by linarith)) hx
  | sub d hx hy _ _ =>
    rw [neg_sub,union_comm]
    exact .sub d.symm hy hx
  | @mul s t x y d hx hy ix iy =>
    rcases (mul_neg_iff.mp ha) with ⟨_,h⟩ | ⟨h,_⟩
    · rw [← mul_neg]; exact .mul d hx (iy h)
    · rw [← neg_mul]; exact .mul d (ix h) hy
  | @div s t x y d hn hx hy ix iy =>
    rcases (div_neg_iff.mp ha) with ⟨_,h⟩ | ⟨h,_⟩
    · rw [← div_neg]; exact .div d (neg_ne_zero.mpr hn) hx (iy h)
    · rw [← neg_div]; exact .div d hn (ix h) hy

theorem Peak.diff (p : Peak r) (d : Disjoint s t) (h : Evaluates r s a)
    (k : Evaluates r t b) : a ≠ b := by
  rintro rfl
  obtain ⟨_,hh⟩ := lift_eval h
  obtain ⟨i,hi⟩ := hh.used
  exact disjoint_left.mp d hi (p.support h k ▸ hi)

theorem Peak.nz (p : Peak r) (h : Evaluates r s a) : a ≠ 0 := by
  induction h with
  | input i => exact Nat.cast_ne_zero.mpr (p.pos i).ne'
  | @add s t x y d hx hy ix iy =>
    intro e
    rcases lt_or_gt_of_ne ix with u|u
    · exact p.diff d (opp hx u) hy (by linarith)
    · exact p.diff d hx (opp hy (by linarith)) (by linarith)
  | sub d hx hy _ _ => exact sub_ne_zero.mpr (p.diff d hx hy)
  | mul _ _ _ ix iy => exact mul_ne_zero ix iy
  | div _ _ _ _ ix iy => exact div_ne_zero ix iy

end Transfer

-- A simultaneous partial arithmetic map, including reciprocal pairs.
namespace Transfer
open OMA.S_oeis_a133568 Finset Filter OMA.R_oeis_a133568_R1_H2_R1
variable {n : ℕ} {r v : Row n} {s t : Finset (Fin n)} {a b : ℚ} {F : ℚ → ℚ}

structure Good (r v : Row n) (F : ℚ → ℚ) : Prop extends Peak r where
  leaf : ∀ i, F (r i) = v i
  nonzero : ∀ {s a}, Evaluates r s a → F a ≠ 0
  rules : ∀ {s t a b}, Disjoint s t → Evaluates r s a → Evaluates r t b →
    F (a+b) = F a + F b ∧ F (a-b) = F a - F b ∧
    F (a*b) = F a * F b ∧ F (a/b) = F a / F b

theorem generic (p : Peak r) : ∀ᶠ v in gen n, ∃ F, Good r v F := by
  classical
  have h : ∀ a : ℚ, ∃ f : Row n → ℚ, ∀ s, Evaluates r s a → Realizes r s a f := by
    intro q
    by_cases e : ∃ s, Evaluates r s q
    · obtain ⟨s,hs⟩ := e
      obtain ⟨f,hf⟩ := lift_eval hs
      exact ⟨f,fun t ht => p.support hs ht ▸ hf⟩
    exact ⟨fun _ => 0, fun s hs => False.elim (e ⟨s,hs⟩)⟩
  choose L hL using h
  let _ : Finite (Values r) := Set.finite_coe_iff.mpr (finite_results r)
  have hi : ∀ᶠ v in gen n, ∀ i, L (r i) v = v i := by
    refine eventually_all.mpr fun i => p.unique (hL _ _ (Evaluates.input i))
      (t := {i}) (g := fun v => (v i : ℚ)) ?_
    refine ⟨⟨MvPolynomial.X i,1,by simp,fun x _ => by simp [ev]⟩,rfl,
      Eventually.of_forall (fun _ => Evaluates.input i), by simp, ?_⟩
    intro j
    apply Eventually.of_forall
    intro x
    by_cases hij : i = j
    · subst j; simp [bump]
    · simp [bump,hij,Ne.symm hij]
  have hn : ∀ᶠ v in gen n, ∀ q : Values r, L q v ≠ 0 := by
    refine eventually_all.mpr fun q => ?_
    obtain ⟨s,hs⟩ := q.property
    exact (hL _ s hs).nonzero
  have ho : ∀ᶠ v in gen n, ∀ (s t : Finset (Fin n)) (a b : Values r),
      Disjoint s t → Evaluates r s a → Evaluates r t b →
      L (a.val+b.val) v = L a v + L b v ∧ L (a.val-b.val) v = L a v - L b v ∧
      L (a.val*b.val) v = L a v * L b v ∧ L (a.val/b.val) v = L a v / L b v := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t =>
      eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases z : Disjoint s t ∧ Evaluates r s a ∧ Evaluates r t b
    · obtain ⟨d,ha,hb⟩ := z
      have u := hL _ _ ha
      have w := hL _ _ hb
      have q1 := p.unique (hL _ _ (.add d ha hb))
        (combine (· + ·) d u w (u.frac.add w.frac) (fun _ => Evaluates.add d)
          (fun _ => add_right_cancel) (fun _ => add_left_cancel))
      have q2 := p.unique (hL _ _ (.sub d ha hb))
        (combine (· - ·) d u w (u.frac.sub w.frac) (fun _ => Evaluates.sub d)
          (fun _ => sub_left_inj.mp) (fun _ => sub_right_inj.mp))
      have q3 := p.unique (hL _ _ (.mul d ha hb))
        (combine (· * ·) d u w (u.frac.mul w.frac) (fun _ => Evaluates.mul d)
          (fun nz => mul_right_cancel₀ nz) (fun nz => mul_left_cancel₀ nz))
      have q4 := p.unique (hL _ _ (.div d (p.nz hb) ha hb))
        (combine (· / ·) d u w (u.frac.div w.frac (by rw [w.here]; exact p.nz hb))
          (fun nz => Evaluates.div d nz) (fun nz => (div_left_inj' nz).mp)
          (fun nz eq => inv_injective (mul_left_cancel₀ nz (by simpa only [div_eq_mul_inv] using eq))))
      filter_upwards [q1,q2,q3,q4] with _ h1 h2 h3 h4
      exact fun _ _ _ => ⟨h1,h2,h3,h4⟩
    exact Eventually.of_forall fun _ d u w => (z ⟨d,u,w⟩).elim
  filter_upwards [hi,hn,ho] with v hv nz op
  exact ⟨fun a => L a v,p,hv,fun {s a} h => nz ⟨a,s,h⟩,
    fun {s t a b} d u w => op s t ⟨a,s,u⟩ ⟨b,t,w⟩ d u w⟩

theorem Good.flip (l : Good r v F) (h : Evaluates r s a) (ha : a < 0) :
    F (-a) = -F a := by
  induction h with
  | input i => exact False.elim ((Nat.cast_nonneg _) |>.not_gt ha)
  | @add s t x y d hx hy ix iy =>
    by_cases u : x < 0
    · rw [show -(x+y) = -x-y by ring,(l.rules d (opp hx u) hy).2.1,
        (l.rules d hx hy).1,ix u]; ring
    · have h : y < 0 := by linarith
      rw [show -(x+y) = -y-x by ring,(l.rules d.symm (opp hy h) hx).2.1,
        (l.rules d hx hy).1,iy h]; ring
  | sub d hx hy _ _ =>
    rw [neg_sub,(l.rules d.symm hy hx).2.1,(l.rules d hx hy).2.1]; ring
  | @mul s t x y d hx hy ix iy =>
    rw [(l.rules d hx hy).2.2.1]
    rcases (mul_neg_iff.mp ha) with ⟨_,h⟩ | ⟨h,_⟩
    · rw [← mul_neg,(l.rules d hx (opp hy h)).2.2.1,iy h,mul_neg]
    · rw [← neg_mul,(l.rules d (opp hx h) hy).2.2.1,ix h,neg_mul]
  | @div s t x y d hn hx hy ix iy =>
    rw [(l.rules d hx hy).2.2.2]
    rcases (div_neg_iff.mp ha) with ⟨_,h⟩ | ⟨h,_⟩
    · rw [← div_neg,(l.rules d hx (opp hy h)).2.2.2,iy h,div_neg]
    · rw [← neg_div,(l.rules d (opp hx h) hy).2.2.2,ix h,neg_div]

theorem Peak.no_one (p : Peak r) (h : Evaluates r s a) : a ≠ 1 := by
  rintro rfl
  by_cases e : s = univ
  · obtain ⟨i,j,x,y,d,hx,hy,hn,he⟩ := p.test _ _ _ _ h h (by simp [e]) (by simp)
    exact p.diff d hx hy (by simpa using (div_eq_iff hn).mp he.symm)
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall e)
  have k := Evaluates.input (values := r) i
  have d : Disjoint {i} s := disjoint_singleton_left.mpr hi
  have u := p.support (show Evaluates r ({i} ∪ s) (r i : ℚ) by simpa using Evaluates.mul d k h) k
  obtain ⟨_,hh⟩ := lift_eval h
  obtain ⟨j,hj⟩ := hh.used
  exact disjoint_left.mp d (u ▸ mem_union_right {i} hj) hj

theorem Good.inverse (l : Good r v F) (h : Evaluates r s a) (k : Evaluates r t b)
    (e : a*b = 1) : F a * F b = 1 := by
  by_cases c : s ∪ t = univ
  · obtain ⟨i,j,x,y,d,hx,hy,hn,he⟩ := l.test _ _ _ _ h k c e
    have hb : b = y/x := by
      rw [he,div_mul_eq_mul_div] at e
      exact (eq_div_iff (l.nz hx)).mpr (by rw [mul_comm]; simpa using (div_eq_iff hn).mp e)
    rw [he,hb,(l.rules d hx hy).2.2.2,(l.rules d.symm hy hx).2.2.2]
    exact div_mul_div_cancel₀ (l.nonzero hy) |>.trans (div_self (l.nonzero hx))
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall c)
  have w := Evaluates.input (values := r) i
  have ds : Disjoint {i} s := disjoint_singleton_left.mpr fun hs => hi (mem_union_left _ hs)
  have dt : Disjoint {i} t := disjoint_singleton_left.mpr fun ht => hi (mem_union_right _ ht)
  have ee : (r i : ℚ)*a = r i / b := by
    rw [eq_div_iff (l.nz k),mul_assoc,e,mul_one]
  have hh := congrArg F ee
  rw [(l.rules ds w h).2.2.1,(l.rules dt w k).2.2.2,eq_div_iff (l.nonzero k),mul_assoc] at hh
  exact mul_left_cancel₀ (l.nonzero w) (hh.trans (mul_one _).symm)

end Transfer

-- Signed expressions and the exceptional monomial scales.
namespace Transfer
open OMA.S_oeis_a133568 Finset
variable {n : ℕ} {r v : Row n} {s t u : Finset (Fin n)} {F : ℚ → ℚ}
  {a b c d A B C D : ℚ}

/-- An old result on some subset of the available positions, allowing
an external sign. No extra operation is admitted in Evaluates. -/
def E (r : Row n) (F : ℚ → ℚ) (s : Finset (Fin n)) (a A : ℚ) : Prop :=
  ∃ i ⊆ s, (Evaluates r i a ∧ A = F a) ∨ (Evaluates r i (-a) ∧ -A = F (-a))

theorem E.mono (h : E r F s a A) (d : s ⊆ t) : E r F t a A := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi.trans d,e⟩

theorem E.neg (h : E r F s a A) : E r F s (-a) (-A) := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,by simpa only [neg_neg] using e.symm⟩

theorem E.nz (h : E r F s a A) (l : Good r v F) : a ≠ 0 ∧ A ≠ 0 := by
  obtain ⟨i,_,⟨ha,rfl⟩|⟨ha,he⟩⟩ := h
  · exact ⟨l.nz ha,l.nonzero ha⟩
  · exact ⟨neg_ne_zero.mp (l.nz ha),neg_ne_zero.mp (he.symm ▸ l.nonzero ha)⟩

theorem E.pos (h : E r F s a A) (l : Good r v F) (z : 0 < a) :
    ∃ i, Evaluates r i a ∧ A = F a := by
  obtain ⟨i,_,ha|⟨ha,he⟩⟩ := h
  · exact ⟨i,ha⟩
  have hn := neg_neg_of_pos z
  have ee := l.flip ha hn
  rw [neg_neg,← he,neg_neg] at ee
  exact ⟨i,by simpa using opp ha hn,ee.symm⟩

theorem E.unique (h : E r F s a A) (k : E r F t a B) (l : Good r v F) : A = B := by
  rcases lt_or_gt_of_ne (h.nz l).1 with ha|ha
  · obtain ⟨_,_,u⟩ := h.neg.pos l (neg_pos.mpr ha)
    obtain ⟨_,_,w⟩ := k.neg.pos l (neg_pos.mpr ha)
    exact neg_injective (u.trans w.symm)
  obtain ⟨_,_,u⟩ := h.pos l ha
  obtain ⟨_,_,w⟩ := k.pos l ha
  exact u.trans w.symm

theorem E.ne_one (h : E r F s a A) (l : Good r v F) : a ≠ 1 := by
  rintro rfl
  obtain ⟨_,e,_⟩ := h.pos l one_pos
  exact l.no_one e rfl

theorem E.inverse (h : E r F s a A) (k : E r F t b B) (l : Good r v F)
    (e : a*b = 1) : A*B = 1 := by
  rcases mul_pos_iff.mp (e.symm ▸ one_pos : 0 < a*b) with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨_,u,rfl⟩ := h.pos l ha
    obtain ⟨_,w,rfl⟩ := k.pos l hb
    exact l.inverse u w e
  obtain ⟨_,u,ua⟩ := h.neg.pos l (neg_pos.mpr ha)
  obtain ⟨_,w,wb⟩ := k.neg.pos l (neg_pos.mpr hb)
  simpa only [← ua,← wb,neg_mul_neg] using l.inverse u w (by simpa using e)

theorem E.ops (h : E r F s a A) (k : E r F t b B) (l : Good r v F)
    (d : Disjoint s t) :
    E r F (s ∪ t) (a+b) (A+B) ∧ E r F (s ∪ t) (a*b) (A*B) ∧
    E r F (s ∪ t) (a/b) (A/B) := by
  obtain ⟨i,hi,hu⟩ := h
  obtain ⟨j,hj,hv⟩ := k
  have hd := Disjoint.mono hi hj d
  have hs := Finset.union_subset_union hi hj
  refine ⟨⟨i ∪ j,hs,?_⟩,⟨i ∪ j,hs,?_⟩,⟨i ∪ j,hs,?_⟩⟩
  · rcases hu with ⟨u,hu⟩|⟨u,hu⟩ <;> rcases hv with ⟨w,hv⟩|⟨w,hv⟩
    · exact .inl ⟨.add hd u w, by rw [(l.rules hd u w).1,hu,hv]⟩
    · rw [show a+b = a-(-b) by ring]
      exact .inl ⟨.sub hd u w, by rw [(l.rules hd u w).2.1,← hu,← hv];ring⟩
    · right
      rw [show -(a+b) = (-a)-b by ring]
      exact ⟨.sub hd u w, by rw [(l.rules hd u w).2.1,← hu,← hv];ring⟩
    · right
      rw [neg_add]
      exact ⟨.add hd u w,by rw [(l.rules hd u w).1,← hu,← hv];ring⟩
  · rcases hu with ⟨u,hu⟩|⟨u,hu⟩ <;> rcases hv with ⟨w,hv⟩|⟨w,hv⟩
    · exact .inl ⟨.mul hd u w,by rw [(l.rules hd u w).2.2.1,hu,hv]⟩
    · right; rw [← mul_neg,← mul_neg]
      exact ⟨.mul hd u w,by rw [(l.rules hd u w).2.2.1,hu,hv]⟩
    · right; rw [← neg_mul,← neg_mul]
      exact ⟨.mul hd u w,by rw [(l.rules hd u w).2.2.1,hu,hv]⟩
    · left
      have e := (l.rules hd u w).2.2.1
      rw [← hu,← hv,neg_mul_neg,neg_mul_neg] at e
      exact ⟨by simpa using Evaluates.mul hd u w,e.symm⟩
  · rcases hu with ⟨u,hu⟩|⟨u,hu⟩ <;> rcases hv with ⟨w,hv⟩|⟨w,hv⟩
    · exact .inl ⟨.div hd (l.nz w) u w,by rw [(l.rules hd u w).2.2.2,hu,hv]⟩
    · right; rw [← div_neg,← div_neg]
      exact ⟨.div hd (l.nz w) u w,by rw [(l.rules hd u w).2.2.2,hu,hv]⟩
    · right; rw [← neg_div,← neg_div]
      exact ⟨.div hd (l.nz w) u w,by rw [(l.rules hd u w).2.2.2,hu,hv]⟩
    · left
      have e := (l.rules hd u w).2.2.2
      rw [← hu,← hv,neg_div_neg_eq,neg_div_neg_eq] at e
      exact ⟨by simpa using Evaluates.div hd (l.nz w) u w,e.symm⟩

/-- Monomial scale, with either orientation of the old quotient. -/
def Scale (r : Row n) (F : ℚ → ℚ) (s : Finset (Fin n)) (a A : ℚ) : Prop :=
  (a = 1 ∧ A = 1) ∨ (a = -1 ∧ A = -1) ∨ E r F s a A ∨ E r F s a⁻¹ A⁻¹

theorem Scale.neg (h : Scale r F s a A) : Scale r F s (-a) (-A) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl ⟨neg_neg _,neg_neg _⟩
  · exact .inr (.inr (.inl h.neg))
  · exact .inr (.inr (.inr (by simpa using h.neg)))

theorem Scale.inv (h : Scale r F s a A) : Scale r F s a⁻¹ A⁻¹ := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h
  · exact .inl ⟨inv_one,inv_one⟩
  · exact .inr (.inl ⟨by simp,by simp⟩)
  · exact .inr (.inr (.inr (by simpa using h)))
  · exact .inr (.inr (.inl h))

theorem Scale.mul (h : Scale r F s a A) (k : E r F t b B) (l : Good r v F)
    (d : Disjoint s t) : Scale r F (s ∪ t) (a*b) (A*B) := by
  right; right; left
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h
  · simpa using k.mono (subset_union_right (s₁ := s))
  · simpa using k.neg.mono (subset_union_right (s₁ := s))
  · exact (h.ops k l d).2.1
  · simpa only [div_inv_eq_mul,union_comm t s,mul_comm b a,mul_comm B A]
      using (k.ops h l d.symm).2.2

theorem Scale.only (h : Scale r F s a A) (k : E r F t a B) (l : Good r v F) :
    A = B := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|h|h
  · exact (k.ne_one l rfl).elim
  · exact (k.neg.ne_one l (neg_neg _)).elim
  · exact h.unique k l
  · have e := k.inverse h l (mul_inv_cancel₀ (k.nz l).1)
    exact (div_eq_one_iff_eq (show A ≠ 0 from fun he => (h.nz l).2 (by rw [he,inv_zero]))).mp
      (by rw [div_eq_mul_inv];exact e) |>.symm

theorem Scale.unit (h : Scale r F s 1 A) (l : Good r v F) : A = 1 := by
  rcases h with ⟨_,e⟩|⟨e,_⟩|h|h
  · exact e
  · norm_num at e
  · exact (h.ne_one l rfl).elim
  · exact (h.ne_one l inv_one).elim

theorem Scale.unique (h : Scale r F s a A) (k : Scale r F t a B) (l : Good r v F) :
    A = B := by
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|k|k
  · exact h.unit l
  · exact neg_injective (by simpa only [neg_neg] using
      (show Scale r F s 1 (-A) by simpa only [neg_neg] using h.neg).unit l)
  · exact h.only k l
  · exact inv_injective (h.inv.only k l)

end Transfer

-- Homogeneous coordinates for the two distinguished endpoints.
namespace Transfer
open OMA.S_oeis_a133568 Finset
variable {n : ℕ} {r v : Row n} {s t u : Finset (Fin n)} {F : ℚ → ℚ}
  {a b c d A B C D x X y Y : ℚ}

/-- A projective coordinate at the original and generic rows. Endpoints
are kept distinct, even when a division at the eventual w is undefined. -/
def Pt (r : Row n) (F : ℚ → ℚ) (s : Finset (Fin n)) (a b A B : ℚ) : Prop :=
  (a = 0 ∧ A = 0 ∧ b ≠ 0 ∧ B ≠ 0) ∨ (b = 0 ∧ B = 0 ∧ a ≠ 0 ∧ A ≠ 0) ∨
    (b ≠ 0 ∧ B ≠ 0 ∧ E r F s (a/b) (A/B))

theorem Pt.zero (s : Finset (Fin n)) : Pt r F s 0 1 0 1 :=
  .inl ⟨rfl,rfl,one_ne_zero,one_ne_zero⟩

theorem Pt.inf (s : Finset (Fin n)) : Pt r F s 1 0 1 0 :=
  .inr (.inl ⟨rfl,rfl,one_ne_zero,one_ne_zero⟩)

theorem Pt.zeros (p : Pt r F s a b A B) (l : Good r v F) :
    (a = 0 ↔ A = 0) ∧ (b = 0 ↔ B = 0) := by
  rcases p with ⟨rfl,rfl,h,k⟩|⟨rfl,rfl,h,k⟩|⟨h,k,e⟩
  · simp [h,k]
  · simp [h,k]
  obtain ⟨ha,hA⟩ := e.nz l
  exact ⟨iff_of_false (fun z => ha (by rw [z,zero_div])) (fun z => hA (by rw [z,zero_div])),
    iff_of_false h k⟩

theorem Pt.compare (p : Pt r F s a b A B) (q : Pt r F t c d C D) (l : Good r v F)
    (e : a*d = b*c) : A*D = B*C := by
  by_cases h : a = 0
  · have k : b ≠ 0 := by
      rcases p with ⟨_,_,u,_⟩|⟨_,_,u,_⟩|⟨u,_⟩
      · exact u
      · exact (u h).elim
      · exact u
    have hc : c = 0 := (mul_eq_zero.mp (by simpa [h] using e.symm : b*c = 0)).resolve_left k
    rw [(p.zeros l).1.mp h,(q.zeros l).1.mp hc,zero_mul,mul_zero]
  by_cases k : b = 0
  · have hd : d = 0 := (mul_eq_zero.mp (by simpa [k] using e : a*d = 0)).resolve_left h
    rw [(p.zeros l).2.mp k,(q.zeros l).2.mp hd,mul_zero,zero_mul]
  rcases p with ⟨z,_⟩|⟨z,_⟩|⟨_,hb,u⟩
  · exact (h z).elim
  · exact (k z).elim
  rcases q with ⟨rfl,_,hd,_⟩|⟨rfl,_,hc,_⟩|⟨hd,hD,w⟩
  · exact (mul_ne_zero h hd (by simpa using e)).elim
  · exact (mul_ne_zero k hc (by simpa using e.symm)).elim
  have eq := (div_eq_div_iff k hd).mpr (e.trans (mul_comm b c))
  have w' : E r F t (a/b) (C/D) := eq.symm ▸ w
  exact ((div_eq_div_iff hb hD).mp (u.unique w' l)).trans (mul_comm C B)

theorem Pt.rescale (p : Pt r F s a b A B) (h : x ≠ 0) (k : X ≠ 0) :
    Pt r F s (a*x) (b*x) (A*X) (B*X) := by
  rcases p with ⟨rfl,rfl,u,w⟩|⟨rfl,rfl,u,w⟩|⟨u,w,e⟩
  · exact .inl ⟨zero_mul _,zero_mul _,mul_ne_zero u h,mul_ne_zero w k⟩
  · exact .inr (.inl ⟨zero_mul _,zero_mul _,mul_ne_zero u h,mul_ne_zero w k⟩)
  exact .inr (.inr ⟨mul_ne_zero u h,mul_ne_zero w k,
    by rw [mul_div_mul_right _ _ h,mul_div_mul_right _ _ k]; exact e⟩)

theorem Pt.neg (p : Pt r F s a b A B) : Pt r F s (-a) b (-A) B := by
  rcases p with ⟨rfl,rfl,u,w⟩|⟨rfl,rfl,u,w⟩|⟨u,w,e⟩
  · exact .inl ⟨neg_zero,neg_zero,u,w⟩
  · exact .inr (.inl ⟨rfl,rfl,neg_ne_zero.mpr u,neg_ne_zero.mpr w⟩)
  exact .inr (.inr ⟨u,w,by rw [neg_div,neg_div]; exact e.neg⟩)

theorem Pt.shift (p : Pt r F s a b A B) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Pt r F (s ∪ t) (a+b*x) b (A+B*X) B ∧ a+b*x ≠ 0 := by
  obtain ⟨hx,hX⟩ := q.nz l
  rcases p with ⟨rfl,rfl,u,w⟩|⟨rfl,rfl,u,w⟩|⟨u,w,e⟩
  · simp only [zero_add]
    refine ⟨.inr (.inr ⟨u,w,?_⟩),mul_ne_zero u hx⟩
    rw [mul_div_cancel_left₀ _ u,mul_div_cancel_left₀ _ w]
    exact q.mono subset_union_right
  · simp only [zero_mul,add_zero]
    exact ⟨.inr (.inl ⟨rfl,rfl,u,w⟩),u⟩
  have j : E r F (s ∪ t) ((a+b*x)/b) ((A+B*X)/B) := by
    rw [add_div,add_div,mul_div_cancel_left₀ _ u,mul_div_cancel_left₀ _ w]
    exact (e.ops q l h).1
  exact ⟨.inr (.inr ⟨u,w,j⟩),fun z => (j.nz l).1 (by rw [z,zero_div])⟩

theorem Pt.mul (p : Pt r F s a b A B) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Pt r F (s ∪ t) (a*x) b (A*X) B := by
  obtain ⟨hx,hX⟩ := q.nz l
  rcases p with ⟨rfl,rfl,u,w⟩|⟨rfl,rfl,u,w⟩|⟨u,w,e⟩
  · exact .inl ⟨zero_mul _,zero_mul _,u,w⟩
  · exact .inr (.inl ⟨rfl,rfl,mul_ne_zero u hx,mul_ne_zero w hX⟩)
  exact .inr (.inr ⟨u,w,by rw [mul_div_right_comm,mul_div_right_comm A];exact (e.ops q l h).2.1⟩)

theorem Pt.div (p : Pt r F s a b A B) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Pt r F (s ∪ t) a (b*x) A (B*X) := by
  obtain ⟨hx,hX⟩ := q.nz l
  rcases p with ⟨rfl,rfl,u,w⟩|⟨rfl,rfl,u,w⟩|⟨u,w,e⟩
  · exact .inl ⟨rfl,rfl,mul_ne_zero u hx,mul_ne_zero w hX⟩
  · exact .inr (.inl ⟨zero_mul _,zero_mul _,u,w⟩)
  exact .inr (.inr ⟨mul_ne_zero u hx,mul_ne_zero w hX,
    by rw [← div_div,← div_div A];exact (e.ops q l h).2.2⟩)

theorem Pt.turn (p : Pt r F s a b A B) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Pt r F (s ∪ t) (b*x) a (B*X) A := by
  obtain ⟨hx,hX⟩ := q.nz l
  rcases p with ⟨rfl,rfl,u,w⟩|⟨rfl,rfl,u,w⟩|⟨u,w,e⟩
  · exact .inr (.inl ⟨rfl,rfl,mul_ne_zero u hx,mul_ne_zero w hX⟩)
  · exact .inl ⟨zero_mul _,zero_mul _,u,w⟩
  obtain ⟨ha,hA⟩ := e.nz l
  refine .inr (.inr ⟨fun z => ha (by rw [z,zero_div]),fun z => hA (by rw [z,zero_div]),?_⟩)
  simpa only [div_div_eq_mul_div,union_comm t s,mul_comm x b,mul_comm X B] using
    (q.ops e l h.symm).2.2

end Transfer

-- One fresh input, with arbitrary disjoint old siblings.
namespace Transfer
open OMA.S_oeis_a133568 Finset
variable {n : ℕ} {r v : Row n} {s t u : Finset (Fin n)} {F : ℚ → ℚ}
  {a b c d A B C D x X y Y : ℚ}

/-- Transport the two columns forward and arbitrary disjoint covectors
backward. Taking the endpoint covectors recovers both row comparisons. -/
structure Link (r : Row n) (F : ℚ → ℚ) (s : Finset (Fin n))
    (a b c d A B C D : ℚ) : Prop where
  det : a*d ≠ b*c
  left : Pt r F s a c A C
  right : Pt r F s b d B D
  back : ∀ {t y z Y Z}, Disjoint t s → Pt r F t y z Y Z →
    Pt r F (t ∪ s) (y*d+z*b) (y*c+z*a) (Y*D+Z*B) (Y*C+Z*A)
  diag : b = 0 → c = 0 → Scale r F s (a/d) (A/D)
  anti : a = 0 → d = 0 → Scale r F s (b/c) (B/C)

theorem Link.start : Link r F ∅ 1 0 0 1 1 0 0 1 := by
  refine ⟨by norm_num,Pt.inf _,Pt.zero _,?_,?_,by simp⟩
  · intro t y z Y Z _ h
    simpa
  · intro _ _
    exact .inl ⟨div_one _,div_one _⟩

theorem Link.rescale (p : Link r F s a b c d A B C D) (h : x ≠ 0) (k : X ≠ 0) :
    Link r F s (a*x) (b*x) (c*x) (d*x) (A*X) (B*X) (C*X) (D*X) := by
  refine ⟨?_,p.left.rescale h k,p.right.rescale h k,?_,?_,?_⟩
  · intro e
    apply p.det
    apply mul_right_cancel₀ (mul_ne_zero h h)
    linear_combination e
  · intro t y z Y Z hd q
    convert (p.back hd q).rescale h k using 1 <;> ring
  · intro hb hc
    rw [mul_div_mul_right _ _ h,mul_div_mul_right _ _ k]
    exact p.diag ((mul_eq_zero.mp hb).resolve_right h) ((mul_eq_zero.mp hc).resolve_right h)
  · intro ha hd
    rw [mul_div_mul_right _ _ h,mul_div_mul_right _ _ k]
    exact p.anti ((mul_eq_zero.mp ha).resolve_right h) ((mul_eq_zero.mp hd).resolve_right h)

theorem Link.neg (p : Link r F s a b c d A B C D) :
    Link r F s (-a) (-b) c d (-A) (-B) C D := by
  refine ⟨by simpa using p.det,p.left.neg,p.right.neg,?_,?_,?_⟩
  · intro t y z Y Z hd q
    have w : Pt r F t y (-z) Y (-Z) := by
      simpa using q.neg.rescale (show (-1:ℚ) ≠ 0 by norm_num) (show (-1:ℚ) ≠ 0 by norm_num)
    convert p.back hd w using 1 <;> ring
  · intro hb hc
    rw [neg_div,neg_div]
    exact (p.diag (neg_eq_zero.mp hb) hc).neg
  · intro ha hd
    rw [neg_div,neg_div]
    exact (p.anti (neg_eq_zero.mp ha) hd).neg

theorem Link.shift (p : Link r F s a b c d A B C D) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Link r F (s ∪ t) (a+c*x) (b+d*x) c d (A+C*X) (B+D*X) C D := by
  have m := p.left.shift q l h
  have k := p.right.shift q l h
  refine ⟨?_,m.1,k.1,?_,fun hb => (k.2 hb).elim,fun ha => (m.2 ha).elim⟩
  · intro e;apply p.det;linear_combination e
  · intro u y z Y Z hd w
    obtain ⟨hu,hv⟩ := disjoint_union_right.mp hd
    have j := p.back (disjoint_union_left.mpr ⟨hu,h.symm⟩) (w.shift q l hv).1
    rw [union_assoc,union_comm t s] at j
    convert j using 1 <;> ring

theorem Link.mul (p : Link r F s a b c d A B C D) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Link r F (s ∪ t) (a*x) (b*x) c d (A*X) (B*X) C D := by
  have hx := (q.nz l).1
  refine ⟨?_,p.left.mul q l h,p.right.mul q l h,?_,?_,?_⟩
  · intro e;apply p.det;apply mul_right_cancel₀ hx;linear_combination e
  · intro u y z Y Z hd w
    obtain ⟨hu,hv⟩ := disjoint_union_right.mp hd
    have j := p.back (disjoint_union_left.mpr ⟨hu,h.symm⟩) (w.div q l hv)
    rw [union_assoc,union_comm t s] at j
    convert j using 1 <;> ring
  · intro hb hc
    rw [mul_div_right_comm,mul_div_right_comm A]
    exact (p.diag ((mul_eq_zero.mp hb).resolve_right hx) hc).mul q l h
  · intro ha hd
    rw [mul_div_right_comm,mul_div_right_comm B]
    exact (p.anti ((mul_eq_zero.mp ha).resolve_right hx) hd).mul q l h

theorem Link.div (p : Link r F s a b c d A B C D) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Link r F (s ∪ t) a b (c*x) (d*x) A B (C*X) (D*X) := by
  have hx := (q.nz l).1
  refine ⟨?_,p.left.div q l h,p.right.div q l h,?_,?_,?_⟩
  · intro e;apply p.det;apply mul_right_cancel₀ hx;linear_combination e
  · intro u y z Y Z hd w
    obtain ⟨hu,hv⟩ := disjoint_union_right.mp hd
    have j := p.back (disjoint_union_left.mpr ⟨hu,h.symm⟩) (w.mul q l hv)
    rw [union_assoc,union_comm t s] at j
    convert j using 1 <;> ring
  · intro hb hc
    simpa only [mul_inv_rev,inv_inv,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      ((p.diag hb ((mul_eq_zero.mp hc).resolve_right hx)).inv.mul q l h).inv
  · intro ha hd
    simpa only [mul_inv_rev,inv_inv,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      ((p.anti ha ((mul_eq_zero.mp hd).resolve_right hx)).inv.mul q l h).inv

theorem Link.turn (p : Link r F s a b c d A B C D) (q : E r F t x X)
    (l : Good r v F) (h : Disjoint s t) :
    Link r F (s ∪ t) (c*x) (d*x) a b (C*X) (D*X) A B := by
  have hx := (q.nz l).1
  refine ⟨?_,p.left.turn q l h,p.right.turn q l h,?_,?_,?_⟩
  · intro e;apply p.det;apply mul_right_cancel₀ hx;linear_combination -e
  · intro u y z Y Z hd w
    obtain ⟨hu,hv⟩ := disjoint_union_right.mp hd
    have j := p.back (disjoint_union_left.mpr ⟨hu,h.symm⟩) (w.turn q l hv)
    rw [union_assoc,union_comm t s] at j
    convert j using 1 <;> ring
  · intro hd ha
    rw [mul_div_right_comm,mul_div_right_comm C]
    simpa only [inv_div] using
      (p.anti ha ((mul_eq_zero.mp hd).resolve_right hx)).inv.mul q l h
  · intro hc hb
    rw [mul_div_right_comm,mul_div_right_comm D]
    simpa only [inv_div] using
      (p.diag hb ((mul_eq_zero.mp hc).resolve_right hx)).inv.mul q l h

end Transfer

-- Decoding, closure and specialization at the comparison row.
namespace Transfer
open OMA.S_oeis_a133568 Finset Filter
variable {n : ℕ} {r v : Row n} {s t u : Finset (Fin n)} {F : ℚ → ℚ}
  {a b c d A B C D e f g h I J K L x X y Y z : ℚ}

theorem Link.mainDiag (p : Link r F s a b c d A B C D)
    (q : Link r F t e f g h I J K L) (l : Good r v F)
    (ab : a*g = c*e) (cd : b*h = d*f) (m : b = 0 → c = 0 → a*h = d*e)
    (u : A*J = B*I) (w : C*L = D*K) (j : A*K = C*I) (k : B*L = D*J) :
    A*L = D*I := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · have nad : a*d ≠ 0 := by simpa [hb] using p.det
      have ha := left_ne_zero_of_mul nad
      have hd := right_ne_zero_of_mul nad
      have hf : f = 0 := (mul_eq_zero.mp (by simpa [hb] using cd.symm : d*f = 0)).resolve_left hd
      have hg : g = 0 := (mul_eq_zero.mp (by simpa [hc] using ab : a*g = 0)).resolve_left ha
      have hh := right_ne_zero_of_mul (show e*h ≠ 0 by simpa [hf] using q.det)
      have eq := (div_eq_div_iff hd hh).mpr ((m hb hc).trans (mul_comm _ _))
      have sq : Scale r F t (a/d) (I/L) := eq.symm ▸ q.diag hf hg
      have hD := mt (p.right.zeros l).2.mpr hd
      have hL := mt (q.right.zeros l).2.mpr hh
      exact ((div_eq_div_iff hD hL).mp ((p.diag hb hc).unique sq l)).trans (mul_comm _ _)
    apply mul_left_cancel₀ (mt (p.left.zeros l).2.mpr hc)
    linear_combination A*w+D*j
  apply mul_left_cancel₀ (mt (p.right.zeros l).1.mpr hb)
  linear_combination A*k+D*u

theorem Link.otherDiag (p : Link r F s a b c d A B C D)
    (q : Link r F t e f g h I J K L) (l : Good r v F)
    (ab : a*g = c*e) (cd : b*h = d*f) (m : a = 0 → d = 0 → b*g = c*f)
    (u : A*J = B*I) (w : C*L = D*K) (j : A*K = C*I) (k : B*L = D*J) :
    B*K = C*J := by
  by_cases ha : a = 0
  · by_cases hd : d = 0
    · have nbc : b*c ≠ 0 := by simpa [ha] using Ne.symm p.det
      have hb := left_ne_zero_of_mul nbc
      have hc := right_ne_zero_of_mul nbc
      have he : e = 0 := (mul_eq_zero.mp (by simpa [ha] using ab.symm : c*e = 0)).resolve_left hc
      have hh : h = 0 := (mul_eq_zero.mp (by simpa [hd] using cd : b*h = 0)).resolve_left hb
      have hg := right_ne_zero_of_mul (show f*g ≠ 0 by simpa [he] using Ne.symm q.det)
      have eq := (div_eq_div_iff hc hg).mpr ((m ha hd).trans (mul_comm _ _))
      have sq : Scale r F t (b/c) (J/K) := eq.symm ▸ q.anti he hh
      have hC := mt (p.left.zeros l).2.mpr hc
      have hK := mt (q.left.zeros l).2.mpr hg
      exact ((div_eq_div_iff hC hK).mp ((p.anti ha hd).unique sq l)).trans (mul_comm _ _)
    apply mul_left_cancel₀ (mt (p.right.zeros l).2.mpr hd)
    linear_combination C*k-B*w
  apply mul_left_cancel₀ (mt (p.left.zeros l).1.mpr ha)
  linear_combination B*j-C*u

theorem Link.decode (p : Link r F s a b c d A B C D)
    (q : Link r F t e f g h I J K L) (l : Good r v F)
    (ab : a*g = c*e) (cd : b*h = d*f) (ef : a*f = b*e) (gh : c*h = d*g)
    (m : b = 0 → c = 0 → a*h = d*e) (o : a = 0 → d = 0 → b*g = c*f)
    (hp : C*z+D ≠ 0) (hq : K*z+L ≠ 0) :
    (A*z+B)/(C*z+D) = (I*z+J)/(K*z+L) := by
  have j := p.left.compare q.left l ab
  have k := p.right.compare q.right l cd
  have u : A*J = B*I := by
    have e1 : Pt r F s b a B A := by simpa using p.back (by simp) (Pt.zero ∅)
    have e2 : Pt r F t f e J I := by simpa using q.back (by simp) (Pt.zero ∅)
    exact (e1.compare e2 l ef.symm).symm
  have w : C*L = D*K := by
    have e1 : Pt r F s d c D C := by simpa using p.back (by simp) (Pt.inf ∅)
    have e2 : Pt r F t h g L K := by simpa using q.back (by simp) (Pt.inf ∅)
    exact (e1.compare e2 l gh.symm).symm
  have i := p.mainDiag q l ab cd m u w j k
  have f' := p.otherDiag q l ab cd o u w j k
  apply (div_eq_div_iff hp hq).mpr
  linear_combination z^2*j + z*i + z*f' + k

end Transfer

namespace Transfer
open OMA.S_oeis_a133568 Finset Filter
variable {n : ℕ} {r v : Row n} {s t u : Finset (Fin n)} {F : ℚ → ℚ}
  {a b c d A B C D e f g h x X y Y z : ℚ}

/-- A profile using the last input. Its transported matrix has well-defined
value at the fixed new letter z for the current generic old row. -/
def Run (r : Row n) (F : ℚ → ℚ) (z : ℚ) (s : Finset (Fin n)) (x a b c d : ℚ) : Prop :=
  ∃ A B C D, Link r F s a b c d A B C D ∧ C*z+D ≠ 0 ∧ x = (A*z+B)/(C*z+D)

theorem Run.rescale (p : Run r F z s x a b c d) (hn : h ≠ 0) :
    Run r F z s x (a*h) (b*h) (c*h) (d*h) := by
  obtain ⟨A,B,C,D,w,u,e⟩ := p
  exact ⟨A,B,C,D,by simpa only [mul_one] using w.rescale hn one_ne_zero,u,e⟩

theorem Run.neg (p : Run r F z s x a b c d) :
    Run r F z s (-x) (-a) (-b) c d := by
  obtain ⟨A,B,C,D,w,u,rfl⟩ := p
  refine ⟨_,_,_,_,w.neg,u,?_⟩
  ring

theorem Run.shift (p : Run r F z s x a b c d) (q : E r F t y Y)
    (l : Good r v F) (hd : Disjoint s t) :
    Run r F z (s ∪ t) (x+Y) (a+c*y) (b+d*y) c d := by
  obtain ⟨A,B,C,D,w,u,rfl⟩ := p
  refine ⟨_,_,_,_,w.shift q l hd,u,?_⟩
  rw [eq_div_iff u,add_mul,div_mul_cancel₀ _ u]
  ring

theorem Run.mul (p : Run r F z s x a b c d) (q : E r F t y Y)
    (l : Good r v F) (hd : Disjoint s t) :
    Run r F z (s ∪ t) (x*Y) (a*y) (b*y) c d := by
  obtain ⟨A,B,C,D,w,u,rfl⟩ := p
  refine ⟨_,_,_,_,w.mul q l hd,u,?_⟩
  ring

theorem Run.div (p : Run r F z s x a b c d) (q : E r F t y Y)
    (l : Good r v F) (hd : Disjoint s t) :
    Run r F z (s ∪ t) (x/Y) a b (c*y) (d*y) := by
  obtain ⟨A,B,C,D,w,u,rfl⟩ := p
  refine ⟨_,_,_,_,w.div q l hd,?_,?_⟩
  · convert mul_ne_zero u (q.nz l).2 using 1
    ring
  · rw [div_div];congr 1;ring

theorem Run.turn (p : Run r F z s x a b c d) (q : E r F t y Y)
    (l : Good r v F) (hd : Disjoint s t) (hx : x ≠ 0) :
    Run r F z (s ∪ t) (Y/x) (c*y) (d*y) a b := by
  obtain ⟨A,B,C,D,w,u,rfl⟩ := p
  refine ⟨_,_,_,_,w.turn q l hd,fun e => hx (by rw [e,zero_div]),?_⟩
  rw [div_div_eq_mul_div]
  ring

/-- All orientations of a binary node with one variable subtree and
one old subtree. Retain the precise unnormalized coefficients. -/
theorem Run.join (p : Run r F z s x a b c d) (q : E r F t (f/h) Y)
    (l : Good r v F) (hd : Disjoint s t) (hn : h ≠ 0) :
    Run r F z (s ∪ t) (x+Y) (a*h+c*f) (b*h+d*f) (c*h) (d*h) ∧
    Run r F z (s ∪ t) (x-Y) (a*h-c*f) (b*h-d*f) (c*h) (d*h) ∧
    Run r F z (s ∪ t) (Y-x) (c*f-a*h) (d*f-b*h) (c*h) (d*h) ∧
    Run r F z (s ∪ t) (x*Y) (a*f) (b*f) (c*h) (d*h) ∧
    Run r F z (s ∪ t) (x/Y) (a*h) (b*h) (c*f) (d*f) ∧
    (x ≠ 0 → Run r F z (s ∪ t) (Y/x) (c*f) (d*f) (a*h) (b*h)) := by
  have eq (m : ℚ) : m * (f/h) * h = m*f := by rw [mul_assoc,div_mul_cancel₀ _ hn]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [add_mul,eq] using (p.shift q l hd).rescale hn
  · simpa only [add_mul,mul_neg,neg_mul,eq,sub_eq_add_neg] using (p.shift q.neg l hd).rescale hn
  · simpa only [add_mul,neg_mul,eq,sub_eq_add_neg,add_comm] using (p.neg.shift q l hd).rescale hn
  · simpa only [eq] using (p.mul q l hd).rescale hn
  · simpa only [eq] using (p.div q l hd).rescale hn
  · intro hx
    simpa only [eq] using (p.turn q l hd hx).rescale hn

end Transfer

namespace Transfer
open OMA.S_oeis_a133568 Finset Filter
variable {n : ℕ} {r v : Row n} {s t : Finset (Fin (n+1))} {F : ℚ → ℚ}
  {a b c d e f g h x y z : ℚ}

def cut (s : Finset (Fin (n+1))) : Finset (Fin n) := univ.filter fun i => i.castSucc ∈ s

theorem cut_union (s t : Finset (Fin (n+1))) : cut (s ∪ t) = cut s ∪ cut t := by
  ext; simp [cut]

theorem cut_disjoint (hd : Disjoint s t) : Disjoint (cut s) (cut t) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  exact disjoint_left.mp hd (mem_filter.mp hi).2 (mem_filter.mp hj).2

def Code (r : Row n) (F : ℚ → ℚ) (z : ℚ) (s : Finset (Fin (n+1)))
    (x a b c d : ℚ) : Prop :=
  (Fin.last n ∉ s ∧ a = 0 ∧ c = 0 ∧ d ≠ 0 ∧ Evaluates r (cut s) (b/d) ∧ x = F (b/d)) ∨
  (Fin.last n ∈ s ∧ Run r F z (cut s) x a b c d)

theorem Code.old (hs : Fin.last n ∉ s) (ht : Fin.last n ∉ t)
    (hd : d ≠ 0) (ev : Evaluates r (cut s ∪ cut t) y) (eq : x = F y) (rat : b/d = y) :
    Code r F z (s ∪ t) x 0 b 0 d := by
  refine .inl ⟨by simp [hs,ht],rfl,rfl,hd,?_,?_⟩
  · rw [cut_union,rat]; exact ev
  · rw [rat]; exact eq

theorem Code.run (hs : Fin.last n ∈ s ∪ t)
    (p : Run r F z (cut s ∪ cut t) x a b c d) :
    Code r F z (s ∪ t) x a b c d :=
  .inr ⟨hs,by rw [cut_union];exact p⟩

theorem Code.ops (l : Good r v F) (hd : Disjoint s t)
    (p : Code r F z s x a b c d) (q : Code r F z t y e f g h) :
    Code r F z (s ∪ t) (x+y) (a*h+b*g+c*f+d*e) (b*h+d*f) (c*h+d*g) (d*h) ∧
    Code r F z (s ∪ t) (x-y) (a*h+b*g-c*f-d*e) (b*h-d*f) (c*h+d*g) (d*h) ∧
    Code r F z (s ∪ t) (x*y) (a*f+b*e) (b*f) (c*h+d*g) (d*h) ∧
    (y ≠ 0 → Code r F z (s ∪ t) (x/y) (a*h+b*g) (b*h) (c*f+d*e) (d*f)) := by
  have dd := cut_disjoint hd
  rcases p with ⟨hs,rfl,rfl,nd,hx,rfl⟩|⟨hs,hx⟩ <;>
    rcases q with ⟨ht,rfl,rfl,nh,hy,rfl⟩|⟨ht,hy⟩
  · simp only [zero_mul,mul_zero,add_zero,sub_zero]
    obtain ⟨j,k,m,o⟩ := l.rules dd hx hy
    have nf : f ≠ 0 := fun e => l.nz hy (by rw [e,zero_div])
    refine ⟨Code.old hs ht (mul_ne_zero nd nh) (.add dd hx hy) j.symm ?_,
      Code.old hs ht (mul_ne_zero nd nh) (.sub dd hx hy) k.symm ?_,
      Code.old hs ht (mul_ne_zero nd nh) (.mul dd hx hy) m.symm ?_,
      fun _ => Code.old hs ht (mul_ne_zero nd nf) (.div dd (l.nz hy) hx hy) o.symm ?_⟩
    · rw [div_add_div _ _ nd nh]
    · rw [div_sub_div _ _ nd nh]
    · rw [div_mul_div_comm]
    · rw [div_div_div_eq]
  · have e0 : E r F (cut s) (b/d) (F (b/d)) := ⟨_,subset_rfl,.inl ⟨hx,rfl⟩⟩
    obtain ⟨j,_,k,m,_,o⟩ := hy.join e0 l dd.symm nd
    rw [union_comm s t]
    have hm : Fin.last n ∈ t ∪ s := mem_union_left _ ht
    simp only [zero_mul,zero_add,add_zero,sub_zero]
    refine ⟨Code.run hm ?_,Code.run hm ?_,Code.run hm ?_,fun nz => Code.run hm ?_⟩
    · convert j using 1 <;> ring
    · convert k using 1 <;> ring
    · convert m using 1 <;> ring
    · convert o nz using 1 <;> ring
  · have e0 : E r F (cut t) (f/h) (F (f/h)) := ⟨_,subset_rfl,.inl ⟨hy,rfl⟩⟩
    obtain ⟨j,k,_,m,o,_⟩ := hx.join e0 l dd nh
    have hm : Fin.last n ∈ s ∪ t := mem_union_left _ hs
    simp only [mul_zero,add_zero,sub_zero]
    exact ⟨Code.run hm j,Code.run hm k,Code.run hm m,fun _ => Code.run hm o⟩
  · exact (disjoint_left.mp hd hs ht).elim

theorem Code.good (p : Code r F z s x a b c d) :
    (c ≠ 0 ∨ d ≠ 0) ∧ (a*d ≠ b*c ∨ a = 0 ∧ c = 0) := by
  rcases p with ⟨_,rfl,rfl,nd,_⟩|⟨_,_,_,_,_,m,_⟩
  · exact ⟨.inr nd,.inr ⟨rfl,rfl⟩⟩
  refine ⟨?_,.inl m.det⟩
  by_cases hc : c = 0
  · exact .inr fun hd => m.det (by rw [hc,hd,mul_zero,mul_zero])
  exact .inl hc

theorem Code.eq (l : Good r v F) (p : Code r F z s x a b c d) (q : Code r F z t y e f g h)
    (ab : a*g = c*e) (cd : b*h = d*f) (ef : a*f = b*e) (gh : c*h = d*g)
    (m : b = 0 → c = 0 → a*h = d*e) (o : a = 0 → d = 0 → b*g = c*f) : x = y := by
  rcases p with ⟨_,rfl,rfl,nd,hx,rfl⟩|⟨_,A,B,C,D,hp,hp',rfl⟩ <;>
    rcases q with ⟨_,rfl,rfl,nh,hy,rfl⟩|⟨_,I,J,K,L,hq,hq',rfl⟩
  · exact congrArg F ((div_eq_div_iff nd nh).mpr (cd.trans (mul_comm _ _)))
  · have nb : b ≠ 0 := fun e => l.nz hx (by rw [e,zero_div])
    have he : e = 0 := (mul_eq_zero.mp (by simpa using ef.symm : b*e = 0)).resolve_left nb
    have hg : g = 0 := (mul_eq_zero.mp (by simpa using gh.symm : d*g = 0)).resolve_left nd
    exact (hq.det (by simp [he,hg])).elim
  · have nf : f ≠ 0 := fun e => l.nz hy (by rw [e,zero_div])
    have ha : a = 0 := (mul_eq_zero.mp (by simpa using ef : a*f = 0)).resolve_right nf
    have hc : c = 0 := (mul_eq_zero.mp (by simpa using gh : c*h = 0)).resolve_right nh
    exact (hp.det (by simp [ha,hc])).elim
  · exact hp.decode hq l ab cd ef gh m o hp' hq'

end Transfer

namespace Transfer
open OMA.S_oeis_a133568 Finset Filter
variable {n : ℕ}

/-- The rational lift is regular at the old part of w. Its comparison
with the transported profile is only required generically, so it need
not be possible to divide by intermediate markers at w itself. -/
def Rel (r w : Row n) (z : ℚ) (s : Finset (Fin (n+1))) (x a b c d : ℚ) : Prop :=
  ∃ f : Row n → ℚ, Rep w f ∧ f w = x ∧
    ∀ᶠ v in gen n, ∀ F, Good r v F → Code r F z s (f v) a b c d

end Transfer

open Transfer OMA.S_oeis_a133568 Finset Filter

theorem OMA.solution : OMA.R_oeis_a133568_R1_H2_R1.H3 := by
  intro n r pos best invtest W _
  have p : Peak r := ⟨pos,best,invtest⟩
  let w : Row n := fun i => W i.castSucc
  let z : ℚ := W (Fin.last n)
  refine ⟨Rel r w z,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨fun v => (v i : ℚ),⟨MvPolynomial.X i,1,by simp,fun _ _ => by simp [ev]⟩,
      rfl,Eventually.of_forall ?_⟩
    intro v F l
    have eq : cut {i.castSucc} = {i} := by ext; simp [cut]
    exact .inl ⟨by simp [Ne.symm (Fin.castSucc_ne_last i)],rfl,rfl,one_ne_zero,
      by rw [eq,div_one]; exact .input i,by rw [div_one,l.leaf]⟩
  · refine ⟨fun _ => z,⟨MvPolynomial.C z,1,by simp,fun _ _ => by simp [ev]⟩,
      rfl,Eventually.of_forall ?_⟩
    intro v F l
    have eq : cut {Fin.last n} = ∅ := by ext; simp [cut]
    refine .inr ⟨mem_singleton_self _,?_⟩
    rw [eq]
    exact ⟨1,0,0,1,Link.start,by simp,by simp⟩
  · rintro s t x y a b c d e f g h hd ⟨U,hu,rfl,hU⟩ ⟨V,hv,rfl,hV⟩
    refine ⟨⟨_,hu.add hv,rfl,?_⟩,⟨_,hu.sub hv,rfl,?_⟩,⟨_,hu.mul hv,rfl,?_⟩,?_⟩
    · filter_upwards [hU,hV] with v i j F l
      exact (Code.ops l hd (i F l) (j F l)).1
    · filter_upwards [hU,hV] with v i j F l
      exact (Code.ops l hd (i F l) (j F l)).2.1
    · filter_upwards [hU,hV] with v i j F l
      exact (Code.ops l hd (i F l) (j F l)).2.2.1
    · intro nz
      have reg : ∀ᶠ v in gen n, V v ≠ 0 :=
        (hv.compare (Rep.zero w)).resolve_left (fun h => nz (h.2 rfl))
      refine ⟨_,hu.div hv nz,rfl,?_⟩
      filter_upwards [hU,hV,reg] with v i j hn F l
      exact (Code.ops l hd (i F l) (j F l)).2.2.2 hn
  · rintro s x a b c d ⟨U,_,_,hU⟩
    obtain ⟨v,u,F,l⟩ := (hU.and (generic p)).exists
    exact (u F l).good
  · rintro s t x y a b c d e f g h ⟨U,hu,rfl,hU⟩ ⟨V,hv,rfl,hV⟩ ab cd ef gh m o
    rcases hu.compare hv with ⟨_,eq⟩|ne
    · exact eq rfl
    obtain ⟨v,hn,i,j,F,l⟩ := (ne.and (hU.and (hV.and (generic p)))).exists
    exact (hn (Code.eq l (i F l) (j F l) ab cd ef gh m o)).elim
