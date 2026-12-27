import OMAStatements.S_joint_spectral_radius_strict_inequality_decidability
/-
停机归约改编自 Toru Tanaka 的 TruthMines.StrictStability
https://github.com/tomato414941/truth-mines/tree/45a57acdef36601f532695097bbf4b380f8afbb3
合并所需模块，裁剪无关的丢番图方程部分，展开局部记号。
SingleFold 中的计数机编译部分源自 openai/math (0a7d702b)，Apache-2.0。
MIT License

Copyright (c) 2026 tomato414941

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

-- Dyadic
/-! Local coordinates for paperfolding words. Only the first two bits at and
above the valuation are needed. We use the sign bit convention that false
means +1. -/

noncomputable section

namespace TruthMines.StrictStability

abbrev Z := ℤ_[2]

def Near (k : ℕ) (x y : Z) := (2 : Z)^k ∣ x - y

variable {i j k : ℕ} {a b x y z u v : Z}

namespace Near

theorem refl (k : ℕ) (x : Z) : Near k x x := by simp [Near]

theorem symm (h : Near k x y) : Near k y x := by
  simpa [Near, neg_sub] using dvd_neg.mpr h

theorem trans (h : Near k x y) (g : Near k y z) : Near k x z := by
  unfold Near at *
  convert dvd_add h g using 1
  abel

theorem lower (h : Near k x y) (hj : j ≤ k) : Near j x y :=
  dvd_trans (pow_dvd_pow _ hj) h

theorem add (h : Near k x y) (g : Near k u v) : Near k (x+u) (y+v) := by
  unfold Near at *
  convert dvd_add h g using 1
  abel

theorem sub (h : Near k x y) (g : Near k u v) : Near k (x-u) (y-v) := by
  unfold Near at *
  convert dvd_sub h g using 1
  abel

theorem mul (h : Near k x y) (c : Z) : Near k (c*x) (c*y) := by
  unfold Near at *
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem add_right (h : Near k x y) (a : Z) : Near k (x+a) (y+a) :=
  h.add (.refl _ _)

theorem sub_right (h : Near k x y) (a : Z) : Near k (x-a) (y-a) :=
  h.sub (.refl _ _)

theorem shift (k : ℕ) (x c : Z) : Near k (x + 2^k*c) x := by
  simp [Near]

theorem appr (k : ℕ) (x : Z) : Near k x (x.appr k) := by
  simpa [Near, Ideal.mem_span_singleton] using PadicInt.appr_spec k x

theorem zero : Near k x 0 ↔ (2 : Z)^k ∣ x := by simp [Near]

theorem of_int {m n : ℤ} : Near k m n ↔ (2 : ℤ)^k ∣ m - n := by
  simpa [Near] using PadicInt.pow_p_dvd_int_iff (p := 2) k (m-n)

theorem of_nat {m n : ℕ} : Near k m n ↔ m ≡ n [MOD 2^k] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  simpa using (of_int (k := k) (m := m) (n := n))

theorem val (hx : x ≠ 0) : Near k x 0 ↔ k ≤ x.valuation := by
  simpa [Near, Ideal.mem_span_singleton] using
    PadicInt.mem_span_pow_iff_le_valuation x hx k

theorem all (h : ∀ k, Near k x y) : x = y := by
  by_contra hn
  have hh := (val (k := (x-y).valuation+1) (sub_ne_zero.mpr hn)).mp
    (by simpa [Near] using h ((x-y).valuation+1))
  omega

end Near

def sgn (e : Bool) : Z := if e then -1 else 1

@[simp] theorem sgn_false : sgn false = 1 := rfl
@[simp] theorem sgn_true : sgn true = -1 := rfl
@[simp] theorem sgn_not (e : Bool) : sgn (!e) = -sgn e := by cases e <;> simp
@[simp] theorem sgn_xor (e f : Bool) : sgn (e ^^ f) = sgn e * sgn f := by
  cases e <;> cases f <;> simp

/-- The oriented cylinder at level j. -/
def Dir (j : ℕ) (e : Bool) (x : Z) := Near (j+2) x (2^j * sgn e)

variable {e f : Bool}

namespace Dir

theorem model (j : ℕ) (e : Bool) : Dir j e (2^j * sgn e) := .refl _ _

theorem move (h : Dir j e x) (g : Near (j+2) y x) : Dir j e y := g.trans h

theorem form (h : Dir j e x) : ∃ t : Z, x = 2^j * (sgn e + 4*t) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [pow_add] at ht; linear_combination ht⟩

theorem of_form (j : ℕ) (e : Bool) (t : Z) :
    Dir j e (2^j * (sgn e + 4*t)) := by
  refine ⟨t, ?_⟩
  ring

theorem close (h : Dir j e x) : Near j x 0 := by
  obtain ⟨t, ht⟩ := h.form
  exact Near.zero.mpr ⟨_, ht⟩

theorem odd (h : Dir j e x) : Near (j+1) x (2^j) := by
  obtain ⟨t, ht⟩ := h.form
  rw [ht]
  cases e
  · exact ⟨2*t, by simp; ring⟩
  · exact ⟨2*t-1, by simp; ring⟩

theorem strict (h : Dir j e x) : ¬Near (j+1) x 0 := by
  intro g
  have hn := Near.zero.mp (h.odd.symm.trans g)
  have hn' : (2:Z)^j * 2 ∣ 2^j * 1 := by simpa [pow_succ] using hn
  have ht := (mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2:Z) ≠ 0))).mp hn'
  have hu : (2:ℤ)^1 ∣ 1 := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa)
  norm_num at hu

theorem ne (h : Dir j e x) : x ≠ 0 := by
  rintro rfl
  exact h.strict (.refl _ _)

theorem level (h : Dir j e x) : x.valuation = j := by
  have ha := (Near.val h.ne).mp h.close
  have hb := mt (Near.val h.ne).mpr h.strict
  omega

theorem unique (h : Dir j e x) (g : Dir i f x) : j = i ∧ e = f := by
  have hij := h.level.symm.trans g.level
  subst i
  have hh : Near (j+2) (2^j * sgn e) (2^j * sgn f) := Near.trans (Near.symm h) g
  unfold Near at hh
  rw [pow_add, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (2 : Z) ≠ 0))] at hh
  refine ⟨rfl, ?_⟩
  have hd : ¬ (4 : Z) ∣ (2 : Z) := by
    intro ht
    have hu := (PadicInt.pow_p_dvd_int_iff (p := 2) 2 2).mp (by norm_num; exact ht)
    norm_num at hu
  cases e <;> cases f <;> norm_num at hh ⊢ <;> contradiction

theorem exists_dir (hx : x ≠ 0) : ∃ j e, Dir j e x := by
  let j := x.valuation
  obtain ⟨t, ht⟩ := Near.zero.mp ((Near.val hx).mpr (le_refl j))
  have nod : ¬(2:Z) ∣ t := by
    rintro ⟨u, hu⟩
    have hh : Near (j+1) x 0 := Near.zero.mpr ⟨u, by rw [ht, hu, pow_succ, mul_assoc]⟩
    exact Nat.not_succ_le_self _ ((Near.val hx).mp hh)
  have h := Near.appr 2 t
  have hn := t.appr_lt 2
  have hh : (2:Z)^2 ∣ t - t.appr 2 := h
  generalize he : t.appr 2 = n at hh hn
  interval_cases n
  · exact False.elim (nod (by simpa using dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hh))
  · obtain ⟨u,hu⟩ := hh
    refine ⟨j,false,u,?_⟩
    simp only [Nat.cast_one] at hu
    rw [ht, pow_add, sgn_false]
    linear_combination (2:Z)^j * hu
  · have hh' : (2:Z) ∣ t - 2 := by
      simpa using dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hh
    exact False.elim (nod (by simpa using dvd_add hh' (dvd_refl (2:Z))))
  · obtain ⟨u,hu⟩ := hh
    refine ⟨j,true,u+1,?_⟩
    norm_num at hu
    rw [ht, pow_add, sgn_true]
    linear_combination (2:Z)^j * hu

theorem flip (h : Dir j e x) (g : Dir i f y) (r : ℕ) (hj : j+1=i+r) :
    Dir j (!e) (x+2^r*y) := by
  have hy : Near (j+2) (2^r*y) (2^(j+1)) := by
    have hv := g.odd
    rw [show j+2=r+(i+1) by omega, show j+1=r+i by omega, pow_add _ r i]
    unfold Near at hv ⊢
    rw [pow_add _ r (i+1), ← mul_sub]
    exact mul_dvd_mul_left _ hv
  refine Dir.move ?_ (Near.add h hy)
  cases e
  · exact ⟨1,by simp; ring⟩
  · exact ⟨0,by simp; ring⟩

theorem steady (h : Dir j e x) (g : Dir i f y) (r : ℕ) (hj : j+2 ≤ i+r) :
    Dir j e (x+2^r*y) := by
  refine h.move ?_
  have hdiv := Near.zero.mp g.close
  simpa [Near] using dvd_trans (pow_dvd_pow (2:Z) (show j+2 ≤ r+i by omega))
    (show (2:Z)^(r+i) ∣ 2^r*y by rw [pow_add]; exact mul_dvd_mul_left _ hdiv)

end Dir

end TruthMines.StrictStability
end

-- Probes
/-! Synchronizing independent paperfolding words, without reading an
initial marker. The two axes must simultaneously cover every finite
dyadic grid. The controller checks only disjunctions of two bit equalities.
-/

noncomputable section

namespace TruthMines.StrictStability

/-- The parameter of a paperfolding word. At the single possible exceptional
position the observed sign is unrestricted. -/
structure Clock where
  origin : Z
  bit : ℕ → Bool

def Clock.At (A : Clock) (x : Z) (v : Bool) :=
  ∀ ⦃j : ℕ⦄ ⦃e : Bool⦄, Dir j e (x-A.origin) → v = (A.bit j ^^ e)

/-- Time zero is the instant before the first block is read. -/
def Reads (A : Clock) (u : ℕ → Z) (a : ℕ → Bool) :=
  ∀ t, 0 < t → A.At (u t) (a t)

/-- Every pair of residue classes occurs, at every precision. -/
def Grid (u v : ℕ → Z) :=
  ∀ (k : ℕ) (x y : Z), ∃ t, 0 < t ∧ Near k (u t) x ∧ Near k (v t) y

variable {u v : ℕ → Z} {A B C D : Clock} {a b c d : ℕ → Bool}
  {x y : Z} {i j : ℕ} {e f : Bool}

theorem Grid.symm (g : Grid u v) : Grid v u := by
  intro k x y
  obtain ⟨t, ht, h₁, h₂⟩ := g k y x
  exact ⟨t, ht, h₂, h₁⟩

theorem Clock.At.exists (A : Clock) (x : Z) : ∃ v, A.At x v := by
  by_cases hx : x-A.origin = 0
  · exact ⟨false, fun _ _ h => absurd hx h.ne⟩
  obtain ⟨j,e,h⟩ := Dir.exists_dir hx
  refine ⟨A.bit j ^^ e, fun i f g => ?_⟩
  obtain ⟨rfl,rfl⟩ := h.unique g
  rfl

theorem Clock.At.eq {p q : Bool} (h : A.At x p) (h' : A.At x q) (hx : x ≠ A.origin) :
    p = q := by
  obtain ⟨_,_,hh⟩ := Dir.exists_dir (sub_ne_zero.mpr hx)
  exact (h hh).trans (h' hh).symm

theorem Clock.At.stable {p : Bool} (h : A.At x p) (hx : x ≠ A.origin) :
    ∃ k, ∀ {y : Z} {q : Bool}, Near k y x → A.At y q → q = p := by
  obtain ⟨i,e,g⟩ := Dir.exists_dir (sub_ne_zero.mpr hx)
  exact ⟨i+2, fun hxy hh => (hh (g.move (hxy.sub_right _))).trans (h g).symm⟩

theorem Clock.arbitrary (A : Clock) (k : ℕ) (p : Bool) :
    ∃ y, Near k y A.origin ∧ y ≠ A.origin ∧ A.At y p := by
  let e := A.bit k ^^ p
  let y := A.origin + 2^k * sgn e
  have g : Dir k e (y-A.origin) := by simpa [y] using Dir.model k e
  refine ⟨y, Near.shift _ _ _, sub_ne_zero.mp g.ne, fun i f h => ?_⟩
  obtain ⟨rfl,rfl⟩ := g.unique h
  simp [e]

def translate (A : Clock) (x : Z) : Clock := ⟨A.origin+x,A.bit⟩

/-- A paperfolding word is determined by its values off its singularity.
We even allow one extra point to be omitted. -/
theorem Clock.rigid {r s : Z} (hs : s ≠ 0)
    (test : ∀ (x : Z) (p q : Bool), x ≠ A.origin → x ≠ C.origin → r+s*x ≠ D.origin →
      A.At x p → C.At x q → p=q) :
    A = C := by
  have extend (x : Z) (p q : Bool) (ha : x ≠ A.origin) (hc : x ≠ C.origin)
      (hp : A.At x p) (hq : C.At x q) : p=q := by
    by_cases h : r+s*x ≠ D.origin
    · exact test x p q ha hc h hp hq
    push Not at h
    obtain ⟨i,e,hi⟩ := Dir.exists_dir (sub_ne_zero.mpr ha)
    obtain ⟨j,f,hj⟩ := Dir.exists_dir (sub_ne_zero.mpr hc)
    let k := i+j+2
    let y := x + 2^k*1
    have hnear : Near k y x := Near.shift _ _ _
    have hi' := hi.move ((hnear.lower (show i+2 ≤ k by unfold k; omega)).sub_right _)
    have hj' := hj.move ((hnear.lower (show j+2 ≤ k by unfold k; omega)).sub_right _)
    have hd : r+s*y ≠ D.origin := by
      rw [← h]
      simp only [y, ne_eq, add_right_inj, mul_eq_mul_left_iff, add_eq_left,
        mul_one, hs, or_false]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨p',hp'⟩ := Clock.At.exists A y
    obtain ⟨q',hq'⟩ := Clock.At.exists C y
    have ht := test y p' q' (sub_ne_zero.mp hi'.ne) (sub_ne_zero.mp hj'.ne) hd hp' hq'
    exact (hp hi).trans ((hp' hi').symm.trans (ht.trans ((hq' hj').trans (hq hj).symm)))
  have ha : A.origin = C.origin := by
    by_contra hn
    obtain ⟨p,hp⟩ := Clock.At.exists C A.origin
    obtain ⟨k,hk⟩ := hp.stable hn
    obtain ⟨j,e,hj⟩ := Dir.exists_dir (sub_ne_zero.mpr hn)
    obtain ⟨y,hy,hy',hq⟩ := A.arbitrary (k+j+2) (!p)
    have g := hj.move ((hy.lower (show j+2 ≤ k+j+2 by omega)).sub_right _)
    obtain ⟨q,hq'⟩ := Clock.At.exists C y
    have ht := extend y (!p) q hy' (sub_ne_zero.mp g.ne) hq hq'
    have hq'' := hk (hy.lower (by omega)) hq'
    cases p <;> simp_all
  have hb : A.bit = C.bit := by
    funext j
    let y := A.origin + 2^j * sgn false
    have h : Dir j false (y-A.origin) := by simpa [y] using Dir.model j false
    have h' : Dir j false (y-C.origin) := ha ▸ h
    obtain ⟨p,hp⟩ := Clock.At.exists A y
    obtain ⟨q,hq⟩ := Clock.At.exists C y
    have ht := extend y p q (sub_ne_zero.mp h.ne) (sub_ne_zero.mp h'.ne) hp hq
    simpa [hp h,hq h'] using ht
  cases A
  cases C
  simp_all

/-- Approach the singularity of B from both sign cylinders. A and C must
then agree, since D has only one possible value at a regular point. -/
theorem probe {r s : Z} (hs : s ≠ 0) (g : Grid u v)
    (ha : Reads A u a) (hb : Reads B v b)
    (hc : Reads C (fun t => u t + r * v t) c)
    (hd : Reads D (fun t => v t + s * u t) d)
    (test : ∀ t, 0 < t → c t = a t ∨ d t = b t) :
    C = translate A (r*B.origin) := by
  suffices hh : A = translate C (-(r*B.origin)) by
    rw [hh]
    simp [translate]
  refine Clock.rigid (D := D) (r := B.origin) hs ?_
  intro x p q hx hx' hy hp hq
  have hn : x+r*B.origin ≠ C.origin := by
    simp [translate, ← sub_eq_add_neg, eq_sub_iff_add_eq] at hx'
    exact hx'
  have hq' : C.At (x+r*B.origin) q := by
    intro i e h
    exact hq (j := i) (e := e) (by simpa [translate, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm] using h)
  obtain ⟨w, hw⟩ := Clock.At.exists D (B.origin+s*x)
  obtain ⟨i,hi⟩ := hp.stable hx
  obtain ⟨j,hj⟩ := hq'.stable hn
  obtain ⟨k,hk⟩ := hw.stable hy
  obtain ⟨y,hy₁,hy₂,hw'⟩ := B.arbitrary (i+j+k) (!w)
  obtain ⟨l,hl⟩ := hw'.stable hy₂
  obtain ⟨t,ht,hu,hv⟩ := g (i+j+k+l) x y
  have hv' := (hv.lower (show i+j+k ≤ i+j+k+l by omega)).trans hy₁
  have ho := hi (hu.lower (by omega)) (ha t ht)
  have hc' := hj ((hu.lower (by omega)).add ((hv'.lower (by omega)).mul _)) (hc t ht)
  have hd' := hk ((hv'.lower (by omega)).add ((hu.lower (by omega)).mul _)) (hd t ht)
  have hb' := hl (hv.lower (by omega)) (hb t ht)
  rcases test t ht with ht'|ht'
  · exact ho.symm.trans (ht'.symm.trans hc')
  · rw [hd',hb'] at ht'
    cases w <;> contradiction

end TruthMines.StrictStability
end

-- Blocks
/-! Arithmetic inside blocks between returns to a dyadic residue class.
The orientation of the paper folds is left entirely free. -/

noncomputable section

namespace TruthMines.StrictStability

theorem Near.of_nat_zero {x k : ℕ} : Near k x 0 ↔ (2:ℕ)^k ∣ x := by
  simpa [Nat.modEq_zero_iff_dvd] using (Near.of_nat (k := k) (m := x) (n := 0))

theorem Near.exists_nat (k : ℕ) (x : Z) : ∃ n : ℕ, 0 < n ∧ Near k n x := by
  refine ⟨x.appr k + 2^k, by positivity, ?_⟩
  push_cast
  exact Near.trans (by simpa using Near.shift k (x.appr k) 1) (Near.appr k x).symm

theorem Dir.nat_small {r k : ℕ} (h : 0 < r) (h' : r < 2^k) :
    ∃ j e, j < k ∧ Dir j e r := by
  obtain ⟨j,e,hj⟩ := Dir.exists_dir (x := r) (by exact_mod_cast h.ne')
  refine ⟨j,e,?_,hj⟩
  by_contra! hkj
  exact (Nat.not_le_of_lt h') (Nat.le_of_dvd h (Near.of_nat_zero.mp (hj.close.lower hkj)))

theorem Near.residue {k : ℕ} (x : Z) :
    ∃ r : ℕ, r < 2^k ∧ Near k r x := ⟨_,x.appr_lt _, (Near.appr _ _).symm⟩

theorem Near.lift_bit {x y : Z} {k : ℕ} (h : Near k x y) :
    Near (k+1) x y ∨ Near (k+1) x (y+2^k) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨r,hr,⟨u,hu⟩⟩ := Near.residue (k := 1) t
  interval_cases r
  · left
    refine ⟨-u, ?_⟩
    simp at hu
    rw [ht, pow_succ]
    linear_combination -(2:Z)^k * hu
  · right
    refine ⟨-u, ?_⟩
    simp at hu
    rw [pow_succ]
    linear_combination ht - (2:Z)^k * hu

theorem Dir.nat_add {j : ℕ} {e : Bool} {a : Z} {n r : ℕ}
    (h : Dir j e r) (hn : Near (j+2) n a) : Dir j e (↑(n+r) - a) := by
  refine h.move ?_
  push_cast
  simpa [Near,add_sub_right_comm] using hn

theorem Dir.nat_unit (j : ℕ) : Dir j false ((↑((2:ℕ)^j)) : Z) := by
  simpa using Dir.model j false

theorem Dir.nat_three (j : ℕ) : Dir j true ((↑(3*(2:ℕ)^j)) : Z) := by
  push_cast
  convert Dir.of_form j true 1 using 1
  simp
  ring

theorem Dir.nat_two (j : ℕ) : Dir (j+1) false ((↑(2*(2:ℕ)^j)) : Z) := by
  rw [mul_comm, ← pow_succ]
  exact Dir.nat_unit _

theorem Near.nat_mul {a : Z} {k n : ℕ} (h : Near k n a) (l : ℕ) :
    Near k (↑(n+l*2^k)) a := by
  push_cast
  rw [mul_comm (l : Z)]
  exact (Near.shift _ _ _).trans h

theorem Near.nat_add {a : Z} {k n : ℕ} (h : Near k n a) : Near k (↑(n+2^k)) a := by
  simpa using h.nat_mul 1

theorem sgn_sq (e : Bool) : sgn e * sgn e = 1 := by cases e <;> simp

/-- Each increment of the auxiliary time is 2 on a plus sign and 1 on a
minus sign. Multiplying by two keeps the centered increments integral. -/
def Slow (A : Clock) (v : ℕ → Z) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ ⦃j : ℕ⦄ ⦃e : Bool⦄, Dir j e (t - A.origin) →
    2 * (v t - v (t-1)) = 3 + sgn (A.bit j ^^ e)

/-- Sums of the centered increments. -/
def height (v : ℕ → Z) (t : ℕ) : Z := 2*v t - 3*t

variable {A : Clock} {v : ℕ → Z} {n m k j : ℕ}

theorem Slow.inc (h : Slow A v) {r : ℕ} (hr : 0 < r) {e : Bool}
    (hd : Dir j e (r - A.origin)) :
    height v r = height v (r-1) + sgn (A.bit j ^^ e) := by
  unfold height
  rw [Nat.cast_sub hr, Nat.cast_one]
  linear_combination h r hr hd

/-- Every prefix shorter than half the block has the same increments. -/
theorem Slow.same (h : Slow A v) (hn : Near (k+1) n A.origin)
    (hm : Near (k+1) m A.origin) (r : ℕ) (hr : r < 2^k) :
    height v (n+r) - height v n = height v (m+r) - height v m := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨i,e,hi,hu⟩ := Dir.nat_small (by omega : 0 < r+1) hr
    rw [h.inc (by omega) (hu.nat_add (hn.lower (by omega))),
        h.inc (by omega) (hu.nat_add (hm.lower (by omega)))]
    simp only [Nat.add_succ, Nat.succ_sub_one]
    linear_combination ih (by omega)

theorem Slow.interior (h : Slow A v) (k : ℕ) (n : ℕ) (hn : Near (k+1) n A.origin) :
    height v (n + 2^(k+1)-1) - height v n =
      height v (n + 2^k) - height v (n + 2^k - 1) := by
  induction k generalizing n with
  | zero =>
    simp [show n+2-1=n+1 by omega]
  | succ k ih =>
    have h₁ := ih n (hn.lower (by omega))
    have h₂ := ih (n + 2^(k+1)) (hn.lower (show k+1 ≤ k+1+1 by omega)).nat_add
    have hu := h.inc (r := n+2^k) (by positivity) ((Dir.nat_unit k).nat_add hn)
    have hw := h.inc (r := n+3*2^k) (by positivity) ((Dir.nat_three k).nat_add hn)
    simp only [Bool.xor_false, Bool.xor_true, sgn_not] at hu hw
    rw [show n+2^(k+1)+2^k = n+3*2^k by rw [pow_succ]; omega] at h₂
    rw [pow_succ _ (k+1), show n+2^(k+1)*2=n+2^(k+1)+2^(k+1) by omega]
    linear_combination h₁+h₂+hu+hw

end TruthMines.StrictStability
end

-- Lift
/-! A choice of the high base-four digits allows the auxiliary reading to
cover all residues while keeping the main reading fixed. This is a finite
level lifting argument. -/

noncomputable section

namespace TruthMines.StrictStability

variable {A : Clock} {u v : ℕ → Z} {k q n m : ℕ} {e : Bool}

theorem Dir.digit_one_or_three {a : Z} (hn : Near (q+2) n a) (e : Bool) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ n + 2^(q+1) ∧ Near (q+1) m a ∧
      Dir q e (↑(m+2^q)-a) := by
  cases e
  · exact ⟨n, le_rfl, Nat.le_add_right _ _, hn.lower (by omega), (Dir.nat_unit _).nat_add hn⟩
  · refine ⟨n+2^(q+1), Nat.le_add_right _ _, le_rfl,
      (hn.lower (show q+1 ≤ q+2 by omega)).nat_add, ?_⟩
    rw [show n+2^(q+1)+2^q = n+3*2^q by rw [pow_succ]; omega]
    exact (Dir.nat_three _).nat_add hn

/-- Switching a high digit from 1 to 2 changes two signed Gray bits.
Its immediate higher neighbor can be chosen to make the changes agree. -/
theorem Slow.switch (h : Slow A v) (hn : Near (q+4) n A.origin) (hk : k ≤ q) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ n + 2^(q+3) ∧ Near (q+3) m A.origin ∧
      ∀ r < 2^q, Near k (v (m+2^(q+1)+2^(q+1)+r))
        (v (m+2^(q+1)+r) + sgn (!A.bit q)) := by
  let e := A.bit (q+2) ^^ (!A.bit q)
  obtain ⟨m,hm₁,hm₂,hm,hend⟩ := Dir.digit_one_or_three (q := q+2) hn e
  refine ⟨m,hm₁,hm₂,hm,fun r hr => ?_⟩
  let a := m+2^(q+1)
  let b := a+2^(q+1)
  have he : b=m+2^(q+2) := by
    dsimp [b,a]
    rw [pow_succ _ (q+1)]
    omega
  have ha := (hm.lower (show q+1 ≤ q+3 by omega)).nat_add
  have hb : Near (q+1) b A.origin := ha.nat_add
  have hc : Dir q true (↑(a+2^q) - A.origin) := by
    rw [show a+2^q=m+3*2^q by unfold a; rw [pow_succ]; omega]
    exact (Dir.nat_three _).nat_add (hm.lower (by omega))
  have hi := h.interior q a ha
  have hm' := h.inc (by positivity) hc
  have he' : Dir (q+2) e (↑b-A.origin) := by rw [he]; exact hend
  have he'' := h.inc (r := b) (by unfold b; positivity) he'
  have hu := h.same hb ha r hr
  have hs : (A.bit (q+2) ^^ e) = (!A.bit q) := by simp [e]
  rw [hs] at he''
  rw [Bool.xor_true] at hm'
  have hdiff : height v (b+r) - height v (a+r) = 2 * sgn (!A.bit q) := by
    change height v (b-1) - height v a =
      height v (a+2^q) - height v (a+2^q-1) at hi
    linear_combination hi + hm' + he'' + hu
  unfold height at hdiff
  simp only [b, a, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hdiff
  have hz : v (a+2^(q+1)+r) - (v (a+r)+sgn (!A.bit q)) = (2:Z)^q*3 := by
    apply mul_left_cancel₀ (by norm_num : (2:Z) ≠ 0)
    unfold a
    linear_combination hdiff
  change Near k (v (a+2^(q+1)+r)) _
  unfold Near
  rw [hz]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _

/-- A time coordinate to which the lifting construction applies. -/
structure Blocks (A : Clock) (u : ℕ → Z) : Prop where
  cover (k j n : ℕ) (hj : k+1 ≤ j) (hn : Near (2*j) n A.origin) (x : Z) :
    ∃ r : ℕ, r < 2^(2*j) ∧ Near k (u (n+r)) x
  repeatDigit (k j m : ℕ) (hj : k ≤ j) (hm : Near (2*j+2) m A.origin)
    (r : ℕ) (hr : r < 2^(2*j)) :
    Near k (u (m+2^(2*j)+2^(2*j)+r)) (u (m+2^(2*j)+r))

theorem Blocks.linear (A : Clock) : Blocks A (fun n => n) where
  cover k j n hj _ x := by
    obtain ⟨r, hr, h⟩ := Near.residue (k := k) (x-n)
    refine ⟨r, hr.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)), ?_⟩
    push_cast
    simpa [add_comm, sub_add_cancel] using h.add_right n
  repeatDigit k j m hj _ r _ := by
    push_cast
    apply Near.add_right
    simpa using (Near.shift (2*j) (↑m+(2:Z)^(2*j)) 1).lower (show k ≤ 2*j by omega)

/-- On a sufficiently large aligned block, one can prescribe u mod 2^k and
still obtain an interval of L+1 successive residues for v. -/
theorem Blocks.lift (U : Blocks A u) (V : Slow A v) (k L : ℕ) (x : Z)
    (n j : ℕ) (hj : k+1+3*L ≤ j) (hn : Near (2*j) n A.origin) :
    ∃ y : Z, ∀ i : ℕ, i ≤ L → ∃ r : ℕ, r < 2^(2*j) ∧
      Near k (u (n+r)) x ∧ Near k (v (n+r)) (y+i) := by
  induction L generalizing n j with
  | zero =>
    obtain ⟨r, hr, hu⟩ := U.cover k j n (by omega) hn x
    exact ⟨v (n+r), fun i hi => ⟨r,hr,hu,by simp [show i=0 by omega, Near]⟩⟩
  | succ L ih =>
    obtain ⟨p,hp⟩ : ∃ p, j=p+3 := ⟨j-3, by omega⟩
    subst j
    let q := 2*p+1
    have hh : Near (q+4) n A.origin := hn.lower (by unfold q; omega)
    obtain ⟨m,hm,hm',hm₁,hv⟩ := V.switch hh (k := k) (by unfold q; omega)
    let a := m+2^(q+1)
    have ha : Near (q+1) a A.origin := (hm₁.lower (show q+1 ≤ q+3 by omega)).nat_add
    obtain ⟨y,hy⟩ := ih a p (by omega) (ha.lower (show 2*p ≤ q+1 by unfold q; omega))
    let good := fun z : Z => ∃ r : ℕ, r < 2^(2*(p+3)) ∧
        Near k (u (n+r)) x ∧ Near k (v (n+r)) z
    have pair (i : ℕ) (hi : i ≤ L) :
        good (y+i) ∧ good (y+i+sgn (!A.bit q)) := by
      obtain ⟨r, hr, hu, hw⟩ := hy i hi
      have hr' : r < 2^q := hr.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold q; omega))
      have ht : 2*(p+1)=q+1 := by unfold q; omega
      have hrep := U.repeatDigit k (p+1) m (by omega)
        (by rw [ht]; exact hm₁) r (by rw [ht]; rw [pow_succ]; omega)
      rw [ht] at hrep
      have hlim : a+2^(q+1)+r < n+2^(2*(p+3)) := by
        rw [show 2*(p+3)=q+5 by unfold q; omega, pow_add _ q 5]
        unfold a
        rw [pow_add _ q 3] at hm'
        rw [pow_succ]
        omega
      have hlo : n ≤ a := by unfold a; omega
      constructor
      · refine ⟨a+r-n, by omega, ?_⟩
        rw [Nat.add_sub_of_le (by omega : n ≤ a+r)]
        exact ⟨hu,hw⟩
      · refine ⟨a+2^(q+1)+r-n, by omega, ?_⟩
        rw [Nat.add_sub_of_le (by omega : n ≤ a+2^(q+1)+r)]
        exact ⟨hrep.trans hu, (hv r hr').trans (hw.add_right _)⟩
    cases he : (!A.bit q) with
    | false =>
      refine ⟨y,fun i hi => ?_⟩
      cases i with
      | zero => exact (pair 0 (Nat.zero_le _)).1
      | succ i =>
        simpa [he,Nat.cast_succ,← add_assoc] using (pair i (by omega)).2
    | true =>
      refine ⟨y-1,fun i hi => ?_⟩
      cases i with
      | zero =>
        simpa [he,sub_eq_add_neg] using (pair 0 (Nat.zero_le _)).2
      | succ i =>
        rw [Nat.cast_succ, show y-1+(i+1)=y+i by ring]
        exact (pair i (by omega)).1

theorem Blocks.grid (U : Blocks A u) (V : Slow A v) : Grid u v := by
  intro k x y
  let j := k+1+3*2^k
  obtain ⟨n,hn,ha⟩ := Near.exists_nat (2*j) A.origin
  obtain ⟨z,hz⟩ := U.lift V k (2^k) x n j (le_refl _) ha
  obtain ⟨i,hi,hu⟩ := Near.residue (k := k) (y-z)
  obtain ⟨r,_,h₁,h₂⟩ := hz i hi.le
  refine ⟨n+r,by omega,h₁,h₂.trans ?_⟩
  simpa [add_comm] using hu.add_right z

end TruthMines.StrictStability
end

-- Rate
/-! A finite-control change of speed divides even dyadic valuations by two.
The four subblocks at digit j have weights (1,b,b,−1). In particular their
sum has absolute value two regardless of the free orientation b. -/

noncomputable section

namespace TruthMines.StrictStability

def len (j : ℕ) := 2^(2*j)

theorem len_pos (j : ℕ) : 0 < len j := by unfold len; positivity

theorem len_step (j : ℕ) : len (j+1) = 4 * len j := by
  unfold len
  rw [Nat.mul_add,pow_add]
  ring

def disp (w : ℕ → Z) (t : ℕ) := w t - 2*t

structure Rate (A : Clock) (w d : ℕ → Z) : Prop where
  unit (t : ℕ) : d t * d t = 1
  update (t : ℕ) (ht : 0 < t) ⦃i : ℕ⦄ ⦃e : Bool⦄ (hi : Dir i e (t-A.origin)) :
    d t = (-1 : Z)^(i/2) * (if i%2=0 then sgn (A.bit i ^^ e) else 1) * d (t-1)
  walk (t : ℕ) : disp w (t+1) = disp w t + d t

variable {A : Clock} {w d : ℕ → Z} {k j n m : ℕ}

namespace Rate

theorem copy (h : Rate A w d) (hn : Near (2*j) n A.origin)
    (hm : Near (2*j) m A.origin) {x : Z} (hx : d n = x*d m)
    (r : ℕ) (hr : r < len j) :
    d (n+r) = x*d (m+r) ∧ disp w (n+r) - disp w n = x * (disp w (m+r)-disp w m) := by
  induction r with
  | zero => simp [hx]
  | succ r ih =>
    obtain ⟨hd,hw⟩ := ih (by omega)
    have hdisp : disp w (n+(r+1)) - disp w n =
        x * (disp w (m+(r+1))-disp w m) := by
      rw [←add_assoc, ←add_assoc m, h.walk, h.walk]
      linear_combination hw+hd
    refine ⟨?_,hdisp⟩
    obtain ⟨i,e,hi,hu⟩ := Dir.nat_small (k := 2*j) (by omega : 0 < r+1) hr
    by_cases hlt : i+2 ≤ 2*j
    · rw [h.update _ (by omega) (hu.nat_add (hn.lower hlt)),
          h.update _ (by omega) (hu.nat_add (hm.lower hlt))]
      simp only [Nat.add_succ, Nat.succ_sub_one, hd]
      ring
    · have hodd : i%2=1 := by omega
      have move (t : ℕ) (ht : Near (2*j) t A.origin) :
          d (t+(r+1)) = (-1 : Z)^(i/2)*d (t+r) := by
        have hg : Near (i+1) (↑(t+(r+1)) - A.origin) (2^i) := by
          refine Near.trans ?_ hu.odd
          rw [Nat.cast_add t]
          simpa [Near,add_sub_right_comm] using ht.lower (show i+1 ≤ 2*j by omega)
        have hne : ↑(t+(r+1)) - A.origin ≠ 0 := by
          intro h0
          rw [h0] at hg
          exact (Dir.model i false).strict (by simpa using hg.symm)
        obtain ⟨a,b,ha⟩ := Dir.exists_dir hne
        have hai : a=i := by
          rcases lt_trichotomy a i with h1|h1|h1
          · exact False.elim (ha.strict ((((hg.lower (show i ≤ i+1 by omega)).trans (by
              simpa using (Dir.model i false).close :
                Near i (2^i) 0))).lower (by omega)))
          · exact h1
          · exact False.elim ((Dir.model i false).strict (by
              simpa using hg.symm.trans (ha.close.lower (show i+1 ≤ a by omega))))
        subst a
        rw [h.update _ (by omega) ha]
        simp [hodd]
      rw [move n hn,move m hm,hd]
      ring

theorem neg_sq (j : ℕ) : (-1:Z)^j * (-1:Z)^j = 1 := by
  rw [← mul_pow]
  simp

def EndSign (d : ℕ → Z) (a : Z) (j : ℕ) : Prop :=
  ∀ n : ℕ, Near (2*j) n a → d (n+len j-1) = (-1:Z)^j * d n

theorem subblock {a : Z} (hn : Near (2*(j+1)) n a) (l : ℕ) :
    Near (2*j) (↑(n+l*len j)) a :=
  (hn.lower (show 2*j ≤ 2*(j+1) by omega)).nat_mul l

theorem quarters (h : Rate A w d) (he : EndSign d A.origin j)
    (hn : Near (2*(j+1)) n A.origin) :
    d (n+len j) = sgn (A.bit (2*j)) * d n ∧
    d (n+2*len j) = sgn (A.bit (2*j)) * d n ∧
    d (n+3*len j) = -d n := by
  have hn' : Near (2*j+2) n A.origin := by simpa [mul_add] using hn
  have h₁ := h.update (n+len j) (Nat.add_pos_right _ (len_pos j))
    ((Dir.nat_unit (2*j)).nat_add hn')
  have h₃ := h.update (n+3*len j) (by have := len_pos j; omega)
    ((Dir.nat_three (2*j)).nat_add hn')
  have hg : Near (2*j+2) (↑(n+2*len j)-A.origin) (2^(2*j+1)) := by
    rw [Nat.cast_add, Nat.cast_mul, len, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
      mul_comm (2:Z) (2^(2*j))]
    simpa [Near, add_sub_right_comm] using hn'
  have hnz : ↑(n+2*len j) - A.origin ≠ 0 := by
    intro h0
    rw [h0] at hg
    exact (Dir.model (2*j+1) false).strict (by simpa using hg.symm)
  obtain ⟨a,b,ha⟩ := Dir.exists_dir hnz
  have hai : a=2*j+1 := by
    have hu := (hg.lower (show 2*j+1 ≤ 2*j+2 by omega)).trans
      (by simpa using (Dir.model (2*j+1) false).close : Near (2*j+1) (2^(2*j+1)) 0)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ha.strict (hu.lower (by omega))
    · exact (Dir.model (2*j+1) false).strict (by
        simpa using hg.symm.trans (ha.close.lower (show 2*j+2 ≤ a by omega)))
  subst a
  have h₂ := h.update (n+2*len j) (by have := len_pos j; omega) ha
  have he₁ := he _ (hn.lower (by omega))
  have he₂ := he _ (subblock hn 1)
  have he₃ := he _ (subblock hn 2)
  rw [show n+1*len j+len j=n+2*len j by omega] at he₂
  rw [one_mul] at he₂
  rw [show n+2*len j+len j=n+3*len j by omega] at he₃
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  simp only [show 2*j/2=j by omega, show 2*j%2=0 by omega, show (2*j+1)/2=j by omega,
    show (2*j+1)%2=1 by omega, ↓reduceIte, one_ne_zero, Bool.xor_true, Bool.xor_false,
    mul_one,sgn_not] at h₁ h₂ h₃
  have u₁ : d (n+len j)=sgn (A.bit (2*j))*d n := by
    rw [h₁]; linear_combination sgn (A.bit (2*j))*d n * neg_sq j
  have u₂ : d (n+2*len j)=sgn (A.bit (2*j))*d n := by
    rw [h₂,← mul_assoc,neg_sq,one_mul,u₁]
  refine ⟨u₁,u₂,?_⟩
  rw [h₃,u₂]
  linear_combination -(sgn (A.bit (2*j))^2*d n) * neg_sq j -
    d n * sgn_sq (A.bit (2*j))

theorem ends (h : Rate A w d) (j : ℕ) : EndSign d A.origin j := by
  induction j with
  | zero => intro n _; simp [len]
  | succ j ih =>
    intro n hn
    rw [show n+len (j+1)=n+3*len j+len j by rw [len_step]; omega,
      ih _ (subblock hn 3), (h.quarters ih hn).2.2, pow_succ]
    ring

end Rate
end TruthMines.StrictStability
end

-- Scale
/-! Block displacements and the valuation carried by an endpoint. -/

noncomputable section

namespace TruthMines.StrictStability

variable {A : Clock} {w d : ℕ → Z} {k j n m : ℕ} {a x y : Z}

/-- An odd unit at a prescribed level. -/
def Level (j : ℕ) (x : Z) := Near (j+1) x (2^j)

theorem Level.dir (h : Level j x) : ∃ e, Dir j e x := by
  rcases Near.lift_bit h with h'|h'
  · exact ⟨false, by simpa [Dir] using h'⟩
  · exact ⟨true, Dir.move (by refine ⟨1, ?_⟩; rw [pow_succ]; simp; ring) h'⟩

theorem Level.ne (h : Level j x) : x ≠ 0 := by
  obtain ⟨e,g⟩ := h.dir
  exact g.ne

theorem Level.sign (j : ℕ) (e : Bool) : Level j (2^j*sgn e) := (Dir.model j e).odd

theorem Level.move (h : Level j x) (g : Near (j+1) y x) : Level j y :=
  g.trans h

theorem Near.minus {a b : Z} (h : Near k a b) : Near k (a-b) 0 :=
  Near.zero.mpr h

theorem level_cast_mul (k : ℕ) : Near (k+1) ((2:Z)*↑(len k)) 0 := by
  rw [len]
  push_cast
  rw [←pow_succ']
  exact Near.zero.mpr (pow_dvd_pow _ (by omega))

namespace Rate

theorem sum (h : Rate A w d) (j : ℕ) :
    ∃ e : Bool, ∀ n : ℕ, Near (2*j) n A.origin →
      disp w (n+len j) - disp w n = 2^j * sgn e * d n := by
  induction j with
  | zero =>
    exact ⟨false,fun n _ => by simp [len,h.walk]⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e ^^ A.bit (2*j),fun n hn => ?_⟩
    obtain ⟨u₁,u₂,u₃⟩ := h.quarters (h.ends j) hn
    have h₀ := he n (hn.lower (by omega))
    have h₁ := he _ (subblock hn 1)
    have h₂ := he _ (subblock hn 2)
    have h₃ := he _ (subblock hn 3)
    rw [one_mul,u₁,show n+len j+len j=n+2*len j by omega] at h₁
    rw [u₂, show n+2*len j+len j=n+3*len j by omega] at h₂
    rw [u₃, show n+3*len j+len j=n+len (j+1) by rw [len_step]; omega] at h₃
    rw [sgn_xor,pow_succ]
    linear_combination h₀+h₁+h₂+h₃

theorem value_sign (h : Rate A w d) (n : ℕ) : ∃ e, d n = sgn e := by
  have hh : (d n - 1)*(d n + 1) = 0 := by linear_combination h.unit n
  rcases mul_eq_zero.mp hh with g|g
  · exact ⟨false, sub_eq_zero.mp g⟩
  · exact ⟨true, eq_neg_of_add_eq_zero_left g⟩

theorem block (h : Rate A w d) (hn : Near (2*k) n A.origin) :
    Level k (w (n+len k) - w n) := by
  obtain ⟨e,he⟩ := h.sum k
  obtain ⟨b,hb⟩ := h.value_sign n
  refine (Level.sign k (e ^^ b)).move ?_
  have hd := he n hn
  rw [hb] at hd
  rw [sgn_xor,←mul_assoc,←hd]
  unfold disp Near
  rw [Nat.cast_add,show w (n+len k)-w n -
      (w (n+len k)-2*(n+↑(len k))-(w n - 2*n)) = 2*↑(len k) by ring]
  exact Near.zero.mp (level_cast_mul k)

theorem multiple (h : Rate A w d) (hn : Near (2*k) n A.origin) (r : ℕ) :
    Near (k+1) (w (n+r*len k) - w n) (r * (2:Z)^k) := by
  induction r with
  | zero => simp [Near]
  | succ r ih =>
    have hh := h.block (hn.nat_mul r)
    have hs := Near.add ih hh
    rw [Nat.succ_mul,←add_assoc, Nat.cast_succ,add_mul,one_mul]
    convert hs using 1
    unfold len
    abel

theorem coarse (h : Rate A w d) (hn : Near (2*k) n A.origin)
    (hm : Near (2*k) m A.origin) : Near k (w m) (w n) := by
  have ordered (i l : ℕ) (hi : Near (2*k) i A.origin) (hl : Near (2*k) l A.origin)
      (hle : i ≤ l) : Near k (w l) (w i) := by
    have hh := (Near.of_nat.mp (hl.trans hi.symm))
    obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hle).mp hh.symm
    rw [mul_comm] at hr
    rw [show l=i+r*len k by unfold len; omega]
    have hc := (h.multiple hi r).lower (show k ≤ k+1 by omega)
    exact Near.zero.mp (hc.trans (Near.zero.mpr (dvd_mul_left _ _)))
  rcases le_total n m with g|g
  · exact ordered n m hn hm g
  · exact (ordered m n hm hn g).symm

/-- An even valuation is halved if the two origins are aligned. -/
theorem half (h : Rate A w d) (o : Z)
    (sync : ∀ (k n : ℕ), Near (2*k) n A.origin → Near k (w n) o)
    (ht : Level (2*k) (n - A.origin)) : Level k (w n - o) := by
  obtain ⟨e,he⟩ := ht.dir
  have hn : Near (2*k) n A.origin := Near.zero.mp he.close
  let r : ℕ := if e then 1 else 3
  have hm : Near (2*(k+1)) (↑(n+r*len k)) A.origin := by
    obtain ⟨u,hu⟩ := he.form
    rw [Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_mul, len, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨if e then u else u+1,?_⟩
    cases e <;> norm_num [r] at hu ⊢ <;> linear_combination hu
  have hh := (sync (k+1) _ hm).sub (h.multiple hn r)
  apply Level.move (x := -(r:Z) * 2^k)
  · unfold Level Near
    cases e
    · exact ⟨-2,by norm_num [r]; ring⟩
    · exact ⟨-1,by norm_num [r]; ring⟩
  · unfold Near at hh ⊢
    convert hh using 1
    ring

end Rate
end TruthMines.StrictStability
end

-- Faces
/-! A finite alphabet for comparing two tapes indexed by valuations.
One extra sign channel per possible letter records the tape, without
fixing an orientation at any level. -/

noncomputable section

namespace TruthMines.StrictStability

/-- A reading on one side of the comparison. The auxiliary readings use
the four slopes 1, 2, 4 and 8. -/
structure Face (L : Type) where
  sign : Bool
  label : L
  mix : Fin 4 → Option L → Bool

abbrev Lane (L : Type) := Option (Fin 4) × Option L

def slope (r : Option (Fin 4)) : ℕ := r.elim 0 (fun j => 2^j.val)

variable {L : Type} [DecidableEq L]

def selectorBit (l : L) (z : Option L) : Bool := decide (some l = z)

def Face.mask (x : Face L) (z : Option L) := x.sign ^^ selectorBit x.label z

def Face.out (x : Face L) (k : Lane L) :=
  k.1.elim (x.mask k.2) (fun r => x.mix r k.2)

def Face.guard (x y : Face L) : Prop :=
  ∀ r z, x.mix r z = x.mask z ∨ y.mix 3 none = y.sign

def Face.changed (x : Face L) (r : Fin 4) : Prop := x.mix r none ≠ x.sign

def levelTest (x y : Face L) (r s : Fin 4) : Prop := x.changed r ∧ y.changed s

def Feed (u v : ℕ → Z) (x : ℕ → Face L) :=
  ∀ k : Lane L, ∃ A : Clock,
    Reads A (fun t => u t + (slope k.1 : Z)*v t) (fun t => (x t).out k)

variable {u v : ℕ → Z} {x y : ℕ → Face L}
  {A B : Clock} {j i t : ℕ} {e f : Bool}

theorem Feed.plain (h : Feed u v x) (z : Option L) :
    ∃ P : Clock, Reads P u (fun t => (x t).mask z) := by
  simpa [Face.out,slope] using h (none,z)

theorem Feed.raw (h : Feed u v x) :
    ∃ P : Clock, Reads P u (fun t => (x t).sign) := by
  simpa [Face.mask,selectorBit] using h.plain none

theorem Feed.mixed (h : Feed u v x) (r : Fin 4) (z : Option L) :
    ∃ P : Clock, Reads P (fun t => u t + 2^r.val*v t) (fun t => (x t).mix r z) := by
  simpa [Face.out,slope] using h (some r,z)

/-- Conclusions about the unmixed readings do not require any assumptions
on the origin of a guessed channel. -/
theorem mask_sync (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (test : ∀ t, 0 < t → (x t).guard (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign))
    (z : Option L) :
    ∃ P : Clock, P.origin=A.origin ∧ Reads P u (fun t => (x t).mask z) := by
  obtain ⟨P,hp⟩ := hx.plain z
  obtain ⟨D,hd⟩ := hy.mixed 3 none
  obtain ⟨C,hc⟩ := hx.mixed 0 z
  obtain ⟨E,he⟩ := hx.mixed 0 none
  have h₁ := probe (s := (2:Z)^(0 : Fin 4).val) (by norm_num) g.symm hb hp hd hc
    (fun t ht => (test t ht 0 z).symm)
  have h₂ := probe (s := (2:Z)^(0 : Fin 4).val) (by norm_num) g.symm hb ha hd he
    (fun t ht => by simpa [Face.mask,selectorBit] using (test t ht 0 none).symm)
  have ho := congrArg Clock.origin (h₁.symm.trans h₂)
  simp only [translate, add_right_inj] at ho
  exact ⟨P,mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:Z)≠0)) ho,hp⟩

theorem mix_sync (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (test : ∀ t, 0 < t → (x t).guard (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign))
    (r : Fin 4) :
    Reads (translate A (2^r.val * B.origin)) (fun t => u t + 2^r.val*v t)
      (fun t => (x t).mix r none) := by
  obtain ⟨D,hd⟩ := hy.mixed 3 none
  obtain ⟨C,hc⟩ := hx.mixed r none
  have he := probe (s := (2:Z)^(3 : Fin 4).val)
    (pow_ne_zero _ (by norm_num)) g ha hb hc hd
    (fun t ht => by simpa [Face.mask,selectorBit] using test t ht r none)
  rwa [←he]

/-- Tape contents, with an auxiliary reference orientation. -/
structure Tape (A : Clock) (u : ℕ → Z) (x : ℕ → Face L) (a : ℕ → L) : Prop where
  raw : Reads A u (fun t => (x t).sign)
  atLevel ⦃t j : ℕ⦄ (ht : 0 < t) (hj : Level j (u t-A.origin)) : (x t).label = a j

theorem Grid.levels (g : Grid u v) (A B : Clock) (i j : ℕ) :
    ∃ t, 0 < t ∧ Level i (u t-A.origin) ∧ Level j (v t-B.origin) := by
  obtain ⟨t,ht,hu,hv⟩ := g (i+j+1) (A.origin+2^i) (B.origin+2^j)
  refine ⟨t,ht,?_,?_⟩
  · simpa [Level,Near, sub_add_eq_sub_sub] using hu.lower (show i+1 ≤ i+j+1 by omega)
  · simpa [Level,Near, sub_add_eq_sub_sub] using hv.lower (show j+1 ≤ i+j+1 by omega)

theorem get_tape (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (guard : ∀ t, 0 < t → (x t).guard (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign)) :
    ∃ a : ℕ → L, Tape A u x a := by
  choose t ht hu hv using fun i => g.levels A B i 0
  refine ⟨fun i => (x (t i)).label,ha,?_⟩
  intro m i hm hi
  let z := some (x (t i)).label
  obtain ⟨P,hp,h⟩ := mask_sync g hx hy guard ha hb z
  have he (n : ℕ) (hn : 0 < n) (hl : Level i (u n-A.origin)) :
      selectorBit (x n).label z = (A.bit i ^^ P.bit i) := by
    obtain ⟨e,he⟩ := hl.dir
    have hh := h n hn (j := i) (e := e) (by rw [hp]; exact he)
    unfold Face.mask at hh
    change ((x n).sign ^^ selectorBit (x n).label z) = _ at hh
    rw [show (x n).sign = _ from ha n hn he] at hh
    revert hh
    generalize selectorBit (x n).label z = b
    cases b <;> cases e <;> cases A.bit i <;> cases P.bit i <;> decide
  have h' := (he m hm hi).trans (he (t i) (ht i) (hu i)).symm
  simpa [selectorBit,z] using h'

/-- The synchronized shift readings at nonexceptional coordinates. -/
def Link (A B : Clock) (u v : ℕ → Z) (x : ℕ → Face L) : Prop :=
  ∀ r : Fin 4, Reads (translate A (2^r.val*B.origin)) (fun t => u t + 2^r.val*v t)
    (fun t => (x t).mix r none)

omit [DecidableEq L]

theorem Link.atOffset (h : Link A B u v x) (r : Fin 4) (ht : 0 < t)
    (hd : Dir j e ((u t-A.origin)+2^r.val*(v t-B.origin))) :
    (x t).mix r none = (A.bit j ^^ e) := by
  apply h r t ht (j := j) (e := e)
  unfold translate
  convert hd using 1
  ring

theorem Link.flip (h : Link A B u v x) (ha : Reads A u (fun t => (x t).sign))
    (ht : 0 < t) (hu : Level i (u t-A.origin)) (hv : Level j (v t-B.origin))
    (r : Fin 4) (hij : i+1 = j+r.val) : (x t).changed r := by
  obtain ⟨e,he⟩ := hu.dir
  obtain ⟨f,hf⟩ := hv.dir
  unfold Face.changed
  rw [h.atOffset r ht (he.flip hf _ hij),show (x t).sign = _ from ha t ht he]
  cases e <;> cases A.bit i <;> decide

theorem Link.same (h : Link A B u v x) (ha : Reads A u (fun t => (x t).sign))
    (ht : 0 < t) (hu : Level i (u t-A.origin)) (hv : Level j (v t-B.origin))
    (r : Fin 4) (hij : i+2 ≤ j+r.val) : (x t).mix r none = (x t).sign := by
  obtain ⟨e,he⟩ := hu.dir
  obtain ⟨f,hf⟩ := hv.dir
  rw [h.atOffset r ht (he.steady hf _ hij),show (x t).sign = _ from ha t ht he]

theorem test_iff (hx : Link A B u v x) (hy : Link B A v u y)
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign))
    (ht : 0 < t) (hu : Level i (u t-A.origin)) (hv : Level j (v t-B.origin))
    (r s : Fin 4) (hrs : r.val+s.val=2) :
    levelTest (x t) (y t) r s ↔ i+1=j+r.val := by
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact h₁ (hx.same ha ht hu hv r (by omega))
    · exact h₂ (hy.same hb ht hv hu s (by omega))
  · exact fun h => ⟨hx.flip ha ht hu hv r h,hy.flip hb ht hv hu s (by omega)⟩

end TruthMines.StrictStability
end

-- Canonical
/-! Completeness of the finite comparison rules. The initial phases for
a witness path can all be zero. -/

noncomputable section

namespace TruthMines.StrictStability

open scoped Classical

def digit (x : Z) := decide (Dir x.valuation true x)

theorem Dir.digit_eq {j : ℕ} {e : Bool} {x : Z} (h : Dir j e x) : digit x = e := by
  unfold digit
  rw [h.level]
  cases e
  · have hn : ¬ Dir j true x := fun ht => by have := (ht.unique h).2; contradiction
    simp [hn]
  · simp [h]

theorem has_level {x : Z} (h : x ≠ 0) : Level x.valuation x := by
  obtain ⟨j,e,hj⟩ := Dir.exists_dir h
  rw [hj.level]
  exact hj.odd

theorem Level.val_eq {x : Z} {j : ℕ} (h : Level j x) : x.valuation=j := by
  obtain ⟨e,he⟩ := h.dir
  exact he.level

def base : Clock := ⟨0,fun _ => false⟩

theorem base_at (x : Z) : base.At x (digit x) := by
  intro j e h
  simp [base] at h ⊢
  exact h.digit_eq

variable {L : Type} [DecidableEq L]

def readLabel (a : ℕ → L) (x : Z) (z : Option L) :=
  digit x ^^ selectorBit (a x.valuation) z

def canonical (a : ℕ → L) (u v : ℕ → Z) (t : ℕ) : Face L where
  sign := digit (u t)
  label := a (u t).valuation
  mix r z := readLabel a (u t+2^r.val*v t) z

variable (a b : ℕ → L) (u v : ℕ → Z)

theorem canonical_feed : Feed u v (canonical a u v) := by
  rintro ⟨s,z⟩
  refine ⟨⟨0,fun i => selectorBit (a i) z⟩, ?_⟩
  intro t ht j e h
  have hh : Dir j e (u t + ↑(slope s)*v t) := by simpa using h
  change (canonical a u v t).out (s,z) = (selectorBit (a j) z ^^ e)
  have he : (canonical a u v t).out (s,z) =
      readLabel a (u t + ↑(slope s)*v t) z := by
    cases s <;> simp [Face.out,Face.mask,canonical,readLabel,slope]
  rw [he,readLabel,hh.digit_eq,hh.level,Bool.xor_comm]

theorem canonical_raw :
    Reads base u (fun t => (canonical a u v t).sign) :=
  fun _ _ => base_at _

theorem canonical_link : Link base base u v (canonical a u v) := by
  intro r t ht
  simpa [canonical,readLabel,selectorBit,translate,base] using base_at (u t + 2^r.val*v t)

theorem readLabel_steady {i j : ℕ} {x y : Z} (hx : Level i x) (hy : Level j y)
    (r : Fin 4) (h : i+2 ≤ j+r.val) (z : Option L) :
    readLabel a (x+2^r.val*y) z = readLabel a x z := by
  obtain ⟨e,he⟩ := hx.dir
  obtain ⟨f,hf⟩ := hy.dir
  have hg := he.steady hf _ h
  simp only [readLabel,hg.digit_eq,hg.level,he.level,he.digit_eq]

theorem canonical_guard (t : ℕ) (hu : u t ≠ 0) (hv : v t ≠ 0) :
    (canonical a u v t).guard (canonical b v u t) := by
  intro r z
  by_cases h : (u t).valuation+2 ≤ (v t).valuation+r.val
  · exact Or.inl (readLabel_steady a (has_level hu) (has_level hv) r h z)
  · right
    have hh := readLabel_steady b (has_level hv) (has_level hu) (3 : Fin 4) (by omega) none
    simpa [canonical,readLabel,selectorBit] using hh

theorem canonical_test (t : ℕ) (ht : 0 < t) (hu : u t ≠ 0) (hv : v t ≠ 0)
    (r s : Fin 4) (h : r.val+s.val=2) :
    levelTest (canonical a u v t) (canonical b v u t) r s ↔
      (u t).valuation+1 = (v t).valuation+r.val := by
  exact test_iff (canonical_link a u v) (canonical_link b v u) (canonical_raw a u v)
    (canonical_raw b v u) ht (by simpa [base] using has_level hu)
    (by simpa [base] using has_level hv) r s h

end TruthMines.StrictStability
end

-- Cover
/-! Lifting the residues of the variable-speed coordinate, one binary
digit at a time. Normalization by the endpoint sign makes the low digits
independent of which aligned block is used. -/

noncomputable section

namespace TruthMines.StrictStability

variable {A : Clock} {w d : ℕ → Z} {k j n m : ℕ}

namespace Rate

def normOffset (w d : ℕ → Z) (n r : ℕ) :=
  2*(r:Z) + (disp w (n+r) - disp w n) * d (n+r)

theorem agree (h : Rate A w d) (hn : Near (2*k) n A.origin)
    (hm : Near (2*k) m A.origin) (r : ℕ) (hr : r < len k) :
    normOffset w d n r = normOffset w d m r := by
  let c := d n*d m
  have hc : d n = c*d m := by simp [c,mul_assoc,h.unit]
  have hc' : c*c=1 := by rw [show c*c=(d n*d n)*(d m*d m) by unfold c; ring,h.unit,h.unit,one_mul]
  obtain ⟨hx,hy⟩ := h.copy hn hm hc r hr
  unfold normOffset
  rw [hx,hy]
  linear_combination ((disp w (m+r)-disp w m)*d (m+r))*hc'

theorem add_digit (h : Rate A w d) (hn : Near (2*k) n A.origin)
    (r : ℕ) (hr : r < len k) :
    Level k (normOffset w d n (len k+r) - normOffset w d n r) := by
  have hm : Near (2*k) (↑(n+len k)) A.origin := hn.nat_add
  rw [h.agree hn hm r hr]
  obtain ⟨e,he⟩ := h.sum k
  obtain ⟨f,hf⟩ := h.value_sign n
  obtain ⟨b,hb⟩ := h.value_sign (n+len k+r)
  apply (Level.sign k ((e ^^ f) ^^ b)).move
  unfold normOffset
  rw [←add_assoc n, Nat.cast_add,sgn_xor,sgn_xor,←hf,←hb]
  unfold Near
  convert Near.zero.mp (level_cast_mul k) using 1
  linear_combination d (n+len k+r) * he n hn

theorem norm_surj (h : Rate A w d) (k n : ℕ) (hn : Near (2*k) n A.origin) (x : Z) :
    ∃ r : ℕ, r < len k ∧ Near k (normOffset w d n r) x := by
  induction k with
  | zero => exact ⟨0,len_pos _,by simp [Near]⟩
  | succ k ih =>
    have hn' := hn.lower (show 2*k ≤ 2*(k+1) by omega)
    obtain ⟨r, hr, hu⟩ := ih hn'
    rw [len_step]
    rcases Near.lift_bit hu.symm with h'|h'
    · exact ⟨r,by omega,h'.symm⟩
    · refine ⟨len k+r,by omega,Near.trans ?_ h'.symm⟩
      have hh := h.add_digit hn' r hr
      unfold Level Near at hh
      unfold Near
      convert hh using 1
      ring

theorem extract (h : Rate A w d) (hn : Near (2*(k+1)) n A.origin) (x : Z) :
    ∃ r : ℕ, r < len (k+1) ∧ Near k (w (n+r)) x := by
  have ha := hn.lower (show 2*k ≤ 2*(k+1) by omega)
  obtain ⟨r,hr,hx⟩ := h.norm_surj k n ha (x-w n)
  have pick : ∃ t : ℕ, (t=0 ∨ t=3) ∧ d (n+t*len k+r) = 1 := by
    obtain ⟨e,he⟩ := h.value_sign (n+r)
    cases e
    · exact ⟨0,Or.inl rfl,by simpa using he⟩
    · have hq := (h.quarters (h.ends k) hn).2.2
      have he' := (h.copy (subblock hn 3) ha (x := -1) (by simpa using hq) r hr).1
      exact ⟨3,Or.inr rfl, by simpa [he] using he'⟩
  obtain ⟨t,ht,he⟩ := pick
  let m := n+t*len k
  have hm : Near (2*k) m A.origin := subblock hn t
  rw [h.agree ha hm r hr] at hx
  have hw : w (m+r) = w m + normOffset w d m r := by
    unfold normOffset disp
    rw [show d (m+r)=1 from he, Nat.cast_add]
    ring
  refine ⟨t*len k+r,?_,?_⟩
  · rw [len_step]
    rcases ht with rfl|rfl <;> omega
  · rw [←add_assoc, hw]
    simpa using (h.coarse ha hm).add hx

theorem blocks (h : Rate A w d) : Blocks A w where
  cover k j n hj hn x := by
    obtain ⟨r,hr,hu⟩ := h.extract (k := k) (n := n) (hn.lower (by omega)) x
    exact ⟨r,hr.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)),hu⟩
  repeatDigit k j m hj hm r hr := by
    have hm' : Near (2*(j+1)) m A.origin := by simpa [mul_add] using hm
    obtain ⟨h₁,h₂,_⟩ := h.quarters (h.ends j) hm'
    let a := m+len j
    let b := a+len j
    have ha : Near (2*j) a A.origin := (hm.lower (show 2*j ≤ 2*j+2 by omega)).nat_add
    have hb : Near (2*j) b A.origin := ha.nat_add
    have hba : d b = 1*d a := by
      rw [one_mul,show b=m+2*len j by unfold b a; omega]
      exact h₂.trans h₁.symm
    have hw := (h.copy hb ha hba r hr).2
    have hu : w (b+r)-w (a+r)=w b-w a := by
      unfold disp at hw
      simp only [Nat.cast_add] at hw
      linear_combination hw
    change Near k (w (b+r)) (w (a+r))
    unfold Near
    rw [hu]
    exact (h.coarse ha hb).lower hj

end Rate
end TruthMines.StrictStability
end

-- Tapes
/-! Local constraints on a stream indexed by the nonnegative integers. -/

noncomputable section

namespace TruthMines.StrictStability

/-- Only the length of the initial marked segment is an input. -/
structure Rules (L : Type) where
  start : L → Prop
  marked : L → Bool
  next : L → L → Prop
  twice : L → L → Prop

variable {L : Type}

structure Rules.Run (R : Rules L) (M : ℕ) (f : ℕ → L) : Prop where
  start : R.start (f 0)
  marked (i : ℕ) : R.marked (f i) = decide (i < M)
  next (i : ℕ) : R.next (f i) (f (i+1))
  twice (i : ℕ) : R.twice (f i) (f (2*i))

abbrev Lab (L : Type) := Fin 4 × L

def color (i : ℕ) : Fin 4 := ⟨i%4,by omega⟩

def decorate (f : ℕ → L) (i : ℕ) : Lab L := (color i,f i)

/-- The graph checks successor at adjacent valuations and equality at equal
valuations. Both requirements are tests on a single pair of readings. -/
def Rules.adj (R : Rules L) (a b : Lab L) : Prop :=
  b.1 = color (a.1.val+1) ∧ (R.marked b.2 = true → R.marked a.2 = true) ∧
  R.next a.2 b.2

variable [DecidableEq L]

def PairCheck (R : Rules L) (x y : Face (Lab L)) : Prop :=
  x.guard y ∧ y.guard x ∧
  (levelTest x y 1 1 → x.label = y.label) ∧
  (levelTest x y 2 0 → R.adj y.label x.label)

variable {u v w : ℕ → Z} {x y : ℕ → Face (Lab L)} {A B : Clock} {R : Rules L}

theorem pair_sound (g : Grid u v) (hx : Feed u v x) (hy : Feed v u y)
    (check : ∀ t, 0 < t → PairCheck R (x t) (y t))
    (ha : Reads A u (fun t => (x t).sign)) (hb : Reads B v (fun t => (y t).sign)) :
    ∃ a : ℕ → Lab L, Tape A u x a ∧ Tape B v y a ∧ ∀ i, R.adj (a i) (a (i+1)) := by
  have h₁ := fun t ht => (check t ht).1
  have h₂ := fun t ht => (check t ht).2.1
  obtain ⟨a,hta⟩ := get_tape g hx hy h₁ ha hb
  obtain ⟨b,htb⟩ := get_tape g.symm hy hx h₂ hb ha
  have l₁ : Link A B u v x := mix_sync g hx hy h₁ ha hb
  have l₂ : Link B A v u y := mix_sync g.symm hy hx h₂ hb ha
  have hab : a=b := by
    funext j
    obtain ⟨t,ht,hu,hv⟩ := g.levels A B j j
    have hh := (test_iff l₁ l₂ ha hb ht hu hv 1 1 (by decide)).mpr rfl
    exact (hta.atLevel ht hu).symm.trans (((check t ht).2.2.1 hh).trans (htb.atLevel ht hv))
  subst b
  refine ⟨a,hta,htb,fun i => ?_⟩
  obtain ⟨t,ht,hu,hv⟩ := g.levels A B (i+1) i
  have hh := (test_iff l₁ l₂ ha hb ht hu hv 2 0 (by decide)).mpr rfl
  rw [← hta.atLevel ht hu,← htb.atLevel ht hv]
  exact (check t ht).2.2.2 hh

theorem pair_complete {M : ℕ} {f : ℕ → L} (h : R.Run M f) (t : ℕ)
    (ht : 0 < t) (hu : u t ≠ 0) (hv : v t ≠ 0) :
    PairCheck R (canonical (decorate f) u v t) (canonical (decorate f) v u t) := by
  let a := decorate f
  refine ⟨canonical_guard _ _ _ _ _ hu hv, canonical_guard _ _ _ _ _ hv hu, ?_, ?_⟩
  · intro he
    have hh := (canonical_test a a u v t ht hu hv 1 1 (by decide)).mp he
    have hl : (u t).valuation = (v t).valuation := by omega
    exact congrArg a hl
  · intro he
    have hh := (canonical_test a a u v t ht hu hv 2 0 (by decide)).mp he
    change R.adj (decorate f (v t).valuation) (decorate f (u t).valuation)
    rw [show (u t).valuation=(v t).valuation+1 by omega]
    refine ⟨Fin.ext (by simp only [decorate,color]; omega),?_,h.next _⟩
    simp only [decorate,h.marked,decide_eq_true_eq]
    omega

omit [DecidableEq L] in
theorem Tape.unique {a b : ℕ → L} {x y : ℕ → Face L}
    (g : Grid u v) (h : Tape B v x a) (h' : Tape B v y b)
    (hh : ∀ t, 0 < t → (x t).label = (y t).label) : a=b := by
  funext j
  obtain ⟨t,ht,_,hv⟩ := g.levels base B 0 j
  exact (h.atLevel ht hv).symm.trans ((hh _ ht).trans (h'.atLevel ht hv))

omit [DecidableEq L] in
theorem Rules.prefix_mono {a : ℕ → Lab L} (h : ∀ i, R.adj (a i) (a (i+1))) {i j : ℕ}
    (hij : i ≤ j) (hj : R.marked (a j).2 = true) : R.marked (a i).2 = true := by
  induction hij with
  | refl => exact hj
  | step hle ih => exact ih ((h _).2.1 hj)

/-- The phase of the finite counter is forced modulo the full period.
If the clock's origin missed its zero class, the mark would reappear
after having disappeared. -/
def Pin (R : Rules L) (l : Lab L) (zero odd : Prop) : Prop :=
  (R.marked l.2 = true ↔ ¬zero) ∧ (odd → l.1 = 0 ∧ R.start l.2)

omit [DecidableEq L] in
theorem pin_sound (M : ℕ) (hm : 0 < M) (a : ℕ → Lab L) (z : Z)
    (ht : Tape A (fun n => n) x a) (h : ∀ i, R.adj (a i) (a (i+1)))
    (hp : ∀ t : ℕ, 0 < t → Pin R (x t).label (Near M t z) (¬Near 1 t z)) :
    R.start (a 0).2 ∧ (∀ i, R.marked (a i).2 = decide (i<M)) ∧ ∀ i, (a i).1 = color i := by
  have halign : Near M A.origin z := by
    by_contra hn
    obtain ⟨t,ht',hg⟩ := Near.exists_nat M z
    have hne : (t:Z)-A.origin ≠ 0 := by
      intro h₁
      exact hn (sub_eq_zero.mp h₁ ▸ hg)
    obtain ⟨i,e,hi⟩ := Dir.exists_dir hne
    have hl : i<M := by
      by_contra! hle
      exact hn (((show Near i t A.origin from Near.zero.mp hi.close).lower hle).symm.trans hg)
    have hno : R.marked (a i).2 ≠ true := by
      rw [←ht.atLevel ht' hi.odd]
      exact fun he => (hp t ht').1.mp he hg
    obtain ⟨r,hr,hu⟩ := Near.exists_nat (M+1) (A.origin+2^M)
    have hr' : Level M (r-A.origin) := by
      simpa [Near,Level,sub_add_eq_sub_sub] using hu
    have hx : ¬Near M r z := by
      intro h₁
      obtain ⟨_,hg⟩ := hr'.dir
      exact hn ((show Near M r A.origin from Near.zero.mp hg.close).symm.trans h₁)
    exact hno (Rules.prefix_mono h hl.le
      (by rw [←ht.atLevel hr hr']; exact (hp r hr).1.mpr hx))
  have pos (i : ℕ) : ∃ t : ℕ, 0 < t ∧ Level i (t-A.origin) := by
    obtain ⟨t,h₁,h₂⟩ := Near.exists_nat (i+1) (A.origin+2^i)
    exact ⟨t,h₁,by simpa [Near,Level,sub_add_eq_sub_sub] using h₂⟩
  obtain ⟨t,h₁,h₂⟩ := pos 0
  have hn : ¬Near 1 t z := by
    intro hg
    obtain ⟨_,hh⟩ := h₂.dir
    exact hh.strict (hg.trans (halign.symm.lower hm)).minus
  have hroot := (hp t h₁).2 hn
  rw [ht.atLevel h₁ h₂] at hroot
  refine ⟨hroot.2,fun i => ?_,fun i => ?_⟩
  · obtain ⟨r,hr,hi⟩ := pos i
    obtain ⟨e,he⟩ := hi.dir
    rw [←ht.atLevel hr hi]
    by_cases hlt : i<M
    · simp only [hlt, decide_true]
      exact (hp r hr).1.mpr fun hh => he.strict
        (((hh.trans halign.symm).lower hlt).minus)
    · have hnear := (show Near i r A.origin from Near.zero.mp he.close).lower (not_lt.mp hlt)
      have hno : R.marked (x r).label.2 ≠ true :=
        fun he => (hp r hr).1.mp he (hnear.trans halign)
      simpa [hlt] using hno
  · induction i with
    | zero => exact hroot.1
    | succ i ih =>
      rw [(h i).1,ih]
      exact Fin.ext (by simp only [color]; omega)

end TruthMines.StrictStability
end

-- Halving
/-! Synchronizing the origin after a change of speed. Alternation on one
coordinate detects any failure of alignment, however deep the failure. -/

noncomputable section

namespace TruthMines.StrictStability

variable {L : Type}

def halfCheck (R : Rules L) (x y : Lab L) : Prop :=
  x.1.val%2=0 → y.1.val%2=x.1.val/2 ∧ R.twice y.2 x.2

variable {A C : Clock} {w d : ℕ → Z} {x y : ℕ → Face (Lab L)} {R : Rules L}
  {a : ℕ → Lab L}

theorem even_exists (A : Clock) (i : ℕ) : ∃ t : ℕ, 0 < t ∧ Level (2*i) (t-A.origin) := by
  obtain ⟨t,ht,hu⟩ := Near.exists_nat (2*i+1) (A.origin+2^(2*i))
  exact ⟨t,ht,by simpa [Near,Level,sub_add_eq_sub_sub] using hu⟩

theorem align (h : Rate A w d) (hx : Tape A (fun n => n) x a) (hy : Tape C w y a)
    (hc : ∀ i, (a i).1 = color i)
    (ht : ∀ t, 0 < t → halfCheck R (x t).label (y t).label)
    (k n : ℕ) (hn : Near (2*k) n A.origin) : Near k (w n) C.origin := by
  by_contra hb
  have hw : w n-C.origin ≠ 0 := fun hg =>
    hb (by rw [sub_eq_zero.mp hg]; exact Near.refl _ _)
  obtain ⟨j,e,hj⟩ := Dir.exists_dir hw
  have hjk : j < k := by
    by_contra! hle
    exact hb (Near.zero.mp (hj.close.lower hle))
  have force (i : ℕ) (hi : k ≤ i) : j%2 = i%2 := by
    obtain ⟨t,ht',hu⟩ := even_exists A i
    obtain ⟨_,hg⟩ := hu.dir
    have hu' : Near (2*k) t A.origin := Near.zero.mp (hg.close.lower (by omega))
    have hnear := h.coarse hn hu'
    have hv : Level j (w t-C.origin) :=
      Level.move hj.odd ((hnear.lower (show j+1 ≤ k by omega)).sub_right _)
    have hcheck := ht t ht'
    rw [hx.atLevel ht' hu,hy.atLevel ht' hv] at hcheck
    simp only [halfCheck,hc,color] at hcheck
    have hu'' := (hcheck (by omega)).1
    omega
  have h₁ := force k le_rfl
  have h₂ := force (k+1) (by omega)
  omega

theorem halve (h : Rate A w d) (hx : Tape A (fun n => n) x a) (hy : Tape C w y a)
    (hc : ∀ i, (a i).1 = color i)
    (ht : ∀ t, 0 < t → halfCheck R (x t).label (y t).label) :
    ∀ i, R.twice (a i).2 (a (2*i)).2 := by
  intro i
  obtain ⟨t,ht',hu⟩ := even_exists A i
  have hv := h.half C.origin (align h hx hy hc ht) hu
  have hcheck := ht t ht'
  rw [hx.atLevel ht' hu,hy.atLevel ht' hv] at hcheck
  exact (hcheck (by rw [hc]; simp only [color]; omega)).2

theorem zero_sync (h : Rate base w d) (hw : w 0 = 0)
    (k n : ℕ) (hn : Near (2*k) n base.origin) : Near k (w n) base.origin := by
  simpa [base,hw] using h.coarse (n := 0) (by simp [Near,base]) hn

theorem half_complete {f : ℕ → L} {M : ℕ} (hr : R.Run M f)
    (h : Rate base w d) (hw : w 0=0) (t : ℕ) (ht : 0 < t) :
    halfCheck R (decorate f (t : Z).valuation) (decorate f (w t).valuation) := by
  intro he
  simp only [decorate,color] at he
  obtain ⟨i,hi⟩ : ∃ i, (t:Z).valuation=2*i := ⟨(t:Z).valuation/2, by omega⟩
  have hl : Level (2*i) (t-base.origin) := by
    simpa [base,hi] using has_level (x := t) (by exact_mod_cast ht.ne')
  have hw' : (w t).valuation = i := by
    simpa [base] using (h.half base.origin (zero_sync h hw) hl).val_eq
  rw [hi,hw']
  exact ⟨by simp only [decorate,color]; omega,hr.twice _⟩

end TruthMines.StrictStability
end

-- Controller
/-! A bounded-speed controller. Each edge reads a positive, bounded number
of symbols on each wire and only inspects the last symbol. The graph, wire
speeds and tests are independent of the input length M. The two external
flags come from a counter of period 2^M. -/

noncomputable section

namespace TruthMines.StrictStability

def time (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => time s t + s (t+1)

def coord (s : ℕ → ℕ) (t : ℕ) : Z := time s t

theorem coord_succ (s : ℕ → ℕ) (t : ℕ) : coord s (t+1) = coord s t + s (t+1) := by
  simp [coord,time]

theorem coord_zero (s : ℕ → ℕ) : coord s 0 = 0 := by simp [coord,time]

theorem coord_linear (s r : ℕ → ℕ) (m t : ℕ) :
    coord (fun i => s i + m * r i) t = coord s t + m*coord r t := by
  induction t with
  | zero => simp [coord_zero]
  | succ t ih => rw [coord_succ, ih,coord_succ s,coord_succ r]; push_cast; ring

theorem coord_one : coord (fun _ => 1) = fun t : ℕ => (t:Z) := by
  funext t
  induction t with
  | zero => simp [coord_zero]
  | succ t ih => rw [coord_succ,ih]; simp

theorem coord_nonzero (s : ℕ → ℕ) (hs : ∀ t, 0 < s t) (t : ℕ) (ht : 0 < t) :
    coord s t ≠ 0 := by
  obtain _|t := t
  · omega
  · unfold coord
    exact_mod_cast (show time s (t+1) ≠ 0 by rw [time]; have := hs (t+1); omega)

structure Device (E I : Type) where
  src : E → Bool
  dst : E → Bool
  allow : E → Prop → Prop → Prop
  speed : E → I → ℕ
  out : E → I → Bool
  positive (e : E) (i : I) : 0 < speed e i

variable {E I : Type}

/-- Edge 0 is unused. The external flags are zero and odd respectively. -/
structure Path (D : Device E I) (M a : ℕ) (e : ℕ → E) : Prop where
  edge (t : ℕ) (ht : 0 < t) :
    D.allow (e t) (2^M ∣ a+t) (¬2 ∣ a+t)
  glue (t : ℕ) (ht : 0 < t) : D.src (e (t+1)) = D.dst (e t)
  clocks (i : I) : ∃ A : Clock, Reads A (coord (fun t => D.speed (e t) i))
    (fun t => D.out (e t) i)

def Device.Runs (D : Device E I) (M : ℕ) := ∃ a e, Path D M a e

variable {L : Type}

def slowStep (b : Bool) : ℕ := if b then 1 else 2
def rateStep (b : Bool) : ℕ := if b then 1 else 3

def toggle (b : Bool) (l : Lab L) (s : Bool) :=
  b ^^ (decide (l.1.val/2=1) ^^ (if l.1.val%2=0 then s else false))

theorem toggle_val (b : Bool) (l : Lab L) (s : Bool) (i : ℕ) (h : l.1=color i) :
    sgn (toggle b l s) =
      (-1:Z)^(i/2) * (if i%2=0 then sgn s else 1) * sgn b := by
  have hn : i/2=2*(i/4)+(i%4)/2 := by omega
  unfold toggle
  rw [h,hn,pow_add,pow_mul]
  simp only [color, show (-1:Z)^2=1 by norm_num, one_pow,one_mul,
    show i%4%2=i%2 by omega,sgn_xor]
  have hr : i%4/2=0 ∨ i%4/2=1 := by omega
  rcases hr with h₁|h₁ <;> split <;> simp [h₁] <;> ring

open scoped Classical

deriving instance Fintype for Face

set_option synthInstance.maxSize 1024 in
structure Edge (L : Type) where
  prev : Bool
  post : Bool
  x : Face (Lab L)
  y : Face (Lab L)
  z : Face (Lab L)
  p : Face (Lab L)
  deriving Fintype

abbrev Wire (L : Type) := Bool × Bool × Lane (Lab L)

variable [DecidableEq L]

def choice (e : Edge L) (i j : Bool) : Face (Lab L) :=
  if i then (if j then e.p else e.z) else (if j then e.y else e.x)

def speed (e : Edge L) (i j : Bool) : ℕ :=
  if j then slowStep e.x.sign else if i then rateStep e.prev else 1

omit [DecidableEq L] in
theorem speed_pos (e : Edge L) (i j : Bool) : 0 < speed e i j := by
  unfold speed slowStep rateStep
  split_ifs <;> decide

structure Permit (R : Rules L) (e : Edge L) (zero odd : Prop) : Prop where
  left : PairCheck R e.x e.y
  right : PairCheck R e.z e.p
  shared : e.p.sign=e.y.sign ∧ e.p.label=e.y.label
  half : halfCheck R e.x.label e.z.label
  pin : Pin R e.x.label zero odd
  state : e.post=toggle e.prev e.x.label e.x.sign

def controller (R : Rules L) : Device (Edge L) (Wire L) where
  src := Edge.prev
  dst := Edge.post
  allow := Permit R
  speed e i := speed e i.1 i.2.1 + slope i.2.2.1 * speed e i.1 (!i.2.1)
  out e i := (choice e i.1 i.2.1).out i.2.2
  positive _ _ := Nat.add_pos_left (speed_pos _ _ _) _

def traffic (e : ℕ → Edge L) (i j : Bool) := coord (fun t => speed (e t) i j)

theorem feed_iff (R : Rules L) (e : ℕ → Edge L) :
    (∀ i, ∃ A : Clock, Reads A (coord (fun t => (controller R).speed (e t) i))
      (fun t => (controller R).out (e t) i)) ↔
    ∀ i j : Bool, Feed (traffic e i j) (traffic e i (!j))
      (fun t => choice (e t) i j) := by
  have hc (i j : Bool) (k : Lane (Lab L)) :
      coord (fun t => (controller R).speed (e t) (i,j,k)) =
      (fun t => traffic e i j t + ↑(slope k.1)*traffic e i (!j) t) := by
    funext t
    exact coord_linear _ _ _ _
  constructor
  · intro h i j k
    have hh := h (i,j,k)
    rwa [hc] at hh
  · rintro h ⟨i,j,k⟩
    rw [hc]
    exact h i j k

end TruthMines.StrictStability
end

-- Jet
/-!
Here z = 2u. Integral jets in u suffice, including for 840 times the
logarithm of a unit series. The local computation adapts equations
(23)–(25) of Du, *A candidate counterexample to the finiteness conjecture for rational matrices*.
-/

section

namespace TruthMines.StrictStability

abbrev Word := List Bool

def spin (a : Bool) : ℤ := if a then -1 else 1

structure Jet where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  deriving DecidableEq

namespace Jet

def add (p q : Jet) : Jet :=
  ⟨p.a0+q.a0, p.a1+q.a1, p.a2+q.a2, p.a3+q.a3, p.a4+q.a4, p.a5+q.a5, p.a6+q.a6, p.a7+q.a7, p.a8+q.a8⟩

def scale (a : ℤ) (p : Jet) : Jet :=
  ⟨a*p.a0, a*p.a1, a*p.a2, a*p.a3, a*p.a4, a*p.a5, a*p.a6, a*p.a7, a*p.a8⟩

def shift (p : Jet) : Jet :=
  ⟨0, p.a0, p.a1, p.a2, p.a3, p.a4, p.a5, p.a6, p.a7⟩

def const (a : ℤ) : Jet :=
  ⟨a,0,0,0,0,0,0,0,0⟩

def mul (p q : Jet) : Jet :=
  ⟨p.a0*q.a0,
    p.a0*q.a1 + p.a1*q.a0,
    p.a0*q.a2 + p.a1*q.a1 + p.a2*q.a0,
    p.a0*q.a3 + p.a1*q.a2 + p.a2*q.a1 + p.a3*q.a0,
    p.a0*q.a4 + p.a1*q.a3 + p.a2*q.a2 + p.a3*q.a1 + p.a4*q.a0,
    p.a0*q.a5 + p.a1*q.a4 + p.a2*q.a3 + p.a3*q.a2 + p.a4*q.a1 + p.a5*q.a0,
    p.a0*q.a6 + p.a1*q.a5 + p.a2*q.a4 + p.a3*q.a3 + p.a4*q.a2 + p.a5*q.a1 + p.a6*q.a0,
    p.a0*q.a7 + p.a1*q.a6 + p.a2*q.a5 + p.a3*q.a4 + p.a4*q.a3 + p.a5*q.a2 + p.a6*q.a1 + p.a7*q.a0,
    p.a0*q.a8 + p.a1*q.a7 + p.a2*q.a6 + p.a3*q.a5 + p.a4*q.a4 + p.a5*q.a3 + p.a6*q.a2 + p.a7*q.a1 + p.a8*q.a0⟩

/-- Solve q * r = p in the case q.a0 = 1. -/
def quot (p q : Jet) : Jet :=
  let r0 := p.a0
  let r1 := p.a1 - q.a1*r0
  let r2 := p.a2 - q.a2*r0 - q.a1*r1
  let r3 := p.a3 - q.a3*r0 - q.a2*r1 - q.a1*r2
  let r4 := p.a4 - q.a4*r0 - q.a3*r1 - q.a2*r2 - q.a1*r3
  let r5 := p.a5 - q.a5*r0 - q.a4*r1 - q.a3*r2 - q.a2*r3 - q.a1*r4
  let r6 := p.a6 - q.a6*r0 - q.a5*r1 - q.a4*r2 - q.a3*r3 - q.a2*r4 - q.a1*r5
  let r7 := p.a7 - q.a7*r0 - q.a6*r1 - q.a5*r2 - q.a4*r3 - q.a3*r4 - q.a2*r5 - q.a1*r6
  let r8 := p.a8 - q.a8*r0 - q.a7*r1 - q.a6*r2 - q.a5*r3 - q.a4*r4 - q.a3*r5 - q.a2*r6 - q.a1*r7
  ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩

/-- The diagonal square, with K = 2k. -/
def diag (K : ℤ) : Jet :=
  let e := (2-K)^2
  let a := 2*(2-K)*(1-K)-e
  ⟨1,0,a,0,e*a,0,e*(e*a-a^2),0,e*(e^2*a-3*e*a^2+a^3)⟩

def den (K : ℤ) (a : Bool) (r : Jet) : Jet :=
  add (diag K) (scale (-K * spin a) (shift r))

def ratio (K : ℤ) : Word → Jet
  | [] => const 0
  | a::w =>
    let r := ratio K w
    add (const (spin a)) (quot (scale 2 (shift r)) (den K a r))

/-- The negative logarithm multiplied by 840 for input 1 - y. -/
def series (y : Jet) : Jet :=
  let t8 := mul y (const 105)
  let t7 := mul y (add (const 120) t8)
  let t6 := mul y (add (const 140) t7)
  let t5 := mul y (add (const 168) t6)
  let t4 := mul y (add (const 210) t5)
  let t3 := mul y (add (const 280) t4)
  let t2 := mul y (add (const 420) t3)
  let t1 := mul y (add (const 840) t2)
  t1

def lg (p : Jet) := series (add (const 1) (scale (-1) p))

def localJet (K : ℤ) (a : Bool) (w : Word) : Jet :=
  add (lg (diag K)) (scale (-2) (lg (den K a (ratio K w))))

def mix (a : Bool) (w : Word) : Jet :=
  add (scale 4 (localJet 1 a w))
    (add (scale (-5) (localJet 2 a w)) (scale 2 (localJet 3 a w)))

end Jet

end TruthMines.StrictStability
end

-- JetEval
/-! Error calculus for the local jet computation. -/

noncomputable section

namespace TruthMines.StrictStability

open Filter Asymptotics Topology

namespace Jet

def ev (p : Jet) (u : ℂ) : ℂ :=
  p.a0 + p.a1*u + p.a2*u^2 + p.a3*u^3 + p.a4*u^4 + p.a5*u^5 + p.a6*u^6 + p.a7*u^7 + p.a8*u^8

@[simp] theorem ev_zero (p : Jet) : p.ev 0 = p.a0 := by simp [ev]

theorem ev_lim (p : Jet) : Tendsto p.ev (𝓝 0) (𝓝 (p.a0:ℂ)) := by
  rw [←ev_zero]
  show ContinuousAt _ _
  unfold ev
  fun_prop

theorem ev_const (a : ℤ) (u : ℂ) : (const a).ev u = a := by simp [ev,const]

theorem ev_add (p q : Jet) (u : ℂ) : (p.add q).ev u = p.ev u + q.ev u := by
  simp only [ev,add,Int.cast_add]
  ring

theorem ev_scale (a : ℤ) (p : Jet) (u : ℂ) : (scale a p).ev u = a * p.ev u := by
  simp only [ev,scale,Int.cast_mul]
  ring

theorem ev_shift (p : Jet) (u : ℂ) :
    u * p.ev u - p.shift.ev u = (p.a8:ℂ) * u^9 := by
  simp only [ev,shift,Int.cast_zero]
  ring

set_option maxHeartbeats 1500000 in
theorem ev_mul (p q : Jet) :
    (fun u => p.ev u * q.ev u - (p.mul q).ev u) =O[𝓝 0] fun u => u^9 := by
  let f := fun u : ℂ =>
    ((p.a1:ℂ)*q.a8 + (p.a2:ℂ)*q.a7 + (p.a3:ℂ)*q.a6 + (p.a4:ℂ)*q.a5 + (p.a5:ℂ)*q.a4 + (p.a6:ℂ)*q.a3 + (p.a7:ℂ)*q.a2 + (p.a8:ℂ)*q.a1) * u^0 +
    ((p.a2:ℂ)*q.a8 + (p.a3:ℂ)*q.a7 + (p.a4:ℂ)*q.a6 + (p.a5:ℂ)*q.a5 + (p.a6:ℂ)*q.a4 + (p.a7:ℂ)*q.a3 + (p.a8:ℂ)*q.a2) * u^1 +
    ((p.a3:ℂ)*q.a8 + (p.a4:ℂ)*q.a7 + (p.a5:ℂ)*q.a6 + (p.a6:ℂ)*q.a5 + (p.a7:ℂ)*q.a4 + (p.a8:ℂ)*q.a3) * u^2 +
    ((p.a4:ℂ)*q.a8 + (p.a5:ℂ)*q.a7 + (p.a6:ℂ)*q.a6 + (p.a7:ℂ)*q.a5 + (p.a8:ℂ)*q.a4) * u^3 +
    ((p.a5:ℂ)*q.a8 + (p.a6:ℂ)*q.a7 + (p.a7:ℂ)*q.a6 + (p.a8:ℂ)*q.a5) * u^4 +
    ((p.a6:ℂ)*q.a8 + (p.a7:ℂ)*q.a7 + (p.a8:ℂ)*q.a6) * u^5 +
    ((p.a7:ℂ)*q.a8 + (p.a8:ℂ)*q.a7) * u^6 +
    ((p.a8:ℂ)*q.a8) * u^7
  have h : ContinuousAt f 0 := by unfold f; fun_prop
  have hh := (h.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun u : ℂ => u^9) (𝓝 0))
  simp only [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  simp only [f,ev,mul,Int.cast_add,Int.cast_mul]
  ring

theorem mul_quot (p q : Jet) (h : q.a0 = 1) : mul q (quot p q) = p := by
  simp only [quot,mul,h,one_mul]
  cases p
  congr 1 <;> abel

theorem ev_order (p : Jet) :
    (fun u => p.ev u - (p.a0:ℂ)) =O[𝓝 0] fun u => u := by
  let f := fun u : ℂ => p.a1 * u^0 + p.a2 * u^1 + p.a3 * u^2 + p.a4 * u^3 + p.a5 * u^4 + p.a6 * u^5 + p.a7 * u^6 + p.a8 * u^7
  have h : ContinuousAt f 0 := by unfold f; fun_prop
  have hh := (h.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun u : ℂ => u) (𝓝 0))
  simp only [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  unfold ev f
  ring

end Jet

def Fits (f : ℂ → ℂ) (p : Jet) :=
  (fun u => f u - p.ev u) =O[𝓝 0] fun u => u^9

namespace Fits

open Jet
variable {f g : ℂ → ℂ} {p q : Jet}

theorem lim (h : Fits f p) : Tendsto f (𝓝 0) (𝓝 (p.a0:ℂ)) := by
  have h₀ : Tendsto (fun u : ℂ => u^9) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).pow 9
  simpa using (IsBigO.trans_tendsto h h₀).add p.ev_lim

theorem const (a : ℤ) : Fits (fun _ => a) (Jet.const a) := by
  refine IsBigO.of_bound 0 (Eventually.of_forall fun u => ?_)
  simp [ev_const]

theorem add (h : Fits f p) (k : Fits g q) : Fits (fun u => f u + g u) (p.add q) := by
  refine (IsBigO.add h k).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  simp only [ev_add]
  ring

theorem scale (a : ℤ) (h : Fits f p) : Fits (fun u => a * f u) (Jet.scale a p) := by
  refine (IsBigO.const_mul_left h (a:ℂ)).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  simp only [ev_scale]
  ring

theorem mul (h : Fits f p) (k : Fits g q) : Fits (fun u => f u * g u) (p.mul q) := by
  have h₁ := IsBigO.mul h (k.lim.isBigO_one ℂ)
  have h₂ := (p.ev_lim.isBigO_one ℂ).mul k
  simp only [mul_one,one_mul] at h₁ h₂
  refine ((h₁.add h₂).add (ev_mul p q)).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  ring

theorem shift (h : Fits f p) : Fits (fun u => u * f u) p.shift := by
  have h₁ := ((show Tendsto (fun u : ℂ => u) (𝓝 0) (𝓝 0) from tendsto_id).isBigO_one ℂ).mul h
  simp only [one_mul] at h₁
  refine (h₁.add ((isBigO_refl (fun u : ℂ => u^9) (𝓝 0)).const_mul_left (p.a8:ℂ))).congr'
    (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  dsimp only
  rw [←ev_shift]
  ring

theorem cancel {r : ℂ → ℂ} (ht : Tendsto r (𝓝 0) (𝓝 1))
    (h : (fun u => r u * f u) =O[𝓝 0] fun u => u^9) :
    f =O[𝓝 0] fun u => u^9 := by
  have hh := ((ht.inv₀ one_ne_zero).isBigO_one ℂ).mul h
  simp only [one_mul] at hh
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually_ne one_ne_zero] with u hu
  exact inv_mul_cancel_left₀ hu _

theorem quot (h : Fits f p) (k : Fits g q) (hq : q.a0 = 1) :
    Fits (fun u => f u / g u) (Jet.quot p q) := by
  have ht := k.lim
  rw [hq,Int.cast_one] at ht
  have h₀ : Fits (Jet.quot p q).ev (Jet.quot p q) := by
    refine IsBigO.of_bound 0 (Eventually.of_forall fun u => ?_)
    simp
  have h₁ := k.mul h₀
  rw [mul_quot p q hq] at h₁
  apply cancel ht
  refine (IsBigO.sub h h₁).congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually_ne one_ne_zero] with u hu
  field_simp
  ring

theorem order (h : Fits f p) :
    (fun u => f u - (p.a0:ℂ)) =O[𝓝 0] fun u => u := by
  have ht : ContinuousAt (fun x : ℂ => x^8) 0 := by fun_prop
  have he := (ht.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun u : ℂ => u) (𝓝 0))
  simp only [one_mul,←pow_succ] at he
  refine ((IsBigO.trans h he).add p.ev_order).congr'
    (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  ring

end Fits

end TruthMines.StrictStability
end

-- JetLog
/-! Logarithmic Taylor expansion with an error at order nine. -/

noncomputable section

namespace TruthMines.StrictStability.Fits

open Filter Asymptotics Topology

variable {f : ℂ → ℂ} {p : Jet}

private theorem taylor (h : Fits f p) :
    Fits (fun u => -840 * Complex.logTaylor 9 (-f u)) p.series := by
  have t8 := h.mul (const 105)
  have t7 := h.mul ((const 120).add t8)
  have t6 := h.mul ((const 140).add t7)
  have t5 := h.mul ((const 168).add t6)
  have t4 := h.mul ((const 210).add t5)
  have t3 := h.mul ((const 280).add t4)
  have t2 := h.mul ((const 420).add t3)
  have t1 := h.mul ((const 840).add t2)
  have hw : (fun u => -840 * Complex.logTaylor 9 (-f u)) =
      (fun u => f u * (840 + f u * (420 + f u * (280 + f u * (210 + f u *
        (168 + f u * (140 + f u * (120 + f u * 105)))))))) := by
          funext u
          norm_num [Complex.logTaylor, Finset.sum_range_succ]
          ring
  rw [hw]
  norm_num only [Int.cast_ofNat] at t1
  exact t1

theorem lg (h : Fits f p) (hp : p.a0 = 1) :
    Fits (fun u => -840 * Complex.log (f u)) p.lg := by
  have ht := h.lim
  have ho := h.order
  rw [hp,Int.cast_one] at ht ho
  have h₀ : Tendsto (fun u => f u - 1) (𝓝 0) (𝓝 0) := by
    simpa using ht.sub_const 1
  have he : (fun u => Complex.log (f u) - Complex.logTaylor 9 (f u - 1)) =O[𝓝 0]
      (fun u => (f u - 1)^9) := by
    apply IsBigO.of_bound 2
    filter_upwards [h₀.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1/2 by norm_num))] with u hu
    change ‖f u - 1‖ < 1/2 at hu
    have hh := Complex.norm_log_sub_logTaylor_le 8 (show ‖f u - 1‖ < 1 by linarith)
    rw [add_sub_cancel] at hh
    refine hh.trans ?_
    rw [norm_pow]
    have hi : (1 - ‖f u - 1‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    norm_num
    nlinarith [show 0 ≤ ‖f u - 1‖ ^ 9 by positivity]
  have hl := taylor ((const 1).add (scale (-1) h))
  simp only [Int.cast_one,Int.cast_neg,neg_one_mul,←sub_eq_add_neg,neg_sub] at hl
  refine (((he.trans (ho.pow 9)).const_mul_left (-840:ℂ)).add hl).congr'
    (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  unfold Jet.lg
  ring

end TruthMines.StrictStability.Fits
end

-- LocalSeries
/-! The diagonal and the finite projective recursion. The coordinate
includes the sign of the first letter. The boundary condition is zero. -/

noncomputable section

namespace TruthMines.StrictStability

open Filter Asymptotics Topology

theorem sqrt_squared (z : ℂ) : z.sqrt ^ 2 = z := by
  exact Complex.cpow_ofNat_inv_pow z 2

def admissible (K : ℤ) := K = 1 ∨ K = 2 ∨ K = 3

def baseX (K : ℤ) (u : ℂ) := 1 + 2 * (2-K : ℂ) * (1-K) * u^2

def squareP (K : ℤ) (u : ℂ) : ℂ :=
  (baseX K u + Complex.sqrt (baseX K u ^ 2 - 4 * (2-K : ℂ)^2 * u^2)) / 2

theorem squareP_eq (K : ℤ) (u : ℂ) :
    squareP K u ^ 2 + (2-K : ℂ)^2 * u^2 = baseX K u * squareP K u := by
  unfold squareP
  linear_combination sqrt_squared (baseX K u ^ 2 - 4 * (2-K : ℂ)^2 * u^2) / 4

theorem baseX_lim (K : ℤ) : Tendsto (baseX K) (𝓝 0) (𝓝 1) := by
  have hc : ContinuousAt (baseX K) 0 := by unfold baseX; fun_prop
  simpa [show baseX K 0 = 1 by simp [baseX]] using hc.tendsto

theorem squareP_lim (K : ℤ) : Tendsto (squareP K) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (squareP K) 0 := by
    unfold squareP
    refine ContinuousAt.div_const (ContinuousAt.add ?_ ?_) _
    · unfold baseX; fun_prop
    · refine ContinuousAt.comp (g := Complex.sqrt) (f := fun u : ℂ => baseX K u ^ 2 - 4 * (2-K : ℂ)^2 * u^2) (x := 0) ?_ ?_
      · exact Complex.continuousAt_sqrt (Or.inl (by simp [baseX]))
      · unfold baseX; fun_prop
  simpa [show squareP K 0 = 1 by norm_num [squareP,baseX]] using h.tendsto

private def xJet (K : ℤ) := Jet.add (Jet.const 1) (Jet.const (2*(2-K)*(1-K))).shift.shift
private def eJet (K : ℤ) := (Jet.const ((2-K)^2)).shift.shift

private theorem diag_relation (K : ℤ) :
    Jet.add (Jet.mul (Jet.diag K) (Jet.diag K)) (eJet K) =
      Jet.mul (xJet K) (Jet.diag K) := by
  simp only [xJet,eJet,Jet.shift,Jet.const,Jet.diag,Jet.add,Jet.mul]
  congr 1 <;> ring

theorem squareP_fits (K : ℤ) : Fits (squareP K) (Jet.diag K) := by
  have he : Fits (fun u : ℂ => (2-K : ℂ)^2 * u^2) (eJet K) := by
    have hh := (Fits.const ((2-K)^2)).shift.shift
    convert hh using 1 <;> try rfl
    funext u
    push_cast
    ring
  have hx : Fits (baseX K) (xJet K) := by
    have hh := (Fits.const 1).add (Fits.const (2*(2-K)*(1-K))).shift.shift
    convert hh using 1 <;> try rfl
    funext u
    unfold baseX
    push_cast
    ring
  let d := Jet.diag K
  have hd : Fits d.ev d := by
    refine IsBigO.of_bound 0 (Eventually.of_forall fun u => ?_)
    simp
  have h₀ : Tendsto d.ev (𝓝 0) (𝓝 1) := by simpa [d,Jet.diag] using hd.lim
  have hh := (hd.mul hd).add he
  rw [show (d.mul d).add (eJet K) = (xJet K).mul d from diag_relation K] at hh
  have ht : Tendsto (fun u => squareP K u + d.ev u - baseX K u) (𝓝 0) (𝓝 1) := by
    simpa using ((squareP_lim K).add h₀).sub (baseX_lim K)
  apply Fits.cancel ht
  refine (IsBigO.sub (hx.mul hd) hh).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  change baseX K u * d.ev u - _ - (d.ev u * d.ev u + _ - _) =
    (squareP K u + d.ev u - baseX K u) * (squareP K u - d.ev u)
  linear_combination -squareP_eq K u

def denom (K : ℤ) (u : ℂ) (a : Bool) (x : ℂ) :=
  squareP K u - K * (spin a : ℂ) * (u * x)

def turn (K : ℤ) (u : ℂ) (a : Bool) (x : ℂ) :=
  (spin a : ℂ) + 2 * (u * x) / denom K u a x

def slopeR (K : ℤ) (u : ℂ) : Word → ℂ
  | [] => 0
  | a::w => turn K u a (slopeR K u w)

def localLog (K : ℤ) (u : ℂ) (a : Bool) (w : Word) :=
  2 * Complex.log (denom K u a (slopeR K u w)) - Complex.log (squareP K u)

theorem denom_fits (K : ℤ) (a : Bool) {f : ℂ → ℂ} {p : Jet} (h : Fits f p) :
    Fits (fun u => denom K u a (f u)) (Jet.den K a p) := by
  simpa only [denom,Jet.den,Int.cast_mul,Int.cast_neg,neg_mul,sub_eq_add_neg] using
    (squareP_fits K).add (Fits.scale (-K * spin a) h.shift)

theorem den_zero (K : ℤ) (a : Bool) (p : Jet) : (Jet.den K a p).a0 = 1 := by
  simp [Jet.den,Jet.scale,Jet.shift,Jet.add,Jet.diag]

theorem slope_fits (K : ℤ) (w : Word) :
    Fits (fun u => slopeR K u w) (Jet.ratio K w) := by
  induction w with
  | nil => simpa [slopeR,Jet.ratio] using Fits.const 0
  | cons a w ih =>
    have h := (Fits.scale 2 ih.shift).quot (denom_fits K a ih) (den_zero _ _ _)
    simpa only [slopeR,turn,Jet.ratio,Int.cast_ofNat] using (Fits.const (spin a)).add h

theorem localLog_fits (K : ℤ) (a : Bool) (w : Word) :
    Fits (fun u => 840 * localLog K u a w) (Jet.localJet K a w) := by
  have h := (denom_fits K a (slope_fits K w)).lg (den_zero _ _ _)
  have he := ((squareP_fits K).lg rfl).add (Fits.scale (-2) h)
  convert he using 1 <;> try rfl
  funext u
  unfold localLog
  push_cast
  ring

end TruthMines.StrictStability
end

-- Contraction
/-!
Projective contraction and loss of memory. All bounds hold uniformly
over the length of the continuation.
-/

noncomputable section

namespace TruthMines.StrictStability

open Filter Asymptotics Topology

@[simp] theorem spin_norm (a : Bool) : ‖(spin a:ℂ)‖ = 1 := by cases a <;> simp [spin]
@[simp] theorem spin_sq (a : Bool) : (spin a:ℂ)^2 = 1 := by cases a <;> norm_num [spin]
@[simp] theorem spin_flip (a : Bool) : spin (!a) = -spin a := by cases a <;> simp [spin]

theorem admissible.norm {K : ℤ} (h : admissible K) : ‖(K:ℂ)‖ ≤ 3 := by
  rcases h with rfl|rfl|rfl <;> norm_num

theorem log_lip {x y : ℂ} (hx : 1/2 ≤ ‖x‖) (hy : 1/2 ≤ ‖y‖) :
    |Real.log ‖x‖ - Real.log ‖y‖| ≤ 2 * ‖x-y‖ := by
  have aux (a b : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (h : a-b ≤ ‖x-y‖) :
      Real.log a - Real.log b ≤ 2 * ‖x-y‖ := by
    have ap : 0 < a := by linarith
    have bp : 0 < b := by linarith
    rw [←Real.log_div ap.ne' bp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ bp]
    nlinarith [norm_nonneg (x-y)]
  refine abs_le.mpr ⟨?_,aux _ _ hx hy (norm_sub_norm_le _ _)⟩
  have hh := aux _ _ hy hx (by rw [norm_sub_rev]; exact norm_sub_norm_le _ _)
  linarith

theorem log_near_one {x : ℂ} (h : ‖x-1‖ ≤ 1/2) : |Real.log ‖x‖| ≤ 2 * ‖x-1‖ := by
  have hl := norm_sub_norm_le (1:ℂ) x
  rw [norm_one,norm_sub_rev] at hl
  simpa using log_lip (x := x) (y := 1) (by linarith) (by norm_num)

structure Small (K : ℤ) (u : ℂ) : Prop where
  typeK : admissible K
  small : ‖u‖ ≤ 1/1000
  close : ‖squareP K u - 1‖ ≤ 1/8

theorem eventually_small {K : ℤ} (h : admissible K) : ∀ᶠ u in 𝓝 (0:ℂ), Small K u := by
  have ht := ((squareP_lim K).sub_const 1).norm
  filter_upwards [ht.eventually (gt_mem_nhds (show ‖(1:ℂ) - 1‖ < 1 / 8 by norm_num)),
    (tendsto_id (x := 𝓝 (0:ℂ))).norm.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 / 1000 by norm_num))] with u hu hv
  exact ⟨h,le_of_lt hv,le_of_lt hu⟩

namespace Small

variable {K : ℤ} {u x y : ℂ} (h : Small K u)

include h

theorem lo : 1/2 ≤ ‖squareP K u‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (squareP K u)
  rw [norm_one,norm_sub_rev] at hh
  linarith [h.close]

theorem hi : ‖squareP K u‖ ≤ 2 := by
  have hh := norm_sub_norm_le (squareP K u) (1:ℂ)
  rw [norm_one] at hh
  linarith [h.close]

theorem neP : squareP K u ≠ 0 := norm_pos_iff.mp (by linarith [h.lo])

theorem den_change (a : Bool) (x y : ℂ) :
    ‖denom K u a x - denom K u a y‖ ≤ 3 * ‖u‖ * ‖x-y‖ := by
  rw [show denom K u a x - denom K u a y = -(K:ℂ) * spin a * u * (x-y) by
    unfold denom; ring]
  simp only [norm_mul,spin_norm,norm_neg,mul_one]
  gcongr
  exact h.typeK.norm

theorem closeD (a : Bool) (hx : ‖x‖ ≤ 2) :
    ‖denom K u a x - 1‖ ≤ 6 * ‖u‖ + ‖squareP K u - 1‖ := by
  have hh := h.den_change a x 0
  simp only [sub_zero,show denom K u a 0 = squareP K u by simp [denom]] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (squareP K u) _).trans (add_le_add_left ?_ _)
  nlinarith [norm_nonneg u]

theorem den_lo (a : Bool) (hx : ‖x‖ ≤ 2) :
    3/4 ≤ ‖denom K u a x‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (denom K u a x)
  rw [norm_one,norm_sub_rev] at hh
  linarith [h.closeD a hx,h.close,h.small]

theorem neD (a : Bool) (hx : ‖x‖ ≤ 2) : denom K u a x ≠ 0 :=
  norm_pos_iff.mp (by linarith [h.den_lo a hx])

theorem turn_le (a : Bool) (hx : ‖x‖ ≤ 2) : ‖turn K u a x‖ ≤ 2 := by
  unfold turn
  refine (norm_add_le _ _).trans ?_
  rw [spin_norm,norm_div,norm_mul,norm_mul]
  have hl := h.den_lo a hx
  norm_num
  rw [←le_sub_iff_add_le',div_le_iff₀ (by linarith)]
  nlinarith [h.small,norm_nonneg u]

theorem slope_le (w : Word) : ‖slopeR K u w‖ ≤ 2 := by
  induction w with
  | nil => simp [slopeR]
  | cons a w ih => exact h.turn_le a ih

theorem lip (a : Bool) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖turn K u a x - turn K u a y‖ ≤ 8 * ‖u‖ * ‖x-y‖ := by
  have hl := h.den_lo a hx
  have hr := h.den_lo a hy
  rw [show turn K u a x - turn K u a y =
      (2 * u * squareP K u * (x-y)) / (denom K u a x * denom K u a y) by
    unfold turn
    field_simp [h.neD a hx,h.neD a hy]
    unfold denom
    ring]
  rw [norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  norm_num
  have he : 2 * ‖squareP K u‖ ≤ 8 * (‖denom K u a x‖ * ‖denom K u a y‖) := by
    nlinarith [h.hi]
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ ‖u‖ * ‖x-y‖ by positivity)]

theorem forget (w t : Word) :
    ‖slopeR K u (w ++ t) - slopeR K u w‖ ≤ 2 * (8 * ‖u‖)^w.length := by
  induction w with
  | nil => simpa [slopeR] using h.slope_le t
  | cons a w ih =>
    refine (h.lip a (h.slope_le (w++t)) (h.slope_le w)).trans ?_
    rw [List.length_cons,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 8 * ‖u‖ by positivity)]

theorem log_forget (a : Bool) (w t : Word) :
    |(localLog K u a (w++t)).re - (localLog K u a w).re| ≤
      24 * ‖u‖ * (8 * ‖u‖)^w.length := by
  have hl := h.den_lo a (h.slope_le (w++t))
  have hr := h.den_lo a (h.slope_le w)
  have he := log_lip (x := denom K u a (slopeR K u (w++t)))
    (y := denom K u a (slopeR K u w)) (by linarith) (by linarith)
  simp [localLog,Complex.log_re,←mul_sub,abs_mul]
  have he' := (h.den_change a _ _).trans
    (mul_le_mul_of_nonneg_left (h.forget w t) (by positivity))
  linarith

theorem log_bound (a : Bool) (w : Word) :
    |(localLog K u a w).re| ≤ 24 * ‖u‖ + 6 * ‖squareP K u - 1‖ := by
  have hd := h.closeD a (h.slope_le w)
  have he := log_near_one (x := denom K u a (slopeR K u w))
    (by linarith [h.close,h.small])
  have hp := log_near_one (x := squareP K u) (by linarith [h.close])
  simp [localLog,Complex.log_re]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Small

end TruthMines.StrictStability
end

-- TwoByTwo
/-!
Du's two complex matrices, evaluated at z = 2u. We use open products
and their ordinary traces.
-/

noncomputable section

namespace TruthMines.StrictStability

open Matrix

def wordProd {A R : Type} [Monoid R] (m : A → R) (w : List A) : R :=
  (w.map m).prod

@[simp] theorem wordProd_nil {A R : Type} [Monoid R] (m : A → R) : wordProd m [] = 1 := rfl
@[simp] theorem wordProd_cons {A R : Type} [Monoid R] (m : A → R) (a : A) (w : List A) :
    wordProd m (a::w) = m a * wordProd m w := rfl
@[simp] theorem wordProd_append {A R : Type} [Monoid R] (m : A → R) (v w : List A) :
    wordProd m (v++w) = wordProd m v * wordProd m w := by simp [wordProd]

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

def diagP (K : ℤ) (u : ℂ) := (squareP K u).sqrt
def diagQ (K : ℤ) (u : ℂ) := (2-K : ℂ) * u / diagP K u
def skewA (K : ℤ) (u : ℂ) := ((K:ℂ) * u).sqrt

def stepM (K : ℤ) (u : ℂ) (a : Bool) : Mat₂ :=
  !![diagP K u, -(spin a:ℂ) * skewA K u; (spin a:ℂ) * skewA K u, diagQ K u]

def runM (K : ℤ) (u : ℂ) := wordProd (stepM K u)
def topM (K : ℤ) (u : ℂ) (w : Word) := runM K u w 0 0

@[simp] theorem run_nil (K : ℤ) (u : ℂ) : runM K u [] = 1 := rfl
theorem run_cons (K : ℤ) (u : ℂ) (a : Bool) (w : Word) :
    runM K u (a::w) = stepM K u a * runM K u w := rfl
theorem run_append (K : ℤ) (u : ℂ) (v w : Word) :
    runM K u (v++w) = runM K u v * runM K u w := wordProd_append _ _ _

@[simp] theorem p_sq (K : ℤ) (u : ℂ) : diagP K u ^ 2 = squareP K u := sqrt_squared _
@[simp] theorem a_sq (K : ℤ) (u : ℂ) : skewA K u ^ 2 = K * u := sqrt_squared _

def signedT (M : Mat₂) : Mat₂ := !![M 0 0,-M 1 0;-M 0 1,M 1 1]

theorem signedT_mul (A B : Mat₂) : signedT (A * B) = signedT B * signedT A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedT,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem signedT_step (K : ℤ) (u : ℂ) (a : Bool) :
    signedT (stepM K u a) = stepM K u a := by
  simp [stepM,signedT]

theorem run_rev (K : ℤ) (u : ℂ) (w : Word) :
    runM K u w.reverse = signedT (runM K u w) := by
  induction w with
  | nil =>
    rw [List.reverse_nil,run_nil]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signedT]
  | cons a w ih =>
    rw [List.reverse_cons,run_append,ih,run_cons,run_nil,mul_one,run_cons,signedT_mul,signedT_step]

namespace Small

variable {K : ℤ} {u : ℂ} (h : Small K u)
include h

theorem pnz : diagP K u ≠ 0 := by
  intro he
  apply h.neP
  rw [←p_sq,he]
  norm_num

theorem pq : diagP K u * diagQ K u = (2-K : ℂ) * u := by
  unfold diagQ
  exact mul_div_cancel₀ _ h.pnz

theorem pq_sq : diagP K u ^ 2 + diagQ K u ^ 2 = baseX K u := by
  rw [p_sq]
  unfold diagQ
  field_simp [h.pnz]
  rw [p_sq]
  linear_combination squareP_eq K u

theorem step_det (a : Bool) : (stepM K u a).det = 2*u := by
  simp only [stepM,det_fin_two,Matrix.of_apply,cons_val_zero,cons_val_one,h.pq]
  linear_combination (spin a:ℂ)^2 * a_sq K u + ((K:ℂ)*u) * spin_sq a

theorem run_det (w : Word) : (runM K u w).det = (2*u)^w.length := by
  induction w with
  | nil => simp
  | cons a w ih => rw [run_cons,det_mul,h.step_det,ih,List.length_cons,pow_succ']

theorem col (w : Word) :
    runM K u w 1 0 = skewA K u / diagP K u * slopeR K u w * topM K u w := by
  induction w with
  | nil => simp [slopeR]
  | cons a w ih =>
    unfold topM at *
    rw [run_cons,slopeR]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,stepM,Matrix.of_apply,cons_val_zero,cons_val_one,ih]
    have hn := h.neD a (h.slope_le w)
    have h₀ : diagP K u * runM K u w 0 0 +
        -(spin a:ℂ) * skewA K u * (skewA K u / diagP K u * slopeR K u w * runM K u w 0 0) =
        denom K u a (slopeR K u w) / diagP K u * runM K u w 0 0 := by
      unfold denom
      field_simp [h.pnz]
      linear_combination runM K u w 0 0 * p_sq K u -
        (spin a:ℂ) * slopeR K u w * runM K u w 0 0 * a_sq K u
    rw [h₀]
    unfold turn diagQ
    field_simp [h.pnz,hn]
    unfold denom
    linear_combination (spin a:ℂ) * skewA K u * runM K u w 0 0 * p_sq K u +
      (K:ℂ)*u*skewA K u*slopeR K u w*runM K u w 0 0 * spin_sq a

theorem row (w : Word) :
    runM K u w 0 1 = -(skewA K u / diagP K u * slopeR K u w.reverse * topM K u w) := by
  have he := h.col w.reverse
  unfold topM at *
  rw [run_rev] at he
  simpa [signedT,neg_eq_iff_eq_neg] using he

theorem top_cons (a : Bool) (w : Word) : topM K u (a::w) =
    denom K u a (slopeR K u w) / diagP K u * topM K u w := by
  unfold topM
  rw [run_cons]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,stepM,Matrix.of_apply,cons_val_zero,cons_val_one,h.col]
  unfold topM denom
  field_simp [h.pnz]
  linear_combination runM K u w 0 0 * p_sq K u -
    (spin a:ℂ) * slopeR K u w * runM K u w 0 0 * a_sq K u

end Small

end TruthMines.StrictStability
end

-- PairTrace
/-!
Scalar elimination for the trace of an even product. The two
traceless generators satisfy quadratic relations. Keeping four traces
removes both the change of basis in Du's folding lemma and the square
roots in the alphabet. The recursion commutes with scalar extension.
-/

noncomputable section

namespace TruthMines.StrictStability

open Matrix

structure Four (F : Type) where
  e : F
  r : F
  s : F
  j : F

namespace Four

variable {F L : Type} [Field F] [Field L]

def left (c t x : F) (z : Four F) : Four F :=
  ⟨z.r + x*z.e, c*z.e + x*z.r, t*z.e - z.j + x*z.s, t*z.r - c*z.s + x*z.j⟩

def right (c x : F) (z : Four F) : Four F :=
  ⟨z.s + x*z.e, z.j + x*z.r, c*z.e + x*z.s, c*z.r + x*z.j⟩

def stretch (m : F) (z : Four F) : Four F :=
  ⟨m*z.e,m*z.r,m*z.s,m*z.j⟩

def map (f : F →+* L) (z : Four F) : Four L := ⟨f z.e,f z.r,f z.s,f z.j⟩

def calcTrace (m c t : F) : Word → Four F
  | a::b::w => stretch m <| left c t (spin a) <| right c (-spin b) <| calcTrace m c t w
  | _ => ⟨2,0,0,t⟩

theorem map_calc (f : F →+* L) (m c t : F) (w : Word) :
    (calcTrace m c t w).map f = calcTrace (f m) (f c) (f t) w := by
  induction w using calcTrace.induct with
  | case1 a b w ih =>
    rw [calcTrace,calcTrace,←ih]
    simp [map,stretch,left,right]
  | case2 w h => simp [calcTrace,map,show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

end Four

def observe (A B T : Mat₂) : Four ℂ :=
  ⟨T.trace, (A*T).trace, (B*T).trace, (A*(B*T)).trace⟩

structure Relations (A B : Mat₂) (c t : ℂ) : Prop where
  a0 : A.trace = 0
  b0 : B.trace = 0
  aa : A * A = c • (1 : Mat₂)
  bb : B * B = c • (1 : Mat₂)
  ab : A * B + B * A = t • (1 : Mat₂)
  tr : (A * B).trace = t

theorem traceless_sq (A : Mat₂) (h : A.trace = 0) : A * A = -A.det • (1 : Mat₂) := by
  rw [trace_fin_two,←eq_neg_iff_add_eq_zero] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two,h] <;> ring

theorem traceless_mul (A B : Mat₂) (h : A.trace = 0) (k : B.trace = 0) :
    A * B + B * A = (A * B).trace • (1 : Mat₂) := by
  rw [trace_fin_two,←eq_neg_iff_add_eq_zero] at h k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,h,k] <;> ring

theorem observe_smul (A B T : Mat₂) (x : ℂ) :
    observe A B (x • T) = Four.stretch x (observe A B T) := by
  simp [observe,Four.stretch]

namespace Relations

variable {A B : Mat₂} {c t : ℂ} (h : Relations A B c t)
include h

theorem init : observe A B 1 = ⟨2,0,0,t⟩ := by
  simp [observe,h.a0,h.b0,h.tr]

theorem left (x : ℂ) (T : Mat₂) :
    observe A B ((A + x • (1:Mat₂)) * T) = Four.left c t x (observe A B T) := by
  have he : B * A = t • (1:Mat₂) - A * B := eq_sub_of_add_eq' h.ab
  have haa (X : Mat₂) : A * (A * X) = c • X := by rw [←mul_assoc,h.aa]; simp
  have hba (X : Mat₂) : B * (A * X) = t • X - A * (B * X) := by
    rw [←mul_assoc,he,sub_mul,mul_assoc]; simp
  simp [observe,Four.left,add_mul,mul_add,hba,haa,mul_sub]

theorem right (x : ℂ) (T : Mat₂) :
    observe A B ((B + x • (1:Mat₂)) * T) = Four.right c x (observe A B T) := by
  have hbb (X : Mat₂) : B * (B * X) = c • X := by rw [←mul_assoc,h.bb]; simp
  simp [observe,Four.right,add_mul,mul_add,hbb]

end Relations

/-- Pair the letters before changing scale. -/
def blocks (P : Bool → Bool → Mat₂) : Word → Mat₂
  | a::b::w => P a b * blocks P w
  | _ => 1

theorem Relations.blocks_trace {A B : Mat₂} {c t : ℂ} (h : Relations A B c t)
    (m : ℂ) (P : Bool → Bool → Mat₂)
    (hp : ∀ a b, P a b = m • ((A + (spin a:ℂ) • (1:Mat₂)) *
      (B + (-(spin b:ℂ)) • (1:Mat₂)))) (w : Word) :
    (blocks P w).trace = (Four.calcTrace m c t w).e := by
  suffices hh : observe A B (blocks P w) = Four.calcTrace m c t w from congrArg Four.e hh
  induction w using blocks.induct with
  | case1 a b w ih =>
    rw [blocks,hp,smul_mul_assoc,mul_assoc,observe_smul,h.left,h.right,ih,Four.calcTrace]
  | case2 w hw =>
    rw [blocks,Four.calcTrace]
    · exact h.init
    all_goals exact hw

end TruthMines.StrictStability
end

-- Alternating
/-! Pairing formulas for alternating symmetric and skew-symmetric parts. -/

noncomputable section

namespace TruthMines.StrictStability

open Matrix

def rotJ : Mat₂ := !![0,-1;1,0]

theorem rot_sq : rotJ * rotJ = -(1:Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotJ,Matrix.mul_apply,Fin.sum_univ_two]

theorem rot_det : rotJ.det = 1 := by simp [rotJ,det_fin_two]

theorem rot_trace (D : Mat₂) (h : Dᵀ = D) : (D * rotJ).trace = 0 := by
  have he := congrArg (fun M : Mat₂ => M 0 1) h
  change D 1 0 = D 0 1 at he
  simp [trace_fin_two,rotJ,Matrix.mul_apply,Fin.sum_univ_two,he]

def twist (D : Mat₂) (b : ℂ) (a : Bool) := D + ((spin a:ℂ)*b) • rotJ

theorem alternating_trace (D H : Mat₂) (b a m c t : ℂ)
    (hd : Dᵀ = D) (hh : Hᵀ = H) (hb : b ≠ 0) (ha : a ≠ 0)
    (hm : b*a = m) (hc : -D.det = b^2 * c) (hk : -H.det = a^2 * c)
    (ht : (D*H).trace = m*t) (w : Word) :
    (blocks (fun i j => twist D b i * twist H a j) w).trace =
      (Four.calcTrace m c t w).e := by
  let A := (-b⁻¹) • (D * rotJ)
  let B := a⁻¹ • (rotJ * H)
  have he : A.trace = 0 := by simp [A,rot_trace D hd]
  have hf : B.trace = 0 := by
    unfold B
    rw [trace_smul,trace_mul_comm,rot_trace H hh,smul_zero]
  have hg : (A*B).trace = t := by
    unfold A B
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,←mul_assoc rotJ,rot_sq]
    simp only [neg_mul,one_mul,mul_neg,trace_smul,trace_neg,smul_eq_mul,ht,←hm]
    field_simp
  have hr : Relations A B c t := by
    refine ⟨he,hf,?_,?_,?_,hg⟩
    · rw [traceless_sq A he]
      suffices -A.det = c by rw [this]
      simp only [A,det_smul,det_mul,rot_det,Fintype.card_fin,mul_one,neg_sq,←mul_neg,hc]
      field_simp
    · rw [traceless_sq B hf]
      suffices -B.det = c by rw [this]
      simp only [B,det_smul,det_mul,rot_det,Fintype.card_fin,one_mul,←mul_neg,hk]
      field_simp
    · rw [traceless_mul A B he hf,hg]
  apply hr.blocks_trace
  intro i j
  have h₁ : b • (A + (spin i:ℂ) • (1:Mat₂)) = -(twist D b i * rotJ) := by
    simp [A,twist,smul_add,add_mul,rot_sq,smul_smul,hb,mul_comm b,add_comm]
  have h₂ : a • (B + (-(spin j:ℂ)) • (1:Mat₂)) = rotJ * twist H a j := by
    simp [B,twist,smul_add,mul_add,rot_sq,smul_smul,ha,mul_comm a]
  rw [←hm, mul_smul,←mul_smul_comm,←smul_mul_assoc,h₁,h₂,
    neg_mul,mul_assoc,←mul_assoc rotJ,rot_sq]
  simp

def baseB (K : ℤ) (u : ℂ) : Mat₂ :=
  !![diagP K u,0;0,diagQ K u]

theorem baseB_symm (K : ℤ) (u : ℂ) : (baseB K u)ᵀ = baseB K u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseB]

theorem step_twist (K : ℤ) (u : ℂ) (a : Bool) :
    stepM K u a = twist (baseB K u) (skewA K u) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseB,stepM,twist,rotJ]

def codeTrace {F : Type} [Field F] (K : ℤ) (u : F) (w : Word) :=
  (Four.calcTrace (K*u) (-(2-K:F)/K) ((1+2*(2-K:F)*(1-K)*u^2)/(K*u)) w).e

theorem codeTrace_map {F L : Type} [Field F] [Field L] (f : F →+* L)
    (K : ℤ) (u : F) (w : Word) :
    f (codeTrace K u w) = codeTrace K (f u) w := by
  unfold codeTrace
  change (Four.map f _).e = _
  rw [Four.map_calc]
  simp only [map_mul,map_add,map_div₀,map_neg,map_sub,map_one,map_intCast,map_pow,
    show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

theorem Small.knz {K : ℤ} {u : ℂ} (h : Small K u) : (K:ℂ) ≠ 0 := by
  rcases h.typeK with rfl|rfl|rfl <;> norm_num

theorem Small.anz {K : ℤ} {u : ℂ} (h : Small K u) (hu : u ≠ 0) : skewA K u ≠ 0 := by
  intro he
  have hh := a_sq K u
  rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
  exact mul_ne_zero h.knz hu hh.symm

theorem Small.base_det {K : ℤ} {u : ℂ} (h : Small K u) : (baseB K u).det = (2-K:ℂ)*u := by
  simp [baseB,det_fin_two,h.pq]

theorem Small.trace_code {K : ℤ} {u : ℂ} (h : Small K u) (hu : u ≠ 0)
    (w : Word) (hw : Even w.length) : (runM K u w).trace = codeTrace K u w := by
  have he : runM K u w = blocks (fun i j => twist (baseB K u) (skewA K u) i *
      twist (baseB K u) (skewA K u) j) w := by
    induction w using blocks.induct with
    | case1 i j w ih =>
      rw [run_cons,run_cons,←mul_assoc,step_twist,step_twist,blocks,ih]
      simpa [Nat.even_add_one] using hw
    | case2 w hn =>
      match w with
      | [] => rfl
      | [a] => simp at hw
      | i::j::w => exact (hn i j w rfl).elim
  rw [he]
  refine alternating_trace _ _ _ _ _ _ _ (baseB_symm K u) (baseB_symm K u)
    (h.anz hu) (h.anz hu) ?_ ?_ ?_ ?_ w
  · rw [←sq,a_sq]
  · rw [a_sq,h.base_det]; field_simp [h.knz]
  · rw [a_sq,h.base_det]; field_simp [h.knz]
  · rw [mul_div_cancel₀ _ (mul_ne_zero h.knz hu)]
    simpa [baseB,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,sq,baseX] using h.pq_sq

end TruthMines.StrictStability
end

-- Folding
/-! Exact folding with squared scale, by the four-trace recursion. -/

noncomputable section

namespace TruthMines.StrictStability

open Matrix

def pad : Bool → Word → Word
  | _, [] => []
  | b, a::w => b :: a :: pad (!b) w

@[simp] theorem length_pad (b : Bool) (w : Word) : (pad b w).length = 2*w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => simp [pad,ih]; omega

theorem pad_append (b : Bool) (v w : Word) :
    pad b (v++w) = pad b v ++ pad (if Even v.length then b else !b) w := by
  induction v generalizing b with
  | nil => simp [pad]
  | cons a v ih =>
    simp [pad,ih,Nat.even_add_one]
    by_cases he : Even v.length <;> simp [←Nat.not_even_iff_odd,he]

theorem step_trans (K : ℤ) (u : ℂ) : (stepM K u false)ᵀ = stepM K u true := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stepM,spin]

theorem rot_conj (A : Mat₂) : A * rotJ * Aᵀ = A.det • rotJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotJ,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def foldedD (K : ℤ) (u : ℂ) :=
  stepM K u false * baseB K u * stepM K u true

theorem folded_symm (K : ℤ) (u : ℂ) : (foldedD K u)ᵀ = foldedD K u := by
  unfold foldedD
  rw [←step_trans,transpose_mul,transpose_mul,transpose_transpose,baseB_symm,mul_assoc]

namespace Small

variable {K : ℤ} {u : ℂ} (h : Small K u)
include h

theorem folded_det :
    (foldedD K u).det = 2*u*((2-K:ℂ)*u)*(2*u) := by
  rw [foldedD,det_mul,det_mul,h.step_det,h.step_det,h.base_det]

theorem folded_trace :
    (foldedD K u * baseB K u).trace = baseX K (2*u^2) := by
  have he : (foldedD K u * baseB K u).trace =
      (diagP K u^2 + diagQ K u^2)^2 - 2*(diagP K u * diagQ K u)^2 +
        2*skewA K u^2*(diagP K u * diagQ K u) := by
    simp only [foldedD,stepM,baseB,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.of_apply,cons_val_zero,cons_val_one,spin,Bool.false_eq_true,ite_false,ite_true,
      Int.cast_neg,Int.cast_one]
    ring
  rw [he,h.pq_sq,h.pq,a_sq]
  unfold baseX
  rcases h.typeK with rfl|rfl|rfl <;> push_cast <;> ring

theorem folded_block (a : Bool) :
    stepM K u false * stepM K u a * stepM K u true =
      twist (foldedD K u) (skewA K u * (2*u)) a := by
  conv_lhs => arg 1; arg 2; rw [step_twist]
  have hr := rot_conj (stepM K u false)
  rw [step_trans,h.step_det] at hr
  unfold twist foldedD
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hr,smul_smul,mul_assoc (spin a:ℂ)]

theorem pad_run (w : Word) (hw : Even w.length) :
    runM K u (pad false w) =
    blocks (fun i j => twist (foldedD K u) (skewA K u * (2*u)) i *
      twist (baseB K u) (skewA K u) j) w := by
  induction w using blocks.induct with
  | case1 i j w ih =>
    have hh : Even w.length := by simpa [Nat.even_add_one] using hw
    simp only [pad,Bool.not_false,Bool.not_true,run_cons,blocks,ih hh]
    rw [←mul_assoc,←mul_assoc,←mul_assoc,h.folded_block,step_twist K u j]
  | case2 w hn =>
    match w with
    | [] => rfl
    | [a] => simp at hw
    | i::j::w => exact (hn i j w rfl).elim

theorem pad_trace (hu : u ≠ 0) (w : Word) (hw : Even w.length) :
    (runM K u (pad false w)).trace = codeTrace K (2*u^2) w := by
  rw [h.pad_run w hw]
  refine alternating_trace _ _ _ _ _ _ _ (folded_symm K u) (baseB_symm K u)
    (mul_ne_zero (h.anz hu) (by exact mul_ne_zero two_ne_zero hu)) (h.anz hu) ?_ ?_ ?_ ?_ w
  · linear_combination 2*u * a_sq K u
  · rw [mul_pow,a_sq,h.folded_det]; field_simp [h.knz]
  · rw [a_sq,h.base_det]; field_simp [h.knz]
  · rw [mul_div_cancel₀ _ (mul_ne_zero h.knz (by exact mul_ne_zero two_ne_zero (pow_ne_zero _ hu)))]
    exact h.folded_trace

theorem trace_fold (hu : u ≠ 0) (h' : Small K (2*u^2)) (w : Word) (hw : Even w.length) :
    (runM K u (pad false w)).trace = (runM K (2*u^2) w).trace :=
  (h.pad_trace hu w hw).trans (h'.trace_code (mul_ne_zero two_ne_zero (pow_ne_zero _ hu)) w hw).symm

end Small

end TruthMines.StrictStability
end

-- Reading
/-!
Finite-precision semantics for a word at a specified displacement from
the singularity. An interval beginning at offset x reads at x+1,x+2,…
-/

noncomputable section

namespace TruthMines.StrictStability

def Sees (n : ℕ) (b : ℕ → Bool) (x : Z) (a : Bool) :=
  ∀ ⦃j : ℕ⦄, j < n → ∀ ⦃e⦄, Dir j e x → a = (b j ^^ e)

def Spells (n : ℕ) (b : ℕ → Bool) : Z → Word → Prop
  | _, [] => True
  | x, a::w => Sees n b (x+1) a ∧ Spells n b (x+1) w

def Legal (n : ℕ) (w : Word) := ∃ x b, Spells n b x w

variable {n : ℕ} {b : ℕ → Bool} {x : Z} {v w : Word} {a e : Bool}

theorem spells_append (n : ℕ) (b : ℕ → Bool) (x : Z) (v w : Word) :
    Spells n b x (v++w) ↔ Spells n b x v ∧ Spells n b (x+v.length) w := by
  induction v generalizing x with
  | nil => simp [Spells]
  | cons a v ih =>
    rw [List.cons_append,Spells,ih,Spells,and_assoc,List.length_cons,Nat.cast_succ]
    rw [show x+1+v.length = x+(v.length+1) by ring]

theorem Legal.sub (h : Legal n (v++w)) : Legal n v ∧ Legal n w := by
  obtain ⟨x,b,h⟩ := h
  obtain ⟨h₁,h₂⟩ := (spells_append _ _ _ _ _).mp h
  exact ⟨⟨_,_,h₁⟩,⟨_,_,h₂⟩⟩

theorem legal_nil (n : ℕ) : Legal n [] := ⟨0,fun _ => false,trivial⟩

theorem legal_zero (w : Word) : Legal 0 w := by
  have he (v : Word) (x : Z) : Spells 0 (fun _ => false) x v := by
    induction v generalizing x with
    | nil => trivial
    | cons a t ih => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,ih _⟩
  exact ⟨0,_,he w 0⟩

theorem shift_parity (x : Z) : (∃ y, x = 2*y) ∨ ∃ y, x+1 = 2*y := by
  obtain ⟨y,hy⟩ := Near.appr 1 x
  have hh := x.appr_lt 1
  norm_num at hy hh
  generalize he : x.appr 1 = k at hy hh
  interval_cases k
  · left; exact ⟨y,by simpa using hy⟩
  right
  exact ⟨y+1,by push_cast at hy; linear_combination hy⟩

theorem odd_dir (x : Z) : ∃ e, Dir 0 e (2*x+1) := by
  rcases shift_parity x with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨false,t,by simp; linear_combination 2*ht⟩
  · exact ⟨true,t,by simp; linear_combination 2*ht⟩

theorem odd_next (h : Dir 0 e (2*x+1)) : Dir 0 (!e) (2*(x+1)+1) := by
  obtain ⟨t,ht⟩ := h.form
  cases e
  · exact ⟨t+1,by simp at ht ⊢; linear_combination ht⟩
  exact ⟨t,by simp at ht ⊢; linear_combination ht⟩

theorem sees_double : Sees (n+1) b (2*x) a ↔ Sees n (fun j => b (j+1)) x a := by
  constructor
  · intro h j hj e he
    apply h (show j+1 < n+1 by omega)
    obtain ⟨t,ht⟩ := he.form
    rw [ht,show (2:Z) * (2^j * (sgn e + 4*t)) = 2^(j+1) * (sgn e + 4*t) by ring]
    exact Dir.of_form _ _ _
  · intro h j hj e he
    cases j with
    | zero =>
      exact (he.strict (Near.zero.mpr (by simp))).elim
    | succ j =>
      apply h (show j < n by omega)
      obtain ⟨t,ht⟩ := he.form
      rw [pow_succ',mul_assoc] at ht
      rw [mul_left_cancel₀ (by norm_num : (2:Z) ≠ 0) ht]
      exact Dir.of_form _ _ _

theorem sees_odd (h : Dir 0 e (2*x+1)) :
    Sees (n+1) b (2*x+1) a ↔ a = (b 0 ^^ e) := by
  refine ⟨fun hh => hh (Nat.succ_pos _) h,?_⟩
  intro hh j _ f hf
  obtain ⟨rfl,rfl⟩ := h.unique hf
  exact hh

theorem spells_pad (h : Dir 0 e (2*x+1)) (ha : a = (b 0 ^^ e))
    (v : Word) (hv : Spells n (fun j => b (j+1)) x v) :
    Spells (n+1) b (2*x) (pad a v) := by
  induction v generalizing x a e with
  | nil => trivial
  | cons i v ih =>
    rw [pad,Spells,Spells,show (2:Z)*x+1+1 = 2*(x+1) by ring,sees_double]
    exact ⟨(sees_odd h).mpr ha,hv.1,ih (odd_next h) (by simp [ha]) hv.2⟩

theorem Legal.pad (h : Legal n v) (a : Bool) : Legal (n+1) (pad a v) := by
  obtain ⟨x,b,h⟩ := h
  obtain ⟨e,he⟩ := odd_dir x
  let c : ℕ → Bool := fun i => match i with
    | 0 => a ^^ e
    | j+1 => b j
  exact ⟨2*x,c,spells_pad he (b := c) (by simp [c]) v h⟩

theorem spells_unpad (h : Dir 0 e (2*x+1)) (ha : a = (b 0 ^^ e))
    (w : Word) (hw : Even w.length) (hh : Spells (n+1) b (2*x) w) :
    ∃ v, w = pad a v ∧ Spells n (fun j => b (j+1)) x v := by
  induction w using blocks.induct generalizing x a e with
  | case1 i j w ih =>
    rw [Spells,Spells,show (2:Z)*x+1+1 = 2*(x+1) by ring,sees_double] at hh
    have hi := ((sees_odd h).mp hh.1).trans ha.symm
    obtain ⟨v,hv,ht⟩ := ih (x := x+1) (a := !a) (odd_next h) (by simp [ha])
      (by simpa [Nat.even_add_one] using hw) hh.2.2
    exact ⟨j::v,by rw [pad,hi,hv],hh.2.1,ht⟩
  | case2 w hn =>
    match w with
    | [] => exact ⟨[],rfl,trivial⟩
    | [a] => simp at hw
    | i::j::w => exact (hn i j w rfl).elim

end TruthMines.StrictStability
end

-- Packets
/-! A packet fills in the unobserved letters on every wire of a single
edge. The set of packets is finite and independent of the period. -/

noncomputable section

namespace TruthMines.StrictStability

variable {E I : Type} (D : Device E I)

abbrev Packet := Σ e : E, (i : I) → List.Vector Bool (D.speed e i - 1)

def portion (p : Packet D) (i : I) : Word := (p.2 i).val ++ [D.out p.1 i]

@[simp] theorem portion_length (p : Packet D) (i : I) :
    (portion D p i).length = D.speed p.1 i := by
  rw [portion,List.length_append,(p.2 i).property]
  have := D.positive p.1 i
  simp; omega

def tape (w : List (Packet D)) (i : I) : Word := w.flatMap (fun p => portion D p i)

@[simp] theorem tape_nil (i : I) : tape D [] i = [] := rfl
@[simp] theorem tape_cons (p : Packet D) (w : List (Packet D)) (i : I) :
    tape D (p::w) i = portion D p i ++ tape D w i := List.flatMap_cons
@[simp] theorem tape_append (u v : List (Packet D)) (i : I) :
    tape D (u++v) i = tape D u i ++ tape D v i := List.flatMap_append

theorem tape_length (w : List (Packet D)) (i : I) : w.length ≤ (tape D w i).length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [tape_cons,List.length_append,portion_length,List.length_cons]
    have := D.positive p.1 i
    omega

theorem tape_ne {w : List (Packet D)} (hw : w ≠ []) (i : I) : tape D w i ≠ [] :=
  List.length_pos_iff.mp ((List.length_pos_iff.mpr hw).trans_le (tape_length D w i))

theorem tape_infix {v w : List (Packet D)} (h : v <:+: w) (i : I) :
    tape D v i <:+: tape D w i := by
  obtain ⟨p,t,rfl⟩ := h
  rw [tape_append,tape_append]
  exact List.infix_append _ _ _

def admissibleEdge (M r : ℕ) (d : Bool) (e : E) :=
  D.src e = d ∧ D.allow e (2^M ∣ r+1) (¬2 ∣ r+1)

def Walk (M : ℕ) : ℕ → Bool → List (Packet D) → Prop
  | _,_,[] => True
  | r,d,p::w => admissibleEdge D M r d p.1 ∧ Walk M (r+1) (D.dst p.1) w

def finish : Bool → List (Packet D) → Bool
  | d,[] => d
  | _,p::w => finish (D.dst p.1) w

theorem finish_append (d : Bool) (v w : List (Packet D)) :
    finish D d (v++w) = finish D (finish D d v) w := by
  induction v generalizing d with
  | nil => rfl
  | cons p v ih => exact ih _

theorem walk_append (M r : ℕ) (d : Bool) (v w : List (Packet D)) :
    Walk D M r d (v++w) ↔
      Walk D M r d v ∧ Walk D M (r+v.length) (finish D d v) w := by
  induction v generalizing r d with
  | nil => simp [Walk,finish]
  | cons p v ih =>
    rw [List.cons_append,Walk,ih,Walk,and_assoc,finish,List.length_cons,
      show r+1+v.length = r+(v.length+1) by omega]

theorem walk_infix {M r : ℕ} {d : Bool} {v w : List (Packet D)} (hw : Walk D M r d w)
    (hi : v <:+: w) : ∃ a b, Walk D M a b v := by
  obtain ⟨p,t,rfl⟩ := hi
  exact ⟨_,_,((walk_append _ _ _ _ _ _).mp ((walk_append _ _ _ _ _ _).mp hw).1).2⟩

theorem test_mod {M r a : ℕ} (hm : 0 < M) (h : r ≡ a [MOD 2^M]) (d : Bool) (e : E) :
    admissibleEdge D M r d e ↔ admissibleEdge D M a d e := by
  have he := h.add_right 1
  have h₁ : 2^M ∣ r+1 ↔ 2^M ∣ a+1 := he.dvd_iff (dvd_refl _)
  have h₂ : 2 ∣ r+1 ↔ 2 ∣ a+1 := he.dvd_iff (dvd_pow_self _ hm.ne')
  simp only [admissibleEdge,h₁,h₂]

theorem walk_mod {M r a : ℕ} (hm : 0 < M) (h : r ≡ a [MOD 2^M]) (d : Bool)
    (w : List (Packet D)) : Walk D M r d w ↔ Walk D M a d w := by
  induction w generalizing r a d with
  | nil => rfl
  | cons p w ih => rw [Walk,Walk,test_mod D hm h,ih (h.add_right 1)]

end TruthMines.StrictStability
end

-- Alignment
/-! Rounding the endpoints of a long wire interval inward to complete
packets discards at most two packets' worth of letters. -/

noncomputable section

namespace TruthMines.StrictStability

theorem shorter_prefix {α : Type} {a b c d : List α} (h : a++b=c++d)
    (hl : a.length ≤ c.length) : a <+: c := by
  have he := congrArg (List.take a.length) h
  rw [List.take_left,List.take_append_of_le_length hl] at he
  exact List.prefix_iff_eq_take.mpr he

variable {E I : Type} (D : Device E I)

theorem speed_bound [Finite E] (i : I) : ∃ K : ℕ, 0 < K ∧ ∀ e, D.speed e i ≤ K := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun e => D.speed e i)).bddAbove
  exact ⟨K+1,by omega,fun e => (hK (Set.mem_range_self e)).trans (Nat.le_succ _)⟩

theorem tape_cap {K : ℕ} {i : I} (hc : ∀ e, D.speed e i ≤ K) (w : List (Packet D)) :
    (tape D w i).length ≤ w.length*K := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [tape_cons,List.length_append,portion_length,List.length_cons,Nat.succ_mul]
    have := hc p.1
    omega

theorem round_start {K : ℕ} {i : I} (hc : ∀ e, D.speed e i ≤ K)
    (w : List (Packet D)) (n : ℕ) (hn : n ≤ (tape D w i).length) :
    ∃ p v : List (Packet D), w = p++v ∧ n ≤ (tape D p i).length ∧
      (tape D p i).length ≤ n+K := by
  induction w generalizing n with
  | nil => exact ⟨[],[],rfl,hn,Nat.zero_le _⟩
  | cons p w ih =>
    by_cases h : n ≤ D.speed p.1 i
    · exact ⟨[p],w,rfl,by simpa using h,by simp; have := hc p.1; omega⟩
    rw [tape_cons,List.length_append,portion_length] at hn
    obtain ⟨u,v,rfl,hl,hr⟩ := ih (n-D.speed p.1 i) (by omega)
    exact ⟨p::u,v,rfl,by simp; omega,by simp; omega⟩

theorem align_tape {K : ℕ} {i : I} (hk : 0 < K) (hc : ∀ e, D.speed e i ≤ K)
    {w : List (Packet D)} {u : Word} (hu : u <:+: tape D w i)
    (N : ℕ) (hn : N*K + K ≤ u.length) :
    ∃ v : List (Packet D), v <:+: w ∧ N ≤ v.length ∧ tape D v i <:+: u := by
  obtain ⟨p,t,he⟩ := hu
  obtain ⟨q,r,rfl,hq,hl⟩ := round_start D hc w p.length (by rw [←he]; simp)
  rw [List.append_assoc,tape_append] at he
  obtain ⟨a,ha⟩ := shorter_prefix he hq
  rw [←ha,List.append_assoc] at he
  have eq := List.append_cancel_left he
  rw [←ha,List.length_append] at hl
  have hh := congrArg List.length eq
  rw [List.length_append,List.length_append] at hh
  have hr : N ≤ r.length := by
    have := tape_cap D hc r
    exact le_of_mul_le_mul_right (by omega : N*K ≤ r.length*K) hk
  let v := r.take N
  have hv : v.length = N := by simp [v,hr]
  have hi : v <+: r := List.take_prefix _ _
  obtain ⟨b,hb⟩ := hi
  rw [←hb,tape_append,←List.append_assoc] at eq
  have hc' := tape_cap D hc v
  rw [hv] at hc'
  obtain ⟨z,hz⟩ := shorter_prefix eq.symm (by rw [List.length_append]; omega)
  exact ⟨v,⟨q,b,by rw [List.append_assoc,hb]⟩,hv.ge,⟨a,z,hz⟩⟩

end TruthMines.StrictStability
end

-- RootSets
/-! The two signs of a low-degree root-of-unity filter. For the negative
sign we use the complement of the n-th roots among the 11n-th roots.
This is the positive-multiplicity replacement in §3 of Du. -/

noncomputable section

namespace TruthMines.StrictStability

open Polynomial

abbrev AC := AlgebraicClosure ℚ

def inc : AC →ₐ[ℚ] ℂ := by
  letI : Algebra.IsAlgebraic ℚ AC := AlgebraicClosure.isAlgebraic ℚ
  exact IsAlgClosed.lift

def roots (n : ℕ) := nthRootsFinset n (1:AC)

def moment (j : ℕ) (s : Multiset AC) : ℂ := (s.map (fun x => (inc x)^j)).sum

theorem map_of_perm {α : Type} (s : Finset α) (f : α → α)
    (hs : ∀ x ∈ s, f x ∈ s) (hi : Set.InjOn f s) : s.val.map f = s.val := by
  classical
  have he : s.image f = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_iff.mpr hi).symm.le
    exact Finset.image_subset_iff.mpr hs
  have hh : (s.val.map f).Nodup := Multiset.Nodup.map_on
    (fun _ hx _ hy heq => hi hx hy heq) s.nodup
  simpa only [Finset.image_val,Multiset.dedup_eq_self.mpr hh] using congrArg Finset.val he

theorem roots_moment {n : ℕ} (hn : 0 < n) (j : ℕ) :
    moment j (roots n).val = if n ∣ j then (n:ℂ) else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AC n
  by_cases hd : n ∣ j
  · rw [if_pos hd]
    change ∑ y ∈ roots n, inc y ^ j = _
    have hh : ∀ y ∈ roots n, inc y ^ j = 1 := by
      intro y hy
      obtain ⟨k,rfl⟩ := hd
      rw [←map_pow,pow_mul,(mem_nthRootsFinset hn _).mp hy,one_pow,map_one]
    rw [Finset.sum_congr rfl hh,Finset.sum_const]
    simp [roots,hx.card_nthRootsFinset]
  rw [if_neg hd]
  have hm : (roots n).val.map (fun y => x*y) = (roots n).val := by
    apply map_of_perm
    · intro y hy
      apply (mem_nthRootsFinset hn _).mpr
      rw [mul_pow,hx.pow_eq_one,(mem_nthRootsFinset hn _).mp hy,one_mul]
    exact (mul_right_injective₀ (hx.ne_zero hn.ne')).injOn
  have he : (inc x ^ j - 1) * moment j (roots n).val = 0 := by
    have hh := congrArg (moment j) hm
    simp only [moment,Multiset.map_map,Function.comp_def,map_mul,mul_pow,
      Multiset.sum_map_mul_left] at hh
    rw [sub_mul,one_mul,sub_eq_zero]
    exact hh
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by
    rw [←map_pow]
    intro heq
    apply hd
    exact (hx.pow_eq_one_iff_dvd _).mp (inc.injective (heq.trans (map_one inc).symm))))

def positiveRoots (n : ℕ) := (roots n).val

open scoped Classical in
def negativeRoots (n : ℕ) := (roots (11*n) \ roots n).val

theorem complementary {n : ℕ} (hn : 0 < n) :
    negativeRoots n + positiveRoots n = positiveRoots (11*n) := by
  classical
  have hs : roots n ⊆ roots (11*n) := by
    intro x hx
    apply (mem_nthRootsFinset (by omega : 0 < 11*n) _).mpr
    rw [mul_comm,pow_mul,(mem_nthRootsFinset hn _).mp hx,one_pow]
  unfold negativeRoots positiveRoots
  rw [Finset.sdiff_val,tsub_add_cancel_of_le]
  exact Finset.val_le_iff.mpr hs

theorem moment_add (j : ℕ) (s t : Multiset AC) :
    moment j (s+t) = moment j s + moment j t := by simp [moment]

theorem moment_copies (j n : ℕ) (s : Multiset AC) :
    moment j (n • s) = n * moment j s := by
  simp only [moment,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]

theorem negative_moment {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hj' : j ≤ 8) :
    moment j (negativeRoots n) = -(if n ∣ j then (n:ℂ) else 0) := by
  have h := congrArg (moment j) (complementary hn)
  have he : ¬ 11*n ∣ j := fun hd => by have := Nat.le_of_dvd hj hd; omega
  rw [moment_add,positiveRoots,positiveRoots,roots_moment hn,roots_moment (by omega),if_neg he] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Injective on each odd order subgroup of roots of unity. -/
def Reindexes (f : AC → AC) : Prop :=
  ∀ n : ℕ, Odd n → ∀ x y, x^n = 1 → y^n = 1 → f x = f y → x = y

theorem Reindexes.square : Reindexes (fun x => x^2) := by
  rintro _ ⟨k,rfl⟩ x y hx hy he
  change x^2 = y^2 at he
  calc x = (x^2)^(k+1) := by rw [←pow_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ,hx,one_mul]
       _ = (y^2)^(k+1) := by rw [he]
       _ = y := by rw [←pow_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ,hy,one_mul]

theorem stable_roots {f : AC → AC} (h : Reindexes f)
    (hp : ∀ x n, x^(n:ℕ) = 1 → (f x)^n = 1) {n : ℕ} (hn : Odd n) :
    (positiveRoots n).map f = positiveRoots n ∧ (negativeRoots n).map f = negativeRoots n := by
  have aux (r : ℕ) (hr : Odd r) : (positiveRoots r).map f = positiveRoots r := by
    have hpos : 0 < r := by obtain ⟨k,hk⟩ := hr; omega
    apply map_of_perm
    · intro y hy
      exact (mem_nthRootsFinset hpos _).mpr (hp y _ ((mem_nthRootsFinset hpos _).mp hy))
    intro x hx y hy
    exact h r hr x y ((mem_nthRootsFinset hpos _).mp hx) ((mem_nthRootsFinset hpos _).mp hy)
  refine ⟨aux _ hn, add_right_cancel (b := positiveRoots n) ?_⟩
  rw [←aux _ hn,←Multiset.map_add,complementary (by obtain ⟨k,hk⟩ := hn; omega),
    aux _ ((by decide : Odd 11).mul hn),aux _ hn,complementary (by obtain ⟨k,hk⟩ := hn; omega)]

theorem positive_unit {n : ℕ} (hn : 0 < n) (x : AC) (hx : x ∈ positiveRoots n) :
    ‖inc x‖ = 1 := by
  exact Complex.norm_eq_one_of_pow_eq_one
    (by rw [←map_pow,(mem_nthRootsFinset hn _).mp hx,map_one]) hn.ne'

theorem negative_unit {n : ℕ} (hn : 0 < n) (x : AC) (hx : x ∈ negativeRoots n) :
    ‖inc x‖ = 1 := by
  apply positive_unit (by omega : 0 < 11*n)
  rw [←complementary hn,Multiset.mem_add]
  exact .inl hx

end TruthMines.StrictStability
end

-- Spectrum
/-!
The multiplicity pattern is the filter (6) of Yuxuan Du, with H = 105.
The odd orders keep the full spectrum invariant under squaring.
-/

noncomputable section

namespace TruthMines.StrictStability

def plusSet : Multiset AC :=
  105 • positiveRoots 1 + 70 • negativeRoots 3 + 21 • negativeRoots 5 + 15 • negativeRoots 7

def minusSet : Multiset AC :=
  105 • negativeRoots 1 + 70 • positiveRoots 3 + 21 • positiveRoots 5 + 15 • positiveRoots 7

abbrev Sample := ℤ × AC

def spectrumData : Multiset Sample :=
  4 • (plusSet.map (Prod.mk 1)) + 5 • (minusSet.map (Prod.mk 2)) +
    2 • (plusSet.map (Prod.mk 3))

theorem spectrum_exists : ∃ S : Multiset Sample, S = spectrumData := ⟨_,rfl⟩
def spectrum := Classical.choose spectrum_exists
theorem spectrum_eq : spectrum = spectrumData := Classical.choose_spec spectrum_exists

set_option maxRecDepth 8192 in
theorem spectrum_mem {e : Sample} (h : e ∈ spectrum) :
    admissible e.1 ∧ ‖inc e.2‖ = 1 := by
  have hp (x : AC) (hx : x ∈ plusSet) : ‖inc x‖ = 1 := by
    norm_num only [plusSet,Multiset.mem_add,Multiset.mem_nsmul,Ne,not_false_eq_true,
      true_and,OfNat.ofNat_ne_zero] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · exact positive_unit (by decide : 0 < 1) x hx
    · exact negative_unit (by decide : 0 < 3) x hx
    · exact negative_unit (by decide : 0 < 5) x hx
    · exact negative_unit (by decide : 0 < 7) x hx
  have hn (x : AC) (hx : x ∈ minusSet) : ‖inc x‖ = 1 := by
    norm_num only [minusSet,Multiset.mem_add,Multiset.mem_nsmul,Ne,not_false_eq_true,
      true_and,OfNat.ofNat_ne_zero] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · exact negative_unit (by decide : 0 < 1) x hx
    · exact positive_unit (by decide : 0 < 3) x hx
    · exact positive_unit (by decide : 0 < 5) x hx
    · exact positive_unit (by decide : 0 < 7) x hx
  simp only [spectrum_eq,spectrumData,Multiset.mem_add,Multiset.mem_nsmul,Multiset.mem_map] at h
  rcases h with (⟨_,x,hx,rfl⟩|⟨_,x,hx,rfl⟩)|⟨_,x,hx,rfl⟩
  all_goals dsimp only
  · exact ⟨Or.inl rfl,hp x (by assumption)⟩
  · exact ⟨Or.inr (Or.inl rfl),hn x (by assumption)⟩
  · exact ⟨Or.inr (Or.inr rfl),hp x (by assumption)⟩

def replaceRoot (f : AC → AC) (e : Sample) : Sample := (e.1,f e.2)

theorem spectrum_stable {f : AC → AC} (h : Reindexes f)
    (hp : ∀ x n, x^(n:ℕ) = 1 → (f x)^n = 1) :
    spectrum.map (replaceRoot f) = spectrum := by
  have h₁ := stable_roots h hp (by decide : Odd 1)
  have h₃ := stable_roots h hp (by decide : Odd 3)
  have h₅ := stable_roots h hp (by decide : Odd 5)
  have h₇ := stable_roots h hp (by decide : Odd 7)
  have he : plusSet.map f = plusSet ∧ minusSet.map f = minusSet := by
    simp only [plusSet,minusSet,Multiset.map_add,Multiset.map_nsmul,
      h₁.1,h₁.2,h₃.1,h₃.2,h₅.1,h₅.2,h₇.1,h₇.2,and_self]
  have aux (s : Multiset AC) (K : ℤ) (hs : s.map f = s) :
      (s.map (Prod.mk K)).map (replaceRoot f) = s.map (Prod.mk K) := by
    simpa only [Multiset.map_map,Function.comp_def,replaceRoot] using congrArg (Multiset.map (Prod.mk K)) hs
  simp only [spectrum_eq,spectrumData,Multiset.map_add,Multiset.map_nsmul,aux _ 1 he.1,aux _ 2 he.2,aux _ 3 he.1]

theorem spectrum_square : spectrum.map (replaceRoot (fun x => x^2)) = spectrum := by
  apply spectrum_stable Reindexes.square
  intro x n hx
  rw [pow_right_comm,hx,one_pow]

def mult (j : ℕ) : ℂ :=
  if j = 3 ∨ j = 6 then -1 else if j = 5 ∨ j = 7 then 0 else 1

theorem moments {j : ℕ} (hj : 0 < j) (hj' : j ≤ 8) :
    moment j plusSet = 105 * mult j ∧ moment j minusSet = -(105 * mult j) := by
  have hm (n : ℕ) (hn : 0 < n) :
      moment j (positiveRoots n) = if n ∣ j then (n:ℂ) else 0 := roots_moment hn j
  simp only [plusSet,minusSet,moment_add,moment_copies,
    hm 1 (by decide),hm 3 (by decide),hm 5 (by decide),hm 7 (by decide),
    negative_moment (by decide : 0 < 1) hj hj',negative_moment (by decide : 0 < 3) hj hj',
    negative_moment (by decide : 0 < 5) hj hj',negative_moment (by decide : 0 < 7) hj hj']
  interval_cases j <;> norm_num [mult]

end TruthMines.StrictStability
end

-- Windows
/-! A local version of Du's Table 1. The corrections to the two longer
potentials charge excluded cases at the first bit of each conflict.
Consequently the inequalities can be summed on arbitrary open intervals.
-/

section

namespace TruthMines.StrictStability

def hit (w : Word) (i : ℕ) : Bool := w[i]? == w[i+2]?

def pairHit (w : Word) (d : ℕ) : Bool := hit w 0 && hit w d

def flatHit (w : Word) : Bool :=
  !hit w 1 && !hit w 3 && !hit w 5 && (hit w 0 == hit w 2) && (hit w 0 == hit w 4)

def lastHit (w : Word) : Bool := pairHit w 5 || flatHit w

def fault (w : Word) : Bool := pairHit w 1 || pairHit w 3 || lastHit w

def mark (b : Bool) : ℤ := if b then 1 else 0

def pot3 (w : Word) := 4 * spin (w[0]?.getD false) * spin (w[1]?.getD false)
def pot4 (w : Word) := 8 * mark (hit w 0)

def codeD (w : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * codeD w n + if hit w n then 1 else 0

def aux6 : ℕ → ℤ
  | 0 | 1 => 8
  | 8 | 9 => 34
  | 10 => 42
  | _ => 0

def aux8 : ℕ → ℤ
  | 0 | 1 => 8
  | 8 | 20 | 21 => 30
  | 10 | 16 | 17 => 22
  | 32 | 33 => 169
  | 34 => 161
  | 40 => 291
  | 42 => 299
  | _ => 0

def carry (w : Word) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => carry w.tail d n + (n+1 : ℤ) * mark (pairHit w d)

def pot6 (w : Word) := -aux6 (codeD w 4) + 100000 * carry w 1 4

def pot8 (w : Word) := aux8 (codeD w 6) + 100000 * (carry w 1 5 + carry w 3 3)

def goodWindow (a : Bool) (t : Word) : Prop :=
  let w := a::t
  let j := Jet.mix a t
  j.a0 = 0 ∧ j.a1 = 0 ∧ j.a2 = 0 ∧
  -j.a3 = 1680 * (pot3 t - pot3 w) ∧
  j.a4 = 3360 * (pot4 t - pot4 w - 32 * mark (pairHit w 1)) ∧
  -j.a6 ≤ 13440 * (pot6 t - pot6 w - 32 * mark (pairHit w 3)
    + 1000000 * mark (pairHit w 1)) ∧
  j.a8 ≤ 53760 * (pot8 t - pot8 w - 8 * mark (lastHit w)
    + 1000000 * (mark (pairHit w 1) + mark (pairHit w 3)))

instance (a : Bool) (t : Word) : Decidable (goodWindow a t) := by
  unfold goodWindow
  dsimp only
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem batch0 :
    ∀ e f g h i : Bool, goodWindow false [false,false,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch1 :
    ∀ e f g h i : Bool, goodWindow false [false,false,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch2 :
    ∀ e f g h i : Bool, goodWindow false [false,true,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch3 :
    ∀ e f g h i : Bool, goodWindow false [false,true,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch4 :
    ∀ e f g h i : Bool, goodWindow false [true,false,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch5 :
    ∀ e f g h i : Bool, goodWindow false [true,false,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch6 :
    ∀ e f g h i : Bool, goodWindow false [true,true,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch7 :
    ∀ e f g h i : Bool, goodWindow false [true,true,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch8 :
    ∀ e f g h i : Bool, goodWindow true [false,false,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch9 :
    ∀ e f g h i : Bool, goodWindow true [false,false,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch10 :
    ∀ e f g h i : Bool, goodWindow true [false,true,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch11 :
    ∀ e f g h i : Bool, goodWindow true [false,true,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch12 :
    ∀ e f g h i : Bool, goodWindow true [true,false,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch13 :
    ∀ e f g h i : Bool, goodWindow true [true,false,true,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch14 :
    ∀ e f g h i : Bool, goodWindow true [true,true,false,e,f,g,h,i] := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem batch15 :
    ∀ e f g h i : Bool, goodWindow true [true,true,true,e,f,g,h,i] := by
  decide +kernel

theorem window_certificate (a b c d e f g h i : Bool) : goodWindow a [b,c,d,e,f,g,h,i] := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact batch0 e f g h i
  · exact batch1 e f g h i
  · exact batch2 e f g h i
  · exact batch3 e f g h i
  · exact batch4 e f g h i
  · exact batch5 e f g h i
  · exact batch6 e f g h i
  · exact batch7 e f g h i
  · exact batch8 e f g h i
  · exact batch9 e f g h i
  · exact batch10 e f g h i
  · exact batch11 e f g h i
  · exact batch12 e f g h i
  · exact batch13 e f g h i
  · exact batch14 e f g h i
  · exact batch15 e f g h i

end TruthMines.StrictStability
end

-- FilterJets
/-! Filtering the Taylor series and identifying the four surviving terms. -/

noncomputable section

namespace TruthMines.StrictStability

def point (s : ℝ) (e : Sample) : ℂ := (s:ℂ)/2 * inc e.2

def cubic (p : Jet) := -(p.a3 : ℝ) / 13440
def quartic (p : Jet) := (p.a4 : ℝ) / 26880
def sextic (p : Jet) := -(p.a6 : ℝ) / 107520
def octic (p : Jet) := (p.a8 : ℝ) / 430080

def jetPoly (s : ℝ) (p : Jet) :=
  cubic p * s^3 + quartic p * s^4 + sextic p * s^6 + octic p * s^8

private def filtered (u : ℂ) (p : Jet) : ℂ :=
  p.a1*u + p.a2*u^2 - p.a3*u^3 + p.a4*u^4 - p.a6*u^6 + p.a8*u^8

private theorem ev_filtered (u : ℂ) (p : Jet) (hp : p.a0 = 0)
    (Z : Multiset AC) (c : ℂ)
    (hm : ∀ i : ℕ, 0 < i → i ≤ 8 → moment i Z = c * mult i) :
    (Z.map (fun x => p.ev (u * inc x))).sum = c * filtered u p := by
  have hh (i : ℕ) (h : 0 < i) (h' : i ≤ 8) :
      (Z.map (fun x => inc x ^ i)).sum = c * mult i := hm i h h'
  have he : (Z.map (fun x => inc x)).sum = c * mult 1 := by
    simpa only [pow_one] using hh 1 (by decide) (by decide)
  simp only [Jet.ev,hp,Int.cast_zero,zero_add,mul_pow,Multiset.sum_map_add,
    Multiset.sum_map_mul_left, he,
    hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),hh 4 (by decide) (by decide),
    hh 5 (by decide) (by decide),hh 6 (by decide) (by decide),hh 7 (by decide) (by decide),
    hh 8 (by decide) (by decide)]
  norm_num [mult,filtered]
  ring

@[simp] theorem local_zero (K : ℤ) (a : Bool) (w : Word) :
    (Jet.localJet K a w).a0 = 0 := by
  have hh (p : Jet) (hp : p.a0 = 1) : p.lg.a0 = 0 := by
    change (1 + (-1) * p.a0) * _ = 0
    rw [hp]
    simp
  change (Jet.diag K).lg.a0 + -2 * (Jet.den K a (Jet.ratio K w)).lg.a0 = 0
  rw [hh _ rfl,hh _ (den_zero _ _ _)]
  simp

private theorem sum_filtered (s : ℝ) (a : Bool) (w : Word) :
    (spectrum.map (fun e => (Jet.localJet e.1 a w).ev (point s e))).sum =
      105 * filtered ((s:ℂ)/2) (Jet.mix a w) := by
  have hp (k : ℤ) := ev_filtered ((s:ℂ)/2) _ (local_zero k a w)
    plusSet 105 (fun _ h h' => (moments h h').1)
  have hn := ev_filtered ((s:ℂ)/2) _ (local_zero 2 a w)
    minusSet (-105) (fun _ h h' => by rw [neg_mul]; exact (moments h h').2)
  simp only [spectrum_eq,spectrumData,point,Multiset.map_add,Multiset.map_nsmul,Multiset.map_map,
    Function.comp_def,Multiset.sum_add,Multiset.sum_nsmul,nsmul_eq_mul,hp,hn]
  simp only [filtered,Jet.mix,Jet.add,Jet.scale]
  push_cast
  ring

theorem filter_jets (s : ℝ) (a : Bool) (w : Word) (hw : goodWindow a w) :
    (spectrum.map (fun e => ((Jet.localJet e.1 a w).ev (point s e)).re)).sum =
      176400 * jetPoly s (Jet.mix a w) := by
  have hh := congrArg Complex.reAddGroupHom (sum_filtered s a w)
  rw [map_multiset_sum,Multiset.map_map] at hh
  refine hh.trans ?_
  have h₁ : (Jet.mix a w).a1 = 0 := hw.2.1
  have h₂ : (Jet.mix a w).a2 = 0 := hw.2.2.1
  change (105 * filtered _ _).re = _
  rw [show (105 * filtered ((s:ℂ)/2) (Jet.mix a w)) =
      (↑(176400 * jetPoly s (Jet.mix a w)):ℂ) by
    unfold filtered jetPoly cubic quartic sextic octic
    rw [h₁,h₂]
    push_cast
    ring]
  exact Complex.ofReal_re _

end TruthMines.StrictStability
end

-- TraceBounds
/-! Uniform comparison of the additive score with the logarithm of the
ordinary trace on nonempty words. -/

noncomputable section

namespace TruthMines.StrictStability

open Matrix

def scan (f : Bool → Word → ℝ) : Word → ℝ
  | [] => 0
  | a::w => f a w + scan f w

def weight (K : ℤ) (u : ℂ) (a : Bool) (w : Word) := (localLog K u a w).re

namespace Small

variable {K : ℤ} {u : ℂ} (h : Small K u)
include h

theorem top_ge (w : Word) : (1/2:ℝ)^w.length ≤ ‖topM K u w‖ := by
  induction w with
  | nil => simp [topM]
  | cons a w ih =>
    rw [h.top_cons,norm_mul,norm_div,List.length_cons,pow_succ']
    refine mul_le_mul ?_ ih (by positivity) (by positivity)
    rw [le_div_iff₀ (norm_pos_iff.mpr h.pnz)]
    have hp : ‖diagP K u‖^2 ≤ 2 := by rw [←norm_pow,p_sq]; exact h.hi
    nlinarith [h.den_lo a (h.slope_le w)]

theorem top_ne (w : Word) : topM K u w ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h.top_ge w))

theorem log_top (w : Word) :
    scan (weight K u) w = 2 * Real.log ‖topM K u w‖ := by
  induction w with
  | nil => simp [scan,topM]
  | cons a w ih =>
    rw [scan,ih,h.top_cons,norm_mul,norm_div,
      Real.log_mul (div_ne_zero (norm_ne_zero_iff.mpr (h.neD a (h.slope_le w)))
        (norm_ne_zero_iff.mpr h.pnz)) (norm_ne_zero_iff.mpr (h.top_ne w)),
      Real.log_div (norm_ne_zero_iff.mpr (h.neD a (h.slope_le w))) (norm_ne_zero_iff.mpr h.pnz)]
    have hp : Real.log ‖squareP K u‖ = 2 * Real.log ‖diagP K u‖ := by
      rw [←p_sq,norm_pow,Real.log_pow]
      norm_num
    simp [weight,localLog,Complex.log_re,hp]
    ring

theorem trace_ratio (w : Word) :
    (runM K u w).trace / topM K u w - 1 =
      (2*u)^w.length / topM K u w ^ 2 -
      K * u / squareP K u * slopeR K u w * slopeR K u w.reverse := by
  have he := h.run_det w
  rw [det_fin_two,h.col,h.row] at he
  rw [trace_fin_two,←show topM K u w = runM K u w 0 0 from rfl,←he,
    ←show topM K u w = runM K u w 0 0 from rfl,←p_sq,←a_sq]
  field_simp [h.top_ne w,h.pnz]
  ring

theorem trace_close (w : Word) (hw : w ≠ []) :
    ‖(runM K u w).trace / topM K u w - 1‖ ≤ 32 * ‖u‖ := by
  rw [h.trace_ratio]
  refine (norm_sub_le _ _).trans ?_
  have h₁ : ‖(2*u)^w.length / topM K u w ^ 2‖ ≤ 8 * ‖u‖ := by
    rw [norm_div,norm_pow,norm_pow,norm_mul]
    norm_num
    calc
      _ ≤ (2 * ‖u‖)^w.length / ((1/2:ℝ)^w.length)^2 := by
        gcongr; exact h.top_ge w
      _ = (8 * ‖u‖)^w.length := by
        rw [pow_right_comm,←div_pow]
        congr 1
        ring
      _ ≤ _ := pow_le_of_le_one (by positivity) (by linarith [h.small])
        (List.length_pos_iff.mpr hw).ne'
  have h₂ : ‖(K:ℂ) * u / squareP K u * slopeR K u w * slopeR K u w.reverse‖ ≤
      24 * ‖u‖ := by
    simp only [norm_mul,norm_div]
    calc
      _ ≤ 3 * ‖u‖ / (1/2) * 2 * 2 := by
        gcongr
        · exact h.typeK.norm
        · exact h.lo
        · exact h.slope_le _
        · exact h.slope_le _
      _ = _ := by ring
  linarith

theorem trace_ne (w : Word) : (runM K u w).trace ≠ 0 := by
  by_cases hw : w = []
  · simp [hw]
  intro h₀
  have ht := h.trace_close w hw
  rw [h₀,zero_div,zero_sub,norm_neg,norm_one] at ht
  linarith [h.small]

theorem log_trace (w : Word) (hw : w ≠ []) :
    |2 * Real.log ‖(runM K u w).trace‖ - scan (weight K u) w| ≤ 128 * ‖u‖ := by
  have he := h.trace_close w hw
  have hl := log_near_one (x := (runM K u w).trace / topM K u w)
    (by linarith [h.small])
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (h.trace_ne w))
    (norm_ne_zero_iff.mpr (h.top_ne w))] at hl
  rw [h.log_top,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Small

end TruthMines.StrictStability
end

-- TraceSeries
/-!
Rationality of the filtered trace series. Work first over the algebraic
closure of the rationals. The four-trace recursion is equivariant, and
the multiset of parameters is invariant, so the scalar coefficient descends.
-/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology Matrix

def traced (s : ℝ) (w : Word) : ℂ :=
  (spectrum.map (fun e => (runM e.1 (point s e) w).trace ^ 2)).prod

def InRange (s : ℝ) := ∀ e ∈ spectrum, Small e.1 (point s e)

theorem eventually_multiset {ι X : Type} {l : Filter X} {P : ι → X → Prop}
    (m : Multiset ι) (h : ∀ i ∈ m, ∀ᶠ x in l, P i x) : ∀ᶠ x in l, ∀ i ∈ m, P i x := by
  classical
  simpa only [Multiset.mem_toFinset] using
    (eventually_all_finset m.toFinset (l := l) (p := P)).mpr
      (fun i hi => h i (Multiset.mem_toFinset.mp hi))

theorem point_lim (e : Sample) : Tendsto (fun s => point s e) (𝓝 0) (𝓝 0) := by
  have hh : ContinuousAt (fun s => point s e) 0 := by unfold point; fun_prop
  simpa [show point 0 e = 0 by simp [point]] using hh.tendsto

theorem eventually_inRange : ∀ᶠ s in 𝓝 (0:ℝ), InRange s := by
  apply eventually_multiset (P := fun e s => Small e.1 (point s e))
  intro e he
  exact (point_lim e).eventually (eventually_small (spectrum_mem he).1)

theorem point_norm {e : Sample} (he : e ∈ spectrum) {s : ℝ} (hs : 0 ≤ s) :
    ‖point s e‖ = s / 2 := by
  simp [point,(spectrum_mem he).2,hs]

theorem point_ne {e : Sample} (he : e ∈ spectrum) {s : ℝ} (hs : 0 < s) : point s e ≠ 0 :=
  norm_pos_iff.mp (by rw [point_norm he hs.le]; positivity)

theorem traced_ne {s : ℝ} (hr : InRange s) (w : Word) : traced s w ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨e,he,h₀⟩ := Multiset.mem_map.mp h
  exact pow_ne_zero 2 ((hr e he).trace_ne w) h₀

theorem traced_fold {s : ℝ} (hs : 0 < s) (hr : InRange s) (hr' : InRange (s^2))
    (w : Word) (hw : Even w.length) :
    traced s (pad false w) = traced (s^2) w := by
  unfold traced
  conv_rhs => rw [←spectrum_square,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro e he
  let f := replaceRoot (fun x => x^2)
  have he' : f e ∈ spectrum := by
    rw [←spectrum_square]
    exact Multiset.mem_map.mpr ⟨e,he,rfl⟩
  have hpt : point (s^2) (f e) = 2 * point s e ^ 2 := by
    simp [point,f,replaceRoot]
    ring
  have h' := hr' _ he'
  change Small e.1 (point (s^2) (f e)) at h'
  rw [hpt] at h'
  change _ = (runM e.1 (point (s^2) (f e)) w).trace ^ 2
  rw [hpt,(hr _ he).trace_fold (point_ne he hs) h' w hw]

def squareCode {F : Type} [Field F] (K : ℤ) (u : F) (w : Word) : F :=
  codeTrace K u (w++w) + 2 * (2*u)^w.length

theorem squareCode_map {F L : Type} [Field F] [Field L] (f : F →+* L)
    (K : ℤ) (u : F) (w : Word) :
    f (squareCode K u w) = squareCode K (f u) w := by
  simp only [squareCode,map_add,codeTrace_map,map_mul,map_pow,
    show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

theorem Small.trace_square {K : ℤ} {u : ℂ} (h : Small K u) (hu : u ≠ 0)
    (w : Word) : (runM K u w).trace ^ 2 = squareCode K u w := by
  have he : Even (w++w).length := by simp [List.length_append]
  rw [squareCode,←h.trace_code hu _ he,run_append,←h.run_det w]
  simp only [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

def algFactor (s : ℚ) (w : Word) (e : Sample) : AC :=
  squareCode e.1 ((s:AC)/2 * e.2) w

theorem alg_fixed (s : ℚ) (w : Word) :
    ∃ r : ℚ, (r:AC) = (spectrum.map (algFactor s w)).prod := by
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro f
  have he : spectrum.map (replaceRoot f) = spectrum := by
    apply spectrum_stable
    · exact fun _ _ _ _ _ _ h => f.injective h
    · intro x n hx
      rw [←map_pow,hx,map_one]
  rw [map_multiset_prod,Multiset.map_map]
  conv_rhs => rw [←he,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro e _
  change f.toRingEquiv.toRingHom (squareCode e.1 ((s:AC)/2 * e.2) w) =
    squareCode e.1 ((s:AC)/2 * f e.2) w
  rw [squareCode_map,map_mul,map_div₀,map_ratCast]
  simp [show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

theorem traced_rational (s : ℚ) (hs : 0 < (s:ℝ)) (hr : InRange (s:ℝ)) (w : Word) :
    ∃ r : ℚ, (r:ℂ) = traced s w := by
  obtain ⟨r,h⟩ := alg_fixed s w
  refine ⟨r,?_⟩
  rw [←map_ratCast inc,h,map_multiset_prod,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro e he
  change inc.toRingHom (squareCode e.1 _ w) = _
  rw [squareCode_map,(hr e he).trace_square (point_ne he hs)]
  simp [point,show inc 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

end TruthMines.StrictStability
end

-- ScalarDescent
/-!
Scalar descent for the translates of a series on the free monoid.

The proof adapts the coefficientwise linear-functional argument in the
Alpöge–Anonymous–Claude proof suite, reading edition module
`P.Elimination.W.WittEliminationScalarDescent`. There the operation
preserved by descent is substitution into a Witt polynomial. Here the
coefficients are indexed by words, and both concatenation actions commute
with the functional. A finite set of complex interpolation equations
therefore gives rational interpolation on exactly the same samples.
-/

noncomputable section

namespace TruthMines.StrictStability

open Matrix Submodule

def FiniteKernel (f : Word → Word → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x y : Word → I → ℂ),
    ∀ u v, f u v = ∑ i, x u i * y v i

theorem FiniteKernel.flip {f : Word → Word → ℂ} (h : FiniteKernel f) :
    FiniteKernel (fun u v => f v u) := by
  obtain ⟨I,hI,x,y,h⟩ := h
  exact ⟨I,hI,y,x,fun u v => by dsimp only; rw [h]; simp [mul_comm]⟩

theorem FiniteKernel.mul {f g : Word → Word → ℂ} (hf : FiniteKernel f)
    (hg : FiniteKernel g) : FiniteKernel (fun u v => f u v * g u v) := by
  obtain ⟨I,hI,x,y,h⟩ := hf
  obtain ⟨J,hJ,p,q,k⟩ := hg
  refine ⟨I × J,inferInstance,fun u i => x u i.1 * p u i.2,
    fun v i => y v i.1 * q v i.2,fun u v => ?_⟩
  dsimp only
  rw [h,k,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem finite_trace (K : ℤ) (u : ℂ) :
    FiniteKernel (fun v w => (runM K u (v++w)).trace) := by
  refine ⟨Fin 2 × Fin 2,inferInstance,fun v i => runM K u v i.1 i.2,
    fun w i => runM K u w i.2 i.1,fun v w => ?_⟩
  dsimp only
  rw [run_append,Fintype.sum_prod_type]
  simp [Matrix.trace,Matrix.mul_apply]

theorem finite_traced (s : ℝ) : FiniteKernel (fun u v => traced s (u++v)) := by
  unfold traced
  generalize spectrum = S
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ _ => 1,fun _ _ => 1,by simp⟩
  | @cons e S ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,sq]
    have he := finite_trace e.1 (point s e)
    exact (he.mul he).mul (by simpa only [sq] using ih)

private theorem projected :
    ∃ ℓ : Module.Dual ℚ ℂ, ∀ q : ℚ, ℓ q = q := by
  let i := Algebra.linearMap ℚ ℂ
  have hi : Function.Injective i := (algebraMap ℚ ℂ).injective
  obtain ⟨ℓ,hℓ⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨ℓ,fun q => DFunLike.congr_fun hℓ q⟩

/-- Descend a relation using one functional at every word, including
the empty word. -/
theorem descend_relation {I : Type} [Fintype I] (r : Word → ℚ) (x : I → Word → ℚ)
    (c : I → ℂ) (h : ∀ w, (r w:ℂ) = ∑ i, c i * (x i w:ℂ)) :
    ∃ d : I → ℚ, ∀ w, r w = ∑ i, d i * x i w := by
  obtain ⟨ℓ,hℓ⟩ := projected
  refine ⟨fun i => ℓ (c i),fun w => ?_⟩
  rw [←hℓ (r w),h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (c i),←Rat.smul_def,map_smul,Rat.smul_def,mul_comm]
  simp

private theorem sample_vectors {I : Type} [Fintype I] (x : Word → I → ℂ) :
    ∃ (U : Type) (_ : Fintype U) (u : U → Word) (z : U), u z = [] ∧
      ∀ w : Word, ∃ d : U → ℂ, ∀ i, x w i = ∑ j, d j * x (u j) i := by
  classical
  obtain ⟨S,hS,hspan⟩ := (fg_span_iff_fg_span_finset_subset (Set.range x)).mp
    (IsNoetherian.noetherian (span ℂ (Set.range x)))
  let T := insert (x []) S
  have ht (i : T) : i.val ∈ Set.range x := by
    rcases Finset.mem_insert.mp i.property with h|h
    · exact ⟨[],h.symm⟩
    exact hS h
  choose v hv using ht
  let u := fun i : T => if i.val = x [] then [] else v i
  have hu (i : T) : x (u i) = i.val := by
    unfold u
    split
    · exact Eq.symm ‹_›
    exact hv _
  refine ⟨T,inferInstance,u,⟨x [],Finset.mem_insert_self _ _⟩,by simp [u],fun w => ?_⟩
  have hh : x w ∈ span ℂ (Set.range (fun i : T => x (u i))) := by
    have he : x w ∈ span ℂ (Set.range x) := subset_span (Set.mem_range_self _)
    rw [hspan] at he
    refine span_mono ?_ he
    intro i hi
    exact ⟨⟨i,Finset.mem_insert_of_mem hi⟩,hu _⟩
  obtain ⟨d,hd⟩ := (mem_span_range_iff_exists_fun ℂ).mp hh
  refine ⟨d,fun i => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hd.symm i

structure Samples (f : Word → Word → ℚ) (U : Type) [Fintype U] where
  word : U → Word
  zero : U
  empty : word zero = []
  expand (w : Word) : ∃ d : U → ℚ, ∀ v, f w v = ∑ i, d i * f (word i) v

theorem samples_exist (f : Word → Word → ℚ)
    (h : FiniteKernel (fun u v => (f u v:ℂ))) :
    ∃ (U : Type) (_ : Fintype U), Nonempty (Samples f U) := by
  obtain ⟨I,hI,x,y,hxy⟩ := h
  obtain ⟨U,hU,u,z,hz,h⟩ := sample_vectors x
  refine ⟨U,hU,⟨u,z,hz,fun w => ?_⟩⟩
  obtain ⟨c,hc⟩ := h w
  refine descend_relation (f w) (fun i => f (u i)) c ?_
  intro v
  simp only [hxy,hc,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end TruthMines.StrictStability
end

-- Interpolation
/-!
Sample both sides of the series. A generalized inverse of the finite
matrix of samples splices two translated matrices. This gives bounds in
both directions with only fixed finite changes of coordinates.
-/

noncomputable section

namespace TruthMines.StrictStability

open Matrix

variable {U V : Type} [Fintype U] [Fintype V]

theorem inner_inverse (M : Matrix U V ℚ) :
    ∃ G : Matrix V U ℚ, M * G * M = M := by
  classical
  let f := M.toLin'
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨a,ha⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm a,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change f (a (f x)) = f x
  have he : a (f x) = g (f.rangeRestrict x) :=
    DFunLike.congr_fun ha (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))

variable {r : Word → ℚ}

structure Interpolator (r : Word → ℚ) (U V : Type) [Fintype U] [Fintype V] where
  rows : Samples (fun u v => r (u++v)) U
  cols : Samples (fun v u => r (u++v)) V

namespace Interpolator

def slice (P : Interpolator r U V) (w : Word) : Matrix U V ℚ :=
  Matrix.of fun i j => r (P.rows.word i ++ w ++ P.cols.word j)

variable (P : Interpolator r U V)

theorem at_zero (w : Word) : P.slice w P.rows.zero P.cols.zero = r w := by
  simp [slice,P.rows.empty,P.cols.empty]

theorem row_mul (u : Word) : ∃ A : Matrix U U ℚ, ∀ v, P.slice (u++v) = A * P.slice v := by
  choose c hc using fun i => P.rows.expand (P.rows.word i ++ u)
  refine ⟨Matrix.of c,fun v => ?_⟩
  ext i j
  simpa only [slice,Matrix.of_apply,Matrix.mul_apply,List.append_assoc] using
    hc i (v++P.cols.word j)

theorem col_mul (v : Word) : ∃ D : Matrix V V ℚ, ∀ u, P.slice (u++v) = P.slice u * D := by
  choose c hc using fun j => P.cols.expand (v ++ P.cols.word j)
  refine ⟨Matrix.of (fun i j => c j i),fun u => ?_⟩
  ext i j
  simpa only [slice,Matrix.of_apply,Matrix.mul_apply,List.append_assoc,mul_comm] using
    hc j (P.rows.word i ++ u)

theorem splice {G : Matrix V U ℚ} (hg : P.slice [] * G * P.slice [] = P.slice [])
    (u v : Word) : P.slice (u++v) = P.slice u * G * P.slice v := by
  obtain ⟨A,hA⟩ := P.row_mul u
  obtain ⟨D,hD⟩ := P.col_mul v
  have ha := hA []
  have hd := hD []
  rw [List.append_nil] at ha
  rw [List.nil_append] at hd
  calc
    _ = A * (P.slice [] * D) := by rw [hA,hd]
    _ = A * ((P.slice [] * G * P.slice []) * D) := by rw [hg]
    _ = _ := by rw [ha,hd]; simp only [Matrix.mul_assoc]

def letters (G : Matrix V U ℚ) (a : Bool) : Matrix U U ℚ := P.slice [a] * G

theorem product [DecidableEq U] {G : Matrix V U ℚ}
    (hg : P.slice [] * G * P.slice [] = P.slice []) (w : Word) (hw : w ≠ []) :
    wordProd (P.letters G) w = P.slice w * G := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [wordProd_cons,letters]
    by_cases he : w = []
    · rw [he,wordProd_nil,mul_one]
    rw [ih he,show a::w = [a]++w from rfl,P.splice hg [a] w]
    simp only [Matrix.mul_assoc]

theorem reconstruct [DecidableEq U] {G : Matrix V U ℚ}
    (hg : P.slice [] * G * P.slice [] = P.slice []) (w : Word) :
    wordProd (P.letters G) w * P.slice [] = P.slice w := by
  by_cases hw : w = []
  · rw [hw,wordProd_nil,Matrix.one_mul]
  rw [P.product hg w hw,←P.splice hg,List.append_nil]

end Interpolator

theorem finite_representation (r : Word → ℚ)
    (h : FiniteKernel (fun u v => (r (u++v):ℂ))) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V),
      Nonempty (Interpolator r U V) := by
  obtain ⟨U,hU,⟨rows⟩⟩ := samples_exist (fun u v => r (u++v)) h
  obtain ⟨V,hV,⟨cols⟩⟩ := samples_exist (fun v u => r (u++v)) h.flip
  exact ⟨U,V,hU,hV,⟨rows,cols⟩⟩

end TruthMines.StrictStability
end

-- Scores
/-!
Comparison of the logarithmic series with a sum along the word.
The constants are independent of its length.
-/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology Asymptotics

def average (s : ℝ) (a : Bool) (w : Word) : ℝ :=
  (spectrum.map (fun e => weight e.1 (point s e) a w)).sum / 210

def energy (s : ℝ) := scan (average s)

theorem sum_bound {ι : Type} (m : Multiset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ m, |f i| ≤ c) : |(m.map f).sum| ≤ m.card * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons i m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ c]
    exact (abs_add_le _ _).trans (add_le_add (h i (by simp)) (ih fun j hj => h _ (by simp [hj])))

theorem log_prod_sq {ι : Type} (m : Multiset ι) (f : ι → ℂ) (h : ∀ i ∈ m, f i ≠ 0) :
    Real.log ‖(m.map fun i => f i ^ 2).prod‖ =
      (m.map (fun i => 2 * Real.log ‖f i‖)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons i m ih =>
    have hn (j) (hj : j ∈ m) := h j (by simp [hj])
    have hh : (m.map (fun j => f j ^ 2)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro he
      obtain ⟨j,hj,h0⟩ := Multiset.mem_map.mp he
      exact pow_ne_zero 2 (hn j hj) h0
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Real.log_mul
      (norm_ne_zero_iff.mpr (pow_ne_zero 2 (h i (by simp)))) (norm_ne_zero_iff.mpr hh),
      norm_pow,Real.log_pow,ih hn,Multiset.map_cons,Multiset.sum_cons]
    norm_num

theorem energy_sum (s : ℝ) (w : Word) :
    210 * energy s w =
      (spectrum.map (fun e => scan (weight e.1 (point s e)) w)).sum := by
  induction w with
  | nil => simp [energy,scan]
  | cons a w ih =>
    change 210 * (average s a w + energy s w) = _
    rw [mul_add,ih]
    simp only [scan,Multiset.sum_map_add,average]
    ring

theorem trace_cost {s : ℝ} (hs : 0 < s) (hr : InRange s) (w : Word) (hw : w ≠ []) :
    |Real.log ‖traced s w‖ - 210 * energy s w| ≤ (spectrum.card:ℝ) * (64*s) := by
  rw [energy_sum,traced,log_prod_sq spectrum (fun e => (runM e.1 (point s e) w).trace)
    (fun e he => (hr e he).trace_ne w),←Multiset.sum_map_sub]
  apply sum_bound
  intro e he
  have hh := (hr e he).log_trace w hw
  rw [point_norm he hs.le] at hh
  linarith

theorem avg_forget {s : ℝ} (hs : 0 < s) (hr : InRange s) (a : Bool) (w t : Word) :
    |average s a (w++t) - average s a w| ≤
      (spectrum.card : ℝ) * s * (4*s)^w.length := by
  unfold average
  rw [←sub_div,←Multiset.sum_map_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 210),
    div_le_iff₀ (by norm_num)]
  refine (sum_bound _ _ (12 * s * (4*s)^w.length) ?_).trans ?_
  swap
  · nlinarith [show 0 ≤ (spectrum.card:ℝ) * s * (4*s)^w.length by positivity]
  intro e he
  have hh := (hr e he).log_forget a w t
  rw [point_norm he hs.le,show 8*(s/2) = 4*s by ring,show 24*(s/2) = 12*s by ring] at hh
  exact hh

theorem bigO_sum {ι : Type} (m : Multiset ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ i ∈ m, f i =O[𝓝 0] g) :
    (fun s => (m.map fun i => f i s).sum) =O[𝓝 0] g := by
  induction m using Multiset.induction_on with
  | empty => exact IsBigO.of_bound 0 (Eventually.of_forall fun s => by simp)
  | @cons i m ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem bigO_point {f : ℂ → ℂ} {n : ℕ} (e : Sample)
    (h : f =O[𝓝 0] fun u => u^n) :
    (fun s => (f (point s e)).re) =O[𝓝 (0:ℝ)] fun s => s^n := by
  have hm : (fun s => point s e) =O[𝓝 (0:ℝ)] (fun s => s) := by
    refine IsBigO.of_bound (‖inc e.2‖/2) (Eventually.of_forall fun s => ?_)
    simp [point]
    exact le_of_eq (by ring)
  have he := (h.comp_tendsto (point_lim e)).trans (hm.pow n)
  obtain ⟨c,hc⟩ := he.bound
  apply IsBigO.of_bound c
  filter_upwards [hc] with s hs
  exact (Complex.abs_re_le_norm _).trans hs

theorem average_expansion (a : Bool) (w : Word) (hw : goodWindow a w) :
    (fun s => average s a w - jetPoly s (Jet.mix a w)) =O[𝓝 0] fun s => s^9 := by
  let f := fun (e : Sample) u => 840 * localLog e.1 u a w - (Jet.localJet e.1 a w).ev u
  have hh := bigO_sum spectrum (fun e s => (f e (point s e)).re) (fun s => s^9)
    (fun e _ => bigO_point e (localLog_fits e.1 a w))
  refine (hh.const_mul_left (1/176400:ℝ)).congr'
    (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  have aux (e : Sample) : (f e (point s e)).re = 840 * weight e.1 (point s e) a w -
      ((Jet.localJet e.1 a w).ev (point s e)).re := by simp [weight,f]
  simp only [aux,Multiset.sum_map_sub,Multiset.sum_map_mul_left,filter_jets s a w hw,average]
  ring

theorem avg_start (a : Bool) : (fun s => average s a []) =O[𝓝 (0:ℝ)] fun s => s := by
  have hh := bigO_sum spectrum (fun e s => 840 * weight e.1 (point s e) a []) (fun s => s)
    (fun e _ => by
      have ho := (localLog_fits e.1 a []).order
      rw [local_zero] at ho
      have he := bigO_point (n := 1) e (by simpa only [pow_one] using ho)
      simpa [weight] using he)
  refine (hh.const_mul_left (1/176400:ℝ)).congr'
    (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  simp only [average,Multiset.sum_map_mul_left]
  ring

end TruthMines.StrictStability
end

-- Uniform
/-! Uniformity at each scale. Only the finitely many windows of
length nine require Taylor expansion. -/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology Asymptotics

theorem nine (a : Bool) (w : Word) (hw : w.length = 8) : goodWindow a w := by
  match w with
  | [b,c,d,e,f,g,h,i] => exact window_certificate a b c d e f g h i
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at hw

theorem uniform_order {ι : Type} [Finite ι] (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ i, f i =O[𝓝 0] g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝 0, ∀ i, |f i s| ≤ B * |g s| := by
  choose c hc using fun i => (h i).bound
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  filter_upwards [eventually_all.mpr hc] with s hs i
  have he : c i ≤ max B 0 := (hB (Set.mem_range_self i)).trans (le_max_left _ _)
  exact (hs i).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

structure Control (C s : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/8
  one : 1 ≤ C
  card : (spectrum.card:ℝ) ≤ C
  range : InRange s
  start (a : Bool) : |average s a []| ≤ C * s
  expansion (a : Bool) (w : Word) (hw : w.length = 8) :
    |average s a w - jetPoly s (Jet.mix a w)| ≤ C * s^9

theorem control_exists :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → Control C s := by
  obtain ⟨A,hA,hA'⟩ := uniform_order (fun a s => average s a []) _ avg_start
  obtain ⟨B,hB,hB'⟩ := uniform_order
    (fun p : Bool × List.Vector Bool 8 => fun s =>
      average s p.1 p.2.val - jetPoly s (Jet.mix p.1 p.2.val)) (fun s => s^9)
    (fun p => average_expansion p.1 p.2.val (nine _ _ p.2.property))
  let C := (spectrum.card:ℝ) + 1 + A + B
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → Control C s := by
    filter_upwards [hA',hB',eventually_inRange,gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)]
      with s ha hb hr hs hp
    have hc : 0 ≤ (spectrum.card:ℝ) := by positivity
    refine ⟨hp,le_of_lt hs,by unfold C; linarith,by unfold C; linarith,hr,?_,?_⟩
    · intro a
      have hh := ha a
      rw [abs_of_pos hp] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hp.le)
    · intro a w hw
      have hh := hb (a,⟨w,hw⟩)
      rw [abs_of_pos (pow_pos hp _)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨C,d/2,by positivity,fun s hs he => h (by rw [Real.dist_eq,sub_zero,abs_of_pos hs]; linarith) hs⟩

namespace Control

variable {C s : ℝ} (h : Control C s)
include h

theorem cpos : 0 < C := lt_of_lt_of_le zero_lt_one h.one

theorem le_one : s ≤ 1 := by linarith [h.small]

theorem forget (a : Bool) (w t : Word) :
    |average s a (w++t) - average s a w| ≤ C * s * (4*s)^w.length := by
  have hs := h.pos
  exact (avg_forget hs h.range a w t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.card hs.le) (by positivity))

theorem local_bound (a : Bool) (w : Word) : |average s a w| ≤ 2*C*s := by
  have he := h.forget a [] w
  simp only [List.nil_append,List.length_nil,pow_zero,mul_one] at he
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp (h.start a)])

theorem order_nine (a : Bool) (w : Word) (hw : 8 ≤ w.length) :
    |average s a w - jetPoly s (Jet.mix a (w.take 8))| ≤ 65537*C*s^9 := by
  have hh : (w.take 8).length = 8 := by simp [hw]
  have he := h.forget a (w.take 8) (w.drop 8)
  rw [List.take_append_drop,hh] at he
  refine (abs_sub_le _ (average s a (w.take 8)) _).trans
    ((add_le_add he (h.expansion a _ hh)).trans ?_)
  exact le_of_eq (by ring)

theorem log_cost (w : Word) (hw : w ≠ []) :
    |Real.log ‖traced s w‖ - 210 * energy s w| ≤ 64*C*s :=
  (trace_cost h.pos h.range w hw).trans (by nlinarith [h.card,h.pos])

theorem fold {D : ℝ} (h' : Control D (s^2)) (w : Word) (hw : Even w.length) :
    |energy s (pad false w) - energy (s^2) w| ≤ (C+D)*s := by
  by_cases hn : w = []
  · rw [hn,pad,energy,energy,scan,scan,sub_self,abs_zero]
    have := h.cpos
    have := h'.cpos
    have := h.pos
    positivity
  have he := h.log_cost (pad false w) (by
    intro ht
    have hh := congrArg List.length ht
    simp at hh
    exact hn hh)
  rw [traced_fold h.pos h.range h'.range w hw] at he
  have he' := h'.log_cost w hn
  have hD := h'.cpos
  have hs := h.pos
  have hC := h.cpos
  have hl := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.le h.le_one
    (by decide : (2:ℕ) ≠ 0)) hD.le
  exact abs_le.mpr (by constructor <;> nlinarith [abs_le.mp he,abs_le.mp he'])

end Control

end TruthMines.StrictStability
end

-- Accounting
/-! Local sums on open words. The error under a cut is bounded without
any dependence on the length of either piece. -/

noncomputable section

namespace TruthMines.StrictStability

def Quasi (f : Word → ℝ) (B : ℝ) : Prop :=
  ∀ v w : Word, |f (v++w) - f v - f w| ≤ B

theorem Quasi.add {f g : Word → ℝ} {a b : ℝ} (hf : Quasi f a) (hg : Quasi g b) :
    Quasi (fun w => f w + g w) (a+b) := by
  intro v w
  dsimp only
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hf v w),abs_le.mp (hg v w)])

theorem Quasi.scale {f : Word → ℝ} {a : ℝ} (hf : Quasi f a) {b : ℝ} (hb : 0 ≤ b) :
    Quasi (fun w => f w * b) (a*b) := by
  intro v w
  dsimp only
  rw [←sub_mul,←sub_mul,abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hf v w) hb

theorem scan_bound (f : Bool → Word → ℝ) (B : ℝ) (h : ∀ a w, |f a w| ≤ B) (w : Word) :
    |scan f w| ≤ w.length * B := by
  induction w with
  | nil => simp [scan]
  | cons a w ih =>
    rw [scan,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
    exact (abs_add_le _ _).trans (add_le_add (h a w) ih)

theorem scan_quasi (f : Bool → Word → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ a v w, |f a (v++w) - f a v| ≤ B * (1/2)^v.length) :
    Quasi (scan f) (2*B) := by
  intro v w
  suffices hh : |scan f (v++w) - scan f v - scan f w| ≤ 2*B*(1-(1/2)^v.length) by
    exact hh.trans (by nlinarith [show 0 ≤ B * (1/2:ℝ)^v.length by positivity])
  induction v with
  | nil => simp [scan]
  | cons a v ih =>
    rw [List.cons_append,scan,scan,List.length_cons,pow_succ]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (h a v w),abs_le.mp ih])

theorem Control.energy_bound {C s : ℝ} (h : Control C s) (w : Word) :
    |energy s w| ≤ w.length * (2*C*s) := scan_bound _ _ h.local_bound w

theorem Control.energy_quasi {C s : ℝ} (h : Control C s) :
    Quasi (energy s) (2*(C*s)) := by
  have hc := h.cpos
  have hs := h.pos
  apply scan_quasi _ _ (by positivity)
  intro a v w
  refine (h.forget a v w).trans ?_
  gcongr
  linarith [h.small]

def full (f : Bool → Word → ℝ) (a : Bool) (v : Word) :=
  if 8 ≤ v.length then f a (v.take 8) else 0

def total (f : Bool → Word → ℝ) := scan (full f)

@[simp] theorem total_nil (f : Bool → Word → ℝ) : total f [] = 0 := rfl
theorem total_cons (f : Bool → Word → ℝ) (a : Bool) (w : Word) :
    total f (a::w) = full f a w + total f w := rfl

theorem full_append (f : Bool → Word → ℝ) (a : Bool) (v w : Word) (hv : 8 ≤ v.length) :
    full f a (v++w) = full f a v := by
  simp [full,hv,List.take_append_of_le_length hv,show 8 ≤ v.length + w.length by omega]

theorem total_step (f : Bool → Word → ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    total f (u++(v++w)) - total f (v++w) = total f (u++v) - total f v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append,List.cons_append,total_cons,total_cons,
      ←List.append_assoc,full_append _ _ _ _ (by simp; omega),List.append_assoc]
    linarith

theorem full_bound (f : Bool → Word → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ a w, w.length = 8 → |f a w| ≤ B) (a : Bool) (w : Word) : |full f a w| ≤ B := by
  unfold full
  split
  · exact h a _ (by simp [*])
  · rwa [abs_zero]

theorem total_quasi (f : Bool → Word → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ a w, w.length = 8 → |f a w| ≤ B) : Quasi (total f) (2*(512*B)) := by
  apply scan_quasi _ _ (by positivity)
  intro a v w
  by_cases hv : 8 ≤ v.length
  · rw [full_append _ _ _ _ hv,sub_self,abs_zero]
    positivity
  have hh : (1/2:ℝ)^8 ≤ (1/2:ℝ)^v.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (abs_sub _ _).trans ((add_le_add (full_bound _ _ hb h a _) (full_bound _ _ hb h a _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hh hb]

def residual (s : ℝ) (a : Bool) (w : Word) :=
  if 8 ≤ w.length then average s a w - jetPoly s (Jet.mix a (w.take 8)) else 0

def rem8 (s : ℝ) := scan (residual s)

theorem Control.residual_bound {C s : ℝ} (h : Control C s) (a : Bool) (w : Word) :
    |residual s a w| ≤ 65537*C*s^9 := by
  unfold residual
  split
  · exact h.order_nine a w ‹_›
  · have := h.cpos
    have := h.pos
    rw [abs_zero]
    positivity

theorem Control.rem_bound {C s : ℝ} (h : Control C s) (w : Word) :
    |rem8 s w| ≤ w.length * (65537*C*s^9) := scan_bound _ _ h.residual_bound _

theorem Control.rem_quasi {C s : ℝ} (h : Control C s) :
    Quasi (rem8 s) (2*(40000000*C*s^9)) := by
  have hc := h.cpos
  have hs := h.pos
  apply scan_quasi _ _ (by positivity)
  intro a v w
  by_cases hv : 8 ≤ v.length
  · have hv' : 8 ≤ (v++w).length := by simp; omega
    simp only [residual,if_pos hv,if_pos hv',List.take_append_of_le_length hv,
      sub_sub_sub_cancel_right]
    refine (h.forget _ _ _).trans ?_
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hv
    rw [hk,pow_add,pow_add]
    have he : (4*s)^k ≤ (1/2:ℝ)^k :=
      pow_le_pow_left₀ (by positivity) (by linarith [h.small]) _
    calc
      _ ≤ C*s*((4*s)^8*(1/2:ℝ)^k) := by gcongr
      _ ≤ _ := by
        nlinarith [show 0 ≤ C*s^9*(1/2:ℝ)^k by positivity]
  have hh : (1/2:ℝ)^8 ≤ (1/2:ℝ)^v.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (abs_sub _ _).trans ((add_le_add (h.residual_bound a _) (h.residual_bound a _)).trans ?_)
  have hi : 0 ≤ C*s^9 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hi]

end TruthMines.StrictStability
end

-- Expansion
/-! Splitting the score by order. The endpoint term depends only on
the final eight letters. -/

noncomputable section

namespace TruthMines.StrictStability

def integrated (g : Jet → ℝ) := total (fun a w => g (Jet.mix a w))
def low (s : ℝ) (w : Word) := integrated cubic w * s^3 + integrated quartic w * s^4
def high (s : ℝ) (w : Word) := integrated sextic w * s^6 + integrated octic w * s^8
def rem4 (s : ℝ) (w : Word) := rem8 s w + high s w
def ending (s : ℝ) := scan (fun a w => if 8 ≤ w.length then 0 else average s a w)

theorem score_eq (s : ℝ) (w : Word) :
    energy s w = rem8 s w + low s w + high s w + ending s w := by
  induction w with
  | nil => simp [energy,scan,ending,rem8,low,high,integrated]
  | cons a w ih =>
    unfold energy rem8 low high ending integrated at *
    rw [scan,scan,scan,total_cons,total_cons,total_cons,total_cons,ih]
    by_cases hw : 8 ≤ w.length <;> simp only [full,residual,jetPoly,hw,ite_true,ite_false] <;> ring

theorem ending_append (s : ℝ) (u v : Word) (hv : 8 ≤ v.length) :
    ending s (u++v) = ending s v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have hh : 8 ≤ (u++v).length := by simp; omega
    change (if 8 ≤ (u++v).length then 0 else average s a (u++v)) + ending s (u++v) = _
    rw [if_pos hh,zero_add,ih]

theorem Control.ending_bound {C s : ℝ} (h : Control C s) (w : Word) :
    |ending s w| ≤ 16*C*s := by
  have hc := h.cpos
  have hs := h.pos
  have aux (v : Word) (hv : v.length ≤ 8) : |ending s v| ≤ 16*C*s := by
    refine (scan_bound _ (2*C*s) ?_ v).trans ?_
    · intro a t
      split
      · rw [abs_zero]; positivity
      exact h.local_bound _ _
    have hl : (v.length:ℝ) ≤ 8 := by exact_mod_cast hv
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ C*s by positivity)]
  by_cases hw : w.length ≤ 8
  · exact aux w hw
  have he : (w.drop (w.length-8)).length = 8 := by rw [List.length_drop]; omega
  rw [←List.take_append_drop (w.length-8) w,ending_append _ _ _ he.ge]
  exact aux _ he.le

/-- A common bound for the functions on the finite window space. -/
structure WindowBound (C : ℝ) : Prop where
  pos : 0 < C
  six (a : Bool) (w : Word) (hw : w.length = 8) : |sextic (Jet.mix a w)| ≤ C
  eight (a : Bool) (w : Word) (hw : w.length = 8) : |octic (Jet.mix a w)| ≤ C
  pot (g : Word → ℤ) (hg : g ∈ [pot3,pot4,pot6,pot8]) (w : Word) (hw : w.length ≤ 8) :
    |(g w:ℝ)/8| ≤ C

theorem windowBound_exists : ∃ C : ℝ, WindowBound C := by
  let f := fun p : Bool × List.Vector Bool 8 =>
    |sextic (Jet.mix p.1 p.2.val)| + |octic (Jet.mix p.1 p.2.val)|
  obtain ⟨A,hA⟩ := (Set.finite_range f).bddAbove
  let g := fun w : Word => |(pot3 w:ℝ)/8| + |(pot4 w:ℝ)/8| +
    |(pot6 w:ℝ)/8| + |(pot8 w:ℝ)/8|
  obtain ⟨B,hB⟩ := ((List.finite_length_le Bool 8).image g).bddAbove
  refine ⟨1 + |A| + |B|,?_⟩
  constructor
  · positivity
  · intro a w hw
    have hh := hA (Set.mem_range_self (f := f) (a,⟨w,hw⟩))
    dsimp only [f] at hh
    linarith [le_abs_self A,abs_nonneg B,abs_nonneg (octic (Jet.mix a w))]
  · intro a w hw
    have hh := hA (Set.mem_range_self (f := f) (a,⟨w,hw⟩))
    dsimp only [f] at hh
    linarith [le_abs_self A,abs_nonneg B,abs_nonneg (sextic (Jet.mix a w))]
  · intro p hp w hw
    have hh : g w ≤ B := hB ⟨w,hw,rfl⟩
    unfold g at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      linarith [le_abs_self B,abs_nonneg A,abs_nonneg ((pot3 w:ℝ)/8),
        abs_nonneg ((pot4 w:ℝ)/8),abs_nonneg ((pot6 w:ℝ)/8),abs_nonneg ((pot8 w:ℝ)/8)]

theorem integrated_step (f : Jet → ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    integrated f (u++(v++w)) - integrated f (v++w) =
      integrated f (u++v) - integrated f v := total_step _ u v w hv

theorem low_step (s : ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    low s (u++(v++w)) - low s (v++w) = low s (u++v) - low s v := by
  unfold low
  linear_combination s^3 * integrated_step cubic u v w hv +
    s^4 * integrated_step quartic u v w hv

theorem high_step (s : ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    high s (u++(v++w)) - high s (v++w) = high s (u++v) - high s v := by
  unfold high
  linear_combination s^6 * integrated_step sextic u v w hv +
    s^8 * integrated_step octic u v w hv

variable {B C s : ℝ}

theorem Control.high_bound (h : Control C s) (hb : WindowBound B) (w : Word) :
    |high s w| ≤ w.length * (2*B*s^6) := by
  have hs := h.pos
  have hp := hb.pos
  have h₁ := scan_bound _ _ (full_bound _ _ hp.le hb.six) w
  have h₂ := scan_bound _ _ (full_bound _ _ hp.le hb.eight) w
  unfold high
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hs _),abs_of_pos (pow_pos hs _)]
  have he : s^8 ≤ s^6 := pow_le_pow_of_le_one hs.le h.le_one (by decide)
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul h₂ he (by positivity) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem Control.rem4_quasi (h : Control C s) (hb : WindowBound B) :
    Quasi (rem4 s) ((80000000*C + 2048*B)*s^6) := by
  have hs := h.pos
  have hc := h.cpos
  have hp := hb.pos
  have h₁ := (total_quasi _ _ hp.le hb.six).scale (pow_pos hs 6).le
  have h₂ := (total_quasi _ _ hp.le hb.eight).scale (pow_pos hs 8).le
  intro v w
  refine (h.rem_quasi.add (h₁.add h₂) v w).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.le_one (by decide : 6 ≤ 8)) hp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.le_one (by decide : 6 ≤ 9)) hc.le]

theorem Control.rem4_bound (h : Control C s) (hb : WindowBound B) (w : Word) :
    |rem4 s w| ≤ w.length * ((65537*C+2*B)*s^6) := by
  refine (abs_add_le _ _).trans ((add_le_add (h.rem_bound w) (h.high_bound hb w)).trans ?_)
  have hc := h.cpos
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.pos.le h.le_one (by decide : 6 ≤ 9))
    (show 0 ≤ (w.length:ℝ)*C by positivity)]

end TruthMines.StrictStability
end

-- Vanishing
/-! Eliminating boundary polynomials by replication and order of vanishing. -/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology

/-- A bounded observable cannot have an increment uniformly close to a
constant larger than the error. -/
theorem bounded_increments {X : Type} (P : X → Prop) (next : X → X)
    (x₀ : X) (h₀ : P x₀) (hP : ∀ x, P x → P (next x))
    (f : X → ℝ) (M a ε : ℝ) (hf : ∀ x, P x → |f x| ≤ M)
    (ha : ∀ x, P x → |f (next x) - f x - a| ≤ ε) : |a| ≤ ε := by
  have hh (n : ℕ) : ∃ x, P x ∧ |f x - f x₀ - n*a| ≤ n*ε := by
    induction n with
    | zero => exact ⟨x₀,h₀,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,he⟩ := ih
      refine ⟨next x,hP x hx,?_⟩
      rw [Nat.cast_succ]
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp (ha x hx)])
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M/(|a|-ε))
  rw [div_lt_iff₀ (by linarith : 0 < |a|-ε)] at hn
  obtain ⟨x,hx,he⟩ := hh n
  rcases le_total a 0 with h'|h'
  · rw [abs_of_nonpos h'] at hn
    linarith [abs_le.mp he,abs_le.mp (hf x hx),abs_le.mp (hf x₀ h₀)]
  rw [abs_of_nonneg h'] at hn
  linarith [abs_le.mp he,abs_le.mp (hf x hx),abs_le.mp (hf x₀ h₀)]

theorem low_order_zero (f : ℝ → ℝ) (hf : ContinuousAt f 0) {k : ℕ} (hk : k < 9)
    {δ D : ℝ} (hd : 0 < δ)
    (h : ∀ s, 0 < s → s ≤ δ → |s^k * f s| ≤ D * s^9) : f 0 = 0 := by
  have hh : (fun x => |f x|) ≤ᶠ[𝓝[>] (0:ℝ)] (fun x => D * x^(9-k)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with s hp he
    change 0 < s at hp
    apply le_of_mul_le_mul_left _ (pow_pos hp k)
    rw [←abs_of_pos (pow_pos hp k),←abs_mul,abs_of_pos (pow_pos hp k),
      mul_left_comm,←pow_add,Nat.add_sub_of_le hk.le]
    exact h s hp (le_of_lt he)
  have he : ContinuousAt (fun x : ℝ => D * x^(9-k)) 0 := by fun_prop
  have ht := le_of_tendsto_of_tendsto (hf.abs.continuousWithinAt.tendsto)
    (he.continuousWithinAt.tendsto) hh
  simpa [zero_pow (by omega : 9-k ≠ 0),abs_nonpos_iff] using ht

theorem boundary_zero (a b c d D δ : ℝ) (hd : 0 < δ)
    (h : ∀ s, 0 < s → s ≤ δ → |a*s^3 + b*s^4 + c*s^6 + d*s^8| ≤ D * s^9) :
    ∀ s : ℝ, a*s^3 + b*s^4 + c*s^6 + d*s^8 = 0 := by
  have ha : a = 0 := by
    have hh := low_order_zero (fun s => a+b*s+c*s^3+d*s^5) (by fun_prop)
      (by decide : 3 < 9) hd (D := D) (fun s hs he => by
        convert h s hs he using 2; ring)
    simpa using hh
  subst a
  have hb : b = 0 := by
    have hh := low_order_zero (fun s => b+c*s^2+d*s^4) (by fun_prop)
      (by decide : 4 < 9) hd (D := D) (fun s hs he => by
        convert h s hs he using 2; ring)
    simpa using hh
  subst b
  have hc : c = 0 := by
    have hh := low_order_zero (fun s => c+d*s^2) (by fun_prop)
      (by decide : 6 < 9) hd (D := D) (fun s hs he => by
        convert h s hs he using 2; ring)
    simpa using hh
  subst c
  have he : d = 0 := low_order_zero (fun _ => d) (by fun_prop)
    (by decide : 8 < 9) hd (D := D) (fun s hs he => by
      convert h s hs he using 2; ring)
  subst d
  simp

end TruthMines.StrictStability
end

-- Boundary
/-!
Cost of folding a single interval. Repeat a long interval arbitrarily
many times. Its actual score discrepancy stays bounded. The discrepancy
of its truncated score has fixed increments, whereas the two remainders
are additive to order nine. This isolates an endpoint polynomial which
must vanish. This proof works with open intervals throughout.
-/

noncomputable section

namespace TruthMines.StrictStability

def drift (s : ℝ) (w : Word) := energy s (pad false w) - energy (s^2) w

def discrepancy (s : ℝ) (w : Word) := rem8 s (pad false w) - rem4 (s^2) w

def driftPoly (s : ℝ) (w : Word) :=
  low s (pad false w) + high s (pad false w) - low (s^2) w

def charge (C B : ℝ) := 200000000*C + 3000*B

structure Scales (C B δ : ℝ) : Prop where
  bound : WindowBound B
  pos : 0 < δ
  control (s : ℝ) (hs : 0 < s) (hd : s ≤ δ) : Control C s

theorem scales_exist : ∃ C B δ, Scales C B δ := by
  obtain ⟨C,δ,hδ,h⟩ := control_exists
  obtain ⟨B,hb⟩ := windowBound_exists
  exact ⟨C,B,δ,hb,hδ,h⟩

namespace Scales

variable {C B δ s : ℝ} (H : Scales C B δ)
include H

theorem cpos : 0 < C := (H.control δ H.pos le_rfl).cpos
theorem bpos : 0 < B := H.bound.pos

theorem sq_le (hs : 0 < s) (hd : s ≤ δ) : s^2 ≤ δ :=
  (pow_le_of_le_one hs.le (H.control _ hs hd).le_one (by decide : (2:ℕ) ≠ 0)).trans hd

theorem disc_fixed (hs : 0 < s) (hd : s ≤ δ) (w : Word) :
    |discrepancy s w| ≤ w.length * ((200000*C + 2*B)*s^9) := by
  have h := H.control _ hs hd
  have hc := H.cpos
  have hb := H.bpos
  have hh := (H.control _ (pow_pos hs 2) (H.sq_le hs hd)).rem4_bound H.bound w
  rw [←pow_mul] at hh
  have ht := h.rem_bound (pad false w)
  rw [length_pad,Nat.cast_mul,Nat.cast_ofNat] at ht
  refine (abs_sub _ _).trans ((add_le_add ht hh).trans ?_)
  have he : s^(2*6) ≤ s^9 := pow_le_pow_of_le_one hs.le h.le_one (by decide)
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (w.length:ℝ)*(65537*C+2*B) by positivity),
    show 0 ≤ (w.length:ℝ)*C*s^9 by positivity]

theorem increment (hs : 0 < s) (hd : s ≤ δ) (v t : Word)
    (hv : Even v.length) (hl : 8 ≤ v.length) :
    |drift s (v++(v++t)) - drift s (v++t) -
      (discrepancy s v + (driftPoly s (v++v) - driftPoly s v))| ≤ charge C B*s^9 := by
  have h := H.control _ hs hd
  have h' := H.control _ (pow_pos hs 2) (H.sq_le hs hd)
  have hc := H.cpos
  have hb := H.bpos
  have hh := h'.rem4_quasi H.bound v (v++t)
  rw [←pow_mul] at hh
  have he : s^(2*6) ≤ s^9 := pow_le_pow_of_le_one hs.le h.le_one (by decide)
  have hb' : (80000000*C + 2048*B)*s^(2*6) ≤ (80000000*C + 2048*B)*s^9 :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hdv : 8 ≤ (pad false v).length := by simp; omega
  have hq := h.rem_quasi (pad false v) (pad false v ++ pad false t)
  have hpad (w : Word) : pad false (v++w) = pad false v ++ pad false w := by
    rw [pad_append,if_pos hv]
  have h₁ := low_step s (pad false v) (pad false v) (pad false t) hdv
  have h₂ := high_step s (pad false v) (pad false v) (pad false t) hdv
  have h₃ := low_step (s^2) v v t hl
  have end₁ := ending_append s (pad false v) (pad false v ++ pad false t)
    (by rw [List.length_append]; omega)
  have end₂ := ending_append (s^2) v (v++t) (by rw [List.length_append]; omega)
  unfold drift discrepancy driftPoly
  simp only [hpad,score_eq,end₁,end₂]
  unfold rem4 at *
  unfold charge
  have hx : 0 ≤ C*s^9 := by positivity
  have hy : 0 ≤ B*s^9 := by positivity
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hq,abs_le.mp hh,hb',h₁,h₂,h₃,hx,hy])

theorem stationary (hs : 0 < s) (hd : s ≤ δ) (v : Word)
    (hv : Even v.length) (hl : 8 ≤ v.length) :
    |discrepancy s v + (driftPoly s (v++v) - driftPoly s v)| ≤ charge C B*s^9 := by
  have h := H.control _ hs hd
  have h' := H.control _ (pow_pos hs 2) (H.sq_le hs hd)
  apply bounded_increments (fun t : Word => Even t.length) (fun t => v++t)
    [] (by simp) _ (fun t => drift s (v++t)) ((C+C)*s)
  · intro t ht
    exact h.fold h' _ (by rw [List.length_append]; exact hv.add ht)
  · intro t _
    exact H.increment hs hd v t hv hl
  · intro t ht
    rw [List.length_append]
    exact hv.add ht

theorem drift_vanish (v : Word) (hv : Even v.length) (hl : 8 ≤ v.length) (s : ℝ) :
    driftPoly s (v++v) - driftPoly s v = 0 := by
  let a := fun w => integrated cubic (pad false w)
  let b := fun w => integrated quartic (pad false w)
  let c := fun w => integrated sextic (pad false w) - integrated cubic w
  let d := fun w => integrated octic (pad false w) - integrated quartic w
  have he (r : ℝ) : driftPoly r (v++v) - driftPoly r v =
      (a (v++v)-a v)*r^3 + (b (v++v)-b v)*r^4 +
      (c (v++v)-c v)*r^6 + (d (v++v)-d v)*r^8 := by
    unfold driftPoly low high a b c d
    ring
  rw [he]
  refine boundary_zero _ _ _ _ (charge C B + v.length * (200000*C + 2*B)) δ H.pos ?_ s
  intro r hr hr'
  rw [←he]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp (H.stationary hr hr' v hv hl),abs_le.mp (H.disc_fixed hr hr' v)])

theorem transfer (hs : 0 < s) (hd : s ≤ δ) (w : Word) (hw : Even w.length) :
    |rem8 s (pad false w) - rem4 (s^2) w| ≤ charge C B*s^9 := by
  by_cases hl : 8 ≤ w.length
  · simpa only [H.drift_vanish w hw hl,add_zero,discrepancy] using H.stationary hs hd w hw hl
  have hc := H.cpos
  have hb := H.bpos
  have hw' : (w.length:ℝ) ≤ 8 := by exact_mod_cast (show w.length ≤ 8 by omega)
  refine (H.disc_fixed hs hd w).trans ?_
  unfold charge
  nlinarith [mul_le_mul_of_nonneg_right hw' (show 0 ≤ (200000*C+2*B)*s^9 by positivity),
    show 0 ≤ C*s^9 by positivity,show 0 ≤ B*s^9 by positivity]

end Scales

end TruthMines.StrictStability
end

-- Faults
/-! Defect counts for full windows. Every contribution is attached
to the first position of a witness. -/

noncomputable section

namespace TruthMines.StrictStability

def test (f : Word → Bool) (a : Bool) (w : Word) : ℝ := mark (f (a::w))

def tally (f : Word → Bool) := total (test f)
def conflict (w : Word) := pairHit w 1
def hits := tally fault
def closePairs := tally conflict
def Clean (w : Word) := hits w = 0

@[simp] theorem tally_nil (f : Word → Bool) : tally f [] = 0 := rfl
theorem tally_cons (f : Word → Bool) (a : Bool) (w : Word) :
    tally f (a::w) = full (test f) a w + tally f w := rfl

theorem test_cases (f : Word → Bool) (a : Bool) (w : Word) :
    full (test f) a w = 0 ∨ full (test f) a w = 1 := by
  simp only [full,test,mark]
  split_ifs <;> simp

theorem test_zero (f : Word → Bool) (a : Bool) (w : Word) :
    full (test f) a w = 0 ↔ (8 ≤ w.length → f (a::w.take 8) = false) := by
  simp [full,test,mark]

theorem tally_nonneg (f : Word → Bool) (w : Word) : 0 ≤ tally f w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [tally_cons]
    rcases test_cases f a w with h|h <;> rw [h] <;> linarith

theorem tally_zero (f : Word → Bool) (a : Bool) (w : Word) :
    tally f (a::w) = 0 ↔ (8 ≤ w.length → f (a::w.take 8) = false) ∧ tally f w = 0 := by
  rw [tally_cons,←test_zero]
  have hp := tally_nonneg f w
  rcases test_cases f a w with h|h <;> rw [h] <;> constructor <;> intro he
  · exact ⟨rfl,by linarith⟩
  · rw [he.2,add_zero]
  · exfalso; linarith
  · linarith [he.1]

theorem tally_suffix (f : Word → Bool) (v w : Word) :
    tally f w ≤ tally f (v++w) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.cons_append,tally_cons]
    rcases test_cases f a (v++w) with h|h <;> rw [h] <;> linarith

theorem test_prefix (f : Word → Bool) (a : Bool) (v w : Word) :
    full (test f) a v ≤ full (test f) a (v++w) := by
  by_cases hv : 8 ≤ v.length
  · rw [full_append _ _ _ _ hv]
  have hh : full (test f) a v = 0 := by simp [full,hv]
  rcases test_cases f a (v++w) with h|h <;> rw [hh,h]; norm_num

theorem tally_prefix (f : Word → Bool) (v w : Word) :
    tally f v ≤ tally f (v++w) := by
  induction v with
  | nil => exact tally_nonneg f _
  | cons a v ih =>
    rw [List.cons_append,tally_cons,tally_cons]
    exact add_le_add (test_prefix _ _ _ _) ih

theorem tally_append (f : Word → Bool) (v w : Word) :
    tally f v + tally f w ≤ tally f (v++w) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.cons_append,tally_cons,tally_cons,add_assoc]
    exact add_le_add (test_prefix _ _ _ _) ih

theorem Clean.tail {a : Bool} {w : Word} (h : Clean (a::w)) : Clean w :=
  ((tally_zero _ _ _).mp h).2

theorem Clean.test {a : Bool} {w : Word} (h : Clean (a::w)) (hw : 8 ≤ w.length) :
    fault (a::w.take 8) = false := ((tally_zero _ _ _).mp h).1 hw

theorem Clean.sub {v w : Word} (h : Clean (v++w)) : Clean v ∧ Clean w :=
  ⟨le_antisymm ((tally_prefix _ _ _).trans_eq h) (tally_nonneg _ _),
   le_antisymm ((tally_suffix _ _ _).trans_eq h) (tally_nonneg _ _)⟩

/-- Cut just after the start of the first bad window. The preceding
piece is clean, and the remaining piece loses exactly one hit. -/
theorem first_cut (w : Word) (h : ¬Clean w) :
    ∃ v t : Word, w = v++t ∧ Clean v ∧ t.length < w.length ∧ hits w = hits t + 1 := by
  induction w with
  | nil => exact (h rfl).elim
  | cons a w ih =>
    rcases test_cases fault a w with he|he
    · have h' : ¬Clean w := by
        intro hh
        apply h
        rw [Clean,hits,tally_cons,he,zero_add]
        exact hh
      obtain ⟨v,t,rfl,hv,ht,hr⟩ := ih h'
      have hz := test_prefix fault a v t
      have hh : full (test fault) a v = 0 := by
        rcases test_cases fault a v with hh|hh
        · exact hh
        linarith
      refine ⟨a::v,t,rfl,?_,by rw [List.length_cons]; omega,?_⟩
      · rw [Clean,hits,tally_cons,hh,zero_add]
        exact hv
      · change full (test fault) a (v++t) + hits (v++t) = _
        rw [he,zero_add,hr]
    · refine ⟨[a],w,rfl,?_,by simp,?_⟩
      · simp [Clean,hits,tally,total_cons,full]
      · change full (test fault) a w + hits w = _
        rw [he,add_comm]

end TruthMines.StrictStability
end

-- Potentials
/-! Summing the local certificate. The four potentials telescope, with
two endpoint values independent of interval length. -/

noncomputable section

namespace TruthMines.StrictStability

def stateCost (g : Word → ℤ) (w : Word) := (g (w.take 8) : ℝ) / 8
def deltaCost (g : Word → ℤ) (a : Bool) (w : Word) := stateCost g w - stateCost g (a::w)

theorem cost_step (g : Word → ℤ) (a : Bool) (w : Word) (hw : 8 ≤ w.length) :
    total (deltaCost g) (a::w) + stateCost g (a::w) =
      total (deltaCost g) w + stateCost g w := by
  rw [total_cons,full,if_pos hw]
  simp [deltaCost,stateCost,List.take_take]
  ring

theorem short_total (f : Bool → Word → ℝ) (w : Word) (hw : w.length ≤ 8) :
    total f w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at hw
    rw [total_cons,full,if_neg (by omega),ih (by omega),zero_add]

theorem WindowBound.telescope {B : ℝ} (hb : WindowBound B) (g : Word → ℤ)
    (hg : g ∈ [pot3,pot4,pot6,pot8]) (w : Word) :
    |total (deltaCost g) w| ≤ 2*B := by
  have hh (v : Word) : |stateCost g v| ≤ B := hb.pot g hg _ (by simp)
  have he : |total (deltaCost g) w + stateCost g w| ≤ B := by
    induction w with
    | nil => simpa using hh []
    | cons a w ih =>
      by_cases hw : 8 ≤ w.length
      · rw [cost_step _ _ _ hw]
        exact ih
      rw [short_total _ _ (by simp; omega),zero_add]
      exact hh _
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp (hh w)])

private theorem cost_full (g : Word → ℤ) (hg : g ∈ [pot3,pot4,pot6,pot8]) (a : Bool)
    (w : Word) (hw : w.length = 8) :
    deltaCost g a w = ((g w:ℝ) - g (a::w))/8 := by
  have he : g ((a::w).take 8) = g (a::w) := by
    match w with
    | [b,c,d,e,f,h,i,j] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl <;> rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at hw
  unfold deltaCost stateCost
  rw [he,List.take_of_length_le hw.le,sub_div]

def third (w : Word) := pairHit w 3

/-- Linear inequalities for one window or for a sum of windows. -/
structure Account (f3 f4 f6 f8 p3 p4 p6 p8 x y z n : ℝ) : Prop where
  three : f3 = p3
  four : f4 = p4 - 4*x
  six : f6 ≤ p6 - 4*y + 125000*x
  eight : f8 ≤ p8 - z + 125000*(x+y)
  cover : n ≤ x + y + z

theorem Account.add {a b c d e f g h i j k l A B C D E F G H I J K L : ℝ}
    (p : Account a b c d e f g h i j k l) (q : Account A B C D E F G H I J K L) :
    Account (a+A) (b+B) (c+C) (d+D) (e+E) (f+F) (g+G) (h+H) (i+I) (j+J) (k+K) (l+L) := by
  obtain ⟨_,_,_,_,_⟩ := p
  obtain ⟨_,_,_,_,_⟩ := q
  constructor <;> linarith

private theorem covers (w : Word) :
    (mark (fault w):ℝ) ≤ mark (conflict w) + (mark (third w):ℝ) + mark (lastHit w) := by
  unfold fault conflict third
  cases pairHit w 1 <;> cases pairHit w 3 <;> cases lastHit w <;> norm_num [mark]

theorem account_one (a : Bool) (w : Word) (hw : w.length = 8) :
    Account (cubic (Jet.mix a w)) (quartic (Jet.mix a w)) (sextic (Jet.mix a w))
      (octic (Jet.mix a w)) (deltaCost pot3 a w) (deltaCost pot4 a w)
      (deltaCost pot6 a w) (deltaCost pot8 a w)
      (test conflict a w) (test third a w) (test lastHit a w) (test fault a w) := by
  obtain ⟨_,_,_,h₃,h₄,h₆,h₈⟩ := nine a w hw
  rw [cost_full pot3 (by simp) _ _ hw,cost_full pot4 (by simp) _ _ hw,
    cost_full pot6 (by simp) _ _ hw,cost_full pot8 (by simp) _ _ hw]
  unfold cubic quartic sextic octic test conflict third
  constructor
  · have hh := congrArg (Int.cast (R := ℝ)) h₃
    push_cast at hh
    linarith only [hh]
  · have hh := congrArg (Int.cast (R := ℝ)) h₄
    push_cast at hh
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr h₆
    push_cast at hh
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr h₈
    push_cast at hh
    linarith only [hh]
  · exact covers _

theorem account_all (w : Word) :
    Account (integrated cubic w) (integrated quartic w) (integrated sextic w) (integrated octic w)
      (total (deltaCost pot3) w) (total (deltaCost pot4) w)
      (total (deltaCost pot6) w) (total (deltaCost pot8) w)
      (closePairs w) (tally third w) (tally lastHit w) (hits w) := by
  unfold integrated closePairs hits tally
  induction w with
  | nil => simp only [total_nil]; constructor <;> norm_num
  | cons a w ih =>
    simp only [total_cons]
    refine Account.add ?_ ih
    by_cases hw : 8 ≤ w.length
    · simp only [full,if_pos hw]
      exact account_one a (w.take 8) (by simp [hw])
    · simp only [full,if_neg hw]
      constructor <;> norm_num

end TruthMines.StrictStability
end

-- ScaleBounds
/-!
Select a single rational starting scale. All admissibility and numerical
bounds persist upon squaring the scale. -/

noncomputable section

namespace TruthMines.StrictStability

def budget (C B : ℝ) := 1000000000*C + 10000*B

structure Fine (C B δ s : ℝ) : Prop where
  scales : Scales C B δ
  pos : 0 < s
  le : s ≤ δ
  small : s ≤ 1/1000
  tiny : 4 * budget C B * s ≤ 1

theorem fine_rational : ∃ (C B δ : ℝ) (s : ℚ), Fine C B δ (s:ℝ) := by
  obtain ⟨C,B,δ,H⟩ := scales_exist
  have hc := H.cpos
  have hb := H.bpos
  have hd := H.pos
  have hm : 0 < 4*budget C B := by unfold budget; positivity
  obtain ⟨s,hs,hle⟩ := exists_rat_btwn
    (show (0:ℝ) < min δ (min (1/1000) (1/(4*budget C B))) by positivity)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hle.le
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  exact ⟨C,B,δ,s,H,hs,h₁,h₃,by rw [mul_comm]; exact (le_div_iff₀ hm).mp h₄⟩

namespace Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem control : Control C s := h.scales.control s h.pos h.le

theorem budget_pos : 0 < budget C B := by
  have := h.scales.cpos
  have := h.scales.bpos
  unfold budget
  positivity

theorem le_one : s ≤ 1 := h.control.le_one

theorem powers {m n : ℕ} (hm : m ≤ n) : s^n ≤ s^m :=
  pow_le_pow_of_le_one h.pos.le h.le_one hm

theorem square : Fine C B δ (s^2) := by
  have he : s^2 ≤ s := pow_le_of_le_one h.pos.le h.le_one (by decide)
  refine ⟨h.scales,pow_pos h.pos _,he.trans h.le,he.trans h.small,?_⟩
  exact (mul_le_mul_of_nonneg_left he (by have := h.budget_pos; positivity)).trans h.tiny

theorem low_bound (w : Word) :
    low s w ≤ 4*B*s - 4*closePairs w*s^4 := by
  have hs := h.pos
  have hb := h.scales.bpos
  have h₃ := (abs_le.mp (h.scales.bound.telescope pot3 (by simp) w)).2
  have h₄ := (abs_le.mp (h.scales.bound.telescope pot4 (by simp) w)).2
  have p := account_all w
  rw [low,p.three,p.four]
  have aa : s^3 ≤ s := by simpa using h.powers (by decide : 1 ≤ 3)
  have ab : s^4 ≤ s := by simpa using h.powers (by decide : 1 ≤ 4)
  linarith only [mul_le_mul h₃ aa (by positivity) (by positivity),
    mul_le_mul h₄ ab (by positivity) (by positivity)]

theorem high_penalty (w : Word) :
    high s w ≤ 4*B*s^6 + 250001*closePairs w*s^6 - hits w*s^8 := by
  have hs := h.pos
  have hb := h.scales.bpos
  have h₆ := (abs_le.mp (h.scales.bound.telescope pot6 (by simp) w)).2
  have h₈ := (abs_le.mp (h.scales.bound.telescope pot8 (by simp) w)).2
  have p := account_all w
  have hn : 0 ≤ closePairs w := tally_nonneg _ _
  have hm := tally_nonneg third w
  have hpow : s^8 ≤ s^6 := h.powers (by decide)
  have he : 125001*s^2 ≤ 4 := by nlinarith [h.small]
  have hg : 125001*s^8 ≤ 4*s^6 := by
    linarith only [mul_le_mul_of_nonneg_right he (pow_pos hs 6).le]
  unfold high
  linarith only [mul_le_mul_of_nonneg_right p.six (pow_pos hs 6).le,
    mul_le_mul_of_nonneg_right p.eight (pow_pos hs 8).le,
    mul_le_mul_of_nonneg_right p.cover (pow_pos hs 8).le,
    mul_le_mul_of_nonneg_right h₆ (pow_pos hs 6).le,
    mul_le_mul h₈ hpow (pow_pos hs 8).le (by positivity),
    mul_le_mul_of_nonneg_left hpow hn, mul_le_mul_of_nonneg_left hg hm]

theorem qcost : 2 * (40000000*C*s^9) ≤ budget C B*s^9 := by
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  unfold budget
  linarith only [show 0 ≤ C*s^9 by positivity, show 0 ≤ B*s^9 by positivity]

theorem absorb : 2*budget C B*s^9 ≤ s^8/2 := by
  linarith only [mul_le_mul_of_nonneg_right h.tiny (pow_pos h.pos 8).le]

theorem child_high (v : Word) (hv : closePairs v = 0)
    (ih : rem8 s v ≤ budget C B*s^9*(2*hits v+1)) :
    rem4 s v ≤ budget C B*s^9 + 4*B*s^6 := by
  have he := h.high_penalty v
  rw [hv] at he
  have hh : 0 ≤ hits v := tally_nonneg _ _
  have hs := h.pos
  unfold rem4
  linarith only [ih,he,mul_le_mul_of_nonneg_right h.absorb hh,show 0 ≤ hits v*s^8 by positivity]

end Fine

end TruthMines.StrictStability
end

-- Unfold
/-!
Recognition of foldable intervals. The parity of the first hit in a
six-bit window supplies a local phase. Cleanliness propagates that phase
one letter at a time.
-/

noncomputable section

namespace TruthMines.StrictStability

def phase (w : Word) : Bool :=
  hit w 0 || (!hit w 1 && (hit w 2 || (!hit w 3 && hit w 4)))

private theorem phase_check : ∀ a b c d e f g h i : Bool,
    fault [a,b,c,d,e,f,g,h,i] = false →
    phase [b,c,d,e,f,g,h,i] = !phase [a,b,c,d,e,f,g,h,i] ∧
    (phase [a,b,c,d,e,f,g,h,i] = false → c = !a) := by
  decide +kernel

theorem Clean.step {a b c : Bool} {w : Word} (h : Clean (a::b::c::w)) (hw : 6 ≤ w.length) :
    phase (b::c::w) = !phase (a::b::c::w) ∧ (phase (a::b::c::w) = false → c = !a) := by
  have hh := h.test (by simp; omega)
  match w with
  | d::e::f::g::i::j::w => exact phase_check a b c d e f g i j hh
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at hw

theorem Clean.four {a b c d e : Bool} {w : Word} (h : Clean (a::b::c::d::e::w))
    (hw : 8 ≤ w.length) (hp : phase (a::b::c::d::e::w) = false) :
    c = !a ∧ e = a ∧ phase (e::w) = false := by
  have h₁ := h.step (by simp; omega)
  have h₂ := h.tail.step (by simp; omega)
  have h₃ := h.tail.tail.step (by omega)
  have hh : phase (c::d::e::w) = false := by rw [h₂.1,h₁.1,hp]; rfl
  refine ⟨h₁.2 hp,?_,?_⟩
  · rw [h₃.2 hh,h₁.2 hp,Bool.not_not]
  · obtain _|⟨f,w⟩ := w
    · simp at hw
    have h₄ := h.tail.tail.tail.step (by simp at hw; omega)
    rw [h₄.1,h₃.1,hh]; rfl

theorem Clean.aligned (w : Word) (h : Clean (false::w)) (hp : phase (false::w) = false) :
    ∃ v t : Word, false::w = pad false v ++ t ∧ Even v.length ∧ t.length ≤ 12 := by
  by_cases hw : w.length < 12
  · exact ⟨[],false::w,rfl,by simp,by simp; omega⟩
  match w with
  | a::b::c::d::t =>
    have ht : 8 ≤ t.length := by simp at hw; omega
    obtain ⟨hb,hd,hq⟩ := h.four ht hp
    subst b d
    obtain ⟨v,u,he,hv,hu⟩ := h.tail.tail.tail.tail.aligned t hq
    refine ⟨a::c::v,u,?_,?_,hu⟩
    · change false::a::true::c::false::t = false::a::true::c::(pad false v ++ u)
      rw [he]
    · simpa [Nat.even_add_one] using hv
  | [] | [_] | [_,_] | [_,_,_] => simp at hw
termination_by w.length

theorem Clean.withPhase {a : Bool} {w : Word} (h : Clean (a::w)) (hp : phase (a::w) = false) :
    ∃ p v t : Word, a::w = p ++ pad false v ++ t ∧
      p.length ≤ 2 ∧ Even v.length ∧ t.length ≤ 12 := by
  cases a with
  | false =>
    obtain ⟨v,t,he,hv,ht⟩ := h.aligned _ hp
    exact ⟨[],v,t,he,by decide,hv,ht⟩
  | true =>
    by_cases hw : w.length < 12
    · exact ⟨[],[],true::w,rfl,by decide,by simp,by simp; omega⟩
    match w with
    | b::c::d::e::w =>
      obtain ⟨hc,_,_⟩ := h.four (by simp at hw; omega) hp
      have hh := h.step (by simp at hw ⊢; omega)
      have hi := h.tail.step (by simp at hw ⊢; omega)
      have hj : phase (c::d::e::w) = false := by rw [hi.1,hh.1,hp]; rfl
      subst c
      obtain ⟨v,t,he,hv,ht⟩ := h.tail.tail.aligned _ hj
      exact ⟨[true,b],v,t,congrArg (fun u => true::b::u) he,by simp,hv,ht⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hw

private theorem skipped : ∀ (a b x y z k : Bool),
    conflict [a,b,x,y] = true → fault [a,k,b,!k,x,k,y,!k,z] = true := by
  decide +kernel

theorem Clean.parent (k : Bool) (v : Word) (h : Clean (pad k v)) : closePairs v = 0 := by
  induction v generalizing k with
  | nil => rfl
  | cons a v ih =>
    rw [closePairs,tally_zero]
    refine ⟨?_,ih (!k) h.tail.tail⟩
    intro hv
    match v with
    | b::x::y::z::t =>
      have hh := h.tail.test (by simp; omega)
      simp only [pad,Bool.not_not,List.take_succ_cons,List.take_zero] at hh
      by_contra! hbad
      have hl := skipped a b x y z (!k) (Bool.eq_true_of_not_eq_false hbad)
      simp only [Bool.not_not] at hl
      exact Bool.false_ne_true (hh.symm.trans hl)
    | [] | [_] | [_,_] | [_,_,_] => simp at hv

theorem Clean.decompose (w : Word) (h : Clean w) :
    ∃ p v t : Word, w = p ++ pad false v ++ t ∧ p.length ≤ 3 ∧
      Even v.length ∧ t.length ≤ 12 ∧ closePairs v = 0 := by
  suffices hh : ∃ p v t : Word, w = p ++ pad false v ++ t ∧ p.length ≤ 3 ∧
      Even v.length ∧ t.length ≤ 12 by
    obtain ⟨p,v,t,rfl,hp,hv,ht⟩ := hh
    exact ⟨p,v,t,rfl,hp,hv,ht,h.sub.1.sub.2.parent _ _⟩
  by_cases hw : w.length ≤ 12
  · exact ⟨[],[],w,rfl,by decide,by simp,hw⟩
  match w with
  | a::b::c::w =>
    cases hp : phase (a::b::c::w) with
    | false =>
      obtain ⟨p,v,t,he,hp,hv,ht⟩ := h.withPhase hp
      exact ⟨p,v,t,he,by omega,hv,ht⟩
    | true =>
      have hh := (h.step (by simp at hw; omega)).1
      rw [hp] at hh
      obtain ⟨p,v,t,he,hp,hv,ht⟩ := h.tail.withPhase hh
      exact ⟨a::p,v,t,congrArg (List.cons a) he,by simp; omega,hv,ht⟩
  | [] | [_] | [_,_] => simp at hw

end TruthMines.StrictStability
end

-- Global
/-!
Length induction with simultaneous control across all smaller scales.
Each defective interval is split once. On a clean interval the parent
has no adjacent conflict, so only the degree-six and higher terms of
the parent enter the estimate.
-/

noncomputable section

namespace TruthMines.StrictStability.Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem short_rem (w : Word) (hw : w.length ≤ 12) : rem8 s w ≤ 800000*C*s^9 := by
  have he : (w.length : ℝ) ≤ 12 := by exact_mod_cast hw
  have hc := h.scales.cpos
  have hs := h.pos
  exact (abs_le.mp (h.control.rem_bound w)).2.trans (by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ C*s^9 by positivity),
      show 0 ≤ C*s^9 by positivity])

theorem unfolded_bound (p v t : Word) (hp : p.length ≤ 3) (hv : Even v.length)
    (ht : t.length ≤ 12) (hh : closePairs v = 0)
    (ih : rem8 (s^2) v ≤ budget C B*(s^2)^9*(2*hits v+1)) :
    rem8 s (p ++ pad false v ++ t) ≤ budget C B*s^9 := by
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  have hf := (abs_le.mp (h.scales.transfer h.pos h.le v hv)).2
  have hy := h.square.child_high v hh ih
  rw [←pow_mul,←pow_mul] at hy
  have h₁ := (abs_le.mp (h.control.rem_quasi (p++pad false v) t)).2
  have h₂ := (abs_le.mp (h.control.rem_quasi p (pad false v))).2
  have h₃ : s^(2*9) ≤ s^9/2 := by
    have hh' : s ≤ 1/2 := by linarith [h.small]
    refine (h.powers (by decide : 10 ≤ 2*9)).trans ?_
    rw [show (10:ℕ) = 9+1 by decide,pow_succ,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh' (pow_pos hs 9).le
  have h₄ := mul_le_mul_of_nonneg_left h₃ h.budget_pos.le
  have h₅ := mul_le_mul_of_nonneg_left (h.powers (by decide : 9 ≤ 2*6)) hb.le
  unfold budget at h₄ hy ⊢
  unfold charge at hf
  have h₆ : rem4 (s^2) v ≤ (1000000000*C + 10000*B)*(s^9/2) + 4*(B*s^9) := by
    refine hy.trans (add_le_add h₄ ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₅ (by norm_num)
  linarith only [h₁,h₂,h.short_rem p (by omega),h.short_rem t ht,hf,h₆,
    show 0 ≤ C*s^9 by positivity, show 0 ≤ B*s^9 by positivity]

theorem rem_global (w : Word) : rem8 s w ≤ budget C B*s^9*(2*hits w+1) := by
  induction w using WellFounded.induction (measure (fun w : Word => w.length)).wf
      generalizing s with
  | h w ih =>
    by_cases hw : Clean w
    · rw [show hits w = 0 from hw,mul_zero,zero_add,mul_one]
      by_cases he : w = []
      · have hb := h.budget_pos
        have hs := h.pos
        rw [he,rem8,scan]
        positivity
      obtain ⟨p,v,t,rfl,hp,hv,ht,hh⟩ := hw.decompose w
      apply h.unfolded_bound p v t hp hv ht hh
      apply ih v _ h.square
      change v.length < (p ++ pad false v ++ t).length
      have hl := List.length_pos_iff.mpr he
      simp only [List.length_append,length_pad] at hl ⊢
      omega
    obtain ⟨v,t,rfl,hv,ht,he⟩ := first_cut w hw
    have h₁ := ih t ht h
    have h₂ : rem8 s v ≤ budget C B*s^9 := by
      by_cases h0 : v = []
      · have hb := h.budget_pos
        have hs := h.pos
        rw [h0,rem8,scan]
        positivity
      obtain ⟨a,u,b,rfl,ha,hu,hb,hm⟩ := hv.decompose v
      apply h.unfolded_bound _ _ _ ha hu hb hm
      apply ih u _ h.square
      change u.length < (a ++ pad false u ++ b ++ t).length
      have hl := List.length_pos_iff.mpr h0
      simp only [List.length_append,length_pad] at hl ⊢
      omega
    have h₃ := (abs_le.mp (h.control.rem_quasi v t)).2
    rw [he]
    linarith only [h₁,h₂,h₃,h.qcost]

theorem loss (w : Word) :
    energy s w ≤ budget C B*s - s^8/2 * hits w := by
  have hn : 0 ≤ closePairs w := tally_nonneg _ _
  have hx : 0 ≤ hits w := tally_nonneg _ _
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  have hi : s^9 ≤ s/2 := by
    have h₂ : s ≤ 1/2 := by linarith [h.small]
    linarith only [h.powers (by decide : 2 ≤ 9),mul_le_mul_of_nonneg_right h₂ hs.le]
  have he : 250001*s^6 ≤ 4*s^4 := by
    have he' : 250001*s^2 ≤ 4 := by nlinarith [h.small]
    linarith only [mul_le_mul_of_nonneg_right he' (pow_pos hs 4).le]
  have hl : s^6 ≤ s := by simpa using h.powers (by decide : 1 ≤ 6)
  have last : budget C B*s^9 + 4*B*s + 4*B*s^6 + 16*C*s ≤ budget C B*s := by
    have hy := mul_le_mul_of_nonneg_left hi h.budget_pos.le
    unfold budget at hy ⊢
    linarith only [hy,mul_le_mul_of_nonneg_left hl hb.le,
      show 0 ≤ B*s by positivity,show 0 ≤ C*s by positivity]
  rw [score_eq]
  linarith only [h.rem_global w,h.low_bound w,h.high_penalty w,
    (abs_le.mp (h.control.ending_bound w)).2,last,
    mul_le_mul_of_nonneg_right h.absorb hx,mul_le_mul_of_nonneg_right he hn]

theorem upper (w : Word) : energy s w ≤ budget C B*s :=
  (h.loss w).trans (sub_le_self _ (mul_nonneg (by have := h.pos; positivity) (tally_nonneg _ _)))

theorem quasi : Quasi (energy s) (budget C B*s) := by
  intro v w
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  exact (h.control.energy_quasi v w).trans (by
    unfold budget
    linarith only [show 0 ≤ C*s by positivity,show 0 ≤ B*s by positivity])

theorem sub_bound (p v t : Word) :
    energy s (p ++ v ++ t) ≤ energy s v + 4 * (budget C B*s) := by
  linarith only [(abs_le.mp (h.quasi p v)).2,(abs_le.mp (h.quasi (p++v) t)).2,h.upper p,h.upper t]

theorem scale_cost (w : Word) (hw : Even w.length) :
    |energy s (pad false w) - energy (s^2) w| ≤ budget C B*s := by
  refine (h.control.fold h.square.control w hw).trans ?_
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  unfold budget
  linarith only [show 0 ≤ C*s by positivity,show 0 ≤ B*s by positivity]

end TruthMines.StrictStability.Fine
end

-- Lower
/-! All words read on a genuine paperfolding clock have a uniform
lower score. Boundary losses are summable along the sequence of squared
scales. -/

noncomputable section

namespace TruthMines.StrictStability

theorem shave (w : Word) : ∃ v t : Word, w = v++t ∧ Even v.length ∧ t.length ≤ 1 := by
  let k := 2*(w.length/2)
  have he : k ≤ w.length := by unfold k; omega
  refine ⟨w.take k,w.drop k,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.length_take,min_eq_left he]
    exact even_two_mul _
  rw [List.length_drop]
  unfold k
  omega

theorem legal_unpad {n : ℕ} {w : Word} (h : Legal (n+1) w) :
    ∃ (p : Word) (a : Bool) (v t : Word), w = p ++ pad a v ++ t ∧
      p.length ≤ 1 ∧ t.length ≤ 1 ∧ Legal n v := by
  obtain ⟨x,b,h⟩ := h
  have aux (u : Word) (y : Z) (hu : Spells (n+1) b (2*y) u) :
      ∃ (a : Bool) (v t : Word), u = pad a v ++ t ∧ t.length ≤ 1 ∧ Legal n v := by
    obtain ⟨v,t,rfl,hv,ht⟩ := shave u
    obtain ⟨e,he⟩ := odd_dir y
    obtain ⟨v',h₁,h₂⟩ := spells_unpad he rfl _ hv ((spells_append _ _ _ _ _).mp hu).1
    exact ⟨_,v',t,by rw [h₁],ht,_,_,h₂⟩
  rcases shift_parity x with ⟨y,rfl⟩|⟨y,hy⟩
  · obtain ⟨a,v,t,he,ht,hv⟩ := aux _ _ h
    exact ⟨[],a,v,t,he,by decide,ht,hv⟩
  cases w with
  | nil => exact ⟨[],false,[],[],rfl,by simp,by simp,legal_nil _⟩
  | cons i w =>
    have hh := h.2
    rw [hy] at hh
    obtain ⟨a,v,t,he,ht,hv⟩ := aux _ _ hh
    exact ⟨[i],a,v,t,congrArg (List.cons i) he,by simp,ht,hv⟩

namespace Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem single (p : Word) (hp : p.length ≤ 1) :
    |energy s p| ≤ budget C B*s := by
  have hp' : (p.length:ℝ) ≤ 1 := by exact_mod_cast hp
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  refine (h.control.energy_bound p).trans ?_
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hp' (show 0 ≤ C*s by positivity),
    show 0 ≤ C*s by positivity,show 0 ≤ B*s by positivity]

theorem extend (p v t : Word) (hp : p.length ≤ 1) (ht : t.length ≤ 1) :
    energy s v - 4*(budget C B*s) ≤ energy s (p++v++t) := by
  linarith only [(abs_le.mp (h.quasi p v)).1,(abs_le.mp (h.quasi (p++v) t)).1,
    (abs_le.mp (h.single p hp)).1,(abs_le.mp (h.single t ht)).1]

theorem padded (a : Bool) (v : Word) :
    energy (s^2) v - 9*(budget C B*s) ≤ energy s (pad a v) := by
  let p : Word := if a then [false] else []
  let t : Word := if Even (p++v).length then [] else [false]
  have hp : p.length ≤ 1 := by unfold p; split <;> simp
  have ht : t.length ≤ 1 := by unfold t; split <;> simp
  have he : Even (p++v++t).length := by
    rw [List.length_append]
    unfold t
    split <;> simp only [List.length_nil,List.length_cons,Nat.add_zero,Nat.even_add_one] <;> assumption
  have hm := h.scale_cost _ he
  have hh : ∃ r q, pad false (p++v++t) = r ++ pad a v ++ q := by
    rw [pad_append,pad_append false p]
    have h₀ : (if Even p.length then false else !false) = a := by cases a <;> simp [p]
    rw [h₀]
    exact ⟨_,_,rfl⟩
  obtain ⟨r,q,hq⟩ := hh
  rw [hq] at hm
  have hs : s^2 ≤ s := pow_le_of_le_one h.pos.le h.le_one (by decide)
  linarith only [(abs_le.mp hm).1,h.sub_bound r (pad a v) q,h.square.extend p v t hp ht,
    mul_le_mul_of_nonneg_left hs h.budget_pos.le]

theorem legal_lower {n : ℕ} (w : Word) (hw : w.length ≤ 2^n) (hl : Legal n w) :
    -(26*(budget C B*s)) ≤ energy s w := by
  have hs := h.pos
  have hb := h.budget_pos
  induction n generalizing w s with
  | zero =>
    rw [pow_zero] at hw
    linarith only [(abs_le.mp (h.single w hw)).1,show 0 ≤ budget C B*s by positivity]
  | succ n ih =>
    obtain ⟨p,a,v,t,rfl,hp,ht,hv⟩ := legal_unpad hl
    rw [List.length_append,List.length_append,length_pad,pow_succ] at hw
    have hh : -(26*(budget C B*s^2)) ≤ energy (s^2) v :=
      ih h.square v (by omega) hv (by positivity)
    have h₂ : s^2 ≤ s/2 := by nlinarith [h.small]
    linarith only [h.extend p (pad a v) t hp ht,h.padded a v,hh,
      mul_le_mul_of_nonneg_left h₂ hb.le]

end Fine

end TruthMines.StrictStability
end

-- Extraction
/-!
Any uniformly high-scoring language contains arbitrarily long intervals
legal to each prescribed depth, provided its lengths are unbounded.
This assertion is local to one wire. It will be applied successively to
the wires of a finite controller.
-/

noncomputable section

namespace TruthMines.StrictStability

theorem clean_interval (N m : ℕ) (w : Word) (hw : (m+1)*N ≤ w.length) (hh : hits w ≤ m) :
    ∃ v : Word, v <:+: w ∧ N ≤ v.length ∧ Clean v := by
  induction m generalizing w with
  | zero =>
    rw [Nat.cast_zero] at hh
    exact ⟨w,⟨[],[],by simp⟩,by simpa using hw,le_antisymm hh (tally_nonneg _ _)⟩
  | succ m ih =>
    by_cases h : Clean w
    · exact ⟨w,⟨[],[],by simp⟩,(Nat.le_mul_of_pos_left N (by omega)).trans hw,h⟩
    obtain ⟨v,t,rfl,hv,_,he⟩ := first_cut w h
    by_cases hlen : N ≤ v.length
    · exact ⟨v,List.infix_append_left,hlen,hv⟩
    rw [List.length_append,Nat.succ_mul] at hw
    rw [he,Nat.cast_succ] at hh
    obtain ⟨u,hu,hl,hc⟩ := ih t (by omega) (by linarith)
    exact ⟨u,hu.trans List.infix_append_right,hl,hc⟩

theorem Legal.interval {k : ℕ} {u w : Word} (h : Legal k w) (hi : u <:+: w) :
    Legal k u := by
  obtain ⟨p,t,rfl⟩ := hi
  exact h.sub.1.sub.2

theorem pad_sub {u v : Word} (h : u <:+: v) (a : Bool) :
    ∃ b, pad b u <:+: pad a v := by
  obtain ⟨p,t,rfl⟩ := h
  rw [pad_append,pad_append a p]
  exact ⟨_,List.infix_append _ _ _⟩

namespace Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem infix_bound {u w : Word} (hi : u <:+: w) :
    energy s w ≤ energy s u + 4*(budget C B*s) := by
  obtain ⟨p,t,rfl⟩ := hi
  exact h.sub_bound p u t

theorem bounded_hits (L : ℝ) :
    ∃ m : ℕ, ∀ w, L ≤ energy s w → hits w ≤ m := by
  have hs := h.pos
  obtain ⟨m,hm⟩ := exists_nat_gt ((budget C B*s-L)/(s^8/2))
  rw [div_lt_iff₀ (by positivity)] at hm
  refine ⟨m,fun w hw => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < s^8/2 by positivity)
  linarith only [hm,hw,h.loss w]

theorem extract (k N : ℕ) (L : ℝ) :
    ∃ M : ℕ, ∀ w : Word, M ≤ w.length → L ≤ energy s w →
      ∃ u : Word, u <:+: w ∧ N ≤ u.length ∧ Legal k u := by
  induction k generalizing L s with
  | zero => exact ⟨N,fun w hw _ => ⟨w,⟨[],[],by simp⟩,hw,legal_zero w⟩⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := h.bounded_hits L
    obtain ⟨r,hr⟩ := ih h.square (L-9*(budget C B*s))
    refine ⟨(m+1)*(2*r+15),fun w hw hl => ?_⟩
    obtain ⟨u,hu,hlen,hc⟩ := clean_interval _ m w hw (hm w hl)
    obtain ⟨p,v,t,rfl,hp,hv,ht,_⟩ := hc.decompose u
    rw [List.length_append,List.length_append,length_pad] at hlen
    have hg : L - 9*(budget C B*s) ≤ energy (s^2) v := by
      linarith only [hl,h.infix_bound hu,h.sub_bound p (pad false v) t,
        (abs_le.mp (h.scale_cost v hv)).2]
    obtain ⟨z,hz,hN,hL⟩ := hr v (by omega) hg
    obtain ⟨a,ha⟩ := pad_sub hz false
    exact ⟨pad a z,ha.trans ((List.infix_append _ _ _).trans hu),
      by rw [length_pad]; omega,hL.pad a⟩

end Fine

end TruthMines.StrictStability
end

-- RationalClock
/-!
A fixed pair of rational matrices whose nonempty products are uniformly
comparable, in maximum entry, to the exponential of the real score.
Neither a change of basis over a number field nor an extra spectral
component is required.
-/

noncomputable section

namespace TruthMines.StrictStability

open Matrix Real

variable {U V : Type} [Fintype U] [Fintype V]

private theorem coordinate_bound [Nonempty V] (D : Matrix V U ℚ) :
    ∃ b : ℝ, ∀ {T : Type} (A : Matrix T V ℚ) i j, ∃ k,
      |((A*D) i j : ℝ)| ≤ exp b * |(A i k : ℝ)| := by
  let c := ∑ k, ∑ j, |(D k j:ℝ)|
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨log (1+c),fun {_} A i j => ?_⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun l => |(A i l:ℝ)|) Finset.univ_nonempty
  refine ⟨k,?_⟩
  rw [exp_log (by linarith),Matrix.mul_apply]
  push_cast
  calc
    _ ≤ ∑ l, |(A i l:ℝ) * (D l j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (∑ z, |(D l z:ℝ)|) * |(A i k:ℝ)| := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul,mul_comm]
      exact mul_le_mul (Finset.single_le_sum (f := fun z => |(D l z:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
        (hk _ hl) (abs_nonneg _) (by positivity)
    _ = c * |(A i k:ℝ)| := by rw [←Finset.sum_mul]
    _ ≤ _ := by gcongr; linarith

structure ClockMatrix (U : Type) [Fintype U] [DecidableEq U] where
  letters : Bool → Matrix U U ℚ
  C : ℝ
  B : ℝ
  radius : ℝ
  s : ℝ
  R : ℝ
  fine : Fine C B radius s
  upper (w : Word) (hw : w ≠ []) (i j : U) :
    |(wordProd letters w i j:ℝ)| ≤ exp (R + 210*energy s w)
  witness (w : Word) (hw : w ≠ []) :
    ∃ i j, exp (-R + 210*energy s w) ≤ |(wordProd letters w i j:ℝ)|

theorem interpolate_clock [DecidableEq U] {r : Word → ℚ} (P : Interpolator r U V)
    {C B δ s : ℝ} (h : Fine C B δ s) (hr : ∀ w, (r w:ℂ) = traced s w) :
    Nonempty (ClockMatrix U) := by
  let : Nonempty U := ⟨P.rows.zero⟩
  let : Nonempty V := ⟨P.cols.zero⟩
  obtain ⟨G,hG⟩ := inner_inverse (P.slice [])
  obtain ⟨a,ha⟩ := coordinate_bound G
  obtain ⟨b,hb⟩ := coordinate_bound (P.slice [])
  have hlog (w : Word) (hw : w ≠ []) :
      |log |(r w:ℝ)| - 210 * energy s w| ≤ 64*C*s := by
    rw [←Complex.norm_ratCast,hr]
    exact h.control.log_cost w hw
  have hn (w : Word) : 0 < |(r w:ℝ)| := by
    rw [←Complex.norm_ratCast,hr]
    exact norm_pos_iff.mpr (traced_ne h.control.range w)
  let R := max (a+64*C*s+840*(budget C B*s)) (b+64*C*s)
  refine ⟨P.letters G,C,B,δ,s,R,h,?_,?_⟩
  · intro w hw i j
    rw [P.product hG w hw]
    obtain ⟨k,hk⟩ := ha (P.slice w) i j
    refine hk.trans ?_
    let u := P.rows.word i ++ w ++ P.cols.word k
    change exp a * |(r u:ℝ)| ≤ _
    have hu : u ≠ [] := by simp [u,hw]
    have he := (abs_le.mp (hlog u hu)).2
    have hh : energy s u ≤ energy s w + 4*(budget C B*s) := h.sub_bound _ _ _
    rw [←exp_log (hn u),←exp_add,exp_le_exp]
    linarith only [he,hh,le_max_left (a+64*C*s+840*(budget C B*s)) (b+64*C*s)]
  · intro w hw
    obtain ⟨k,hk⟩ := hb (wordProd (P.letters G) w) P.rows.zero P.cols.zero
    rw [P.reconstruct hG,P.at_zero] at hk
    refine ⟨P.rows.zero,k,le_of_mul_le_mul_left ?_ (exp_pos b)⟩
    refine le_trans ?_ hk
    rw [←exp_add,←exp_log (hn w),exp_le_exp]
    linarith only [(abs_le.mp (hlog w hw)).1,le_max_right (a+64*C*s+840*(budget C B*s)) (b+64*C*s)]

theorem rational_clock :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U), Nonempty (ClockMatrix U) := by
  classical
  obtain ⟨C,B,δ,s,h⟩ := fine_rational
  choose r hr using traced_rational s h.pos h.control.range
  have hf : FiniteKernel (fun u v => (r (u++v):ℂ)) := by
    simp only [hr]
    exact finite_traced _
  obtain ⟨U,V,hU,hV,⟨P⟩⟩ := finite_representation r hf
  exact ⟨U,hU,inferInstance,interpolate_clock P h hr⟩

end TruthMines.StrictStability
end

-- Wires
/-! Independent clocks advance at the positive rates of a packet.
Their tensor product is indexed by the product of the state sets. -/

noncomputable section

namespace TruthMines.StrictStability

open Matrix Real

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

def wires (A : I → Matrix U U ℚ) : Matrix (I → U) (I → U) ℚ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq U] in
theorem wires_mul (A B : I → Matrix U U ℚ) :
    wires (fun i => A i * B i) = wires A * wires B := by
  ext x y
  simp only [wires,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

omit [DecidableEq I] [Fintype U] in
theorem wires_one : wires (fun _ : I => (1 : Matrix U U ℚ)) = 1 := by
  ext x y
  simp only [wires,Matrix.of_apply,Matrix.one_apply,Fintype.prod_boole,funext_iff]

variable (D : Device E I) (A : ClockMatrix U)

def payload (p : Packet D) : Matrix (I → U) (I → U) ℚ :=
  wires (fun i => wordProd A.letters (portion D p i))

theorem payload_prod (w : List (Packet D)) :
    wordProd (payload D A) w = wires (fun i => wordProd A.letters (tape D w i)) := by
  induction w with
  | nil => simp only [wordProd_nil,tape_nil,wires_one]
  | cons p w ih =>
    simp only [wordProd_cons,ih,tape_cons,wordProd_append,wires_mul,payload]

theorem payload_entry (w : List (Packet D)) (x y : I → U) :
    |(wordProd (payload D A) w x y:ℝ)| =
      ∏ i, |(wordProd A.letters (tape D w i) (x i) (y i):ℝ)| := by
  rw [payload_prod,wires,Matrix.of_apply,Rat.cast_prod,Finset.abs_prod]

theorem payload_upper (w : List (Packet D)) (hw : w ≠ []) (x y : I → U) :
    |(wordProd (payload D A) w x y:ℝ)| ≤
      exp (Fintype.card I*A.R + 210*∑ i, energy A.s (tape D w i)) := by
  rw [payload_entry]
  calc
    _ ≤ ∏ i, exp (A.R + 210*energy A.s (tape D w i)) := by
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ =>
        A.upper _ (tape_ne D hw i) _ _)
    _ = _ := by
      rw [←exp_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]

def threshold (I : Type) [Fintype I] (A : ClockMatrix U) : ℝ :=
  exp (Fintype.card I * (-A.R - 210*(26 * (budget A.C A.B * A.s))))

theorem payload_witness (w : List (Packet D)) (hw : w ≠ [])
    (hl : ∀ i, ∀ n, Legal n (tape D w i)) :
    ∃ x y, threshold I A ≤ |(wordProd (payload D A) w x y:ℝ)| := by
  choose x y hxy using fun i => A.witness (tape D w i) (tape_ne D hw i)
  refine ⟨x,y,?_⟩
  rw [payload_entry]
  let r := -A.R - 210*(26 * (budget A.C A.B * A.s))
  have he : threshold I A = ∏ _i : I, exp r := by
    rw [←exp_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  rw [he]
  refine Finset.prod_le_prod (fun _ _ => (exp_pos _).le) ?_
  intro i _
  refine (exp_le_exp.mpr ?_).trans (hxy i)
  have hh := A.fine.legal_lower (tape D w i) Nat.lt_two_pow_self.le (hl i _)
  unfold r
  linarith

def floorScore (I : Type) [Fintype I] (A : ClockMatrix U) (ε : ℝ) :=
  (log ε - Fintype.card I * A.R) / 210 - Fintype.card I * (budget A.C A.B * A.s)

theorem payload_high (w : List (Packet D)) (hw : w ≠ []) (x y : I → U) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ |(wordProd (payload D A) w x y:ℝ)|) (i : I) :
    floorScore I A ε ≤ energy A.s (tape D w i) := by
  have hh := he.trans (payload_upper D A w hw x y)
  rw [←exp_log hε,exp_le_exp] at hh
  have ht := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => budget A.C A.B * A.s - energy A.s (tape D w j))
    (fun j _ => sub_nonneg.mpr (A.fine.upper _)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hb := A.fine.budget_pos
  have hs := A.fine.pos
  unfold floorScore
  linarith [show 0 ≤ budget A.C A.B * A.s by positivity]

end TruthMines.StrictStability
end

-- Stability
/-!
Strict stability under arbitrary switching in the maximum entry norm.
This norm and the induced row-sum norm differ by at most the dimension.
We give both the uniform convergence and exponential formulations.
-/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology Matrix

variable {S U : Type} [Fintype U] [DecidableEq U]

/-- Every length, every switching sequence, and every entry share the
same exponential estimate. The empty product is the identity. -/
def StrictlyStable (A : S → Matrix U U ℚ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (w : List S) (i j : U),
    |(wordProd A w i j:ℝ)| ≤ C * ρ^w.length

def Decays (A : S → Matrix U U ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (w : List S), N ≤ w.length → ∀ i j,
    |(wordProd A w i j:ℝ)| < ε

theorem StrictlyStable.decays {A : S → Matrix U U ℚ} (h : StrictlyStable A) : Decays A := by
  obtain ⟨C,ρ,_,hp,hr,he⟩ := h
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨N,fun w hw i j => (he w i j).trans_lt (hN _ hw)⟩

private theorem finite_margin [Finite S] (A : S → Matrix U U ℚ) (n : ℕ)
    (ρ : ℝ) (hp : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (w : List S), w.length ≤ n → ∀ i j,
      |(wordProd A w i j:ℝ)| ≤ C * ρ^w.length := by
  let f := fun t : List S × U × U => |(wordProd A t.1 t.2.1 t.2.2:ℝ)| / ρ^t.1.length
  have h := (List.finite_length_le S n).prod (Set.finite_univ (α := U × U))
  obtain ⟨B,hB⟩ := (h.image f).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun w hw i j => ?_⟩
  apply (div_le_iff₀ (pow_pos hp _)).mp
  exact le_trans (hB ⟨(w,i,j),⟨hw,Set.mem_univ _⟩,rfl⟩) (le_max_right _ _)

omit [DecidableEq U] in
private theorem mul_entry {A B : Matrix U U ℚ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ a) (hB : ∀ i j, |(B i j:ℝ)| ≤ b)
    (i j : U) : |((A*B) i j:ℝ)| ≤ Fintype.card U * (a*b) := by
  rw [Matrix.mul_apply,Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [←nsmul_eq_mul,←Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro k _
  rw [Rat.cast_mul,abs_mul]
  exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ha

theorem Decays.strict [Finite S] [Nonempty U] {A : S → Matrix U U ℚ}
    (h : Decays A) : StrictlyStable A := by
  let d := (Fintype.card U:ℝ)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := h (1/(2*d)) (by positivity)
  let n := N+1
  let ρ := (1/2:ℝ)^((n:ℝ)⁻¹)
  have hn : 0 < n := Nat.succ_pos _
  have hr : ρ^n = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hn.ne'
  have hp : 0 < ρ := by unfold ρ; positivity
  have hl : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨C,hC,hf⟩ := finite_margin A n ρ hp
  refine ⟨C,ρ,hC,hp,hl,fun w => ?_⟩
  induction w using WellFounded.induction (measure (fun w : List S => w.length)).wf with
  | h w ih =>
    by_cases hw : w.length ≤ n
    · exact hf w hw
    have hu : N ≤ (w.take n).length := by rw [List.length_take]; unfold n at *; omega
    have hv := ih (w.drop n) (by
      change (w.drop n).length < w.length
      rw [List.length_drop]
      omega)
    intro i j
    rw [←List.take_append_drop n w,wordProd_append,List.length_append,
      List.length_take,min_eq_left (by omega),pow_add,hr]
    refine (mul_entry (by positivity : 0 ≤ 1/(2*d))
      (fun i j => (hN _ hu i j).le) hv i j).trans ?_
    change d * _ ≤ _
    exact le_of_eq (by field_simp)

theorem stable_iff_decay [Finite S] [Nonempty U] (A : S → Matrix U U ℚ) :
    StrictlyStable A ↔ Decays A := ⟨StrictlyStable.decays,Decays.strict⟩

end TruthMines.StrictStability
end

-- Routing
/-!
The switching alphabet has one matrix per packet. The state consists of
a cyclic counter, the one-bit controller state, and the tensor of wire
states. From any state only a single next control block is possible.
-/

noncomputable section

namespace TruthMines.StrictStability

open Matrix
open scoped Classical

abbrev Counter (M : ℕ) := Fin (2^M) × Bool
abbrev Index (M : ℕ) (I U : Type) := Counter M × (I → U)

def tick (M r : ℕ) : Fin (2^M) :=
  ⟨r % 2^M,Nat.mod_lt _ (by positivity)⟩

@[simp] theorem tick_val (M r : ℕ) : (tick M r).val = r % 2^M := rfl
@[simp] theorem tick_fin {M : ℕ} (a : Fin (2^M)) : tick M a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem tick_step (M r : ℕ) : tick M ((tick M r).val+1) = tick M (r+1) := by
  apply Fin.ext
  exact (Nat.mod_modEq _ _).add_right 1

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U) (M : ℕ)

def switches (p : Packet D) : Matrix (Index M I U) (Index M I U) ℚ :=
  Matrix.of fun z z' =>
    if admissibleEdge D M z.1.1.val z.1.2 p.1 then
      if z'.1 = (tick M (z.1.1.val+1),D.dst p.1) then payload D A p z.2 z'.2 else 0
    else 0

omit [DecidableEq I] in
theorem row_step (hm : 0 < M) (p : Packet D) (r : ℕ) (d : Bool)
    (x : I → U) (z : Index M I U) :
    switches D A M p ((tick M r,d),x) z =
    if admissibleEdge D M r d p.1 then
      if z.1 = (tick M (r+1),D.dst p.1) then payload D A p x z.2 else 0
    else 0 := by
  have hh : (tick M r).val ≡ r [MOD 2^M] := Nat.mod_modEq _ _
  simp only [switches,Matrix.of_apply,test_mod D hm hh,tick_step]

theorem routed (hm : 0 < M) (w : List (Packet D)) (r : ℕ) (d : Bool)
    (x : I → U) (q : Counter M) (y : I → U) :
    wordProd (switches D A M) w ((tick M r,d),x) (q,y) =
      if Walk D M r d w then
        if q = (tick M (r+w.length),finish D d w) then wordProd (payload D A) w x y else 0
      else 0 := by
  induction w generalizing r d x with
  | nil =>
    simp only [wordProd_nil,List.length_nil,Nat.add_zero,Walk,finish,Matrix.one_apply,
      Prod.mk.injEq]
    obtain ⟨t,b⟩ := q
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  | cons p w ih =>
    rw [wordProd_cons,Matrix.mul_apply,Fintype.sum_prod_type,Walk]
    simp only [row_step D A M hm]
    by_cases he : admissibleEdge D M r d p.1
    · simp only [if_pos he,ite_mul,zero_mul,Finset.sum_ite_irrel,
        Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      simp only [ih,finish,List.length_cons,show r+1+w.length = r+(w.length+1) by omega]
      simp only [wordProd_cons,Matrix.mul_apply]
      split_ifs <;> simp_all
    · simp [he]

theorem entry_of_walk (hm : 0 < M) (w : List (Packet D)) (r : ℕ) (d : Bool)
    (h : Walk D M r d w) (x y : I → U) :
    ∃ i j, wordProd (switches D A M) w i j = wordProd (payload D A) w x y := by
  refine ⟨((tick M r,d),x),((tick M (r+w.length),finish D d w),y),?_⟩
  rw [routed D A M hm,if_pos h,if_pos rfl]

theorem walk_of_entry (hm : 0 < M) (w : List (Packet D)) (i j : Index M I U)
    (h : wordProd (switches D A M) w i j ≠ 0) :
    Walk D M i.1.1.val i.1.2 w ∧
      wordProd (switches D A M) w i j = wordProd (payload D A) w i.2 j.2 := by
  obtain ⟨⟨r,d⟩,x⟩ := i
  obtain ⟨q,y⟩ := j
  have he := routed D A M hm w r.val d x q y
  rw [tick_fin] at he
  rw [he] at h ⊢
  split_ifs at h ⊢ <;> simp_all

end TruthMines.StrictStability
end

-- ManyWires
/-! Simultaneous extraction of intervals for a controller with finitely
many wires. Cutting the packet path can reduce any one score by at most
a fixed amount. -/

noncomputable section

namespace TruthMines.StrictStability

variable {E I U : Type} [Finite E] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U)

omit [Fintype I] [DecidableEq I] in
theorem extract_packet (L : ℝ) (i : I) (k N : ℕ) :
    ∃ M, ∀ w : List (Packet D), M ≤ w.length → L ≤ energy A.s (tape D w i) →
      ∃ v, v <:+: w ∧ N ≤ v.length ∧ Legal k (tape D v i) := by
  obtain ⟨K,hK,hs⟩ := speed_bound D i
  obtain ⟨M,hM⟩ := A.fine.extract k (N*K+K) L
  refine ⟨M,fun w hw he => ?_⟩
  obtain ⟨u,hu,hlen,hl⟩ := hM _ (hw.trans (tape_length D w i)) he
  obtain ⟨v,hv,hv',ht⟩ := align_tape D hK hs hu N hlen
  exact ⟨v,hv,hv',hl.interval ht⟩

omit [Fintype I] in
theorem many_extract (L : ℝ) (k N : ℕ) (J : Finset I) :
    ∃ M, ∀ w : List (Packet D), M ≤ w.length → (∀ i, L ≤ energy A.s (tape D w i)) →
      ∃ v, v <:+: w ∧ N ≤ v.length ∧ ∀ i ∈ J, Legal k (tape D v i) := by
  induction J using Finset.induction_on generalizing N with
  | empty => exact ⟨N,fun w hw _ => ⟨w,⟨[],[],by simp⟩,hw,by simp⟩⟩
  | @insert i J _ ih =>
    obtain ⟨K,hK⟩ := extract_packet D A (L-4*(budget A.C A.B*A.s)) i k N
    obtain ⟨M,hM⟩ := ih K
    refine ⟨M,fun w hw he => ?_⟩
    obtain ⟨u,hu,hlen,hl⟩ := hM w hw he
    have hg := A.fine.infix_bound (tape_infix D hu i)
    obtain ⟨v,hv,hv',ht⟩ := hK u hlen (by linarith [he i])
    refine ⟨v,hv.trans hu,hv',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ht
    exact (hl j hj).interval (tape_infix D hv j)

/-- Finite approximations with the same precision on every wire. -/
def Approximates (M : ℕ) :=
  ∀ k N : ℕ, ∃ (r : ℕ) (d : Bool) (w : List (Packet D)),
    N ≤ w.length ∧ Walk D M r d w ∧ ∀ i, Legal k (tape D w i)

theorem approximates_of_not_decay {M : ℕ} (hm : 0 < M) (h : ¬ Decays (switches D A M)) :
    Approximates D M := by
  unfold Decays at h
  push Not at h
  obtain ⟨ε,hε,h⟩ := h
  intro k N
  obtain ⟨R,hR⟩ := many_extract D A (floorScore I A ε) k N Finset.univ
  obtain ⟨w,hw,i,j,he⟩ := h (R+1)
  have hn : wordProd (switches D A M) w i j ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero,abs_zero] at he
    linarith
  obtain ⟨hp,hq⟩ := walk_of_entry D A M hm w i j hn
  rw [hq] at he
  have hh := payload_high D A w (List.length_pos_iff.mp (by omega)) i.2 j.2 hε he
  obtain ⟨v,hv,hv',ht⟩ := hR w (by omega) hh
  obtain ⟨r,d,hr⟩ := walk_infix D hp hv
  exact ⟨r,d,v,hv',hr,fun i => ht i (Finset.mem_univ _)⟩

end TruthMines.StrictStability
end

-- Playback
/-! Completing a path to packets. Every unobserved letter can be filled
from its wire's clock. -/

noncomputable section

namespace TruthMines.StrictStability

def segment {S : Type} (f : ℕ → S) : ℕ → List S
  | 0 => []
  | n+1 => segment f n ++ [f (n+1)]

@[simp] theorem segment_length {S : Type} (f : ℕ → S) (n : ℕ) :
    (segment f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [segment,ih]

theorem fill (b : ℕ → Bool) (x : Z) (n : ℕ) :
    ∃ w : List.Vector Bool n, ∀ k, Spells k b x w.val := by
  induction n generalizing x with
  | zero => exact ⟨⟨[],rfl⟩,fun _ => trivial⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := Clock.At.exists ⟨0,b⟩ (x+1)
    obtain ⟨w,hw⟩ := ih (x+1)
    refine ⟨⟨a::w.val,by simp [w.property]⟩,fun k => ⟨?_,hw k⟩⟩
    exact fun _ _ _ h => ha (by simpa using h)

variable {E I U : Type} {D : Device E I} {M r : ℕ} {e : ℕ → E}

theorem segment_time (p : ℕ → Packet D) (i : I) (n : ℕ) :
    (tape D (segment p n) i).length = time (fun t => D.speed (p t).1 i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [time,segment,ih]

theorem finish_segment (p : ℕ → Packet D) (d : Bool) (n : ℕ) :
    finish D d (segment p (n+1)) = D.dst (p (n+1)).1 := by
  rw [segment,finish_append]
  rfl

theorem Path.play (h : Path D M r e) (p : ℕ → Packet D) (hp : ∀ t, (p t).1 = e t)
    (n : ℕ) : Walk D M r (D.src (e 1)) (segment p n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [segment,walk_append,segment_length,Walk,Walk,hp]
    refine ⟨ih,⟨?_,?_⟩,trivial⟩
    · cases n with
      | zero => rfl
      | succ n => rw [finish_segment,hp]; exact h.glue _ (by omega)
    rw [Nat.add_assoc]
    exact h.edge _ (by omega)

theorem Path.packets (h : Path D M r e) :
    ∃ p : ℕ → Packet D, (∀ t, (p t).1 = e t) ∧ ∀ n i k, Legal k (tape D (segment p n) i) := by
  choose A ha using h.clocks
  let x := fun i n => coord (fun t => D.speed (e t) i) n - (A i).origin
  choose f hf using fun t i => fill (A i).bit (x i (t-1)) (D.speed (e t) i - 1)
  let p := fun t => (⟨e t,f t⟩ : Packet D)
  refine ⟨p,fun _ => rfl,fun n i k => ⟨x i 0,(A i).bit,?_⟩⟩
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [segment,tape_append,spells_append,segment_time]
    refine ⟨ih,?_⟩
    have he : x i 0 + (time (fun t => D.speed (p t).1 i) n:Z) = x i n := by
      unfold x
      rw [coord_zero]
      unfold coord p
      abel
    rw [he,tape_cons,tape_nil,List.append_nil,portion,spells_append]
    refine ⟨hf (n+1) i k,?_,trivial⟩
    intro j _ b hb
    refine ha i (n+1) (by omega) (j := j) (e := b) ?_
    rw [coord_succ]
    have hn : ((p (n+1)).2 i).val.length + 1 = D.speed (e (n+1)) i := by
      rw [((p (n+1)).2 i).property]
      change D.speed (e (n+1)) i - 1 + 1 = _
      have := D.positive (e (n+1)) i
      omega
    rw [←hn,Nat.cast_succ]
    convert hb using 1
    unfold x
    abel

variable [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

theorem runs_not_decay (A : ClockMatrix U) (hm : 0 < M) (h : D.Runs M) :
    ¬ Decays (switches D A M) := by
  obtain ⟨r,e,h⟩ := h
  obtain ⟨p,hp,hl⟩ := h.packets
  intro hd
  obtain ⟨N,hN⟩ := hd (threshold I A) (Real.exp_pos _)
  have hn : segment p (N+1) ≠ [] := List.length_pos_iff.mp (by simp)
  obtain ⟨x,y,hxy⟩ := payload_witness D A _ hn (hl _)
  obtain ⟨i,j,hij⟩ := entry_of_walk D A M hm _ _ _ (h.play p hp (N+1)) x y
  have hh := hN (segment p (N+1)) (by simp) i j
  rw [hij] at hh
  exact hh.not_ge hxy

end TruthMines.StrictStability
end

-- Trials
/-! Compactness will only see the last letter of each packet. This
module projects the finite walks to those observations. -/

noncomputable section

namespace TruthMines.StrictStability

theorem segment_take {S : Type} (w : List S) (a : S) (n : ℕ) (hn : n ≤ w.length) :
    segment (fun i => w.getD (i-1) a) n = w.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment,ih (by omega),List.take_succ_eq_append_getElem hn]
    simp [List.getD,show n < w.length from hn]

variable {E I : Type} (D : Device E I)

structure Trial (M n : ℕ) (r : Fin (2^M)) (e : ℕ → E) (x : I → Z)
    (b : I → ℕ → Bool) : Prop where
  edge (t : ℕ) (ht : 0 < t) (hn : t ≤ n) :
    D.allow (e t) (2^M ∣ r.val+t) (¬2 ∣ r.val+t)
  glue (t : ℕ) (ht : 0 < t) (hn : t+1 ≤ n) : D.src (e (t+1)) = D.dst (e t)
  obs (i : I) (t : ℕ) (ht : 0 < t) (hn : t ≤ n) :
    Sees n (b i) (x i + coord (fun j => D.speed (e j) i) t) (D.out (e t) i)

variable {D} {M n : ℕ} {r : Fin (2^M)} {d : Bool}

theorem sees_packet (p : ℕ → Packet D) (i : I) (x : Z) (b : ℕ → Bool)
    (k t : ℕ) (h : Spells k b x (tape D (segment p (t+1)) i)) :
    Sees k b (x + coord (fun j => D.speed (p j).1 i) (t+1)) (D.out (p (t+1)).1 i) := by
  rw [segment,tape_append,tape_cons,tape_nil,List.append_nil,portion,
    spells_append,spells_append,segment_time] at h
  have hh := h.2.2.1
  have hl : ((p (t+1)).2 i).val.length + 1 = D.speed (p (t+1)).1 i := by
    rw [((p (t+1)).2 i).property]
    have := D.positive (p (t+1)).1 i
    omega
  rw [coord_succ,←hl,Nat.cast_succ]
  convert hh using 1
  unfold coord
  abel

theorem trial_of_walk (p : ℕ → Packet D)
    (h : ∀ t, t ≤ n → Walk D M r.val d (segment p t))
    (x : I → Z) (b : I → ℕ → Bool)
    (hp : ∀ i t, t ≤ n → Spells n (b i) (x i) (tape D (segment p t) i)) :
    Trial D M n r (fun j => (p j).1) x b := by
  have hh (t : ℕ) (ht : t+1 ≤ n) :
      admissibleEdge D M (r.val+t) (finish D d (segment p t)) (p (t+1)).1 := by
    have hg := h (t+1) ht
    rw [segment,walk_append,segment_length,Walk] at hg
    exact hg.2.1
  constructor
  · intro t ht hn
    obtain _|t := t
    · omega
    simpa [Nat.add_assoc] using (hh t hn).2
  · intro t ht hn
    obtain _|t := t
    · omega
    simpa [finish_segment] using (hh (t+1) hn).1
  · intro i t ht hn
    obtain _|t := t
    · omega
    exact sees_packet p i (x i) (b i) n t (hp i _ hn)

theorem trials (hm : 0 < M) (h : Approximates D M) (n : ℕ) :
    ∃ r e x b, Trial D M n r e x b := by
  obtain ⟨r,d,w,hn,hw,hl⟩ := h n (n+1)
  have he : 0 < w.length := by omega
  let p := fun i : ℕ => w.getD (i-1) w[0]
  have hs (t) (ht : t ≤ n) : ∃ v, w = segment p t ++ v := by
    refine ⟨w.drop t,?_⟩
    rw [show segment p t = w.take t from segment_take w _ t (by omega),List.take_append_drop]
  choose x b hb using hl
  refine ⟨tick M r,fun j => (p j).1,x,b,trial_of_walk p (d := d) ?_ x b ?_⟩
  · intro t ht
    obtain ⟨v,hv⟩ := hs t ht
    rw [hv,walk_append] at hw
    exact (walk_mod D hm (Nat.mod_modEq r (2^M)) _ _).mpr hw.1
  · intro i t ht
    obtain ⟨v,hv⟩ := hs t ht
    have hh := hb i
    rw [hv,tape_append,spells_append] at hh
    exact hh.1

end TruthMines.StrictStability
end

-- Compactness
/-! Compactness in the edge sequence, the 2-adic origins and the
orientation bits. The singular input creates no closure condition. -/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology

private theorem fixed_limit {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    {f : ℕ → X} {x : X} (h : Tendsto f atTop (𝓝 x)) :
    ∀ᶠ n in atTop, f n = x := by rwa [nhds_discrete,tendsto_pure] at h

private theorem near_limit {f : ℕ → Z} {x : Z} (h : Tendsto f atTop (𝓝 x)) (k : ℕ) :
    ∀ᶠ n in atTop, Near k (f n) x := by
  have ht := (h.sub_const x).norm
  have he : ‖x-x‖ < (↑(2:ℕ):ℝ)^(-(k:ℤ)) := by rw [sub_self,norm_zero]; positivity
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow (f n - x) k).mp (le_of_lt hn)
  simpa [Near,Ideal.mem_span_singleton] using hh

variable {E I : Type} {D : Device E I} {M : ℕ}

private theorem coord_limit (a : ℕ → ℕ → E) (e : ℕ → E)
    (h : ∀ t, ∀ᶠ n in atTop, a n t = e t) (i : I) (t : ℕ) :
    ∀ᶠ n in atTop, coord (fun j => D.speed (a n j) i) t = coord (fun j => D.speed (e j) i) t := by
  induction t with
  | zero => simp [coord_zero]
  | succ t ih =>
    filter_upwards [ih,h (t+1)] with n hn he
    rw [coord_succ,coord_succ,hn,he]

private theorem runs_of_limit
    (r : Fin (2^M)) (e : ℕ → E) (x : I → Z) (b : I → ℕ → Bool)
    (φ : ℕ → ℕ) (R : ℕ → Fin (2^M)) (a : ℕ → ℕ → E)
    (X : ℕ → I → Z) (B : ℕ → I → ℕ → Bool)
    (h : ∀ n, Trial D M (φ n) (R n) (a n) (X n) (B n))
    (hφ : Tendsto φ atTop atTop)
    (hr : ∀ᶠ n in atTop, R n = r)
    (he : ∀ t, ∀ᶠ n in atTop, a n t = e t)
    (hx : ∀ i k, ∀ᶠ n in atTop, Near k (X n i) (x i))
    (hb : ∀ i k, ∀ᶠ n in atTop, B n i k = b i k) : D.Runs M := by
  have large (m : ℕ) : ∀ᶠ n in atTop, m ≤ φ n := hφ.eventually (eventually_ge_atTop _)
  refine ⟨r.val,e,?_,?_,?_⟩
  · intro t ht
    obtain ⟨n,hn,hr',he'⟩ := ((large t).and (hr.and (he t))).exists
    have hh := (h n).edge t ht hn
    rw [hr',he'] at hh
    exact hh
  · intro t ht
    obtain ⟨n,hn,hl,hr'⟩ := ((large (t+1)).and ((he t).and (he (t+1)))).exists
    have hh := (h n).glue t ht hn
    rw [hl,hr'] at hh
    exact hh
  intro i
  refine ⟨⟨-x i,b i⟩,?_⟩
  intro t ht j u hu
  change Dir j u (_ - -x i) at hu
  rw [sub_neg_eq_add,add_comm] at hu
  obtain ⟨n,hn,hj,he',hc,hx',hb'⟩ :=
    ((large t).and ((large (j+1)).and ((he t).and ((coord_limit (D := D) a e he i t).and
      ((hx i (j+2)).and (hb i j)))))).exists
  have hh := (h n).obs i t ht hn
  rw [hc,he'] at hh
  have hh' := hh hj (hu.move (hx'.add_right _))
  rw [hb'] at hh'
  exact hh'

theorem Approximates.runs [Finite E] [Finite I] (h : Approximates D M) (hm : 0 < M) :
    D.Runs M := by
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  choose r e x b ht using trials hm h
  let f := fun n => (r n,e n,x n,b n)
  obtain ⟨⟨r₀,e₀,x₀,b₀⟩,φ,hφ,hf⟩ := CompactSpace.tendsto_subseq f
  refine runs_of_limit r₀ e₀ x₀ b₀ φ (r ∘ φ) (e ∘ φ) (x ∘ φ) (b ∘ φ)
    (fun n => ht (φ n)) hφ.tendsto_atTop (fixed_limit hf.fst_nhds) ?_ ?_ ?_
  · intro t
    exact fixed_limit (tendsto_pi_nhds.mp hf.snd_nhds.fst_nhds t)
  · intro i k
    exact near_limit (tendsto_pi_nhds.mp hf.snd_nhds.snd_nhds.fst_nhds i) k
  · intro i j
    exact fixed_limit (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf.snd_nhds.snd_nhds.snd_nhds i) j)

namespace ClockMatrix

theorem states {U : Type} [Fintype U] [DecidableEq U] (A : ClockMatrix U) : Nonempty U := by
  obtain ⟨i,_⟩ := A.witness [false] (by simp)
  exact ⟨i⟩

end ClockMatrix

theorem switches_iff [Fintype E] [Fintype I] [DecidableEq I] {U : Type} [Fintype U] [DecidableEq U]
    (D : Device E I) (A : ClockMatrix U) (hm : 0 < M) :
    StrictlyStable (switches D A M) ↔ ¬D.Runs M := by
  classical
  have : Nonempty U := A.states
  rw [stable_iff_decay]
  exact ⟨fun h k => runs_not_decay A hm k h,fun h => by
    by_contra hn
    exact h ((approximates_of_not_decay D A hm hn).runs hm)⟩

end TruthMines.StrictStability
end

-- Tables
/-! Explicit rational matrices with natural-number indices.
The finite controller and clock determine fixed lookup tables. Only the
phase coordinate varies with the input. -/

noncomputable section

namespace TruthMines.StrictStability

/-- A list of matrices, each a list of rows of numerator-denominator pairs. -/
abbrev Table := List (List (List (ℤ × ℕ)))

def fraction (q : ℚ) : ℤ × ℕ := (q.num, q.den)

def table {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) : Table :=
  List.ofFn fun e => List.ofFn fun i => List.ofFn fun j => fraction (A e i j)

variable {S X : Type} [Fintype X] [DecidableEq X] {k d : ℕ}

def present (A : S → Matrix X X ℚ) (e : Fin k ≃ S) (h : Fin d ≃ X) :
    Fin k → Matrix (Fin d) (Fin d) ℚ := fun a => Matrix.of fun i j => A (e a) (h i) (h j)

theorem present_product (A : S → Matrix X X ℚ) (e : Fin k ≃ S) (h : Fin d ≃ X)
    (w : List (Fin k)) (i j : Fin d) :
    wordProd (present A e h) w i j = wordProd A (w.map e) (h i) (h j) := by
  induction w generalizing i with
  | nil => simp [Matrix.one_apply]
  | cons a w ih =>
    rw [List.map_cons,wordProd_cons,wordProd_cons,Matrix.mul_apply,Matrix.mul_apply]
    simp only [present,Matrix.of_apply] at ih ⊢
    simp only [ih]
    exact h.sum_comp (fun t => A (e a) (h i) t * wordProd A (w.map e) t (h j))

theorem present_iff (A : S → Matrix X X ℚ) (e : Fin k ≃ S) (h : Fin d ≃ X) :
    StrictlyStable (present A e h) ↔ StrictlyStable A := by
  constructor
  · rintro ⟨C,ρ,hC,hp,hr,b⟩
    refine ⟨C,ρ,hC,hp,hr,fun w i j => ?_⟩
    simpa [present_product,List.map_map,Function.comp_def] using
      b (w.map e.symm) (h.symm i) (h.symm j)
  · rintro ⟨C,ρ,hC,hp,hr,b⟩
    refine ⟨C,ρ,hC,hp,hr,fun w i j => ?_⟩
    rw [present_product]
    simpa using b (w.map e) (h i) (h j)

variable {E I U : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

abbrev width (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] :=
  Fintype.card (Bool × (I → U))

def localState (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] :
    Fin (width I U) ≃ Bool × (I → U) := (Fintype.equivFin _).symm

def phaseState (M : ℕ) :
    Fin (2^M * width I U) ≃ Index M I U :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) (localState I U)).trans
    (Equiv.prodAssoc _ _ _).symm)

def display (D : Device E I) (A : ClockMatrix U) (M : ℕ) :
    Fin (Fintype.card (Packet D)) →
      Matrix (Fin (2^M * width I U)) (Fin (2^M * width I U)) ℚ :=
  present (switches D A M) (Fintype.equivFin _).symm (phaseState M)

theorem display_iff (D : Device E I) (A : ClockMatrix U) {M : ℕ} (hm : 0 < M) :
    StrictlyStable (display D A M) ↔ ¬D.Runs M := by
  rw [display,present_iff,switches_iff _ _ hm]

end TruthMines.StrictStability
end

-- Lookup
/-! Only the two local indices and three Boolean tests are required to
recover a matrix entry from a fixed finite table. -/

noncomputable section

namespace TruthMines.StrictStability

abbrev Address (q : ℕ) := Fin q × Fin q × Bool × Bool × Bool

def residue {q : ℕ} (h : 0 < q) (i : ℕ) : Fin q := ⟨i % q, Nat.mod_lt _ h⟩

def address {q : ℕ} (h : 0 < q) (M i j : ℕ) : Address q :=
  (residue h i, residue h j, decide ((i/q+1) % (2^M) = 0),
    decide (¬(i/q+1) % 2 = 0), decide (j/q = (i/q+1) % (2^M)))

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U)

theorem width_pos (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] [Nonempty U] :
    0 < width I U := Fintype.card_pos

open scoped Classical in
def lookup (p : Packet D) (x : Address (width I U)) : ℤ × ℕ :=
  let u := localState I U x.1
  let v := localState I U x.2.1
  fraction (if D.src p.1 = u.1 ∧ D.allow p.1 (x.2.2.1 = true) (x.2.2.2.1 = true) then
    if x.2.2.2.2 = true ∧ v.1 = D.dst p.1 then payload D A p u.2 v.2 else 0
    else 0)

theorem lookup_eq [Fintype E] [Nonempty U] (M : ℕ) (e : Fin (Fintype.card (Packet D)))
    (i j : Fin (2^M * width I U)) :
    lookup D A ((Fintype.equivFin _).symm e) (address (width_pos I U) M i.val j.val) =
      fraction (display D A M e i j) := by
  classical
  have he (k : Fin (2^M * width I U)) : phaseState (I := I) (U := U) M k =
      ((k.divNat,(localState I U (residue (width_pos I U) k.val)).1),
       (localState I U (residue (width_pos I U) k.val)).2) := rfl
  simp only [lookup,address,decide_eq_true_eq,display,present,switches,Matrix.of_apply,he,
    admissibleEdge,Nat.dvd_iff_mod_eq_zero,Prod.mk.injEq,Fin.ext_iff,tick_val]
  rfl

end TruthMines.StrictStability
end

-- Effective
/-!
The controller and the rational clock can be chosen by existence alone.
Their contribution is a function on a *fixed finite domain*. We prove
primitive recursiveness of the entire nested list of reduced fractions
as the input varies.
-/

noncomputable section

namespace TruthMines.StrictStability

private theorem primrec_two_pow : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
  have hb : Primrec₂ (fun (_ x : ℕ) => x*2) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1) hb).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply',pow_succ,ih]

private theorem primrec_address {q : ℕ} (h : 0 < q) :
    Primrec (fun a : (ℕ × ℕ) × ℕ => address h a.1.1 a.1.2 a.2) := by
  have hi : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun a : (ℕ × ℕ) × ℕ => a.2) := Primrec.snd
  have hm : Primrec (fun a : (ℕ × ℕ) × ℕ => 2^a.1.1 : (ℕ × ℕ) × ℕ → ℕ) :=
    primrec_two_pow.comp (Primrec.fst.comp Primrec.fst)
  have he : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2 / q + 1) :=
    Primrec.nat_add.comp (Primrec.nat_div.comp hi (Primrec.const q)) (Primrec.const 1)
  have hr := Primrec.nat_mod.comp he hm
  have hf : Primrec (residue h) :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const q))
  exact (hf.comp hi).pair ((hf.comp hj).pair
    ((Primrec.eq.comp hr (Primrec.const 0)).decide.pair
    ((Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2))
      (Primrec.const 0)).not.decide.pair
    (Primrec.eq.comp (Primrec.nat_div.comp hj (Primrec.const q)) hr).decide)))

private theorem primrec_tabulate {α β : Type} [Primcodable α] [Primcodable β]
    {d : α → ℕ} {f : α → ℕ → β} (hd : Primrec d) (hf : Primrec₂ f) :
    Primrec (fun a => List.ofFn fun i : Fin (d a) => f a i.val) := by
  refine (Primrec.list_map (Primrec.list_range.comp hd) hf).of_eq ?_
  intro a
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem primrec_square {β : Type} [Primcodable β] {d : ℕ → ℕ} (hd : Primrec d)
    (f : ℕ → ℕ → ℕ → β)
    (hf : Primrec (fun a : (ℕ × ℕ) × ℕ => f a.1.1 a.1.2 a.2)) :
    Primrec (fun a => List.ofFn fun i : Fin (d a) =>
      List.ofFn fun j : Fin (d a) => f a i.val j.val) := by
  apply primrec_tabulate (f := fun a i =>
    List.ofFn fun j : Fin (d a) => f a i j.val) hd
  exact primrec_tabulate (f := fun a : ℕ × ℕ => fun j => f a.1 a.2 j)
    (hd.comp Primrec.fst) hf

variable {E I U : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

theorem display_primrec (D : Device E I) (A : ClockMatrix U) :
    Primrec (fun n : ℕ => table (display D A (2^n))) := by
  let : Nonempty U := A.states
  suffices hh : Primrec (fun m => table (display D A m)) from hh.comp primrec_two_pow
  apply Primrec.list_ofFn (f := fun e m =>
    List.ofFn fun i => List.ofFn fun j => fraction (display D A m e i j))
  intro e
  have ht := Primrec.dom_finite (lookup D A ((Fintype.equivFin _).symm e))
  have hd := Primrec.nat_mul.comp primrec_two_pow (Primrec.const (width I U))
  refine (primrec_square hd (fun m i j => lookup D A ((Fintype.equivFin _).symm e)
    (address (width_pos I U) m i j)) (ht.comp (primrec_address _))).of_eq ?_
  intro m
  simp only [lookup_eq]

end TruthMines.StrictStability
end

-- Radius
/-! The joint spectral radius via the maximum induced infinity norm
of products of each length. We show that its strict threshold is exactly
the uniform exponential condition, including when products are bounded
but do not decay. -/

noncomputable section

namespace TruthMines.StrictStability

open Filter Topology

variable {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ)

def ProductBounded : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : List S) (i j : U), |(wordProd A w i j:ℝ)| ≤ C

end TruthMines.StrictStability
end

-- Critical
/-! No product in the reduction can grow without bound. Combined with
the lower estimate from a run, this puts every nonhalting instance on
the critical boundary. -/

noncomputable section

namespace TruthMines.StrictStability

open Real

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U)

private theorem switches_bounded {M : ℕ} (hm : 0 < M) :
    ProductBounded (switches D A M) := by
  let B := exp (Fintype.card I*A.R + 210*((Fintype.card I:ℝ)*(budget A.C A.B*A.s)))
  have hb : 0 < B := exp_pos _
  refine ⟨max 1 B, lt_of_lt_of_le hb (le_max_right _ _),fun w i j => ?_⟩
  by_cases hw : w = []
  · rw [hw,wordProd_nil,Matrix.one_apply]
    split <;> norm_num
  refine le_trans ?_ (le_max_right _ _)
  by_cases h : wordProd (switches D A M) w i j = 0
  · simpa [h] using hb.le
  rw [(walk_of_entry D A M hm w i j h).2]
  refine (payload_upper D A w hw _ _).trans (exp_le_exp.mpr ?_)
  gcongr
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => A.fine.upper (tape D w i))

theorem display_bounded [Fintype E] {M : ℕ} (hm : 0 < M) :
    ProductBounded (display D A M) := by
  obtain ⟨C,hC,h⟩ := switches_bounded D A hm
  refine ⟨C,hC,fun w i j => ?_⟩
  rw [display,present_product]
  exact h _ _ _

end TruthMines.StrictStability
end

-- Sound
/-! Any infinite path for the comparison controller produces a genuine
tape satisfying all the prescribed rules. -/

noncomputable section

namespace TruthMines.StrictStability

theorem flag_near (k a t : ℕ) :
    Near k (t:Z) (-(a:Z)) ↔ 2^k ∣ a+t := by
  rw [←Near.of_nat_zero, Nat.cast_add]
  simp [Near,add_comm]

variable {L : Type} {A : Clock} {e : ℕ → Edge L} {M a : ℕ}

theorem traffic_slow (ha : Reads A (fun n => n) (fun t => (e t).x.sign)) :
    Slow A (traffic e false true) := by
  intro t ht i f hf
  have he : (e t).x.sign = (A.bit i ^^ f) := ha t ht hf
  obtain _|t := t
  · omega
  · rw [Nat.succ_sub_one]
    unfold traffic
    rw [coord_succ]
    simp only [speed,↓reduceIte,he]
    cases (A.bit i ^^ f) <;> norm_num [slowStep]

def stateSign (e : ℕ → Edge L) (t : ℕ) := sgn (e (t+1)).prev

variable [DecidableEq L] {R : Rules L}

theorem traffic_rate (p : Path (controller R) M a e)
    {f : ℕ → Lab L} (htape : Tape A (fun n => n) (fun t => (e t).x) f)
    (hc : ∀ i, (f i).1=color i) : Rate A (traffic e true false) (stateSign e) where
  unit t := sgn_sq _
  update t ht i b h := by
    have hg : (e (t+1)).prev = (e t).post := p.glue t ht
    have hu : (e t).post = toggle (e t).prev (e t).x.label (e t).x.sign := (p.edge t ht).state
    have hl : (e t).x.label = f i := htape.atLevel ht h.odd
    have hs : (e t).x.sign = (A.bit i ^^ b) := htape.raw t ht h
    unfold stateSign
    rw [hg,hu,Nat.sub_add_cancel ht,toggle_val _ _ _ i (hl ▸ hc i),hs]
  walk t := by
    unfold disp traffic stateSign
    rw [coord_succ]
    simp only [speed, Bool.false_eq_true,↓reduceIte]
    cases (e (t+1)).prev <;> norm_num [rateStep] <;> ring

theorem controller_sound (hm : 0 < M) (h : (controller R).Runs M) :
    ∃ f, R.Run M f := by
  obtain ⟨a,e,p⟩ := h
  have hp (t : ℕ) (ht : 0 < t) : Permit R (e t) (2^M ∣ a+t) (¬ 2 ∣ a+t) :=
    p.edge t ht
  have hf := (feed_iff R e).mp p.clocks
  let u := fun n : ℕ => (n:Z)
  let v := traffic e false true
  let w := traffic e true false
  have hu : traffic e false false = u := coord_one
  have hx : Feed u v (fun t => (e t).x) := by rw [←hu]; exact hf false false
  have hy : Feed v u (fun t => (e t).y) := by rw [←hu]; exact hf false true
  have hz : Feed w v (fun t => (e t).z) := hf true false
  have hh : Feed v w (fun t => (e t).p) := hf true true
  obtain ⟨A,hA⟩ := hx.raw
  obtain ⟨B,hB⟩ := hy.raw
  obtain ⟨C,hC⟩ := hz.raw
  have hB' : Reads B v (fun t => (e t).p.sign) := by
    intro t ht
    dsimp only
    rw [(hp t ht).shared.1]
    exact hB t ht
  have hs : Slow A v := traffic_slow hA
  have g : Grid u v := (Blocks.linear A).grid hs
  obtain ⟨f,tx,ty,hadj⟩ := pair_sound g hx hy (fun t ht => (hp t ht).left) hA hB
  have hpin (t : ℕ) (ht : 0 < t) :
      Pin R (e t).x.label (Near M t (-a)) (¬Near 1 t (-a)) := by
    simpa [flag_near] using (hp t ht).pin
  obtain ⟨hstart,hmark,hcolor⟩ := pin_sound M hm f (-a) tx hadj hpin
  have hw : Rate A w (stateSign e) := traffic_rate p tx hcolor
  have g' := hw.blocks.grid hs
  obtain ⟨f',tz,tp,_⟩ := pair_sound g' hz hh (fun t ht => (hp t ht).right) hC hB'
  have he := Tape.unique g ty tp (fun t ht => (hp t ht).shared.2.symm)
  subst f'
  exact ⟨fun i => (f i).2,hstart,hmark,fun i => (hadj i).2.2,
    halve hw tx tz hcolor (fun t ht => (hp t ht).half)⟩

end TruthMines.StrictStability
end

-- Complete
/-! Converse construction with the three reference phases at zero. -/

noncomputable section

namespace TruthMines.StrictStability

variable {L : Type}

def direct (t : ℕ) : Z := t

def auxTime := coord (fun t => slowStep (digit t))

def toggleState (f : ℕ → L) : ℕ → Bool
  | 0 => false
  | n+1 => toggle (toggleState f n) (decorate f (direct (n+1)).valuation) (digit (direct (n+1)))

def halfTime (f : ℕ → L) := coord (fun t => rateStep (toggleState f (t-1)))

theorem direct_ne {t : ℕ} (ht : 0 < t) : direct t ≠ 0 := by
  unfold direct
  exact_mod_cast ht.ne'

theorem aux_ne {t : ℕ} (ht : 0 < t) : auxTime t ≠ 0 :=
  coord_nonzero _ (by intro i; unfold slowStep; split <;> decide) t ht

theorem half_ne (f : ℕ → L) {t : ℕ} (ht : 0 < t) : halfTime f t ≠ 0 :=
  coord_nonzero _ (by intro i; unfold rateStep; split <;> decide) t ht

theorem spin_rate (f : ℕ → L) :
    Rate base (halfTime f) (fun t => sgn (toggleState f t)) where
  unit t := sgn_sq _
  update t ht i e hi := by
    obtain _|n := t
    · omega
    · have h : Dir i e (direct (n+1)) := by simpa [direct,base] using hi
      rw [toggleState,Nat.succ_sub_one,toggle_val _ _ _ i (by simp [decorate,h.level])]
      simp [base,h.digit_eq]
  walk t := by
    unfold disp halfTime
    rw [coord_succ,Nat.succ_sub_one]
    cases toggleState f t <;> norm_num [rateStep] <;> ring

variable [DecidableEq L]

def witness (f : ℕ → L) (t : ℕ) : Edge L where
  prev := toggleState f (t-1)
  post := toggleState f t
  x := canonical (decorate f) direct auxTime t
  y := canonical (decorate f) auxTime direct t
  z := canonical (decorate f) (halfTime f) auxTime t
  p := canonical (decorate f) auxTime (halfTime f) t

variable {M : ℕ} {R : Rules L} {f : ℕ → L}

omit [DecidableEq L] in
theorem pin_complete (hr : R.Run M f) (t : ℕ) (ht : 0 < t) :
    Pin R (decorate f (direct t).valuation) (2^M ∣ 0+t) (¬2 ∣ 0+t) := by
  have hc := direct_ne ht
  have hv (k : ℕ) : 2^k ∣ 0+t ↔ k ≤ (direct t).valuation := by
    rw [Nat.zero_add,← Near.of_nat_zero]
    exact Near.val hc
  constructor
  · rw [hv]; simp [decorate,hr.marked]
  · intro hn
    have hu : (direct t).valuation=0 := by
      have hh := mt (hv 1).mpr (by simpa using hn)
      omega
    rw [hu]
    exact ⟨rfl,hr.start⟩

theorem witness_permit (hr : R.Run M f) (t : ℕ) (ht : 0 < t) :
    Permit R (witness f t) (2^M ∣ 0+t) (¬ 2 ∣ 0+t) where
  left := pair_complete hr t ht (direct_ne ht) (aux_ne ht)
  right := pair_complete hr t ht (half_ne f ht) (aux_ne ht)
  shared := ⟨rfl,rfl⟩
  half := half_complete hr (spin_rate f) (coord_zero _) t ht
  pin := pin_complete hr t ht
  state := by cases t with
    | zero => omega
    | succ n => rfl

theorem controller_complete (hr : R.Run M f) : (controller R).Runs M := by
  refine ⟨0,witness f,witness_permit hr,fun t _ => ?_,(feed_iff R _).mpr ?_⟩
  · exact rfl
  · intro i j
    have h₀ : traffic (witness f) false false = direct := coord_one
    cases i <;> cases j
    · rw [h₀]; exact canonical_feed _ _ auxTime
    · rw [show (!true) = false by rfl,h₀]; exact canonical_feed _ auxTime _
    · exact canonical_feed _ (halfTime f) auxTime
    · exact canonical_feed _ auxTime (halfTime f)

/-- A fixed controller using only a finite number of paperfolding words
tests arbitrary successor and doubling constraints on an unbounded tape. -/
theorem controller_iff (R : Rules L) (hm : 0 < M) :
    (controller R).Runs M ↔ ∃ f, R.Run M f :=
  ⟨controller_sound hm, fun ⟨_,h⟩ => controller_complete h⟩

end TruthMines.StrictStability
end

-- Rows
/-! Each row of the binary tree stores a vector of unary counters.
To increment, place a token in the first right child. To decrement,
suppress the copy of the first token. Only one prefix bit per register
is needed. -/

noncomputable section

namespace TruthMines.StrictStability.Rows

structure Action (Q J : Type) where
  dest : Q
  inc : J → Bool
  dec : J → Bool

structure Process (Q J : Type) where
  initial : Q
  action : Bool → Q → (J → Bool) → Action Q J
  live : Bool → Q → Prop

structure Row (Q J : Type) where
  state : Q
  word : ℕ → J → Bool

variable {Q J : Type}

def count (w : ℕ → J → Bool) (j : J) : ℕ → ℕ
  | 0 => 0
  | n+1 => count w j n + (w n j).toNat

def seen (w : ℕ → J → Bool) (n : ℕ) (j : J) := decide (0 < count w j n)

theorem seen_succ (w : ℕ → J → Bool) (n : ℕ) (j : J) :
    seen w (n+1) j = (seen w n j || w n j) := by
  by_cases hw : w n j = true <;> simp [seen,count,hw]

def left (p : Action Q J) (seen' token : J → Bool) (j : J) : Bool :=
  token j && (!p.dec j || seen' j)

def right (p : Action Q J) (first : Bool) (j : J) : Bool := first && p.inc j

def grow (p : Action Q J) (w : ℕ → J → Bool) (k : ℕ) : J → Bool :=
  if k%2=0 then left p (seen w (k/2)) (w (k/2)) else right p (decide (k/2=0))

theorem grow_left (p : Action Q J) (w : ℕ → J → Bool) (n : ℕ) :
    grow p w (2*n) = left p (seen w n) (w n) := by simp [grow]

theorem grow_right (p : Action Q J) (w : ℕ → J → Bool) (n : ℕ) :
    grow p w (2*n+1) = right p (decide (n=0)) := by
  simp only [grow,show (2*n+1)%2=1 by omega,one_ne_zero,↓reduceIte]
  simp [show (2*n+1)/2=n by omega]

theorem count_grow (p : Action Q J) (w : ℕ → J → Bool) (j : J) (n : ℕ) :
    count (grow p w) j (2*n) =
      (count w j n - (p.dec j).toNat) + (if n=0 then 0 else (p.inc j).toNat) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,count,count,ih,grow_right,grow_left,count]
    simp only [left,right,seen]
    by_cases hn : n=0
    · subst n
      cases w 0 j <;> cases p.dec j <;> cases p.inc j <;> simp [count]
    · cases w n j <;> cases p.dec j <;> by_cases hh : 0 < count w j n <;>
        simp [hn,hh] <;> omega

def active (n r : ℕ) := decide (r<n)

def op (P : Process Q J) (n r : ℕ) (x : Row Q J) :=
  P.action (active n r) x.state (seen x.word (2^r))

def rows (P : Process Q J) (n : ℕ) : ℕ → Row Q J
  | 0 => ⟨P.initial,fun _ _ => false⟩
  | r+1 =>
      let x := rows P n r
      let p := op P n r x
      ⟨p.dest, grow p x.word⟩

def val (P : Process Q J) (n r : ℕ) (j : J) := count (rows P n r).word j (2^r)

def stepAt (P : Process Q J) (n r : ℕ) := op P n r (rows P n r)

theorem stepAt_eq (P : Process Q J) (n r : ℕ) :
    stepAt P n r = P.action (active n r) (rows P n r).state
      (fun j => decide (0 < val P n r j)) := rfl

theorem val_zero (P : Process Q J) (n : ℕ) (j : J) : val P n 0 j = 0 := by
  simp [val,rows,count]

theorem val_step (P : Process Q J) (n r : ℕ) (j : J) :
    val P n (r+1) j = val P n r j - ((stepAt P n r).dec j).toNat +
      ((stepAt P n r).inc j).toNat := by
  unfold val
  rw [pow_succ',rows]
  exact (count_grow (stepAt P n r) (rows P n r).word j (2^r)).trans
    (by simp)

def Forever (P : Process Q J) (n : ℕ) :=
  ∀ r, P.live (active n r) (rows P n r).state

structure Cell (Q J : Type) where
  first : Bool
  last : Bool
  mark : Bool
  state : Q
  present : J → Bool
  prefixSeen : J → Bool
  token : J → Bool

open scoped Classical

set_option synthInstance.maxSize 1024 in
deriving instance Fintype for Cell

def paint (P : Process Q J) (n r i : ℕ) : Cell Q J where
  first := decide (i=0)
  last := decide (i+1=2^r)
  mark := active n r
  state := (rows P n r).state
  present := seen (rows P n r).word (2^r)
  prefixSeen := seen (rows P n r).word i
  token := (rows P n r).word i

def after (a : Cell Q J) (j : J) := a.prefixSeen j || a.token j

def across (P : Process Q J) (a b : Cell Q J) : Prop :=
  P.live a.mark a.state ∧
  (a.first = true → a.prefixSeen = fun _ => false) ∧
  (a.last = true → a.present = after a) ∧
  (a.last = false → b.prefixSeen = after a ∧ b.present = a.present)

def below (P : Process Q J) (a b c : Cell Q J) : Prop :=
  let p := P.action a.mark a.state a.present
  b.first = a.first ∧ c.first = false ∧ b.last = false ∧ c.last = a.last ∧
  b.state = p.dest ∧ c.state = p.dest ∧
  b.token = left p a.prefixSeen a.token ∧ c.token = right p a.first

theorem paint_after (P : Process Q J) (n r i : ℕ) :
    after (paint P n r i) = seen (rows P n r).word (i+1) := by
  funext j
  exact (seen_succ _ _ _).symm

theorem paint_across {P : Process Q J} {n : ℕ} (h : Forever P n) (r i : ℕ) (b : Cell Q J)
    (hb : i+1≠2^r → b=paint P n r (i+1)) :
    across P (paint P n r i) b := by
  refine ⟨h r,?_,?_,?_⟩
  · intro hi
    have hu : i=0 := by simpa [paint] using hi
    subst i
    funext j
    simp [paint,seen,count]
  · intro hi
    have hu : i+1=2^r := by simpa [paint] using hi
    rw [paint_after,hu]
    rfl
  · intro hi
    rw [hb (by simpa [paint] using hi),paint_after]
    exact ⟨rfl,rfl⟩

theorem paint_below (P : Process Q J) (n r i : ℕ) :
    below P (paint P n r i) (paint P n (r+1) (2*i)) (paint P n (r+1) (2*i+1)) := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,?_,?_⟩
  · simp [paint]
  · simp [paint]
  · simp only [paint,decide_eq_false_iff_not,pow_succ]
    omega
  · simp only [paint,pow_succ,decide_eq_decide]
    omega
  · exact grow_left (stepAt P n r) (rows P n r).word i
  · exact grow_right (stepAt P n r) (rows P n r).word i

end TruthMines.StrictStability.Rows
end

-- Wall
/-! A successor check overlaps consecutive cells. Doubling a position
then exposes both children in a single letter. Position zero is a sentinel. -/

noncomputable section

namespace TruthMines.StrictStability.Rows

variable {Q J : Type} {P : Process Q J} {n : ℕ}

def init (P : Process Q J) (c : Cell Q J) :=
  c.first = true ∧ c.last = true ∧ c.state = P.initial ∧ c.token = fun _ => false

structure Wall (P : Process Q J) (n : ℕ) (f : ℕ → Cell Q J) : Prop where
  start : init P (f 1)
  mark (i : ℕ) (hi : 0 < i) : (f i).mark = decide (i < 2^n)
  next (i : ℕ) (hi : 0 < i) : across P (f i) (f (i+1))
  twice (i : ℕ) (hi : 0 < i) : below P (f i) (f (2*i)) (f (2*i+1))

abbrev Letter (Q J : Type) := Bool × Cell Q J × Cell Q J

def rules (P : Process Q J) : Rules (Letter Q J) where
  start a := a.1=true ∧ init P a.2.2
  marked a := a.1 || a.2.1.mark
  next a b := b.1=false ∧ b.2.1=a.2.2 ∧ (a.1=false → across P a.2.1 a.2.2)
  twice a b := a.1=false → below P a.2.1 b.2.1 b.2.2

theorem rules_wall :
    (∃ x, (rules P).Run (2^n) x) ↔ ∃ f, Wall P n f := by
  constructor
  · rintro ⟨x,h⟩
    have link (i : ℕ) : (x (i+1)).2.1 = (x i).2.2 := (h.next i).2.1
    have body (i : ℕ) (hi : 0 < i) : (x i).1=false := by
      cases i with
      | zero => omega
      | succ i => exact (h.next i).1
    refine ⟨fun i => (x i).2.1,?_,?_,?_,?_⟩
    · rw [link 0]
      exact h.start.2
    · intro i hi
      simpa [rules,body i hi] using h.marked i
    · intro i hi
      rw [link]
      exact (h.next i).2.2 (body i hi)
    · intro i hi
      rw [link]
      exact h.twice i (body i hi)
  · rintro ⟨f,h⟩
    refine ⟨fun i => (decide (i=0), f i, f (i+1)),⟨rfl,h.start⟩,?_,?_,?_⟩
    · intro i
      by_cases hi : i=0
      · simp [rules,hi]
      · simpa [rules,hi] using h.mark i (by omega)
    · intro i
      exact ⟨by simp,rfl,fun hi => h.next i (by simp at hi; omega)⟩
    · intro i hi
      exact h.twice i (by simp at hi; omega)

theorem index (t : ℕ) (ht : 0 < t) :
    ∃ r i : ℕ, i < 2^r ∧ t=2^r+i := by
  let r := Nat.log 2 t
  have ha : 2^r ≤ t := Nat.pow_le_of_le_log ht.ne' le_rfl
  have hb : t < 2^(r+1) := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) ht.ne').mp
    (Nat.lt_succ_self _)
  rw [pow_succ] at hb
  exact ⟨r,t-2^r,by omega,by omega⟩

theorem index_log (r i : ℕ) (hi : i < 2^r) :
    Nat.log 2 (2^r+i) = r :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)

theorem index_lt (r i n : ℕ) (hi : i < 2^r) :
    (2^r+i < 2^n) ↔ r<n := by
  rw [← Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity),index_log r i hi]

def render (P : Process Q J) (n t : ℕ) :=
  paint P n (Nat.log 2 t) (t-2^Nat.log 2 t)

theorem render_at (P : Process Q J) (n r i : ℕ) (hi : i < 2^r) :
    render P n (2^r+i) = paint P n r i := by
  simp [render,index_log r i hi]

theorem render_ok (h : Forever P n) : Wall P n (render P n) where
  start := by simp [init,render,paint,rows]
  mark t ht := by
    obtain ⟨r,i,hi,rfl⟩ := index t ht
    rw [render_at P n r i hi]
    simp [paint,active,index_lt r i n hi]
  next t ht := by
    obtain ⟨r,i,hi,rfl⟩ := index t ht
    rw [render_at P n r i hi]
    exact paint_across h r i _ (fun h₁ => by
      rw [add_assoc,render_at P n r (i+1) (by omega)])
  twice t ht := by
    obtain ⟨r,i,hi,rfl⟩ := index t ht
    rw [render_at P n r i hi, mul_add,← pow_succ',add_assoc,
      render_at P n (r+1) (2*i) (by rw [pow_succ]; omega),
      render_at P n (r+1) (2*i+1) (by rw [pow_succ]; omega)]
    exact paint_below _ _ _ _

/-- The parent determines these fields of the children outright. -/
def Fixed (x y : Cell Q J) : Prop :=
  x.first=y.first ∧ x.last=y.last ∧ x.state=y.state ∧ x.token=y.token

theorem fixed_children {x b c b' c' : Cell Q J} (h : below P x b c)
    (g : below P x b' c') : Fixed b b' ∧ Fixed c c' := by
  unfold below at h g
  dsimp only at h g
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := g
  exact ⟨⟨h₁.trans g₁.symm,h₃.trans g₃.symm,h₅.trans g₅.symm,h₇.trans g₇.symm⟩,
    ⟨h₂.trans g₂.symm,h₄.trans g₄.symm,h₆.trans g₆.symm,h₈.trans g₈.symm⟩⟩

variable {f : ℕ → Cell Q J}

theorem Wall.row (h : Wall P n f) (r : ℕ) (base : ∀ i < 2^r,
    Fixed (f (2^r+i)) (paint P n r i)) :
    ∀ i < 2^r, f (2^r+i) = paint P n r i := by
  have links (i : ℕ) (hi : i+1 < 2^r) :
      (f (2^r+(i+1))).prefixSeen = after (f (2^r+i)) ∧
        (f (2^r+(i+1))).present = (f (2^r+i)).present := by
    rw [←add_assoc]
    exact (h.next _ (by positivity)).2.2.2 (by
      rw [(base i (by omega)).2.1]
      simp [paint,hi.ne])
  have pre (i : ℕ) (hi : i < 2^r) :
      (f (2^r+i)).prefixSeen = seen (rows P n r).word i := by
    induction i with
    | zero =>
      rw [(h.next _ (by positivity)).2.1 (by rw [(base _ hi).1]; rfl)]
      funext j
      simp [seen,count]
    | succ i ih =>
      rw [(links i hi).1]
      unfold after
      rw [ih (by omega),(base i (by omega)).2.2.2]
      exact paint_after P n r i
  have all_eq (i : ℕ) (hi : i < 2^r) : (f (2^r+i)).present = (f (2^r+0)).present := by
    induction i with
    | zero => rfl
    | succ i ih => exact (links i hi).2.trans (ih (by omega))
  let m := 2^r-1
  have hlen : 0 < 2^r := by positivity
  have hm : m < 2^r := by unfold m; omega
  have hs : m+1=2^r := by unfold m; omega
  have pres : (f (2^r+m)).present = seen (rows P n r).word (2^r) := by
    rw [(h.next _ (by positivity)).2.2.1 (by rw [(base m hm).2.1]; simp [paint,hs])]
    unfold after
    rw [pre m hm,(base m hm).2.2.2]
    exact (paint_after P n r m).trans (congrArg (seen (rows P n r).word) hs)
  intro i hi
  obtain ⟨a,b,c,d⟩ := base i hi
  have e : (f (2^r+i)).mark = (paint P n r i).mark := by
    rw [h.mark _ (by positivity)]
    simp [paint,active,index_lt _ _ n hi]
  have g : (f (2^r+i)).present = (paint P n r i).present :=
    (all_eq i hi).trans ((all_eq m hm).symm.trans pres)
  have l : (f (2^r+i)).prefixSeen = (paint P n r i).prefixSeen := pre i hi
  exact (by
    generalize f (2^r+i)=u, paint P n r i=v at *
    cases u; cases v; simp_all)

theorem Wall.exact (h : Wall P n f) (r : ℕ) : ∀ i < 2^r, f (2^r+i)=paint P n r i := by
  induction r with
  | zero =>
    apply h.row
    intro i hi
    have : i=0 := by simpa using hi
    subst i
    exact h.start
  | succ r ih =>
    apply h.row
    intro i hi
    rw [pow_succ] at hi
    have hl := ih (i/2) (by omega)
    have hv := h.twice (2^r+i/2) (by positivity)
    rw [hl,mul_add,←pow_succ',add_assoc] at hv
    have hc := fixed_children hv (paint_below P n r (i/2))
    rcases Nat.mod_two_eq_zero_or_one i with h₀|h₁
    · convert hc.1 using 2 <;> congr 1 <;> omega
    · convert hc.2 using 2 <;> congr 1 <;> omega

theorem rows_iff (P : Process Q J) (n : ℕ) :
    (∃ x, (rules P).Run (2^n) x) ↔ Forever P n := by
  rw [rules_wall]
  constructor
  · rintro ⟨f,h⟩ r
    have hx := (h.next (2^r+0) (by positivity)).1
    rw [h.exact r 0 (by positivity)] at hx
    exact hx
  · exact fun h => ⟨render P n,render_ok h⟩

end TruthMines.StrictStability.Rows
end

-- CounterMachine
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Moved imports and namespaces by subject, narrowed dependencies and used Lean modules.

section

namespace TruthMines.Core.NumberTheory

namespace SingleFold.Counter

section
inductive Instr (Q J : Type)
  | halt
  | inc (j : J) (p : Q)
  | test (j : J) (pzero pdec : Q)
  deriving DecidableEq

structure Machine (Q J : Type) where
  instr : Q → Instr Q J
  start : Q
  halt : Q
  halt_iff : ∀q,instr q=Instr.halt ↔ q=halt

structure Cfg (Q J : Type) where
  state : Q
  value : J → ℕ

variable {Q J : Type} [DecidableEq Q] [DecidableEq J]
def next (M : Machine Q J) (c : Cfg Q J) : Cfg Q J :=
  match M.instr c.state with
  | .halt => c
  | .inc j p => ⟨p,Function.update c.value j (c.value j+1)⟩
  | .test j p0 pd => if c.value j=0 then ⟨p0,c.value⟩ else ⟨pd,Function.update c.value j (c.value j-1)⟩
def run (M : Machine Q J) (d : J → ℕ) (t : ℕ) : Cfg Q J := (next M)^[t] ⟨M.start,d⟩
omit [DecidableEq Q] in
@[simp] lemma run_zero (M : Machine Q J) (d : J → ℕ) : run M d 0=⟨M.start,d⟩ := rfl
omit [DecidableEq Q] in
lemma run_succ (M : Machine Q J) (d : J → ℕ) (t : ℕ) : run M d (t+1)=next M (run M d t) :=
  Function.iterate_succ_apply' _ _ _
def HaltsAt (M : Machine Q J) (d : J → ℕ) (T : ℕ) : Prop :=
  (run M d T).state=M.halt ∧ ∀t < T,(run M d t).state≠M.halt
def Halts (M : Machine Q J) (d : J → ℕ) : Prop := ∃T,HaltsAt M d T
omit [DecidableEq Q] in
lemma haltsAt_unique {M : Machine Q J} {d : J → ℕ} {T U : ℕ}
    (hT : HaltsAt M d T) (hU : HaltsAt M d U) : T=U := by
  rcases lt_trichotomy T U with h|h|h
  · exact False.elim (hU.2 T h hT.1)
  · exact h
  · exact False.elim (hT.2 U h hU.1)
omit [DecidableEq Q] in
lemma value_bound (M : Machine Q J) (d : J → ℕ) (t : ℕ) (j : J) : (run M d t).value j ≤ d j+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_succ,next]
    split
    · omega
    · rename_i k p hk
      dsimp
      by_cases h : j=k
      · subst j; simp; omega
      · simp [Function.update_of_ne h]; omega
    · rename_i k p0 pd hk
      split
      · change (run M d t).value j ≤ d j+(t+1)
        omega
      · dsimp
        by_cases h : j=k
        · subst j; simp; omega
        · simp [Function.update_of_ne h]; omega

end
end SingleFold.Counter
end TruthMines.Core.NumberTheory
end

-- Machine
/-! Running a finite register machine on the rows. The first n rows
initRun the input. All later rows perform one instruction apiece. -/

noncomputable section

namespace TruthMines.StrictStability.Rows

open TruthMines.Core.NumberTheory.SingleFold

variable {Q J : Type} [DecidableEq Q] [DecidableEq J]

def act (q : Q) (i : Counter.Instr Q J) (bits : J → Bool) : Action Q J :=
  match i with
  | .halt => ⟨q,fun _ => false,fun _ => false⟩
  | .inc j p => ⟨p,fun l => decide (l=j),fun _ => false⟩
  | .test j p₀ p₁ =>
      if bits j then ⟨p₁,fun _ => false,fun l => decide (l=j)⟩
      else ⟨p₀,fun _ => false,fun _ => false⟩

def process (M : Counter.Machine Q J) (input : J → Bool) : Process Q J where
  initial := M.start
  action init q b := if init then ⟨M.start,input,fun _ => false⟩ else act q (M.instr q) b
  live init q := init = false → q ≠ M.halt

def initial (input : J → Bool) (n : ℕ) (j : J) := if input j then n else 0

def config (P : Process Q J) (n r : ℕ) : Counter.Cfg Q J :=
  ⟨(rows P n r).state, val P n r⟩

variable (M : Counter.Machine Q J) (input : J → Bool) (n : ℕ)

omit [DecidableEq Q] in
theorem initRun (r : ℕ) (hr : r ≤ n) :
    config (process M input) n r = ⟨M.start, initial input r⟩ := by
  induction r with
  | zero =>
    unfold config
    congr 1
    funext j
    simp [initial,val_zero]
  | succ r ih =>
    have hv := congrArg Counter.Cfg.value (ih (by omega))
    have step : stepAt (process M input) n r = ⟨M.start,input,fun _ => false⟩ := by
      rw [stepAt_eq]
      simp [process,active,show r<n by omega]
    change Counter.Cfg.mk (stepAt (process M input) n r).dest
      (val (process M input) n (r+1)) = _
    rw [step]
    congr 1
    funext j
    rw [val_step,step,show val (process M input) n r j=initial input r j from congrFun hv j]
    cases he : input j <;> simp [initial,he]

omit [DecidableEq Q] in
theorem running (r : ℕ) (hr : n ≤ r) :
    config (process M input) n (r+1) = Counter.next M (config (process M input) n r) := by
  let P := process M input
  let a := config P n r
  let b := fun j => decide (0 < a.value j)
  have he : stepAt P n r = act a.state (M.instr a.state) b := by
    rw [stepAt_eq]
    change (if active n r then _ else _) = _
    rw [show active n r=false by simp [active,not_lt.mpr hr]]
    rfl
  change Counter.Cfg.mk (stepAt P n r).dest (val P n (r+1)) = Counter.next M a
  have hw : val P n (r+1) = fun j =>
      a.value j - ((stepAt P n r).dec j).toNat + ((stepAt P n r).inc j).toNat :=
    funext (val_step _ _ _)
  rw [hw,he,Counter.next]
  cases M.instr a.state with
  | halt =>
    simp [act]
  | inc j p =>
    simp only [act,Nat.sub_zero,Bool.toNat_false]
    congr 1
    funext l
    by_cases h : l=j <;> simp [h]
  | test j p₀ p₁ =>
    by_cases h : a.value j=0
    · simp [act,b,h]
    · simp only [act,b,show 0<a.value j by omega,decide_true,↓reduceIte,h,
        Bool.toNat_false,Nat.add_zero]
      congr 1
      funext l
      by_cases hl : l=j <;> simp [hl]

omit [DecidableEq Q] in
theorem simulation (r : ℕ) :
    config (process M input) n (n+r) = Counter.run M (initial input n) r := by
  induction r with
  | zero => exact initRun M input n n le_rfl
  | succ r ih =>
    rw [←add_assoc, running M input n _ (by omega),ih,Counter.run_succ]

theorem forever_iff :
    Forever (process M input) n ↔ ¬Counter.Halts M (initial input n) := by
  have hs (r : ℕ) : (rows (process M input) n (n+r)).state =
      (Counter.run M (initial input n) r).state :=
    congrArg Counter.Cfg.state (simulation M input n r)
  constructor
  · intro h
    rintro ⟨r,hr,_⟩
    exact h (n+r) (by simp [active]) ((hs r).trans hr)
  · intro h r hr
    change active n r=false at hr
    have hu : n ≤ r := by simpa [active] using hr
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hu
    change (rows (process M input) n (n+i)).state ≠ M.halt
    rw [hs]
    intro he
    have ex : ∃ t, (Counter.run M (initial input n) t).state = M.halt := ⟨i,he⟩
    exact h ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min ex⟩

end TruthMines.StrictStability.Rows
end

-- MacroMachine
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Moved imports and namespaces by subject, narrowed dependencies and used Lean modules.

section

namespace TruthMines.Core.NumberTheory

namespace SingleFold.Counter
variable {Q J : Type} [DecidableEq Q] [DecidableEq J]
def step (M : Machine Q J) (c : Cfg Q J) : Option (Cfg Q J) :=
  match M.instr c.state with | .halt=>none | _=>some (next M c)
end SingleFold.Counter

namespace SingleFold.Macro

section
open Counter StateTransition Relation
inductive Instr (Q J : Type)
  | halt
  | goto (p : Q)
  | inc (j : J) (p : Q)
  | test (j : J) (pz pp : Q)
  | muladd (j : J) (e : Fin 5) (p : Q)
  | div (j : J) (binary : Bool) (p : Fin 5 → Q)

def radix (binary : Bool) : ℕ := if binary then 2 else 5
structure Cfg (Q J : Type) where
  label : Option Q
  value : J → ℕ
variable {Q J : Type}
def next [DecidableEq J] (M : Q → Instr Q J) (q : Q) (v : J → ℕ) : Cfg Q J :=
  match M q with
  | .halt => ⟨none,v⟩
  | .goto p => ⟨some p,v⟩
  | .inc j p => ⟨some p,Function.update v j (v j+1)⟩
  | .test j pz pp => ⟨some (if v j=0 then pz else pp),v⟩
  | .muladd j e p => ⟨some p,Function.update v j (5*v j+e)⟩
  | .div j b p => ⟨some (p ⟨v j%radix b,by have h := Nat.mod_lt (v j) (show 0 < radix b by cases b <;> decide); cases b <;> simp_all [radix]; omega⟩),Function.update v j (v j/radix b)⟩
def step [DecidableEq J] (M : Q → Instr Q J) (c : Cfg Q J) : Option (Cfg Q J) :=
  c.label.map (fun q=>next M q c.value)

inductive State (Q : Type)
  | main (q : Q)
  | grow (q : Q) (i : Fin 5)
  | copy (q : Q) (r : Fin 5)
  | copyInc (q : Q) (r : Fin 5)
  | add (q : Q) (i : Fin 5)
  | quotient (q : Q) (r : Fin 5)
  | carry (q : Q)
  | restore (q : Q)
  | halt
  deriving DecidableEq, Fintype
abbrev Reg (J : Type) := J ⊕ Bool
def scratch : Reg J := .inr false
def zeroReg : Reg J := .inr true

def succ5 (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5,Nat.mod_lt _ (by omega)⟩
def go (s : State Q) : Counter.Instr (State Q) (Reg J) := .test zeroReg s s

def finish (M : Q → Instr Q J) (q : Q) (r : Fin 5) : State Q :=
  match M q with
  | .muladd _ _ _ => .add q 0
  | .div _ _ p => .main (p r)
  | _ => .halt

def compileInstr (M : Q → Instr Q J) : State Q → Counter.Instr (State Q) (Reg J)
  | .main q => match M q with
    | .halt => go .halt
    | .goto p => go (.main p)
    | .inc j p => .inc (.inl j) (.main p)
    | .test j pz _ => .test (.inl j) (.main pz) (.restore q)
    | .muladd j _ _ => .test (.inl j) (.copy q 0) (.grow q 0)
    | .div _ _ _ => go (.quotient q 0)
  | .grow q i => .inc scratch (if i.val=4 then .main q else .grow q (succ5 i))
  | .copy q r => .test scratch (finish M q r) (.copyInc q r)
  | .copyInc q r => match M q with
    | .muladd j _ _ | .div j _ _ => .inc (.inl j) (.copy q r)
    | _ => go .halt
  | .add q i => match M q with
    | .muladd j e p => if i.val<e.val then .inc (.inl j) (.add q (succ5 i)) else go (.main p)
    | _ => go .halt
  | .quotient q r => match M q with
    | .div j b _ => .test (.inl j) (.copy q r)
        (if r.val+1=radix b then .carry q else .quotient q (succ5 r))
    | _ => go .halt
  | .carry q => .inc scratch (.quotient q 0)
  | .restore q => match M q with
    | .test j _ p => .inc (.inl j) (.main p)
    | _ => go .halt
  | .halt => .halt

def compile (M : Q → Instr Q J) (start : Q) : Counter.Machine (State Q) (Reg J) where
  instr := compileInstr M
  start := .main start
  halt := .halt
  halt_iff q := by
    cases q with
    | main q => cases h : M q <;> simp [compileInstr, h, go]
    | grow q i => simp [compileInstr]
    | copy q r => simp [compileInstr]
    | copyInc q r => cases h : M q <;> simp [compileInstr, h, go]
    | add q i => cases h : M q <;> simp [compileInstr, h, go]; split <;> simp
    | quotient q r => cases h : M q <;> simp [compileInstr, h, go]
    | carry q => simp [compileInstr]
    | restore q => cases h : M q <;> simp [compileInstr, h, go]
    | halt => simp [compileInstr]

variable [DecidableEq J]
def cfg (s : State Q) (v : J → ℕ) (a : ℕ) : Counter.Cfg (State Q) (Reg J) :=
  ⟨s,Sum.elim v (fun b=>if b then 0 else a)⟩
def encode (c : Cfg Q J) : Counter.Cfg (State Q) (Reg J) :=
  cfg (c.label.elim .halt State.main) c.value 0
variable [DecidableEq Q]

omit [DecidableEq Q] in
lemma inc_reg (M : Q → Instr Q J) (start : Q) (s t : State Q) (v : J → ℕ) (a : ℕ) (j : J)
    (hi : compileInstr M s=.inc (.inl j) t) :
    Counter.step (compile M start) (cfg s v a)=some (cfg t (Function.update v j (v j+1)) a) := by
  simp only [Counter.step,compile,cfg,hi,Counter.next,Sum.elim_inl]
  congr 1
  congr 1
  funext i
  cases i <;> simp [Function.update_apply]
omit [DecidableEq Q] in
lemma inc_scratch (M : Q → Instr Q J) (start : Q) (s t : State Q) (v : J → ℕ) (a : ℕ)
    (hi : compileInstr M s=.inc scratch t) :
    Counter.step (compile M start) (cfg s v a)=some (cfg t v (a+1)) := by
  simp only [Counter.step,compile,cfg,hi,Counter.next,scratch,Sum.elim_inr,Bool.false_eq_true,ite_false]
  congr 1
  congr 1
  funext i
  rcases i with j|b
  · simp
  · cases b <;> simp
omit [DecidableEq Q] in
lemma test_reg (M : Q → Instr Q J) (start : Q) (s t u : State Q) (v : J → ℕ) (a : ℕ) (j : J)
    (hi : compileInstr M s=.test (.inl j) t u) :
    Counter.step (compile M start) (cfg s v a)=
      some (if v j=0 then cfg t v a else cfg u (Function.update v j (v j-1)) a) := by
  simp only [Counter.step,compile,cfg,hi,Counter.next,Sum.elim_inl]
  by_cases h : v j=0
  · simp [h]
  · simp only [h, ite_false]; congr 1; congr 1; funext i; cases i <;> simp [Function.update_apply]
omit [DecidableEq Q] in
lemma test_scratch (M : Q → Instr Q J) (start : Q) (s t u : State Q) (v : J → ℕ) (a : ℕ)
    (hi : compileInstr M s=.test scratch t u) :
    Counter.step (compile M start) (cfg s v a)=
      some (if a=0 then cfg t v a else cfg u v (a-1)) := by
  simp only [Counter.step,compile,cfg,hi,Counter.next,scratch,Sum.elim_inr,Bool.false_eq_true,ite_false]
  split_ifs
  · rfl
  · congr 1; congr 1; funext i
    rcases i with j|b
    · simp
    · cases b <;> simp
omit [DecidableEq Q] in
lemma goto (M : Q → Instr Q J) (start : Q) (s t : State Q) (v : J → ℕ) (a : ℕ)
    (hi : compileInstr M s=go t) :
    Counter.step (compile M start) (cfg s v a)=some (cfg t v a) := by
  simp [Counter.step,compile,cfg,hi,go,Counter.next,zeroReg]
end

section
open Counter StateTransition Relation
variable {Q J : Type} [DecidableEq Q] [DecidableEq J]
variable (M : Q → Instr Q J) (start : Q)

omit [DecidableEq Q] in
lemma prepend {c d e : Counter.Cfg (State Q) (Reg J)}
    (ht : Reaches₁ (Counter.step (compile M start)) d e) (h : (Counter.step (compile M start)) c=some d) : Reaches₁ (Counter.step (compile M start)) c e :=
  TransGen.head (r:=fun c d=>d∈(Counter.step (compile M start)) c) h ht
omit [DecidableEq Q] in
lemma inc_at (s t : State Q) (v : J → ℕ) (a n : ℕ) (j : J)
    (hi : compileInstr M s=.inc (.inl j) t) :
    (Counter.step (compile M start)) (cfg s (Function.update v j n) a)=some (cfg t (Function.update v j (n+1)) a) := by
  simpa using inc_reg M start s t (Function.update v j n) a j hi
omit [DecidableEq Q] in
lemma test_at_zero (s t u : State Q) (v : J → ℕ) (a : ℕ) (j : J)
    (hi : compileInstr M s=.test (.inl j) t u) :
    (Counter.step (compile M start)) (cfg s (Function.update v j 0) a)=some (cfg t (Function.update v j 0) a) := by
  simpa using test_reg M start s t u (Function.update v j 0) a j hi
omit [DecidableEq Q] in
lemma test_at_succ (s t u : State Q) (v : J → ℕ) (a n : ℕ) (j : J)
    (hi : compileInstr M s=.test (.inl j) t u) :
    (Counter.step (compile M start)) (cfg s (Function.update v j (n+1)) a)=some (cfg u (Function.update v j n) a) := by
  simpa using test_reg M start s t u (Function.update v j (n+1)) a j hi

omit [DecidableEq Q] in
lemma grow_loop (q : Q) (i : Fin 5) (v : J → ℕ) (a : ℕ) :
    Reaches₁ (Counter.step (compile M start)) (cfg (.grow q i) v a) (cfg (.main q) v (a+(5-i.val))) := by
  induction i using Fin.reverseInduction generalizing a with
  | last =>
    exact TransGen.single (by simpa using inc_scratch M start (.grow q 4) (.main q) v a rfl)
  | cast i ih =>
    have hi : i.val < 4 := i.isLt
    have hs : succ5 i.castSucc=i.succ := by ext; simp [succ5]; omega
    have hh : compileInstr M (.grow q i.castSucc)=.inc scratch (.grow q i.succ) := by
      simp only [compileInstr,Fin.val_castSucc]
      rw [if_neg (by omega),hs]
    have he := inc_scratch M start (.grow q i.castSucc) (.grow q i.succ) v a hh
    have ht := prepend M start (ih (a+1)) he
    convert ht using 1 ; congr 1 ; simp only [Fin.val_castSucc,Fin.val_succ] ; omega

omit [DecidableEq Q] in
lemma multiply_loop (q : Q) (j : J) (e : Fin 5) (p : Q) (hm : M q=.muladd j e p)
    (v : J → ℕ) (n a : ℕ) :
    Reaches₁ (Counter.step (compile M start)) (cfg (.main q) (Function.update v j n) a)
      (cfg (.copy q 0) (Function.update v j 0) (a+5*n)) := by
  induction n generalizing a with
  | zero =>
    apply TransGen.single
    simpa using test_at_zero M start (.main q) (.copy q 0) (.grow q 0) v a j (by simp [compileInstr,hm])
  | succ n ih =>
    have h1 := test_at_succ M start (.main q) (.copy q 0) (.grow q 0) v a n j (by simp [compileInstr,hm])
    have h2 := grow_loop M start q 0 (Function.update v j n) a
    have h3 := prepend M start (h2.trans (ih (a+5))) h1
    convert h3 using 1 ; congr 1 ; omega

omit [DecidableEq Q] in
lemma copy_loop (q : Q) (j : J) (r : Fin 5)
    (hm : (∃e p,M q=.muladd j e p) ∨ (∃b p,M q=.div j b p))
    (v : J → ℕ) (n a : ℕ) :
    Reaches₁ (Counter.step (compile M start)) (cfg (.copy q r) (Function.update v j n) a)
      (cfg (finish M q r) (Function.update v j (n+a)) 0) := by
  induction a generalizing n with
  | zero =>
    apply TransGen.single
    simpa using test_scratch M start (.copy q r) (finish M q r) (.copyInc q r) (Function.update v j n) 0 rfl
  | succ a ih =>
    have h1 := test_scratch M start (.copy q r) (finish M q r) (.copyInc q r) (Function.update v j n) (a+1) rfl
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h1
    have hh : compileInstr M (.copyInc q r)=.inc (.inl j) (.copy q r) := by
      rcases hm with ⟨e,p,h⟩|⟨b,p,h⟩ <;> simp [compileInstr,h]
    have h2 := inc_at M start (.copyInc q r) (.copy q r) v a n j hh
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using prepend M start (prepend M start (ih (n+1)) h2) h1

omit [DecidableEq Q] in
lemma add_loop (q : Q) (j : J) (e : Fin 5) (p : Q) (hm : M q=.muladd j e p)
    (i : Fin 5) (hi : i.val ≤ e.val) (v : J → ℕ) (n a : ℕ) :
    Reaches₁ (Counter.step (compile M start)) (cfg (.add q i) (Function.update v j n) a)
      (cfg (.main p) (Function.update v j (n+(e.val-i.val))) a) := by
  induction i using Fin.reverseInduction generalizing n with
  | last =>
    have hh : e.val=4 := by have := e.isLt; simp only [Fin.val_last] at hi; omega
    apply TransGen.single
    simpa [hh] using goto M start (.add q 4) (.main p) (Function.update v j n) a (by simp [compileInstr,hm,hh])
  | cast i ih =>
    simp only [Fin.val_castSucc] at hi
    by_cases he : i.val=e.val
    · apply TransGen.single
      simpa [he] using goto M start (.add q i.castSucc) (.main p) (Function.update v j n) a (by simp [compileInstr,hm,he])
    · have hs : succ5 i.castSucc=i.succ := by ext; simp [succ5]; have := i.isLt; omega
      have h1 := inc_at M start (.add q i.castSucc) (.add q i.succ) v a n j (by
        simp only [compileInstr,hm,Fin.val_castSucc]; rw [if_pos (by omega),hs])
      have h2 := prepend M start (ih (by simp only [Fin.val_succ]; omega) (n+1)) h1
      have har : n+(e.val-i.val)=(n+1)+(e.val-(i.val+1)) := by omega
      simpa only [Fin.val_castSucc,Fin.val_succ,har] using h2
end

open Counter StateTransition Relation
variable {Q J : Type} [DecidableEq Q] [DecidableEq J]
lemma radix_pos (b : Bool) : 0 < radix b := by cases b <;> decide
lemma radix_le (b : Bool) : radix b ≤ 5 := by cases b <;> decide
def mod5 (b : Bool) (n : ℕ) : Fin 5 := ⟨n%radix b,(Nat.mod_lt _ (radix_pos b)).trans_le (radix_le b)⟩
@[simp] lemma mod5_val (b : Bool) (n : ℕ) : (mod5 b n).val=n%radix b := rfl
lemma mod5_self (b : Bool) (r : Fin 5) (hr : r.val<radix b) : mod5 b r.val=r :=
  Fin.ext (Nat.mod_eq_of_lt hr)
variable (M : Q → Instr Q J) (start : Q)

omit [DecidableEq Q] in
lemma quotient_loop (q : Q) (j : J) (b : Bool) (p : Fin 5 → Q) (hm : M q=.div j b p)
    (v : J → ℕ) (n : ℕ) (r : Fin 5) (hr : r.val<radix b) (a : ℕ) :
    Reaches₁ (Counter.step (compile M start)) (cfg (.quotient q r) (Function.update v j n) a)
      (cfg (.copy q (mod5 b (n+r.val))) (Function.update v j 0) (a+(n+r.val)/radix b)) := by
  induction n generalizing r a with
  | zero =>
    apply TransGen.single
    simpa [mod5_self b r hr, Nat.div_eq_of_lt hr] using test_at_zero M start (.quotient q r) (.copy q r)
      (if r.val+1=radix b then .carry q else .quotient q (succ5 r)) v a j (by simp [compileInstr,hm])
  | succ n ih =>
    have h1 := test_at_succ M start (.quotient q r) (.copy q r)
      (if r.val+1=radix b then .carry q else .quotient q (succ5 r)) v a n j (by simp [compileInstr,hm])
    by_cases he : r.val+1=radix b
    · simp only [he,if_pos] at h1
      have h2 := inc_scratch M start (.carry q) (.quotient q 0) (Function.update v j n) a rfl
      have h3 := prepend M start (prepend M start (ih 0 (radix_pos b) (a+1)) h2) h1
      have har : n+1+r.val=n+radix b := by omega
      simpa [har,mod5,radix_pos b,Nat.add_div_right, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3
    · have hs : (succ5 r).val=r.val+1 := by
        apply Nat.mod_eq_of_lt
        have := radix_le b
        omega
      simp only [he,ite_false] at h1
      have h3 := prepend M start (ih (succ5 r) (by rw [hs]; omega) a) h1
      simpa only [hs, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3

omit [DecidableEq Q] in
lemma simulate (q : Q) (v : J → ℕ) :
    Reaches₁ (Counter.step (compile M start)) (cfg (.main q) v 0) (encode (next M q v)) := by
  cases hm : M q with
  | halt =>
    apply TransGen.single
    simpa [next,hm,encode] using goto M start (.main q) .halt v 0 (by simp [compileInstr,hm])
  | goto p =>
    apply TransGen.single
    simpa [next,hm,encode] using goto M start (.main q) (.main p) v 0 (by simp [compileInstr,hm])
  | inc j p =>
    apply TransGen.single
    simpa [next,hm,encode] using inc_reg M start (.main q) (.main p) v 0 j (by simp [compileInstr,hm])
  | test j pz pp =>
    have h1 := test_reg M start (.main q) (.main pz) (.restore q) v 0 j (by simp [compileInstr,hm])
    by_cases hz : v j=0
    · apply TransGen.single
      simpa [next,hm,encode,hz] using h1
    · simp only [hz,ite_false] at h1
      have h2 := inc_at M start (.restore q) (.main pp) v 0 (v j-1) j (by simp [compileInstr,hm])
      have har : v j-1+1=v j := by omega
      have ht : Reaches₁ (Counter.step (compile M start)) (cfg (.restore q) (Function.update v j (v j-1)) 0) (cfg (.main pp) v 0) :=
        TransGen.single (by simpa [har] using h2)
      simpa [next,hm,encode,hz] using prepend M start ht h1
  | muladd j e p =>
    have h1 := multiply_loop M start q j e p hm v (v j) 0
    have h2 := copy_loop M start q j 0 (Or.inl ⟨e,p,hm⟩) v 0 (5*v j)
    have h3 := add_loop M start q j e p hm 0 (Nat.zero_le _) v (5*v j) 0
    simp only [Nat.zero_add] at h1
    simp only [finish,hm,Nat.zero_add] at h2
    simp only [Fin.val_zero,Nat.sub_zero] at h3
    have ht := (h1.trans h2).trans h3
    simpa [next,hm,encode,Reaches₁] using ht
  | div j b p =>
    have h1 := goto M start (.main q) (.quotient q 0) v 0 (by simp [compileInstr,hm])
    have h2 := quotient_loop M start q j b p hm v (v j) 0 (radix_pos b) 0
    have h3 := copy_loop M start q j (mod5 b (v j)) (Or.inr ⟨b,p,hm⟩) v 0 (v j/radix b)
    simp only [Fin.val_zero,Nat.add_zero,Nat.zero_add,Function.update_eq_self] at h2
    simp only [finish,hm,Nat.zero_add] at h3
    simpa [next,hm,encode,mod5] using prepend M start (h2.trans h3) h1

omit [DecidableEq Q] in
lemma respects : Respects (step M) (Counter.step (compile M start)) (fun c d=>encode c=d) := by
  apply fun_respects.mpr
  intro c
  rcases c with ⟨label,v⟩
  cases label with
  | none => simp [step,encode,FRespects,Counter.step,compile,compileInstr,cfg]
  | some q => exact simulate M start q v
omit [DecidableEq Q] in
lemma eval_dom (c : Cfg Q J) :
    (eval (Counter.step (compile M start)) (encode c)).Dom ↔ (eval (step M) c).Dom :=
  tr_eval_dom (respects M start) rfl
end SingleFold.Macro

namespace SingleFold.Counter
open StateTransition Relation
variable {Q J : Type} [DecidableEq Q] [DecidableEq J]
omit [DecidableEq Q] in
lemma step_eq_none (M : Machine Q J) (c : Cfg Q J) : step M c=none ↔ c.state=M.halt := by
  rw [←M.halt_iff c.state]
  cases h : M.instr c.state <;> simp [step,h]
omit [DecidableEq Q] in
lemma reaches_iterate (M : Machine Q J) {c e : Cfg Q J} (h : Reaches (step M) c e) :
    ∃t,(next M)^[t] c=e := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @tail d e h hd ih =>
    rcases ih with ⟨t,rfl⟩
    refine ⟨t+1,?_⟩
    rw [Function.iterate_succ_apply']
    change step M ((next M)^[t] c)=some e at hd
    unfold step at hd
    split at hd
    · contradiction
    · exact Option.some.inj hd
omit [DecidableEq Q] in
lemma reaches_run (M : Machine Q J) (d : J → ℕ) (t : ℕ) :
    Reaches (step M) ⟨M.start,d⟩ (run M d t) := by
  induction t with
  | zero => exact ReflTransGen.refl
  | succ t ih =>
    rw [run_succ]
    cases h : M.instr (run M d t).state with
    | halt => simpa only [next,h] using ih
    | inc j p => exact ih.tail (by simp [step,h])
    | test j pz pd => exact ih.tail (by simp [step,h])
lemma halts_iff_exists (M : Machine Q J) (d : J → ℕ) : Halts M d ↔ ∃t,(run M d t).state=M.halt := by
  constructor
  · rintro ⟨t,ht,_⟩; exact ⟨t,ht⟩
  · intro h
    exact ⟨Nat.find h,Nat.find_spec h,fun t ht=>Nat.find_min h ht⟩
lemma eval_dom_iff_halts (M : Machine Q J) (d : J → ℕ) :
    (eval (step M) ⟨M.start,d⟩).Dom ↔ Halts M d := by
  rw [halts_iff_exists]
  constructor
  · intro h
    obtain ⟨hr,hh⟩ := mem_eval.mp (Part.get_mem h)
    obtain ⟨t,ht⟩ := reaches_iterate M hr
    refine ⟨t,?_⟩
    have := (step_eq_none M _).mp hh
    simpa only [run,ht] using this
  · rintro ⟨t,ht⟩
    have h := mem_eval.mpr ⟨reaches_run M d t,(step_eq_none M _).mpr ht⟩
    exact Part.dom_iff_mem.mpr ⟨_,h⟩
end SingleFold.Counter

end TruthMines.Core.NumberTheory
end

-- TuringSimulation
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Moved imports and namespaces by subject, narrowed dependencies and used Lean modules.

section

namespace TruthMines.Core.NumberTheory

noncomputable section

namespace SingleFold.TM2Macro

section
open Turing Turing.PartrecToTM2 StateTransition Relation
open Macro (mod5)
abbrev Symbol := Γ'
abbrev Store := Option Symbol
abbrev Stack := K'
instance : Fintype K' where
  elems := {.main,.rev,.aux,.stack}
  complete k := by cases k <;> simp
abbrev Stmt (Λ : Type) := TM2.Stmt (fun _ : Stack=>Symbol) Λ Store
abbrev Reg (n : ℕ) := Stack ⊕ Fin n
inductive Label (n : ℕ) (Λ : Type)
  | code (q : Stmt Λ) (v : Store)
  | restore (k : Stack) (d : Fin 5) (q : Stmt Λ) (v : Store)
  | start (i : Fin (n+1))
  | divide (i : Fin n)
  | bit (i : Fin n)
  | pushBit (i : Fin n) (d : Fin 5)
  | reverse (i : Fin n)
  | pushRev (i : Fin n) (d : Fin 5)

def digit : Symbol → Fin 5
  | .consₗ=>1 | .cons=>2 | .bit0=>3 | .bit1=>4
def symbol (d : Fin 5) : Store :=
  if d.val=1 then some .consₗ else if d.val=2 then some .cons else if d.val=3 then some .bit0 else if d.val=4 then some .bit1 else none
@[simp] lemma symbol_zero : symbol 0=none := rfl
@[simp] lemma symbol_digit (s : Symbol) : symbol (digit s)=some s := by cases s <;> rfl
lemma digit_pos (s : Symbol) : 0 < (digit s).val := by cases s <;> decide

def pack : List Symbol → ℕ
  | []=>0
  | s::l=>5*pack l+(digit s).val
@[simp] lemma pack_nil : pack []=0 := rfl
@[simp] lemma pack_cons (s : Symbol) (l : List Symbol) : pack (s::l)=5*pack l+(digit s).val := rfl
lemma pack_div (l : List Symbol) : pack l/5=pack l.tail := by
  cases l with
  | nil => rfl
  | cons s l => simp [Nat.mul_add_div, Nat.div_eq_of_lt (digit s).isLt]
lemma pack_mod (l : List Symbol) : mod5 false (pack l)=l.head?.elim 0 digit := by
  cases l with
  | nil => rfl
  | cons s l => apply Fin.ext; simp [mod5,Macro.radix, Nat.mod_eq_of_lt (digit s).isLt]
lemma pack_symbol (l : List Symbol) : symbol (mod5 false (pack l))=l.head? := by
  rw [pack_mod]; cases l <;> simp
lemma pack_restore (l : List Symbol) :
    (if (mod5 false (pack l)).val=0 then pack l/5 else 5*(pack l/5)+(mod5 false (pack l)).val)=pack l := by
  cases l with
  | nil => rfl
  | cons s l => cases s <;> simp [pack,mod5,Macro.radix,digit,Nat.mul_add_div]

variable {n : ℕ} {Λ : Type}
def program (M : Λ → Stmt Λ) (initial : Λ) : Label n Λ → Macro.Instr (Label n Λ) (Reg n)
  | .code q v => match q with
    | .push k f q => .muladd (.inl k) (digit (f v)) (.code q v)
    | .peek k f q => .div (.inl k) false (fun d=>.restore k d q (f v (symbol d)))
    | .pop k f q => .div (.inl k) false (fun d=>.code q (f v (symbol d)))
    | .load f q => .goto (.code q (f v))
    | .branch f q r => .goto (.code (if f v then q else r) v)
    | .goto f => .goto (.code (M (f v)) v)
    | .halt => .halt
  | .restore k d q v => if d.val=0 then .goto (.code q v) else .muladd (.inl k) d (.code q v)
  | .start i => if hi : i.val=0 then .goto (.code (M initial) none)
      else .muladd (.inl .main) (digit .cons) (.divide ⟨i.val-1,by omega⟩)
  | .divide i => .test (.inr i) (.reverse i) (.bit i)
  | .bit i => .div (.inr i) true (fun d=>.pushBit i d)
  | .pushBit i d => .muladd (.inl .rev) (digit (if d.val=0 then .bit0 else .bit1)) (.divide i)
  | .reverse i => .div (.inl .rev) false (fun d=>if d.val=0 then .start i.castSucc else .pushRev i d)
  | .pushRev i d => .muladd (.inl .main) d (.reverse i)

def values (S : Stack → List Symbol) (x : Fin n → ℕ) : Reg n → ℕ := Sum.elim (fun k=>pack (S k)) x
def encode (M : Λ → Stmt Λ) (c : TM2.Cfg (fun _ : Stack=>Symbol) Λ Store) (x : Fin n → ℕ) : Macro.Cfg (Label n Λ) (Reg n) :=
  ⟨c.l.map (fun l=>.code (M l) c.var),values c.stk x⟩
def codeCfg (q : Stmt Λ) (v : Store) (S : Stack → List Symbol) (x : Fin n → ℕ) : Macro.Cfg (Label n Λ) (Reg n) :=
  ⟨some (.code q v),values S x⟩
@[simp] lemma values_inl (S : Stack → List Symbol) (x : Fin n → ℕ) (k : Stack) : values S x (.inl k)=pack (S k) := rfl
@[simp] lemma values_inr (S : Stack → List Symbol) (x : Fin n → ℕ) (i : Fin n) : values S x (.inr i)=x i := rfl
lemma values_update (S : Stack → List Symbol) (x : Fin n → ℕ) (k : Stack) (l : List Symbol) :
    values (Function.update S k l) x=Function.update (values S x) (.inl k) (pack l) := by
  funext i
  rcases i with j|j
  · by_cases h : j=k <;> simp [values,Function.update_apply,h]
  · simp [values,Function.update_apply]

lemma stepAux_reaches (M : Λ → Stmt Λ) (initial : Λ) (q : Stmt Λ) (v : Store)
    (S : Stack → List Symbol) (x : Fin n → ℕ) :
    Reaches₁ (Macro.step (program M initial)) (codeCfg q v S x) (encode M (TM2.stepAux q v S) x) := by
  induction q generalizing v S with
  | halt => exact TransGen.single rfl
  | goto f => exact TransGen.single rfl
  | load f q ih => exact (ih (f v) S).head (r:=fun c d=>d∈Macro.step (program M initial) c) rfl
  | branch f q r ihq ihr =>
    cases h : f v
    · simpa only [Reaches₁,TM2.stepAux,h,Bool.false_eq_true,ite_false,Bool.cond_false] using
        (ihr v S).head (r:=fun c d=>d∈Macro.step (program M initial) c) (show Macro.step (program M initial) (codeCfg (.branch f q r) v S x)=some (codeCfg r v S x) by simp [Macro.step,Macro.next,program,codeCfg,h])
    · simpa only [Reaches₁,TM2.stepAux,h,ite_true,Bool.cond_true] using
        (ihq v S).head (r:=fun c d=>d∈Macro.step (program M initial) c) (show Macro.step (program M initial) (codeCfg (.branch f q r) v S x)=some (codeCfg q v S x) by simp [Macro.step,Macro.next,program,codeCfg,h])
  | push k f q ih =>
    apply (ih v (Function.update S k (f v::S k))).head (r:=fun c d=>d∈Macro.step (program M initial) c)
    change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.code q v)) (Function.update (values S x) (.inl k) (5*pack (S k)+(digit (f v)).val))) = some _
    rw [codeCfg,values_update,pack_cons]
  | pop k f q ih =>
    apply (ih (f v (S k).head?) (Function.update S k (S k).tail)).head (r:=fun c d=>d∈Macro.step (program M initial) c)
    change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.code q (f v (symbol (mod5 false (pack (S k))))))) (Function.update (values S x) (.inl k) (pack (S k)/5))) = some _
    rw [pack_symbol,pack_div,codeCfg,values_update]
  | peek k f q ih =>
    let d := mod5 false (pack (S k))
    let w := f v (S k).head?
    let V := Function.update (values S x) (.inl k) (pack (S k)/5)
    have h1 : Macro.step (program M initial) (codeCfg (.peek k f q) v S x)=
        some ⟨some (.restore k d q w),V⟩ := by
      change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.restore k d q (f v (symbol (mod5 false (pack (S k))))))) V)=some _
      rw [pack_symbol]
    have h2 : Macro.step (program M initial) ⟨some (.restore k d q w),V⟩=some (codeCfg q w S x) := by
      have hp : (if d.val=0 then pack (S k)/5 else 5*(pack (S k)/5)+d.val)=pack (S k) := pack_restore (S k)
      by_cases hd : d.val=0
      · rw [if_pos hd] at hp
        have hv : V=values S x := by
          dsimp [V]; rw [hp]
          exact Function.update_eq_self _ _
        change some (Macro.next (program M initial) (.restore k d q w) V)=some _
        simp only [Macro.next,program,hd,if_pos]
        rw [hv]; rfl
      · rw [if_neg hd] at hp
        change some (Macro.next (program M initial) (.restore k d q w) V)=some _
        simp only [Macro.next,program,hd,ite_false]
        have hV : V (.inl k)=pack (S k)/5 := Function.update_self _ _ _
        rw [hV]
        dsimp only [V]
        rw [Function.update_idem,hp]
        change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.code q w)) (Function.update (values S x) (.inl k) (values S x (.inl k))))=some _
        rw [Function.update_eq_self]; rfl

    exact ((ih w S).head (r:=fun c d=>d∈Macro.step (program M initial) c) h2).head
      (r:=fun c d=>d∈Macro.step (program M initial) c) h1

lemma respects (M : Λ → Stmt Λ) (initial : Λ) (x : Fin n → ℕ) :
    Respects (TM2.step M) (Macro.step (program M initial)) (fun c d=>encode M c x=d) := by
  apply fun_respects.mpr
  rintro ⟨l,v,S⟩
  cases l with
  | none => rfl
  | some l => exact stepAux_reaches M initial (M l) v S x
lemma eval_dom (M : Λ → Stmt Λ) (initial : Λ) (c : TM2.Cfg (fun _ : Stack=>Symbol) Λ Store) (x : Fin n → ℕ) :
    (eval (Macro.step (program M initial)) (encode M c x)).Dom ↔ (eval (TM2.step M) c).Dom :=
  tr_eval_dom (respects M initial x) rfl
end

section
open Turing Turing.PartrecToTM2 StateTransition Relation
lemma trNat_posNum (p : PosNum) : trNat (p:ℕ)=trPosNum p := by
  simp [trNat,trNum]
lemma trNat_div (a : ℕ) (ha : a≠0) : trNat a=(if a%2=0 then Γ'.bit0 else Γ'.bit1)::trNat (a/2) := by
  have H (m : Num) (hm : (m:ℕ)≠0) : trNat (m:ℕ)=(if (m:ℕ)%2=0 then Γ'.bit0 else Γ'.bit1)::trNat ((m:ℕ)/2) := by
    cases m with
    | zero => exact (hm rfl).elim
    | pos p =>
      change trNat (p:ℕ)=_
      rw [trNat_posNum]
      cases p with
      | one => simp [trPosNum]
      | bit0 p =>
        have he : ((p:ℕ)+(p:ℕ))%2=0 := by omega
        have hd : ((p:ℕ)+(p:ℕ))/2=(p:ℕ) := by omega
        simp only [Num.cast_pos,PosNum.cast_bit0,he,ite_true,hd,trPosNum,trNat_posNum]
      | bit1 p =>
        have he : ((p:ℕ)+(p:ℕ)+1)%2≠0 := by omega
        have hd : ((p:ℕ)+(p:ℕ)+1)/2=(p:ℕ) := by omega
        simp only [Num.cast_pos,PosNum.cast_bit1,he,ite_false,hd,trPosNum,trNat_posNum]
  simpa only [Num.to_of_nat] using H (a:Num) (by simpa only [Num.to_of_nat] using ha)

open Turing Turing.PartrecToTM2 StateTransition Relation
open Macro (mod5)
variable {n : ℕ} {Λ : Type}
def initValues (L R : List Symbol) (x : Fin n → ℕ) : Reg n → ℕ := values (K'.elim L R [] []) x
def initCfg (q : Label n Λ) (L R : List Symbol) (x : Fin n → ℕ) : Macro.Cfg (Label n Λ) (Reg n) :=
  ⟨some q,initValues L R x⟩
@[simp] lemma initValues_main (L R : List Symbol) (x : Fin n → ℕ) : initValues L R x (.inl .main)=pack L := rfl
@[simp] lemma initValues_rev (L R : List Symbol) (x : Fin n → ℕ) : initValues L R x (.inl .rev)=pack R := rfl
@[simp] lemma initValues_input (L R : List Symbol) (x : Fin n → ℕ) (i : Fin n) : initValues L R x (.inr i)=x i := rfl
lemma initValues_update_main (L R L' : List Symbol) (x : Fin n → ℕ) :
    Function.update (initValues L R x) (.inl .main) (pack L')=initValues L' R x := by
  funext j
  rcases j with k|i
  · cases k <;> simp [initValues,values,K'.elim]
  · simp [initValues,values]
lemma initValues_update_rev (L R R' : List Symbol) (x : Fin n → ℕ) :
    Function.update (initValues L R x) (.inl .rev) (pack R')=initValues L R' x := by
  funext j
  rcases j with k|i
  · cases k <;> simp [initValues,values,K'.elim]
  · simp [initValues,values]
lemma initValues_update_input (L R : List Symbol) (x : Fin n → ℕ) (i : Fin n) (a : ℕ) :
    Function.update (initValues L R x) (.inr i) a=initValues L R (Function.update x i a) := by
  funext j
  rcases j with k|j <;> simp [initValues,values,Function.update_apply]
variable (M : Λ → Stmt Λ) (initial : Λ)

lemma prepend {c d e : Macro.Cfg (Label n Λ) (Reg n)} (ht : Reaches₁ (Macro.step (program M initial)) d e) (h : (Macro.step (program M initial)) c=some d) : Reaches₁ (Macro.step (program M initial)) c e :=
  TransGen.head (r:=fun c d=>d∈(Macro.step (program M initial)) c) h ht

lemma reverse_loop (i : Fin n) (L R : List Symbol) (x : Fin n → ℕ) :
    Reaches₁ (Macro.step (program M initial)) (initCfg (.reverse i) L R x) (initCfg (.start i.castSucc) (R.reverse++L) [] x) := by
  induction R generalizing L with
  | nil =>
    apply TransGen.single
    have hv : Function.update (initValues L [] x) (.inl .rev) 0=initValues L [] x :=
      initValues_update_rev L [] [] x
    simp [Macro.step,initCfg,Macro.next,program,Macro.radix,hv]
  | cons s R ih =>
    have h1 : (Macro.step (program M initial)) (initCfg (.reverse i) L (s::R) x)=some (initCfg (.pushRev i (digit s)) L R x) := by
      change some (Macro.Cfg.mk (Q:=Label n Λ) (some (if (mod5 false (pack (s::R))).val=0 then .start i.castSucc else .pushRev i (mod5 false (pack (s::R))))) (Function.update (initValues L (s::R) x) (.inl .rev) (pack (s::R)/5)))=some _
      rw [show mod5 false (pack (s::R))=digit s from pack_mod _,
        show pack (s::R)/5=pack R from pack_div _, initValues_update_rev,
        if_neg (Nat.ne_of_gt (digit_pos s))]
      rfl
    have h2 : (Macro.step (program M initial)) (initCfg (.pushRev i (digit s)) L R x)=some (initCfg (.reverse i) (s::L) R x) := by
      change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.reverse i)) (Function.update (initValues L R x) (.inl .main) (pack (s::L))))=some _
      rw [initValues_update_main]; rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using prepend M initial (prepend M initial (ih (s::L)) h2) h1

lemma divide_loop (i : Fin n) (L R : List Symbol) (x : Fin n → ℕ) (a : ℕ) :
    Reaches₁ (Macro.step (program M initial)) (initCfg (.divide i) L R (Function.update x i a))
      (initCfg (.reverse i) L ((trNat a).reverse++R) (Function.update x i 0)) := by
  induction a using Nat.strong_induction_on generalizing R with
  | h a ih =>
    have hx : Function.update x i a i=a := Function.update_self _ _ _
    by_cases ha : a=0
    · subst a
      apply TransGen.single
      change some (Macro.Cfg.mk (Q:=Label n Λ) (some (if Function.update x i 0 i=0 then .reverse i else .bit i)) (initValues L R (Function.update x i 0)))=some _
      rw [Function.update_self,if_pos rfl]
      simp only [trNat_zero,List.reverse_nil,List.nil_append,initCfg]
    · let s : Symbol := if a%2=0 then .bit0 else .bit1
      have h1 : (Macro.step (program M initial)) (initCfg (.divide i) L R (Function.update x i a))=some (initCfg (.bit i) L R (Function.update x i a)) := by
        change some (Macro.Cfg.mk (Q:=Label n Λ) (some (if Function.update x i a i=0 then .reverse i else .bit i)) (initValues L R (Function.update x i a)))=some _
        rw [hx,if_neg ha]; rfl
      have h2 : (Macro.step (program M initial)) (initCfg (.bit i) L R (Function.update x i a))=some (initCfg (.pushBit i (mod5 true a)) L R (Function.update x i (a/2))) := by
        change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.pushBit i (mod5 true (Function.update x i a i)))) (Function.update (initValues L R (Function.update x i a)) (.inr i) (Function.update x i a i/2)))=some _
        rw [hx,initValues_update_input,Function.update_idem]; rfl
      have h3 : (Macro.step (program M initial)) (initCfg (.pushBit i (mod5 true a)) L R (Function.update x i (a/2)))=some (initCfg (.divide i) L (s::R) (Function.update x i (a/2))) := by
        change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.divide i)) (Function.update (initValues L R (Function.update x i (a/2))) (.inl .rev) (pack (s::R))))=some _
        rw [initValues_update_rev]; rfl
      have ht := prepend M initial (prepend M initial (prepend M initial (ih (a/2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (s::R)) h3) h2) h1
      simpa only [trNat_div a ha,List.reverse_cons,List.append_assoc,List.singleton_append] using ht

lemma one_input (i : Fin n) (L : List Symbol) (x : Fin n → ℕ) :
    Reaches₁ (Macro.step (program M initial)) (initCfg (.start i.succ) L [] x)
      (initCfg (.start i.castSucc) (trNat (x i)++Γ'.cons::L) [] (Function.update x i 0)) := by
  have h1 : (Macro.step (program M initial)) (initCfg (.start i.succ) L [] x)=some (initCfg (.divide i) (Γ'.cons::L) [] x) := by
    simp only [Macro.step,initCfg,Macro.next,program,Option.map_some,Fin.val_succ,
      Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,dite_false,Nat.add_sub_cancel,initValues_main]
    change some (Macro.Cfg.mk (Q:=Label n Λ) (some (.divide i)) (Function.update (initValues L [] x) (.inl .main) (pack (Γ'.cons::L))))=some _
    rw [initValues_update_main]
  have h2 := divide_loop M initial i (Γ'.cons::L) [] x (x i)
  simp only [Function.update_eq_self,List.append_nil] at h2
  have h3 := reverse_loop M initial i (Γ'.cons::L) (trNat (x i)).reverse (Function.update x i 0)
  simp only [List.reverse_reverse] at h3
  exact prepend M initial (h2.trans h3) h1
end

open Turing Turing.PartrecToTM2 StateTransition Relation
variable {n : ℕ} {Λ : Type}
def inputPrefix (x : Fin n → ℕ) (k : ℕ) (hk : k≤n) : List ℕ :=
  List.ofFn (fun j : Fin k=>x ⟨j.val,lt_of_lt_of_le j.isLt hk⟩)
def clearPrefix (x : Fin n → ℕ) (k : ℕ) : Fin n → ℕ := fun j=>if j.val<k then 0 else x j
lemma prefix_succ (x : Fin n → ℕ) (k : ℕ) (hk : k+1≤n) :
    inputPrefix x (k+1) hk=inputPrefix x k (by omega)++[x ⟨k,by omega⟩] := by
  unfold inputPrefix
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl
lemma prefix_update (x : Fin n → ℕ) (k : ℕ) (hk : k<n) :
    inputPrefix (Function.update x ⟨k,hk⟩ 0) k (by omega)=inputPrefix x k (by omega) := by
  apply congrArg List.ofFn
  funext j
  exact Function.update_of_ne (by intro he; have hh:=congrArg Fin.val he; exact Nat.ne_of_lt j.isLt hh) _ _
lemma clearPrefix_update (x : Fin n → ℕ) (k : ℕ) (hk : k<n) :
    clearPrefix (Function.update x ⟨k,hk⟩ 0) k=clearPrefix x (k+1) := by
  funext j
  by_cases h : j.val<k
  · simp [clearPrefix,h,show j.val<k+1 by omega]
  · by_cases he : j.val=k
    · have hej : j=⟨k,hk⟩ := Fin.ext he
      simp [clearPrefix,hej]
    · have hej : j≠⟨k,hk⟩ := fun hh=>he (congrArg Fin.val hh)
      simp [clearPrefix,h,show ¬j.val<k+1 by omega,Function.update_of_ne hej]
lemma trList_append (L R : List ℕ) : trList (L++R)=trList L++trList R := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append,trList,ih,List.append_assoc,List.cons_append]
variable (M : Λ → Stmt Λ) (initial : Λ)

lemma init_loop (k : ℕ) (hk : k≤n) (L : List Symbol) (x : Fin n → ℕ) :
    Reaches (Macro.step (program M initial)) (initCfg (.start ⟨k,by omega⟩) L [] x)
      (initCfg (.start 0) (trList (inputPrefix x k hk)++L) [] (clearPrefix x k)) := by
  induction k generalizing L x with
  | zero =>
    have hc : clearPrefix x 0=x := by funext j; simp [clearPrefix]
    rw [hc]
    exact ReflTransGen.refl
  | succ k ih =>
    have ht := (one_input M initial (⟨k,by omega⟩:Fin n) L x).to_reflTransGen
    have hs := ih (by omega) (trNat (x ⟨k,by omega⟩)++Γ'.cons::L) (Function.update x ⟨k,by omega⟩ 0)
    rw [prefix_update,clearPrefix_update] at hs
    have hh := ht.trans hs
    change ReflTransGen (fun c d=>d∈(Macro.step (program M initial)) c) _ _
    simp only [prefix_succ,trList_append,trList,List.append_assoc,List.cons_append,List.nil_append]
    exact hh

lemma initialize_reaches (x : Fin n → ℕ) :
    Reaches₁ (Macro.step (program M initial)) (initCfg (.start (Fin.last n)) [] [] x)
      (codeCfg (M initial) none (K'.elim (trList (List.ofFn x)) [] [] []) (fun _=>0)) := by
  have ht := init_loop M initial n le_rfl [] x
  have hp : inputPrefix x n le_rfl=List.ofFn x := rfl
  have hc : clearPrefix x n=(fun _=>0) := by funext j; simp [clearPrefix,j.isLt]
  rw [hp,hc,List.append_nil] at ht
  apply TransGen.tail' ht
  change some (Macro.next (program M initial) (.start 0) _)=some _
  simp only [Macro.next,program,Fin.val_zero]
  rfl
end SingleFold.TM2Macro

namespace SingleFold.Macro
open StateTransition Relation
open scoped Classical
variable {Q Q' J : Type} [DecidableEq J]
def Instr.map (f : Q → Q') : Instr Q J → Instr Q' J
  | .halt=>.halt | .goto q=>.goto (f q) | .inc j q=>.inc j (f q)
  | .test j q r=>.test j (f q) (f r) | .muladd j d q=>.muladd j d (f q)
  | .div j b q=>.div j b (f ∘ q)
def Instr.Within (p : Q → Prop) : Instr Q J → Prop
  | .halt=>True | .goto q=>p q | .inc _ q=>p q
  | .test _ q r=>p q ∧ p r | .muladd _ _ q=>p q | .div _ _ q=>∀ d,p (q d)
def Cfg.map (f : Q → Q') (c : Cfg Q J) : Cfg Q' J := ⟨c.label.map f,c.value⟩
def retract (p : Q → Prop) (q₀ : {q // p q}) (q : Q) : {q // p q} :=
  if h : p q then ⟨q,h⟩ else q₀
def restrict (M : Q → Instr Q J) (p : Q → Prop) (q₀ : {q // p q}) : {q // p q} → Instr {q // p q} J :=
  fun q=>Instr.map (retract p q₀) (M q.val)
lemma retract_val (p : Q → Prop) (q₀ : {q // p q}) (q : Q) (hq : p q) : (retract p q₀ q).val=q := by
  simp [retract,hq]
omit [DecidableEq J] in
lemma instr_retract (p : Q → Prop) (q₀ : {q // p q}) (i : Instr Q J) (hi : i.Within p) :
    Instr.map Subtype.val (Instr.map (retract p q₀) i)=i := by
  cases i <;> simp_all [Instr.map,Instr.Within,retract,Function.comp_def]
lemma cfg_next_map (f : Q → Q') (M : Q → Instr Q J) (q : Q) (v : J → ℕ) :
    Cfg.map f (next M q v)=next (fun _=>Instr.map f (M q)) (f q) v := by
  cases h : M q <;> simp only [next,h,Instr.map,Cfg.map]
  case test j p r => split <;> rfl
  all_goals rfl
lemma restrict_next (M : Q → Instr Q J) (p : Q → Prop) (q₀ : {q // p q})
    (hM : ∀ q,p q → (M q).Within p) (q : {q // p q}) (v : J → ℕ) :
    Cfg.map Subtype.val (next (restrict M p q₀) q v)=next M q.val v := by
  rw [cfg_next_map]
  have he : Instr.map Subtype.val (restrict M p q₀ q)=M q.val := instr_retract p q₀ _ (hM q q.property)
  rw [he]
  rfl
lemma restrict_respects (M : Q → Instr Q J) (p : Q → Prop) (q₀ : {q // p q})
    (hM : ∀ q,p q → (M q).Within p) :
    Respects (step (restrict M p q₀)) (step M) (fun c d=>Cfg.map Subtype.val c=d) := by
  apply fun_respects.mpr
  rintro ⟨l,v⟩
  cases l with
  | none => rfl
  | some q =>
    apply TransGen.single
    change some (next M q.val v)=some (Cfg.map Subtype.val (next (restrict M p q₀) q v))
    rw [restrict_next M p q₀ hM]
lemma restrict_eval_dom (M : Q → Instr Q J) (p : Q → Prop) (q₀ : {q // p q})
    (hM : ∀ q,p q → (M q).Within p) (c : Cfg {q // p q} J) :
    (eval (step (restrict M p q₀)) c).Dom ↔ (eval (step M) (Cfg.map Subtype.val c)).Dom :=
  (tr_eval_dom (restrict_respects M p q₀ hM) rfl).symm
end SingleFold.Macro

end

end TruthMines.Core.NumberTheory
end

-- RecursiveEnumeration
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Moved imports and namespaces by subject, narrowed dependencies and used Lean modules.

section

namespace TruthMines.Core.NumberTheory

noncomputable section

namespace SingleFold.TM2Macro
open Turing Turing.PartrecToTM2 StateTransition Relation
open scoped Classical
variable {n : ℕ} {Λ : Type}
def Good (A : Finset (Stmt Λ)) : Label n Λ → Prop
  | .code q _=>q∈A | .restore _ _ q _=>q∈A
  | .start _=>True | .divide _=>True | .bit _=>True | .pushBit _ _=>True
  | .reverse _=>True | .pushRev _ _=>True
inductive BLabel (n : ℕ) (C : Type)
  | code (q : C) (v : Store)
  | restore (k : Stack) (d : Fin 5) (q : C) (v : Store)
  | start (i : Fin (n+1))
  | divide (i : Fin n)
  | bit (i : Fin n)
  | pushBit (i : Fin n) (d : Fin 5)
  | reverse (i : Fin n)
  | pushRev (i : Fin n) (d : Fin 5)
  deriving Fintype
def forget (A : Finset (Stmt Λ)) : BLabel n {q // q∈A} → Label n Λ
  | .code q v=>.code q.val v | .restore k d q v=>.restore k d q.val v
  | .start i=>.start i | .divide i=>.divide i | .bit i=>.bit i | .pushBit i d=>.pushBit i d
  | .reverse i=>.reverse i | .pushRev i d=>.pushRev i d
lemma forget_good (A : Finset (Stmt Λ)) (q : BLabel n {q // q∈A}) : Good A (forget A q) := by
  cases q <;> simp only [forget,Good]
  all_goals exact Subtype.property _
lemma forget_surj (A : Finset (Stmt Λ)) (q : {q : Label n Λ // Good A q}) :
    ∃ b : BLabel n {q // q∈A}, forget A b=q.val := by
  rcases q with ⟨q,hq⟩
  cases q with
  | code q v => exact ⟨.code ⟨q,hq⟩ v,rfl⟩
  | restore k d q v => exact ⟨.restore k d ⟨q,hq⟩ v,rfl⟩
  | start i => exact ⟨.start i,rfl⟩
  | divide i => exact ⟨.divide i,rfl⟩
  | bit i => exact ⟨.bit i,rfl⟩
  | pushBit i d => exact ⟨.pushBit i d,rfl⟩
  | reverse i => exact ⟨.reverse i,rfl⟩
  | pushRev i d => exact ⟨.pushRev i d,rfl⟩
instance finite_good (A : Finset (Stmt Λ)) : Finite {q : Label n Λ // Good A q} :=
  Finite.of_surjective (fun b=>⟨forget A b,forget_good A b⟩) (fun q=>by
    obtain ⟨b,hb⟩:=forget_surj A q
    exact ⟨b,Subtype.ext hb⟩)
lemma program_within (M : Λ → Stmt Λ) (initial : Λ) (A : Finset (Stmt Λ))
    (hinit : M initial∈A) (hsub : ∀ q∈A,TM2.stmts₁ q⊆A)
    (hgoto : ∀ f, (TM2.Stmt.goto f : Stmt Λ)∈A → ∀ v,M (f v)∈A) :
    ∀ q : Label n Λ,Good A q → (program M initial q).Within (Good A) := by
  intro q hq
  cases q with
  | code q v =>
    change q∈A at hq
    have hs := hsub q hq
    cases q with
    | push k f q => exact hs (by simp [TM2.stmts₁,TM2.stmts₁_self])
    | peek k f q => intro d; exact hs (by simp [TM2.stmts₁,TM2.stmts₁_self])
    | pop k f q => intro d; exact hs (by simp [TM2.stmts₁,TM2.stmts₁_self])
    | load f q => exact hs (by simp [TM2.stmts₁,TM2.stmts₁_self])
    | branch f q r =>
      change (if f v then q else r)∈A
      split <;> exact hs (by simp [TM2.stmts₁,TM2.stmts₁_self])
    | goto f => exact hgoto f hq v
    | halt => trivial
  | restore k d q v => dsimp only [program]; split <;> exact hq
  | start i => simp only [program]; split <;> simp_all [Macro.Instr.Within,Good]
  | divide i => exact ⟨trivial,trivial⟩
  | bit i => intro d; trivial
  | pushBit i d => trivial
  | reverse i => intro d; change Good A (if d.val=0 then _ else _); split <;> trivial
  | pushRev i d => trivial

def statements (M : Λ → Stmt Λ) (S : Finset Λ) : Finset (Stmt Λ) := S.biUnion (fun l=>TM2.stmts₁ (M l))
lemma statements_self (M : Λ → Stmt Λ) (S : Finset Λ) {l : Λ} (hl : l∈S) : M l∈statements M S :=
  Finset.mem_biUnion.mpr ⟨l,hl,TM2.stmts₁_self⟩
lemma statements_sub (M : Λ → Stmt Λ) (S : Finset Λ) (q : Stmt Λ) (hq : q∈statements M S) :
    TM2.stmts₁ q⊆statements M S := by
  obtain ⟨l,hl,hq⟩:=Finset.mem_biUnion.mp hq
  intro r hr
  exact Finset.mem_biUnion.mpr ⟨l,hl,TM2.stmts₁_trans hq hr⟩
lemma statements_goto (M : Λ → Stmt Λ) (S : Finset Λ) (hS : ∀ l∈S,TM2.SupportsStmt S (M l))
    (f : Store → Λ) (hf : (TM2.Stmt.goto f : Stmt Λ)∈statements M S) (v : Store) :
    M (f v)∈statements M S := by
  obtain ⟨l,hl,hf⟩:=Finset.mem_biUnion.mp hf
  exact statements_self M S (TM2.stmts₁_supportsStmt_mono hf (hS l hl) v)

instance fintype_good (A : Finset (Stmt Λ)) : Fintype {q : Label n Λ // Good A q} := Fintype.ofFinite _
abbrev FiniteState (n : ℕ) (M : Λ → Stmt Λ) (S : Finset Λ) := {q : Label n Λ // Good (statements M S) q}
def finStart (M : Λ → Stmt Λ) (S : Finset Λ) : FiniteState n M S := ⟨.start (Fin.last n),trivial⟩
def finProgram (M : Λ → Stmt Λ) (initial : Λ) (S : Finset Λ) : FiniteState n M S → Macro.Instr (FiniteState n M S) (Reg n) :=
  Macro.restrict (program M initial) (Good (statements M S)) (finStart M S)
def counterProgram (M : Λ → Stmt Λ) (initial : Λ) (S : Finset Λ) : Counter.Machine (Macro.State (FiniteState n M S)) (Macro.Reg (Reg n)) :=
  Macro.compile (finProgram M initial S) (finStart M S)
def inputSlot : Macro.Reg (Reg n) → Option (Fin n)
  | .inl (.inr i)=>some i | _=>none
def counterInput (a : Fin n → ℕ) : Macro.Reg (Reg n) → ℕ := fun j=>(inputSlot j).elim 0 a
lemma counterInput_eq (a : Fin n → ℕ) : counterInput a=Sum.elim (initValues [] [] a) (fun b=>if b then 0 else 0) := by
  funext j
  rcases j with (k|i)|b
  · cases k <;> rfl
  · rfl
  · cases b <;> rfl
lemma counter_halts (M : Λ → Stmt Λ) (initial : Λ) (S : Finset Λ)
    (hini : initial∈S) (hS : ∀ l∈S,TM2.SupportsStmt S (M l)) (a : Fin n → ℕ) :
    Counter.Halts (counterProgram M initial S) (counterInput a) ↔
      (eval (TM2.step M) ⟨some initial,none,K'.elim (trList (List.ofFn a)) [] [] []⟩).Dom := by
  let c : Macro.Cfg (FiniteState n M S) (Reg n) := ⟨some (finStart M S),initValues [] [] a⟩
  have hstep := program_within M initial (statements M S) (statements_self M S hini)
    (statements_sub M S) (statements_goto M S hS) (n:=n)
  have henc : Macro.encode c=⟨(counterProgram M initial S).start,counterInput a⟩ := by
    rw [counterInput_eq]
    rfl
  have hfin := Macro.restrict_eval_dom (program M initial) (Good (statements M S)) (finStart M S) hstep c
  have htrace := reaches_eval (initialize_reaches M initial a).to_reflTransGen
  have hsim := eval_dom M initial ⟨some initial,none,K'.elim (trList (List.ofFn a)) [] [] []⟩ (fun _ : Fin n=>0)
  calc
    Counter.Halts (counterProgram M initial S) (counterInput a) ↔
        (eval (Counter.step (counterProgram M initial S)) (Macro.encode c)).Dom := by
          rw [henc]; exact (Counter.eval_dom_iff_halts _ _).symm
    _ ↔ (eval (Macro.step (finProgram M initial S)) c).Dom := Macro.eval_dom _ _ c
    _ ↔ (eval (Macro.step (program M initial)) (initCfg (.start (Fin.last n)) [] [] a)).Dom := hfin
    _ ↔ (eval (Macro.step (program M initial))
      (codeCfg (M initial) none (K'.elim (trList (List.ofFn a)) [] [] []) (fun _=>0))).Dom := by rw [htrace]
    _ ↔ _ := hsim

lemma exists_code {p : (Fin n → ℕ) → Prop} (hp : REPred p) :
    ∃ c : ToPartrec.Code,∀a,(ToPartrec.Code.eval c (List.ofFn a)).Dom ↔ p a := by
  let f (v : List.Vector ℕ n) : Part ℕ :=
    (Part.assert (p v.get) (fun _=>Part.some ())).map (fun _=>0)
  have hf : Partrec f := (hp.comp Primrec.vector_get'.to_comp).map (Computable.const 0).to₂
  obtain ⟨c,hc⟩:=ToPartrec.Code.exists_code (Nat.Partrec'.of_part hf)
  refine ⟨c,fun a=>?_⟩
  rw [←List.Vector.toList_ofFn a]
  change (ToPartrec.Code.eval c (List.Vector.ofFn a).val).Dom ↔p a
  rw [hc]
  have hg : (List.Vector.ofFn a).get=a := funext (List.Vector.get_ofFn a)
  change (∃ _ : p (List.Vector.ofFn a).get, True) ↔p a
  rw [hg]
  simp

theorem exists_counter {p : (Fin n → ℕ) → Prop} (hp : REPred p) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : Counter.Machine Q (Macro.Reg (Reg n))),
      ∀a, p a ↔ Counter.Halts M (counterInput a) := by
  obtain ⟨c,hc⟩:=exists_code hp
  let initial := trNormal c Cont'.halt
  let S := codeSupp c Cont'.halt
  have hS := tr_supports c Cont'.halt
  refine ⟨Macro.State (FiniteState n tr S),inferInstance,inferInstance,counterProgram tr initial S,fun a=>?_⟩
  rw [counter_halts tr initial S hS.1 hS.2]
  change p a ↔ (eval (TM2.step tr) (init c (List.ofFn a))).Dom
  rw [PartrecToTM2.tr_eval]
  exact (hc a).symm
end SingleFold.TM2Macro

end

end TruthMines.Core.NumberTheory
end

-- Universal
/-! A fixed asynchronous paperfolding controller for each recursively
enumerable set. Only the length of one periodic counter depends on the
input. -/

noncomputable section

namespace TruthMines.StrictStability

open TruthMines.Core.NumberTheory.SingleFold

theorem universal_rules {p : ℕ → Prop} (hp : REPred p) :
    ∃ (L : Type) (_ : Fintype L) (R : Rules L), ∀ n : ℕ,
      (∃ f, R.Run (2^n) f) ↔ ¬p n := by
  let q := fun a : Fin 1 → ℕ => p (a 0)
  have he : Computable (fun a : Fin 1 → ℕ => a 0) := by
    exact (Computable.vector_get.comp Computable.vector_ofFn'
      (Computable.const (0 : Fin 1))).of_eq fun _ => List.Vector.get_ofFn _ _
  have hq : REPred q := hp.comp he
  obtain ⟨Q,hfin,hdec,M,hM⟩ := TM2Macro.exists_counter hq
  let input := fun j => (TM2Macro.inputSlot (n := 1) j).isSome
  let R := Rows.rules (Rows.process M input)
  refine ⟨_,inferInstance,R,fun n => ?_⟩
  have hi : Rows.initial input n = TM2Macro.counterInput (fun _ : Fin 1 => n) := by
    funext j
    unfold Rows.initial input TM2Macro.counterInput
    cases TM2Macro.inputSlot j <;> rfl
  change (∃ f, (Rows.rules (Rows.process M input)).Run (2^n) f) ↔ _
  rw [Rows.rows_iff,Rows.forever_iff,hi,←hM]

/-- All the sets, including the edge and wire sets, are fixed for p. -/
theorem universal_clock {p : ℕ → Prop} (hp : REPred p) :
    ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I) (D : Device E I),
      ∀ n : ℕ, D.Runs (2^n) ↔ ¬p n := by
  classical
  obtain ⟨L,hL,R,hR⟩ := universal_rules hp
  refine ⟨Edge L,Wire L,inferInstance,inferInstance,controller R,fun n => ?_⟩
  rw [controller_iff R (by positivity),hR]

def halts (n : ℕ) :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

theorem halts_re : REPred halts :=
  (ComputablePred.halting_problem_re 0).comp (Primrec.ofNat _).to_comp

theorem halts_not_computable : ¬ ComputablePred halts := by
  intro h
  apply ComputablePred.halting_problem 0
  classical
  have he : ComputablePred (fun c : Nat.Partrec.Code => halts (Encodable.encode c)) := by
    exact Computable.computablePred (h.decide.comp Primrec.encode.to_comp)
  exact he.of_eq (by intro a; simp [halts])

end TruthMines.StrictStability
end

-- Undecidable
/-!
# Undecidability of strict stability of finite rational matrix families

The input consists of ordinary square matrices of a common positive
dimension. No start state, graph constraint, or auxiliary parameters are
part of the question. The reduction varies only the dimension and the
entries, keeping the number of matrices fixed.
-/

noncomputable section

namespace TruthMines.StrictStability

/-- A primitive recursive map from machine indices to valid, nonempty
lists of square rational matrices. Every image has bounded products,
and strict stability corresponds to halting. -/
theorem halting_reduction :
    ∃ (k : ℕ) (f : ℕ → Table), 0 < k ∧ Primrec f ∧
      ∀ n : ℕ, ∃ (d : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℚ),
        0 < d ∧ f n = table A ∧ ProductBounded A ∧ (StrictlyStable A ↔ halts n) := by
  classical
  obtain ⟨E,I,hE,hI,D,hD⟩ := universal_clock halts_re
  obtain ⟨U,hU,decU,⟨A⟩⟩ := rational_clock
  have : Nonempty U := A.states
  have hn : ∃ n, ¬halts n := by
    by_contra! h
    apply halts_not_computable
    exact ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const _, by
      funext n
      simp [h n]⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨_,e,_⟩ := (hD n).mpr hn
  have : Nonempty (Packet D) := ⟨e 0,fun i =>
    ⟨List.replicate (D.speed (e 0) i - 1) false,by simp⟩⟩
  refine ⟨Fintype.card (Packet D),_,Fintype.card_pos,display_primrec D A,fun m =>
    ⟨_,display D A (2^m),Nat.mul_pos (by positivity) (width_pos I U),rfl,
      display_bounded D A (by positivity),?_⟩⟩
  rw [display_iff _ _ (by positivity),hD,not_not]

end TruthMines.StrictStability
end
namespace TruthMines.StrictStability
open Encodable

-- 按照 finPi 对每个值附上它的下标。
def indexed (l : List ℕ) : ℕ :=
  encode ((List.range l.length).map fun i => Nat.pair i (l.getD i 0))

theorem indexed_prim : Primrec indexed := by
  exact Primrec.encode.comp (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (g := fun l i => Nat.pair i (l.getD i 0))
    (Primrec₂.natPair.comp Primrec.snd ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd)))

theorem enc_map {α : Type} [Encodable α] (l : List α) :
    encode (l.map encode) = encode l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,encode_list_cons,ih]; rfl

theorem indexed_eq {α : Type} [Encodable α] {n : ℕ} (f : Fin n → α) :
    indexed (List.ofFn (fun i => encode (f i))) = encode f := by
  let u : Fin n → (Σ _ : Fin n, α) := fun i => ⟨i,f i⟩
  change _ = encode (List.Vector.ofFn u).toList
  rw [List.Vector.toList_ofFn]
  rw [← enc_map (List.ofFn u),List.map_ofFn]
  unfold indexed
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < n := by simpa using hj
  simp [List.getD,hi',u,Function.comp_apply]
  rfl

def liftCode {α : Type} (c : α → ℕ) (l : List α) := indexed (l.map c)

theorem liftCode_prim {α : Type} [Primcodable α] {c : α → ℕ} (hc : Primrec c) :
    Primrec (liftCode c) :=
  indexed_prim.comp (Primrec.list_map Primrec.id (g := fun _ x => c x) (hc.comp Primrec.snd))

theorem liftCode_eq {α β : Type} [Encodable β] (c : α → ℕ) (g : β → α)
    (hg : ∀ x, c (g x) = encode x) {n : ℕ} (f : Fin n → β) :
    liftCode c (List.ofFn fun i => g (f i)) = encode f := by
  unfold liftCode
  rw [List.map_ofFn,← indexed_eq f]
  congr 2
  funext i
  exact hg (f i)

def codeTable (t : Table) :=
  Nat.pair (t.getD 0 []).length (Nat.pair t.length (liftCode (liftCode (liftCode encode)) t))

theorem codeTable_prim : Primrec codeTable := by
  exact Primrec₂.natPair.comp
    (Primrec.list_length.comp ((Primrec.list_getD []).comp Primrec.id (Primrec.const 0)))
    (Primrec₂.natPair.comp Primrec.list_length (liftCode_prim (liftCode_prim
      (liftCode_prim Primrec.encode))))

theorem codeTable_eq {d k : ℕ} (hk : 0 < k)
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    codeTable (table A) =
      encode (⟨d,k,A⟩ : Σ n m : ℕ, Fin m → Matrix (Fin n) (Fin n) ℚ) := by
  let row := fun f : Fin d → ℚ => List.ofFn fun i => fraction (f i)
  let mat := fun M : Matrix (Fin d) (Fin d) ℚ => List.ofFn fun j => row (M j)
  have hrow (f : Fin d → ℚ) : liftCode encode (row f) = encode f :=
    liftCode_eq encode fraction (fun _ => rfl) f
  have hmat (M : Matrix (Fin d) (Fin d) ℚ) :
      liftCode (liftCode encode) (mat M) = encode M :=
    liftCode_eq _ row hrow (fun j => M j)
  have hdim : ((table A).getD 0 []).length = d := by
    simp [table,List.getD,hk]
  unfold codeTable
  rw [hdim,show (table A).length = k from List.length_ofFn]
  have hm : liftCode (liftCode (liftCode encode)) (table A) = encode A := liftCode_eq _ mat hmat A
  rw [hm]
  rfl

end TruthMines.StrictStability

namespace TruthMines.StrictStability
open OMA.S_joint_spectral_radius_strict_inequality_decidability
open Filter Topology NNReal

variable {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℚ)

noncomputable def realWord (w : List (Fin m)) : Matrix (Fin d) (Fin d) ℝ :=
  (Rat.castHom ℝ).mapMatrix (wordProd A w)

theorem realWord_ofFn {k : ℕ} (f : Fin k → Fin m) :
    realWord A (List.ofFn f) =
      (List.ofFn fun i => (A (f i)).map ((↑) : ℚ → ℝ)).prod := by
  rw [realWord,wordProd,map_list_prod,List.map_ofFn,List.map_ofFn]
  rfl

theorem realWord_le [NeZero d] (w : List (Fin m)) {C : ℝ}
    (h : ∀ i j, |(wordProd A w i j : ℝ)| ≤ C) :
    ‖realWord A w‖ ≤ (d:ℝ) * C := by
  rw [Matrix.linfty_opNorm_def]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => ∑ j, ‖realWord A w i j‖₊)
  rw [hi,NNReal.coe_sum]
  calc
    _ ≤ ∑ _j : Fin d, C := by
      apply Finset.sum_le_sum
      intro j _
      rw [coe_nnnorm,Real.norm_eq_abs]
      exact h i j
    _ = _ := by simp

theorem entry_le_realWord (w : List (Fin m)) (i j : Fin d) :
    |(wordProd A w i j : ℝ)| ≤ ‖realWord A w‖ := by
  have h : ∑ j, ‖realWord A w i j‖₊ ≤
      Finset.univ.sup (fun i => ∑ j, ‖realWord A w i j‖₊) :=
    Finset.le_sup (f := fun i => ∑ j, ‖realWord A w i j‖₊) (Finset.mem_univ i)
  have h' : ‖realWord A w i j‖₊ ≤ ∑ j, ‖realWord A w i j‖₊ :=
    Finset.single_le_sum (f := fun j => ‖realWord A w i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  rw [Matrix.linfty_opNorm_def]
  change |realWord A w i j| ≤ _
  rw [← Real.norm_eq_abs,← coe_nnnorm]
  exact h'.trans h

theorem peak_iff (hm : 0 < m) (k : ℕ) (r : ℝ) :
    rhoHat hm A k < r ↔ ∀ w : List (Fin m), w.length = k → ‖realWord A w‖ < r := by
  let : NeZero m := ⟨hm.ne'⟩
  unfold rhoHat
  rw [Finset.sup'_lt_iff]
  simp only [← realWord_ofFn,Finset.mem_univ,forall_const]
  constructor
  · rintro h w rfl
    simpa using h w.get
  · exact fun h f => h _ List.length_ofFn

theorem peak_nonneg (hm : 0 < m) (k : ℕ) : 0 ≤ rhoHat hm A k := by
  let : NeZero m := ⟨hm.ne'⟩
  by_contra! h
  exact (norm_nonneg _).not_gt ((peak_iff A hm k 0).mp h (List.replicate k 0) (by simp))

theorem jsr_lt_one_iff_contracting_length (hm : 0 < m) :
    jointSpectralRadius hm A < 1 ↔ ∃ k : ℕ, 0 < k ∧ rhoHat hm A k < 1 := by
  unfold jointSpectralRadius
  rw [csInf_lt_iff]
  · constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,h⟩
      exact ⟨k,hk,lt_of_not_ge fun he => h.not_ge (Real.one_le_rpow he (by positivity))⟩
    · rintro ⟨k,hk,h⟩
      exact ⟨_,⟨k,hk,rfl⟩,Real.rpow_lt_one (peak_nonneg A hm k) h (by positivity)⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact Real.rpow_nonneg (peak_nonneg A hm k) _
  · exact ⟨_,1,by decide,rfl⟩

-- 固定长度的所有乘积都收缩时，按该长度分块。余下的乘积有统一上界。
theorem threshold_stable (hd : 0 < d) (hm : 0 < m) (hb : ProductBounded A) :
    jointSpectralRadius hm A < 1 ↔ StrictlyStable A := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [jsr_lt_one_iff_contracting_length A hm]
  constructor
  · rintro ⟨k,hk,hr⟩
    obtain ⟨C,hC,hb⟩ := hb
    let r := rhoHat hm A k
    have h0 : 0 ≤ r := peak_nonneg A hm k
    have hblock (t : ℕ) (w : List (Fin m)) (hw : t*k ≤ w.length) :
        ‖realWord A w‖ ≤ r^t * ((d:ℝ)*C) := by
      induction t generalizing w with
      | zero => simpa using realWord_le A w (hb w)
      | succ t ih =>
        rw [Nat.succ_mul] at hw
        have h₁ : (w.take k).length = k := by rw [List.length_take,min_eq_left (by omega)]
        have h₂ : t*k ≤ (w.drop k).length := by rw [List.length_drop]; omega
        have h₃ : ‖realWord A (w.take k)‖ ≤ r := by
          apply le_of_forall_gt_imp_ge_of_dense
          exact fun b he => ((peak_iff A hm k b).mp he _ h₁).le
        have he : realWord A w = realWord A (w.take k) * realWord A (w.drop k) := by
          unfold realWord
          rw [← map_mul,← wordProd_append,List.take_append_drop]
        rw [he,pow_succ',mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_mul h₃ (ih _ h₂) (norm_nonneg _) h0)
    apply Decays.strict
    intro ε hε
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).mul_const ((d:ℝ)*C)
    rw [zero_mul] at hl
    obtain ⟨t,ht⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    exact ⟨t*k,fun w hw i j => (entry_le_realWord A w i j).trans_lt
      ((hblock t w hw).trans_lt ht)⟩
  · intro hs
    obtain ⟨N,hN⟩ := hs.decays (1 / (2*(d:ℝ))) (by positivity)
    refine ⟨N+1,Nat.succ_pos _,(peak_iff A hm _ _).mpr ?_⟩
    intro w hw
    refine (realWord_le A w (fun i j => (hN w (by omega) i j).le)).trans_lt ?_
    have h : 0 < (d : ℝ) := by positivity
    field_simp
    linarith

end TruthMines.StrictStability

open TruthMines.StrictStability in
theorem OMA.disproof : ¬ (type_of% @OMA.S_joint_spectral_radius_strict_inequality_decidability.main) := by
  rintro ⟨test,ht,hdec⟩
  obtain ⟨m,f,hm,hf,hr⟩ := halting_reduction
  have hp : ComputablePred (fun n => test (codeTable (f n)) = true) :=
    ComputablePred.computable_iff.mpr
      ⟨_,ht.comp (codeTable_prim.comp hf).to_comp,rfl⟩
  apply halts_not_computable
  refine hp.of_eq (fun n => ?_)
  obtain ⟨d,A,hd,he,hb,hs⟩ := hr n
  rw [he,codeTable_eq hm,hdec d m hd hm A,threshold_stable A hd hm hb,hs]
