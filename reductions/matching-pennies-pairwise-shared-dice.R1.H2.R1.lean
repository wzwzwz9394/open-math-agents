import OMAReductions.R_matching_pennies_pairwise_shared_dice_R1

-- Reduction matching-pennies-pairwise-shared-dice.R1.H2.R1 of step matching-pennies-pairwise-shared-dice.R1.H2
-- Credit: @MonMothma1ABY

/-!
## A mandatory input, seen from the remaining players

The input e is necessary for one sign. Call that sign Heads and let x
be the probability of its required value. Pin e to that value. In the
pinned profile M, L are the two unanimity probabilities, and U, S are
the corresponding probabilities with both endpoints omitted.

* The strict branch of face_balance and the centered slope ratio a give
  P = x M, Q = (1-a) S, x L = (x-a) S and a U < P. In particular x > a.
  Outside this branch, simply deleting the endpoints already works.
* Form any partition into n parts on any product law. A conjunction on
  each part preserves unanimous Heads. Bundling restores the original
  binary format. This proves the strict grouping filter in the second
  hypothesis, with the competing biases and the detached pair bias free.
* The remaining estimate only asks for one scalar objective per t.
  Freeze the 2m+2 ordinary votes. The extra observer sees just the
  columns assigned to none. For a given t the best A can be picked
  separately on each observation cell, by comparing the two weighted
  masses of that cell. No monotonicity is imposed on this response.
* Given the finite geometric implication, two such responses suffice.
  Only the observer needs the extra bit that chooses between them.
  The proof below implements that bit and verifies both payoffs.

Both hypotheses are open here. The first is independent of the game.
The second is the remaining extremal estimate on finite product laws.
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R1_H2_R1
open OMA.S_matching_pennies_pairwise_shared_dice
open OMA.R_matching_pennies_pairwise_shared_dice_R1
open Finset
open scoped Classical

/-- A finite geometric question. Does a lower envelope test on the
support function give a chord meeting both reciprocal demands? -/
def H1 : Prop :=
  ∀ (J : Type) [Fintype J] (U V : J → ℝ) (P Q : ℝ),
    0 < P → 0 < Q → (∀ j, 0 ≤ U j ∧ 0 ≤ V j) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ j, P*Q ≤ t^2*Q*U j + (1-t)^2*P*V j) →
    ∃ i j : J, ∃ b ∈ Set.Icc (0:ℝ) 1, ∃ r ∈ Set.Icc (0:ℝ) 1,
      P ≤ ((1-b)*U i+b*U j)*r ∧ Q ≤ ((1-b)*V i+b*V j)*(1-r)

/-- A single weighted inequality on an even exterior. The two endpoint
votes have already been pinned, and the erased bit no longer occurs.
The q, W and h below are fixed across directions. Only the observer's
Boolean test A is allowed to depend on t. -/

def H2 : Prop :=
  ∀ m : ℕ,
    let n := 2*m+3
    let E := Die (n+2)
    let X := E → Fin 2
    let mass := fun {D : Type} [Fintype D] (q : D → ℝ) (f : (D → Fin 2) → ℝ) =>
      ∑ z : D → Fin 2, (∏ d, if z d = 0 then 1-q d else q d)*f z
    let ev := @mass E inferInstance
    ∀ (p : E → ℝ) (e : E) (g : Fin (n+2) → X → ℝ) (x a : ℝ),
    (∀ d, p d ∈ Set.Icc 0 1) →
    (∀ i z, g i z = 0 ∨ g i z = 1) →
    (∀ i (z w : X), (∀ d : E, i ∈ d.val → d ≠ e → z d = w d) → g i z = g i w) →
    let M := ev p (fun z => ∏ i, g i z)
    let L := ev p (fun z => ∏ i, (1-g i z))
    let U := ev p (fun z => ∏ i, if i ∈ e.val then 1 else g i z)
    let S := ev p (fun z => ∏ i, if i ∈ e.val then 1 else 1-g i z)
    let P := x*M
    let Q := (1-a)*S
    a ∈ Set.Icc (48/100) (52/100) → x ∈ Set.Ioo a 1 →
    0 < P → 0 < Q → 618272/1000000 ≤ 2^(n+2)*P*Q →
    x*L = (x-a)*S → a*U < P →
    (∀ (q : E → ℝ) (u : Fin (n+2) → X → ℝ), (∀ d, q d ∈ Set.Icc 0 1) →
      (∀ i z, u i z = 0 ∨ u i z = 1) →
      (∀ i (z w : X), (∀ d : E, i ∈ d.val → z d = w d) → u i z = u i w) →
      P ≤ ev q (fun z => ∏ i, u i z) → ev q (fun z => ∏ i, (1-u i z)) ≤ Q) →
    (∀ (π : Fin (n+2) → Fin n) (q : E → ℝ), (∀ d, q d ∈ Set.Icc 0 1) →
      ∀ r ∈ Set.Icc (0:ℝ) 1, P ≤ r*ev q (fun z => ∏ i, g i z) →
      (1-r)*ev q (fun z => ∏ k, (1-∏ i ∈ univ.filter (fun j => π j = k), g i z)) < Q) →
    ∃ (q : E → ℝ) (W : Option (Fin (2*m+2)) → E → Prop) (h : Fin (2*m+2) → X → ℝ),
      (∀ d, q d ∈ Set.Icc 0 1) ∧
      (∀ d, (univ.filter (fun i => W i d)).card ≤ 2) ∧
      (∀ i z, h i z = 0 ∨ h i z = 1) ∧
      (∀ i (z w : X), (∀ d, W (some i) d → z d = w d) → h i z = h i w) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ A : X → Fin 2,
        (∀ (z w : X), (∀ d, W none d → z d = w d) → A z = A w) ∧
        P*Q ≤ t^2*Q*ev q (fun z => (A z).val * ∏ i, h i z) +
          (1-t)^2*P*ev q (fun z => (1-(A z).val : ℝ) * ∏ i, (1-h i z))

namespace Needed

theorem face_balance {P Q a b p U V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (hQ : 0 < Q)
    (hx : P+(1-p)*a ≤ U) (hy : Q+p*b ≤ V)
    (hu : b*U ≤ b*P+a*Q) (hv : a*V ≤ a*Q+b*P)
    (h : P-p*a ≤ 0 ∨ Q-(1-p)*b ≤ 0)
    (hne : ∀ r ∈ Set.Icc (0:ℝ) 1, P ≤ U*r → Q ≤ V*(1-r) → False) :
    (P = p*a ∧ V = Q+p*b ∧ b*U < b*P+a*Q ∧ 0 < Q-(1-p)*b) ∨
    (Q = (1-p)*b ∧ U = P+(1-p)*a ∧ a*V < a*Q+b*P ∧ 0 < P-p*a) := by
  have hz := add_pos (mul_pos hb hP) (mul_pos ha hQ)
  have cannot (hu' : b*U = b*P + a*Q) (hv' : a*V = a*Q + b*P) : False := by
    let r := b*P/(b*P+a*Q)
    have hr : r ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(div_pos (mul_pos hb hP) hz).le,(div_le_one hz).mpr
        (le_add_of_nonneg_right (mul_pos ha hQ).le)⟩
    have he : (b*P+a*Q)*r = b*P := mul_div_cancel₀ _ hz.ne'
    apply hne r hr
    · apply le_of_mul_le_mul_left _ hb
      rw [← mul_assoc,hu',he]
    · apply le_of_mul_le_mul_left _ ha
      rw [← mul_assoc,hv']
      linarith only [he]
  rcases h with h|h
  · left
    have heq : P = p*a := by
      apply mul_left_cancel₀ hb.ne'
      linarith only [hv,mul_le_mul_of_nonneg_left hy ha.le,mul_le_mul_of_nonneg_left h hb.le]
    have hV : V = Q+p*b := by
      apply mul_left_cancel₀ ha.ne'
      rw [heq] at hv
      linarith only [hv,mul_le_mul_of_nonneg_left hy ha.le]
    have hi := lt_of_le_of_ne hu (fun hu' => cannot hu' (by rw [hV,heq];ring))
    refine ⟨heq,hV,hi,?_⟩
    apply pos_of_mul_pos_right _ ha.le
    linarith only [hi,mul_le_mul_of_nonneg_left hx hb.le]
  · right
    have heq : Q = (1-p)*b := by
      apply mul_left_cancel₀ ha.ne'
      linarith only [hu,mul_le_mul_of_nonneg_left hx hb.le,mul_le_mul_of_nonneg_left h ha.le]
    have hU : U = P+(1-p)*a := by
      apply mul_left_cancel₀ hb.ne'
      rw [heq] at hu
      linarith only [hu,mul_le_mul_of_nonneg_left hx hb.le]
    have hi := lt_of_le_of_ne hv (fun hv' => cannot (by rw [hU,heq];ring) hv')
    refine ⟨heq,hU,hi,?_⟩
    apply pos_of_mul_pos_right _ hb.le
    linarith only [hi,mul_le_mul_of_nonneg_left hy ha.le]

end Needed


section
variable {E : Type} [Fintype E]

lemma option_law (q : E → ℝ) (b : ℝ) (F G : (E → Fin 2) → ℝ) :
    let mass := fun {D : Type} [Fintype D] (q : D → ℝ) (f : (D → Fin 2) → ℝ) =>
      ∑ z : D → Fin 2, (∏ d, if z d = 0 then 1-q d else q d)*f z
    let ev := @mass E inferInstance
    let p : Option E → ℝ := fun d => d.elim b q
    mass p (fun x => if x none = 0 then F (fun d => x (some d)) else G (fun d => x (some d))) =
      (1-b)*ev q F+b*ev q G := by
  let _ : DecidableEq (Option E) := fun a b => Classical.propDecidable (a = b)
  let σ : (Fin 2 × (E → Fin 2)) ≃ (Option E → Fin 2) := {
    toFun := fun z d => d.elim z.1 z.2
    invFun := fun x => (x none, fun e => x (some e))
    left_inv := by rintro ⟨a,f⟩; rfl
    right_inv := by intro x; funext d; cases d <;> rfl }
  dsimp only
  rw [← Equiv.sum_comp σ,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [σ,Fintype.prod_option,mul_sum,mul_assoc]
  rfl

set_option maxHeartbeats 700000 in
/-- Keep the even team fixed. A new private bit selects between two
responses of the last player. The new bit is read just once, so all
input columns still have at most two readers. -/
lemma observer {k : ℕ} (hk : 1 ≤ k) (geom : H1) (q : E → ℝ)
    (W : Option (Fin k) → E → Prop) (h : Fin k → (E → Fin 2) → ℝ)
    (hq : ∀ d, q d ∈ Set.Icc 0 1)
    (hw : ∀ d, (univ.filter (fun i => W i d)).card ≤ 2)
    (hu : ∀ i z, h i z = 0 ∨ h i z = 1)
    (hl : ∀ i (z w : E → Fin 2), (∀ d, W (some i) d → z d = w d) → h i z = h i w)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    let mass := fun {D : Type} [Fintype D] (q : D → ℝ) (f : (D → Fin 2) → ℝ) =>
      ∑ z : D → Fin 2, (∏ d, if z d = 0 then 1-q d else q d)*f z
    let ev := @mass E inferInstance
    let n := k+1
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ A : (E → Fin 2) → Fin 2,
      (∀ (z w : E → Fin 2), (∀ d, W none d → z d = w d) → A z = A w) ∧
      P*Q ≤ t^2*Q*ev q (fun z => (A z).val * ∏ i, h i z) +
        (1-t)^2*P*ev q (fun z => (1-(A z).val : ℝ) * ∏ i, (1-h i z))) →
    ∃ U V r : ℝ, (∃ (s : Die n → ℝ) (u : Fin n → (Die n → Fin 2) → ℝ),
      (∀ d, s d ∈ Set.Icc 0 1) ∧
      (∀ i (z w : Die n → Fin 2), (∀ d : Die n, i ∈ d.val → z d = w d) → u i z = u i w) ∧
      (∀ i z, u i z = 0 ∨ u i z = 1) ∧ (∀ i, Monotone (u i)) ∧
      U = mass s (fun z => ∏ i, u i z) ∧
      V = mass s (fun z => ∏ i, (1-u i z))) ∧
      r ∈ Set.Icc 0 1 ∧ P ≤ U*r ∧ Q ≤ V*(1-r) := by
  intro mass ev n ht
  let J := {A : (E → Fin 2) → Fin 2 //
    ∀ (z w : E → Fin 2), (∀ d, W none d → z d = w d) → A z = A w}
  let U (a : J) := ev q (fun z => (a.val z).val * ∏ i, h i z)
  let V (a : J) := ev q (fun z => (1-(a.val z).val : ℝ) * ∏ i, (1-h i z))
  have weight (z : E → Fin 2) : 0 ≤ ∏ d, if z d = 0 then 1-q d else q d := by
    refine prod_nonneg fun d _ => ?_
    split
    · exact sub_nonneg.mpr (hq d).2
    · exact (hq d).1
  have hnn (a : J) : 0 ≤ U a ∧ 0 ≤ V a := by
    constructor
    · refine sum_nonneg fun z _ => mul_nonneg (weight z) (mul_nonneg (by positivity) ?_)
      exact prod_nonneg fun i _ => by rcases hu i z with hx|hx <;> simp [hx]
    · refine sum_nonneg fun z _ => mul_nonneg (weight z) (mul_nonneg ?_ ?_)
      · generalize a.val z = b
        fin_cases b <;> norm_num
      · exact prod_nonneg fun i _ => by rcases hu i z with hx|hx <;> simp [hx]
  obtain ⟨a,c,b,hb,r,hr,hH,hT⟩ := geom J U V P Q hP hQ hnn (by
    intro t ht'
    obtain ⟨A,hA,hv⟩ := ht t ht'
    exact ⟨⟨A,hA⟩,hv⟩)
  let p : Option E → ℝ := fun d => d.elim b q
  let X (x : Option E → Fin 2) : E → Fin 2 := fun d => x (some d)
  let w : Option (Fin k) → Option E → Prop := fun i d =>
    d.elim (i = none) (W i)
  let g (i : Option (Fin k)) (x : Option E → Fin 2) : ℝ :=
    i.elim (if x none = 0 then (a.val (X x)).val else (c.val (X x)).val)
      (fun j => h j (X x))
  have hp : p ∈ Set.Icc (0:Option E → ℝ) 1 := by
    constructor <;> rintro (_|d)
    · exact hb.1
    · exact (hq d).1
    · exact hb.2
    · exact (hq d).2
  have hrw (d : Option E) : (univ.filter (fun i => w i d)).card ≤ 2 := by
    cases d with
    | none =>
      have heq : univ.filter (fun i => w i none) = {none} := by
        ext i; rw [mem_filter,mem_singleton];exact and_iff_right (mem_univ _)
      rw [heq,card_singleton];decide
    | some j => exact hw j
  have hpure (i) (x) : g i x = 0 ∨ g i x = 1 := by
    cases i with
    | some j => exact hu j (X x)
    | none =>
      have hbit (u : Fin 2) : (u.val:ℝ) = 0 ∨ (u.val:ℝ) = 1 := by fin_cases u <;> simp
      simp only [g,Option.elim_none]
      split <;> apply hbit
  have hlocal (i) (x y : Option E → Fin 2) (hxy : ∀ d, w i d → x d = y d) :
      g i x = g i y := by
    have hy : ∀ d, W i d → X x d = X y d := fun d hd => hxy (some d) hd
    cases i with
    | some j => exact hl j _ _ hy
    | none =>
      simp only [g,Option.elim_none,hxy none rfl,a.property _ _ hy,c.property _ _ hy]
  obtain ⟨u,s,hu',hs,h1,h2⟩ := DiceGlobal.bundle_binary (V:=w) (W:=w) id
    (fun _ _ h => h) g hlocal hpure hp
  obtain ⟨C,D,hh,h3,h4⟩ := DiceReroute.realize (V:=w) hrw s hs (g:=u) hu'
    (n:=n) (by simp [n]) (by unfold n;omega)
  have hh' : mass p (fun x => ∏ i, g i x) = (1-b)*U a+b*U c := by
    refine Eq.trans ?_ (option_law q b (fun z => (a.val z).val * ∏ i, h i z)
      (fun z => (c.val z).val * ∏ i, h i z))
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [Fintype.prod_option (fun i => g i x)]
    simp only [g,Option.elim_none,Option.elim_some,X]
    by_cases hd : x none = 0 <;> simp [hd,p]
  have ht' : mass p (fun x => ∏ i, (1-g i x)) = (1-b)*V a+b*V c := by
    refine Eq.trans ?_ (option_law q b (fun z => (1-(a.val z).val : ℝ) * ∏ i, (1-h i z))
      (fun z => (1-(c.val z).val : ℝ) * ∏ i, (1-h i z)))
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [Fintype.prod_option (fun i => 1-g i x)]
    simp only [g,Option.elim_none,Option.elim_some,X]
    by_cases hd : x none = 0 <;> simp [hd,p]
  refine ⟨C,D,r,hh,hr,?_,?_⟩
  · exact hH.trans (mul_le_mul_of_nonneg_right (hh'.ge.trans (h1.trans h3)) hr.1)
  · exact hT.trans (mul_le_mul_of_nonneg_right (ht'.ge.trans (h2.trans h4)) (sub_nonneg.mpr hr.2))

end

set_option maxHeartbeats 1000000 in
/-- Pin the required face. The two endpoint votes are now ordinary
local functions that ignore e. Before using the weighted bound, try
every partition into n sets, voting by conjunction on each set. -/
lemma pinned (geom : H1) (test : H2) (m : ℕ) :
    let n := 2*m+3
    let E := Die (n+2)
    let X := E → Fin 2
    let mass := fun {D : Type} [Fintype D] (q : D → ℝ) (f : (D → Fin 2) → ℝ) =>
      ∑ z : D → Fin 2, (∏ d, if z d = 0 then 1-q d else q d)*f z
    let ev := @mass E inferInstance
    ∀ (p : E → ℝ) (e : E) (g : Fin (n+2) → X → ℝ) (x P Q A B : ℝ),
    (∀ d, p d ∈ Set.Icc 0 1) →
    (∀ i z, g i z = 0 ∨ g i z = 1) →
    (∀ i (z w : X), (∀ d : E, i ∈ d.val → d ≠ e → z d = w d) → g i z = g i w) →
    let M := ev p (fun z => ∏ i, g i z)
    let L := ev p (fun z => ∏ i, (1-g i z))
    let U := ev p (fun z => ∏ i, if i ∈ e.val then 1 else g i z)
    let S := ev p (fun z => ∏ i, if i ∈ e.val then 1 else 1-g i z)
    let a := B*P/(A*Q+B*P)
    a ∈ Set.Icc (48/100) (52/100) → x ∈ Set.Ioo 0 1 →
    0 < P → 0 < Q → 0 < A → 0 < B → 618272/1000000 ≤ 2^(n+2)*P*Q →
    P = x*A → S = Q+x*B → M = P+(1-x)*A → L = Q-(1-x)*B →
    B*U < B*P+A*Q → 0 < Q-(1-x)*B →
    (∀ (q : E → ℝ) (u : Fin (n+2) → X → ℝ), (∀ d, q d ∈ Set.Icc 0 1) →
      (∀ i z, u i z = 0 ∨ u i z = 1) →
      (∀ i (z w : X), (∀ d : E, i ∈ d.val → z d = w d) → u i z = u i w) →
      P ≤ ev q (fun z => ∏ i, u i z) → ev q (fun z => ∏ i, (1-u i z)) ≤ Q) →
    ∃ U V r : ℝ, (∃ (s : Die n → ℝ) (u : Fin n → (Die n → Fin 2) → ℝ),
      (∀ d, s d ∈ Set.Icc 0 1) ∧
      (∀ i (z w : Die n → Fin 2), (∀ d : Die n, i ∈ d.val → z d = w d) → u i z = u i w) ∧
      (∀ i z, u i z = 0 ∨ u i z = 1) ∧ (∀ i, Monotone (u i)) ∧
      U = mass s (fun z => ∏ i, u i z) ∧
      V = mass s (fun z => ∏ i, (1-u i z))) ∧
      r ∈ Set.Icc 0 1 ∧ P ≤ U*r ∧ Q ≤ V*(1-r) := by
  intro n E X mass ev p e g x P Q A B hp hg hl M L U S a ha hx hP hQ hA hB ht h hs hM hL hu hpos hopt
  have hn : 2 ≤ n := by unfold n; omega
  have hS : 0 < S := by rw [hs]; exact add_pos hQ (mul_pos hx.1 hB)
  have hden : A*Q+B*P = A*S := by rw [hs,h]; ring
  have hmul : a*S = x*B := by
    unfold a
    rw [hden,h]
    field_simp
  have hxa : a < x := by
    apply lt_of_mul_lt_mul_right _ hS.le
    rw [hmul]
    exact mul_lt_mul_of_pos_left (by linarith only [hs,hpos]) hx.1
  have hd : x*L = (x-a)*S := by rw [sub_mul,hmul,hs,hL]; ring
  have hP' : P = x*M := by rw [hM,h];ring
  have hQ' : Q = (1-a)*S := by rw [sub_mul,hmul,hs];ring
  have he : a*U < P := by
    unfold a
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < A*Q+B*P)).mpr
    linarith only [mul_lt_mul_of_pos_left hu hP]
  by_contra hbad
  have htest (π : Fin (n+2) → Fin n) (q₀ : E → ℝ) (hq₀ : ∀ d, q₀ d ∈ Set.Icc 0 1)
      (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hrH : P ≤ r*ev q₀ (fun z => ∏ i, g i z)) :
      (1-r)*ev q₀ (fun z => ∏ k, (1-∏ i ∈ univ.filter (fun j => π j = k), g i z)) < Q := by
    let W (k : Fin n) (d : E) := k ∈ d.val.image π
    let u (k : Fin n) (z : X) := ∏ i ∈ univ.filter (fun j => π j = k), g i z
    have hW (V : Fin n → E → Prop) (hh : ∀ k d, V k d → k ∈ d.val.image π)
        (d : E) : (univ.filter (fun k => V k d)).card ≤ 2 := by
      exact le_trans (card_le_card (t := d.val.image π) (fun _ hk => hh _ _ (mem_filter.mp hk).2))
        (card_image_le.trans d.property.le)
    have hl' (k) (z w : X) (h : ∀ d, W k d → z d = w d) : u k z = u k w :=
      prod_congr rfl fun i hi => hl i _ _ fun d hd _ =>
        h d (mem_image.mpr ⟨i,hd,(mem_filter.mp hi).2⟩)
    have hpure (k) (z) : u k z = 0 ∨ u k z = 1 := by
      by_cases hv : ∃ i, π i = k ∧ g i z = 0
      · obtain ⟨i,hi,hi'⟩ := hv
        exact Or.inl (prod_eq_zero (mem_filter.mpr ⟨mem_univ _,hi⟩) hi')
      · exact Or.inr (prod_eq_one (fun i hi => (hg i z).resolve_left
          fun hh => hv ⟨i,(mem_filter.mp hi).2,hh⟩))
    have hbox : q₀ ∈ Set.Icc (0:E → ℝ) 1 := ⟨fun d => (hq₀ d).1,fun d => (hq₀ d).2⟩
    obtain ⟨g',q,hg',hq,h1,h2⟩ := DiceGlobal.bundle_binary (V:=W) (W:=W) id
      (fun _ _ h => h) u hl' hpure hbox
    obtain ⟨C,D,hcd,h3,h4⟩ := DiceReroute.realize (V:=W) (hW W (fun _ _ h => h)) q hq (g:=g') hg' (Fintype.card_fin n) hn
    have hprod : (fun z => ∏ i, u i z) = (fun z => ∏ i, g i z) :=
      funext fun z => Finset.prod_fiberwise (s := univ) π (fun i => g i z)
    have hfirst : ev q₀ (fun z => ∏ i, u i z) ≤ C := h1.trans h3
    rw [hprod] at hfirst
    by_contra! hh
    apply hbad
    refine ⟨C,D,r,hcd,hr,?_,?_⟩
    · rw [mul_comm C]; exact hrH.trans (mul_le_mul_of_nonneg_left hfirst hr.1)
    · rw [mul_comm D]
      exact hh.trans (mul_le_mul_of_nonneg_left (h2.trans h4) (sub_nonneg.mpr hr.2))
  have ht' : 618272/1000000 ≤ 2^(n+2)*(x*M)*((1-a)*S) := by rw [← hP',← hQ']; exact ht
  obtain ⟨q,W,v,hq,hw,hu',hl',hsup⟩ := test m p e g x a hp hg hl ha ⟨hxa,hx.2⟩
    (hP' ▸ hP : 0 < x*M) (hQ' ▸ hQ : 0 < (1-a)*S)
    ht' hd (he.trans_eq hP') (by rw [← hP',← hQ'];exact hopt) (by rw [← hP',← hQ'];exact htest)
  apply hbad
  exact observer (k:=2*m+2) (by omega) geom q W v hq hw hu' hl' hP hQ
    (by rw [hP',hQ'];exact hsup)

set_option maxHeartbeats 2100000 in
theorem main : H1 → H2 → OMA.R_matching_pennies_pairwise_shared_dice_R1.H2 := by
  intro geom test m p g hm hc hH hT hz _ _ _ _ _ _ _ _ h
  obtain ⟨e,he,hneed⟩ := h
  let n := 2*m+3
  let E := Die (n+2)
  let X := E → Fin 2
  let mass := fun {D : Type} [Fintype D] (q : D → ℝ) (f : (D → Fin 2) → ℝ) =>
      ∑ z : D → Fin 2, (∏ d, if z d = 0 then 1-q d else q d)*f z
  let ev := @mass E inferInstance
  let F (x : X) := ∏ i, g i x
  let G (x : X) := ∏ i, (1-g i x)
  let P := ev p F
  let Q := ev p G
  let mov := fun {D : Type} (q : D → ℝ) (f : D) (d : D) => if d = f then q d+1 else q d
  let p' := mov p e
  let A := ev p' F - P
  let B := -(ev p' G - Q)
  have hp := hm.2.1.1.1
  have hb : ∀ d, p d ∈ Set.Icc (0:ℝ) 1 := fun d => ⟨hp.1 d,hp.2 d⟩
  have hP : 0 < P := hH
  have hQ : 0 < Q := hT
  have hA : 0 < A := (hm.2.1.2.1 e he).1
  have hB : 0 < B := neg_pos.mpr (hm.2.1.2.1 e he).2
  have hscore : 618272/1000000 ≤ 2^(n+2)*P*Q := by
    have hbound : 8*((278:ℝ)/1000)^2 ≤ 2^(n+2)*P*Q := hz.1
    exact le_trans (by norm_num) hbound
  have ha : B*P/(A*Q+B*P) ∈ Set.Icc (48/100:ℝ) (52/100) := by
    have ht : B*P/(A*Q-(ev p' G-Q)*P) ∈ Set.Icc (48/100:ℝ) (52/100) := hc e he
    unfold B at ht ⊢
    simpa only [neg_mul,sub_eq_add_neg] using ht
  have hn : 2 ≤ n := by unfold n;omega
  have hi : ∃ i, i ∈ e.val := card_pos.mp (by rw [e.property];decide)
  obtain ⟨hy,hx⟩ := DiceGlobal.MaximalPayoffs.outside
    (V:=fun i (d : E) => i ∈ d.val) (g:=g) (p:=p) hm (e:=e) he hi hP.le hQ.le
  obtain ⟨hu,hv⟩ := DiceGlobal.external_domination p g hp hm.1.2.1 e
  rw [DiceGlobal.line_head_slope] at hu
  rw [DiceGlobal.line_tail_slope] at hv
  obtain ⟨hlow,hhigh⟩ := DiceGlobal.line_other p g e
  have hh : P-p e*A ≤ 0 ∨ Q-(1-p e)*B ≤ 0 :=
    hneed.imp (fun h0 => hlow.symm.trans_le h0) (fun h1 => hhigh.symm.trans_le h1)
  by_contra bad
  have cases' := Needed.face_balance (P:=P) (Q:=Q) (a:=A) (b:=B) (p:=p e)
      hA hB hP hQ hu hv hx hy hh (by
        intro r hrr hr1 hr2
        obtain ⟨U,V,hUV,hX,hY⟩ := DiceGlobal.remove_two hn p g hp hm.1 e
        exact bad ⟨U,V,r,hUV,hrr,hr1.trans (mul_le_mul_of_nonneg_right hX hrr.1),
          hr2.trans (mul_le_mul_of_nonneg_right hY (sub_nonneg.mpr hrr.2))⟩)
  let Y (c : Fin 2) (x : X) : X := fun d => if d = e then c else x d
  have hpin (c : Fin 2) (x y : X) (hy : y e = c) (hxy : ∀ d, d ≠ e → x d = y d) :
      Y c x = y := by
    funext d
    by_cases hd : d = e
    · simp [Y,hd,hy]
    · simp [Y,hd,hxy d hd]
  have hout (c : Fin 2) (i) (hi : i ∉ e.val) (x y : X)
      (hxy : ∀ d, d ≠ e → x d = y d) : g i (Y c x) = g i y := by
    apply hm.1.1
    intro d hd
    have hne : d ≠ e := by rintro rfl; exact hi hd
    simp [Y,hne,hxy d hne]
  have hloc (c : Fin 2) (i) (x y : X) (hxy : ∀ d : E, i ∈ d.val → d ≠ e → x d = y d) :
      g i (Y c x) = g i (Y c y) := by
    apply hm.1.1
    intro d hd
    by_cases h : d = e
    · simp [Y,h]
    · simp [Y,h,hxy d hd h]
  let W (i : Fin (n+2)) (d : E) := i ∈ d.val
  let reset := fun (i : Fin (n+2)) (c : Fin 2) (y : X) (V : Fin (n+2) → E → Prop) =>
    if V i e ∧ y e = c then (c.val:ℝ) else g i y
  rcases cases' with ⟨hpe,hS,hU,hpos⟩ | ⟨hqe,hU,hS,hpos⟩

  · let v i z := g i (Y 1 z)
    apply bad
    refine pinned geom test m p e v (p e) P Q A B hb (fun i z => hm.1.2.1 i (Y 1 z))
      (hloc 1) ha he hP hQ hA hB hscore hpe ?_ ?_ ?_ ?_ hpos ?_
    · refine Eq.trans ?_ hS
      refine DiceGlobal.drop_input p e 0 _
        (fun y => ∏ i, (1-reset i 0 y W)) ?_
      intro x y hy hxy
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ e.val
      · simp [reset,W,hi,hy]
      · simp [reset,W,hi,v,hout 1 i hi x y hxy]
    · refine Eq.trans ?_ (DiceGlobal.line_head_slope p g e)
      refine DiceGlobal.drop_input p e 1 _ F ?_
      intro x y hy hxy
      simp only [F,v,hpin 1 x y hy hxy]
    · refine Eq.trans ?_ hhigh
      refine DiceGlobal.drop_input p e 1 _ G ?_
      intro x y hy hxy
      simp only [G,v,hpin 1 x y hy hxy]
    · refine lt_of_eq_of_lt (congrArg (fun z => B*z) ?_) hU
      refine DiceGlobal.drop_input p e 1 _
        (fun y => ∏ i, reset i 1 y W) ?_
      intro x y hy hxy
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ e.val
      · simp [reset,W,hi,hy]
      · simp [reset,W,hi,v,hout 1 i hi x y hxy]
    · intro q u hq hu hl h1
      have hbox : q ∈ Set.Icc (0:E → ℝ) 1 := ⟨fun d => (hq d).1,fun d => (hq d).2⟩
      obtain ⟨w,s,hw,hs,hX,hY⟩ := DiceGlobal.bundle_binary (V:=W) (W:=W) id
        (fun _ _ h => h) u hl hu hbox
      by_contra! h2
      exact (h2.trans_le hY).ne
        (hm.2.2 w s hw hs (h1.trans hX) (h2.le.trans hY)).2
  · let v i z := 1-g i (Y 0 z)
    have hvp (i z) : v i z = 0 ∨ v i z = 1 := by
      rcases hm.1.2.1 i (Y 0 z) with h|h <;> simp [v,h]
    have hvl (i) (z w : X) (h : ∀ d : E, i ∈ d.val → d ≠ e → z d = w d) :
        v i z = v i w := by unfold v; rw [hloc 0 i z w h]
    have hx' : 1-p e ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
    have hh' : 618272/1000000 ≤ 2^(n+2)*Q*P := by rw [mul_right_comm];exact hscore
    have ha' : A*Q/(B*P+A*Q) ∈ Set.Icc (48/100:ℝ) (52/100) := by
      have hsum : B*P/(A*Q+B*P) + A*Q/(B*P+A*Q) = 1 := by
        rw [add_comm (B*P),← add_div,add_comm (B*P),div_self (by positivity)]
      exact ⟨by linarith only [hsum,ha.2],by linarith only [hsum,ha.1]⟩
    have hv : ∃ U V r : ℝ, (∃ (s : Die n → ℝ) (u : Fin n → (Die n → Fin 2) → ℝ),
      (∀ d, s d ∈ Set.Icc 0 1) ∧
      (∀ i (z w : Die n → Fin 2), (∀ d : Die n, i ∈ d.val → z d = w d) → u i z = u i w) ∧
      (∀ i z, u i z = 0 ∨ u i z = 1) ∧ (∀ i, Monotone (u i)) ∧
      U = mass s (fun z => ∏ i, u i z) ∧
      V = mass s (fun z => ∏ i, (1-u i z))) ∧
        r ∈ Set.Icc 0 1 ∧ Q ≤ U*r ∧ P ≤ V*(1-r) := by
      refine pinned geom test m p e v (1-p e) Q P B A hb hvp hvl ha' hx' hQ hP hB hA hh'
        hqe ?_ ?_ ?_ ?_ (by rw [sub_sub_cancel];exact hpos) ?_
      · refine Eq.trans ?_ hU
        refine DiceGlobal.drop_input p e 1 _
          (fun y => ∏ i, reset i 1 y W) ?_
        intro x y hy hxy
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ e.val
        · simp [reset,W,hi,hy]
        · simp [reset,W,hi,v,hout 0 i hi x y hxy]
      · rw [sub_sub_cancel]
        refine Eq.trans ?_ (DiceGlobal.line_tail_slope p g e)
        refine DiceGlobal.drop_input p e 0 _ G ?_
        intro x y hy hxy
        simp only [G,v,hpin 0 x y hy hxy]
      · rw [sub_sub_cancel]
        refine Eq.trans ?_ hlow
        refine DiceGlobal.drop_input p e 0 _ F ?_
        intro x y hy hxy
        simp [F,v,hpin 0 x y hy hxy]
      · refine lt_of_eq_of_lt (congrArg (fun z => A*z) ?_) hS
        refine DiceGlobal.drop_input p e 0 _
          (fun y => ∏ i, (1-reset i 0 y W)) ?_
        intro x y hy hxy
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ e.val
        · simp [reset,W,hi,hy]
        · simp [reset,W,hi,v,hout 0 i hi x y hxy]
      · intro q u hq hu hl h1
        have hbox : q ∈ Set.Icc (0:E → ℝ) 1 := ⟨fun d => (hq d).1,fun d => (hq d).2⟩
        let u' i z := 1-u i z
        have hl' (i) (z w : X) (h : ∀ d : E, i ∈ d.val → z d = w d) :
            u' i z = u' i w := by unfold u'; rw [hl i z w h]
        have hu' (i z) : u' i z = 0 ∨ u' i z = 1 := by
          rcases hu i z with h|h <;> simp [u',h]
        obtain ⟨w,s,hw,hs,hX,hY⟩ := DiceGlobal.bundle_binary (V:=W) (W:=W) id
          (fun _ _ h => h) u' hl' hu' hbox
        have heq : ev q (fun z => ∏ i, u i z) = ev q (fun z => ∏ i, (1-u' i z)) := by simp [u']
        by_contra! h2
        exact (h2.trans_le hX).ne
          (hm.2.2 w s hw hs (h2.le.trans hX) ((h1.trans_eq heq).trans hY)).1
    obtain ⟨U,V,r,hh,hr,h1,h2⟩ := hv
    exact bad ⟨V,U,1-r,DiceFlip.legal_swap hh,⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩,
      h2,by rw [sub_sub_cancel];exact h1⟩

end OMA.R_matching_pennies_pairwise_shared_dice_R1_H2_R1
