import OMAStatements.S_oeis_a327977

-- Credit: @micmor624
-- Use the two inverse steps of OEIS A192189, allowing exceptional prime centres.
-- Every productive centre above the cutoff has two usable successors even after the exceptional ones are removed.
-- Under H1 and H2 there is one distinct path for each infinite binary word.

namespace OMA.R_oeis_a327977_R2

open OMA.S_oeis_a327977 Finset

/-- A finite seed. The prime outputs may be taken as 286673039, 583831439, 670961339. -/
def H1 : Prop :=
  Nat.Prime 114479 ∧ ∃ S : Finset ℕ, 3 ≤ S.card ∧ ∀ q ∈ S, 2*114479 < q ∧ q ≤ 114479^2 ∧ q.Prime ∧
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v = 2*114479 ∧ u*v = q+2

/-- Only a sparse set of prime centres may have few distinct prime outputs. -/
def H2 : Prop :=
  ∀ x : ℕ, 114479 ≤ x → ∀ B : Finset ℕ,
    (∀ p ∈ B, x < p ∧ p ≤ x^2 ∧ p.Prime ∧
      ¬ ∃ S : Finset ℕ, 2 + Nat.log2 p / 16 ≤ S.card ∧
        ∀ q ∈ S, 2*p < q ∧ q ≤ p^2 ∧ q.Prime ∧
          ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v = 2*p ∧ u*v = q+2) →
    B.card ≤ Nat.log2 x / 16

theorem dmul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    arithmeticDerivative (p*q) = p+q := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  by_cases he : p = q
  · subst q
    simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization_self,
      Nat.mul_div_cancel_left _ hp.pos, two_mul]
  · rw [singleton_union, sum_pair he]
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization,
      he, Ne.symm he, Nat.mul_div_cancel_left _ hp.pos,
      Nat.mul_div_cancel _ hq.pos, add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem branching (h1 : H1) (h2 : H2) :
    ∃ F : (ℕ → Bool) → InfinitePath, Function.Injective F := by
  classical
  let G : ℕ → Prop := fun p =>
    ∃ S : Finset ℕ, 2 + Nat.log2 p / 16 ≤ S.card ∧
      ∀ q ∈ S, 2*p < q ∧ q ≤ p^2 ∧ q.Prime ∧
        ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v = 2*p ∧ u*v = q+2
  let V := {p : ℕ // 114479 ≤ p ∧ p.Prime ∧ G p}
  have gs : G 114479 := by
    obtain ⟨S, hs, hv⟩ := h1.2
    exact ⟨S, le_trans (by decide : 2 + Nat.log2 114479 / 16 ≤ 3) hs, hv⟩
  let s : V := ⟨114479, le_rfl, h1.1, gs⟩
  have next (p : V) : ∃ f : Bool → V, Function.Injective f ∧
      ∀ b, 2*p.val < (f b).val ∧ arithmeticDerivative ((f b).val + 2) = 2 * p.val := by
    obtain ⟨S, hs, hv⟩ := p.property.2.2
    have hb : (S.filter fun q => ¬ G q).card ≤ Nat.log2 p.val / 16 := by
      apply h2 _ p.property.1
      intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      obtain ⟨ha,hb,hc,_⟩ := hv q hq
      exact ⟨by omega,hb,hc,hn⟩
    have hm : 1 < (S.filter G).card := by
      have h := card_filter_add_card_filter_not (s := S) G
      omega
    obtain ⟨q,hq,r,hr,hn⟩ := one_lt_card.mp hm
    have mk (z : ℕ) (hz : z ∈ S.filter G) : ∃ w : V, w.val = z ∧
        2*p.val < w.val ∧ arithmeticDerivative (w.val+2) = 2*p.val := by
      obtain ⟨hz,hg⟩ := mem_filter.mp hz
      obtain ⟨hl,_,hpr,u,v,hu,hv,ha,he⟩ := hv z hz
      refine ⟨⟨z, p.property.1.trans (by omega),hpr,hg⟩,rfl,hl,?_⟩
      change arithmeticDerivative (z+2) = _
      rw [← he, dmul hu hv, ha]
    obtain ⟨a,ha,hqa⟩ := mk q hq
    obtain ⟨b,hb,hrb⟩ := mk r hr
    refine ⟨fun i => if i then a else b, ?_, ?_⟩
    · have ne : a ≠ b := by
        intro e
        apply hn
        rw [← ha, ← hb, e]
      intro i j
      cases i <;> cases j <;> simp [ne, Ne.symm ne]
    · intro i
      cases i
      · exact hrb
      · exact hqa
  choose f hf using next
  let v (w : ℕ → Bool) : ℕ → V := Nat.rec s (fun i z => f z (w i))
  let P (w : ℕ → Bool) (n : ℕ) :=
    match n with
    | 0 => 5
    | 1 => 19
    | 2 => 359
    | k+3 => (v w k).val
  have props (w : ℕ → Bool) (i : ℕ) : (P w i).Prime ∧ 5 ≤ P w i ∧
      2*P w i < P w (i+1) ∧ arithmeticDerivative (P w (i+1)+2) = 2*P w i := by
    match i with
    | 0 =>
      refine ⟨(by decide : Nat.Prime 5), (by decide : 5 ≤ 5), (by decide : 2*5 < 19), ?_⟩
      exact dmul (p:=3) (q:=7) (by decide) (by decide)
    | 1 =>
      refine ⟨(by decide : Nat.Prime 19), (by decide : 5 ≤ 19), (by decide : 2*19 < 359), ?_⟩
      exact dmul (p:=19) (q:=19) (by decide) (by decide)
    | 2 =>
      refine ⟨(by decide : Nat.Prime 359), (by decide : 5 ≤ 359), (by decide : 2*359 < 114479), ?_⟩
      exact dmul (p:=239) (q:=479) (by decide) (by decide)
    | k+3 =>
      exact ⟨(v w k).property.2.1, le_trans (by decide) (v w k).property.1,
        (hf (v w k)).2 (w k)⟩
  let g (w : ℕ → Bool) (n : ℕ) :=
    if n = 0 then 7 else if n % 2 = 1 then 2 * P w (n/2) else P w (n/2) + 2
  have odd (w : ℕ → Bool) (i : ℕ) : g w (2*i+1) = 2*P w i := by
    simp only [g, show 2*i+1 ≠ 0 by omega, if_false, show (2*i+1)%2 = 1 by omega,
      if_true]
    rw [show (2*i+1)/2 = i by omega]
  have even (w : ℕ → Bool) (i : ℕ) : g w (2*i+2) = P w (i+1)+2 := by
    simp only [g, show 2*i+2 ≠ 0 by omega, if_false, show (2*i+2)%2 ≠ 1 by omega]
    rw [show (2*i+2)/2 = i+1 by omega]
  have steps (w : ℕ → Bool) (n : ℕ) : g w n < g w (n+1) ∧
      arithmeticDerivative (g w (n+1)) = g w n := by
    by_cases hz : n = 0
    · subst n
      exact ⟨(by decide : 7 < 10), dmul (p:=2) (q:=5) (by decide) (by decide)⟩
    rcases (show ∃ i, n = 2*i ∨ n = 2*i+1 from ⟨n/2, by omega⟩) with ⟨i, hi|hi⟩
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      rw [hi, odd,
        show 2*(j+1) = 2*j+2 by omega, even]
      obtain ⟨h,h',_⟩ := props w (j+1)
      exact ⟨by omega, (dmul (p:=2) (by decide) h).trans (Nat.add_comm _ _)⟩
    · rw [hi, odd, show 2*i+1+1 = 2*i+2 by rfl, even]
      obtain ⟨_,_,h,h'⟩ := props w i
      exact ⟨by omega,h'⟩
  let F (w : ℕ → Bool) : InfinitePath :=
    ⟨g w, rfl, (strictMono_nat_of_lt_succ (fun i => (steps w i).1)).injective,
      fun i => (steps w i).2⟩
  refine ⟨F, ?_⟩
  intro w w' he
  have eq (i : ℕ) : v w i = v w' i := by
    have h : g w (2*(i+3)+1) = g w' (2*(i+3)+1) :=
      congrArg (fun z : InfinitePath => z.val (2*(i+3)+1)) he
    rw [odd, odd] at h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
  funext i
  have ht : f (v w i) (w i) = f (v w' i) (w' i) := eq (i+1)
  rw [eq i] at ht
  exact (hf _).1 ht

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327977.main := by
  intro h1 h2
  obtain ⟨F,_⟩ := branching h1 h2
  exact lt_of_le_of_ne zero_le (Ne.symm (Cardinal.mk_ne_zero_iff.mpr ⟨F (fun _ => false)⟩))

end OMA.R_oeis_a327977_R2
