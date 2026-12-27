import OMAReductions.R_oeis_a062730_R2_H1_R1

-- Credit: @kumagi
/- OEIS A062730, Colin Barker's conjecture, equal spacings.
   Compare @MonMothma1ABY's wider band in oeis-a062730.R1.H2.R1.H3.R1.
   Here the adjacent slopes on opposite sides of j satisfy a two-term
   recurrence whose determinant changes sign just once. This confines
   any return to the center sum to a short one-sided band. -/

namespace OMA.R_oeis_a062730_R2_H1_R1_H1_R2

lemma slope (r k : ℕ) (s : ℕ → ℤ)
    (hs : ∀ a, s a = (r.choose (a+1) : ℤ) - r.choose a) (hk : 2*(k+1) ≤ r) :
    0 < s k ∧ s k * ((k:ℤ)+1) = r.choose k * ((r:ℤ)-2*k-1) := by
  have h : (r.choose (k+1) : ℤ) * ((k:ℤ)+1) = r.choose k * ((r:ℤ)-k) := by
    rw [← Nat.cast_sub (show k ≤ r by omega)]
    exact_mod_cast Nat.choose_succ_right_eq r k
  have he : s k * ((k:ℤ)+1) = r.choose k * ((r:ℤ)-2*k-1) := by
    rw [hs]
    linear_combination h
  refine ⟨?_, he⟩
  have hp : 0 < (r.choose k : ℤ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ r)
  have hq : 0 < (r:ℤ)-2*k-1 := by omega
  exact pos_of_mul_pos_left (he.symm ▸ mul_pos hp hq) (by positivity : (0:ℤ) ≤ k+1)

lemma transfer (r k : ℕ) (s : ℕ → ℤ)
    (hs : ∀ a, s a = (r.choose (a+1) : ℤ) - r.choose a) (hk : 2*(k+2) ≤ r) :
    s (k+1) * (((k:ℤ)+2)*(r-2*(k:ℤ)-1)) =
      s k * (((r:ℤ)-k)*(r-2*(k:ℤ)-3)) := by
  have h := (slope r k s hs (by omega)).2
  have g := (slope r (k+1) s hs (by omega)).2
  push_cast at g
  have e := hs k
  linear_combination
    ((r:ℤ)-2*k-1)*g - ((r:ℤ)-2*k-3)*h - ((r:ℤ)-2*k-1)*((r:ℤ)-2*k-3)*e

lemma start (r j : ℕ) (s : ℕ → ℤ)
    (hs : ∀ a, s a = (r.choose (a+1) : ℤ) - r.choose a)
    (hj : 1 ≤ j) (hr : 2*(j+1) ≤ r) :
    ∃ P Q : ℤ, 0 < P ∧ 0 < Q ∧
      (s j - s (j-1))*P = (((r:ℤ)-2*j)^2-r-2)*Q := by
  have h := transfer r (j-1) s hs (by omega)
  rw [show j-1+1 = j by omega, Nat.cast_sub hj, Nat.cast_one] at h
  refine ⟨((j:ℤ)+1)*(r-2*(j:ℤ)+1), s (j-1), mul_pos (by positivity) (by omega),
    (slope r (j-1) s hs (by omega)).1, ?_⟩
  linear_combination h

set_option maxHeartbeats 800000 in
lemma propagate (r j t : ℕ) (s : ℕ → ℤ)
    (hs : ∀ a, s a = (r.choose (a+1) : ℤ) - r.choose a)
    (hj : t+2 ≤ j) (hr : 2*(j+t+2) ≤ r) :
    ∃ P Q W : ℤ, 0 < P ∧ 0 < Q ∧ 0 < W ∧
      (s (j+(t+1)) - s (j-(t+1)-1))*P =
        (s (j+t) - s (j-t-1))*Q + (((r:ℤ)-2*j)^2-r-2-4*((t:ℤ)+1)^2)*W := by
  let k := j+t
  let p := j-t-2
  let A := fun x : ℕ => ((r:ℤ)-x)*(r-2*(x:ℤ)-3)
  let B := fun x : ℕ => ((x:ℤ)+2)*(r-2*(x:ℤ)-1)
  have apos (x : ℕ) (hx : 2*(x+2) ≤ r) : 0 < A x := mul_pos (by omega) (by omega)
  have bk : 0 < B k := mul_pos (by positivity) (by unfold k; omega)
  have ap := apos p (by unfold p; omega)
  have ak := apos k (by unfold k; omega)
  have sp := (slope r (p+1) s hs (by unfold p; omega)).1
  have h : s (k+1)*B k = s k*A k := transfer r k s hs (by unfold k; omega)
  have g : s (p+1)*B p = s p*A p := transfer r p s hs (by unfold p; omega)
  have det : A k*A p-B k*B p = (((r:ℤ)-2*j)^2-r-2-4*((t:ℤ)+1)^2)*
      ((r:ℤ)-2*j)*(r+1 : ℤ) := by
    unfold A B k p
    rw [Nat.cast_sub (by omega : 2 ≤ j-t), Nat.cast_sub (by omega : t ≤ j)]
    push_cast
    ring
  refine ⟨B k*A p, A k*A p, ((r:ℤ)-2*j)*(r+1 : ℤ)*s (p+1), mul_pos bk ap,
    mul_pos ak ap, mul_pos (mul_pos (by omega) (by positivity)) sp, ?_⟩
  rw [show j+(t+1) = k+1 by unfold k; omega, show j-(t+1)-1 = p by unfold p; omega,
    show j-t-1 = p+1 by unfold p; omega]
  change (s (k+1)-s p)*(B k*A p) = (s k-s (p+1))*(A k*A p) + _
  linear_combination A p*h + B k*g + s (p+1)*det

/-- If the reflected sum returns to its starting value, it was strictly
above that value at every interior point. Its final increment is negative,
so the determinant has already turned negative by the penultimate point. -/
lemma crossing (E : ℕ → ℤ) (d : ℕ) (z : ℤ) (hd : 2 ≤ d)
    (hz : z ≠ 0) (he : E d = E 0)
    (first : ∃ P Q : ℤ, 0 < P ∧ 0 < Q ∧ (E 1-E 0)*P = z*Q)
    (step : ∀ t : ℕ, t+2 ≤ d → ∃ P Q W : ℤ, 0 < P ∧ 0 < Q ∧ 0 < W ∧
      (E (t+2)-E (t+1))*P = (E (t+1)-E t)*Q + (z-4*((t:ℤ)+1)^2)*W) :
    0 < z ∧ z < 4*((d:ℤ)-1)^2 ∧ ∀ t, 0 < t → t < d → E 0 < E t := by
  obtain ⟨P,Q,hp,hq,h⟩ := first
  have init : E 0 < E 1 ∧ 0 < z := by
    rcases lt_or_gt_of_ne hz with hn | hpz
    · have desc (t : ℕ) (ht : t+1 ≤ d) : E (t+1) < E t ∧ E (t+1) < E 0 := by
        induction t with
        | zero =>
          have hx := mul_neg_of_neg_of_pos hn hq
          rw [← h] at hx
          have hn1 := sub_neg.mp (neg_of_mul_neg_left hx hp.le)
          exact ⟨hn1, hn1⟩
        | succ t ih =>
          obtain ⟨ha,hb⟩ := ih (by omega)
          obtain ⟨a,b,c,pa,pb,pc,e⟩ := step t ht
          have hn' : z-4*((t:ℤ)+1)^2 < 0 := by nlinarith [sq_nonneg ((t:ℤ)+1)]
          have hx := add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ha) pb)
            (mul_neg_of_neg_of_pos hn' pc)
          rw [← e] at hx
          have hn1 := sub_neg.mp (neg_of_mul_neg_left hx pa.le)
          exact ⟨hn1, hn1.trans hb⟩
      have hx := (desc (d-1) (by omega)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hx
      omega
    · have hx := mul_pos hpz hq
      rw [← h] at hx
      exact ⟨sub_pos.mp (pos_of_mul_pos_left hx hp.le), hpz⟩
  have rise (t : ℕ) (ht : t+1 ≤ d) (htz : 4*(t:ℤ)^2 ≤ z) : E t < E (t+1) := by
    induction t with
    | zero => exact init.1
    | succ t ih =>
      push_cast at htz
      have ha := ih (by omega) (by nlinarith)
      obtain ⟨a,b,c,pa,pb,pc,e⟩ := step t ht
      have hx := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha) pb)
        (mul_nonneg (sub_nonneg.mpr htz) pc.le)
      rw [← e] at hx
      exact sub_pos.mp (pos_of_mul_pos_left hx pa.le)
  have fall (t : ℕ) (ht : t+2 ≤ d) (ha : E (t+1) ≤ E t) : E (t+2) < E (t+1) := by
    have hh : z < 4*(t:ℤ)^2 := lt_of_not_ge fun h' => (rise t (by omega) h').not_ge ha
    obtain ⟨a,b,c,pa,pb,pc,e⟩ := step t ht
    have hn : z-4*((t:ℤ)+1)^2 < 0 := by nlinarith
    have hx := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) pb.le)
      (mul_neg_of_neg_of_pos hn pc)
    rw [← e] at hx
    exact sub_neg.mp (neg_of_mul_neg_left hx pa.le)
  have down (t : ℕ) (ht : t+1 ≤ d) (ht0 : E (t+1) ≤ E 0) : E (t+1) < E t := by
    induction t with
    | zero => exact (init.1.not_ge ht0).elim
    | succ t ih =>
      by_cases hc : E 0 < E (t+1)
      · omega
      exact fall t ht (ih (by omega) (by omega)).le
  have inside (t : ℕ) (ht : 0 < t) (htd : t < d) : E 0 < E t := by
    by_contra! hn
    have tailneg (m : ℕ) (hm : t < m) (hm' : m ≤ d) : E m < E 0 := by
      induction m with
      | zero => omega
      | succ m ih =>
        have hle : E m ≤ E 0 := by
          rcases (show t ≤ m by omega).eq_or_lt with rfl | hl
          · exact hn
          · exact (ih hl (by omega)).le
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact (fall n hm' (down n (by omega) hle).le).trans_le hle
    exact (tailneg d htd le_rfl).ne he
  refine ⟨init.2, ?_, inside⟩
  by_contra! hh
  have hx := rise (d-1) (by omega) (by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; exact hh)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hx
  exact (inside (d-1) (by omega) (by omega)).not_ge (hx.trans_eq he).le

lemma band (r j d : ℕ) (hd : 2 ≤ d) (hj : d ≤ j) (hr : 2*(j+d) ≤ r)
    (ns : ¬ IsSquare (r+2)) (nt : ¬ IsSquare (r+4))
    (hap : 2*r.choose j = r.choose (j-d) + r.choose (j+d)) :
    let z := ((r:ℤ)-2*j)^2-r-2
    4 ≤ z ∧ z < 4*((d:ℤ)-1)^2 ∧
      ∀ t, 0 < t → t < d → 2*r.choose j < r.choose (j-t) + r.choose (j+t) := by
  intro z
  let s := fun k => (r.choose (k+1) : ℤ) - r.choose k
  let E := fun t => (r.choose (j-t) : ℤ) + r.choose (j+t)
  have e0 : E 0 = 2*(r.choose j : ℤ) := by simp [E, two_mul]
  have e : E d = E 0 := by
    rw [e0]
    unfold E
    exact_mod_cast hap.symm
  have ds (t : ℕ) (ht : t+1 ≤ d) : E (t+1)-E t = s (j+t)-s (j-t-1) := by
    unfold E s
    rw [← Nat.add_assoc, show j-(t+1) = j-t-1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ j-t)]
    ring
  have sq (m : ℕ) (hm : z = (m:ℤ)-2) : IsSquare (r+m) := by
    refine ⟨r-2*j, ?_⟩
    have heq : ((r+m:ℕ):ℤ) = ((r-2*j:ℕ):ℤ)*((r-2*j:ℕ):ℤ) := by
      rw [Nat.cast_sub (by omega : 2*j ≤ r)]
      push_cast
      unfold z at hm
      linarith
    exact_mod_cast heq
  have hz : z ≠ 0 := fun h => ns (sq 2 (by omega))
  have hz2 : z ≠ 2 := fun h => nt (sq 4 (by omega))
  have par : ∃ m : ℤ, z = 2*m := by
    obtain ⟨a,ha⟩ := Int.even_mul_succ_self (r:ℤ)
    refine ⟨a-r-2*r*j+2*(j:ℤ)^2-1, ?_⟩
    unfold z
    linear_combination ha
  obtain ⟨hp,hu,hc⟩ := crossing E d z hd hz e (by
    have h0 := ds 0 (by omega)
    simp only [Nat.add_zero, Nat.sub_zero, zero_add] at h0
    rw [h0]
    exact start r j s (fun _ => rfl) (by omega) (by omega)) (by
    intro t ht
    rw [ds (t+1) ht, ds t (by omega)]
    exact propagate r j t s (fun _ => rfl) (by omega) (by omega))
  obtain ⟨m,hm⟩ := par
  refine ⟨by omega, hu, ?_⟩
  intro t ht htd
  have h := hc t ht htd
  rw [e0] at h
  unfold E at h
  exact_mod_cast h

/- Candidate parametrization: u = r-2j and 2m = u²-r-2.
   For each spacing there are strictly fewer than 2(d-1)² candidate
   half-defects m, regardless of row size. For each fixed r and j at
   most one d can pass the strict interior test and the endpoint equation.
   We separate the two outer ranges from the transition region. -/

def H1 : Prop :=
  ∀ d m u : ℕ, 8 ≤ d → Even d → 2 ≤ m → m < 2*(d-1)^2 →
    3*m ≤ d^2-1 → 2*d ≤ u →
    let r := u^2-2-2*m
    let j := (r-u)/2
    d ≤ j → d*(u-d) < j+d →
    (∀ t, 0 < t → t < d → 2*r.choose j < r.choose (j-t) + r.choose (j+t)) →
    2*r.choose j = r.choose (j-d) + r.choose (j+d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ d m u : ℕ, 8 ≤ d → Even d → 2 ≤ m → m < 2*(d-1)^2 →
    d^2-1 < 3*m → 2*m < d^2 → 2*d ≤ u →
    let r := u^2-2-2*m
    let j := (r-u)/2
    d ≤ j → d*(u-d) < j+d →
    (∀ t, 0 < t → t < d → 2*r.choose j < r.choose (j-t) + r.choose (j+t)) →
    2*r.choose j = r.choose (j-d) + r.choose (j+d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H3 : Prop :=
  ∀ d m u : ℕ, 8 ≤ d → Even d → 2 ≤ m → m < 2*(d-1)^2 →
    d^2 ≤ 2*m → 2*d ≤ u →
    let r := u^2-2-2*m
    let j := (r-u)/2
    d ≤ j → d*(u-d) < j+d →
    (∀ t, 0 < t → t < d → 2*r.choose j < r.choose (j-t) + r.choose (j+t)) →
    2*r.choose j = r.choose (j-d) + r.choose (j+d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a062730_R2_H1_R1.H1 := by
  intro h1 h2 h3 r i d _ hd hev hr hg hap
  by_cases ns : IsSquare (r+2)
  · exact Or.inl ns
  by_cases nt : IsSquare (r+4)
  · exact Or.inr nt
  let j := i+d
  let u := r-2*j
  have hd8 : 8 ≤ d := by obtain ⟨a,ha⟩ := hev; omega
  have hj : d ≤ j := by unfold j; omega
  have hu : 2*d ≤ u := by unfold u j; omega
  have hi : 2*(j+d) ≤ r := by unfold j; omega
  have ha : 2*r.choose j = r.choose (j-d) + r.choose (j+d) := by
    rw [show j-d = i by unfold j; omega, show j+d = i+2*d by unfold j; omega]
    exact hap
  have hg' : d*(u-d) < j+d := by
    rw [show u-d = r-(i+d)-(i+2*d) by unfold u j; omega,
      show j+d = i+2*d by unfold j; omega]
    exact hg
  obtain ⟨lo,up,inside⟩ := band r j d (by omega) hj hi ns nt ha
  have uc : (u:ℤ) = (r:ℤ)-2*j := by unfold u; omega
  rw [← uc] at lo up
  have par : ∃ m : ℕ, u^2 = r+2+2*m := by
    obtain ⟨a,ha'⟩ := Int.even_mul_succ_self (u:ℤ)
    have e : (u:ℤ)^2-r-2 = 2*(a-u-j-1) := by linear_combination ha' + uc
    refine ⟨(a-u-j-1).toNat, ?_⟩
    have ep : 0 ≤ a-(u:ℤ)-j-1 := by omega
    have ee : (u:ℤ)^2 = r+2+2*((a-u-j-1).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg ep]
      omega
    exact_mod_cast ee
  obtain ⟨m,hm⟩ := par
  have em : (u:ℤ)^2 = r+2+2*(m:ℤ) := by exact_mod_cast hm
  have ml : 2 ≤ m := by omega
  have mu : m < 2*(d-1)^2 := by
    have hh : (m:ℤ) < 2*((d-1:ℕ):ℤ)^2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      omega
    exact_mod_cast hh
  have er : u^2-2-2*m = r := by omega
  have ej : (r-u)/2 = j := by omega
  by_cases h : 3*m ≤ d^2-1
  · have h' := h1 d m u hd8 hev ml mu h hu
    dsimp only at h'
    rw [er, ej] at h'
    exact h' hj hg' inside ha
  by_cases h' : 2*m < d^2
  · have h'' := h2 d m u hd8 hev ml mu (by omega) h' hu
    dsimp only at h''
    rw [er, ej] at h''
    exact h'' hj hg' inside ha
  have h'' := h3 d m u hd8 hev ml mu (by omega) hu
  dsimp only at h''
  rw [er, ej] at h''
  exact h'' hj hg' inside ha

end OMA.R_oeis_a062730_R2_H1_R1_H1_R2
