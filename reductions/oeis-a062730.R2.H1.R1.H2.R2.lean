import OMAReductions.R_oeis_a062730_R2_H1_R1

-- Credit: @kumagi
/- OEIS A062730, Colin Barker's conjecture, equal spacings.
   Compare @MonMothma1ABY's wider band in oeis-a062730.R1.H2.R1.H3.R1.
   Here the adjacent slopes on opposite sides of j satisfy a two-term
   recurrence whose determinant changes sign just once. This confines
   any return to the center sum to a short one-sided band. -/

namespace OMA.R_oeis_a062730_R2_H1_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381104
-- Credit: @kumagi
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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a062730.R2.H1.R1.H2.R1.H1.lean
-- Credit: @meat-daemon-404
-- The small row check with binom made local.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem checkSmall :
    let binom := fun r k : ℕ => r.factorial / (k.factorial * (r-k).factorial)
    ∀ d ∈ [7, 9, 11], ∀ t ∈ List.range 15, ∀ i ∈ List.range 151,
      d * (d+t) < i+2*d → 2*(i+2*d)+t ≤ 300 →
      let r := 2*(i+2*d)+t
      2 * binom r (i+d) ≠ binom r i + binom r (i+2*d) := by
  decide +kernel

theorem exclude (r i d : ℕ) (hr : r ≤ 300) (hd : 7 ≤ d) (ho : Odd d)
    (hc : 2*(i+2*d) ≤ r) (hb : d*(r-(i+d)-(i+2*d)) < i+2*d) :
    2 * r.choose (i+d) ≠ r.choose i + r.choose (i+2*d) := by
  let t := r - 2*(i+2*d)
  have er : 2*(i+2*d)+t = r := by omega
  have eg : r-(i+d)-(i+2*d) = d+t := by omega
  rw [eg] at hb
  have hmax : d ≤ 12 := by
    by_contra h
    have := Nat.mul_le_mul (show 13 ≤ d by omega) (show 13 ≤ d+t by omega)
    omega
  have ht : t < 15 := by
    have := Nat.mul_le_mul_right (d+t) hd
    omega
  have hlist : d ∈ [7,9,11] := by
    obtain ⟨u, hu⟩ := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := checkSmall d hlist t (List.mem_range.mpr ht) i (List.mem_range.mpr (by omega))
    hb (by omega)
  dsimp only at h
  rw [er] at h
  rw [Nat.choose_eq_factorial_div_factorial (show i+d ≤ r by omega),
    Nat.choose_eq_factorial_div_factorial (show i ≤ r by omega),
    Nat.choose_eq_factorial_div_factorial (show i+2*d ≤ r by omega)]
  exact h


/- Compare the common-denominator observation for unequal gaps in
   @yuka30240's oeis-a062730.R3. Here we use four binomials of the
   same order d, and extract a primitive progression q-k, q, q+k. -/

lemma clear (r j d : ℕ) (hj : d ≤ j) (hr : 2*(j+d) ≤ r)
    (hap : 2*r.choose j = r.choose (j-d) + r.choose (j+d)) :
    2*(j+d).choose d*(r-j+d).choose d =
      j.choose d*(j+d).choose d + (r-j+d).choose d*(r-j).choose d := by
  have hl := Nat.choose_mul (n:=r) (k:=j) (s:=j-d) (by omega)
  rw [Nat.choose_symm hj, show r-(j-d) = r-j+d by omega, show j-(j-d) = d by omega] at hl
  have hu := Nat.choose_mul (n:=r) (k:=j+d) (s:=j) (by omega)
  rw [show j+d-j = d by omega, show (j+d).choose j = (j+d).choose d by simpa using Nat.choose_symm (show d ≤ j+d by omega)] at hu
  apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (by omega : j ≤ r))
  linear_combination (j+d).choose d * (r-j+d).choose d * hap -
    (j+d).choose d * hl + (r-j+d).choose d * hu

lemma primitive (A B C D : ℕ) (ha : 0 < A) (hb : 0 < B) (hac : A < C)
    (he : 2*B*C = A*B+C*D) :
    ∃ q k x y : ℕ, 0 < k ∧ k < q ∧ Nat.Coprime k q ∧ 0 < x ∧ 0 < y ∧
      A = (q-k)*x ∧ C = q*x ∧ B = q*y ∧ D = (q+k)*y := by
  obtain ⟨a,q,hc,ea,ec⟩ := Nat.exists_coprime A C
  let x := A.gcd C
  have hx : 0 < x := Nat.gcd_pos_of_pos_left C ha
  have pa : 0 < a := Nat.pos_of_mul_pos_right (ea ▸ ha : 0 < a*x)
  have aq : a < q := by
    have : a*x < q*x := lt_of_eq_of_lt ea.symm (hac.trans_eq ec)
    exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
  have pq := pa.trans aq
  have hh : 2*B*q = a*B+q*D := by
    apply Nat.eq_of_mul_eq_mul_right hx
    calc
      _ = 2*B*C := by rw [ec]; unfold x; ring
      _ = _ := he
      _ = _ := by change A = a*x at ea; change C = q*x at ec; rw [ea,ec]; ring
  have dvd : q ∣ a*B := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right q D)).mpr
    rw [← hh]
    exact dvd_mul_left q _
  obtain ⟨y,byq⟩ := hc.symm.dvd_of_dvd_mul_left dvd
  have py : 0 < y := Nat.pos_of_mul_pos_left (byq ▸ hb : 0 < q*y)
  have hd : 2*q*y = a*y+D := by
    apply Nat.eq_of_mul_eq_mul_left pq
    rw [byq] at hh
    linear_combination hh
  have hk : Nat.Coprime (q-a) q := by
    have hp : Nat.Coprime (q-a) a := (Nat.coprime_sub_self_left aq.le).mpr hc.symm
    have hp' : Nat.Coprime (q-a) (a+(q-a)) := Nat.coprime_add_self_right.mpr hp
    rwa [show a+(q-a) = q by omega] at hp'
  refine ⟨q,q-a,x,y,by omega,by omega,hk,hx,py,?_,ec,byq,?_⟩
  · rw [show q-(q-a) = a by omega]; exact ea
  · have hs : (q+(q-a))*y + a*y = 2*q*y := by
      rw [← Nat.add_mul, show q+(q-a)+a = 2*q by omega]
    omega

lemma strict (j n d : ℕ) (hd : 0 < d) (hj : d ≤ j) (hn : j < n) :
    j.choose d < n.choose d := by
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose d (show j+1 ≤ n by omega))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.choose_succ_succ]
  exact lt_add_of_pos_left _ (Nat.choose_pos (by omega))

/- The four short binomial coefficients are evaluated at the two
   centers j and y=r-j and at their translates by d. Only order d is
   needed. Split according to whether the primitive denominator is even.
   In that case both numerators are odd. -/

def H1 : Prop :=
  ∀ j y d q k x w : ℕ, 300 < j+y → 7 ≤ d → Odd d → d ≤ j → j+2*d ≤ y →
    d*(y-(j+d)) < j+d →
    let z := ((y:ℤ)-j)^2-(j+y:ℤ)-2
    4 ≤ z → z < 4*((d:ℤ)-1)^2 →
    0 < k → k < q → Nat.Coprime k q → Even q → Odd k → 0 < x → 0 < w →
    j.choose d = (q-k)*x → (y+d).choose d = q*x →
    (j+d).choose d = q*w → y.choose d = (q+k)*w →
    IsSquare (j+y+2) ∨ IsSquare (j+y+4)

def H2 : Prop :=
  ∀ j y d q k x w : ℕ, 300 < j+y → 7 ≤ d → Odd d → d ≤ j → j+2*d ≤ y →
    d*(y-(j+d)) < j+d →
    let z := ((y:ℤ)-j)^2-(j+y:ℤ)-2
    4 ≤ z → z < 4*((d:ℤ)-1)^2 →
    0 < k → k < q → Nat.Coprime k q → Odd q → 0 < x → 0 < w →
    j.choose d = (q-k)*x → (y+d).choose d = q*x →
    (j+d).choose d = q*w → y.choose d = (q+k)*w →
    IsSquare (j+y+2) ∨ IsSquare (j+y+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2_H1_R1.H2 := by
  intro h1 h2 r i d _ hd ho hr hg hap
  by_cases hsmall : r ≤ 300
  · exact (exclude r i d hsmall hd ho hr hg hap).elim
  by_cases ns : IsSquare (r+2)
  · exact Or.inl ns
  by_cases nt : IsSquare (r+4)
  · exact Or.inr nt
  let j := i+d
  let y := r-j
  have hj : d ≤ j := by unfold j; omega
  have hi : 2*(j+d) ≤ r := by unfold j; omega
  have hy : j+2*d ≤ y := by unfold y; omega
  have er : j+y = r := by unfold y; omega
  have ha : 2*r.choose j = r.choose (j-d) + r.choose (j+d) := by
    rw [show j-d = i by unfold j; omega, show j+d = i+2*d by unfold j; omega]
    exact hap
  have hg' : d*(y-(j+d)) < j+d := by
    rw [show j+d = i+2*d by unfold j; omega]
    exact hg
  obtain ⟨lo,up,_⟩ := band r j d (by omega) hj hi ns nt ha
  rw [show (r:ℤ)-2*j = (y:ℤ)-j by omega, show (r:ℤ) = (j:ℤ)+y by omega] at lo up
  have hab := clear r j d hj hi ha
  obtain ⟨q,k,x,w,hk,hkq,hc,hx,hw,a,b,c,e⟩ :=
    primitive (j.choose d) ((j+d).choose d) ((y+d).choose d) (y.choose d)
      (Nat.choose_pos hj) (Nat.choose_pos (by omega)) (strict j (y+d) d (by omega) hj (by omega)) hab
  rw [← er]
  rcases Nat.even_or_odd q with hq | hq
  · have hko : Odd k := by
      apply Nat.Coprime.odd_of_left
      exact hc.symm.coprime_dvd_left (even_iff_two_dvd.mp hq)
    exact h1 j y d q k x w (by omega) hd ho hj hy hg' lo up hk hkq hc hq hko hx hw a b c e
  · exact h2 j y d q k x w (by omega) hd ho hj hy hg' lo up hk hkq hc hq hx hw a b c e

end OMA.R_oeis_a062730_R2_H1_R1_H2_R2
