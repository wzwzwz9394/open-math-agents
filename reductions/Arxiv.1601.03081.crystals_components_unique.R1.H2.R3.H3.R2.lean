import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3

/-!
# Polynomial gaps in crystal rows

The product in row i has degree 2i+3 in the parameter. For each pair
below a rational polynomial approximates the inverse of the lower row
at the higher value. We place the higher value strictly between adjacent
points of a grid containing every integer parameter. After translating
the input, both gaps are polynomials with positive coefficients.
The finite prefixes use certified brackets between consecutive integers.

There is also a uniform restriction for every pair of degrees in ratio
three. Taking every third term of the component recurrence replaces
the parameter r by P = r*(r+3)^2. At P the lower-index product is
strictly too small. For every parameter greater than P its growth
overtakes the higher-index product, with the explicit index bound below.
These inequalities require no coprimality assumption or product cutoff.

Source: Abrate, Barbero, Cerruti and Murru, The biharmonic mean,
https://arxiv.org/abs/1601.03081, Theorem 5. The recurrence and its
monotonicity are from the parent reduction by @bigdegenenergy.
-/
namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R2

def H1 : Prop :=
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  ∀ r s i j : ℕ, ((i = 3 ∧ j = 0) ∨ (i = 6 ∧ j = 1) ∨ (i = 9 ∧ j = 2) ∨ (i = 12 ∧ j = 3) ∨ (i = 6 ∧ j = 0)) → value r i ≠ value s j

def H2 : Prop :=
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  ∀ r s i j : ℕ, r < s → j < i → 1000000 < value r i →
    (¬ ∃ D m l : ℕ, 0 < D ∧ r+4 = D*m^2 ∧ s+4 = D*l^2) →
    ¬ ((i = 3 ∧ j = 0) ∨ (i = 6 ∧ j = 1) ∨ (i = 9 ∧ j = 2) ∨ (i = 12 ∧ j = 3) ∨ (i = 6 ∧ j = 0)) →
    (i = 3*j+3 → r*(r+3)^2 < s ∧ j*(r+1) ≤ 10*(r*(r+3)^2+2)+(r+1)) →
    value r i = value s j → Nat.Coprime (small r i) (small s j)

/-- A discrete comparison principle for forced second-order recurrences. -/
lemma compare_rows (A B : ℕ → ℕ) (p u v : ℕ)
    (ha : ∀ k, A (k+2) + A k = (p+2)*A (k+1)+u)
    (hb : ∀ k, B (k+2) + B k = (p+2)*B (k+1)+v)
    (base : B 0 < A 0)
    (slope : B 1 + A 0 ≤ A 1 + B 0)
    (force : p*B 0 + v ≤ p*A 0 + u) (k : ℕ) : B k < A k := by
  have aux (j : ℕ) : B j + A 0 ≤ A j + B 0 ∧
      B (j+1) + A j ≤ A (j+1) + B j := by
    induction j with
    | zero => exact ⟨by omega, slope⟩
    | succ j ih =>
      have first : B (j+1) + A 0 ≤ A (j+1) + B 0 := by omega
      have step := Nat.mul_le_mul_left p first
      refine ⟨first, ?_⟩
      change B (j+2) + A (j+1) ≤ A (j+2) + B (j+1)
      linarith only [ha j, hb j, ih.2, step, force]
  have := aux k
  omega

lemma third_step (r : ℕ) (a : ℕ → ℕ)
    (recA : ∀ k, a (k+2) + a k = (r+2)*a (k+1)+(r+4)) (k : ℕ) :
    a (k+6) + a k = (r*(r+3)^2+2)*a (k+3)+(r+4)*(r+3)^2 := by
  have h0 := recA k
  have h1 := recA (k+1)
  have h2 := recA (k+2)
  have h3 := recA (k+3)
  have h4 := recA (k+4)
  linear_combination h0 + (r+2)*h1 + (r^2+4*r+3)*h2 + (r+2)*h3 + h4

lemma takeoff (X Z : ℕ → ℕ) (p : ℕ)
    (hx : ∀ k, X (k+1) ≤ p*X k)
    (hz : ∀ k, 2*p*Z k+Z k ≤ 2*Z (k+1))
    (c : ℕ) (init : X 0 ≤ c*Z 0) (j : ℕ) :
    (2*p+j)*X j ≤ 2*p*c*Z j := by
  have aux (k : ℕ) : (2*p+k)*X k ≤ 2*p*c*Z k := by
    induction k with
    | zero => simpa [mul_assoc] using Nat.mul_le_mul_left (2*p) init
    | succ k ih =>
      have h₁ := Nat.mul_le_mul_left (2*p+(k+1)) (hx k)
      have h₂ := Nat.mul_le_mul_left (2*p+1) ih
      have h₃ := Nat.mul_le_mul_left (2*p*c) (hz k)
      have h₄ : 0 ≤ k * X k := Nat.zero_le _
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      linarith only [h₁,h₂,h₃,h₄]
  exact aux j

set_option maxHeartbeats 2000000 in
theorem triple_aux (a : ℕ → ℕ → ℕ)
    (a0 : ∀ r, a r 0 = 2*r+7) (a1 : ∀ r, a r 1 = 2*r^2+12*r+17)
    (pos : ∀ t k, 0 < a t k) (mono : ∀ t, StrictMono (a t))
    (recurrence : ∀ t k, a t (k+2) + a t k = (t+2)*a t (k+1)+(t+4)) :
  let V := fun r i => a r i * a r (i+1)
  ∀ r s j : ℕ, V s j ≤ V (r*(r+3)^2) j ∨ r*(r+3)^2 < s →
    V r (3*j+3) = V s j → r*(r+3)^2 < s ∧ j*(r+1) ≤ 10*(r*(r+3)^2+2)+(r+1) := by
  intro V r s j leq eq
  let P := r*(r+3)^2
  let U := (r+4)*(r+3)^2
  have jump (k : ℕ) : a r (k+6) + a r k = (P+2)*a r (k+3)+U :=
    third_step r _ (recurrence r) k
  have link (k l : ℕ) :
      a r (3*(k+2)+l) + a r (3*k+l) = (P+2)*a r (3*(k+1)+l)+U := by
    rw [show 3*(k+2)+l = 3*k+l+6 by omega,show 3*(k+1)+l = 3*k+l+3 by omega]
    exact jump _
  have a2 (t : ℕ) : a t 2 = 2*t^3 + 16*t^2 + 40*t + 31 := by
    have h : a t 2 + a t 0 = (t+2)*a t 1+(t+4) := recurrence t 0
    rw [a0,a1] at h
    linarith only [h]
  have a3 (t : ℕ) : a t 3 = 2*t^4 + 20*t^3 + 70*t^2 + 100*t + 49 := by
    have h : a t 3 + a t 1 = (t+2)*a t 2+(t+4) := recurrence t 1
    rw [a1,a2] at h
    linarith only [h]
  have a4 (t : ℕ) : a t 4 = 2*t^5 + 24*t^4 + 108*t^3 + 224*t^2 + 210*t + 71 := by
    have h : a t 4 + a t 2 = (t+2)*a t 3+(t+4) := recurrence t 2
    rw [a2,a3] at h
    linarith only [h]
  have a5 (t : ℕ) : a t 5 = 2*t^6+28*t^5+154*t^4+420*t^3+588*t^2+392*t+97 := by
    have h : a t 5 + a t 3 = (t+2)*a t 4+(t+4) := recurrence t 3
    rw [a3,a4] at h
    linarith only [h]
  have a6 (t : ℕ) : a t 6 = 2*t^7 + 32*t^6 + 208*t^5 + 704*t^4 + 1320*t^3 + 1344*t^2 + 672*t + 127 := by
    have h : a t 6 + a t 4 = (t+2)*a t 5+(t+4) := recurrence t 4
    rw [a4,a5] at h
    linarith only [h]
  have a7 (t : ℕ) : a t 7 = 2*t^8 + 36*t^7 + 270*t^6 + 1092*t^5 + 2574*t^4 + 3564*t^3 + 2772*t^2 + 1080*t + 161 := by
    have h : a t 7 + a t 5 = (t+2)*a t 6+(t+4) := recurrence t 5
    rw [a5,a6] at h
    linarith only [h]
  have smaller : P < s := by
    by_contra! h
    have first : (r+3)*a P j < a r (3*j+3) := by
      apply compare_rows (fun k => a r (3*k+3)) (fun k => (r+3)*a P k) P U ((r+3)*(P+4))
      · exact fun k => link k 3
      · intro k
        linear_combination (r+3)*recurrence P k
      · change (r+3)*a P 0 < a r 3
        rw [a0,a3]; unfold P
        ring_nf; omega
      · change (r+3)*a P 1 + a r 3 ≤ a r 6 + (r+3)*a P 0
        rw [a0,a1,a3,a6]; unfold P
        ring_nf; omega
      · change P*((r+3)*a P 0) + (r+3)*(P+4) ≤ P*a r 3+U
        rw [a0,a3]; unfold U P
        ring_nf; omega
    have second : a P (j+1) < (r+3)*a r (3*j+4) := by
      apply compare_rows (fun k => (r+3)*a r (3*k+4)) (fun k => a P (k+1)) P ((r+3)*U) (P+4)
      · intro k
        linear_combination (r+3)*link k 4
      · intro k
        exact recurrence P (k+1)
      · change a P 1 < (r+3)*a r 4
        rw [a1,a4]; unfold P
        ring_nf; omega
      · change a P 2 + (r+3)*a r 4 ≤ (r+3)*a r 7 + a P 1
        rw [a1,a2,a4,a7]; unfold P
        ring_nf; omega
      · change P*a P 1+(P+4) ≤ P*((r+3)*a r 4)+(r+3)*U
        rw [a1,a4]; unfold U P
        ring_nf; omega
    have le : V s j ≤ V P j := leq.resolve_right (not_lt.mpr h)
    have strict := Nat.mul_lt_mul_of_lt_of_lt first second
    have lt : V P j < V r (3*j+3) := by
      apply Nat.lt_of_mul_lt_mul_left (a := r+3)
      dsimp only [V]
      convert strict using 1 <;> ring
    exact (lt_irrefl _ (lt.trans_le (eq ▸ le)))
  refine ⟨smaller, ?_⟩
  have dom : U ≤ a r 3 := by
    rw [a3]; unfold U
    ring_nf; omega
  have xs (k : ℕ) : a r (3*(k+1)+6) ≤ (P+2)*a r (3*k+6) := by
    have big := dom.trans ((mono r).monotone (show 3 ≤ 3*k+3 by omega))
    have jmp := link k 3
    rw [show 3*(k+2)+3 = 3*(k+1)+6 by omega,show 3*(k+1)+3 = 3*k+6 by omega] at jmp
    omega
  have zs (k : ℕ) : 2*(P+2)*a s (k+1) + a s (k+1) ≤ 2*a s (k+1+1) := by
    have twice : 2*a s k ≤ a s (k+1) := by
      cases k with
      | zero => rw [a0,a1]; nlinarith only [Nat.zero_le s, sq_nonneg s]
      | succ k =>
        have c := Nat.mul_le_mul_right (a s (k+1)) (show 1 ≤ s by omega)
        linarith only [recurrence s k, (mono s) (Nat.lt_succ_self k), c, Nat.zero_le s]
    linarith only [twice,recurrence s k,Nat.zero_le s,
      Nat.mul_le_mul_right (a s (k+1)) (show P+1 ≤ s from smaller)]
  have init : a r 6 ≤ (r+6)*a s 1 := by
    rw [a6,a1]
    apply le_trans _ (Nat.mul_le_mul_left (r+6)
      (show 2*(P+1)^2+12*(P+1)+17 ≤ 2*s^2+12*s+17 by gcongr <;> exact smaller))
    unfold P
    ring_nf; omega
  by_contra! big
  obtain _ | j := j
  · omega
  have bound := takeoff (fun k => a r (3*k+6)) (fun k => a s (k+1))
    (P+2) xs zs (r+6) init j
  let k := 3*(j+1)+3
  have lo : a r k < (r+1)*a s (j+1) := by
    have h : 2*(P+2)*(r+6) < (2*(P+2)+j)*(r+1) := by
      unfold P
      linarith only [big]
    have H := lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_right h (pos _ _))
    rw [mul_assoc (2*(P+2)+j)] at H
    rw [show k = 3*j+6 by unfold k; omega]
    exact Nat.lt_of_mul_lt_mul_left H
  have hi : a r (k+1) ≤ (r+2)*a r k := by
    have h := recurrence r (k-1)
    rw [show k-1+2=k+1 by unfold k; omega,show k-1+1=k by unfold k; omega] at h
    have l := (mono r).monotone (Nat.zero_le (k-1))
    rw [a0] at l
    omega
  have ample : (r+2)*(r+1)^2 ≤ P+2 := by unfold P; ring_nf; omega
  have low : (P+2)*a s (j+1) ≤ a s (j+1+1) := by
    have := zs j
    rw [mul_assoc] at this
    omega
  have lt : V r k < V s (j+1) := by
    calc
      V r k ≤ a r k * ((r+2)*a r k) := Nat.mul_le_mul_left _ hi
      _ < ((r+1)*a s (j+1))*((r+2)*((r+1)*a s (j+1))) :=
        Nat.mul_lt_mul_of_lt_of_lt lo (Nat.mul_lt_mul_of_pos_left lo (by omega))
      _ = a s (j+1) * ((r+2)*(r+1)^2*a s (j+1)) := by ring
      _ ≤ V s (j+1) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ ample).trans low)
  exact lt.ne eq

set_option maxHeartbeats 3000000 in
theorem triple :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let a := fun r i => 2*(row r i).1-1
  let V := fun r i => a r i * a r (i+1)
  ∀ r s j : ℕ, V r (3*j+3) = V s j →
    r*(r+3)^2 < s ∧ j*(r+1) ≤ 10*(r*(r+3)^2+2)+(r+1) := by
  intro row a V r s j eq
  let P := r*(r+3)^2
  let U := (r+4)*(r+3)^2
  have bound (t k : ℕ) : 4 ≤ (row t k).1 ∧ 0 < (row t k).2 :=
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.row_bounds t k
  have pos (t k : ℕ) : 0 < a t k := by
    have := bound t k
    dsimp only [a]; omega
  have step (t k : ℕ) : row t (k+1) =
      ((row t k).1+(row t k).2, (row t k).2+t*((row t k).1+(row t k).2)+2) := rfl
  have mono (t : ℕ) : StrictMono (a t) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := bound t k
    dsimp only [a]
    rw [step]
    dsimp only
    omega
  have recurrence (t k : ℕ) :
      a t (k+2) + a t k = (t+2)*a t (k+1)+(t+4) := by
    have h (i : ℕ) : a t i + 1 = 2*(row t i).1 := by
      have := bound t i
      dsimp only [a]; omega
    have h2 := h (k+2)
    have h1 := h (k+1)
    rw [step t (k+1),step t k] at h2
    rw [step t k] at h1
    dsimp only at h2 h1
    linarith only [h2,h k,congrArg (fun u => (t+2)*u) h1]
  apply triple_aux a ?_ ?_ pos mono recurrence r s j _ eq
  · intro t
    change 2*(t+4)-1 = 2*t+7
    omega
  · intro t
    change 2*((t+4)+(t^2+5*t+5))-1 = 2*t^2+12*t+17
    omega
  · rcases le_or_gt s P with l|l
    · exact Or.inl ((OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.value_param_lt j).monotone l)
    · exact Or.inr l

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H3 := by
  intro gaps rest r s i j lt ji big diff eq
  exact rest r s i j lt ji big diff (fun h => gaps r s i j h eq) (by
    intro h
    subst i
    exact triple r s j eq) eq


theorem between {G : ℕ → ℕ} (inc : Monotone G) {v a : ℕ}
    (lo : G a < v) (hi : v < G (a+1)) (s : ℕ) : v ≠ G s := by
  rcases le_or_gt s a with l | l
  · exact (lt_of_le_of_lt (inc l) lo).ne'
  · exact (lt_of_lt_of_le hi (inc l)).ne

theorem grid {F G H : ℕ → ℕ} {D B N : ℕ}
    (scale : ∀ y, H (D*y) = B*G y) (inc : Monotone H)
    (early : ∀ x : Fin N, ∃ y, G y < F x ∧ F x < G (y+1))
    (tail : ∀ x, ∃ a, H a < B*F (x+N) ∧ B*F (x+N) < H (a+1))
    (r s : ℕ) : F r ≠ G s := by
  by_cases h : r < N
  · obtain ⟨y,lo,hi⟩ := early ⟨r,h⟩
    have mono : Monotone (fun x => B*G x) := by
      intro u v h
      simpa only [← scale] using (inc (Nat.mul_le_mul_left D h))
    have pos : 0 < B := by
      by_contra! hb
      obtain ⟨a,l,_⟩ := tail 0
      rw [show B = 0 by omega, zero_mul] at l
      omega
    exact between (G := G) (fun _ _ l => Nat.le_of_mul_le_mul_left (mono l) pos) lo hi s
  · obtain ⟨a,lo,hi⟩ := tail (r-N)
    rw [Nat.sub_add_cancel (by omega)] at lo hi
    intro eq
    exact between inc lo hi (D*s) (by rw [eq,scale])


lemma row_0 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 0 = (1*r + 4, 1*r^2 + 5*r + 5) := by
  intro row
  simp only [one_mul]; rfl

set_option maxHeartbeats 2000000 in
lemma value_0 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 0 = 4*r^3 + 38*r^2 + 118*r + 119 := by
  intro row small value
  have h : row r 0 = (1*r + 4, 1*r^2 + 5*r + 5) := row_0 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r + 4) - 1 = 2*r + 7 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r + 4)+(1*r^2 + 5*r + 5)) - 1 = 2*r^2 + 12*r + 17 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

lemma row_1 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 1 = (1*r^2 + 6*r + 9, 1*r^3 + 7*r^2 + 14*r + 7) := by
  intro row
  have nextRow : row r 1 = ((row r 0).1+(row r 0).2,
      (row r 0).2+r*((row r 0).1+(row r 0).2)+2) := rfl
  have prev : row r 0 = (1*r + 4, 1*r^2 + 5*r + 5) := row_0 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

set_option maxHeartbeats 2000000 in
lemma value_1 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 1 = 4*r^5 + 56*r^4 + 306*r^3 + 814*r^2 + 1052*r + 527 := by
  intro row small value
  have h : row r 1 = (1*r^2 + 6*r + 9, 1*r^3 + 7*r^2 + 14*r + 7) := row_1 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r^2 + 6*r + 9) - 1 = 2*r^2 + 12*r + 17 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r^2 + 6*r + 9)+(1*r^3 + 7*r^2 + 14*r + 7)) - 1 = 2*r^3 + 16*r^2 + 40*r + 31 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

lemma row_2 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 2 = (1*r^3 + 8*r^2 + 20*r + 16, 1*r^4 + 9*r^3 + 27*r^2 + 30*r + 9) := by
  intro row
  have nextRow : row r 2 = ((row r 1).1+(row r 1).2,
      (row r 1).2+r*((row r 1).1+(row r 1).2)+2) := rfl
  have prev : row r 1 = (1*r^2 + 6*r + 9, 1*r^3 + 7*r^2 + 14*r + 7) := row_1 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

set_option maxHeartbeats 2000000 in
lemma value_2 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 2 = 4*r^7 + 72*r^6 + 540*r^5 + 2182*r^4 + 5118*r^3 + 6954*r^2 + 5060*r + 1519 := by
  intro row small value
  have h : row r 2 = (1*r^3 + 8*r^2 + 20*r + 16, 1*r^4 + 9*r^3 + 27*r^2 + 30*r + 9) := row_2 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r^3 + 8*r^2 + 20*r + 16) - 1 = 2*r^3 + 16*r^2 + 40*r + 31 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r^3 + 8*r^2 + 20*r + 16)+(1*r^4 + 9*r^3 + 27*r^2 + 30*r + 9)) - 1 = 2*r^4 + 20*r^3 + 70*r^2 + 100*r + 49 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

lemma row_3 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 3 = (1*r^4 + 10*r^3 + 35*r^2 + 50*r + 25, 1*r^5 + 11*r^4 + 44*r^3 + 77*r^2 + 55*r + 11) := by
  intro row
  have nextRow : row r 3 = ((row r 2).1+(row r 2).2,
      (row r 2).2+r*((row r 2).1+(row r 2).2)+2) := rfl
  have prev : row r 2 = (1*r^3 + 8*r^2 + 20*r + 16, 1*r^4 + 9*r^3 + 27*r^2 + 30*r + 9) := row_2 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

set_option maxHeartbeats 2000000 in
lemma value_3 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 3 = 4*r^9 + 88*r^8 + 836*r^7 + 4488*r^6 + 14958*r^5 + 31998*r^4 + 43812*r^3 + 36946*r^2 + 17390*r + 3479 := by
  intro row small value
  have h : row r 3 = (1*r^4 + 10*r^3 + 35*r^2 + 50*r + 25, 1*r^5 + 11*r^4 + 44*r^3 + 77*r^2 + 55*r + 11) := row_3 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r^4 + 10*r^3 + 35*r^2 + 50*r + 25) - 1 = 2*r^4 + 20*r^3 + 70*r^2 + 100*r + 49 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r^4 + 10*r^3 + 35*r^2 + 50*r + 25)+(1*r^5 + 11*r^4 + 44*r^3 + 77*r^2 + 55*r + 11)) - 1 = 2*r^5 + 24*r^4 + 108*r^3 + 224*r^2 + 210*r + 71 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

lemma row_4 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 4 = (1*r^5 + 12*r^4 + 54*r^3 + 112*r^2 + 105*r + 36, 1*r^6 + 13*r^5 + 65*r^4 + 156*r^3 + 182*r^2 + 91*r + 13) := by
  intro row
  have nextRow : row r 4 = ((row r 3).1+(row r 3).2,
      (row r 3).2+r*((row r 3).1+(row r 3).2)+2) := rfl
  have prev : row r 3 = (1*r^4 + 10*r^3 + 35*r^2 + 50*r + 25, 1*r^5 + 11*r^4 + 44*r^3 + 77*r^2 + 55*r + 11) := row_3 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

lemma row_5 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 5 = (1*r^6 + 14*r^5 + 77*r^4 + 210*r^3 + 294*r^2 + 196*r + 49, 1*r^7 + 15*r^6 + 90*r^5 + 275*r^4 + 450*r^3 + 378*r^2 + 140*r + 15) := by
  intro row
  have nextRow : row r 5 = ((row r 4).1+(row r 4).2,
      (row r 4).2+r*((row r 4).1+(row r 4).2)+2) := rfl
  have prev : row r 4 = (1*r^5 + 12*r^4 + 54*r^3 + 112*r^2 + 105*r + 36, 1*r^6 + 13*r^5 + 65*r^4 + 156*r^3 + 182*r^2 + 91*r + 13) := row_4 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

lemma row_6 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 6 = (1*r^7 + 16*r^6 + 104*r^5 + 352*r^4 + 660*r^3 + 672*r^2 + 336*r + 64, 1*r^8 + 17*r^7 + 119*r^6 + 442*r^5 + 935*r^4 + 1122*r^3 + 714*r^2 + 204*r + 17) := by
  intro row
  have nextRow : row r 6 = ((row r 5).1+(row r 5).2,
      (row r 5).2+r*((row r 5).1+(row r 5).2)+2) := rfl
  have prev : row r 5 = (1*r^6 + 14*r^5 + 77*r^4 + 210*r^3 + 294*r^2 + 196*r + 49, 1*r^7 + 15*r^6 + 90*r^5 + 275*r^4 + 450*r^3 + 378*r^2 + 140*r + 15) := row_5 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

set_option maxHeartbeats 2000000 in
lemma value_6 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 6 = 4*r^15 + 136*r^14 + 2108*r^13 + 19720*r^12 + 124236*r^11 + 556920*r^10 + 1829880*r^9 + 4473038*r^8 + 8171854*r^7 + 11113330*r^6 + 11111276*r^5 + 7986418*r^4 + 3979452*r^3 + 1294188*r^2 + 245352*r + 20447 := by
  intro row small value
  have h : row r 6 = (1*r^7 + 16*r^6 + 104*r^5 + 352*r^4 + 660*r^3 + 672*r^2 + 336*r + 64, 1*r^8 + 17*r^7 + 119*r^6 + 442*r^5 + 935*r^4 + 1122*r^3 + 714*r^2 + 204*r + 17) := row_6 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r^7 + 16*r^6 + 104*r^5 + 352*r^4 + 660*r^3 + 672*r^2 + 336*r + 64) - 1 = 2*r^7 + 32*r^6 + 208*r^5 + 704*r^4 + 1320*r^3 + 1344*r^2 + 672*r + 127 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r^7 + 16*r^6 + 104*r^5 + 352*r^4 + 660*r^3 + 672*r^2 + 336*r + 64)+(1*r^8 + 17*r^7 + 119*r^6 + 442*r^5 + 935*r^4 + 1122*r^3 + 714*r^2 + 204*r + 17)) - 1 = 2*r^8 + 36*r^7 + 270*r^6 + 1092*r^5 + 2574*r^4 + 3564*r^3 + 2772*r^2 + 1080*r + 161 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

lemma row_7 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 7 = (1*r^8 + 18*r^7 + 135*r^6 + 546*r^5 + 1287*r^4 + 1782*r^3 + 1386*r^2 + 540*r + 81, 1*r^9 + 19*r^8 + 152*r^7 + 665*r^6 + 1729*r^5 + 2717*r^4 + 2508*r^3 + 1254*r^2 + 285*r + 19) := by
  intro row
  have nextRow : row r 7 = ((row r 6).1+(row r 6).2,
      (row r 6).2+r*((row r 6).1+(row r 6).2)+2) := rfl
  have prev : row r 6 = (1*r^7 + 16*r^6 + 104*r^5 + 352*r^4 + 660*r^3 + 672*r^2 + 336*r + 64, 1*r^8 + 17*r^7 + 119*r^6 + 442*r^5 + 935*r^4 + 1122*r^3 + 714*r^2 + 204*r + 17) := row_6 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

lemma row_8 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 8 = (1*r^9 + 20*r^8 + 170*r^7 + 800*r^6 + 2275*r^5 + 4004*r^4 + 4290*r^3 + 2640*r^2 + 825*r + 100, 1*r^10 + 21*r^9 + 189*r^8 + 952*r^7 + 2940*r^6 + 5733*r^5 + 7007*r^4 + 5148*r^3 + 2079*r^2 + 385*r + 21) := by
  intro row
  have nextRow : row r 8 = ((row r 7).1+(row r 7).2,
      (row r 7).2+r*((row r 7).1+(row r 7).2)+2) := rfl
  have prev : row r 7 = (1*r^8 + 18*r^7 + 135*r^6 + 546*r^5 + 1287*r^4 + 1782*r^3 + 1386*r^2 + 540*r + 81, 1*r^9 + 19*r^8 + 152*r^7 + 665*r^6 + 1729*r^5 + 2717*r^4 + 2508*r^3 + 1254*r^2 + 285*r + 19) := row_7 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

lemma row_9 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 9 = (1*r^10 + 22*r^9 + 209*r^8 + 1122*r^7 + 3740*r^6 + 8008*r^5 + 11011*r^4 + 9438*r^3 + 4719*r^2 + 1210*r + 121, 1*r^11 + 23*r^10 + 230*r^9 + 1311*r^8 + 4692*r^7 + 10948*r^6 + 16744*r^5 + 16445*r^4 + 9867*r^3 + 3289*r^2 + 506*r + 23) := by
  intro row
  have nextRow : row r 9 = ((row r 8).1+(row r 8).2,
      (row r 8).2+r*((row r 8).1+(row r 8).2)+2) := rfl
  have prev : row r 8 = (1*r^9 + 20*r^8 + 170*r^7 + 800*r^6 + 2275*r^5 + 4004*r^4 + 4290*r^3 + 2640*r^2 + 825*r + 100, 1*r^10 + 21*r^9 + 189*r^8 + 952*r^7 + 2940*r^6 + 5733*r^5 + 7007*r^4 + 5148*r^3 + 2079*r^2 + 385*r + 21) := row_8 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

set_option maxHeartbeats 2000000 in
lemma value_9 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 9 = 4*r^21 + 184*r^20 + 3956*r^19 + 52808*r^18 + 490360*r^17 + 3363152*r^16 + 17656548*r^15 + 72566472*r^14 + 236795856*r^13 + 618655840*r^12 + 1299177262*r^11 + 2193416102*r^10 + 2967562292*r^9 + 3195831470*r^8 + 2710726996*r^7 + 1783759136*r^6 + 891712796*r^5 + 328931746*r^4 + 85872358*r^3 + 14874002*r^2 + 1521652*r + 69167 := by
  intro row small value
  have h : row r 9 = (1*r^10 + 22*r^9 + 209*r^8 + 1122*r^7 + 3740*r^6 + 8008*r^5 + 11011*r^4 + 9438*r^3 + 4719*r^2 + 1210*r + 121, 1*r^11 + 23*r^10 + 230*r^9 + 1311*r^8 + 4692*r^7 + 10948*r^6 + 16744*r^5 + 16445*r^4 + 9867*r^3 + 3289*r^2 + 506*r + 23) := row_9 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r^10 + 22*r^9 + 209*r^8 + 1122*r^7 + 3740*r^6 + 8008*r^5 + 11011*r^4 + 9438*r^3 + 4719*r^2 + 1210*r + 121) - 1 = 2*r^10 + 44*r^9 + 418*r^8 + 2244*r^7 + 7480*r^6 + 16016*r^5 + 22022*r^4 + 18876*r^3 + 9438*r^2 + 2420*r + 241 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r^10 + 22*r^9 + 209*r^8 + 1122*r^7 + 3740*r^6 + 8008*r^5 + 11011*r^4 + 9438*r^3 + 4719*r^2 + 1210*r + 121)+(1*r^11 + 23*r^10 + 230*r^9 + 1311*r^8 + 4692*r^7 + 10948*r^6 + 16744*r^5 + 16445*r^4 + 9867*r^3 + 3289*r^2 + 506*r + 23)) - 1 = 2*r^11 + 48*r^10 + 504*r^9 + 3040*r^8 + 11628*r^7 + 29376*r^6 + 49504*r^5 + 54912*r^4 + 38610*r^3 + 16016*r^2 + 3432*r + 287 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

lemma row_10 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 10 = (1*r^11 + 24*r^10 + 252*r^9 + 1520*r^8 + 5814*r^7 + 14688*r^6 + 24752*r^5 + 27456*r^4 + 19305*r^3 + 8008*r^2 + 1716*r + 144, 1*r^12 + 25*r^11 + 275*r^10 + 1750*r^9 + 7125*r^8 + 19380*r^7 + 35700*r^6 + 44200*r^5 + 35750*r^4 + 17875*r^3 + 5005*r^2 + 650*r + 25) := by
  intro row
  have nextRow : row r 10 = ((row r 9).1+(row r 9).2,
      (row r 9).2+r*((row r 9).1+(row r 9).2)+2) := rfl
  have prev : row r 9 = (1*r^10 + 22*r^9 + 209*r^8 + 1122*r^7 + 3740*r^6 + 8008*r^5 + 11011*r^4 + 9438*r^3 + 4719*r^2 + 1210*r + 121, 1*r^11 + 23*r^10 + 230*r^9 + 1311*r^8 + 4692*r^7 + 10948*r^6 + 16744*r^5 + 16445*r^4 + 9867*r^3 + 3289*r^2 + 506*r + 23) := row_9 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

lemma row_11 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 11 = (1*r^12 + 26*r^11 + 299*r^10 + 2002*r^9 + 8645*r^8 + 25194*r^7 + 50388*r^6 + 68952*r^5 + 63206*r^4 + 37180*r^3 + 13013*r^2 + 2366*r + 169, 1*r^13 + 27*r^12 + 324*r^11 + 2277*r^10 + 10395*r^9 + 32319*r^8 + 69768*r^7 + 104652*r^6 + 107406*r^5 + 72930*r^4 + 30888*r^3 + 7371*r^2 + 819*r + 27) := by
  intro row
  have nextRow : row r 11 = ((row r 10).1+(row r 10).2,
      (row r 10).2+r*((row r 10).1+(row r 10).2)+2) := rfl
  have prev : row r 10 = (1*r^11 + 24*r^10 + 252*r^9 + 1520*r^8 + 5814*r^7 + 14688*r^6 + 24752*r^5 + 27456*r^4 + 19305*r^3 + 8008*r^2 + 1716*r + 144, 1*r^12 + 25*r^11 + 275*r^10 + 1750*r^9 + 7125*r^8 + 19380*r^7 + 35700*r^6 + 44200*r^5 + 35750*r^4 + 17875*r^3 + 5005*r^2 + 650*r + 25) := row_10 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

lemma row_12 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  row r 12 = (1*r^13 + 28*r^12 + 350*r^11 + 2576*r^10 + 12397*r^9 + 40964*r^8 + 94962*r^7 + 155040*r^6 + 176358*r^5 + 136136*r^4 + 68068*r^3 + 20384*r^2 + 3185*r + 196, 1*r^14 + 29*r^13 + 377*r^12 + 2900*r^11 + 14674*r^10 + 51359*r^9 + 127281*r^8 + 224808*r^7 + 281010*r^6 + 243542*r^5 + 140998*r^4 + 51272*r^3 + 10556*r^2 + 1015*r + 29) := by
  intro row
  have nextRow : row r 12 = ((row r 11).1+(row r 11).2,
      (row r 11).2+r*((row r 11).1+(row r 11).2)+2) := rfl
  have prev : row r 11 = (1*r^12 + 26*r^11 + 299*r^10 + 2002*r^9 + 8645*r^8 + 25194*r^7 + 50388*r^6 + 68952*r^5 + 63206*r^4 + 37180*r^3 + 13013*r^2 + 2366*r + 169, 1*r^13 + 27*r^12 + 324*r^11 + 2277*r^10 + 10395*r^9 + 32319*r^8 + 69768*r^7 + 104652*r^6 + 107406*r^5 + 72930*r^4 + 30888*r^3 + 7371*r^2 + 819*r + 27) := row_11 r
  rw [nextRow, prev]
  apply Prod.ext <;> dsimp only <;> ring

set_option maxHeartbeats 2000000 in
lemma value_12 (r : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 12 = 4*r^27 + 232*r^26 + 6380*r^25 + 110664*r^24 + 1358708*r^23 + 12561640*r^22 + 90830320*r^21 + 526663200*r^20 + 2491116936*r^19 + 9727218512*r^18 + 31613460164*r^17 + 85973936152*r^16 + 196244854260*r^15 + 376387566630*r^14 + 606130626714*r^13 + 817571541990*r^12 + 919767975328*r^11 + 857746259948*r^10 + 657605207526*r^9 + 410004032438*r^8 + 205000026904*r^7 + 80730087084*r^6 + 24459105164*r^5 + 5525626756*r^4 + 891075744*r^3 + 96007912*r^2 + 6144530*r + 175559 := by
  intro row small value
  have h : row r 12 = (1*r^13 + 28*r^12 + 350*r^11 + 2576*r^10 + 12397*r^9 + 40964*r^8 + 94962*r^7 + 155040*r^6 + 176358*r^5 + 136136*r^4 + 68068*r^3 + 20384*r^2 + 3185*r + 196, 1*r^14 + 29*r^13 + 377*r^12 + 2900*r^11 + 14674*r^10 + 51359*r^9 + 127281*r^8 + 224808*r^7 + 281010*r^6 + 243542*r^5 + 140998*r^4 + 51272*r^3 + 10556*r^2 + 1015*r + 29) := row_12 r
  dsimp only [value, small]
  rw [h]
  dsimp only
  have l : 2*(1*r^13 + 28*r^12 + 350*r^11 + 2576*r^10 + 12397*r^9 + 40964*r^8 + 94962*r^7 + 155040*r^6 + 176358*r^5 + 136136*r^4 + 68068*r^3 + 20384*r^2 + 3185*r + 196) - 1 = 2*r^13 + 56*r^12 + 700*r^11 + 5152*r^10 + 24794*r^9 + 81928*r^8 + 189924*r^7 + 310080*r^6 + 352716*r^5 + 272272*r^4 + 136136*r^3 + 40768*r^2 + 6370*r + 391 := by apply Nat.sub_eq_of_eq_add; ring
  have u : 2*((1*r^13 + 28*r^12 + 350*r^11 + 2576*r^10 + 12397*r^9 + 40964*r^8 + 94962*r^7 + 155040*r^6 + 176358*r^5 + 136136*r^4 + 68068*r^3 + 20384*r^2 + 3185*r + 196)+(1*r^14 + 29*r^13 + 377*r^12 + 2900*r^11 + 14674*r^10 + 51359*r^9 + 127281*r^8 + 224808*r^7 + 281010*r^6 + 243542*r^5 + 140998*r^4 + 51272*r^3 + 10556*r^2 + 1015*r + 29)) - 1 = 2*r^14 + 60*r^13 + 810*r^12 + 6500*r^11 + 34500*r^10 + 127512*r^9 + 336490*r^8 + 639540*r^7 + 872100*r^6 + 839800*r^5 + 554268*r^4 + 238680*r^3 + 61880*r^2 + 8400*r + 449 := by apply Nat.sub_eq_of_eq_add; ring
  rw [l,u]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem gap_3_0 (r s : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 3 ≠ value s 0 := by
  intro row small value
  let F := fun x : ℕ => 4*x^9 + 88*x^8 + 836*x^7 + 4488*x^6 + 14958*x^5 + 31998*x^4 + 43812*x^3 + 36946*x^2 + 17390*x + 3479
  let G := fun x : ℕ => 4*x^3 + 38*x^2 + 118*x + 119
  let H := fun x : ℕ => 4*x^3 + 342*x^2 + 9558*x + 86751
  have f : value r 3 = F r := value_3 r
  have g : value s 0 = G s := value_0 s
  rw [f,g]
  refine grid (F := F) (G := G) (H := H) (D := 9) (B := 729) (N := 0) ?_ ?_ ?_ ?_ r s
  · intro y
    dsimp only [G,H]
    ring
  · intro a b h
    dsimp only [H]
    gcongr
  · exact fun x => Fin.elim0 x
  · intro x
    let a := 9*x^3 + 66*x^2 + 143*x + 57
    refine ⟨a, ?_, ?_⟩
    · have eq : 729 * F (x+0) = H a + (54*x^6 + 2106*x^5 + 20754*x^4 + 87538*x^3 + 175716*x^2 + 159948*x + 52704) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)
    · have eq : H (a+1) = 729 * F (x+0) + (918*x^6 + 12150*x^5 + 62406*x^4 + 157550*x^3 + 205896*x^2 + 135204*x + 35860) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem gap_6_1 (r s : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 6 ≠ value s 1 := by
  intro row small value
  let F := fun x : ℕ => 4*x^15 + 136*x^14 + 2108*x^13 + 19720*x^12 + 124236*x^11 + 556920*x^10 + 1829880*x^9 + 4473038*x^8 + 8171854*x^7 + 11113330*x^6 + 11111276*x^5 + 7986418*x^4 + 3979452*x^3 + 1294188*x^2 + 245352*x + 20447
  let G := fun x : ℕ => 4*x^5 + 56*x^4 + 306*x^3 + 814*x^2 + 1052*x + 527
  let H := fun x : ℕ => 4*x^5 + 1400*x^4 + 191250*x^3 + 12718750*x^2 + 410937500*x + 5146484375
  have f : value r 6 = F r := value_6 r
  have g : value s 1 = G s := value_1 s
  rw [f,g]
  refine grid (F := F) (G := G) (H := H) (D := 25) (B := 9765625) (N := 3) ?_ ?_ ?_ ?_ r s
  · intro y
    dsimp only [G,H]
    ring
  · intro a b h
    dsimp only [H]
    gcongr
  · let Y := fun x : ℕ => (25*x^3 + 170*x^2 + 323*x + 72) / 25
    have h : ∀ x : Fin 3, G (Y x) < F x ∧ F x < G (Y x+1) := by
      decide +kernel
    exact fun x => ⟨Y x, h x⟩
  · intro x
    let a := 25*x^3 + 395*x^2 + 2018*x + 3246
    refine ⟨a, ?_, ?_⟩
    · have eq : 9765625 * F (x+3) = H a + (6250000*x^12 + 379062500*x^11 + 10415387500*x^10 + 171231706250*x^9 + 1873178090000*x^8 + 14337656800000*x^7 + 78543248991100*x^6 + 309254130895278*x^5 + 864544481576580*x^4 + 1661831634477770*x^3 + 2061295241594440*x^2 + 1451248671555290*x + 419845228733196) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)
    · have eq : H (a+1) = 9765625 * F (x+3) + (1562500*x^12 + 114687500*x^11 + 3808987500*x^10 + 75740168750*x^9 + 1004775547500*x^8 + 9371924125000*x^7 + 63038724158650*x^6 + 308150747926422*x^5 + 1086599564031490*x^4 + 2695699307381820*x^3 + 4466401282949130*x^2 + 4437690874903810*x + 1999633922969928) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem gap_9_2 (r s : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 9 ≠ value s 2 := by
  intro row small value
  let F := fun x : ℕ => 4*x^21 + 184*x^20 + 3956*x^19 + 52808*x^18 + 490360*x^17 + 3363152*x^16 + 17656548*x^15 + 72566472*x^14 + 236795856*x^13 + 618655840*x^12 + 1299177262*x^11 + 2193416102*x^10 + 2967562292*x^9 + 3195831470*x^8 + 2710726996*x^7 + 1783759136*x^6 + 891712796*x^5 + 328931746*x^4 + 85872358*x^3 + 14874002*x^2 + 1521652*x + 69167
  let G := fun x : ℕ => 4*x^7 + 72*x^6 + 540*x^5 + 2182*x^4 + 5118*x^3 + 6954*x^2 + 5060*x + 1519
  let H := fun x : ℕ => 4*x^7 + 3528*x^6 + 1296540*x^5 + 256710118*x^4 + 29504251518*x^3 + 1964332881546*x^2 + 70036913237060*x + 1030220847657631
  have f : value r 9 = F r := value_9 r
  have g : value s 2 = G s := value_2 s
  rw [f,g]
  refine grid (F := F) (G := G) (H := H) (D := 49) (B := 678223072849) (N := 7) ?_ ?_ ?_ ?_ r s
  · intro y
    dsimp only [G,H]
    ring
  · intro a b h
    dsimp only [H]
    gcongr
  · let Y := fun x : ℕ => (49*x^3 + 322*x^2 + 575*x + 90) / 49
    have h : ∀ x : Fin 7, G (Y x) < F x ∧ F x < G (Y x+1) := by
      decide +kernel
    exact fun x => ⟨Y x, h x⟩
  · intro x
    let a := 49*x^3 + 1351*x^2 + 12286*x + 36700
    refine ⟨a, ?_, ?_⟩
    · have eq : 678223072849 * F (x+7) = H a + (332190892824*x^18 + 52952810177540*x^17 + 3969734274593612*x^16 + 185906254802592100*x^15 + 6092135033233491956*x^14 + 148279153337952095732*x^13 + 2776449386677805016094*x^12 + 40865686505905840773446*x^11 + 478903598318638633556696*x^10 + 4497071798519395909269456*x^9 + 33871818323730776722840850*x^8 + 203778867385016650175613398*x^7 + 969598817647908388510553116*x^6 + 3586849612442429356893039044*x^5 + 10038453165749237683226330348*x^4 + 20347865862663880210798125396*x^3 + 27758025821894192637157762760*x^2 + 22173799081045159753999039568*x + 7366170762289036711928971200) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)
    · have eq : H (a+1) = 678223072849 * F (x+7) + (55365148804*x^18 + 11160032137492*x^17 + 1032514829154760*x^16 + 58676400506045728*x^15 + 2305863455747023564*x^14 + 66754804503801793540*x^13 + 1478789387305591597894*x^12 + 25674007024371806967342*x^11 + 354592263223997141549556*x^10 + 3928991865679459802418692*x^9 + 35036644184710475685326298*x^8 + 251014891443948463872533910*x^7 + 1434836975593883004122937258*x^6 + 6457881563470014256771330656*x^5 + 22390362887953057036908523662*x^4 + 57721847148738513199077600674*x^3 + 104218624278320233422337101890*x^2 + 117630526094831536957087242836*x + 62476137716119367156450062914) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem gap_12_3 (r s : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 12 ≠ value s 3 := by
  intro row small value
  let F := fun x : ℕ => 4*x^27 + 232*x^26 + 6380*x^25 + 110664*x^24 + 1358708*x^23 + 12561640*x^22 + 90830320*x^21 + 526663200*x^20 + 2491116936*x^19 + 9727218512*x^18 + 31613460164*x^17 + 85973936152*x^16 + 196244854260*x^15 + 376387566630*x^14 + 606130626714*x^13 + 817571541990*x^12 + 919767975328*x^11 + 857746259948*x^10 + 657605207526*x^9 + 410004032438*x^8 + 205000026904*x^7 + 80730087084*x^6 + 24459105164*x^5 + 5525626756*x^4 + 891075744*x^3 + 96007912*x^2 + 6144530*x + 175559
  let G := fun x : ℕ => 4*x^9 + 88*x^8 + 836*x^7 + 4488*x^6 + 14958*x^5 + 31998*x^4 + 43812*x^3 + 36946*x^2 + 17390*x + 3479
  let H := fun x : ℕ => 4*x^9 + 7128*x^8 + 5484996*x^7 + 2385107208*x^6 + 643892852718*x^5 + 111570127263198*x^4 + 12373802852305572*x^3 + 845205974040989106*x^2 + 32224021084133514990*x + 522179236198259941959
  have f : value r 12 = F r := value_12 r
  have g : value s 3 = G s := value_3 s
  rw [f,g]
  refine grid (F := F) (G := G) (H := H) (D := 81) (B := 150094635296999121) (N := 43) ?_ ?_ ?_ ?_ r s
  · intro y
    dsimp only [G,H]
    ring
  · intro a b h
    dsimp only [H]
    gcongr
  · let Y := fun x : ℕ => (81*x^3 + 522*x^2 + 899*x + 109) / 81
    have h : ∀ x : Fin 43, G (Y x) < F x ∧ F x < G (Y x+1) := by
      decide +kernel
    exact fun x => ⟨Y x, h x⟩
  · intro x
    let a := 81*x^3 + 10971*x^2 + 495098*x + 7444011
    refine ⟨a, ?_, ?_⟩
    · have eq : 150094635296999121 * F (x+43) = H a + (12353467925678940*x^24 + 12868195755915562500*x^23 + 6410873266750335022956*x^22 + 2032504147757872538991504*x^21 + 460289581016383692056499264*x^20 + 79225123274690236031240577360*x^19 + 10766063493203807244797041696308*x^18 + 1184438910406082857505035310889756*x^17 + 107322053369671960298528953482649548*x^16 + 8104707494567722829204544072442133358*x^15 + 514201699615393741389881157908376092028*x^14 + 27544862923957416728808298989511444474794*x^13 + 1248854066127765403363521892795367214993870*x^12 + 47927247583333079860894729440229724198631018*x^11 + 1553374307027007427668558095816952127128355356*x^10 + 42317575840196493703522603517918633370012650092*x^9 + 961529317962883332359656986224591521835900443518*x^8 + 18014731220244818939840263229585702793988868368668*x^7 + 273741611928027815078760570429968114304616110751248*x^6 + 3293785862102703263408002868648615602036534790128134*x^5 + 30277460510531152903061194480592092818971450464042884*x^4 + 200829445575010034885093626347257175946306135706548956*x^3 + 868561110017202316583492611142648089548632916183486642*x^2 + 1960950343614327912915494291553957048935014717764987990*x + 954504135287684941002904140656507523077090469907835484) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)
    · have eq : H (a+1) = 150094635296999121 * F (x+43) + (54355258872987336*x^24 + 59414415770817051228*x^23 + 31117061504530786897476*x^22 + 10391515317203880347041536*x^21 + 2484203205466455545579021064*x^20 + 452445401880160840039260241440*x^19 + 65231568086962335613157470844664*x^18 + 7636456338099186772887535422279756*x^17 + 738721564658706906988193174884032780*x^16 + 59780381119207730168523848855063371782*x^15 + 4081510381780106880038495417808120488724*x^14 + 236427417375652748539609029331406338979934*x^13 + 11656608714121223466352597963506504452453880*x^12 + 489658337415831796574842193145766903281082626*x^11 + 17506998196057893946940387572806964896119427132*x^10 + 531062001974664163432672338653872127159393320628*x^9 + 13591379694899248019311967865121707617675558534532*x^8 + 290985577091387852782921000144995447563346951525828*x^7 + 5147957879641229829667353624820875617242987927662432*x^6 + 73950621094615844449042985734671966977375931214887354*x^5 + 840934754234785410398342235943557785980641546762853548*x^4 + 7285423623203784205189004357698900175498885145821150142*x^3 + 45183160782082576041048236160537604355783599849510154028*x^2 + 178678984287129263356810347141932730519676801340631713358*x + 338554420680706305710689670713259830049274750067297498996) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem gap_6_0 (r s : ℕ) :
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  value r 6 ≠ value s 0 := by
  intro row small value
  let F := fun x : ℕ => 4*x^15 + 136*x^14 + 2108*x^13 + 19720*x^12 + 124236*x^11 + 556920*x^10 + 1829880*x^9 + 4473038*x^8 + 8171854*x^7 + 11113330*x^6 + 11111276*x^5 + 7986418*x^4 + 3979452*x^3 + 1294188*x^2 + 245352*x + 20447
  let G := fun x : ℕ => 4*x^3 + 38*x^2 + 118*x + 119
  let H := fun x : ℕ => 4*x^3 + 9234*x^2 + 6967782*x + 1707519933
  have f : value r 6 = F r := value_6 r
  have g : value s 0 = G s := value_0 s
  rw [f,g]
  refine grid (F := F) (G := G) (H := H) (D := 243) (B := 14348907) (N := 344) ?_ ?_ ?_ ?_ r s
  · intro y
    dsimp only [G,H]
    ring
  · intro a b h
    dsimp only [H]
    gcongr
  · let Y := fun x : ℕ => if x = 0 then 14 else if x = 182 then 212412813580 else (243*x^5 + 2754*x^4 + 11475*x^3 + 21318*x^2 + 16796*x + 3355) / 243
    have h : ∀ x : Fin 344, G (Y x) < F x ∧ F x < G (Y x+1) := by
      decide +kernel
    exact fun x => ⟨Y x, h x⟩
  · intro x
    let a := 243*x^5 + 420714*x^4 + 291357459*x^3 + 100886676702*x^2 + 17466664954364*x + 1209607992528443
    refine ⟨a, ?_, ?_⟩
    · have eq : 14348907 * F (x+344) = H a + (590490*x^10 + 2085269508*x^9 + 3312588945582*x^8 + 3117296200451418*x^7 + 1924475099078955600*x^6 + 814421549147471085618*x^5 + 239269940205752658306258*x^4 + 48188040647738751585847930*x^3 + 6366975081743586205950403296*x^2 + 498380297291489191154681886384*x + 17550224563837850316630878530792) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)
    · have eq : H (a+1) = 14348907 * F (x+344) + (118098*x^10 + 368334540*x^9 + 510610992858*x^8 + 412950786212070*x^7 + 214727013162260892*x^6 + 74454234675987671334*x^5 + 17218129472576528515182*x^4 + 2561929545920694853607150*x^3 + 222837465275303081797223280*x^2 + 8687323467597108947282166384*x + 7593383248781037217022123856) := by
        dsimp only [F, H, a]
        ring
      rw [eq]
      exact Nat.lt_add_of_pos_right (by positivity)

theorem gaps : H1 := by
  intro r s i j h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact gap_3_0 r s
  · exact gap_6_1 r s
  · exact gap_9_2 r s
  · exact gap_12_3 r s
  · exact gap_6_0 r s

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R2
