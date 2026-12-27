import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2
import Mathlib

/-!
# A069748, joint prefix sieve for the 680 branch
-- Credit: @kumagi
-- Source: https://lefttosolve.com/r/119969
-- Credit: @Cameron-Lyons for the reader, carry automaton and transported window.

Write w = 10^t, m = 10^g and p = mw. The prefix at depth g+t
controls the quadratic correction at depth 2g+t to within a small interval.
Keep both prefixes together and test their digit extensions in the kernel.
-/

namespace OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2

lemma tight {m p w A B s a b : ℕ} (hw : 0 < w) (hm : w^2 ≤ m) (h : p = m*w)
    (hl : s*p ≤ A*w) (hu : (A+1)*w ≤ (s+1)*p) (hp : A < p)
    (ha : 10*a = 7*(m*p) + 10*A) (hb : 1000*b = 343*(m*p) + 1000*B)
    (lo : a^3 < (b+1)*(m*p)^2) (hi : b*(m*p)^2 < (a+1)^3) :
    147*A*w + 210*s^2 < (100*B+100)*w ∧
    100*B*w < 147*(A+1)*w + 210*(s+1)^2 + 100 := by
  obtain ⟨x,y⟩ := unpack ha hb lo hi
  have u := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hl 2)
  have v := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hu 2)
  have z := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (show A+1 ≤ p from hp) 3)
  have k := Nat.mul_le_mul_right (m^3*w^2) hm
  have l := Nat.mul_lt_mul_of_pos_right x hw
  have r := Nat.mul_lt_mul_of_pos_right y hw
  subst p
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [l,u,Nat.zero_le (A^3*w)]
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [r,v,z,k]

lemma offset {g t u v : ℕ} (ht : t ≤ g)
    (hv : v = 147*u+10^g*(21*u^2+10^g*u^3)) (hc : 147*(u%10^g)/10^g=135) :
    v/10^g % 10^t = (147*(u/10^g%10^t)+135+21*(u%10^t)^2)%10^t := by
  have hz : 10^g % 10^t = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 ht)
  rw [hv,Nat.add_mul_div_left _ _ (by positivity), shift_quotient u _ (by positivity),hc]
  simp only [Nat.add_mod _ (21*u^2+10^g*u^3), Nat.add_mod (21*u^2) (10^g*u^3),
    Nat.mul_mod (10^g) (u^3), hz, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]

lemma extend {u j t : ℕ} {L M : List (ℕ × ℕ)} {P : ℕ → ℕ → Prop}
    (prev : (u%10^t,j%10^t) ∈ L) (dig : u/10^t%10 ∈ [0,2,9])
    (ok : P (u%10^(t+1)) (j%10^(t+1)))
    (step : ∀ z ∈ L, ∀ i ∈ [0,2,9], ∀ k : Fin 10,
      let a := z.1+10^t*i
      let b := z.2+10^t*k.val
      P a b → (a,b) ∈ M) :
    (u%10^(t+1),j%10^(t+1)) ∈ M := by
  have e (n : ℕ) : n%10^(t+1) = n%10^t + 10^t*(n/10^t%10) := by
    rw [pow_succ, Nat.mod_mul]
  rw [e u,e j] at ok ⊢
  exact step _ prev _ dig ⟨j/10^t%10,by omega⟩ ok

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma sieve (u j : ℕ) (hu : u%1000=292) (hj : j%1000=680)
    (digits : ∀ t < 8, u/10^t%10=0 ∨ u/10^t%10=2 ∨ u/10^t%10=9) :
    let R := fun n r : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun i a => 10*a+n/10^i%10) r
    let ok := fun t a b : ℕ =>
      let w := 10^t
      let s := R a t
      let x := 147*s
      let y := 100*R (147*a) t
      let C := 63*w + 147*R b t
      let D := 100*R (147*b+135+21*a^2) t
      y ≤ x+165 ∧ x ≤ y+99 ∧
      C*w + 210*s^2 < (D+100)*w ∧ D*w < (C+147)*w + 210*(s+1)^2 + 100
    (∀ t, 4 ≤ t → t ≤ 8 → ok t (u%10^t) (j%10^t)) →
    (u%10^8,j%10^8) ∈ ([(292,2908680),(292,22908680),(20000292,12908680)] : List (ℕ × ℕ)) := by
  intro R ok good
  have dig (t : ℕ) (ht : t<8) : u/10^t%10 ∈ [0,2,9] := by simpa using digits t ht
  have h3 : (u%10^3,j%10^3) ∈ ([(292,680)] : List (ℕ × ℕ)) := by
    change (u%1000,j%1000) ∈ _
    rw [hu,hj]
    simp
  have h4 : (u%10^4,j%10^4) ∈ ([(292,3680),(292,8680),(2292,2680),(2292,7680)] : List (ℕ × ℕ)) := by
    apply extend (P := ok 4) h3 (dig 3 (by decide)) (good 4 (by decide) (by decide))
    unfold ok R
    decide +kernel
  have h5 : (u%10^5,j%10^5) ∈ ([(292,8680),(92292,52680)] : List (ℕ × ℕ)) := by
    apply extend (P := ok 5) h4 (dig 4 (by decide)) (good 5 (by decide) (by decide))
    unfold ok R
    decide +kernel
  have h6 : (u%10^6,j%10^6) ∈ ([(292,908680),(200292,808680)] : List (ℕ × ℕ)) := by
    apply extend (P := ok 6) h5 (dig 5 (by decide)) (good 6 (by decide) (by decide))
    unfold ok R
    decide +kernel
  have h7 : (u%10^7,j%10^7) ∈ ([(292,2908680)] : List (ℕ × ℕ)) := by
    apply extend (P := ok 7) h6 (dig 6 (by decide)) (good 7 (by decide) (by decide))
    unfold ok R
    decide +kernel
  have h8 : (u%10^8,j%10^8) ∈ ([(292,2908680),(292,22908680),(20000292,12908680)] : List (ℕ × ℕ)) := by
    apply extend (P := ok 8) h7 (dig 7 (by decide)) (good 8 (by decide) (by decide))
    unfold ok R
    decide +kernel
  exact h8

lemma joint {g u v N : ℕ} (hg : 17 ≤ g) (hu : u%1000=292)
    (hj : u/10^g%1000=680)
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3))
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (cp : (Nat.digits 10 ((7+10^g*u)^3)).reverse = Nat.digits 10 ((7+10^g*u)^3))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (cl : (Nat.digits 10 ((7+10^g*u)^3)).length=3*N) (hN : 2*g+8 ≤ N) :
    (u%10^8,u/10^g%10^8) ∈ ([(292,2908680),(292,22908680),(20000292,12908680)] : List (ℕ × ℕ)) := by
  let R := fun n r : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun i a => 10*a+n/10^i%10) r
  have rz : ∀ n, R n 0 = 0 := fun _ => rfl
  have rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10 := fun _ _ => rfl
  have h6 : 6 ≤ g := by omega
  have ht : (7+10^g*u)^3=343+10^g*v := by rw [hv]; ring
  have win := fun (r : ℕ) (h : g+r≤N) =>
    transported_window rz rs h6 ht pal cp len cl h
  have h2 : u%10=2 := by omega
  have bnd := fun (r : ℕ) (hr : 0<r) (e : r ≤ g) =>
    linear_difference rz rs h6 hr e (Or.inr h2) (win r (by omega))
  obtain ⟨digits,state⟩ := propagate_state rz rs hv (le_refl g) bnd
  obtain ⟨_,_,_,h3,h4⟩ := force_four rz rs h6 hv h2 (bnd 4 (by decide) (by omega))
  have late := quadratic_difference rz rs h6 h3 h4 (win (g+3) (by omega))
  have hc := (quadratic_digits rz rs h6 hv hu state late).1
  have he : 147*R u g = 100*R v g + 63 := by
    rw [hc] at state
    simp at state
    omega
  refine sieve u (u/10^g) hu hj (fun t h => digits t (by omega)) ?_
  intro t tl tu
  have tg : t ≤ g := by omega
  have lin := bnd t (by omega) tg
  rw [reader_as_linear rz rs hv tg] at lin
  have la : R (147*(u%10^t)) t = R (147*u) t := by
    rw [← reader_mod rz rs (147*_) t, Nat.mul_mod_mod, reader_mod rz rs]
  have ra : R (147*(u/10^g%10^t)+135+21*(u%10^t)^2) t = R (v/10^g) t := by
    rw [← reader_mod rz rs (v/10^g) t, offset tg hv hc, reader_mod rz rs]
  obtain ⟨a,b,ha,hb,lo,hi⟩ := win (g+t) (by omega)
  obtain ⟨lower,upper⟩ := reader_top rz rs u (g+t) t (by omega)
  have hm : (10^t)^2 ≤ (10:ℕ)^g := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pair := tight (by positivity) hm (pow_add 10 g t) lower upper
    (reader_bound rz rs u (g+t)) ha hb lo hi
  rw [reader_split rz rs u g t, reader_split rz rs v g t] at pair
  let w := 10^t
  let C := 63*w + 147*R (u/10^g) t
  let D := 100*R (v/10^g) t
  have small : 100*R (147*u) t ≤ 147*R u t + 165 ∧ 147*R u t ≤ 100*R (147*u) t + 99 := by
    omega
  have big : C*w + 210*(R u t)^2 < (D+100)*w ∧
      D*w < (C+147)*w + 210*(R u t+1)^2 + 100 := by
    have ec := congrArg (fun x => x * (10^t)^2) he
    dsimp only [C,D,w]
    constructor <;> linarith only [pair.1,pair.2,ec]
  let X := 147*R (u%10^t) t
  let Y := 100*R (147*(u%10^t)) t
  let E := 63*w + 147*R (u/10^g%10^t) t
  let F := 100*R (147*(u/10^g%10^t)+135+21*(u%10^t)^2) t
  change Y ≤ X+165 ∧ X ≤ Y+99 ∧
    E*w + 210*(R (u%10^t) t)^2 < (F+100)*w ∧
    F*w < (E+147)*w + 210*(R (u%10^t) t+1)^2 + 100
  unfold X Y E F
  rw [reader_mod rz rs u t,la, reader_mod rz rs (u/10^g) t,ra]
  exact ⟨small.1,small.2,big⟩

lemma width {n : ℕ} (h7 : n%10=7)
    (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n) :
    (Nat.digits 10 (n^3)).length=3*(Nat.digits 10 n).length := by
  obtain ⟨d,hd,_,lo,hi⟩ := OMA.R_oeis_a069748_R1.outside_digit (by omega : n≠0) pal
  rw [h7] at lo hi
  have a := Nat.pow_le_pow_left lo 3
  have b := Nat.pow_lt_pow_left hi (by decide : 3≠0)
  rw [mul_pow,← pow_mul] at a b
  rw [hd,show 3*(d+1)=d*3+2+1 by omega]
  have low : d*3+2 < (Nat.digits 10 (n^3)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1<10),pow_add]
    omega
  have up : (Nat.digits 10 (n^3)).length ≤ d*3+3 := by
    rw [Nat.digits_length_le_iff (by decide : 1<10),pow_add]
    omega
  omega

def H1 : Prop :=
  ∀ g u : ℕ, 17≤g → u%10^8=292 →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%10^8=2908680 →
    let n := 7+10^g*u
    4*g+5 ≤ (Nat.digits 10 n).length →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

def H2 : Prop :=
  ∀ g u : ℕ, 17≤g → u%10^8=292 →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%10^8=22908680 →
    let n := 7+10^g*u
    4*g+5 ≤ (Nat.digits 10 n).length →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

def H3 : Prop :=
  ∀ g u : ℕ, 17≤g → u%10^8=20000292 →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%10^8=12908680 →
    let n := 7+10^g*u
    4*g+5 ≤ (Nat.digits 10 n).length →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a069748_R1_H1_R1_H3_R2.H2 := by
  intro one two three g u hg hu digits pair hj n hn pal cp
  have end7 : n%10=7 := by
    have hz : 10^g % 10 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : g≠0))
    unfold n
    rw [Nat.add_mod,Nat.mul_mod,hz]
    simp
  have cl := width end7 pal
  have h := joint hg (by omega : u%1000=292) hj rfl pal cp rfl cl (by unfold n at hn; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact one g u hg a digits pair b hn pal cp
  · exact two g u hg a digits pair b hn pal cp
  · exact three g u hg a digits pair b hn pal cp

end OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1
