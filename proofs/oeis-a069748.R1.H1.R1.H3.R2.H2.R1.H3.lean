import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1

-- Step oeis-a069748.R1.H1.R1.H3.R2.H2.R1.H3: hypothesis H3 of reduction oeis-a069748.R1.H1.R1.H3.R2.H2.R1
-- Credit: @amp2600
-- H3 := ∀ g u : ℕ, 17≤g → u%10^8=20000292 →     (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →     u/10^(g-2)%100=92 → u/10^g%10^8=12908680 →     let n := 7+10^g*u     4*g+5 ≤ (Nat.digits 10 n).length →     (Nat.digits 10 n).reverse = Nat.digits 10 n →     (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

open Finset
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2 OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1

private def scan (n r : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => 10*a+n/10^i%10) r
private lemma rz : ∀ n, scan n 0 = 0 := fun _ => rfl
private lemma rs : ∀ n i, scan n (i+1) = 10*scan n i+n/10^i%10 := fun _ _ => rfl


-- Adapted from @kumagi's joint and tight (#381893 and #382014).
-- The earlier 8-digit cutoff required w² ≤ m. Here 100w ≤ m suffices.
private def good (t a b : ℕ) : Prop :=
  let w := 10^t
  let s := scan a t
  let C := 63*w+147*scan b t
  let D := 100*scan (147*b+135+21*a^2) t
  100*scan (147*a) t ≤ 147*s+165 ∧ 147*s ≤ 100*scan (147*a) t+99 ∧
  C*w+210*s^2 < (D+100)*w ∧ D*w < (C+148)*w+210*(s+1)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma finishPair (u j : ℕ) (hu : u%10^8=20000292) (hj : j%10^8=12908680)
    (digits : ∀ t < 10, u/10^t%10=0 ∨ u/10^t%10=2 ∨ u/10^t%10=9)
    (win : ∀ t, 9 ≤ t → t ≤ 10 → good t (u%10^t) (j%10^t)) : False := by
  have dig (t : ℕ) (h : t<10) : u/10^t%10 ∈ [0,2,9] := by simpa using digits t h
  have h8 : (u%10^8,j%10^8) ∈ ([(20000292,12908680)] : List (ℕ × ℕ)) := by rw [hu,hj]; simp
  have h9 : (u%10^9,j%10^9) ∈ ([(920000292,312908680)] : List (ℕ × ℕ)) := by
    apply extend (P:=good 9) h8 (dig 8 (by decide)) (win 9 (by decide) (by decide))
    unfold good scan
    decide +kernel
  have h10 : (u%10^10,j%10^10) ∈ ([] : List (ℕ × ℕ)) := by
    apply extend (P:=good 10) h9 (dig 9 (by decide)) (win 10 (by decide) (by decide))
    unfold good scan
    decide +kernel
  exact List.not_mem_nil h10

private lemma near {m p w A B s a b : ℕ} (hw : 0 < w) (hm : 100*w ≤ m) (h : p=m*w)
    (hl : s*p ≤ A*w) (hu : (A+1)*w ≤ (s+1)*p) (hp : A < p)
    (ha : 10*a = 7*(m*p) + 10*A) (hb : 1000*b = 343*(m*p) + 1000*B)
    (lo : a^3 < (b+1)*(m*p)^2) (hi : b*(m*p)^2 < (a+1)^3) :
    147*A*w+210*s^2 < (100*B+100)*w ∧
    100*B*w < (147*(A+1)+1)*w+210*(s+1)^2 := by
  obtain ⟨x,y⟩ := unpack ha hb lo hi
  have u := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hl 2)
  have v := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hu 2)
  have z := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (show A+1 ≤ p from hp) 3)
  have k := Nat.mul_le_mul_right (m^3*w^3) hm
  have l := Nat.mul_lt_mul_of_pos_right x hw
  have r := Nat.mul_lt_mul_of_pos_right y hw
  subst p
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [l,u,Nat.zero_le (A^3*w)]
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [r,v,z,k]


theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro g u hg h8 digits _ j8 n hn pal cp
  have end7 : n%10=7 := by
    have hz : 10^g%10=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : g≠0))
    unfold n
    rw [Nat.add_mod,Nat.mul_mod,hz]
    simp
  have cl := width end7 pal
  let N := (Nat.digits 10 n).length
  have hN : 4*g+5 ≤ N := hn
  have len : (Nat.digits 10 (7+10^g*u)).length=N := rfl
  let v := 147*u+10^g*(21*u^2+10^g*u^3)
  have hv : v=147*u+10^g*(21*u^2+10^g*u^3) := rfl
  have hu : u%1000=292 := by omega
  have h6 : 6 ≤ g := by omega
  have ht : (7+10^g*u)^3=343+10^g*v := by rw [hv]; ring
  have win := fun (r : ℕ) (h : g+r≤N) =>
    transported_window rz rs h6 ht pal cp len cl h
  have h2 : u%10=2 := by omega
  have bnd := fun (r : ℕ) (hr : 0<r) (e : r ≤ g) =>
    linear_difference rz rs h6 hr e (Or.inr h2) (win r (by omega))
  obtain ⟨_,state⟩ := propagate_state rz rs hv (le_refl g) bnd
  obtain ⟨_,_,_,h3,h4⟩ := force_four rz rs h6 hv h2 (bnd 4 (by decide) (by omega))
  have late := quadratic_difference rz rs h6 h3 h4 (win (g+3) (by omega))
  have hc := (quadratic_digits rz rs h6 hv hu state late).1
  have he : 147*scan u g = 100*scan v g + 63 := by
    rw [hc] at state
    simp at state
    omega

  refine finishPair u (u/10^g) h8 j8 (fun t h => digits t (by omega)) ?_
  intro t tl tu
  have tg : t ≤ g := by omega
  have lin := bnd t (by omega) tg
  rw [reader_as_linear rz rs hv tg] at lin
  have la : scan (147*(u%10^t)) t = scan (147*u) t := by
    rw [← reader_mod rz rs (147*_) t,Nat.mul_mod_mod,reader_mod rz rs]
  have ra : scan (147*(u/10^g%10^t)+135+21*(u%10^t)^2) t = scan (v/10^g) t := by
    rw [← reader_mod rz rs (v/10^g) t,offset tg hv hc,reader_mod rz rs]
  obtain ⟨a,b,ha,hb,lo,hi⟩ := win (g+t) (by omega)
  obtain ⟨lower,upper⟩ := reader_top rz rs u (g+t) t (by omega)
  have hm : 100*10^t ≤ (10:ℕ)^g := by
    change 10^2*10^t ≤ (10:ℕ)^g
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pair := near (by positivity) hm (pow_add 10 g t) lower upper
    (reader_bound rz rs u (g+t)) ha hb lo hi
  rw [reader_split rz rs u g t, reader_split rz rs v g t] at pair
  have ec := congrArg (fun x => x*(10^t)^2) he
  dsimp only [good]
  rw [reader_mod rz rs u t,la,reader_mod rz rs (u/10^g) t,ra]
  refine ⟨by omega,by omega,?_,?_⟩ <;> linarith only [pair.1,pair.2,ec]
