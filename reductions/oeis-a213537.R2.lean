import OMAStatements.S_oeis_a213537

/-!
A large first difference forces a full collision in Joseph Benstock's recurrence.
The lower envelope, parity argument and quiet-window test below adapt @Mapika's
merged A213536.R1 to the indexing of A213537. The new converse uses the
integer quotient of the current value by its jump. At odd steps this quotient
is at least five, and at even steps a quotient below four must equal two.
-/
namespace OMA.R_oeis_a213537_R2
open OMA.S_oeis_a213537

private abbrev raw := b
private def arg (k : ℕ) := if k % 2 = 0 then k+7 else k+3
private abbrev jump := d

private theorem step (k : ℕ) : raw (k+1) = raw k + jump k := by
  have h : b k ≤ b (k+1) := by rw [b]; omega
  change b (k+1) = b k + (b (k+1) - b k)
  omega

private theorem as_gcd (k : ℕ) : jump k = Nat.gcd (arg k) (raw k) := by
  simp [jump,d,b,arg,raw]; split <;> simp_all
private theorem when_hit {j : ℕ} (hp : j%2=0) (e : raw j = 2*j+14) :
    jump j=j+7 := by
  rw [as_gcd]
  unfold arg
  rw [if_pos hp,e,show 2*j+14 = (j+7)*2 by omega,Nat.gcd_mul_right_right]
private theorem invariant (j : ℕ) : 2*j+14 ≤ raw j ∧ raw j%2 = j%2 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have pos : 0 < arg j := by unfold arg; split <;> omega
    have posd : 0 < jump j := (as_gcd j) ▸ Nat.gcd_pos_of_pos_left _ pos
    have od : jump j % 2 = 1 := by
      by_contra h
      have dvd : 2 ∣ jump j := Nat.dvd_of_mod_eq_zero (by omega)
      by_cases he : j%2=0
      · have hd := ((as_gcd j) ▸ dvd).trans (Nat.gcd_dvd_left (arg j) (raw j))
        simp [arg, he] at hd
        omega
      · have hd := ((as_gcd j) ▸ dvd).trans (Nat.gcd_dvd_right (arg j) (raw j))
        omega
    by_cases eq : raw j=2*j+14
    · have dj := when_hit (by omega) eq
      rw [step,dj,eq]
      omega
    · rw [step]
      omega


private theorem jump_odd (k : ℕ) : jump k % 2 = 1 := by
  have h := (invariant k).2
  have h' := (invariant (k+1)).2
  rw [step] at h'
  omega

/-- At an odd step the current term is at least five times the difference. -/
theorem five_mul_jump_le {k : ℕ} (hk : k%2=1) : 5*d k ≤ b k := by
  have lo := (invariant k).1
  have par := (invariant k).2
  have dj := jump_odd k
  obtain ⟨m,hm⟩ := (as_gcd k) ▸ Nat.gcd_dvd_left (arg k) (raw k)
  obtain ⟨n,hn⟩ := (as_gcd k) ▸ Nat.gcd_dvd_right (arg k) (raw k)
  have ar : arg k = k+3 := if_neg (by omega)
  rw [ar] at hm
  have two : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all <;> omega
  have four : 4 * jump k < raw k := by
    have := Nat.mul_le_mul_left (jump k) two
    omega
  by_contra! bad
  have n5 : n < 5 := by
    by_contra! nh
    have := Nat.mul_le_mul_left (jump k) nh
    change raw k < 5 * jump k at bad
    omega
  interval_cases n <;> simp_all <;> omega

/-- A jump exceeding one quarter of the current term identifies a full collision. -/
theorem full_of_large {k : ℕ} (large : b k < 4*d k) : b k = 2*k+14 := by
  by_cases even : k%2=0
  · have lo := (invariant k).1
    have par := (invariant k).2
    have dj := jump_odd k
    have ar : arg k = k+7 := if_pos even
    have hle := Nat.gcd_le_left (raw k) (show 0 < arg k by omega)
    rw [← as_gcd,ar] at hle
    obtain ⟨n,hn⟩ := (as_gcd k) ▸ Nat.gcd_dvd_right (arg k) (raw k)
    have n4 : n < 4 := by
      by_contra! nh
      have := Nat.mul_le_mul_left (jump k) nh
      change raw k < 4 * jump k at large
      omega
    change raw k = 2*k+14
    interval_cases n <;> simp_all <;> omega
  · have := five_mul_jump_le (k:=k) (by omega)
    omega
private theorem offset {j t : ℕ} (ht : t ≤ j)
    (ones : ∀ i, t ≤ i → i < j → jump i=1) : raw j = raw t + (j-t) := by
  induction j, ht using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have prev := ih (fun k hk hki => ones k hk (by omega))
    rw [step,prev,ones i hi (by omega)]
    omega

private theorem odd_shift {q : ℕ} (prime : q.Prime) (odd : q%2=1) :
    ∃ r : ℕ, 0<r ∧ r≤2*q ∧ r%2=1 ∧ q ∣ r+8 := by
  by_cases h : 9 ≤ q
  · exact ⟨q-8,by omega,by omega,by omega,by rw [show q-8+8=q by omega]⟩
  · have q2 := prime.two_le
    have cases : q=3 ∨ q=5 ∨ q=7 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨1,by decide,by decide,by decide,by decide⟩
    · exact ⟨7,by decide,by decide,by decide,by decide⟩
    · exact ⟨13,by decide,by decide,by decide,by decide⟩

private theorem local_test {j : ℕ} (hit : raw j=2*j+14) (width : 2*(j+11).sqrt ≤ j)
    (ones : ∀ t, j ≤ t+2*(j+11).sqrt → t<j → jump t=1) :
    (j+7).Prime ∧ (j+11).Prime := by
  have even := (invariant j).2
  have j0 : j%2=0 := by omega
  have impossible (q t : ℕ) (hp : q.Prime) (lo : j≤t+2*(j+11).sqrt) (hi : t<j)
      (qa : q ∣ arg t) (qo : q ∣ raw t - arg t) : False := by
    have le : arg t ≤ raw t := by
      have b := (invariant t).1
      unfold arg; split <;> omega
    have qr := Nat.dvd_add qa qo
    rw [show arg t+(raw t-arg t)=raw t by omega] at qr
    have g := Nat.dvd_gcd qa qr
    rw [← as_gcd t] at g
    rw [ones t lo hi] at g
    exact hp.not_dvd_one g
  have aff (t : ℕ) (lo : j≤t+2*(j+11).sqrt) (hi : t≤j) : raw t=t+j+14 := by
    have h := offset hi (fun i hti hij => ones i (by omega) hij)
    omega
  constructor <;> by_contra hn
  · let q := (j+7).minFac
    have hp : q.Prime := Nat.minFac_prime (by omega)
    have hq : q ∣ j+7 := Nat.minFac_dvd _
    have sq := Nat.minFac_sq_le_self (by omega : 0<j+7) hn
    have qb : q≤(j+11).sqrt := Nat.le_sqrt.mpr (by dsimp [q]; nlinarith)
    have qp := hp.pos
    let t := j-2*q
    have lo : j≤t+2*(j+11).sqrt := by dsimp [t]; omega
    have hi : t<j := by dsimp [t]; omega
    have eq : t+2*q=j := by dsimp [t]; omega
    have ar : arg t=t+7 := if_pos (by omega)
    apply impossible q t hp lo hi
    · rw [ar,show t+7=(j+7)-2*q by omega]
      exact Nat.dvd_sub hq (dvd_mul_left _ _)
    · rw [aff t lo hi.le,ar,show t+j+14-(t+7)=j+7 by omega]
      exact hq
  · let q := (j+11).minFac
    have hp : q.Prime := Nat.minFac_prime (by omega)
    have hq : q ∣ j+11 := Nat.minFac_dvd _
    have sq := Nat.minFac_sq_le_self (by omega : 0<j+11) hn
    have qb : q≤(j+11).sqrt := Nat.le_sqrt.mpr (by dsimp [q]; nlinarith)
    have odd : q%2=1 := hp.eq_two_or_odd.resolve_left (fun e => by rw [e] at hq; omega)
    obtain ⟨r,rp,rb,ro,rd⟩ := odd_shift hp odd
    let t := j-r
    have lo : j≤t+2*(j+11).sqrt := by dsimp [t]; omega
    have hi : t<j := by dsimp [t]; omega
    have eq : t+r=j := by dsimp [t]; omega
    have ar : arg t=t+3 := if_neg (by omega)
    apply impossible q t hp lo hi
    · rw [ar,show t+3=(j+11)-(r+8) by omega]
      exact Nat.dvd_sub hq rd
    · rw [aff t lo hi.le,ar,show t+j+14-(t+3)=j+11 by omega]
      exact hq


/-- Every later record consumes more than one quarter of the current term. -/
def H1 : Prop := ∀ k : ℕ, 10 ≤ k → (∀ i < k, d i < d k) → b k < 4*d k

/-- Before every later full collision the preceding square-root window is quiet. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k → b k = 2*k+14 →
    ∀ t : ℕ, k ≤ t+2*(k+11).sqrt → t < k → d t=1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213537.main := by
  intro large quiet v hv
  obtain ⟨k,rfl,record⟩ := hv
  by_cases early : k < 10
  · have prev := record 0
    interval_cases k <;> first | decide +kernel | exact False.elim (by have := prev (by decide); contradiction)
  · have hk : 10 ≤ k := by omega
    have hit := full_of_large (large k hk record)
    have sq := Nat.sqrt_le' (k+11)
    have width : 2*(k+11).sqrt ≤ k := by nlinarith
    have test := local_test hit width (quiet k hk hit)
    have even := (invariant k).2
    change b k % 2 = k%2 at even
    rw [hit] at even
    have dj := when_hit (by omega : k%2=0) hit
    change d k = k+7 at dj
    rw [dj]
    exact test

end OMA.R_oeis_a213537_R2
