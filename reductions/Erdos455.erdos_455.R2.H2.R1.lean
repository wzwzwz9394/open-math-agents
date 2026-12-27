import OMAReductions.R_Erdos455_erdos_455_R2

-- Reduction Erdos455.erdos_455.R2.H2.R1 of step Erdos455.erdos_455.R2.H2
-- Credit: @para1lel

/-! Repeated gaps can be discarded when testing density. A gap occurring at least
`8*L` times is divisible by two distinct primes above `L`. The resulting quadratic
tail estimate controls all multiplicities uniformly in the prefix length. -/

namespace OMA.R_Erdos455_erdos_455_R2_H2_R1
open Finset

private theorem grow {q : ℕ → ℕ} (hq : StrictMono q)
    (hd : Monotone (fun i => q (i+1)-q i)) (k j : ℕ) :
    j * (q (k+1)-q k) ≤ q (k+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hd (Nat.le_add_right k j)
    have he : q (k+j) < q ((k+j)+1) := hq (Nat.lt_succ_self (k+j))
    rw [Nat.succ_mul]
    dsimp at h
    change j * (q (k+1)-q k) + (q (k+1)-q k) ≤ q ((k+j)+1)
    omega

/-- Uniform estimate relating the length of any bounded-gap prefix to the number of distinct gaps. -/
def H1 : Prop := ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n+1)-q n ≤ q (n+2)-q (n+1)) →
    ∀ D M R : ℕ, 1 ≤ R → (∀ i < M, q (i+1)-q i ≤ D) →
      R*M ≤ 8*R^2 * ((range M).image fun i => q (i+1)-q i).card + 32*D

/-- Only distinct gap values in a prefix need to have zero density. -/
def H2 : Prop := ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n+1)-q n ≤ q (n+2)-q (n+1)) →
    ∀ A : ℕ, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ M : ℕ, (∀ i < M, q (i+1)-q i ≤ D) →
      A * ((range M).image fun i => q (i+1)-q i).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R2.H2 := by
  intro bound sparse q hq hp K
  let L := 4*(K+1)
  let R := 256*L
  have hL : 0 < L := by dsimp [L]; omega
  have hR : 0 < R := by dsimp [R]; omega
  obtain ⟨D₀,hD⟩ := sparse q hq hp (L*(64*R))
  refine ⟨max D₀ 4,fun n hn => ?_⟩
  let k := n/2
  have hkn : k ≤ n := Nat.div_le_self ..
  have hd : Monotone (fun i => q (i+1)-q i) := monotone_nat_of_le_succ fun i => (hp i).2
  have hsize : L*n < q (k+1)-q k := by
    by_contra! hh
    have hall : ∀ i < k, q (i+1)-q i ≤ L*n := fun i hi => (hd hi.le).trans hh
    let c := ((range k).image fun i => q (i+1)-q i).card
    have hlow : D₀ ≤ L*n := (le_max_left ..).trans (hn.trans (Nat.le_mul_of_pos_left n hL))
    have hc : L*(64*R)*c ≤ L*n := hD _ hlow _ hall
    rw [Nat.mul_assoc] at hc
    have hc' := Nat.le_of_mul_le_mul_left hc hL
    have hsum : R*k ≤ 8*R^2*c+32*(L*n) := bound q hq hp _ _ R hR hall
    have hscale := Nat.mul_le_mul_left R hc'
    have he : 256*(L*n)=R*n := by dsimp [R]; ring
    have hh' : R*(4*k) ≤ R*n := by nlinarith only [hsum,hscale,he]
    have hk := Nat.le_of_mul_le_mul_left hh' hR
    dsimp [k] at hk
    omega
  have htail : n ≤ 2*(n-k) := by dsimp [k]; omega
  have hg := grow hq hd k (n-k)
  rw [Nat.add_sub_of_le hkn] at hg
  apply le_trans _ hg
  calc
    K*n^2 ≤ K*n*(2*(n-k)) := by rw [pow_two,← Nat.mul_assoc]; gcongr
    _ ≤ (n-k)*(L*n) := by dsimp [L]; nlinarith only [Nat.zero_le ((n-k)*n)]
    _ ≤ _ := Nat.mul_le_mul_left _ hsize.le

end OMA.R_Erdos455_erdos_455_R2_H2_R1
