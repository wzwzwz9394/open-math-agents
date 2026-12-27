import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A witness for every numerator in [71, 371]. The certificate only needs
nine bits per denominator. A bounded evaluation returns none on exhaustion,
so the fuel bound is never assumed sufficient. -/

open OMA.S_oeis_a336344

private def steps : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _+1, _, 0 => some 0
  | t+1, a, b+1 => (steps t (b+1) (a % (b+1))).map Nat.succ

private theorem correct (t a b d : ℕ) (h : steps t a b = some d) : cfLen a b = d := by
  induction t generalizing a b d with
  | zero => simp [steps] at h
  | succ t ih =>
    cases b with
    | zero => simpa [cfLen] using (show 0 = d by simpa [steps] using h)
    | succ b =>
      cases e : steps t (b+1) (a % (b+1)) with
      | none => simp [steps, e] at h
      | some v =>
        have hv : v+1 = d := by simpa [steps, e] using h
        rw [cfLen, ih _ _ v e, hv]

private def denoms : ℕ := 0x80887c460523818060a0881486080682c2203028540e260681c2606018883e0b0282476080480c0a0b1a84c120d0b8140608128442e29088442603118140e26068280e05018285608058380a070880c0e09058441208098180643138342e10028c446030f87c1205088501a06018801a101884c36050580c820711814120a05818060b028881607098341a030c8341e0802880c206018b80a220985c2e080380c6e0c0e8343e1f05818061403814760903828320306828160d0a81c0a06018584e082083c3a250680c0a230882c321c0281806161081c3e050a82c1203088341e290481c22050181c1e0a068141a0a0880c0e0c0281c1e412481806080b82c3e10028342e030e8240a08048240e0601814320f1785c42130d80c0e1b048140e08128180605068286e07078440a030e82c22190483462060182c0a160e8241e0b0280c52071a8441a051281806110a8443207

private def valid (n : ℕ) : Bool :=
  let k := (denoms >>> (9 * (n-71))) % 512
  match steps 32 n k with
  | none => false
  | some d => decide (1 ≤ k ∧ k ≤ n ∧ n.gcd k = 1 ∧ steps 32 (n^2) (k^2) = some (2*d))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem checked : (List.range' 71 301).all valid = true := by
  decide +kernel

private theorem fullInterval (n : ℕ) (lo : 71 ≤ n) (hi : n ≤ 371) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.gcd k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  have mem : n ∈ List.range' 71 301 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked n mem
  let k := (denoms >>> (9 * (n-71))) % 512
  unfold valid at h
  dsimp only at h
  cases he : steps 32 n k with
  | none =>
    unfold k at he
    simp [he] at h
  | some d =>
    have hd := correct _ _ _ _ he
    have hv : 1 ≤ k ∧ k ≤ n ∧ n.gcd k = 1 ∧ steps 32 (n^2) (k^2) = some (2*d) := by
      unfold k at he ⊢
      simpa only [he, decide_eq_true_eq] using h
    obtain ⟨hl, hu, cop, hs⟩ := hv
    exact ⟨k, hl, hu, cop, by rw [hd]; exact correct _ _ _ _ hs⟩

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n lo hi
  intros
  exact fullInterval n lo hi
