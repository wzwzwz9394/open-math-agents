import OMAReductions.R_oeis_a067843_R1_H1_R2_H2_R1

namespace A067843Search

open OMA.R_oeis_a067843_R1_H1_R2_H2_R1

private def limit : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id (fun r next m => next (m * (2*m*(r+1))))

private def lowerProd (s : List ℕ) := (s.map (fun p => p-1)).prod

private lemma prod_info (s : List ℕ) (hs : ∀ p ∈ s, 5 ≤ p) :
    0 < s.prod ∧ lowerProd s ≤ s.prod := by
  induction s with
  | nil => simp [lowerProd]
  | cons p s ih =>
    have hp := hs p (by simp)
    obtain ⟨hpos,hle⟩ := ih (fun q hq => hs q (by simp [hq]))
    change 0 < p * s.prod ∧ (p-1)*lowerProd s ≤ p*s.prod
    exact ⟨Nat.mul_pos (by omega) hpos, Nat.mul_le_mul (by omega) hle⟩

/-- Bound the loss from replacing every q by q-1 using the least remaining prime. -/
private lemma loss (p : ℕ) (s : List ℕ) (hs : ∀ q ∈ s, 5 ≤ q ∧ p ≤ q) :
    p*s.prod ≤ p*lowerProd s + s.length*s.prod := by
  induction s with
  | nil => simp [lowerProd]
  | cons x s ih =>
    obtain ⟨hx,hpx⟩ := hs x (by simp)
    have rest := fun q hq => hs q (List.mem_cons_of_mem x hq)
    have tailLoss := ih rest
    have F := (prod_info s (fun q hq => (rest q hq).1)).2
    have cov := Nat.mul_le_mul hpx F
    have sub : x-1+1=x := by omega
    change p*(x*s.prod) ≤ p*((x-1)*lowerProd s)+(s.length+1)*(x*s.prod)
    calc
      _ = x*(p*s.prod) := by ring
      _ ≤ x*(p*lowerProd s+s.length*s.prod) := Nat.mul_le_mul_left x tailLoss
      _ = p*((x-1)*lowerProd s)+p*lowerProd s+s.length*(x*s.prod) := by
        have split := congrArg (fun t => t*(p*lowerProd s)) sub
        nlinarith only [split]
      _ ≤ _ := by nlinarith only [cov]

private lemma bound_aux (s : List ℕ) (A B M : ℕ) (hM : A ≤ M)
    (hA : A = 1 ∧ B = 2 ∨ 4 ≤ A) (hB : B ≤ 2*A)
    (hs : ∀ q ∈ s, 5 ≤ q) (order : s.Pairwise (· ≤ ·))
    (eq : A*s.prod = B*lowerProd s+3) : A*s.prod ≤ limit s.length M := by
  induction s generalizing A B M with
  | nil => simpa [limit] using hM
  | cons p s ih =>
    have hp := hs p (by simp)
    have tail := fun q hq => hs q (List.mem_cons_of_mem p hq)
    have sorted := List.pairwise_cons.mp order
    obtain ⟨pos,F⟩ := prod_info s tail
    have strict : lowerProd (p::s) < (p::s).prod := by
      change (p-1)*lowerProd s < p*s.prod
      exact (Nat.mul_le_mul_left _ F).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) pos)
    have excess : A+1 ≤ B := by
      rcases hA with h | h
      · omega
      · by_contra! bad
        have le := Nat.mul_le_mul_right (lowerProd (p::s)) (show B ≤ A by omega)
        have gap := Nat.mul_le_mul_left A (show lowerProd (p::s)+1 ≤ (p::s).prod by omega)
        linarith
    have cover := loss p (p::s) (by
      intro q hq
      exact ⟨hs q hq, by rcases List.mem_cons.mp hq with rfl | ht; exact le_rfl; exact sorted.1 q ht⟩)
    have balance : (B*p)*(p::s).prod ≤ (A*p + B*(p::s).length)*(p::s).prod := by
      have a := Nat.mul_le_mul_left B cover
      have b := Nat.mul_le_mul_left p (show B*lowerProd (p::s) ≤ A*(p::s).prod by omega)
      nlinarith only [a,b]
    have prodpos := (prod_info (p::s) hs).1
    have cancel := Nat.le_of_mul_le_mul_right balance prodpos
    have exp := Nat.mul_le_mul_right p excess
    have step : p ≤ 2*M*(s.length+1) := by
      have pb : p ≤ B*(p::s).length := by linarith
      have upper := Nat.mul_le_mul_right (p::s).length (hB.trans (Nat.mul_le_mul_left 2 hM))
      exact pb.trans upper
    have An : 4 ≤ A*p := by
      have hapos : 1 ≤ A := by rcases hA with h|h <;> omega
      have := Nat.mul_le_mul_right p hapos
      omega
    have Bn : B*(p-1) ≤ 2*(A*p) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul hB (show p-1≤p by omega)
    have eqn : (A*p)*s.prod = (B*(p-1))*lowerProd s+3 := by
      change A*(p*s.prod) = B*((p-1)*lowerProd s)+3 at eq
      simpa [Nat.mul_assoc] using eq
    exact (Nat.mul_assoc A p s.prod).symm.le.trans
      (ih (A*p) (B*(p-1)) (M*(2*M*(s.length+1))) (Nat.mul_le_mul hM step)
        (Or.inr An) Bn tail sorted.2 eqn)

theorem bounded {N : ℕ} (sq : Squarefree N) (lo : ∀ p ∈ N.primeFactors, 5 ≤ p)
    (eq : N = 2*N.totient+3) : N ≤ limit N.primeFactors.card 1 := by
  let s := N.primeFactors.sort (· ≤ ·)
  have perm := N.primeFactors.sort_perm_toList (· ≤ ·)
  have prod : s.prod = N := perm.prod_eq.trans
    ((Finset.prod_toList N.primeFactors).trans (Nat.prod_primeFactors_of_squarefree sq))
  have lower : lowerProd s = N.totient := (perm.map (fun p => p-1)).prod_eq.trans
    ((N.primeFactors.prod_map_toList _).trans
      (OMA.R_oeis_a067843_R1_H1_R2.totient_eq_prod_of_squarefree sq).symm)
  have h := bound_aux s 1 2 1 le_rfl (Or.inl ⟨rfl,rfl⟩) (by decide)
    (fun q hq => lo q ((N.primeFactors.mem_sort (· ≤ ·)).mp hq)) (N.primeFactors.pairwise_sort _)
    (by simpa [prod,lower] using eq)
  rw [one_mul,prod] at h
  simpa [s] using h

end A067843Search
theorem OMA.solution : OMA.R_oeis_a067843_R1_H1_R2_H2_R1.H2 := fun _ => A067843Search.bounded
