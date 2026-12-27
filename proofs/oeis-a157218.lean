import OMAStatements.S_oeis_a157218

-- The certificate is the product of the 86 divisors in the earlier proof.
-- For every admissible residual, its gcd with this product is a proper divisor.
private def D : ℕ :=
  12834464384155136317968236713550760086089808160147435201429800552221147269091116955325543283962189940177178302973918159489610120707815560792883156751127379556451300287099772575895318037923077796623516850604555454416475425169167127358691942712598780181150032027833445

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a157218.main) := λ h ↦ by
  obtain ⟨p, x, y, hp, hr, hx, hy, he⟩ := h 445466268731 ⟨222733134365, rfl⟩ (by decide)
  have check : ∀ i : Fin 39, ∀ j : Fin 36, 0 < i.val → 0 < j.val →
      let q := 445466268731 - 2^i.val - 7*2^j.val
      q % 6 = 1 → 1 < q.gcd D ∧ q.gcd D < q := by decide +kernel
  have hy' : 7 * 2^y ≤ 445466268731 := he ▸ Nat.le_add_left _ _
  have ly : 2^y < 2^36 := (Nat.mul_lt_mul_left (by decide : 0 < 7)).mp
    (hy'.trans_lt (by decide))
  have lx : 2^x < 2^39 := by omega
  have t := check ⟨x,(Nat.pow_lt_pow_iff_right one_lt_two).mp lx⟩
    ⟨y,(Nat.pow_lt_pow_iff_right one_lt_two).mp ly⟩ hx hy
  dsimp only at t
  rw [show 445466268731 - 2^x - 7*2^y = p by omega] at t
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left _ D) (t hr).1 (t hr).2 hp
