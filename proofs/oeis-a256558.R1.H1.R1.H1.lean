import OMAReductions.R_oeis_a256558_R1_H1_R1
import Mathlib

private theorem primeCheck (x : ℕ) (lo : 45 < x) (hi : x ≤ 2000) :
    x.Prime ↔ x.gcd (Nat.factorial 45) = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  · intro hc
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, ?_⟩
    intro d hd hd' dvd
    have hs : x.sqrt < 45 := Nat.sqrt_lt.mpr (by omega)
    have h := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
    omega

private def good (n k : ℕ) : Bool :=
  (n.gcd (Nat.factorial 45) == 1) || ((n-1).gcd (Nat.factorial 45) == 1) ||
  (decide (1 ≤ k) && decide (k ≤ 51) && ((n-k*(k+1)/4).gcd (Nat.factorial 45) == 1))

private def witness (i : ℕ) : ℕ :=
  (0xc90001080c600014e1060d00001110d00003093084c82c72c74862861501090c90000006c72c77064c614f10f0c90000006c92874c83462c71481060c70001060d600011f0c70002862881481070c70002861471060c60000000c70000000c90001080ce0007112862d01491100c80003472cf4c630e14710e0c60001481100c70002c62c81511070cf0002891481080c70007063061481060c70000000ce0001090df0006892873087062871481060c70001060c70001060ce0001090c60001481070c70002c614f1080d00000002865081481070c70003061501060df0000000d0000489289508488287347a864c61481060c70000000ce00010e0c900048828e2c77092862881491070c80002871471060c60001080c60000001060c70000c60000001090cf0000d000048e2862cf1461110c70000c60001461090c70000c60001491060c80001070d00000ce00010f0c70004c6cce14710e0c60001481100c70002c628f1481090c70002862871481060c70001060c70000c60000000c700000028e1481090c7000a863071471060c60001060c90000000c60001481060c70001060d00000c90000000ce0004c93063481561070d90002a81561090df0004d14c72994866c91471080c60001481060c70001060d00001100cf0002ce30f68e28e2cfac92902884893072c85462c71471060c60001080c90000002862871461060c80000c70000000c60001080c60000001060d00000c900000028e3474892c630814e1070cf0002911481090c70004862c71471060c60001080c60000001060d70001100c80000c70004c63091471080c60001481060c70001060c80001070cf0002911471090c60001481070c70002c615010f0ce00000028e3084892872c87063471481060c70001060c90001080c60001481060c70001060c70001060cf0000d10000000d00004c92c72c87062871471060c60001080c70000002861481090c70000002871471060c60001080c70000002c61471170c60000001110c80000c7000a86307156106 >>> (6*i)) &&& 63

private def checks (n : ℕ) : Bool :=
  match n with
  | 0 => true
  | i + 1 => good (1001+i) (witness i) && checks i

private theorem checked : checks 1000 = true := by decide +kernel

private theorem table (n i : ℕ) (hi : i < n) (h : checks n = true) :
    good (1001+i) (witness i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checks, Bool.and_eq_true] at h
    by_cases hr : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

theorem OMA.solution : OMA.R_oeis_a256558_R1_H1_R1.H1 := by
  intro n hlo hhi hn hn'
  let i : Fin 1000 := ⟨n-1001, by omega⟩
  have hc := table 1000 i.val i.isLt checked
  rw [show 1001 + i.val = n by dsimp [i]; omega] at hc
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hk,hk'⟩,hp⟩ := hc.resolve_left (not_or.mpr ⟨ (mt (primeCheck n (by omega) hhi).mpr hn),
    (mt (primeCheck (n-1) (by omega) (by omega)).mpr hn')⟩)
  let k := witness i.val
  change 1 ≤ k at hk
  change k ≤ 51 at hk'
  change (n-k*(k+1)/4).gcd (Nat.factorial 45) = 1 at hp
  have bound : k*(k+1) ≤ 51*52 := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨_,k,(primeCheck _ (by omega) (by omega)).mpr hp,hk,by omega⟩
