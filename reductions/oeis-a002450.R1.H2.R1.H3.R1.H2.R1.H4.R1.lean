import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1

/-!
Split H4 at n = 301.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1_H4_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → n % 2 = 1 → n % 16384 ∈ ([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ) →
    (0x4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5dfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfa82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aecfffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbffffff0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42eb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbb8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0aefffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfa0b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b229c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515816d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf : ℕ).testBit (([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → n % 2 = 1 → n % 16384 ∈ ([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ) →
    (0x4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5dfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfa82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aecfffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbffffff0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42eb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbb8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0aefffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfa0b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b229c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515816d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf : ℕ).testBit (([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 301
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1_H4_R1
