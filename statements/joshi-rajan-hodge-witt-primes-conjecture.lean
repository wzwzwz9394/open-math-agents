import Mathlib

namespace OMA.S_joshi_rajan_hodge_witt_primes_conjecture

open NumberField

/-- 在有限域上取 Frobenius 迹，点数包含无穷远点。 -/
noncomputable def frobeniusTrace {R : Type} [CommRing R] (E : WeierstrassCurve R) : ℤ :=
  (Nat.card R : ℤ) + 1 - Nat.card E.toAffine.Point

/-- 椭圆曲线乘积的 Hodge–Witt 数值判据。
对数域上的有限族整 Weierstrass 模型，若至多一个因子的 j 不属于 {0, 1728}，
则有无穷多个共同良约化的素理想，使至多一个因子的 Frobenius 迹被剩余特征整除。
这对应于乘积的 p-rank 至少为维数减一。 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (E : Fin n → WeierstrassCurve (𝓞 K)),
      (∀ i, (E i).Δ ≠ 0) →
      {i | (E i).c₄ ≠ 0 ∧ (E i).c₆ ≠ 0}.Subsingleton →
      {P : Ideal (𝓞 K) | P.IsMaximal ∧
        (∀ i, ((E i).map (Ideal.Quotient.mk P)).IsElliptic) ∧
        {i | (ringChar (𝓞 K ⧸ P) : ℤ) ∣
          frobeniusTrace ((E i).map (Ideal.Quotient.mk P))}.Subsingleton}.Infinite := by sorry

end OMA.S_joshi_rajan_hodge_witt_primes_conjecture
