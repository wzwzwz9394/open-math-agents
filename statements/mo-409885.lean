import Mathlib

namespace OMA.S_mo_409885

open NumberField MeasureTheory
open scoped NumberField.AdeleRing ENNReal

/-- 对无限个分裂乘法群的乘积，取有限子乘积的逆极限拓扑。
其数域有理点在 adelic 点中不离散，adelic 群没有紧邻域，
且对非空开集赋正值的左不变 Borel 测度在每个非空开集上都取无穷大。 -/
theorem main :
    ∀ (K ι : Type) [Field K] [NumberField K] [Infinite ι],
      let G := ι → (𝔸[K])ˣ
      let principal : (ι → Kˣ) → G :=
        fun x i => Units.map (algebraMap K 𝔸[K]).toMonoidHom (x i)
      letI : MeasurableSpace G := borel G
      ¬ IsDiscrete (Set.range principal) ∧
      ¬ WeaklyLocallyCompactSpace G ∧
      ∀ (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure],
        ∀ U : Set G, IsOpen U → U.Nonempty → μ U = ∞ := by sorry

end OMA.S_mo_409885
