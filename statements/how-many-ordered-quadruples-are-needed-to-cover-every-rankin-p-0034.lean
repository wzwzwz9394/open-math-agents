import Mathlib

/-!
# Property O 的四元组数量下界
原题见 https://lefttosolve.com/p/how-many-ordered-quadruples-are-needed-to-cover-every-rankin-p-0034

将任意 n 元顶点集编号为 Fin n。嵌入指定四个互异顶点及其顺序，
range 给出底集。排列 r 把顶点映到名次，严格递增只要求相对次序。
-/

namespace OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034

/-- 底集互异且覆盖全部排名的有序四元组族至少有 25 个成员。 -/
theorem main :
    ∀ (n : ℕ) (E : Finset (Fin 4 ↪ Fin n)),
      Set.InjOn (fun e : Fin 4 ↪ Fin n => Set.range e) (↑E) →
      (∀ r : Equiv.Perm (Fin n), ∃ e ∈ E, StrictMono (r ∘ e)) →
      25 ≤ E.card := by sorry

end OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034
