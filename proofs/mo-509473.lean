import OMAStatements.S_mo_509473
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_509473
universe u
variable {G : Type u} [Group G]

theorem map_ratio {m n : ℕ} (f : BarObj G n) (α : Fin (m + 1) → Fin (n + 1)) (hα : Monotone α)
    (a b : Fin (m + 1)) :
    ((barMap ⟨α, hα⟩ f).1 a)⁻¹ * (barMap ⟨α, hα⟩ f).1 b = (f.1 (α a))⁻¹ * f.1 (α b) := by
  simp [barMap, mul_assoc]

theorem symm_ratio {n : ℕ} (g : Fin n → G) (k : ℕ) (hk : k < n) (a b : Fin (n + 1))
    (ha : a.1 = k) (hb : b.1 = k + 1) :
    (((barEquiv G n).symm g).1 a)⁻¹ * ((barEquiv G n).symm g).1 b = g ⟨k, hk⟩ := by
  show (prefixProdAux g a)⁻¹ * prefixProdAux g b = _
  rw [ha, hb]
  simp [prefixProdAux, hk]

theorem sA_val {n : ℕ} (i : Fin (n + 1)) (c : Fin n) :
    (i.succAbove c).1 = if c.1 < i.1 then c.1 else c.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem pA_val {n : ℕ} (i : Fin n) (c : Fin (n + 1)) :
    (i.predAbove c).1 = if c.1 ≤ i.1 then c.1 else c.1 - 1 := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp <;> omega

theorem face_ratio {n : ℕ} (i : Fin (n + 2)) (f : BarObj G (n + 1)) (a b : Fin (n + 1)) :
    ((barFace i f).1 a)⁻¹ * (barFace i f).1 b =
      (f.1 (i.succAbove a))⁻¹ * f.1 (i.succAbove b) :=
  map_ratio f _ _ _ _

theorem uniq {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 2)) (s t : BarObj G (n + 1))
    (h : ∀ i, i ≠ k → barFace i s = barFace i t) : s = t := by
  have key : ∀ b, (s.1 k)⁻¹ * s.1 b = (t.1 k)⁻¹ * t.1 b := fun b => by
    obtain ⟨i, hk, hb⟩ := Fin.exists_ne_and_ne_of_two_lt k b (by omega)
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hk.symm
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb.symm
    rw [← face_ratio, ← face_ratio, h i hk]
  have := key 0
  simp [s.2, t.2] at this
  exact Subtype.ext (funext fun b => by simpa [this] using key b)

theorem compat {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 2))
    (F : ∀ i : Fin (n + 2), i ≠ k → BarObj G n) (hF : IsBarHorn k F)
    (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) (hij : i < j) (a b a' b' : Fin (n + 1)) :
    i.succAbove a = j.succAbove a' → i.succAbove b = j.succAbove b' →
    ((F i hi).1 a)⁻¹ * (F i hi).1 b = ((F j hj).1 a')⁻¹ * (F j hj).1 b' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hF i j hi hj hij
  dsimp only at h
  have lift : ∀ a a' : Fin (m + 2), i.succAbove a = j.succAbove a' →
      ∃ c : Fin (m + 1), (⟨i.1, by omega⟩ : Fin (m + 2)).succAbove c = a' ∧
        (⟨j.1 - 1, by omega⟩ : Fin (m + 2)).succAbove c = a := by
    intro a a' h
    replace h := congrArg Fin.val h
    refine ⟨⟨if a'.1 < i.1 then a'.1 else a'.1 - 1, ?_⟩, Fin.ext ?_, Fin.ext ?_⟩ <;>
      simp only [sA_val] at h ⊢ <;> split_ifs at h ⊢ <;> omega
  intro ha hb
  obtain ⟨c, rfl, rfl⟩ := lift a a' ha
  obtain ⟨d, rfl, rfl⟩ := lift b b' hb
  rw [← face_ratio, ← face_ratio, h]

theorem filler {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 2))
    (F : ∀ i : Fin (n + 2), i ≠ k → BarObj G n) (hF : IsBarHorn k F) :
    ∃ s : BarObj G (n + 1), ∀ i (hi : i ≠ k), barFace i s = F i hi := by
  have ex : ∀ b, ∃ t, ∀ i (hi : i ≠ k) a' b',
      i.succAbove a' = k → i.succAbove b' = b → ((F i hi).1 a')⁻¹ * (F i hi).1 b' = t := by
    intro b
    obtain ⟨i, hk, hb⟩ := Fin.exists_ne_and_ne_of_two_lt k b (by omega)
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hk.symm
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hb.symm
    refine ⟨((F i hk).1 a')⁻¹ * (F i hk).1 b', fun j hj a'' b'' ha hb => ?_⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact (compat hn k F hF i j hk hj h _ _ _ _ (ha'.trans ha.symm) (hb'.trans hb.symm)).symm
    · rw [Fin.succAbove_right_injective (ha.trans ha'.symm),
        Fin.succAbove_right_injective (hb.trans hb'.symm)]
    · exact compat hn k F hF j i hj hk h _ _ _ _ (ha.trans ha'.symm) (hb.trans hb'.symm)
  choose t ht using ex
  refine ⟨⟨fun b => (t 0)⁻¹ * t b, by simp⟩, fun i hi => Subtype.ext (funext fun c => ?_)⟩
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hi.symm
  change ((t 0)⁻¹ * t (i.succAbove 0))⁻¹ * ((t 0)⁻¹ * t (i.succAbove c)) = _
  rw [← ht _ i hi a' 0 ha' rfl, ← ht _ i hi a' c ha' rfl, (F i hi).2]
  group

theorem edge_ext (x y : BarObj G 1) : x = y ↔ x.1 1 = y.1 1 :=
  ⟨fun h => h ▸ rfl, fun h => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨x.2.trans y.2.symm, h⟩))⟩

theorem mulSpec (x y z : BarObj G 1) : LoopMulSpec x y z ↔ z.1 1 = x.1 1 * y.1 1 :=
  ⟨fun ⟨s, h2, h0, h1⟩ => h1 ▸ h2 ▸ h0 ▸ (mul_mul_inv_mul_cancel _ _ _).symm, fun h =>
    ⟨⟨![1, x.1 1, z.1 1], rfl⟩, (edge_ext _ _).2 (show (1 : G)⁻¹ * x.1 1 = _ by simp),
      (edge_ext _ _).2 (show (x.1 1)⁻¹ * z.1 1 = _ by simp [h]),
      (edge_ext _ _).2 (show (1 : G)⁻¹ * z.1 1 = _ by simp)⟩⟩

theorem homot (x y : BarObj G 1) : LoopHomotopic x y ↔ x = y := by
  rw [edge_ext, eq_comm, ← mul_one (x.1 1)]
  exact (exists_congr fun _ => and_congr_right' and_comm).trans (mulSpec x (barBase G 1) y)

def edgeEquiv : BarObj G 1 ≃ G where
  toFun x := x.1 1
  invFun g := ⟨![1, g], rfl⟩
  left_inv x := (edge_ext _ _).2 rfl
  right_inv g := rfl

end OMA_Helpers

open OMA.S_mo_509473 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_509473.main := by
  intro G _
  refine ⟨fun n g j => ?_, fun n g j => ?_, fun n i g j _ _ => ?_, fun n i g j => ?_,
    fun x y => Subtype.ext (funext (Fin.forall_fin_one.2 (x.2.trans y.2.symm))),
    fun n k F hn hF => (filler hn k F hF).elim fun s hs =>
      ⟨s, hs, fun t ht => uniq hn k t s fun i hi => (ht i hi).trans (hs i hi).symm⟩,
    ⟨edgeEquiv, homot, mulSpec, rfl⟩,
    fun n hn x y => Subtype.ext (uniq hn 0 _ _ fun i _ => (x.2 i).trans (y.2 i).symm)⟩
  all_goals refine (map_ratio _ _ _ _ _).trans ?_
  any_goals split_ifs with h2 h3
  on_goal 4 => rw [← mul_mul_inv_mul_cancel _ (((barEquiv G _).symm g).1 j.succ.castSucc)]; congr 1
  on_goal 8 => simp [Fin.ext h3]
  all_goals apply symm_ratio <;> simp only [Fin.succAbove_zero_apply, sA_val, pA_val,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last] <;> split_ifs <;> omega
