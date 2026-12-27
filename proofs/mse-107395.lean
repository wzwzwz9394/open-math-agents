import OMAStatements.S_mse_107395
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.Pi

-- Problem: mse-107395
-- Upstream: formal-conjectures statements/mse-107395.lean:0 (declaration OMA.S_mse_107395.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://math.stackexchange.com/questions/107395 (Alexander Chervov)
-- Construction due to R. W. Hamming (1950).
-- Compare Ghady Azar and Fady Alajaji, On the Equivalence Between Maximum
-- Likelihood and Minimum Distance Decoding for Binary Contagion and
-- Queue-Based Channels with Memory, Lemma 2 (strict ordering there).
-- Here ties are allowed and the individual one-bit probabilities are equal.
-- Crux: only a received word equal to its re-encoding can score above q.
-- There is at most one such word per message. Perfect decoding saturates both bounds.

open OMA.S_mse_107395

namespace ShortBlocks

lemma col (i : Label) : syndrome (flipAt i) = i := by
  by_cases h : i = 0
  · subst i
    have hz : flipAt 0 = 0 := by
      funext j
      simp [flipAt, j.property]
    simp [hz, syndrome]
  let j : Position := ⟨i,h⟩
  unfold syndrome
  rw [Finset.sum_eq_single j]
  · simp [j, flipAt]
  · intro l _ hl
    have hne : l.val ≠ i := fun e => hl (Subtype.ext e)
    simp [flipAt,hne]
  · simp

lemma plus (x y : Word) : syndrome (x + y) = syndrome x + syndrome y := by
  simp only [syndrome, Pi.add_apply, add_smul, Finset.sum_add_distrib]

def decode (y : Word) : Message :=
  ⟨correct y, by
    have h := plus (correct y) (flipAt (syndrome y))
    rw [show correct y + flipAt (syndrome y) = y from sub_add_cancel _ _, col] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)⟩

lemma col_add (m : Message) (i : Label) : syndrome (m.val + flipAt i) = i := by
  rw [plus,m.property,col,zero_add]

lemma recover (m : Message) (i : Label) : decode (m.val + flipAt i) = m := by
  apply Subtype.ext
  change correct _ = _
  rw [correct,col_add,add_sub_cancel_right]

def pack : Message × Label ≃ Word where
  toFun z := z.1.val + flipAt z.2
  invFun y := (decode y,syndrome y)
  left_inv _z := Prod.ext (recover _ _) (col_add _ _)
  right_inv y := sub_add_cancel y (flipAt (syndrome y))

lemma sizeLab : Fintype.card Label = 64 := by
  unfold Label
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  norm_num

lemma sizePos : Fintype.card Position = 63 := by
  change Fintype.card {i : Label // ¬ i = 0} = _
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,sizeLab]

lemma sizeM : Fintype.card Message = 2^57 := by
  have h := Fintype.card_congr pack
  rw [Fintype.card_prod,sizeLab,show Fintype.card Word = 2^63 by
    unfold Word
    rw [Fintype.card_fun,ZMod.card,sizePos]] at h
  omega

lemma sizeW : Fintype.card Word = 2^63 := by
  unfold Word
  rw [Fintype.card_fun,ZMod.card,sizePos]

lemma exactScore (w : Word → ℝ) (q : ℝ) (hs : ∀ i, i ≠ 0 → w (flipAt i) = q) :
    success w Subtype.val decode = w 0 + 63 * q := by
  have oneBlock : ∑ i : Label, w (flipAt i) = w 0 + 63 * q := by
    have hz : flipAt 0 = 0 := by
      funext j
      simp [flipAt,j.property]
    have h : ∀ i, w (flipAt i) = q + if i = 0 then w 0 - q else 0 := by
      intro i
      by_cases hi : i = 0
      · rw [hi,hz,if_pos rfl]
        ring
      rw [hs i hi,if_neg hi,add_zero]
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      sizeLab, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  unfold success
  rw [← Equiv.sum_comp pack, Fintype.sum_prod_type]
  have hw (m : Message) (i : Label) : pack (m,i) - (decode (pack (m,i))).val = flipAt i := by
    change m.val + flipAt i - (decode (m.val + flipAt i)).val = _
    rw [recover,add_sub_cancel_left]
  simp only [hw,oneBlock,Finset.sum_const,Finset.card_univ,sizeM,nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma belowTotal {α : Type} [Fintype α] (f : α → ℝ)
    (hf : ∀ i ∈ Finset.univ, 0 ≤ f i) (j : α) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum hf (Finset.mem_univ j)

lemma bound (w : Word → ℝ) (q : ℝ) (hq : q ≤ w 0) (hn : ∀ e, e ≠ 0 → w e ≤ q)
    (E : Message → Word) (D : Word → Message) :
    success w E D ≤ w 0 + 63 * q := by
  have point (y : Word) :
      w (y - E (D y)) ≤ q + ∑ m : Message, if y = E m then w 0 - q else 0 := by
    have hpos (m : Message) (_ : m ∈ Finset.univ) :
        (0 : ℝ) ≤ if y = E m then w 0 - q else 0 := by
      split
      · exact sub_nonneg.mpr hq
      · exact le_rfl
    by_cases h : y = E (D y)
    · rw [sub_eq_zero.mpr h]
      have hsum := belowTotal (fun m : Message => if y = E m then w 0 - q else 0) hpos (D y)
      rw [if_pos h] at hsum
      exact (sub_le_iff_le_add'.mp hsum)
    exact (hn _ (sub_ne_zero.mpr h)).trans (le_add_of_nonneg_right (Finset.sum_nonneg hpos))
  unfold success
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 57)).mpr
  refine (Finset.sum_le_sum (fun y _ => point y)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    sizeM,sizeW,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end ShortBlocks

open ShortBlocks

theorem OMA.solution : type_of% @OMA.S_mse_107395.main := by
  refine ⟨sizePos,⟨Fintype.equivOfCardEq ?_⟩,decode,fun _ => rfl,recover,?_⟩
  · unfold Payload
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,sizeM]
  · intro w q _ _ hq hn hs
    exact ⟨exactScore w q hs,fun E D => (bound w q hq hn E D).trans_eq (exactScore w q hs).symm⟩
