import OMAStatements.S_mo_477709
import Mathlib

open OMA.S_mo_477709 Finset Function
namespace BK
variable {r : ℕ}

lemma sf (f : Fin r → ℤ) : sumFin r f = ∑ i, f i := by
  induction r with
  | zero => rfl
  | succ _ ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

@[simp] lemma s_upd (i : Fin r) u (S : ExtIdx r) : setExt i u S = update S i u :=
  funext fun k => by by_cases h : k = i <;> simp [setExt, h]

@[simp] lemma d_upd (i : Fin r) (a : PolyIdx r) : decPoly i a = update a i (a i - 1) :=
  funext fun k => by by_cases h : k = i <;> simp [decPoly, h]

@[simp] lemma i_upd (i : Fin r) (a : PolyIdx r) : incPoly i a = update a i (a i + 1) :=
  funext fun k => by by_cases h : k = i <;> simp [incPoly, h]

lemma kc (S : ExtIdx r) b :
    koszulCount r S b = ∑ i : Fin r, if i.val < b ∧ S i then 1 else 0 := by
  induction r with
  | zero => rfl
  | succ _ ih => rw [koszulCount, ih, Fin.sum_univ_castSucc]; simp [Fin.last]

lemma ks_set (S : ExtIdx r) (i j : Fin r) :
    koszulSign j (setExt i true S) =
    if i < j ∧ S i = false then -koszulSign j S else koszulSign j S := by
  have a : koszulCount r (setExt i true S) j.val =
      koszulCount r S j.val + if i < j ∧ S i = false then 1 else 0 := by
    rw [kc, kc,
      ← sum_erase_add _ (fun k : Fin r => if k.val < j.val ∧ setExt i true S k then 1 else 0) (mem_univ i),
      ← sum_erase_add _ (fun k : Fin r => if k.val < j.val ∧ S k then 1 else 0) (mem_univ i)]
    rw [show (∑ k ∈ univ.erase i, if k.val < j.val ∧ setExt i true S k then 1 else 0) =
      ∑ k ∈ univ.erase i, if k.val < j.val ∧ S k then 1 else 0 from
      sum_congr rfl fun k hk => by simp [(mem_erase.mp hk).1]]
    simp only [s_upd, update_self, Fin.lt_def]
    cases S i <;> by_cases i.val < j.val <;> simp_all
  simp only [koszulSign, a]; split_ifs <;> omega

lemma ks_one (S : ExtIdx r) (i : Fin r) (h : ∀ j < i, S j = false) : koszulSign i S = 1 := by
  rw [koszulSign, kc, sum_eq_zero fun j _ => by
    split_ifs with b; exact absurd b.2 (by simp [h j b.1]); rfl]; rfl

def term (c : BKChain r) a S (i : Fin r) :=
  if S i = false ∧ 1 ≤ a i then koszulSign i S * c (decPoly i a) (setExt i true S) else 0

lemma diff (c : BKChain r) a S : borelDiff c a S = ∑ i, term c a S i := by
  simp [borelDiff, sf, term]

def pair (c : BKChain r) a S (i j : Fin r) := term (fun b T => term c b T j) a S i

lemma anti (c : BKChain r) a S (i j : Fin r) : pair c a S i j = -pair c a S j i := by
  suffices ∀ {i j}, i < j → pair c a S i j = -pair c a S j i by
    rcases lt_trichotomy i j with h | rfl | h
    · exact this h
    · simp [pair, term, setExt]
    · rw [this h, neg_neg]
  intro i j h
  by_cases s : S i = false
  · simp only [pair, term]
    rw [ks_set S i j, ks_set S j i]
    simp only [h, s, and_self, if_true, not_lt.mpr h.le, false_and, if_false,
      s_upd, d_upd, update_of_ne h.ne, update_of_ne h.ne']
    rw [update_comm h.ne, update_comm h.ne]
    split_ifs <;> ring
  · simp [pair, term, s, update_of_ne h.ne]

lemma square r (c : BKChain r) : borelDiff (borelDiff c) = bkZero := by
  funext a S
  have e : borelDiff (borelDiff c) a S = ∑ i, ∑ j, pair c a S i j := by
    rw [diff]; exact sum_congr rfl fun i _ => by simp only [pair, term, diff]; split <;> simp [mul_sum]
  have z : ∑ i, ∑ j, pair c a S i j = -(∑ i, ∑ j, pair c a S i j) := by
    conv_rhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [anti c a S j i, neg_neg]
  change borelDiff (borelDiff c) a S = 0; omega

lemma spec (a : PolyIdx r) (S : ExtIdx r) m (hm : m ≤ r) :
    match firstActiveAux a S m hm with
    | none => ∀ j : Fin r, j.val < m → (decide (a j > 0) || S j) = false
    | some i => i.val < m ∧ (decide (a i > 0) || S i) = true ∧
        ∀ j < i, (decide (a j > 0) || S j) = false := by
  induction m with
  | zero => simp [firstActiveAux]
  | succ n ih =>
    specialize ih (by omega); rw [firstActiveAux]
    cases h : firstActiveAux a S n (by omega) with
    | some i => rw [h] at ih; exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | none =>
      rw [h] at ih; dsimp; split_ifs with h'
      · exact ⟨Nat.lt_succ_self n, h', fun j hj => ih j hj⟩
      · intro j hj; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l | l
        · exact ih j l
        · rw [show j = ⟨n, hm⟩ from Fin.ext l]; exact Bool.eq_false_iff.mpr h'

lemma same (a : PolyIdx r) (S : ExtIdx r) (i : Fin r) (p : 1 ≤ a i) :
    firstActive r (decPoly i a) (setExt i true S) = firstActive r a S := by
  have E (j : Fin r) : (decide (decPoly i a j > 0) || setExt i true S j) = (decide (a j > 0) || S j) := by
    by_cases h : j = i
    · subst h; simp [setExt]; exact .inl p
    · simp [setExt, decPoly, h]
  suffices ∀ m hm, firstActiveAux (decPoly i a) (setExt i true S) m hm =
      firstActiveAux a S m hm from this r le_rfl
  intro m hm; induction m with
  | zero => rfl
  | succ _ ih => rw [firstActiveAux, firstActiveAux, ih]; simp only [E]

lemma hom r (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) :
    (isZeroBasis a S → bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = 0) ∧
    (¬isZeroBasis a S → bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = c a S) := by
  have H := spec a S r le_rfl
  cases F : firstActiveAux a S r le_rfl with
  | none =>
    rw [F] at H; have z (j : Fin r) : a j = 0 ∧ S j = false := by simpa using H j j.isLt
    simp [show isZeroBasis a S from ⟨fun j => (z j).1, fun j => (z j).2⟩,
      bkAdd, diff, term, borelHomotopy, firstActive, F, fun j => (z j).1]
  | some i =>
    rw [F] at H
    have f : firstActive r a S = some i := F
    have sm j (hj : j < i) : a j = 0 ∧ S j = false := by simpa using H.2.2 j hj
    have A : 0 < a i ∨ S i = true := by simpa using H.2.1
    refine ⟨fun z => absurd A (by simp [z.1 i, z.2 i]), fun _ => ?_⟩
    simp only [bkAdd, diff, borelHomotopy, f]
    cases s : S i
    · have p : 1 ≤ a i := A.resolve_right (by simp [s])
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [sum_eq_single i]
      · simp only [term, s, p, and_self, if_true, ks_one S i fun j hj => (sm j hj).2, one_mul]
        rw [borelHomotopy, same a S i p, f]
        simp only [s_upd, d_upd, i_upd, update_self, update_idem, ↓reduceIte,
          Nat.sub_add_cancel p, update_eq_self]
        rw [← s, update_eq_self]
      · intro j _ hj; simp only [term]; split_ifs with b
        · rw [borelHomotopy, same a S j b.2, f]; simp [update_of_ne hj.symm, s]
        · rfl
      · simp
    · simp only [↓reduceIte, ← sum_add_distrib]
      rw [sum_eq_single i]
      · have v := ks_one (setExt i false S) i fun j hj => by simp [update_of_ne hj.ne, (sm j hj).2]
        rw [s_upd] at v
        simp only [term, s, Bool.true_eq_false, false_and, ↓reduceIte, zero_add,
          s_upd, d_upd, i_upd, update_self, update_idem, Nat.add_sub_cancel, update_eq_self,
          show 1 ≤ a i + 1 by omega, and_self, v, one_mul]
        rw [← s, update_eq_self]
      · intro j _ hj
        simp only [term, show setExt i false S j = S j by simp [update_of_ne hj],
          show incPoly i a j = a j by simp [update_of_ne hj]]
        split_ifs with b
        · have l : i < j := lt_of_not_ge fun g => by have := (sm j (lt_of_le_of_ne g hj)).1; omega
          have v := ks_set (setExt i false S) i j
          simp [l, update_idem, show update S i true = S by rw [← s, update_eq_self]] at v
          rw [borelHomotopy, same a S j b.2, f]
          simp [update_of_ne hj.symm, update_of_ne hj, s, v, update_comm hj]
        · simp
      · simp

lemma sh_swap (f g : ℕ → ℤ) e w :
    ∑ a ∈ range (w + 1), f a * (if e ≤ w - a then g (w - a - e) else 0) =
    ∑ a ∈ range (w + 1), (if e ≤ a then f (a - e) else 0) * g (w - a) := by
  simp_rw [mul_ite, ite_mul, mul_zero, zero_mul, ← sum_filter]
  exact sum_nbij (· + e) (fun a ha => by simp_all; omega) (fun _ _ _ _ => Nat.add_right_cancel)
    (fun b hb => ⟨b - e, by simp_all; omega, by simp_all⟩)
    (fun a _ => by simp only [Nat.add_sub_cancel]; congr 2; omega)

lemma pb_rec d (p : ℕ → ℕ) a :
    (polyBettiStep d p a : ℤ) - (if d + 1 ≤ a then (polyBettiStep d p (a - (d + 1)) : ℤ) else 0) = p a := by
  cases a with
  | zero => simp [polyBettiStep]
  | succ a =>
    rw [polyBettiStep]
    by_cases h : d + 1 ≤ a + 1 <;> simp [h, show a + 1 - (d + 1) = a - d by omega]

lemma conv m (D : Fin m → ℕ) w : borelConv m D w = if w = 0 then 1 else 0 := by
  have E n (f : ℕ → ℤ) : sumNatRange n f = ∑ i ∈ range (n + 1), f i := by
    induction n with
    | zero => simp [sumNatRange]
    | succ n ih => rw [sumNatRange, ih, sum_range_succ _ (n + 1)]
  simp only [borelConv, E]
  induction m generalizing w with
  | zero =>
    rw [sum_eq_single 0 (fun _ _ h => by simp [polyBetti, h]) (by simp)]
    simp [polyBetti, extEulerCoeff]
  | succ _ ih =>
    simp only [polyBetti, extEulerCoeff, ge_iff_le, mul_sub, sum_sub_distrib, sh_swap]
    simp_rw [← sum_sub_distrib, ← sub_mul, pb_rec]
    exact ih _ w

variable {R N : ℕ}

lemma padSum (hr : r ≤ R) {f : Fin R → ℕ} {g : Fin r → ℕ}
    (e : ∀ i, f (i.castLE hr) = g i) (z : ∀ j, r ≤ j.val → f j = 0) :
    sumFinNat R f = sumFinNat r g := by
  induction R, hr using Nat.le_induction with
  | base => exact congrArg _ (funext e)
  | succ _ h ih => rw [sumFinNat, z _ h, add_zero]; exact ih e fun j hj => z j.castSucc hj

lemma le_sfn (f : Fin R → ℕ) (j : Fin R) : f j ≤ sumFinNat R f := by
  induction R with
  | zero => exact j.elim0
  | succ _ ih =>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact (ih (fun i => f i.castSucc) k).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

lemma rates (hr : r ≤ R) (D : Fin r → ℕ) (E : Fin R → ℕ)
    (e : ∀ i, E (i.castLE hr) = D i) (z : ∀ j, r ≤ j.val → E j > N) :
    (∀ q, extBetti r D q ≤ extBetti R E q) ∧ (∀ q ≤ N, extBetti R E q = extBetti r D q) ∧
    (∀ p, polyBetti r D p ≤ polyBetti R E p) ∧ (∀ p ≤ N + 1, polyBetti R E p = polyBetti r D p) := by
  induction R, hr using Nat.le_induction with
  | base => simp [show E = D from funext e]
  | succ n h ih =>
    obtain ⟨a, b, c, d⟩ := ih _ e fun j hj => z j.castSucc hj
    have := z ⟨n, Nat.lt_succ_self n⟩ h
    exact ⟨fun q => (a q).trans (by rw [extBetti]; omega),
      fun q hq => by rw [extBetti, if_neg (by omega), add_zero, b q hq],
      fun p => (c p).trans (by rw [polyBetti]; cases p <;> rw [polyBettiStep]; split <;> omega),
      fun p hp => by rw [polyBetti]; cases p <;> rw [polyBettiStep]; exact d 0 hp; rw [if_neg (by omega)]; exact d _ hp⟩

lemma st (hr : r ≤ R) (D : Fin r → ℕ) (E : Fin R → ℕ)
    (e : ∀ i, E (i.castLE hr) = D i) (z : ∀ j, r ≤ j.val → E j > N) :
    (∀ q ≤ N, extBetti R E q = extBetti r D q) ∧ (∀ p ≤ N + 1, polyBetti R E p = polyBetti r D p) :=
  let h := rates hr D E e z; ⟨h.2.1, h.2.2.2⟩

lemma inj (hr : r ≤ R) {α : Type} (d : α) (f g : Fin r → α)
    (h : (fun j : Fin R => if hj : j.val < r then f ⟨j.val, hj⟩ else d) =
         (fun j : Fin R => if hj : j.val < r then g ⟨j.val, hj⟩ else d)) : f = g :=
  funext fun i => by simpa [i.isLt] using congrFun h (i.castLE hr)

end BK
open BK

theorem OMA.solution : type_of% @OMA.S_mo_477709.main := by
  refine ⟨square, hom, ?_, conv, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro r c h a S z
    have E : borelHomotopy (borelDiff c) a S = 0 := by rw [h]; unfold borelHomotopy; split <;> simp [bkZero]
    simpa [bkAdd, E] using (hom r c a S).2 z
  · intro r R N hr D E e z
    refine ⟨inj hr false,
      fun _ => padSum hr (fun i => by simp [inclExt, Fin.castLE, i.isLt, e]) fun _ hj => by simp [inclExt, not_lt.mpr hj],
      fun S h => ⟨fun i => S (i.castLE hr), funext fun j => by
        by_cases hj : j.val < r
        · simp [inclExt, hj]
        · have := z j (le_of_not_gt hj)
          have b := (le_sfn (fun i => if S i then E i else 0) j).trans h
          cases s : S j <;> simp [inclExt, hj, s] at b ⊢; omega⟩,
      inj hr 0,
      fun _ => padSum hr (fun i => by simp [inclPoly, Fin.castLE, i.isLt, e]) fun _ hj => by simp [inclPoly, not_lt.mpr hj],
      fun a h => ⟨fun i => a (i.castLE hr), funext fun j => by
        by_cases hj : j.val < r
        · simp [inclPoly, hj]
        · have := z j (le_of_not_gt hj)
          have b := (le_sfn (fun i => a i * (E i + 1)) j).trans h
          simp [inclPoly, hj]
          by_contra hn; have := Nat.mul_le_mul_right (E j + 1) (show 1 ≤ a j by omega); omega⟩,
      rates hr D E e z⟩
  · exact fun _ _ _ hr hn => st hr _ _ (fun _ => rfl) fun _ hj => by dsimp [unitaryDeg]; omega
  · exact fun _ _ _ hr hn => st hr _ _ (fun _ => rfl) fun _ hj => by dsimp [symplecticDeg]; omega
  · exact fun _ _ _ hr _ _ e z => st hr _ _ (fun i => congrArg (2 * · + 1) (e i)) z
