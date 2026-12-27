import OMAStatements.S_mo_452597
import Mathlib

namespace OMA_H_S
open OMA.S_mo_452597

variable {G X I A B C : Type} [Group G] [MulAction G X] [MulAction G I] [AddCommGroup A] [DistribMulAction G A]
    [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C]

lemma cap_single (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) (l : List I) (e : X → B) :
    cap mu n f (Finsupp.single l e) = if n < l.length then Finsupp.single (l.drop n) (mulBy mu (f (l.take (n+1))) e) else 0 := by
  rw [cap, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

lemma bd_single {M : Type} [AddCommGroup M] (l : List I) (e : X → M) :
    bd (Finsupp.single l e) = if l.length ≤ 1 then 0 else ∑ i ∈ Finset.range l.length, (-1 : ℤ)^i • Finsupp.single (l.eraseIdx i) e := by
  rw [bd, Finsupp.liftAddHom_apply_single]
  split_ifs <;> simp

lemma L1 {α : Type} (l : List α) {n i : ℕ} (h : i < n+1) : (l.eraseIdx i).drop n = l.drop (n+1) :=
  List.ext_getElem? fun k => by grind
lemma L2 {α : Type} (l : List α) {n i : ℕ} (h : i < n+1) : (l.eraseIdx i).take (n+1) = (l.take (n+2)).eraseIdx i :=
  List.ext_getElem? fun k => by grind
lemma L3 {α : Type} (l : List α) (n j : ℕ) : (l.eraseIdx (n+1+j)).drop n = (l.drop n).eraseIdx (j+1) :=
  List.ext_getElem? fun k => by grind
lemma L4 {α : Type} (l : List α) (n : ℕ) : (l.take (n+2)).eraseIdx (n+1) = l.take (n+1) :=
  List.ext_getElem? fun k => by grind

lemma ident (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) (c : List I →₀ (X → B)) :
    bd (cap mu n f c) = (-1 : ℤ) ^ n • (cap mu n f (bd c) - cap mu (n + 1) (dc f) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_sub, smul_add]; abel
  | single l e =>
    rcases Nat.lt_or_ge l.length (n+2) with h | h
    · have h1 : bd (cap mu n f (Finsupp.single l e)) = 0 := by
        rw [cap_single]; split_ifs <;> simp [bd_single, show l.length - n ≤ 1 by omega]
      have h3 : cap mu n f (bd (Finsupp.single l e)) = 0 := by
        rw [bd_single]
        split_ifs
        · simp
        · rw [map_sum]
          exact Finset.sum_eq_zero fun i hi => by
            rw [map_zsmul, cap_single, if_neg (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)]; omega), smul_zero]
      rw [h1, h3, cap_single, if_neg (by omega)]; simp
    · obtain ⟨t, ht⟩ : ∃ t, l.length = (n+1) + t := ⟨l.length - (n+1), by omega⟩
      rw [cap_single, if_pos (by omega), cap_single, if_pos (by omega), bd_single, bd_single,
        if_neg (by rw [List.length_drop]; omega), if_neg (by omega), map_sum]
      have e1 : (l.drop n).length = t + 1 := by rw [List.length_drop]; omega
      rw [e1, ht, Finset.sum_range_add _ (n+1) t, Finset.sum_range_succ']
      have a : ∀ i ∈ Finset.range (n+1), cap mu n f ((-1 : ℤ)^i • Finsupp.single (l.eraseIdx i) e)
          = (-1 : ℤ)^i • Finsupp.single (l.drop (n+1)) (mulBy mu (f ((l.take (n+2)).eraseIdx i)) e) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [map_zsmul, cap_single, if_pos (by rw [List.length_eraseIdx_of_lt (by omega)]; omega), L1 l hi, L2 l hi]
      have b : ∀ j ∈ Finset.range t, cap mu n f ((-1 : ℤ)^(n+1+j) • Finsupp.single (l.eraseIdx (n+1+j)) e)
          = (-1 : ℤ)^n • ((-1 : ℤ)^(j+1) • Finsupp.single ((l.drop n).eraseIdx (j+1)) (mulBy mu (f (l.take (n+1))) e)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [map_zsmul, cap_single, if_pos (by rw [List.length_eraseIdx_of_lt (by omega)]; omega), L3,
          List.take_eraseIdx_eq_take_of_le _ _ _ (by omega), smul_smul, ← pow_add, show n + (j+1) = n+1+j by omega]
      rw [Finset.sum_congr rfl a, Finset.sum_congr rfl b]
      have d : mulBy mu (dc f (l.take (n+2))) e = (∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i • mulBy mu (f ((l.take (n+2)).eraseIdx i)) e)
          + (-1 : ℤ)^(n+1) • mulBy mu (f (l.take (n+1))) e := by
        have len : (l.take (n+2)).length = n+2 := by rw [List.length_take]; omega
        rw [show dc f (l.take (n+2)) = _ from if_neg (by omega), len, Finset.sum_range_succ, L4]
        funext x
        simp [mulBy, Finset.sum_apply, map_sum, map_zsmul]
      have ds : Finsupp.single (l.drop (n+1)) (mulBy mu (dc f (l.take (n+2))) e)
          = (∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i • Finsupp.single (l.drop (n+1)) (mulBy mu (f ((l.take (n+2)).eraseIdx i)) e))
          + (-1 : ℤ)^(n+1) • Finsupp.single (l.drop (n+1)) (mulBy mu (f (l.take (n+1))) e) := by
        rw [d, Finsupp.single_add, Finsupp.single_finsetSum]
        simp only [Finsupp.smul_single]
      rw [show n+1+1 = n+2 from rfl, ds, List.eraseIdx_zero, List.tail_drop, pow_zero, one_smul, ← Finset.smul_sum,
        add_sub_add_left_eq_sub, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add, ← smul_add, smul_smul, ← pow_add,
        Even.neg_one_pow ⟨n, rfl⟩, one_smul]

lemma inter_sub {U : I → Set X} {l m : List I} (h : m ⊆ l) : inter U l ⊆ inter U m :=
  fun _ hx i hi => hx i (h hi)

variable (D : Setting G X I A B C)

lemma capCongr (n : ℕ) (f f' : List I → X → A) (c) {r : ℕ} (hc : c ∈ Chain D.U D.E r)
    (h : ∀ l : List I, l.length = n+1 → ∀ x ∈ inter D.U l, f l x = f' l x) : cap D.mu n f c = cap D.mu n f' c := by
  rw [← Finsupp.sum_single c, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [cap_single, cap_single]
  split_ifs <;> try rfl
  congr 1
  funext x
  show D.mu (f (l.take (n+1)) x) (c l x) = D.mu (f' (l.take (n+1)) x) (c l x)
  by_cases hx : x ∈ inter D.U l
  · rw [h _ (by rw [List.length_take]; omega) x (inter_sub (List.take_subset _ _) hx)]
  · rw [D.E_supp _ _ (hc l).1 x hx]; simp

lemma capChain (n s : ℕ) {r : ℕ} {f : List I → X → A} (hf : f ∈ Coch G D.U D.F n) {c} (hc : c ∈ Chain D.U D.E r)
    (hr : r - n = s) : cap D.mu n f c ∈ Chain D.U D.E' s := by
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine sum_mem fun l _ => ?_
  dsimp only
  rw [cap_single]
  split_ifs with h
  swap
  · exact zero_mem _
  intro m
  classical
  rw [Finsupp.single_apply]
  split_ifs with hm
  swap
  · exact ⟨zero_mem _, fun _ => rfl⟩
  subst hm
  by_cases hl : l.length = r+1
  swap
  · rw [(hc l).2 hl, map_zero]; exact ⟨zero_mem _, fun _ => rfl⟩
  refine ⟨?_, fun h' => absurd (show (l.drop n).length = s+1 by rw [List.length_drop]; omega) h'⟩
  have len : (l.take (n+1)).length = n+1 := by rw [List.length_take]; omega
  exact D.E'_ext _ _ (inter_sub (List.drop_subset _ _))
    (D.mu_mem _ _ (D.F_res _ _ (inter_sub (List.take_subset _ _)) (hf _ len).1) _ (hc l).1)

lemma capCoinv (n s : ℕ) {r : ℕ} {f : List I → X → A} (hf : f ∈ Coch G D.U D.F n) {b} (hb : b ∈ Coinv G D.U D.E r)
    (hr : r - n = s) : cap D.mu n f b ∈ Coinv G D.U D.E' s := by
  suffices Coinv G D.U D.E r ≤ (Coinv G D.U D.E' s).comap (cap D.mu n f) from this hb
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨g, c, hc, rfl⟩
  refine AddSubgroup.subset_closure ⟨g, cap D.mu n f c, capChain D n s hf hc hr, ?_⟩
  rw [map_sub]
  congr 1
  have g1 : ∀ {N : Type} [AddCommGroup N] [DistribMulAction G N] (l : List I) (e : X → N),
      gc G g (Finsupp.single l e) = Finsupp.single (l.map (g • ·)) (tw g e) := by
    intro N _ _ l e
    simp [gc]
  have : ∀ l, cap D.mu n f (gc G g (Finsupp.single l (c l))) = gc G g (cap D.mu n f (Finsupp.single l (c l))) := by
    intro l
    rw [g1, cap_single, cap_single, List.length_map]
    split_ifs with H
    · rw [g1, List.map_drop, ← List.map_take]
      congr 1
      funext x
      show D.mu (f ((l.take (n+1)).map (g • ·)) x) (g • c l (g⁻¹ • x)) = g • D.mu (f (l.take (n+1)) (g⁻¹ • x)) (c l (g⁻¹ • x))
      by_cases hx : x ∈ inter D.U ((l.take (n+1)).map (g • ·))
      · rw [(hf _ (by rw [List.length_take]; omega)).2 g x hx]
        exact D.mu_smul _ _ _
      · simp [D.E_supp _ _ (hc l).1 _ fun h => hx (List.forall_mem_map.2 fun j hj => by
          rw [D.U_smul, Set.mem_smul_set_iff_inv_smul_mem]; exact h j (List.mem_of_mem_take hj))]
    · simp
  rw [← Finsupp.sum_single c]
  simp only [map_finsuppSum]
  exact Finsupp.sum_congr fun l _ => this l

lemma capAdd (n : ℕ) (f f' : List I → X → A) (c : List I →₀ (X → B)) :
    cap D.mu n (f+f') c = cap D.mu n f c + cap D.mu n f' c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single l e =>
    rw [cap_single, cap_single, cap_single]
    split_ifs
    · rw [← Finsupp.single_add]; congr 1; funext x; simp [mulBy]
    · simp

lemma capZero (n : ℕ) (c : List I →₀ (X → B)) : cap D.mu n (0 : List I → X → A) c = 0 := by
  simpa using capAdd D n 0 0 c

lemma capZ (n s : ℕ) (f : Zc G D.U D.F n) (c : Zh G D.U D.E (n+s)) : cap D.mu n f.1 c.1 ∈ Zh G D.U D.E' s := by
  refine AddSubgroup.mem_inf.2 ⟨capChain D n s f.2.1 c.2.1 (by omega), ?_⟩
  rw [AddSubgroup.mem_comap, ident, capCongr D (n+1) _ 0 c.1 c.2.1 f.2.2, capZero, sub_zero]
  exact zsmul_mem (capCoinv D n _ f.2.1 c.2.2 (by omega)) _

end OMA_H_S

open OMA.S_mo_452597 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_452597.main := by
  intro G X I A B C _ _ _ _ _ _ _ _ _ D n
  refine ⟨ident D.mu n, fun s => ?_⟩
  have qk : ∀ (f : Zc G D.U D.F n) c, c ∈ Bh G D.U D.E (n+s) → cap D.mu n f.1 c ∈ Bh G D.U D.E' s := by
    intro f c hc
    obtain ⟨_, ⟨w, hw, rfl⟩, k, hk, rfl⟩ := AddSubgroup.mem_sup.1 hc
    rw [map_add]
    refine add_mem (AddSubgroup.mem_sup_left ⟨(-1 : ℤ)^n • cap D.mu n f.1 w,
      zsmul_mem (capChain D n (s+1) f.2.1 hw (by omega)) _, ?_⟩) (AddSubgroup.mem_sup_right (capCoinv D n s f.2.1 hk (by omega)))
    rw [map_zsmul, ident, capCongr D (n+1) _ 0 w hw f.2.2, capZero, sub_zero, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨n, rfl⟩, one_smul]
  have rk : ∀ (f : Zc G D.U D.F n), f.1 ∈ Bc G D.U D.F n → ∀ c : Zh G D.U D.E (n+s), cap D.mu n f.1 c.1 ∈ Bh G D.U D.E' s := by
    rintro f ⟨h, h1, h2⟩ c
    rw [capCongr D n f.1 (dc h) c.1 c.2.1 h2]
    cases n with
    | zero =>
      rw [capCongr D 0 (dc h) 0 c.1 c.2.1 (fun l hl x _ => by simp [dc, hl]), capZero]
      exact zero_mem _
    | succ m =>
      have e : cap D.mu (m+1) (dc h) c.1 = cap D.mu m h (bd c.1) - (-1 : ℤ)^m • bd (cap D.mu m h c.1) := by
        rw [ident, smul_smul, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_smul]; abel
      rw [e]
      refine sub_mem (AddSubgroup.mem_sup_right (capCoinv D m s (h1 m rfl) c.2.2 (by omega)))
        (zsmul_mem (AddSubgroup.mem_sup_left ?_) _)
      exact ⟨_, capChain D m (s+1) (h1 m rfl) c.2.1 (by omega), rfl⟩
  let Q (f : Zc G D.U D.F n) : Hh G D.U D.E (n+s) →+ Hh G D.U D.E' s :=
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (((cap D.mu n f.1).comp (Zh G D.U D.E (n+s)).subtype).codRestrict
      _ (capZ D n s f))) fun c hc => (QuotientAddGroup.eq_zero_iff _).2 (qk f c hc)
  refine ⟨fun a c => Quotient.liftOn' a (fun f => Q f c) fun f f' h => ?_, fun a a' c => ?_, fun a c c' => ?_,
    fun f c => ⟨capZ D n s f c, rfl⟩⟩
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine QuotientAddGroup.eq.2 ?_
    show -(cap D.mu n f.1 c.1) + cap D.mu n f'.1 c.1 ∈ Bh G D.U D.E' s
    rw [← add_neg_cancel_left f f', AddSubgroup.coe_add, capAdd, neg_add_cancel_left]
    exact rk (-f + f') (QuotientAddGroup.leftRel_apply.1 h :) c
  · induction a using QuotientAddGroup.induction_on
    induction a' using QuotientAddGroup.induction_on
    induction c using QuotientAddGroup.induction_on
    exact congrArg QuotientAddGroup.mk (Subtype.ext (capAdd D n _ _ _))
  · induction a using QuotientAddGroup.induction_on
    exact map_add (Q _) c c'
