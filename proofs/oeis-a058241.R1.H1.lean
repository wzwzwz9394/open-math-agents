import OMAReductions.R_oeis_a058241_R1

/-! Singer's cyclic difference set via the polynomial X^(q+1) + X + 1. -/
-- Credit: @qwe75983 with OpenAI Codex

open Finset Polynomial
open scoped Classical

namespace OMA.P_oeis_a058241_R1_H1

-- For every nonidentity v-th root t, explicitly exhibit two roots of the
-- polynomial with ratio t. Here v = q^2 + q + 1.
private theorem pair {F : Type} [Field F] {p q : ℕ} [Fact p.Prime] [CharP F p]
    (e : ℕ) (hq : q = p^e) (t : F) (ht : t^(q^2+q+1) = 1) (ht1 : t ≠ 1) :
    ∃ y : F, y^(q^2+q+1) = 1 ∧ y*y^q + y + 1 = 0 ∧
      (y*t)*(y*t)^q + y*t + 1 = 0 := by
  have sub (a b : F) : (a-b)^q = a^q-b^q := by
    rw [hq, sub_pow_char_pow _ _ _ (p := p)]
  have add (a b : F) : (a+b)^q = a^q+b^q := by
    rw [hq, add_pow_char_pow _ _ p e]
  have norm (a : F) : a^(q^2+q+1) = a*(a^q)*(a^q)^q := by
    rw [pow_succ, pow_add, sq q, pow_mul]
    ring
  rw [norm] at ht
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have hden : t*t^q-t ≠ 0 := by
    rw [← mul_sub_one]
    apply mul_ne_zero ht0
    rw [← one_pow q (M := F), ← sub]
    exact pow_ne_zero q (sub_ne_zero.mpr ht1)
  let y := (1-t*t^q)/(t*t^q-t)
  have h : y*(t*t^q-t) = 1-t*t^q := div_mul_cancel₀ _ hden
  have hh := congrArg (fun a : F => a^q) h
  rw [mul_pow, sub, mul_pow, sub, one_pow, mul_pow] at hh
  have hq' : y^q*(1-t*t^q) = t-1 := by
    linear_combination t * hh - (y^q+1)*ht
  have hy : y*y^q + y + 1 = 0 := by
    apply mul_right_cancel₀ hden
    linear_combination (y^q+1)*h + hq'
  have hyq := congrArg (fun a : F => a^q) hy
  rw [add, add, one_pow, mul_pow, zero_pow (show q ≠ 0 from
    hq.symm ▸ pow_ne_zero e (Fact.out : p.Prime).ne_zero)] at hyq
  refine ⟨y, ?_, hy, ?_⟩
  · rw [norm]
    linear_combination y*hyq - hy
  · rw [mul_pow]
    linear_combination t*t^q*hy - h

private theorem residues {F : Type} [Field F] {p q : ℕ} [Fact p.Prime] [CharP F p]
    (e : ℕ) (hq : q = p^e) {z : F} (hz : IsPrimitiveRoot z (q^2+q+1)) :
    let v := q^2+q+1
    ∃ S : Finset ℕ, S ⊆ range v ∧ S.card = q+1 ∧
      ∀ d, 0 < d → d < v → ∃ i ∈ S, ∃ j ∈ S, i+d = j ∨ i+d = j+v := by
  intro v
  let T := (range v).filter fun i => z^i*(z^i)^q + z^i + 1 = 0
  have hT : T ⊆ range v := filter_subset _ _
  have hcard : T.card ≤ q+1 := by
    let P : F[X] := X^(q+1) + X + 1
    have hP : P ≠ 0 := by
      intro h
      have := congrArg (eval (0 : F)) h
      simp [P] at this
    have hpc : P.natDegree ≤ q+1 := by
      unfold P
      compute_degree!
    have hi : Set.InjOn (fun i => z^i) (T : Set ℕ) :=
      fun _ ha _ hb h => hz.pow_inj (mem_range.mp (hT ha)) (mem_range.mp (hT hb)) h
    rw [← card_image_of_injOn hi]
    refine (card_le_degree_of_subset_roots (p := P) ?_).trans hpc
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show a ∈ T.image (fun i => z^i) from ha)
    rw [mem_roots hP, IsRoot.def]
    simpa only [P,eval_add,eval_pow,eval_mul,eval_X,eval_one,pow_succ' _ q] using (mem_filter.mp hi).2
  obtain ⟨S,hts,hs,hc⟩ := exists_subsuperset_card_eq hT hcard
    (by rw [card_range]; unfold v; omega)
  refine ⟨S,hs,hc,?_⟩
  intro d hd hdv
  have hd1 := hz.pow_ne_one_of_pos_of_lt (by omega : d ≠ 0) hdv
  have hpow : (z^d)^v = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  obtain ⟨y,hy,h1,h2⟩ := pair (p := p) e hq (z^d) hpow hd1
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one hy
  obtain ⟨j,hj,hj'⟩ := hz.eq_pow_of_pow_eq_one (show (z^i * z^d)^v = 1 by
    rw [mul_pow,hy,hpow,one_mul])
  rw [← hj'] at h2
  refine ⟨i,hts (mem_filter.mpr ⟨mem_range.mpr hi,h1⟩),
    j,hts (mem_filter.mpr ⟨mem_range.mpr hj,h2⟩),?_⟩
  rw [← pow_add] at hj'
  change i < v at hi
  change j < v at hj
  by_cases h : i+d < v
  · exact Or.inl (hz.pow_inj h hj hj'.symm)
  · have he : z^(i+d-v) = z^j := by
      rw [hj']
      conv_rhs => rw [← Nat.sub_add_cancel (show v ≤ i+d by omega), pow_add,
        show z^v = 1 from hz.pow_eq_one, mul_one]
    have he' := hz.pow_inj (show i+d-v < v by omega) hj he
    exact Or.inr (by omega)

-- Sort, then subtract the least residue. This preserves all circular gaps.
private theorem arrange {n v : ℕ} (hn : 0 < n)
    (S : Finset ℕ) (hs : S ⊆ range v) (hc : S.card = n)
    (hd : ∀ d, 0 < d → d < v → ∃ i ∈ S, ∃ j ∈ S, i+d = j ∨ i+d = j+v) :
    ∃ y : ℕ → ℕ, y 0 = 0 ∧ StrictMonoOn y (Set.Iio n) ∧
      (∀ i < n, y i < v) ∧
      ∀ d, 0 < d → d < v → ∃ i < n, ∃ j < n, i ≠ j ∧
        (if i < j then y j - y i else v + y j - y i) = d := by
  let a := S.orderEmbOfFin hc
  let b := a ⟨0,hn⟩
  let y := fun i => if h : i < n then a ⟨i,h⟩ - b else 0
  have hb (i : Fin n) : b ≤ a i := a.monotone (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)
  have hy (i : Fin n) : y i = a i - b := dif_pos i.isLt
  have hr (i : Fin n) : a i < v := mem_range.mp (hs (S.orderEmbOfFin_mem hc i))
  refine ⟨y, by simp [y,hn,b], ?_, ?_, ?_⟩
  · intro i hi j hj hij
    let u : Fin n := ⟨i,hi⟩
    let w : Fin n := ⟨j,hj⟩
    have h := a.strictMono (show u < w from hij)
    change y u < y w
    rw [hy,hy]
    have := hb u
    omega
  · intro i hi
    rw [show y i = _ from hy ⟨i,hi⟩]
    exact (Nat.sub_le _ _).trans_lt (hr _)
  · intro d hpos hv
    obtain ⟨i,hi,j,hj,h⟩ := hd d hpos hv
    have ha : Set.range a = (S : Set ℕ) := S.range_orderEmbOfFin hc
    obtain ⟨u,rfl⟩ : i ∈ Set.range a := by rw [ha]; exact hi
    obtain ⟨w,rfl⟩ : j ∈ Set.range a := by rw [ha]; exact hj
    have hbu := hb u
    have hbw := hb w
    have hu := hr u
    have hw := hr w
    have huw : u.val ≠ w.val := by
      intro h'
      have : a u = a w := congrArg a (Fin.ext h')
      omega
    refine ⟨u.val,u.isLt,w.val,w.isLt,huw,?_⟩
    rw [hy,hy]
    split
    · rename_i hlt
      have := a.strictMono (show u < w from hlt)
      omega
    · rename_i hge
      have := a.strictMono (show w < u from Fin.lt_def.mpr (by omega))
      omega

theorem main : OMA.R_oeis_a058241_R1.H1 := by
  intro n hn hp
  obtain ⟨p,e,hp,he,hq⟩ := (isPrimePow_nat_iff _).mp hp
  have : Fact p.Prime := ⟨hp⟩
  let q := n-1
  let v := q^2+q+1
  have hq0 : (q : ZMod p) = 0 := by
    unfold q
    rw [← hq, Nat.cast_pow, ZMod.natCast_self, zero_pow he.ne']
  have : NeZero (v : ZMod p) := ⟨by simp [v,hq0]⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p)) v
  obtain ⟨S,hs,hc,hd⟩ := residues (p := p) (q := q) e hq.symm hz
  have hv : n^2 - n + 1 = v := by
    have hnq : n = q+1 := by unfold q; omega
    rw [hnq]
    unfold v
    ring_nf
    omega
  have hc' : S.card = n := by unfold q at hc; omega
  have h := arrange (v := v) (by omega : 0 < n) S hs hc' hd
  rw [← hv] at h
  exact h

end OMA.P_oeis_a058241_R1_H1

theorem OMA.solution : OMA.R_oeis_a058241_R1.H1 :=
  OMA.P_oeis_a058241_R1_H1.main
