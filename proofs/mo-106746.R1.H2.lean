import OMAReductions.R_mo_106746_R1

-- Step mo-106746.R1.H2: hypothesis H2 of reduction mo-106746.R1
-- Credit: @manolosake
-- H2 := ∀ n k : ℕ,   Nat.card (johnson n k).Dart = n.choose k * (k*(n-k)) ∧   (2 ≤ k*(n-k) →     12 + Nat.card (johnson n k).Dart ≤ 12*genus n k + 6*n.choose k)

open OMA.S_mo_106746 Equiv Equiv.Perm Finset
open scoped Classical

-- Partition a finite set into the cycles of one permutation, with one cycle per fiber.
private theorem rotate_fibers {A B : Type} [Fintype A] (u : A → B) :
    ∃ r : Perm A, ∀ x y, r.SameCycle x y ↔ u x = u y := by
  classical
  let s (b : B) := univ.filter fun x => u x = b
  choose p hp _ using fun b => Finset.exists_cycleOn (s b)
  have stays (b : B) (x : A) (hx : u x = b) : u (p b x) = b := by
    have hm : x ∈ (s b : Set A) := by simpa [s]
    have ht := (hp b).apply_mem_iff.mpr hm
    simpa [s] using ht
  let f : A → A := fun x => p (u x) x
  have stable (x : A) : u (f x) = u x := stays _ _ rfl
  have inj : Function.Injective f := by
    intro x y h
    have he := (stable x).symm.trans ((congrArg u h).trans (stable y))
    change p (u x) x = p (u y) y at h
    rw [he] at h
    exact (p _).injective h
  let r := Equiv.ofBijective f inj.bijective_of_finite
  have it (x : A) (i : ℕ) : (r ^ i) x = (p (u x) ^ i) x ∧ u ((r ^ i) x) = u x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
      refine ⟨?_, (stable _).trans ih.2⟩
      change p (u ((r^i) x)) ((r^i) x) = _
      rw [ih.2, ih.1]
  refine ⟨r, fun x y => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact (it x i).2.symm
  · intro h
    obtain ⟨i, _, hi⟩ := (hp (u x)).exists_pow_eq (a := x) (b := y)
      (by simp [s]) (by simp [s, h])
    exact ⟨(i : ℤ), by rw [zpow_natCast, (it x i).1, hi]⟩

-- With no fixed points, the cycle factors are in bijection with the labels.
private theorem sign_labels {A B : Type} [Fintype A] [DecidableEq A]
    (r : Perm A) (u : A → B) (onto : Function.Surjective u)
    (h : ∀ x y, r.SameCycle x y ↔ u x = u y) (free : ∀ x, r x ≠ x) :
    Perm.sign r = (-1 : ℤˣ) ^ (Nat.card A + Nat.card B) := by
  classical
  have full (x : A) : x ∈ r.support := mem_support.mpr (free x)
  have allS : r.support = univ := eq_univ_of_forall full
  choose v hv using onto
  let g : B → ↥r.cycleFactorsFinset := fun b =>
    ⟨r.cycleOf (v b), cycleOf_mem_cycleFactorsFinset_iff.mpr (full _)⟩
  have inj : Function.Injective g := by
    intro a b e
    have z := (sameCycle_iff_cycleOf_eq_of_mem_support (full (v a)) (full (v b))).mpr
      (congrArg Subtype.val e)
    simpa only [hv] using (h _ _).mp z
  have surj : Function.Surjective g := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    refine ⟨u x, Subtype.ext ?_⟩
    change r.cycleOf (v (u x)) = c
    exact ((h _ _).mpr (hv (u x))).cycleOf_eq.trans
      ((r.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc x).mpr hx).symm
  have count : Nat.card B = r.cycleFactorsFinset.card := by
    rw [Nat.card_congr (Equiv.ofBijective g ⟨inj, surj⟩), Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Perm.sign_of_cycleType, sum_cycleType, allS, card_univ, count, Nat.card_eq_fintype_card,
    cycleType_def, Multiset.card_map, Finset.card_def]

-- Three distinct darts in each face suffice for the face bound.
private theorem length_three {A : Type} [Fintype A] (f : Perm A)
    (h1 : ∀ x, f x ≠ x) (h2 : ∀ x, f (f x) ≠ x) :
    3 * Nat.card (Quotient (SameCycle.setoid f)) ≤ Nat.card A := by
  classical
  let Q := Quotient (SameCycle.setoid f)
  let _ : Fintype Q := Fintype.ofFinite Q
  let u : A → Q := Quotient.mk _
  have lower (q : Q) : 3 ≤ (univ.filter fun x => u x = q).card := by
    obtain ⟨x, rfl⟩ := (show Function.Surjective u from Quotient.mk_surjective) q
    have a : u (f x) = u x := Quotient.sound (SameCycle.refl f x).apply_left
    have b : u (f (f x)) = u x := Quotient.sound (SameCycle.refl f x).apply_left.apply_left
    have sub : ({x, f x, f (f x)} : Finset A) ⊆ univ.filter (fun y => u y = u x) := by
      simp [Finset.insert_subset_iff, a, b]
    have sz : ({x, f x, f (f x)} : Finset A).card = 3 := by
      simp [Ne.symm (h1 x), Ne.symm (h2 x), Ne.symm (h1 (f x))]
    exact sz ▸ card_le_card sub
  change 3 * Nat.card Q ≤ Nat.card A
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    _ = ∑ _q : Q, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ q : Q, (univ.filter fun x => u x = q).card := sum_le_sum fun q _ => lower q
    _ = _ := by
      rw [← card_eq_sum_card_fiberwise (f := u) (s := univ) (t := univ) (by simp), card_univ]

private theorem face_moves {V : Type} (G : SimpleGraph V) (r : Perm G.Dart)
    (hr : isRotation G r) (free : ∀ d, r d ≠ d) :
    (∀ d, (r * reverseDart G) d ≠ d) ∧
    (∀ d, (r * reverseDart G) ((r * reverseDart G) d) ≠ d) := by
  let f := r * reverseDart G
  have turn (d : G.Dart) : (f d).fst = d.snd :=
    (hr _ _).mp (SameCycle.refl r d.symm).apply_left
  constructor
  · intro d he
    change f d = d at he
    have bad := turn d
    rw [he] at bad
    exact d.fst_ne_snd bad
  · intro d he
    change f (f d) = d at he
    have back := turn (f d)
    rw [he] at back
    exact free d.symm (SimpleGraph.Dart.ext (f d) d.symm (Prod.ext (turn d) back.symm))

private theorem inv_sign {A : Type} [Fintype A] [DecidableEq A] (f : Perm A)
    (free : ∀ x, f x ≠ x) (inv : f ^ 2 = 1) :
    Nat.card A = 2 * (Nat.card A / 2) ∧
      Perm.sign f = (-1 : ℤˣ) ^ (Nat.card A + Nat.card A / 2) := by
  have supp : f.support = univ := eq_univ_of_forall fun x => mem_support.mpr (free x)
  have size : f.cycleType.sum = Nat.card A := by
    rw [sum_cycleType, supp, card_univ, Nat.card_eq_fintype_card]
  have len : Nat.card A = f.cycleType.card * 2 := by
    have eq := congrArg Multiset.sum (cycleType_of_pow_prime_eq_one inv)
    rw [Multiset.sum_replicate, smul_eq_mul, size] at eq
    exact eq
  constructor
  · omega
  · rw [Perm.sign_of_cycleType, size, show Nat.card A / 2 = f.cycleType.card by omega]

private theorem dart_fibers {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, 2 ≤ G.degree x) :
    Function.Surjective (fun d : G.Dart => d.fst) ∧
      ∀ r : Perm G.Dart, isRotation G r → ∀ d, r d ≠ d := by
  classical
  have lower (v : V) : 2 ≤ (univ.filter (fun d : G.Dart => d.fst = v)).card := by
    rw [G.dart_fst_fiber_card_eq_degree]
    exact hdeg _
  constructor
  · intro v
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (lower v))
    exact ⟨d, (mem_filter.mp hd).2⟩
  · intro r hr d h
    have sub : (univ.filter (fun e : G.Dart => e.fst = d.fst)) ⊆ {d} := by
      intro e he
      exact mem_singleton.mpr (((hr e d).mpr (mem_filter.mp he).2).eq_of_right h)
    have hle := (lower d.fst).trans (card_le_card sub)
    simp at hle

private theorem euler_parity {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (onto : Function.Surjective (fun d : G.Dart => d.fst))
    (r : Perm G.Dart) (hr : isRotation G r) (free : ∀ d, r d ≠ d) :
    Nat.card G.Dart = 2 * (Nat.card G.Dart / 2) ∧
    (Nat.card G.Dart / 2 + Nat.card V + faces G r) % 2 = 0 := by
  classical
  let f := r * reverseDart G
  have hf : ∀ d, f d ≠ d := (face_moves G r hr free).1
  have sf : Perm.sign f = (-1 : ℤˣ) ^ (Nat.card G.Dart + faces G r) := by
    exact sign_labels f (Quotient.mk (SameCycle.setoid f)) Quotient.mk_surjective
      (fun _ _ => ⟨fun z => Quotient.sound z, fun z => Quotient.exact z⟩) hf
  have sr := sign_labels r (fun d => d.fst) onto hr free
  have inv : reverseDart G ^ 2 = 1 := by
    rw [sq]
    apply Perm.ext
    intro d
    exact d.symm_symm
  obtain ⟨twice,si⟩ := inv_sign (reverseDart G) (fun d => d.symm_ne) inv
  let D := Nat.card G.Dart
  have eq : (-1 : ℤˣ) ^ ((D + faces G r) + ((D + Nat.card V) + (D + D/2))) = 1 := by
    dsimp only [D]
    rw [pow_add, pow_add _ (Nat.card G.Dart + _), ← sf, ← sr, ← si, ← map_mul]
    change Perm.sign f * Perm.sign f = 1
    rw [sf, ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  have he := Nat.even_iff.mp ((neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp eq)
  dsimp only [D] at he
  exact ⟨twice, by omega⟩

-- In the range where the claimed lower bound is nontrivial, the face bound
-- itself ensures nonnegative genus. The signs ensure that the genus is integral.
private theorem graph_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < Nat.card G.Dart) (hdeg : ∀ v, 2 ≤ G.degree v) :
    12 + Nat.card G.Dart ≤ 12 * orientableGenus G + 6 * Nat.card V := by
  classical
  by_cases trivialBound : 12 + Nat.card G.Dart ≤ 6 * Nat.card V
  · omega
  obtain ⟨onto, nofix⟩ := dart_fibers G hdeg
  have bound (r : Perm G.Dart) (hr : isRotation G r) :
      3 * faces G r ≤ Nat.card G.Dart := by
    obtain ⟨h1,h2⟩ := face_moves G r hr (nofix r hr)
    exact length_three _ h1 h2
  let possible := {g : ℕ | ∃ r : Perm G.Dart, isRotation G r ∧
    2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r}
  have ne : possible.Nonempty := by
    obtain ⟨r, hr⟩ := rotate_fibers (fun d : G.Dart => d.fst)
    obtain ⟨he, hp⟩ := euler_parity G onto r hr (nofix r hr)
    have hb := bound r hr
    refine ⟨(2 + Nat.card G.Dart / 2 - Nat.card V - faces G r) / 2, r, hr, ?_⟩
    omega
  obtain ⟨r,hr,eq⟩ := (show sInf possible ∈ possible from Nat.sInf_mem ne)
  have hb := bound r hr
  have even := (euler_parity G onto r hr (nofix r hr)).1
  have gen : orientableGenus G = sInf possible := if_neg hd.ne'
  rw [gen]
  omega

-- A Johnson neighbor is specified uniquely by the element removed and the
-- element inserted. Both differences are singletons.
private theorem exchange_count (n k : ℕ) (S : Vertex n k) :
    Fintype.card ↥((johnson n k).neighborSet S) = k * (n-k) := by
  classical
  let A := S.val
  have hA : A.card = k := S.property
  let P := ↥A × ↥(Aᶜ : Finset (Fin n))
  let edit (p : P) := insert p.2.val (A.erase p.1.val)
  have outside (p : P) : p.2.val ∉ A := mem_compl.mp p.2.property
  have spec (p : P) : (edit p).card = k ∧ A ≠ edit p ∧ (A ∩ edit p).card + 1 = k := by
    have ne := outside p
    have hx : p.1.val ∈ A := p.1.property
    have hy : p.2.val ∉ A.erase p.1.val := fun h => ne (mem_of_mem_erase h)
    have he : A ∩ edit p = A.erase p.1.val := by
      ext i
      simp only [edit, mem_inter, mem_insert, mem_erase]
      grind
    have hk := card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
    refine ⟨?_, ?_, ?_⟩
    · unfold edit
      rw [card_insert_of_notMem hy, card_erase_of_mem hx]
      omega
    · intro ha
      exact ne ((Finset.ext_iff.mp ha p.2.val).mpr (mem_insert_self ..))
    · rw [he, card_erase_of_mem hx]
      omega
  let f : P → ↥((johnson n k).neighborSet S) := fun p =>
    ⟨⟨edit p, (spec p).1⟩, fun he => (spec p).2.1 (congrArg Subtype.val he), (spec p).2.2⟩
  have inj : Function.Injective f := by
    intro p q eq
    have he : edit p = edit q := congrArg (fun z => z.val.val) eq
    have key (i : Fin n) : (i = p.2.val ∨ i ≠ p.1.val ∧ i ∈ A) ↔
        (i = q.2.val ∨ i ≠ q.1.val ∧ i ∈ A) := by
      simpa only [edit, mem_insert, mem_erase] using (Finset.ext_iff.mp he i)
    have hp := outside p
    have hq := outside q
    have hx : p.1.val ∈ A := p.1.property
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have := key p.1.val
      grind
    · have := key p.2.val
      grind
  have surj : Function.Surjective f := by
    rintro ⟨T,hT⟩
    let B := T.val
    have hB : B.card = k := T.property
    have hI : (A ∩ B).card + 1 = k := hT.2
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (A \ B).card = 1 by
      have := card_sdiff_add_card_inter A B
      omega)
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (B \ A).card = 1 by
      have := card_sdiff_add_card_inter B A
      rw [inter_comm] at this
      omega)
    have hX (i : Fin n) : i ∈ A ∧ i ∉ B ↔ i = x := by
      rw [← mem_sdiff, hx, mem_singleton]
    have hY (i : Fin n) : i ∈ B ∧ i ∉ A ↔ i = y := by
      rw [← mem_sdiff, hy, mem_singleton]
    refine ⟨(⟨x, ((hX x).mpr rfl).1⟩, ⟨y, mem_compl.mpr ((hY y).mpr rfl).2⟩),
      Subtype.ext (Subtype.ext ?_)⟩
    change insert y (A.erase x) = B
    ext i
    simp only [mem_insert, mem_erase]
    have u := hX i
    have v := hY i
    tauto
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)]
  simp [P, hA]

theorem OMA.solution : OMA.R_mo_106746_R1.H2 := by
  classical
  intro n k
  have cv : Fintype.card (Vertex n k) = n.choose k := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have deg (S : Vertex n k) : (johnson n k).degree S = k * (n-k) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    exact exchange_count n k S
  have ct : Nat.card (johnson n k).Dart = n.choose k * (k * (n-k)) := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
    simp only [deg, sum_const, card_univ, cv, smul_eq_mul]
  refine ⟨ct, fun h => ?_⟩
  have hkn : k ≤ n := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le, mul_zero] at h
    omega
  have pos : 0 < Nat.card (johnson n k).Dart := by
    rw [ct]
    exact Nat.mul_pos (Nat.choose_pos hkn) (by omega)
  have bound := graph_bound (johnson n k) pos (fun v => (deg v).symm ▸ h)
  rw [Nat.card_eq_fintype_card (α := Vertex n k), cv] at bound
  exact bound
