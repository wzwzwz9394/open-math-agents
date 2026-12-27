import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Detect short words using finite unitriangular matrices. -/

-- Credit: @bigdegenenergy

namespace OMA.RankOneExponent

abbrev Mat (p k : ℕ) := Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)

def Upper {p k : ℕ} (X : Mat p k) : Prop :=
  ∀ i j, j ≤ i → X i j = (1 : Mat p k) i j

lemma upper_one {p k : ℕ} : Upper (1 : Mat p k) := by
  intro i j hij
  rfl

lemma upper_mul {p k : ℕ} {X Y : Mat p k} (hX : Upper X) (hY : Upper Y) :
    Upper (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hX i j hij, hY j j le_rfl, Matrix.one_apply_eq, mul_one]
  · intro a _ haj
    by_cases hai : a ≤ i
    · by_cases hia : i = a
      · subst a
        rw [hY i j hij, Matrix.one_apply_ne haj, mul_zero]
      · rw [hX i a hai, Matrix.one_apply_ne hia, zero_mul]
    · have hja : j ≤ a := hij.trans (lt_of_not_ge hai).le
      rw [hY a j hja, Matrix.one_apply_ne haj, mul_zero]
  · simp

lemma upper_pow {p k : ℕ} {X : Mat p k} (hX : Upper X) (a : ℕ) :
    Upper (X ^ a) := by
  induction a with
  | zero => simpa using (upper_one : Upper (1 : Mat p k))
  | succ a ih => rw [pow_succ]; exact upper_mul ih hX

lemma pow_band {p k : ℕ} {X : Mat p k}
    (hX : ∀ i j, j ≤ i → X i j = 0) (a : ℕ) (i j : Fin (k + 1))
    (h : j.val < i.val + a) : (X ^ a) i j = 0 := by
  induction a generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro e
    subst j
    omega
  | succ a ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    by_cases ht : t.val < i.val + a
    · rw [ih t ht, zero_mul]
    · rw [hX t j (show j ≤ t by change j.val ≤ t.val; omega), mul_zero]

lemma pow_eq_one {p k : ℕ} [Fact p.Prime] {X : Mat p k}
    (hX : Upper X) (hk : k < p) : X ^ p = 1 := by
  have hN : (X - 1) ^ p = 0 := by
    ext i j
    exact pow_band (fun a b h => sub_eq_zero.mpr (hX a b h)) p i j (by omega)
  have e : X = 1 + (X - 1) := by abel
  calc
    X ^ p = (1 + (X - 1)) ^ p := congrArg (fun Y => Y ^ p) e
    _ = 1 := by rw [add_pow_char_of_commute p (Commute.one_left (X - 1)), one_pow, hN, add_zero]

def upperUnit {p k : ℕ} [Fact p.Prime] (X : Mat p k) (hX : Upper X) (hk : k < p) :
    (Mat p k)ˣ where
  val := X
  inv := X ^ (p - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, pow_eq_one hX hk]
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, pow_eq_one hX hk]

def unitriangular (p k : ℕ) [Fact p.Prime] (hk : k < p) : Subgroup (Mat p k)ˣ where
  carrier := {u | Upper u.val}
  one_mem' := upper_one
  mul_mem' := upper_mul
  inv_mem' := by
    intro u hu
    have e : u = upperUnit u.val hu hk := Units.ext rfl
    rw [e]
    exact upper_pow hu (p - 1)

lemma unitriangular_pow {p k : ℕ} [Fact p.Prime] {hk : k < p}
    (u : unitriangular p k hk) : u ^ p = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact pow_eq_one u.property hk

section Bidiagonal

variable {p k : ℕ} {α : Type} [DecidableEq α]

def shift (labels : List α) (a : α) : Mat p k := fun i j =>
  if j.val = i.val + 1 ∧ labels[i.val]? = some a then 1 else 0

lemma shift_sq (labels : List α) (a : α)
    (halt : ∀ i, labels[i]? = some a → labels[i + 1]? ≠ some a) :
    (shift labels a : Mat p k) * shift labels a = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  simp only [shift]
  split_ifs with h1 h2 h2
  · exact (halt i.val h1.2 (h1.1 ▸ h2.2)).elim
  all_goals simp

def band (labels : List α) (a : α) (z : ZMod p) : Mat p k :=
  1 + z • shift labels a

lemma band_upper (labels : List α) (a : α) (z : ZMod p) :
    Upper (band labels a z : Mat p k) := by
  intro i j hij
  have h : j.val ≠ i.val + 1 := by
    change j.val ≤ i.val at hij
    omega
  simp [band, shift, h]

lemma band_apply (labels : List α) (a : α) (z : ZMod p) (i j : Fin (k + 1)) :
    (band labels a z : Mat p k) i j =
      (1 : Mat p k) i j + if j.val = i.val + 1 ∧ labels[i.val]? = some a then z else 0 := by
  simp only [band, Matrix.add_apply, Matrix.smul_apply, shift, smul_eq_mul]
  split_ifs <;> simp

lemma band_mul (labels : List α) (a : α) (z y : ZMod p)
    (halt : ∀ i, labels[i]? = some a → labels[i + 1]? ≠ some a) :
    (band labels a z : Mat p k) * band labels a y = band labels a (z + y) := by
  unfold band
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul,
    shift_sq labels a halt, smul_zero, add_zero, add_smul]
  abel

lemma band_zpow {p k : ℕ} [Fact p.Prime] {hk : k < p} {α : Type} [DecidableEq α]
    (labels : List α) (a : α)
    (halt : ∀ i, labels[i]? = some a → labels[i + 1]? ≠ some a) (e : ℤ) :
    (upperUnit (band labels a 1) (band_upper labels a 1) hk) ^ e =
      upperUnit (band labels a (e : ZMod p)) (band_upper labels a _) hk := by
  let φ : Multiplicative (ZMod p) →* (Mat p k)ˣ := {
    toFun := fun z => upperUnit (band labels a z.toAdd) (band_upper labels a z.toAdd) hk
    map_one' := by apply Units.ext; change band labels a 0 = _; simp [band]
    map_mul' := by
      intro z y
      apply Units.ext
      exact (band_mul labels a z.toAdd y.toAdd halt).symm
  }
  have h := map_zpow φ (Multiplicative.ofAdd (1 : ZMod p)) e
  rw [show (Multiplicative.ofAdd (1 : ZMod p)) ^ e = Multiplicative.ofAdd (e : ZMod p) by
    change Multiplicative.ofAdd (e • (1 : ZMod p)) = _
    simp [zsmul_eq_mul]] at h
  exact h.symm

lemma band_prod_support (labels : List α) (r : List (α × ZMod p)) (i j : Fin (k + 1))
    (h : i.val + r.length < j.val) :
    ((r.map (fun z => band labels z.1 z.2)).prod : Mat p k) i j = 0 := by
  induction r generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil] at h ⊢
    rw [Matrix.one_apply_ne]
    intro e
    subst j
    omega
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hia : a.val ≤ i.val + 1
    · have hlen : a.val + vs.length < j.val := by simp at h; omega
      rw [ih a hlen, mul_zero]
    · have he : i ≠ a := by rintro rfl; omega
      have hv : a.val ≠ i.val + 1 := by omega
      rw [band_apply, Matrix.one_apply_ne he, if_neg (fun ht => hv ht.1), add_zero, zero_mul]

lemma band_prod_leading (labels : List α) (r : List (α × ZMod p)) (i j : Fin (k + 1))
    (h : i.val + r.length = j.val)
    (halign : ∀ a, a < r.length → labels[i.val + a]? = (r[a]?.map Prod.fst)) :
    ((r.map (fun z => band labels z.1 z.2)).prod : Mat p k) i j = (r.map Prod.snd).prod := by
  induction r generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.add_zero] at h ⊢
    obtain rfl := Fin.ext h
    simp
  | cons v vs ih =>
    have h' : i.val + (vs.length + 1) = j.val := h
    let a : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    have ha : a.val + vs.length = j.val := by change i.val + 1 + vs.length = _; omega
    have ha' : i ≠ a := fun e => by have he := congrArg Fin.val e; change i.val = i.val + 1 at he; omega
    have hs : labels[i.val]? = some v.1 := by simpa using halign 0 (by simp)
    have halign' (t : ℕ) (ht : t < vs.length) :
        labels[a.val + t]? = vs[t]?.map Prod.fst := by
      have hv := halign (t + 1) (by simpa)
      simpa [a, Nat.add_assoc, Nat.add_comm 1] using hv
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [ih a ha halign', band_apply, Matrix.one_apply_ne ha',
        if_pos ⟨rfl, hs⟩, zero_add]
    · intro b _ hb
      by_cases hbi : b = i
      · subst b
        rw [band_prod_support labels vs i j (by omega), mul_zero]
      · have hba : b.val ≠ i.val + 1 := fun hval => hb (Fin.ext hval)
        rw [band_apply, Matrix.one_apply_ne (fun e => hbi e.symm),
          if_neg (fun ht => hba ht.1), add_zero, zero_mul]
    · simp

end Bidiagonal

open FreeGroup

private theorem split_runs (w : List (Fin 2 × Bool)) (hw : FreeGroup.IsReduced w) :
    ∃ r : List ((Fin 2 × Bool) × ℕ),
      r.flatMap (fun b => List.replicate b.2 b.1) = w ∧
      r.IsChain (fun b c => b.1.1 ≠ c.1.1) ∧
      ∀ b ∈ r, 0 < b.2 := by
  let B := w.splitBy (fun x y => decide (x = y))
  let enc (b : List (Fin 2 × Bool)) := (b.headD (0, true), b.length)
  have hn : [] ∉ B := List.nil_notMem_splitBy _ _
  have hf : B.flatten = w := List.flatten_splitBy _ _
  have hc (b : List (Fin 2 × Bool)) (hb : b ∈ B) :
      b = List.replicate b.length (enc b).1 := by
    have hr := List.isChain_of_mem_splitBy (r := fun x y : Fin 2 × Bool => decide (x = y)) hb
    have heq : b.IsChain (· = ·) := hr.imp (fun _ _ h => of_decide_eq_true h)
    apply List.isChain_eq_iff_eq_replicate.mp heq
    cases b with
    | nil => exact (hn hb).elim
    | cons => simp [enc]
  have hhead (b : List (Fin 2 × Bool)) (hb : b ∈ B) : b.head? = some (enc b).1 := by
    cases b with
    | nil => exact (hn hb).elim
    | cons => simp [enc]
  have hlast (b : List (Fin 2 × Bool)) (hb : b ∈ B) : b.getLast? = some (enc b).1 := by
    have hb' : b.length ≠ 0 := fun h => hn ((List.length_eq_zero_iff.mp h) ▸ hb)
    conv_lhs => rw [hc b hb]
    simp [List.getLast?_replicate, hb']
  refine ⟨B.map enc, ?_, ?_, ?_⟩
  · rw [List.flatMap_map, List.flatMap, ← hf]
    congr 1
    simpa using (List.map_congr_left (l := B) (fun b hb => (hc b hb).symm))
  · rw [List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    have hB := List.isChain_getLast_head_splitBy (fun x y : Fin 2 × Bool => decide (x = y)) w
    have hb := List.isChain_iff_getElem.mp hB i hi
    obtain ⟨h₁, h₂, hb⟩ := hb
    have hind : ∀ j (hj : j < B.length), B[j] ∈ B := fun _ h => List.getElem_mem h
    have hred : B.flatten.IsChain (fun a b : Fin 2 × Bool => a.1 = b.1 → a.2 = b.2) := hf ▸ hw
    have hrel := (List.isChain_flatten hn).mp hred |>.2
    have hr := List.isChain_iff_getElem.mp hrel i hi
    have hlast' := hlast B[i] (hind i (by omega))
    have hhead' := hhead B[i + 1] (hind (i + 1) hi)
    have he₁ : (B[i]).getLast h₁ = (enc B[i]).1 := by
      exact Option.some.inj ((List.getLast?_eq_some_getLast h₁).symm.trans hlast')
    have he₂ : (B[i + 1]).head h₂ = (enc B[i + 1]).1 := by
      exact Option.some.inj ((List.head?_eq_some_head h₂).symm.trans hhead')
    rw [he₁, he₂, decide_eq_false_iff_not] at hb
    intro he
    apply hb
    exact Prod.ext he (hr _ hlast' _ hhead' he)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact List.length_pos_iff.mpr (fun e => hn (e ▸ ha))


private theorem length_bound (r : List ((Fin 2 × Bool) × ℕ))
    (hp : ∀ b ∈ r, 0 < b.2) (b : (Fin 2 × Bool) × ℕ) (hb : b ∈ r) :
    b.2 ≤ (r.flatMap (fun b => List.replicate b.2 b.1)).length := by
  induction r with
  | nil => simp at hb
  | cons a r ih =>
    simp only [List.mem_cons] at hb
    simp only [List.flatMap_cons, List.length_append, List.length_replicate]
    rcases hb with rfl | hb
    · omega
    · have h := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) hb
      omega

private theorem count_bound (r : List ((Fin 2 × Bool) × ℕ))
    (hp : ∀ b ∈ r, 0 < b.2) : r.length ≤ (r.flatMap (fun b => List.replicate b.2 b.1)).length := by
  induction r with
  | nil => simp
  | cons b r ih =>
    have h := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    have hb := hp b (by simp)
    simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_replicate]
    omega

private def exponent (b : (Fin 2 × Bool) × ℕ) : ℤ :=
  if b.1.2 then (b.2 : ℤ) else -(b.2 : ℤ)

private lemma repeat_letter (b : (Fin 2 × Bool) × ℕ) :
    FreeGroup.mk (List.replicate b.2 b.1) = (FreeGroup.of b.1.1) ^ exponent b := by
  have hr (a : Fin 2 × Bool) (n : ℕ) :
      FreeGroup.mk (List.replicate n a) = FreeGroup.mk [a] ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, pow_succ', ← ih, FreeGroup.mul_mk]
      rfl
  rw [hr]
  rcases b with ⟨⟨i, c⟩, n⟩
  cases c
  · have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [hinv]
    simp [exponent, inv_pow]
  · simp [FreeGroup.of, exponent]

/-- The exponent-p relations do not kill a nonempty reduced word of length below p. -/
theorem short_survives (p : ℕ) (hp : p.Prime) (x : FreeGroup (Fin 2))
    (hx : x ∈ Subgroup.normalClosure (Set.range (fun A : FreeGroup (Fin 2) => A ^ p)))
    (hlen : x.norm < p) : x = 1 := by
  classical
  by_contra hne
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr, halt, hpos⟩ := split_runs x.toWord FreeGroup.isReduced_toWord
  have hk : r.length < p := by
    have h := count_bound r hpos
    rw [hr] at h
    exact h.trans_lt hlen
  have hk0 : 0 < r.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    apply hne
    have he := (FreeGroup.mk_toWord (x := x)).symm.trans (congrArg FreeGroup.mk hr.symm)
    exact he
  let labels := r.map (fun b => b.1.1)
  let U := unitriangular p r.length hk
  let gen (a : Fin 2) : U :=
    ⟨upperUnit (band labels a 1) (band_upper labels a 1) hk, band_upper labels a 1⟩
  let f : FreeGroup (Fin 2) →* U := FreeGroup.lift gen
  let f' : FreeGroup (Fin 2) →* (Mat p r.length)ˣ := U.subtype.comp f
  let ψ : FreeGroup (Fin 2) →* Mat p r.length := (Units.coeHom _).comp f'
  have hker : Subgroup.normalClosure (Set.range (fun A : FreeGroup (Fin 2) => A ^ p)) ≤ f.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨A, rfl⟩
    exact MonoidHom.mem_ker.mpr (by rw [map_pow, unitriangular_pow])
  have hone : ψ x = 1 := by
    have h := MonoidHom.mem_ker.mp (hker hx)
    change (Units.coeHom _) (U.subtype (f x)) = 1
    simp [h]
  have hmap (a : Fin 2) : f' (FreeGroup.of a) =
      upperUnit (band labels a 1) (band_upper labels a 1) hk := by
    change (f (FreeGroup.of a)).val = _
    simp [f, gen]
  have ha (a : Fin 2) (i : ℕ) (hi : labels[i]? = some a) :
      labels[i + 1]? ≠ some a := by
    intro hj
    have bnd : i + 1 < r.length := by
      rw [List.getElem?_eq_some_iff] at hj
      obtain ⟨h, _⟩ := hj
      simpa [labels] using h
    have hh := List.isChain_iff_getElem.mp halt i bnd
    simp [labels, List.getElem?_eq_getElem (by omega : i < r.length),
      List.getElem?_eq_getElem bnd] at hi hj
    exact hh (hi.trans hj.symm)
  have block_eval (b : (Fin 2 × Bool) × ℕ) :
      ψ (FreeGroup.mk (List.replicate b.2 b.1)) =
        band labels b.1.1 (exponent b : ZMod p) := by
    rw [repeat_letter]
    change (f' ((FreeGroup.of b.1.1) ^ exponent b)).val = _
    rw [map_zpow, hmap, band_zpow labels b.1.1 (ha b.1.1)]
    rfl
  have eval (s : List ((Fin 2 × Bool) × ℕ)) :
      ψ (FreeGroup.mk (s.flatMap fun b => List.replicate b.2 b.1)) =
        (s.map (fun b => band labels b.1.1 (exponent b : ZMod p))).prod := by
    induction s with
    | nil => exact map_one ψ
    | cons b s ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, _root_.map_mul ψ, block_eval, ih,
        List.map_cons, List.prod_cons]
  let v := r.map (fun b => (b.1.1, (exponent b : ZMod p)))
  let first : Fin (r.length + 1) := ⟨0, by omega⟩
  let last : Fin (r.length + 1) := ⟨r.length, by omega⟩
  have hv : v.length = r.length := by simp [v]
  have he := band_prod_leading labels v first last (by simp [hv, first, last]) (by
    intro a _
    simp [labels, v, first, List.getElem?_map, Option.map_map, Function.comp_def])
  have he' := eval r
  rw [hr, FreeGroup.mk_toWord, hone] at he'
  have he'' : (1 : Mat p r.length) first last = (v.map Prod.snd).prod := by
    rw [← he]
    simpa [v, List.map_map, Function.comp_def] using congrArg (fun M : Mat p r.length => M first last) he'
  rw [Matrix.one_apply_ne (by
    intro e
    have he := congrArg Fin.val e
    exact hk0.ne' he.symm)] at he''
  apply List.prod_ne_zero (l := v.map Prod.snd) ?_ he''.symm
  intro hzero
  obtain ⟨a, ha', h0⟩ := List.mem_map.mp hzero
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  have hb0 := hpos b hb
  have hbp := (length_bound r hpos b hb).trans_lt (show _ < p by rw [hr]; exact hlen)
  have hcast : (b.2 : ZMod p) ≠ 0 :=
    fun h => (not_le_of_gt hbp) (Nat.le_of_dvd hb0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  unfold exponent at h0
  split at h0 <;> exact hcast (by simpa using h0)

end OMA.RankOneExponent

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMA.RankOneExponent.short_survives
