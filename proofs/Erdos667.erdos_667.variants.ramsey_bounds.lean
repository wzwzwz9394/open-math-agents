import FormalConjectures.ErdosProblems.«667»

namespace OMA.E667
open Erdos667 Filter Real SimpleGraph Finset Combinatorics.Diagonal
open scoped Classical

noncomputable def mass {Ω : Type*} (P : Ω → Prop) : ℝ := Nat.card {a // P a}
def fixed {E C : Type*} (D : Finset E) (L : Finset C) (f : E → C) := ∀ e ∈ D, f e ∈ L
def avoid {I Ω : Type*} (A : I → Ω → Prop) (S : Finset I) (w : Ω) := ∀ i ∈ S, ¬A i w
noncomputable def touch {E : Type*} (D T : Finset E) : Bool := decide (¬Disjoint D T)

lemma mass_le {Ω : Type*} [Finite Ω] {P Q : Ω → Prop} (incl : ∀ w, P w → Q w) : mass P ≤ mass Q := by
  unfold mass; exact_mod_cast Nat.card_le_card_of_injective (fun z : {w // P w} => (⟨z.val, incl _ z.property⟩ : {w // Q w}))
    fun _ _ h => Subtype.ext (congrArg (fun a : {w // Q w} => a.val) h)

lemma mass_split {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    mass (fun w => P w ∧ Q w) + mass (fun w => P w ∧ ¬Q w) = mass P := by
  let e : {w // P w ∧ Q w} ⊕ {w // P w ∧ ¬Q w} ≃ {w // P w} :=
    ⟨Sum.elim (fun w => ⟨w.val, w.property.1⟩) (fun w => ⟨w.val, w.property.1⟩),
     fun w => if h : Q w.val then .inl ⟨w.val, w.property, h⟩ else .inr ⟨w.val, w.property, h⟩,
     by rintro (w | w) <;> simp [w.property.2], fun w => by by_cases h : Q w.val <;> simp [h]⟩
  have := Nat.card_congr e; rw [Nat.card_sum] at this; unfold mass; exact_mod_cast this

lemma extend_mass {I : Type*} [DecidableEq I] (W : Finset I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (T K : Finset I) (dis : Disjoint T K) (step : ∀ U, U ⊂ T ∪ K → ∀ i ∉ U, c * W U ≤ W (insert i U)) :
    c ^ K.card * W T ≤ W (T ∪ K) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
    have di := disjoint_insert_right.1 dis
    have ni : i ∉ T ∪ K := by simp [di.1, hi]
    have eq : T ∪ insert i K = insert i (T ∪ K) := by ext; simp
    have st : T ∪ K ⊂ T ∪ insert i K := by rw [eq]; exact ssubset_insert ni
    have old := ih di.2 fun U hu => step U (hu.trans st)
    rw [card_insert_of_notMem hi, pow_succ, eq]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left old hc).trans (step _ st i ni))

lemma color_bound {E C I : Type*} [Fintype E] [Fintype C] [Inhabited C]
    (support : I → Finset E) (labels : I → Finset C) (S : Finset I) (D : Finset E) (L : Finset C) :
    mass (fun f => avoid (fun i => fixed (support i) (labels i)) S f ∧ fixed D L f) * (Fintype.card C : ℝ) ^ D.card ≤
      mass (avoid (fun i => fixed (support i) (labels i)) (S.filter fun j => !(touch D (support j)))) * (L.card : ℝ) ^ D.card := by
  let A := fun i => fixed (support i) (labels i)
  let T := S.filter fun j => !(touch D (support j))
  have det : ∀ f g : E → C, (∀ i ∉ D, f i = g i) → (avoid A T f ↔ avoid A T g) := fun f g eq => by
    have same : ∀ j ∈ T, A j f ↔ A j g := fun j hj => by
      have dis : Disjoint D (support j) := by simpa [touch] using (mem_filter.1 hj).2
      have v : ∀ i ∈ support j, f i = g i := fun i hi => eq i fun h => disjoint_left.1 dis h hi
      exact ⟨fun h i hi => by rw [← v i hi]; exact h i hi, fun h i hi => by rw [v i hi]; exact h i hi⟩
    exact ⟨fun h j hj => (same j hj).not.1 (h j hj), fun h j hj => (same j hj).not.2 (h j hj)⟩
  have ind : mass (fun f => avoid A T f ∧ fixed D L f) * (Fintype.card C : ℝ) ^ D.card = mass (avoid A T) * (L.card : ℝ) ^ D.card := by
    let fill (h : {i // i ∉ D} → C) (i : E) := if hm : i ∈ D then default else h ⟨i, hm⟩
    let tail := {h : {i // i ∉ D} → C // avoid A T (fill h)}
    have count (K : Finset C) : Nat.card {f : E → C // avoid A T f ∧ fixed D K f} = K.card ^ D.card * Nat.card tail := by
      let equiv : {f : E → C // avoid A T f ∧ fixed D K f} ≃ ({i // i ∈ D} → ↥K) × tail :=
        ⟨fun f => (fun e => ⟨f.val e, f.property.2 e e.property⟩,
           ⟨fun i => f.val i, (det f.val _ fun i hi => by simp [fill, hi]).1 f.property.1⟩),
         fun x => let f (i : E) := if hi : i ∈ D then (x.1 ⟨i, hi⟩).val else x.2.val ⟨i, hi⟩
           ⟨f, (det f (fill x.2.val) fun i hi => by simp [f, fill, hi]).2 x.2.property, fun i hi => by simpa [f, hi] using (x.1 ⟨i, hi⟩).property⟩,
         fun f => by apply Subtype.ext; funext i; by_cases h : i ∈ D <;> simp [h],
         fun x => Prod.ext (funext fun i => Subtype.ext (by simp [i.property])) (Subtype.ext (funext fun i => by simp [i.property]))⟩
      rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_eq_fintype_card (α := {i // i ∈ D} → ↥K), Fintype.card_fun]; simp
    have eq : Nat.card {f : E → C // avoid A T f ∧ fixed D univ f} = Nat.card {f // avoid A T f} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun f => by simp [fixed])
    have pt := count univ; rw [eq, card_univ] at pt; unfold mass; rw [count L, pt]; push_cast; ring
  exact (mul_le_mul_of_nonneg_right (mass_le fun _ h => ⟨fun j hj => h.1 j (mem_filter.1 hj).1, h.2⟩) (by positivity)).trans_eq ind

lemma overlap_count {n p : ℕ} (U : Finset (Fin n)) (S : Finset {s : Finset (Fin n) // s.card = p}) :
    (S.filter fun j => touch (U.powersetCard 2) (j.val.powersetCard 2)).card ≤ U.card ^ 2 * n ^ (p - 2) := by
  let K := S.filter fun j => touch (U.powersetCard 2) (j.val.powersetCard 2)
  have sub : K.image Subtype.val ⊆ ((U.powersetCard 2) ×ˢ ((univ : Finset (Fin n)).powersetCard (p - 2))).image fun et => et.1 ∪ et.2 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    obtain ⟨v, hv, hjv⟩ := not_disjoint_iff.1 (by simpa [touch] using (mem_filter.1 hj).2 : ¬Disjoint (U.powersetCard 2) (j.val.powersetCard 2))
    obtain ⟨vj, vc⟩ := mem_powersetCard.1 hjv
    exact mem_image.2 ⟨(v, j.val \ v), mem_product.2 ⟨hv, mem_powersetCard.2 ⟨subset_univ _, by rw [card_sdiff_of_subset vj, j.property, vc]⟩⟩, union_sdiff_of_subset vj⟩
  calc _ = (K.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := card_le_card sub
    _ ≤ (U.powersetCard 2).card * ((univ : Finset (Fin n)).powersetCard (p - 2)).card := by rw [← card_product]; exact card_image_le
    _ ≤ _ := by simpa using Nat.mul_le_mul (Nat.choose_le_pow U.card 2) (Nat.choose_le_pow n (p - 2))

lemma coloring (p n B m : ℕ) (hp : 3 ≤ p) (pn : p ≤ n) (hb : 2 ≤ B) (hm : 3 ≤ m) (mn : m ≤ n)
    (degree : 64 * p ^ 2 * n ^ (p - 2) ≤ B ^ (p.choose 2 - 1)) (size : 32 * (B : ℝ) * (log n + 1) ≤ m) :
    ∃ G : SimpleGraph (Fin n), LocallyDense p 1 G ∧ G.CliqueFree (m + 1) := by
  have : NeZero B := ⟨by omega⟩
  let E := Finset (Fin n); let Ω := E → Fin B; let I := {s : E // s.card = p}
  let support (j : I) := j.val.powersetCard 2
  let red : Finset (Fin B) := {0}; let blue := (univ : Finset (Fin B)).erase 0
  let A (j : I) := fixed (support j) red; let adj (i j : I) := touch (support i) (support j)
  let W (S : Finset I) := mass (avoid A S)
  let z := (B : ℝ) ^ (p.choose 2); let β := 1 / z; let x := 2 * β; let d := p ^ 2 * n ^ (p - 2)
  have B2 : (2 : ℝ) ≤ B := by exact_mod_cast hb
  have Bpos : (0 : ℝ) < B := by linarith
  have zpos : 0 < z := pow_pos Bpos _
  have p1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have a1 : (1 : ℝ) ≤ (n : ℝ) ^ (p - 2) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have total : 64 * (p : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) * B ≤ z :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast degree : 64 * (p : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) ≤ (B : ℝ) ^ (p.choose 2 - 1)) Bpos.le).trans_eq
      (by rw [← pow_succ, Nat.sub_add_cancel (Nat.choose_pos (by omega : 2 ≤ p))])
  have hdR : (d : ℝ) = (p : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) := by simp [d]
  have rel : 64 * (d : ℝ) * B ≤ z := by rw [hdR]; linarith
  have d1 : (1 : ℝ) ≤ d := by rw [hdR]; exact one_le_mul_of_one_le_of_one_le p1 a1
  have hz : 0 < β := by dsimp [β]; positivity
  have half : x ≤ 1 / 2 := by
    dsimp [x, β]; rw [← mul_div_assoc, mul_one]; exact (div_le_iff₀ zpos).2 (by nlinarith [mul_le_mul_of_nonneg_left B2 (by positivity : (0 : ℝ) ≤ d)])
  have x0 : 0 ≤ x := by dsimp [x]; linarith
  have x1 : x < 1 := by linarith
  have redEst : β ≤ x * (1 - x) ^ d := by
    have bern : ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.cast_succ]; nlinarith only [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x), mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
    have tiny : (d : ℝ) * x ≤ 1 / 2 := by
      dsimp [x, β]; rw [show (d : ℝ) * (2 * (1 / z)) = 2 * d / z by ring]
      exact (div_le_iff₀ zpos).2 (by nlinarith [mul_le_mul_of_nonneg_left B2 (by positivity : (0 : ℝ) ≤ d)])
    have hh : (1 : ℝ) / 2 ≤ (1 - x) ^ d := by linarith [bern d, tiny]
    dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hh hz.le]
  have step : ∀ (S : Finset I) i, i ∉ S → (1 - x) * W S ≤ W (insert i S) := fun S => by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro i hi
      let T := S.filter fun j => !(adj i j); let K := S.filter fun j => adj i j
      have dis : Disjoint T K := disjoint_left.2 fun j ht hk => by have a := (mem_filter.1 ht).2; simp [(mem_filter.1 hk).2] at a
      have both : T ∪ K = S := by ext j; by_cases a : adj i j <;> simp [T, K, a]
      have restore := extend_mass W (by linarith) T K dis fun U hu j hj => ih U (both ▸ hu) j hj; rw [both] at restore
      have pD : (1 - x) ^ d ≤ (1 - x) ^ K.card := pow_le_pow_of_le_one (by linarith) (by linarith) (by simpa [d, i.property] using overlap_count i.val S)
      have ev := color_bound support (fun _ => red) S (support i) red
      have sc : (support i).card = p.choose 2 := by simp [support, i.property]
      simp only [Fintype.card_fin, sc, red, card_singleton, Nat.cast_one, one_pow, mul_one] at ev
      have prob : mass (fun f => avoid A S f ∧ A i f) ≤ β * W T := ((le_div_iff₀ (pow_pos Bpos _)).2 ev).trans_eq (by dsimp [β, z, T]; ring)
      have split : mass (fun w => avoid A S w ∧ A i w) + W (insert i S) = W S := by
        have e : avoid A (insert i S) = fun w => avoid A S w ∧ ¬A i w := funext fun w => propext (by simp [avoid, and_comm])
        dsimp [W]; rw [e]; exact mass_split _ _
      have hW0 : 0 ≤ W T := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_right (redEst.trans (mul_le_mul_of_nonneg_left pD x0)) hW0
      have h2 := mul_le_mul_of_nonneg_left restore x0
      nlinarith only [h1, h2, prob, split]
  let S := (univ : Finset I)
  have hblank : 0 < W ∅ := by
    have : Nonempty {w : Ω // avoid A ∅ w} := ⟨⟨Classical.arbitrary Ω, by simp [avoid]⟩⟩
    unfold W mass; exact_mod_cast (Nat.card_pos (α := {w : Ω // avoid A ∅ w}))
  have totalW : 0 < W S := by
    simpa using lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.2 x1) _) hblank) (extend_mass W (by linarith) ∅ S (by simp) fun U _ i hi => step U i hi)
  let family := (univ : Finset (Fin n)).powersetCard m
  let event (U : E) := fixed (U.powersetCard 2) blue
  have per : ∀ U ∈ family, mass (fun f => avoid A S f ∧ event U f) < W S / (n : ℝ) ^ m := fun U hU => by
    let K := S.filter fun j => touch (U.powersetCard 2) (support j)
    let T := S.filter fun j => !(touch (U.powersetCard 2) (support j))
    have dis : Disjoint T K := disjoint_left.2 fun j ht hk => by have a := (mem_filter.1 ht).2; simp [(mem_filter.1 hk).2] at a
    have both : T ∪ K = S := by ext j; by_cases h : touch (U.powersetCard 2) (support j) <;> simp [T, K, h]
    have restore := extend_mass W (by linarith) T K dis fun V _ j hj => step V j hj; rw [both] at restore
    have wt : 0 < W T := totalW.trans_le (mass_le fun _ h j hj => h j (mem_filter.1 hj).1)
    have cardU := (mem_powersetCard.1 hU).2
    have gb : (n : ℝ) ^ m * (((B : ℝ) - 1) / B) ^ (m.choose 2) < (1 - x) ^ K.card := by
      have cap : (K.card : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) := by exact_mod_cast (by simpa [K, support, cardU] using overlap_count U S : K.card ≤ m ^ 2 * n ^ (p - 2))
      have un : 0 < ((B : ℝ) - 1) / B := div_pos (by linarith) Bpos
      have nn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      refine (log_lt_log_iff (mul_pos (pow_pos nn _) (pow_pos un _)) (pow_pos (by linarith) _)).1 ?_
      rw [log_mul (pow_pos nn _).ne' (pow_pos un _).ne', log_pow, log_pow, log_pow]
      have lb : -2 * x ≤ log (1 - x) := by
        have h := log_le_sub_one_of_pos (inv_pos.2 (by linarith : 0 < 1 - x)); rw [log_inv] at h
        have hi : (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ (by linarith)).2 (by nlinarith [mul_nonneg x0 (by linarith : 0 ≤ 1 - 2 * x)])
        linarith
      have lu : log (((B : ℝ) - 1) / B) ≤ -(1 / B) := by have := log_le_sub_one_of_pos un; rw [show ((B : ℝ) - 1) / B - 1 = -(1 / B) by field_simp; ring] at this; exact this
      have m3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have mpos : (0 : ℝ) < m := by linarith
      have term : 32 * (m : ℝ) * log n * B ≤ (m : ℝ) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left size mpos.le, mul_nonneg mpos.le Bpos.le]
      have cb : 64 * (n : ℝ) ^ (p - 2) * B ≤ z := by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p1 (by linarith : 0 ≤ (n : ℝ) ^ (p - 2))) Bpos.le, total]
      have err : 64 * (K.card : ℝ) * B / z ≤ (m : ℝ) ^ 2 := (div_le_iff₀ zpos).2 (by nlinarith only [mul_le_mul_of_nonneg_right cap Bpos.le, mul_le_mul_of_nonneg_left cb (sq_nonneg (m : ℝ))])
      have mc : (m : ℝ) * ((m : ℝ) - 1) = (m.choose 2 : ℝ) * 2 := by
        have comb := Nat.add_one_mul_choose_eq (m - 1) 1; rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.choose_one_right] at comb
        have hcast := congrArg (fun v : ℕ => (v : ℝ)) comb
        simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat] using hcast
      have gap : (m : ℝ) * log n * B + 4 * (K.card : ℝ) * B / z < m.choose 2 := by
        rw [div_eq_mul_inv] at err ⊢; nlinarith only [term, err, mc, m3, mul_le_mul_of_nonneg_left m3 mpos.le]
      have final : (m : ℝ) * log n + (m.choose 2 : ℝ) * -(1 / B) < (K.card : ℝ) * (-2 * x) :=
        (mul_lt_mul_iff_left₀ Bpos).1 (by dsimp [x, β]; field_simp [Bpos.ne', zpos.ne'] at gap ⊢; nlinarith only [gap])
      linarith only [mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg (m.choose 2)), mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg K.card), final]
    have raw := color_bound support (fun _ => red) S (U.powersetCard 2) blue
    have bc : (blue.card : ℝ) = (B : ℝ) - 1 := by simp [blue, Nat.cast_sub (by omega : 1 ≤ B)]
    simp only [Fintype.card_fin, card_powersetCard, cardU, bc] at raw
    have bd : mass (fun f => avoid A S f ∧ event U f) ≤ W T * (((B : ℝ) - 1) / B) ^ (m.choose 2) := by
      rw [div_pow, ← mul_div_assoc]; exact (le_div_iff₀ (pow_pos Bpos _)).2 raw
    have np : 0 < (n : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
    refine (lt_div_iff₀ np).2 ?_
    calc mass (fun f => avoid A S f ∧ event U f) * (n : ℝ) ^ m ≤ W T * (((B : ℝ) - 1) / B) ^ (m.choose 2) * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right bd np.le
      _ = (n : ℝ) ^ m * (((B : ℝ) - 1) / B) ^ (m.choose 2) * W T := by ring
      _ < _ := mul_lt_mul_of_pos_right gb wt
      _ ≤ _ := restore
  have ub : ∀ (F : Finset E), mass (fun w => avoid A S w ∧ ∃ U ∈ F, event U w) ≤ ∑ U ∈ F, mass (fun w => avoid A S w ∧ event U w) := fun F => by
    induction F using Finset.induction_on with
    | empty => have : IsEmpty {w // avoid A S w ∧ ∃ U ∈ (∅ : Finset E), event U w} := ⟨fun w => by simpa using w.property.2⟩; simp [mass]
    | @insert i T hi ih =>
      rw [sum_insert hi]
      let Q := fun w => avoid A S w ∧ ∃ j ∈ insert i T, event j w
      exact (mass_split Q (event i)).ge.trans (add_le_add (mass_le fun _ h => ⟨h.1.1, h.2⟩)
        ((mass_le fun w ⟨⟨pw, j, hj, aj⟩, na⟩ => ⟨pw, j, (mem_insert.1 hj).resolve_left fun e => na (e ▸ aj), aj⟩).trans ih))
  have fam : family.Nonempty := by obtain ⟨s, h, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using mn); exact ⟨s, mem_powersetCard.2 ⟨h, c⟩⟩
  have fc : (family.card : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast (by simpa [family] using Nat.choose_le_pow n m : family.card ≤ n ^ m)
  have bound : mass (fun w => avoid A S w ∧ ∃ U ∈ family, event U w) < W S :=
    (ub family).trans_lt ((sum_lt_sum_of_nonempty fam per).trans_le (by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      exact (div_le_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < n)) _)).2 (by nlinarith only [mul_le_mul_of_nonneg_right fc totalW.le])))
  have ⟨w, redFree, blueFree⟩ : ∃ w : Ω, avoid A S w ∧ ¬∃ U ∈ family, event U w := by
    by_contra! h; exact (not_lt_of_ge (mass_le fun w hw => ⟨hw, h w hw⟩)) bound
  let G : SimpleGraph (Fin n) := ⟨fun a b => a ≠ b ∧ w {a, b} ≠ 0, ⟨fun a b h => ⟨h.1.symm, by simpa [pair_comm b a] using h.2⟩⟩, ⟨fun _ h => h.1 rfl⟩⟩
  refine ⟨G, fun s hs => ?_, CliqueFree.mono (by omega : m ≤ m + 1) fun s hs => ?_⟩
  · have no := redFree (⟨s, hs⟩ : I) (mem_univ _); change ¬∀ v ∈ s.powersetCard 2, w v ∈ red at no; push Not at no
    obtain ⟨v, hv, un⟩ := no; obtain ⟨sub, two⟩ := mem_powersetCard.1 hv; obtain ⟨a, b, ne, rfl⟩ := card_eq_two.1 two
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨s((⟨a, sub (by simp)⟩ : ↥s), (⟨b, sub (by simp)⟩ : ↥s)), ⟨ne, by simpa [red] using un⟩⟩
  · obtain ⟨cl, sz⟩ := G.isNClique_iff.1 hs
    refine blueFree ⟨s, mem_powersetCard.2 ⟨subset_univ _, sz⟩, fun v hv => ?_⟩
    obtain ⟨sub, two⟩ := mem_powersetCard.1 hv; obtain ⟨a, b, ne, rfl⟩ := card_eq_two.1 two
    exact mem_erase.2 ⟨(cl (sub (by simp)) (sub (by simp)) ne).2, mem_univ _⟩

lemma main : type_of% @Erdos667.erdos_667.variants.ramsey_bounds := fun p hp => by
  have one_le_H : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ H p 1 n := fun {n} hn => by
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Nat.le_findGreatest hn fun G _ => by rw [cliqueFree_one]; exact not_isEmpty_of_nonempty _
  have H_le : ∀ {n m : ℕ} {G : SimpleGraph (Fin n)}, LocallyDense p 1 G → G.CliqueFree (m + 1) → H p 1 n ≤ m := fun {n m G} hD hF => by
    have hSpec : ∀ G' : SimpleGraph (Fin n), LocallyDense p 1 G' → ¬ G'.CliqueFree (H p 1 n) :=
      Nat.findGreatest_spec (P := fun k => ∀ G' : SimpleGraph (Fin n), LocallyDense p 1 G' → ¬ G'.CliqueFree k) (m := 0) (Nat.zero_le n) (by simp)
    by_contra! h; exact hSpec G hD (hF.mono (by omega))
  let ratio (n : ℕ) := log (H p 1 n) / log n
  have hLarge : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_gt_atTop 1
  have hNonneg : atTop.IsBoundedUnder (· ≥ ·) ratio := ⟨0, by
    change ∀ᶠ n in atTop, 0 ≤ ratio n
    filter_upwards [hLarge] with n hn
    exact div_nonneg (log_nonneg (by exact_mod_cast one_le_H hn.le)) (log_nonneg (by exact_mod_cast hn.le))⟩
  have hBounded : atTop.IsBoundedUnder (· ≤ ·) ratio := ⟨1, by
    change ∀ᶠ n in atTop, ratio n ≤ 1
    filter_upwards [hLarge] with n hn
    exact (div_le_one (log_pos (by exact_mod_cast hn))).2 (log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le (one_le_H hn.le))
      (by exact_mod_cast Nat.findGreatest_le (P := fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p 1 G → ¬ G.CliqueFree m) n))⟩
  refine ⟨(le_liminf_iff' hBounded.isCoboundedUnder_ge hNonneg).2 fun a ha => ?_,
    (liminf_le_iff' hBounded.isCoboundedUnder_ge hNonneg).2 fun b hb => ?_⟩
  · have binom : ∀ s t : ℕ, HasRamseyProperty ((s + t).choose s) (s + 1) (t + 1) := fun s => by
      induction s with
      | zero => intro t; rw [Nat.choose_zero_right]; exact hasRamseyProperty_one_left (t + 1)
      | succ s ih =>
        intro t; induction t with
        | zero => rw [Nat.add_zero, Nat.choose_self]; exact hasRamseyProperty_one_right (s + 2)
        | succ t iht =>
          have h : HasRamseyProperty ((s + (t + 1)).choose s + (s + 1 + t).choose (s + 1)) (s + 2) (t + 2) :=
            HasRamseyProperty.step (ih (t + 1)) iht (Nat.choose_pos (by omega))
          rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ]
          rw [show s + 1 + t = s + (t + 1) by omega] at h; exact fun m c V hV => h c V hV
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    let b := 1 / (s : ℝ)
    have hs : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hb : 0 < b := by dsimp [b]; positivity
    have hba : a < b := by simpa [b] using ha
    have tend (d : ℝ) (hd : 0 < d) : Tendsto (fun n : ℕ => (n : ℝ) ^ d) atTop atTop := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
    filter_upwards [hLarge, (tend b hb).eventually_ge_atTop 2, (tend (b - a) (by linarith)).eventually_ge_atTop 2] with n hn hn2 hd
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let t := ⌊(n : ℝ) ^ b / 2⌋₊
    have ht : (t : ℝ) ≤ (n : ℝ) ^ b / 2 := Nat.floor_le (by positivity)
    have ht' : (n : ℝ) ^ b / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : (n : ℝ) ^ a * (n : ℝ) ^ (b - a) = (n : ℝ) ^ b := by rw [← rpow_add hnpos]; congr 1; ring
    have hlow : (n : ℝ) ^ a ≤ (t + 1 : ℕ) := by push_cast; nlinarith [mul_le_mul_of_nonneg_left hd (rpow_nonneg hnpos.le a)]
    have hu : ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ b := by push_cast; linarith
    have hun : t + 1 ≤ n := by exact_mod_cast hu.trans ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) ((div_le_one (by linarith)).2 hs)).trans_eq (rpow_one _))
    have hpow : (t + 1) ^ s ≤ n := by
      have he : ((n : ℝ) ^ b) ^ s = n := by rw [← rpow_natCast, ← rpow_mul hnpos.le, show b * s = 1 by dsimp [b]; field_simp, rpow_one]
      have h := (pow_le_pow_left₀ (by positivity) hu s).trans_eq he
      exact_mod_cast h
    have hch : (s + t).choose s ≤ n := (Nat.add_comm s t ▸ Nat.choose_add_le_add_one_pow t s).trans hpow
    have hG : ∀ G : SimpleGraph (Fin n), LocallyDense (s + 1) 1 G → ¬ G.CliqueFree (t + 1) := fun G hd => by
      let c (e : Finset (Fin n)) := decide (G.IsClique (e : Set (Fin n)))
      have cp (x y : Fin n) (hne : x ≠ y) : c {x, y} = true ↔ G.Adj x y := by simp [c, hne]
      rcases binom s t c univ (by simpa using hch) with ⟨S, _, hS, hcol⟩ | ⟨S, _, hS, hcol⟩
      · have hempty : G.induce (S : Set (Fin n)) = ⊥ := le_bot_iff.1 fun x y hxy => by
          have ha : G.Adj x.val y.val := hxy
          have hfalse := hcol {x.val, y.val} (insert_subset x.property (singleton_subset_iff.2 y.property)) (by simp [ha.ne])
          simp [(cp _ _ ha.ne).2 ha] at hfalse
        have := hd S hS; simp [hempty] at this
      · exact IsNClique.not_cliqueFree (s := S) ⟨fun x hx y hy hne => (cp _ _ hne).1 (hcol {x, y} (insert_subset hx (singleton_subset_iff.2 hy)) (by simp [hne])), hS⟩
    have hml : ((t + 1 : ℕ) : ℝ) ≤ H (s + 1) 1 n := by exact_mod_cast Nat.le_findGreatest hun hG
    refine (le_div_iff₀ (log_pos (by exact_mod_cast hn))).2 ?_
    rw [← log_rpow hnpos]; exact log_le_log (rpow_pos_of_pos hnpos _) (hlow.trans hml)
  · have gap : 0 < ((p : ℝ) + 1) * b - 2 := by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < p + 1)).1 hb]
    obtain ⟨s, hs⟩ := exists_nat_gt (2 / (((p : ℝ) + 1) * b - 2))
    have hs' := (div_lt_iff₀ gap).1 hs
    have s0 : 0 < s := by_contra fun h => by
      have hz : s = 0 := by omega
      rw [hz] at hs'; norm_num at hs'
    let d := (p + 1) * s; let e := 2 * s + 1; let f := 2 * s + 2
    have fd : f ≤ d := by dsimp [f, d]; nlinarith [Nat.mul_le_mul_right s hp]
    have fR : (f : ℝ) ≤ (d : ℝ) * b := by dsimp [f, d]; push_cast; nlinarith only [hs']
    have edge : (p + 1) * (p - 2) = 2 * (p.choose 2 - 1) ∧ 1 ≤ p.choose 2 - 1 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
      have h := Nat.add_one_mul_choose_eq (j + 2) 1; simp only [Nat.choose_one_right] at h
      rw [show 3 + j = j + 2 + 1 by omega]
      have sz : 2 ≤ (j + 2 + 1).choose 2 := by nlinarith only [h, Nat.zero_le (j * j), Nat.zero_le j]
      have sub := Nat.sub_add_cancel (by omega : 1 ≤ (j + 2 + 1).choose 2)
      exact ⟨by rw [show j + 2 + 1 - 2 = j + 1 by omega]; nlinarith only [h, sub], by omega⟩
    rw [frequently_atTop]; intro M
    let x := M + 128 * (d + 1) + 64 * p ^ 2 + p + 3; let t := x ^ 2
    have xle : x ≤ t := Nat.le_self_pow (by decide : 2 ≠ 0) x
    have big : M ≤ x ∧ p ≤ x ∧ 3 ≤ x ∧ 64 * p ^ 2 ≤ x ∧ 128 * (d + 1) ≤ x := by dsimp [x]; omega
    have tn : t ≤ t ^ d := Nat.le_self_pow (Nat.mul_pos (by omega) s0).ne' _
    have be : t ≤ t ^ e := Nat.le_self_pow (by dsimp [e]; omega) _
    have fm : t ≤ t ^ f := Nat.le_self_pow (by dsimp [f]; omega) _
    let r := p.choose 2 - 1
    have expEq : r + d * (p - 2) = e * r := calc _ = r + s * ((p + 1) * (p - 2)) := by dsimp [d]; ring
      _ = _ := by rw [edge.1]; dsimp [e, r]; ring
    have compare : 64 * p ^ 2 * (t ^ d) ^ (p - 2) ≤ (t ^ e) ^ r := by
      rw [← pow_mul t d (p - 2), ← pow_mul t e r, ← expEq, pow_add]
      exact Nat.mul_le_mul_right _ ((big.2.2.2.1.trans xle).trans (Nat.le_self_pow (Nat.ne_of_gt edge.2) t))
    have x0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have logt : log (t : ℝ) ≤ 2 * x := by dsimp [t]; rw [Nat.cast_pow, log_pow]; norm_num; linarith [log_le_sub_one_of_pos x0]
    have tcap : 32 * ((d : ℝ) * log (t : ℝ) + 1) ≤ t := by
      have a := mul_le_mul_of_nonneg_left logt (by positivity : (0 : ℝ) ≤ d)
      have x3 : (3 : ℝ) ≤ x := by exact_mod_cast big.2.2.1
      have h := mul_le_mul_of_nonneg_right (by exact_mod_cast big.2.2.2.2 : 128 * ((d : ℝ) + 1) ≤ x) x0.le
      calc _ ≤ (x : ℝ) ^ 2 := by nlinarith only [a, h, x3, mul_nonneg (by positivity : (0 : ℝ) ≤ d) x0.le]
        _ = _ := by simp [t]
    have hsize : 32 * ((t ^ e : ℕ) : ℝ) * (log ((t ^ d : ℕ) : ℝ) + 1) ≤ (t ^ f : ℕ) := by
      push_cast; rw [log_pow, show f = e + 1 by rfl, pow_succ (t : ℝ) e]
      nlinarith only [mul_le_mul_of_nonneg_left tcap (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ e)]
    obtain ⟨G, hD, hF⟩ := coloring p (t ^ d) (t ^ e) (t ^ f) hp (by omega) (by omega) (by omega) (Nat.pow_le_pow_right (by omega) fd) compare hsize
    have hPower : ((t ^ f : ℕ) : ℝ) ≤ ((t ^ d : ℕ) : ℝ) ^ b := by
      push_cast; rw [← rpow_natCast_mul (by positivity), ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ t)) fR
    refine ⟨t ^ d, by omega, (div_le_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < t ^ d)))).2 ?_⟩
    rw [← log_rpow (by exact_mod_cast (by omega : 0 < t ^ d))]
    exact log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le (one_le_H (by omega))) ((by exact_mod_cast H_le hD hF : (H p 1 (t ^ d) : ℝ) ≤ (t ^ f : ℕ)).trans hPower)

end OMA.E667

theorem OMA.solution : type_of% @Erdos667.erdos_667.variants.ramsey_bounds := OMA.E667.main
