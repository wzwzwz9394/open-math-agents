import OMAStatements.S_mo_451816

/-!
# Concatenating all well-orders computable from an oracle

Source: https://mathoverflow.net/questions/451816
Credit: @Kay0k1
-/

namespace Mo451816

open OMA.S_mo_451816

/-! ### Computability -/

lemma compIn_iff (w F : ℕ → ℕ) : CompIn w F ↔
    Nat.RecursiveIn {fun n => Part.some (w n)} (fun n => Part.some (F n)) :=
  RecursiveIn.iff_nat

lemma compIn_primrec {w F : ℕ → ℕ} (h : Primrec F) : CompIn w F := h.computableIn

lemma compIn_comp {w F G : ℕ → ℕ} (hF : CompIn w F) (hG : CompIn w G) :
    CompIn w fun n => F (G n) := by
  rw [compIn_iff] at *
  exact (hF.comp hG).of_eq fun n => by simp

lemma compIn_pair {w F G : ℕ → ℕ} (hF : CompIn w F) (hG : CompIn w G) :
    CompIn w fun n => Nat.pair (F n) (G n) := by
  rw [compIn_iff] at *
  exact (hF.pair hG).of_eq fun n => by simp [Seq.seq]

lemma pfst {f : ℕ → ℕ} (h : Primrec f) : Primrec fun p => (Nat.unpair (f p)).1 :=
  Primrec.fst.comp (Primrec.unpair.comp h)

lemma psnd {f : ℕ → ℕ} (h : Primrec f) : Primrec fun p => (Nat.unpair (f p)).2 :=
  Primrec.snd.comp (Primrec.unpair.comp h)

lemma compIn_concat (E : ℕ → ℕ) : CompIn E (concat E) := by
  delta concat
  simpa using compIn_comp (compIn_primrec (Primrec.ite
    (Primrec.nat_lt.comp (pfst (pfst (pfst .id))) (pfst (psnd (pfst .id)))) (.const 1)
    (Primrec.ite (Primrec.eq.comp (pfst (pfst (pfst .id))) (pfst (psnd (pfst .id))))
      (psnd .id) (.const 0))))
    (compIn_pair (compIn_primrec .id) (compIn_comp ((compIn_iff E E).2 (.oracle _ rfl))
      (compIn_primrec (Primrec₂.natPair.comp (pfst (pfst .id))
        (Primrec₂.natPair.comp (psnd (pfst .id)) (psnd (psnd .id)))))))

/-! ### Countability -/

/-- Evaluation of codes with the oracle `g`: `rfind' (rfind' a)` is the search, any other
`rfind'` code queries the oracle. -/
def ev (g : ℕ →. ℕ) : Nat.Partrec.Code → (ℕ →. ℕ)
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .pair a b => fun n => (Nat.pair <$> ev g a n <*> ev g b n)
  | .comp a b => fun n => ev g b n >>= ev g a
  | .prec a b => fun p =>
        let (x, n) := Nat.unpair p
        n.rec (ev g a x) fun y IH => do
          let i ← IH
          ev g b (Nat.pair x (Nat.pair y i))
  | .rfind' (.rfind' a) => fun x => Nat.rfind fun n => (fun m => m = 0) <$> ev g a (Nat.pair x n)
  | .rfind' _ => g

lemma exists_code {g f : ℕ →. ℕ} (h : Nat.RecursiveIn {g} f) : ∃ c, ev g c = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle k hk => exact ⟨.rfind' .zero, hk.symm⟩
  | pair _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨.pair a b, rfl⟩
  | comp _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨.comp a b, rfl⟩
  | prec _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨.prec a b, rfl⟩
  | rfind _ h1 =>
    obtain ⟨a, rfl⟩ := h1
    exact ⟨.rfind' (.rfind' a), rfl⟩

lemma countable_comp (w : ℕ → ℕ) : {F | CompIn w F ∧ IsWO F}.Countable :=
  ((Set.countable_range (ev fun n => Part.some (w n))).preimage
    Part.some_injective.comp_left).mono fun F hF => exists_code ((compIn_iff w F).1 hF.1)

/-! ### The standard order and lists -/

/-- The usual order of the natural numbers. -/
def std : ℕ → ℕ := fun p => if (Nat.unpair p).1 < (Nat.unpair p).2 then 1 else 0

lemma std_primrec : Primrec std :=
  Primrec.ite (Primrec.nat_lt.comp (pfst .id) (psnd .id)) (.const 1) (.const 0)

lemma isWO_std : IsWO std := by
  rw [IsWO, show CRel std = (· < ·) by funext m n; simp [CRel, std]]
  infer_instance

lemma sec_mk (f : ℕ → ℕ → ℕ) (e : ℕ) : sec (Nat.unpaired f) e = f e := by
  funext p
  simp [sec]

lemma exists_lists (w : ℕ → ℕ) : ∃ E, Lists w E :=
  let ⟨f, hf⟩ := (countable_comp w).exists_eq_range ⟨std, compIn_primrec std_primrec, isWO_std⟩
  ⟨Nat.unpaired f, fun F => (Set.ext_iff.1 hf F).trans
    (exists_congr fun e => by rw [sec_mk, eq_comm])⟩

/-! ### The concatenation -/

lemma rel_concat (E : ℕ → ℕ) (u v : ℕ) : CRel (concat E) u v ↔
    (Nat.unpair u).1 < (Nat.unpair v).1 ∨ ((Nat.unpair u).1 = (Nat.unpair v).1 ∧
      CRel (sec E (Nat.unpair u).1) (Nat.unpair u).2 (Nat.unpair v).2) := by
  simp only [CRel, concat, sec, Nat.unpair_pair]
  split_ifs <;> simp [*]

lemma isWO_concat (E : ℕ → ℕ) (h : ∀ e, IsWO (sec E e)) : IsWO (concat E) := by
  have key : ∀ e x, Acc (CRel (concat E)) (Nat.pair e x) := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro x
      induction x using (h e).1.1.induction with
      | _ x ihx =>
        refine ⟨_, fun u hu => Nat.pair_unpair u ▸ ?_⟩
        simp only [rel_concat, Nat.unpair_pair] at hu
        rcases hu with hu | ⟨h1, h2⟩
        · exact ih _ hu _
        · rw [h1] at h2 ⊢
          exact ihx _ h2
  refine { wf := ⟨fun u => Nat.pair_unpair u ▸ key _ _⟩, trichotomous := fun u v h1 h2 => ?_ }
  rw [rel_concat] at h1 h2
  push_neg at h1 h2
  have h3 := le_antisymm h2.1 h1.1
  rw [← Nat.pair_unpair u, ← Nat.pair_unpair v, h3,
    (h _).2.1 _ _ (h1.2 h3) (h3 ▸ h2.2 h3.symm)]

/-- An embedding into a proper initial segment. -/
lemma type_lt_of {α β : Type} {r : α → α → Prop} {s : β → β → Prop} {_ : IsWellOrder α r}
    {_ : IsWellOrder β s} (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) (t : β)
    (ht : ∀ a, s (f a) t) : Ordinal.type r < Ordinal.type s :=
  (RelEmbedding.ofMonotone (s := Subrel s (s · t)) (fun a => ⟨f a, ht a⟩)
    hf).ordinal_type_le.trans_lt (Ordinal.typein_lt_type s t)

lemma sec_lt (E : ℕ → ℕ) (h : IsWO (concat E)) (e : ℕ) (b : Ordinal.{0})
    (hb : HasType (sec E e) b) : b < @Ordinal.type ℕ (CRel (concat E)) h := by
  obtain ⟨h1, rfl⟩ := hb
  exact type_lt_of (Nat.pair e) (fun x y hxy => by simp [rel_concat, hxy]) (Nat.pair (e + 1) 0)
    fun x => by simp [rel_concat]

lemma lt_type {w E : ℕ → ℕ} (hE : Lists w E) (h : IsWO (concat E)) :
    ∀ a ∈ types w, a < @Ordinal.type ℕ (CRel (concat E)) h := by
  rintro a ⟨F, h1, h2⟩
  obtain ⟨e, rfl⟩ := (hE F).1 ⟨h1, h2.1⟩
  exact sec_lt E h e a h2

lemma sec_eq (E : ℕ → ℕ) (e : ℕ) : sec E e = fun p => E (Nat.pair e p) := rfl

/-- Finite parts of a list are computable. -/
lemma trunc (w E : ℕ → ℕ) (hE : ∀ e, CompIn w (sec E e) ∧ IsWO (sec E e)) (n : ℕ) :
    ∃ D, CompIn w D ∧ (∀ e, IsWO (sec D e)) ∧ ∀ e < n, sec D e = sec E e := by
  induction n with
  | zero => exact ⟨_, compIn_primrec (std_primrec.comp (psnd .id)),
      fun e => by simpa [sec_eq] using isWO_std, by simp⟩
  | succ n ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    refine ⟨_, compIn_comp (compIn_primrec (Primrec.ite
      (Primrec.eq.comp (pfst (pfst .id)) (.const n)) (pfst (psnd .id)) (psnd (psnd .id))))
      (compIn_pair (compIn_primrec .id)
        (compIn_pair (compIn_comp (hE n).1 (compIn_primrec (psnd .id))) h1)),
      fun e => ?_, fun e he => ?_⟩
    all_goals by_cases h : e = n
    · simpa [sec_eq, h] using (hE n).2
    · simpa [sec_eq, h] using h2 e
    · simp [sec_eq, h]
    · simpa [sec_eq, h] using h3 e (by omega)

lemma concat_type (w E : ℕ → ℕ) (hE : Lists w E) : HasType (concat E) (sSup (types w)) := by
  have h : IsWellOrder ℕ (CRel (concat E)) := isWO_concat E fun e => ((hE _).2 ⟨e, rfl⟩).2
  refine ⟨h, Eq.symm (csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, std, compIn_primrec std_primrec, isWO_std, rfl⟩ (fun a ha => (lt_type hE h a ha).le)
    fun c hc => ?_)⟩
  obtain ⟨t, rfl⟩ := Ordinal.typein_surj (CRel (concat E)) hc
  obtain ⟨D, h1, h2, h3⟩ := trunc w E (fun e => (hE _).2 ⟨e, rfl⟩) ((Nat.unpair t).1 + 1)
  have hD : IsWellOrder ℕ (CRel (concat D)) := isWO_concat D h2
  have agree : ∀ u v, (Nat.unpair v).1 ≤ (Nat.unpair t).1 → CRel (concat E) u v →
      CRel (concat D) u v := by
    intro u v hv huv
    rw [rel_concat] at huv ⊢
    rcases huv with huv | ⟨h6, h7⟩
    · exact Or.inl huv
    · exact Or.inr ⟨h6, by rwa [h3 _ (by omega)]⟩
  refine ⟨_, ⟨concat D, TuringReducible.trans (compIn_concat D) h1, hD, rfl⟩, ?_⟩
  change Ordinal.type (Subrel (CRel (concat E)) (CRel (concat E) · t)) < _
  exact type_lt_of (fun x => x.1)
    (fun x y => agree _ _ (((rel_concat _ _ _).1 y.2).elim le_of_lt fun h => h.1.le)) t
    fun x => agree _ _ le_rfl x.2

end Mo451816

open OMA.S_mo_451816 Mo451816 in
theorem OMA.solution : type_of% @OMA.S_mo_451816.main := by
  intro w
  obtain ⟨E0, hE0⟩ := exists_lists w
  have key : ∀ E, Lists w E → ∀ a ∈ types w, a < sSup (types w) := fun E hE a h =>
    (concat_type w E hE).2 ▸ lt_type hE _ a h
  exact ⟨⟨E0, hE0⟩, fun E hE => ⟨compIn_concat E, concat_type w E hE,
    fun d e h => by simp [rel_concat, h], fun u => ⟨(Nat.unpair u).1 + 1, by simp [rel_concat]⟩,
    fun hc => (key E hE _ ⟨concat E, TuringReducible.trans (compIn_concat E) hc,
      concat_type w E hE⟩).false,
    fun hc => (key E hE _ ⟨_, hc, concat_type w E hE⟩).false⟩,
    ⟨_, fun a h => (key E0 hE0 a h).le⟩, fun h => (key E0 hE0 _ h).false,
    fun E hc hE => ⟨_, ⟨concat E, TuringReducible.trans (compIn_concat E) hc, isWO_concat E hE,
      rfl⟩, sec_lt E _⟩⟩
