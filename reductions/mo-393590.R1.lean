import OMAStatements.S_mo_393590

namespace OMA.R_mo_393590_R1

open OMA.S_mo_393590

private def Efficient {G A σ : Type} [Group G] (e : A → G) (M : DFA A σ) : Prop :=
  Set.InjOn (wordVal e) M.accepts ∧ ∃ C : ℕ,
    ∀ r g, WordDistLE e r 1 g →
      ∃ w ∈ M.accepts, wordVal e w = g ∧ w.length ≤ C * (r + 1)

private def Productive {A σ : Type} (M : DFA A σ) (s : σ) : Prop :=
  (∃ p, M.eval p = s) ∧ ∃ t, M.evalFrom s t ∈ M.accept

private def LoopUnique {A σ : Type} (M : DFA A σ) : Prop :=
  ∀ s, Productive M s → ∀ u v : List A, M.evalFrom s u = s → M.evalFrom s v = s →
    u.length = v.length → u = v

/-- Equal-length distinct blocks can be decoded one block at a time. -/
private theorem blocks_injective {A : Type} (block : Bool → List A)
    (hlen : (block false).length = (block true).length)
    (hdiff : block false ≠ block true) :
    Function.Injective (fun w : List Bool => w.flatMap block) := by
  have hblock : Function.Injective block := by
    intro a b h
    cases a <;> cases b <;> simp_all
  have hlength : ∀ a b, (block a).length = (block b).length := by
    intro a b
    cases a <;> cases b <;> simp_all
  have hpos : ∀ a, 0 < (block a).length := by
    intro a
    by_contra h
    have hz : (block a).length = 0 := by omega
    exact hdiff (List.length_eq_zero_iff.mp ((hlength false a).trans hz) |>.trans
      (List.length_eq_zero_iff.mp ((hlength true a).trans hz)).symm)
  intro x
  induction x with
  | nil =>
    rintro (_ | ⟨b, bs⟩) h
    · rfl
    · have hh := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at hh
      have := hpos b
      omega
  | cons a as ih =>
    rintro (_ | ⟨b, bs⟩) h
    · have hh := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at hh
      have := hpos a
      omega
    · simp only [List.flatMap_cons] at h
      have hab : a = b := hblock (by
        have hh := congrArg (List.take (block a).length) h
        rwa [List.take_append_length, List.take_left' (hlength b a)] at hh)
      subst b
      exact congrArg (List.cons a) (ih (List.append_cancel_left h))

private theorem eval_blocks {A σ : Type} (M : DFA A σ) {s : σ}
    (block : Bool → List A) (h : ∀ b, M.evalFrom s (block b) = s) (w : List Bool) :
    M.evalFrom s (w.flatMap block) = s := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.flatMap_cons, DFA.evalFrom_of_append, h, ih]

/-- A reachable, coaccessible pair of distinct equal-length loops would generate
an injective free monoid in the group. Fixed access and acceptance words let us
apply injectivity of the chosen normal form to every concatenation of loops. -/
private theorem loop_monoid {G A σ : Type} [Group G] {e : A → G} {M : DFA A σ}
    (hi : Set.InjOn (wordVal e) M.accepts) {s : σ} (hs : Productive M s)
    {u v : List A} (hu : M.evalFrom s u = s) (hv : M.evalFrom s v = s)
    (hlen : u.length = v.length) (hdiff : u ≠ v) :
    Function.Injective (fun w : List Bool => wordVal e (w.flatMap (fun b => bif b then v else u))) := by
  let block (b : Bool) := bif b then v else u
  obtain ⟨⟨p, hp⟩, t, ht⟩ := hs
  have hb : ∀ b, M.evalFrom s (block b) = s := by
    intro b
    cases b <;> assumption
  have ha (w : List Bool) : p ++ w.flatMap block ++ t ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    change M.evalFrom (M.evalFrom (M.eval p) (w.flatMap block)) t ∈ M.accept
    rwa [hp, eval_blocks M block hb]
  have happ (a b : List A) : wordVal e (a ++ b) = wordVal e a * wordVal e b := by
    simp [wordVal]
  intro x y h
  change wordVal e (x.flatMap block) = wordVal e (y.flatMap block) at h
  have he := hi (ha x) (ha y) (by simp only [happ, h])
  exact blocks_injective block hlen hdiff
    (List.append_cancel_left (List.append_cancel_right he))

private noncomputable def pickLoop {A σ : Type} (M : DFA A σ) (s : σ) (n : ℕ) : List A := by
  classical
  exact if h : ∃ w : List A, w.length = n ∧ M.evalFrom s w = s then Classical.choose h else []

private theorem pickLoop_eq {A σ : Type} {M : DFA A σ} (h : LoopUnique M)
    {s : σ} (hs : Productive M s) {w : List A} (hw : M.evalFrom s w = s)
    {n : ℕ} (hlen : w.length = n) : pickLoop M s n = w := by
  classical
  have hex : ∃ u : List A, u.length = n ∧ M.evalFrom s u = s := ⟨w, hlen, hw⟩
  rw [pickLoop, dif_pos hex]
  exact h s hs _ _ (Classical.choose_spec hex).2 hw ((Classical.choose_spec hex).1.trans hlen.symm)

/-- Each coordinate records a loop length and, when the path continues, the next letter.
The chosen loop can be recovered from its start state and length. -/
private noncomputable def decodePath {A σ : Type} (M : DFA A σ) (N : ℕ) :
    (k : ℕ) → σ → (Fin k → Fin (N + 1) × Option A) → List A
  | 0, _, _ => []
  | k + 1, s, code =>
      let u := pickLoop M s (code 0).1
      match (code 0).2 with
      | none => u
      | some a => u ++ a :: decodePath M N k (M.step s a) (fun i => code i.succ)

/-- Cut at the last return to the current state. Each descent removes that state
from the possible states of the remaining path. -/
private theorem decodePath_surj {A σ : Type} (M : DFA A σ) [DecidableEq σ] (h : LoopUnique M)
    (N k : ℕ) (S : Finset σ) (hcard : S.card ≤ k) (s : σ) (hre : ∃ p, M.eval p = s)
    (w : List A) (hlen : w.length ≤ N) (hacc : M.evalFrom s w ∈ M.accept)
    (hstates : ∀ i ≤ w.length, M.evalFrom s (w.take i) ∈ S) :
    ∃ code, decodePath M N k s code = w := by
  induction k generalizing S s w with
  | zero =>
    have hs := hstates 0 (Nat.zero_le _)
    simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hs
  | succ k ih =>
    let returns (i : ℕ) := M.evalFrom s (w.take i) = s
    let i := Nat.findGreatest returns w.length
    have hi : i ≤ w.length := Nat.findGreatest_le _
    have hloop : M.evalFrom s (w.take i) = s :=
      Nat.findGreatest_spec (P := returns) (m := 0) (Nat.zero_le _) rfl
    have hlast (j : ℕ) (hj : j ≤ w.length) (hr : M.evalFrom s (w.take j) = s) : j ≤ i :=
      Nat.le_findGreatest (P := returns) hj hr
    let len : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le (hi.trans hlen)⟩
    have hpick : pickLoop M s len = w.take i :=
      pickLoop_eq h ⟨hre, w, hacc⟩ hloop (List.length_take_of_le hi)
    have hsplit := List.take_append_drop i w
    cases hdrop : w.drop i with
    | nil =>
      rw [hdrop, List.append_nil] at hsplit
      refine ⟨Fin.cons (len, none) (fun _ => (0, none)), ?_⟩
      simp only [decodePath, Fin.cons_zero, hpick, hsplit]
    | cons a t =>
      rw [hdrop] at hsplit
      have hreach : ∃ p, M.eval p = M.step s a := by
        obtain ⟨p, hp⟩ := hre
        refine ⟨p ++ (w.take i ++ [a]), ?_⟩
        simp only [DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_singleton] at hp ⊢
        rw [hp, hloop]
      have htail : M.evalFrom (M.step s a) t ∈ M.accept := by
        rw [← hsplit, DFA.evalFrom_of_append, hloop, DFA.evalFrom_cons] at hacc
        exact hacc
      have hlen_eq : w.length = i + (t.length + 1) := by
        have he := congrArg List.length hsplit
        simpa only [List.length_append, List.length_cons, List.length_take_of_le hi] using he.symm
      have hstates' (j : ℕ) (hj : j ≤ t.length) :
          M.evalFrom (M.step s a) (t.take j) ∈ S.erase s := by
        have hjw : i + (j + 1) ≤ w.length := by omega
        have hprefix : w.take (i + (j + 1)) = w.take i ++ a :: t.take j := by
          conv_lhs => rw [← hsplit]
          rw [List.take_append, List.length_take_of_le hi]
          simp
        have hstate : M.evalFrom s (w.take (i + (j + 1))) = M.evalFrom (M.step s a) (t.take j) := by
          rw [hprefix, DFA.evalFrom_of_append, hloop, DFA.evalFrom_cons]
        rw [Finset.mem_erase, ← hstate]
        exact ⟨fun eq => by have := hlast _ hjw eq; omega, hstates _ hjw⟩
      have hs : s ∈ S := by simpa using hstates 0 (Nat.zero_le _)
      have hc : (S.erase s).card ≤ k := by
        rw [Finset.card_erase_of_mem hs]
        omega
      obtain ⟨code, hcode⟩ := ih (S.erase s) hc (M.step s a) hreach t (by omega) htail hstates'
      refine ⟨Fin.cons (len, some a) code, ?_⟩
      simpa only [decodePath, Fin.cons_zero, Fin.cons_succ, hpick, hcode] using hsplit

private theorem short_path {A σ : Type} [Fintype σ] (M : DFA A σ)
    {s t : σ} (w : List A) (hw : M.evalFrom s w = t) :
    ∃ v : List A, v.length < Fintype.card σ ∧ M.evalFrom s v = t := by
  classical
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hn : n < Fintype.card σ
    · exact ⟨w, h ▸ hn, hw⟩
    · obtain ⟨q, a, b, c, he, _, hb, ha, _, hc⟩ :=
        M.evalFrom_split (by omega) hw
      have hlt : (a ++ c).length < n := by
        have hlen := congrArg List.length he
        have hpos : 0 < b.length := List.length_pos_iff.mpr hb
        simp only [List.length_append] at hlen ⊢
        omega
      exact ih _ hlt (a ++ c) (by rwa [DFA.evalFrom_of_append, ha]) rfl

private theorem first_difference {A : Type} {u v : List A}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ (p : List A) (a b : A) (x y : List A),
      u = p ++ a :: x ∧ v = p ++ b :: y ∧ a ≠ b := by
  classical
  induction u generalizing v with
  | nil => exact (hne (List.length_eq_zero_iff.mp hlen.symm).symm).elim
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      by_cases hab : a = b
      · subst b
        obtain ⟨p, c, d, x, y, hp, hq, hcd⟩ := ih (by simpa using hlen)
          (fun h => hne (congrArg (List.cons a) h))
        exact ⟨a :: p, c, d, x, y, congrArg _ hp, congrArg _ hq, hcd⟩
      · exact ⟨[], a, b, u, v, rfl, rfl, hab⟩

/-- If two equal-length loops differ, the first divergence is at a productive state.
Shorten the two returns from that state and concatenate in opposite orders. -/
private theorem short_loop_pair {A σ : Type} [Fintype σ] (M : DFA A σ)
    {s : σ} (hs : Productive M s) {u v : List A}
    (hu : M.evalFrom s u = s) (hv : M.evalFrom s v = s)
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ q, Productive M q ∧ ∃ x y : List A, M.evalFrom q x = q ∧ M.evalFrom q y = q ∧
      x.length = y.length ∧ x.length ≤ 2 * Fintype.card σ ∧ x ≠ y := by
  obtain ⟨p, a, b, x, y, rfl, rfl, hab⟩ := first_difference hlen hne
  let q := M.evalFrom s p
  rw [DFA.evalFrom_of_append, DFA.evalFrom_cons] at hu hv
  change M.evalFrom (M.step q a) x = s at hu
  change M.evalFrom (M.step q b) y = s at hv
  have ha : M.evalFrom (M.step q a) (x ++ p) = q := by rw [DFA.evalFrom_of_append, hu]
  have hb : M.evalFrom (M.step q b) (y ++ p) = q := by rw [DFA.evalFrom_of_append, hv]
  obtain ⟨x', hx, hx'⟩ := short_path M (x ++ p) ha
  obtain ⟨y', hy, hy'⟩ := short_path M (y ++ p) hb
  obtain ⟨⟨r, hr⟩, t, ht⟩ := hs
  have hq : Productive M q := by
    refine ⟨⟨r ++ p, ?_⟩, (a :: x) ++ t, ?_⟩
    · rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, hr]
    · rwa [DFA.evalFrom_of_append, DFA.evalFrom_cons, hu]
  have hax : M.evalFrom q (a :: x') = q := by rwa [DFA.evalFrom_cons]
  have hby : M.evalFrom q (b :: y') = q := by rwa [DFA.evalFrom_cons]
  refine ⟨q, hq, (a :: x') ++ (b :: y'), (b :: y') ++ (a :: x'), ?_, ?_, ?_, ?_, ?_⟩
  · rw [DFA.evalFrom_of_append, hax, hby]
  · rw [DFA.evalFrom_of_append, hby, hax]
  · simp only [List.length_append, List.length_cons, Nat.add_comm]
  · simp only [List.length_append, List.length_cons]
    omega
  · intro he
    exact hab (List.cons.inj he).1

/-- Automatic structures admit a one-to-one regular cross section whose representative
length is at most linear in the word metric of a finite symmetric generating set. -/
def H1 : Prop := ∀ (G : Type) [Group G], IsAutomatic G →
  ∃ (A σ : Type) (_ : Fintype A) (_ : Fintype σ) (e : A → G) (M : DFA A σ),
    (∀ g : G, ∃ r, WordDistLE e r 1 g) ∧ Efficient e M

/-- The remaining amenability question only concerns free monoids arising from pairs
of short equal-length return words at productive states of efficient normal form automata. -/
def H2 : Prop := ∀ (G : Type) [Group G], IsAutomatic G → IsAmenable G →
  ∀ (A σ : Type) [Fintype A] [Fintype σ] (e : A → G) (M : DFA A σ),
    (∀ g : G, ∃ r, WordDistLE e r 1 g) → Efficient e M →
    ∀ s, Productive M s → ∀ u v : List A, M.evalFrom s u = s → M.evalFrom s v = s →
      u.length = v.length → u.length ≤ 2 * Fintype.card σ →
      ¬ Function.Injective (fun w : List Bool => wordVal e (w.flatMap (fun b => bif b then v else u)))

/-- Apply the polynomial growth theorem and the virtually nilpotent case of automatic groups. -/
def H3 : Prop := ∀ (G : Type) [Group G], IsAutomatic G →
  ∀ (A : Type) [Fintype A] (e : A → G),
    (∀ g : G, ∃ r, WordDistLE e r 1 g) →
    (∃ C d : ℕ, ∀ r : ℕ, ∃ F : Finset G,
      F.card ≤ (C * (r + 1)) ^ d ∧ ∀ g, WordDistLE e r 1 g → g ∈ F) → IsVirtuallyAbelian G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_393590.main := by
  intro hnormal hfree hgrowth G _ ha hm
  classical
  obtain ⟨A, σ, _, _, e, M, hgen, hE⟩ := hnormal G ha
  have hu : LoopUnique M := by
    intro s hs u v hu hv hlen
    by_contra hne
    obtain ⟨q, hq, x, y, hx, hy, hlen', hshort, hne'⟩ := short_loop_pair M hs hu hv hlen hne
    exact hfree G ha hm A σ e M hgen hE q hq x y hx hy hlen' hshort
      (loop_monoid hE.1 hq hx hy hlen' hne')
  obtain ⟨C, hshort⟩ := hE.2
  apply hgrowth G ha A e hgen
  refine ⟨(C + 1) * (Fintype.card A + 1), Fintype.card σ, fun r => ?_⟩
  let N := C * (r + 1)
  let f (code : Fin (Fintype.card σ) → Fin (N + 1) × Option A) :=
    wordVal e (decodePath M N (Fintype.card σ) M.start code)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp only [Finset.card_univ, Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option]
    apply Nat.pow_le_pow_left
    have h : N + 1 ≤ (C + 1) * (r + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      dsimp [N]
      omega
    calc
      (N + 1) * (Fintype.card A + 1) ≤ ((C + 1) * (r + 1)) * (Fintype.card A + 1) :=
        Nat.mul_le_mul_right _ h
      _ = ((C + 1) * (Fintype.card A + 1)) * (r + 1) := mul_right_comm _ _ _
  · intro g hg
    obtain ⟨w, hw, rfl, hlen⟩ := hshort r g hg
    obtain ⟨code, hcode⟩ := decodePath_surj M hu N (Fintype.card σ) Finset.univ
      (by simp) M.start ⟨[], rfl⟩ w hlen ((DFA.mem_accepts M).mp hw) (by simp)
    exact Finset.mem_image.mpr ⟨code, Finset.mem_univ _, congrArg (wordVal e) hcode⟩

end OMA.R_mo_393590_R1
