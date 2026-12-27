import OMAStatements.S_arxiv_2401_10853

/-!
# A connected counterexample to the induced Turán bound

Hunter, Milojević, Sudakov and Tomon, arXiv:2401.10853, Conjecture 1.1.
The incidence obstruction was suggested by Nathan Sheffield, arXiv:2504.19094, §5.
The geometry and the labelled walk argument are inspired by Kang, Wang and Zhao,
https://hexagonmath.org/pdf/2612.04865v1, especially Lemma 8.2 and §12.1.
The argument below uses its own graph and proves the required extremal estimate
directly, without importing any of those results.

The pattern consists of alternating triples on a ring, two hubs, and a single
missing edge. In a polarity graph, two coordinates give a ratio invariant that
forces the missing edge. In an ordinary dense graph we find even the undeleted
pattern by pairing length-five paths, then finding a cycle of disjoint triples.
The large fixed ring length is used only in the trace estimate.
-/

open SimpleGraph Finset
noncomputable section
namespace HMST

variable {F : Type} [Field F]

/- The polarity graph and the missing edge -/

def gap (u v : F × F) : F := u.2 + v.2 - u.1 * v.1

lemma gap_comm (u v : F × F) : gap u v = gap v u := by
  unfold gap
  ring

lemma gap_ext {a b t : F × F} (ha : gap a t = 0) (hb : gap b t = 0)
    (h : a.1 = b.1) : a = b := by
  apply Prod.ext h
  unfold gap at *
  rw [h] at ha
  linear_combination ha - hb

def coord (w c x : F × F) : F := gap x c / (x.1 - w.1)

lemma coord_ne {w c a x : F × F} (ha : gap w a = 0) (hx : gap x a = 0)
    (hwx : x ≠ w) (hc : gap x c ≠ 0) : coord w c x ≠ 0 :=
  div_ne_zero hc (sub_ne_zero.mpr (fun h => hwx (gap_ext hx ha h)))

lemma incidence_iff {w c a z x j : F × F} (hwc : gap w c ≠ 0)
    (ha : gap w a = 0) (hz : gap c z = 0)
    (hx : gap x a = 0) (hj : gap j z = 0)
    (hwx : x ≠ w) (hcj : j ≠ c) :
    gap x j = 0 ↔ coord w c x * coord c w j =
      (a.1 - c.1) * (z.1 - w.1) + gap w c := by
  have dx := sub_ne_zero.mpr (fun h => hwx (gap_ext hx ha h))
  have dj := sub_ne_zero.mpr (fun h => hcj (gap_ext hj hz h))
  unfold coord
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero dx dj), ← sub_eq_zero (a := gap x c * gap j w)]
  have eq : gap x c * gap j w -
      ((a.1 - c.1) * (z.1 - w.1) + gap w c) * ((x.1 - w.1) * (j.1 - c.1)) =
      gap w c * gap x j := by
    unfold gap at *
    linear_combination
      (j.2 + w.2 - j.1*w.1 - (w.2 + c.2 - w.1*c.1)) * (hx - ha) +
      (x.1 - w.1) * (a.1 - c.1) * (hj - hz)
  rw [eq, mul_eq_zero, or_iff_right hwc]

variable {k : ℕ} [NeZero k]

inductive N (k : ℕ) where
  | hub
  | mid (i : Fin k)
  | fst (i : Fin k)
  | snd (i : Fin k)
  deriving Fintype

open N

def link : N k → N k → Prop
  | hub, mid _ => True
  | mid _, hub => True
  | mid i, fst j | mid i, snd j | fst i, mid j | snd i, mid j => i = j
  | fst i, fst j => (i = j ∧ i ≠ 0) ∨ i + 1 = j
  | snd i, snd j => i = j ∨ i + 1 = j
  | _, _ => False

abbrev V (k : ℕ) := N k ⊕ N k

def pattern (k : ℕ) [NeZero k] : SimpleGraph (V k) where
  Adj
    | .inl a, .inr b | .inr b, .inl a => link a b
    | _, _ => False
  symm := by constructor; rintro (_|_) (_|_) <;> exact id
  loopless := by constructor; rintro (_|_) <;> exact id

lemma pattern_col : (pattern k).Colorable 2 := by
  exact ⟨Coloring.mk (fun v => Sum.elim (fun _ => 0) (fun _ => 1) v)
    (by rintro (_|_) (_|_) h <;> first | exact h.elim | simp)⟩

lemma pattern_conn : (pattern k).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  let G := pattern k
  let w : V k := .inr hub
  let c : V k := .inl hub
  have am (i : Fin k) : G.Reachable w (.inl (mid i)) :=
    Adj.reachable (G := G) (show True from trivial)
  have ys (i : Fin k) : G.Reachable w (.inr (snd i)) :=
    (am i).trans (Adj.reachable (G := G) (show i = i from rfl))
  have bt (i : Fin k) : G.Reachable w (.inl (snd i)) :=
    (ys i).trans (Adj.reachable (G := G) (show i = i ∨ i+1 = i from Or.inl rfl))
  have zm (i : Fin k) : G.Reachable w (.inr (mid i)) :=
    (bt i).trans (Adj.reachable (G := G) (show i = i from rfl))
  refine ⟨w, ?_⟩
  rintro (a|b)
  · cases a with
    | hub => exact (zm 0).trans (Adj.reachable (G := G) (show True from trivial))
    | mid i => exact am i
    | fst i => exact (zm i).trans (Adj.reachable (G := G) (show i = i from rfl))
    | snd i => exact bt i
  · cases b with
    | hub => exact Reachable.refl _
    | mid i => exact zm i
    | fst i => exact (am i).trans (Adj.reachable (G := G) (show i = i from rfl))
    | snd i => exact ys i

def plane (F : Type) [Field F] : SimpleGraph (F × F) where
  Adj x y := x ≠ y ∧ gap x y = 0
  symm := by
    constructor
    intro x y h
    exact ⟨Ne.symm h.1, (gap_comm y x).trans h.2⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

open scoped Fin.NatCast in
lemma chain_close {T : Type} (x y : Fin k → T)
    (h : ∀ i : Fin k, i ≠ 0 → x i = y i)
    (g : ∀ i : Fin k, x (i + 1) = y i) : x 0 = y 0 := by
  have hx (j : ℕ) : y (j : Fin k) = y 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      by_cases he : (j : Fin k) + 1 = 0
      · rw [he]
      · exact (h _ he).symm.trans ((g j).trans ih)
  have h0 : ((k-1 : ℕ) : Fin k) + 1 = 0 := by
    rw [← Nat.cast_succ, show (k - 1).succ = k by have := NeZero.pos k; omega, Fin.natCast_self]
  exact (congrArg x h0.symm).trans ((g _).trans (hx (k-1)))

set_option maxHeartbeats 800000 in
lemma no_induced (hk : 1 < k) : ¬ Nonempty (pattern k ↪g plane F) := by
  rintro ⟨f⟩
  let l : N k → F × F := fun v => f (.inl v)
  let r : N k → F × F := fun v => f (.inr v)
  have edge (u v : N k) : gap (l u) (r v) = 0 ↔ link u v := by
    change _ ↔ (pattern k).Adj (.inl u) (.inr v)
    rw [← f.map_rel_iff]
    exact ⟨fun h => ⟨(fun he => by cases f.injective he),h⟩, And.right⟩
  have rev (u v : N k) : gap (r v) (l u) = 0 ↔ link u v := by
    rw [gap_comm,edge]
  have wc : gap (r hub) (l hub) ≠ 0 := fun h => (rev hub hub).mp h
  let X (i : Fin k) := coord (r hub) (l hub) (r (fst i)) / coord (r hub) (l hub) (r (snd i))
  let Y (i : Fin k) := coord (l hub) (r hub) (l (snd i)) / coord (l hub) (r hub) (l (fst i))
  have key (i t : Fin k) (ht : i = t ∨ i + 1 = t) :
      X t = Y i ↔ link (fst i) (fst t) := by
    have ha := (rev (mid t) hub).mpr trivial
    have hb := (edge hub (mid i)).mpr trivial
    have hx := (rev (mid t) (fst t)).mpr rfl
    have hy := (rev (mid t) (snd t)).mpr rfl
    have hj := (edge (fst i) (mid i)).mpr rfl
    have hf := (edge (snd i) (mid i)).mpr rfl
    have nw (v : N k) (h : v ≠ hub) : r v ≠ r hub :=
      fun e => h (Sum.inr.inj (f.injective e))
    have nc (v : N k) (h : v ≠ hub) : l v ≠ l hub :=
      fun e => h (Sum.inl.inj (f.injective e))
    have dx := nw (fst t) (by simp)
    have dy := nw (snd t) (by simp)
    have dj := nc (fst i) (by simp)
    have df := nc (snd i) (by simp)
    have cy := coord_ne ha hy dy (fun he => show False from (rev hub (snd t)).mp he)
    have cj := coord_ne hb hj dj (fun he => show False from (edge (fst i) hub).mp he)
    have already := (incidence_iff wc ha hb hy hf dy df).mp ((rev (snd i) (snd t)).mpr ht)
    unfold X Y
    rw [div_eq_div_iff cy cj, mul_comm (coord _ _ (l (snd i))), already,
      ← incidence_iff wc ha hb hx hj dx dj, rev]
  have he : X 0 = Y 0 := chain_close X Y
    (fun i hi => (key i i (.inl rfl)).mpr (.inl ⟨rfl,hi⟩))
    (fun i => (key i (i+1) (.inr rfl)).mpr (.inr rfl))
  have h := (key 0 0 (.inl rfl)).mp he
  change (0 = (0 : Fin k) ∧ (0 : Fin k) ≠ 0) ∨ (0 : Fin k) + 1 = 0 at h
  simp at h
  omega

lemma no_rectangle (a b u v : F × F) (hab : a ≠ b) (huv : u ≠ v)
    (hau : gap a u = 0) (hav : gap a v = 0)
    (hbu : gap b u = 0) (hbv : gap b v = 0) : False := by
  have hp : (a.1 - b.1) * (u.1 - v.1) = 0 := by
    unfold gap at *
    linear_combination -hau + hav + hbu - hbv
  rcases mul_eq_zero.mp hp with h|h
  · exact hab (gap_ext hau hbu (sub_eq_zero.mp h))
  · rw [gap_comm] at hau hav
    exact huv (gap_ext hau hav (sub_eq_zero.mp h))

lemma plane_free : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (plane F) := by
  rintro ⟨f⟩
  have h (i j : Fin 2) : gap (f (.inl i)) (f (.inr j)) = 0 :=
    (f.toHom.map_rel' (a := .inl i) (b := .inr j) (.inl ⟨rfl,rfl⟩)).2
  exact no_rectangle _ _ _ _ (fun he => (zero_ne_one : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (f.injective' he))) (fun he => (zero_ne_one : (0 : Fin 2) ≠ 1)
    (Sum.inr.inj (f.injective' he))) (h 0 0) (h 0 1) (h 1 0) (h 1 1)

open scoped Classical in
lemma plane_edges [Fintype F] :
    Fintype.card F ^ 2 * (Fintype.card F - 1) ≤ 2 * #(plane F).edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  have bound (v : F × F) : Fintype.card F - 1 ≤ (plane F).degree v := by
    rw [← card_neighborFinset_eq_degree]
    have eq : #(univ.erase v.1) = Fintype.card F - 1 := by simp
    rw [← eq]
    refine card_le_card_of_injOn (fun t : F => (t,v.1*t-v.2)) ?_ ?_
    · intro t ht
      rw [mem_coe] at ht
      rw [mem_coe, mem_neighborFinset]
      exact ⟨fun h => (mem_erase.mp ht).1 (congrArg Prod.fst h.symm),
        by unfold gap; dsimp; ring⟩
    · intro a _ b _ h
      exact congrArg Prod.fst h
  simpa [Fintype.card_prod,pow_two] using
    sum_le_sum (s := (univ : Finset (F × F))) (fun v _ => bound v)

open scoped Classical in
lemma lower_consequence (hk : 1 < k)
    (h : ∀ (h : ℕ) (H : SimpleGraph (Fin h)), H.Connected → H.Colorable 2 →
      ∀ s : ℕ, 0 < s → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          (completeBipartiteGraph (Fin s) (Fin s)).Free G →
          (¬ Nonempty (H ↪g G)) →
          (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
      (p : ℝ)^2 * (p - 1 : ℝ) ≤ C * extremalNumber (p^2) (pattern k) := by
  let e := Fintype.equivFin (V k)
  let H := (pattern k).map e.toEmbedding
  let i : pattern k ≃g H := Iso.map e _
  have hc := pattern_conn.map i.toHom i.surjective
  have hcol : H.Colorable 2 := pattern_col.map e.toEmbedding
  obtain ⟨C,hC,bound⟩ := h _ H hc hcol 2 (by decide)
  refine ⟨2*C, by positivity, ?_⟩
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let U := ZMod p × ZMod p
  let g := Fintype.equivFin U
  let G := (plane (ZMod p)).map g.toEmbedding
  let j : plane (ZMod p) ≃g G := Iso.map g _
  have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G :=
    fun hc => plane_free (hc.trans j.symm.isContained)
  have hn : ¬ Nonempty (H ↪g G) := by
    rintro ⟨f⟩
    exact no_induced (F := ZMod p) hk ⟨(i.toEmbedding.trans f).trans j.symm.toEmbedding⟩
  have hG := bound _ G hfree hn
  have nc : G.edgeSet.ncard = #G.edgeFinset := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  have np : Fintype.card U = p^2 := by simp [U, Fintype.card_prod, ZMod.card, pow_two]
  rw [nc, ← j.card_edgeFinset_eq, np, ← extremalNumber_congr_right i] at hG
  have b := plane_edges (F := ZMod p)
  rw [ZMod.card] at b
  have hcast : (p : ℝ)^2 * (p - 1 : ℝ) ≤ 2 * (#(plane (ZMod p)).edgeFinset : ℝ) := by
    have h1 := hp.one_le
    exact_mod_cast b
  exact hcast.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG (by norm_num))
end HMST
open Matrix
namespace HMST
open scoped Classical
variable {α : Type} [Fintype α]

/- Trace comparisons for even powers of a symmetric matrix -/

def frob (X Y : Matrix α α ℝ) := (Xᵀ * Y).trace

lemma fadd (X Y : Matrix α α ℝ) :
    2 * frob X Y ≤ frob X X + frob Y Y := by
  have h (A B : Matrix α α ℝ) :
      frob A B = ∑ i, ∑ j, A j i * B j i := by
    simp [frob, Matrix.trace, Matrix.mul_apply]
  rw [h,h,h,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (X j i - Y j i)]

def moment (A P : Matrix α α ℝ) (n m : ℕ) :=
  (P * A^n * P * A^m).trace

lemma fmom (A P : Matrix α α ℝ) (ha : Aᵀ = A) (hp : Pᵀ = P) (a b c d : ℕ) :
    frob (A^a * P * A^b) (A^c * P * A^d) = moment A P (a+c) (b+d) := by
  unfold frob moment
  rw [transpose_mul,transpose_mul,transpose_pow,transpose_pow,ha,hp,pow_add,pow_add]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (A ^ b)]
  simp only [Matrix.mul_assoc, show A^d * A^b = A^b * A^d by rw [← pow_add, ← pow_add, Nat.add_comm]]

lemma convex_mom (A P : Matrix α α ℝ) (ha : Aᵀ = A) (hp : Pᵀ = P) (a b c d : ℕ) :
    2 * moment A P (a+c) (b+d) ≤
      moment A P (a+a) (b+b) + moment A P (c+c) (d+d) := by
  simpa only [fmom A P ha hp] using fadd (A^a * P * A^b) (A^c * P * A^d)

lemma even_mom (A P : Matrix α α ℝ) (ha : Aᵀ = A) (hp : Pᵀ = P)
    (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : 1 ≤ i) (hi' : i < k) :
    moment A P (i+i) ((k-i)+(k-i)) ≤ moment A P 2 ((k-1)+(k-1)) := by
  let f (j : ℕ) := moment A P (j+j) ((k-j)+(k-j))
  have symm : f (k-1) = f 1 := by
    unfold f
    rw [show k-(k-1) = 1 by omega]
    unfold moment
    rw [Matrix.mul_assoc (P * _) P _, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  by_contra! contra
  change f 1 < f i at contra
  have step (j : ℕ) (hj : 1 < j) (hj' : j < k-1) :
      2 * f j ≤ f (j-1) + f (j+1) := by
    have h := convex_mom A P ha hp (j-1) (k-(j-1)) (j+1) (k-(j+1))
    rwa [show j-1+(j+1) = j+j by omega,
         show k-(j-1)+(k-(j+1)) = (k-j)+(k-j) by omega] at h
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Icc 1 (k-1)) f
    ⟨i,mem_Icc.mpr ⟨hi,by omega⟩⟩
  have hj' := mem_Icc.mp hj
  have h1 : f 1 < f j := contra.trans_le (hmax _ (mem_Icc.mpr ⟨hi,by omega⟩))
  have aux : ∀ r, 1 ≤ r → r ≤ j → f r = f j → False := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro hr hr' he
      have hne : r+1 ≠ 1 := by intro e; rw [e] at he; exact h1.ne he
      have hlt : r+1 ≠ k-1 := by intro e; rw [e,symm] at he; exact h1.ne he
      have h := step (r+1) (by omega) (by omega)
      have hx := hmax (r+1+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
      have hy := hmax r (mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [Nat.add_sub_cancel] at h
      exact ih (by omega) (by omega) (by linarith)
  exact aux j (by omega) le_rfl rfl

lemma max_mom (A P : Matrix α α ℝ) (ha : Aᵀ = A) (hp : Pᵀ = P)
    {k n m : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hm : 2 ≤ m) (hs : n + m = k+k) :
    moment A P n m ≤ moment A P 2 ((k-1)+(k-1)) := by
  let a := n/2
  let b := n-a
  have ha1 : 1 ≤ a := by unfold a; omega
  have hb1 : 1 ≤ b := by unfold b a; omega
  have ha2 : a < k := by unfold a; omega
  have hb2 : b < k := by unfold b a; omega
  have e := convex_mom A P ha hp a (k-a) b (k-b)
  rw [show a+b=n by unfold b; omega,show k-a+(k-b)=m by unfold b; omega] at e
  linarith only [e,even_mom A P ha hp k hk a ha1 ha2,even_mom A P ha hp k hk b hb1 hb2]

def tm (A : Matrix α α ℝ) (j : ℕ) := (A^(j+j)).trace

lemma tm_rec (A : Matrix α α ℝ) (ha : Aᵀ = A) (R : ℝ) (j : ℕ) :
    2 * R * tm A (j+1) ≤ tm A j + R^2 * tm A (j+2) := by
  have h := fadd (A^j) (R • (A^(j+2)))
  unfold frob at h
  simp only [Matrix.transpose_smul,transpose_pow,ha,Matrix.smul_mul,Matrix.mul_smul,
    ← pow_add, Matrix.trace_smul, smul_eq_mul] at h
  rw [show j+(j+2)=j+1+(j+1) by omega] at h
  unfold tm
  linarith

lemma tm_grow (A : Matrix α α ℝ) (ha : Aᵀ = A) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (h : R * tm A (k+1) ≤ tm A k) :
    R^(k+1) * tm A (k+1) ≤ Fintype.card α := by
  induction k with
  | zero =>
    simpa [tm, Matrix.trace_one] using h
  | succ k ih =>
    have h' : R * tm A (k+1) ≤ tm A k := by
      nlinarith only [tm_rec A ha R k, mul_le_mul_of_nonneg_left h hr.le]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (ih h')

lemma tm_lower (A : Matrix α α ℝ) (ha : Aᵀ = A) (u : α → ℝ) (hu : ∀ i, 0 < u i)
    (huA : A *ᵥ u = u) (hne : Nonempty α) (k : ℕ) :
    1 ≤ tm A k := by
  have hv : A ^ k *ᵥ u = u := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, huA, ih]
  have hi (i : α) : u i ^ 2 ≤ (∑ j, ((A^k) i j)^2) * ∑ j, u j ^ 2 := by
    have hv' : ∑ j, (A^k) i j * u j = u i := congrFun hv i
    rw [← hv']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← sum_mul] at hs
  have su : 0 < ∑ j, u j ^ 2 := sum_pos (fun i _ => pow_pos (hu i) _) univ_nonempty
  have eq : tm A k = ∑ i, ∑ j, ((A^k) i j)^2 := by
    unfold tm
    rw [pow_add]
    have htr : (A^k)ᵀ = A^k := by rw [transpose_pow, ha]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      have e : (A^k) j i = (A^k) i j := congrFun (congrFun htr i) j
      rw [e,pow_two]
  rw [eq]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) su

variable {β : Type} [Fintype β]

/- The contribution of walks with a repeated label -/

def mark (L : α → Finset β) (l : β) (i : α) : ℝ :=
  if l ∈ L i then 1 else 0

def common (L : α → Finset β) (i j : α) : ℝ :=
  ∑ l, mark L l i * mark L l j

def overlap (L : α → Finset β) (A : Matrix α α ℝ) (n m : ℕ) : ℝ :=
  ∑ i, ∑ j, common L i j * (A^n) i j * (A^m) j i

lemma mark_pos {δ η : Type} (L : δ → Finset η) (l : η) (i : δ) : 0 ≤ mark L l i := by
  unfold mark
  split <;> norm_num

lemma mark_sum {δ : Type} (L : δ → Finset β) (i : δ) : ∑ l, mark L l i = #(L i) := by
  simp [mark]

lemma common_pos {δ : Type} (L : δ → Finset β) (i j : δ) : 0 ≤ common L i j :=
  sum_nonneg fun l _ => mul_nonneg (mark_pos L l i) (mark_pos L l j)

lemma common_ge {δ : Type} (L : δ → Finset β) {i j : δ} {l : β} (hi : l ∈ L i) (hj : l ∈ L j) :
    1 ≤ common L i j := by
  have h := single_le_sum (s := univ) (f := fun t => mark L t i * mark L t j)
    (fun t _ => mul_nonneg (mark_pos L t i) (mark_pos L t j)) (mem_univ l)
  change 1 ≤ ∑ t, mark L t i * mark L t j
  exact le_trans (by simp [mark, hi, hj] : 1 ≤ mark L l i * mark L l j) h

lemma overlap_eq (L : α → Finset β) (A : Matrix α α ℝ) (n m : ℕ) :
    overlap L A n m = ∑ l, moment A (Matrix.diagonal (mark L l)) n m := by
  have hh (l : β) : moment A (Matrix.diagonal (mark L l)) n m =
      ∑ i, ∑ j, mark L l i * mark L l j * (A^n) i j * (A^m) j i := by
    unfold moment Matrix.trace
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  simp only [hh,overlap,common,sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma overlap_le (L : α → Finset β) (A : Matrix α α ℝ) (ha : Aᵀ = A)
    {k n m : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hm : 2 ≤ m) (hs : n + m = k + k) :
    overlap L A n m ≤ overlap L A 2 ((k-1)+(k-1)) := by
  rw [overlap_eq,overlap_eq]
  exact sum_le_sum fun l _ => max_mom A _ ha (by simp) hk hn hm hs

lemma schur_bound (B : Matrix α α ℝ) (hb : Bᵀ = B) (b0 : ∀ i j, 0 ≤ B i j)
    (u : α → ℝ) (hu : ∀ i, 0 < u i) (c : ℝ)
    (hc : ∀ i, ∑ j, B i j * u j ≤ c * u i) (x : α → ℝ) :
    (∑ i, ∑ j, B i j * x i * x j) ≤ c * ∑ i, x i ^ 2 := by
  let f (i j : α) := (B i j * u j) * (x i ^ 2 / u i)
  have h (i j : α) : 2 * (B i j * x i * x j) ≤ f i j + f j i := by
    have e : B j i = B i j := congrFun (congrFun hb i) j
    unfold f
    rw [e]
    have hi := hu i
    have hj := hu j
    field_simp
    nlinarith only [mul_nonneg (b0 i j) (sq_nonneg (u j * x i - u i * x j))]
  have ha : ∑ i, ∑ j, f i j ≤ c * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold f
    rw [← sum_mul]
    have hi := hu i
    exact (mul_le_mul_of_nonneg_right (hc i) (by positivity : 0 ≤ x i ^ 2 / u i)).trans_eq
      (by field_simp)
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [← mul_sum,sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => f j i)] at hh
  linarith

lemma mat_nonneg_pow (A : Matrix α α ℝ) (h : ∀ i j, 0 ≤ A i j)
    (n : ℕ) (i j : α) : 0 ≤ (A^n) i j := by
  induction n generalizing i with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun t _ => mul_nonneg (h i t) (ih t)

lemma overlap_short (L : α → Finset β) (A : Matrix α α ℝ) (ha : Aᵀ = A)
    (a0 : ∀ i j, 0 ≤ A i j) (u : α → ℝ) (hu : ∀ i, 0 < u i) (huA : A *ᵥ u = u)
    (ρ : ℝ) (hr : 0 ≤ ρ) (size : ∀ i, #(L i) ≤ 3)
    (rare : ∀ i l, ∑ j, A i j * mark L l j * u j ≤ ρ * u i) (t : ℕ) :
    overlap L A 2 (t+t) ≤ (3*ρ) * tm A t := by
  let B := Matrix.of fun i j => common L i j * (A^2) i j
  have hb : Bᵀ = B := by
    ext i j
    have e : (A^2) j i = (A^2) i j := congrFun (congrFun
      (show (A^2)ᵀ = A^2 by rw [transpose_pow,ha]) i) j
    change common L j i * (A^2) j i = common L i j * (A^2) i j
    rw [e,show common L j i = common L i j from sum_congr rfl (fun _ _ => mul_comm _ _)]
  have b0 (i j : α) : 0 ≤ B i j :=
    mul_nonneg (common_pos L i j) (mat_nonneg_pow _ a0 _ i j)
  have row (i : α) : ∑ j, B i j * u j ≤ 3*ρ*u i := by
    have r (x : α) : ∑ j, common L i j * A x j * u j ≤ 3 * ρ * u x := by
      unfold common
      simp only [sum_mul]
      rw [sum_comm]
      calc
        _ = ∑ l, mark L l i * ∑ j, A x j * mark L l j * u j := by
          simp only [mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ l, mark L l i * (ρ * u x) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (rare x l) (mark_pos L l i)
        _ ≤ _ := by
          rw [← sum_mul, mark_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast size i) (mul_nonneg hr (hu x).le)
    calc
      _ = ∑ x, A i x * ∑ j, common L i j * A x j * u j := by
        simp only [B, of_apply, pow_two, Matrix.mul_apply, mul_sum,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ x, A i x * (3 * ρ * u x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (r x) (a0 i x)
      _ = _ := by
        have he : ∑ x, A i x * u x = u i := congrFun huA i
        rw [← he,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  have s := sum_le_sum (s := univ) fun v _ =>
    schur_bound B hb b0 u hu (3*ρ) row (fun i => (A^t) i v)
  rw [← mul_sum] at s
  have et : (A^t)ᵀ = A^t := by rw [transpose_pow,ha]
  have eq (i j : α) : (A^t) i j = (A^t) j i := congrFun (congrFun et j) i
  have e1 : tm A t = ∑ v, ∑ i, (A^t) i v ^ 2 := by
    unfold tm
    rw [pow_add]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by rw [eq v i,pow_two]
  rw [e1]
  refine le_trans (le_of_eq ?_) s
  unfold overlap
  rw [sum_comm (f := fun v i => ∑ j, B i j * (A^t) i v * (A^t) j v)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun v j => B i j * (A^t) i v * (A^t) j v)]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add,Matrix.mul_apply,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [eq v i]
  simp only [B, of_apply]
  ring

/- Expanding traces as weighted sums over closed walks -/

def walkVal {n : ℕ} (x : Fin n → α) (y : α) (t : ℕ) : α :=
  if h : t < n then x ⟨t,h⟩ else y

def push {n : ℕ} (z : α) (x : Fin n → α) : Fin (n+1) → α :=
  Fin.cons z x

lemma whead {δ : Type} {n : ℕ} (x : Fin n → δ) (y z : δ) : walkVal (push z x) y 0 = z := by
  simp [walkVal,push,show (⟨0,by omega⟩ : Fin (n+1)) = 0 from rfl]

lemma wsucc {δ : Type} {n : ℕ} (x : Fin n → δ) (y z : δ) (t : ℕ) :
    walkVal (push z x) y (t+1) = walkVal x y t := by
  unfold walkVal
  by_cases h : t < n
  · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
    exact Fin.cons_succ (α := fun _ : Fin (n+1) => δ) z x ⟨t,h⟩
  · rw [dif_neg h,dif_neg (by omega : ¬ t+1 < n+1)]

lemma split_sum {n : ℕ} (f : (Fin (n+1) → α) → ℝ) :
    ∑ x, f x = ∑ z : α, ∑ x : Fin n → α, f (push z x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f,Fintype.sum_prod_type]
  rfl

lemma open_weight {n : ℕ} (M : Fin n → Matrix α α ℝ) (B : Matrix α α ℝ) (v y : α) :
    (B * (List.ofFn M).prod) v y =
      ∑ x : Fin n → α, B v (walkVal x y 0) *
        ∏ i, M i (x i) (walkVal x y (i.val+1)) := by
  induction n generalizing B v with
  | zero => simp [walkVal]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons, Matrix.mul_apply,split_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fin.prod_univ_succ, whead]
    simp only [Fin.val_zero, Fin.val_succ, wsucc]
    simp only [push, Fin.cons_zero,Fin.cons_succ]

def cycWt {n : ℕ} [NeZero n] (M : Fin n → Matrix α α ℝ) (x : Fin n → α) :=
  ∏ i, M i (x i) (x (i+1))

lemma trace_walk {n : ℕ} [NeZero n] (M : Fin n → Matrix α α ℝ) :
    (List.ofFn M).prod.trace = ∑ x, cycWt M x := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [List.ofFn_succ,List.prod_cons,Matrix.trace,split_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [diag_apply,open_weight]
    refine sum_congr rfl fun x _ => ?_
    have e (i : Fin (n+1)) :
        push z x (i+1) = walkVal x z i.val := by
      induction i using Fin.lastCases with
      | last => simp [Fin.last_add_one,push,walkVal]
      | cast i =>
        rw [Fin.coeSucc_eq_succ, Fin.val_castSucc]
        simp [push,walkVal]
    unfold cycWt
    rw [Fin.prod_univ_succ]
    simp only [e, Fin.val_zero, Fin.val_succ]
    simp [push]

lemma nth_cons {γ : Type} (z : γ) (l : List γ) (k : ℕ) (h : k < (z :: l).length) :
    (z :: l)[k] = if e : k = 0 then z else l[k-1]'(by simp at h; omega) := by
  cases k <;> simp

lemma double_list {n : ℕ} {i j : Fin n} (h : i < j) (A B : Matrix α α ℝ) :
    List.ofFn (fun s : Fin n => if s = i ∨ s = j then B else A) =
      List.replicate i.val A ++ (B :: (List.replicate (j.val-i.val-1) A ++
        (B :: List.replicate (n-j.val-1) A))) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_cons,List.length_replicate]
    omega
  · intro t ht ht'
    rw [List.getElem_ofFn]
    simp only [List.getElem_append,List.length_replicate,Fin.ext_iff,nth_cons,List.getElem_replicate]
    split_ifs <;> first | rfl | omega

lemma dbl_trace {n : ℕ} {i j : Fin n} (h : i < j) (A P : Matrix α α ℝ) :
    (List.ofFn (fun s : Fin n => if s = i ∨ s = j then P*A else A)).prod.trace =
      moment A P (j.val-i.val) (n-(j.val-i.val)) := by
  rw [double_list h]
  simp only [List.prod_append,List.prod_cons,List.prod_replicate]
  rw [trace_mul_comm, moment, show j.val-i.val = (j.val-i.val-1)+1 by omega,
    show n-(j.val-i.val-1+1) = ((n-j.val-1)+1)+i.val by omega, pow_add _ _ i.val,
    pow_succ', pow_succ',Nat.add_sub_cancel]
  simp only [mul_assoc]

lemma dbl_weight {η : Type} {n : ℕ} [NeZero n] {i j : Fin n} (h : i < j)
    (L : α → Finset η) (l : η) (A : Matrix α α ℝ) (x : Fin n → α) :
    cycWt (fun s : Fin n => if s = i ∨ s = j then Matrix.diagonal (mark L l)*A else A) x =
      mark L l (x i) * mark L l (x j) * cycWt (fun _ => A) x := by
  have e (s : Fin n) :
      (if s = i ∨ s = j then Matrix.diagonal (mark L l)*A else A) (x s) (x (s+1)) =
        ((if s = i then mark L l (x i) else 1) * (if s = j then mark L l (x j) else 1)) *
          A (x s) (x (s+1)) := by
    by_cases hi : s = i
    · subst s; simp [h.ne,Matrix.diagonal_mul]
    by_cases hj : s = j
    · subst s; simp [hi,Matrix.diagonal_mul]
    simp [hi,hj]
  simp only [cycWt,e,prod_mul_distrib]
  simp

lemma dbl_sum {n : ℕ} [NeZero n] {i j : Fin n} (h : i < j)
    (L : α → Finset β) (A : Matrix α α ℝ) :
    ∑ x : Fin n → α, common L (x i) (x j) * cycWt (fun _ => A) x =
      overlap L A (j.val-i.val) (n-(j.val-i.val)) := by
  simp only [common,sum_mul,overlap_eq,← dbl_trace h,trace_walk,dbl_weight h]
  exact sum_comm

lemma tm_lt_mul (A : Matrix α α ℝ) (ha : Aᵀ = A) {R : ℝ} (hr : 0 < R)
    {k : ℕ} (hk : 2 ≤ k) (h0 : 1 ≤ tm A k) (h : (Fintype.card α : ℝ) < R^k) :
    tm A (k-1) ≤ R * tm A k := by
  cases k with
  | zero => omega
  | succ k =>
    by_contra! f
    have hp := mul_le_mul_of_nonneg_left h0 (pow_pos hr (k+1)).le
    rw [mul_one] at hp
    exact h.not_ge (hp.trans (tm_grow A ha hr k f.le))

lemma overlap_adj (L : α → Finset β) (A : Matrix α α ℝ) (ha : Aᵀ = A)
    (dis : ∀ i j, A i j ≠ 0 → Disjoint (L i) (L j)) {n m : ℕ}
    (h : n = 1 ∨ m = 1) : overlap L A n m = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases he : A i j = 0
  · have hf : A j i = 0 := (congrFun (congrFun ha i) j).trans he
    rcases h with rfl|rfl <;> simp [he,hf]
  have hc : common L i j = 0 := by
    refine sum_eq_zero fun l _ => ?_
    by_cases hi : l ∈ L i
    · simp [mark, Finset.disjoint_left.mp (dis i j he) hi]
    · simp [mark,hi]
  simp [hc]

/- A union bound over pairs of positions, then degree normalization -/

lemma clean_walk (L : α → Finset β) (A : Matrix α α ℝ) (ha : Aᵀ = A)
    (a0 : ∀ i j, 0 ≤ A i j) (u : α → ℝ) (hu : ∀ i, 0 < u i) (huA : A *ᵥ u = u)
    (ρ : ℝ) (hr : 0 ≤ ρ) (size : ∀ i, #(L i) ≤ 3)
    (rare : ∀ i l, ∑ j, A i j * mark L l j * u j ≤ ρ * u i)
    (dis : ∀ i j, A i j ≠ 0 → Disjoint (L i) (L j))
    (hne : Nonempty α) (k : ℕ) [NeZero k] (hk : 2 ≤ k) (R : ℝ) (hR : 0 < R)
    (hcard : (Fintype.card α : ℝ) < R^k)
    (hsmall : ((k:ℝ)+k)^2 * (3*ρ*R) < 1) :
    ∃ x : Fin (k+k) → α, (∀ i, A (x i) (x (i+1)) ≠ 0) ∧
      ∀ i j, i ≠ j → Disjoint (L (x i)) (L (x j)) := by
  have h0 := tm_lower A ha u hu huA hne k
  have ht : 0 < tm A k := by linarith
  have hb := (overlap_short L A ha a0 u hu huA ρ hr size rare (k-1)).trans
    (mul_le_mul_of_nonneg_left (tm_lt_mul A ha hR hk h0 hcard) (by positivity))
  let w (x : Fin (k+k) → α) := cycWt (fun _ => A) x
  let f (x : Fin (k+k) → α) (i j : Fin (k+k)) :=
    if i < j then common L (x i) (x j) * w x else 0
  have nonneg (x : Fin (k+k) → α) (i j : Fin (k+k)) : 0 ≤ f x i j := by
    unfold f
    split
    · exact mul_nonneg (common_pos _ _ _) (prod_nonneg fun _ _ => a0 _ _)
    · exact le_rfl
  have cap (i j : Fin (k+k)) : ∑ x, f x i j ≤ 3*ρ*(R*tm A k) := by
    by_cases h : i < j
    · simp only [f,w,if_pos h,dbl_sum h]
      by_cases he : j.val-i.val = 1 ∨ k+k-(j.val-i.val) = 1
      · rw [overlap_adj L A ha dis he]
        positivity
      exact (overlap_le L A ha hk (by omega) (by omega) (by omega)).trans hb
    · simp only [f,if_neg h,sum_const_zero]
      positivity
  by_contra! bad
  have bound (x : Fin (k+k) → α) : w x ≤ ∑ i, ∑ j, f x i j := by
    by_cases hz : w x = 0
    · rw [hz]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg x i j
    have good : ∀ i, A (x i) (x (i+1)) ≠ 0 := fun i he =>
      hz (prod_eq_zero (mem_univ i) he)
    obtain ⟨i,j,hij,hn⟩ := bad x good
    have key (s t : Fin (k+k)) (hs : s < t) (hd : ¬ Disjoint (L (x s)) (L (x t))) :
        w x ≤ ∑ i, ∑ j, f x i j := by
      obtain ⟨l,hl,hl'⟩ := Finset.not_disjoint_iff.mp hd
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, f x i j)
        (fun i _ => sum_nonneg fun j _ => nonneg x i j) (mem_univ s))
      refine le_trans ?_ (single_le_sum (f := f x s) (fun j _ => nonneg x s j) (mem_univ t))
      simp only [f,if_pos hs]
      exact le_mul_of_one_le_left (prod_nonneg fun _ _ => a0 _ _) (common_ge L hl hl')
    rcases lt_or_gt_of_ne hij with h|h
    · exact key i j h hn
    · exact key j i h (fun hd => hn hd.symm)
  have heq : tm A k = ∑ x, w x := by
    simpa [tm,w,List.ofFn_const] using trace_walk (fun _ : Fin (k+k) => A)
  refine (lt_irrefl (tm A k)) ?_
  calc
    tm A k ≤ ∑ x, ∑ i, ∑ j, f x i j := heq.le.trans (sum_le_sum fun x _ => bound x)
    _ ≤ ∑ _i : Fin (k+k), ∑ _j : Fin (k+k), 3*ρ*(R*tm A k) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => cap i j
    _ = (((k:ℝ)+k)^2 * (3*ρ*R)) * tm A k := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
      ring
    _ < tm A k := mul_lt_of_lt_one_left ht hsmall

lemma color_cycle (L : α → Finset β) (N : α → Finset α)
    (sym : ∀ i j, j ∈ N i → i ∈ N j) (pos : ∀ i, (N i).Nonempty)
    (ρ : ℝ) (hr : 0 ≤ ρ) (size : ∀ i, #(L i) ≤ 3)
    (rare : ∀ i l, (#{j ∈ N i | l ∈ L j} : ℝ) ≤ ρ * #(N i))
    (dis : ∀ i j, j ∈ N i → Disjoint (L i) (L j))
    (hne : Nonempty α) (k : ℕ) [NeZero k] (hk : 2 ≤ k) (R : ℝ) (hR : 0 < R)
    (hcard : (Fintype.card α : ℝ) < R^k)
    (hsmall : ((k:ℝ)+k)^2 * (3*ρ*R) < 1) :
    ∃ x : Fin (k+k) → α, (∀ i, x (i+1) ∈ N (x i)) ∧
      ∀ i j, i ≠ j → Disjoint (L (x i)) (L (x j)) := by
  let u (i : α) : ℝ := Real.sqrt #(N i)
  have hu (i : α) : 0 < u i := Real.sqrt_pos.2 (by exact_mod_cast card_pos.2 (pos i))
  have sq (i : α) : u i * u i = #(N i) := Real.mul_self_sqrt (by positivity)
  let A := Matrix.of fun i j => if j ∈ N i then (u i * u j)⁻¹ else (0 : ℝ)
  have ha : Aᵀ = A := by
    ext i j
    simp [A,show i ∈ N j ↔ j ∈ N i from ⟨sym j i,sym i j⟩,mul_comm]
  have a0 (i j : α) : 0 ≤ A i j := by
    simp only [A,of_apply]
    split
    · exact inv_nonneg.2 (mul_pos (hu i) (hu j)).le
    · exact le_rfl
  have hm (i j : α) (h : A i j ≠ 0) : j ∈ N i := by
    by_contra he
    simp [A,he] at h
  have hmul (i j : α) : A i j * u j * u i = if j ∈ N i then 1 else 0 := by
    simp only [A,of_apply]
    split
    · rw [mul_assoc,mul_comm (u j),inv_mul_cancel₀ (mul_pos (hu i) (hu j)).ne']
    · simp
  have huA : A *ᵥ u = u := by
    ext i
    apply mul_right_cancel₀ (hu i).ne'
    simp [mulVec,dotProduct,sum_mul,hmul,sq]
  have hrare (i : α) (l : β) : ∑ j, A i j * mark L l j * u j ≤ ρ * u i := by
    apply le_of_mul_le_mul_right _ (hu i)
    rw [sum_mul,mul_assoc,sq]
    refine le_trans (le_of_eq ?_) (rare i l)
    rw [← sum_boole]
    rw [← sum_filter]
    have hf : (univ.filter fun j => j ∈ N i) = N i := by ext; simp
    conv_rhs => rw [← hf, sum_filter,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_right_comm (A i j),mul_right_comm _ (mark L l j), hmul]
    by_cases hj : j ∈ N i <;> simp [mark,hj]
  obtain ⟨x,hx,hd⟩ := clean_walk L A ha a0 u hu huA ρ hr size hrare
    (fun i j h => dis i j (hm i j h)) hne k hk R hR hcard hsmall
  exact ⟨x,fun i => hm _ _ (hx i),hd⟩
end HMST
namespace HMST
open scoped Classical

variable {α β γ : Type}

/- Trimming a bipartite relation to two prescribed minimum degrees -/

def nb (r : α → β → Prop) (t : Finset β) (i : α) := t.filter (r i)
def block (r : α → β → Prop) (s : Finset α) (t : Finset β) :=
  (s ×ˢ t).filter fun p => r p.1 p.2

lemma block_mem {r : α → β → Prop} {s : Finset α} {t : Finset β} {i : α} {j : β} :
    (i,j) ∈ block r s t ↔ i ∈ s ∧ j ∈ t ∧ r i j := by
  simp [block,and_assoc]

lemma nb_mem {r : α → β → Prop} {t : Finset β} {i : α} {j : β} :
    j ∈ nb r t i ↔ j ∈ t ∧ r i j := mem_filter

lemma block_flip (r : α → β → Prop) (s : Finset α) (t : Finset β) :
    #(block r s t) = #(block (flip r) t s) := by
  apply card_bij' (fun e _ => e.swap) (fun e _ => e.swap)
  all_goals
    rintro ⟨i,j⟩ h
    simp only [Prod.swap_prod_mk, block_mem] at h ⊢
  all_goals exact ⟨h.2.1,h.1,h.2.2⟩

lemma block_count (r : α → β → Prop) (s : Finset α) (t : Finset β) :
    (#(block r s t) : ℝ) = ∑ i ∈ s, (#(nb r t i) : ℝ) := by
  simp only [block,nb,← sum_boole,sum_product]

lemma block_sub {r : α → β → Prop} {s s' : Finset α} {t t' : Finset β}
    (hs : s' ⊆ s) (ht : t' ⊆ t) : block r s' t' ⊆ block r s t := by
  exact filter_subset_filter _ (product_subset_product hs ht)

lemma trim (r : α → β → Prop) (s : Finset α) (t : Finset β) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * #s + b * #t < (#(block r s t) : ℝ)) :
    ∃ S ⊆ s, ∃ T ⊆ t, (block r S T).Nonempty ∧
      (#(block r s t) : ℝ) - (a * #s + b * #t) ≤ #(block r S T) ∧
      (∀ i ∈ S, a ≤ #(nb r T i)) ∧ (∀ j ∈ T, b ≤ #(nb (flip r) S j)) := by
  let f (p : Finset α × Finset β) : ℝ :=
    #(block r p.1 p.2) - (a * #p.1 + b * #p.2)
  let U := s.powerset ×ˢ t.powerset
  have hu : (s,t) ∈ U := by simp [U]
  obtain ⟨⟨S,T⟩,hst,hm⟩ := exists_max_image U f ⟨_,hu⟩
  simp only [U,mem_product,mem_powerset] at hst
  have hmax := hm _ hu
  simp only [f] at hmax
  have hp : 0 ≤ a * #S + b * #T := by positivity
  refine ⟨S,hst.1,T,hst.2,card_pos.mp (by exact_mod_cast
    (by linarith : (0:ℝ) < #(block r S T))),by linarith,?_,?_⟩
  · intro i hi
    have e := hm (S.erase i,T) (mem_product.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans hst.1),mem_powerset.mpr hst.2⟩)
    simp only [f,block_count,sum_erase_eq_sub hi,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨_,hi⟩),Nat.cast_one] at e
    linarith
  · intro j hj
    have e := hm (S,T.erase j) (mem_product.mpr ⟨mem_powerset.mpr hst.1,mem_powerset.mpr
      ((erase_subset _ _).trans hst.2)⟩)
    simp only [f,block_flip r,block_count (flip r),sum_erase_eq_sub hj,card_erase_of_mem hj,
      Nat.cast_sub (card_pos.mpr ⟨_,hj⟩),Nat.cast_one] at e
    linarith
end HMST
namespace HMST
open scoped Classical
variable {α : Type}

variable {β : Type}

variable {k : ℕ} [NeZero k]

/- Recovering the two alternating sides of the ring -/

def evenPos (i : Fin k) : Fin (k+k) := ⟨2*i.val,by omega⟩
def oddPos (i : Fin k) : Fin (k+k) := ⟨2*i.val+1,by omega⟩

lemma fin_next (i : Fin k) : (i+1).val = if i.val+1 = k then 0 else i.val+1 := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [Fin.val_add_one]
    simp [Fin.ext_iff]

lemma evenNext (i : Fin k) : evenPos i + 1 = oddPos i := by
  apply Fin.ext
  rw [fin_next]
  split <;> simp only [evenPos,oddPos] at *
  omega

lemma oddNext (i : Fin k) : oddPos i + 1 = evenPos (i+1) := by
  apply Fin.ext
  rw [fin_next]
  change _ = 2 * (i+1).val
  rw [fin_next]
  split_ifs <;> unfold oddPos at * <;> simp at * <;> omega

def atPos : Fin k ⊕ Fin k → Fin (k+k) := Sum.elim oddPos evenPos

lemma atPos_inj {m : ℕ} : Function.Injective (atPos (k := m)) := by
  rintro (i|i) (j|j) h <;> simp [atPos,evenPos,oddPos,Fin.ext_iff] at h ⊢ <;> omega

def alt {γ δ : Type} (r : γ → δ → Prop) : γ ⊕ δ → γ ⊕ δ → Prop
  | .inl x, .inr y | .inr y, .inl x => r x y
  | _, _ => False

open scoped Fin.NatCast in
lemma alternate {γ δ : Type} (r : γ → δ → Prop) (l : γ → Finset β) (d : δ → Finset β)
    (x : Fin (k+k) → γ ⊕ δ) (hx : ∀ i, alt r (x i) (x (i+1)))
    (hd : ∀ i j, i ≠ j → Disjoint (Sum.elim l d (x i)) (Sum.elim l d (x j))) :
    ∃ a : Fin k → γ, ∃ b : Fin k → δ, (∀ i, r (a i) (b i) ∧ r (a i) (b (i+1))) ∧
      ∀ i j : Fin k ⊕ Fin k, i ≠ j →
        Disjoint (Sum.elim (l ∘ a) (d ∘ b) i) (Sum.elim (l ∘ a) (d ∘ b) j) := by
  obtain ⟨y,hy,he,hy0⟩ : ∃ y : Fin (k+k) → γ ⊕ δ, (∀ i, alt r (y i) (y (i+1))) ∧
      (∀ i j, i ≠ j → Disjoint (Sum.elim l d (y i)) (Sum.elim l d (y j))) ∧
      ∃ z, y 0 = .inr z := by
    cases hv : x 0 with
    | inr z => exact ⟨x,hx,hd,z,hv⟩
    | inl z =>
      refine ⟨fun i => x (i+1),fun i => hx (i+1),fun i j h =>
        hd _ _ (fun e => h (add_right_cancel e)),?_⟩
      have h := hx 0
      rw [hv] at h
      cases ht : x (0+1) with
      | inr t => exact ⟨t,ht⟩
      | inl t => rw [ht] at h; exact h.elim
  have step (i : Fin k) (hi : ∃ z, y (evenPos i) = .inr z) :
      (∃ z, y (oddPos i) = .inl z) ∧ (∃ z, y (evenPos (i+1)) = .inr z) := by
    obtain ⟨z,hz⟩ := hi
    have h := hy (evenPos i)
    have g := hy (oddPos i)
    rw [hz,evenNext] at h
    rw [oddNext] at g
    cases ht : y (oddPos i) with
    | inr t => rw [ht] at h; exact h.elim
    | inl t =>
      refine ⟨⟨t,rfl⟩,?_⟩
      rw [ht] at g
      cases hs : y (evenPos (i+1)) with
      | inr s => exact ⟨s,rfl⟩
      | inl s => rw [hs] at g; exact g.elim
  have ev (i : Fin k) : ∃ z, y (evenPos i) = .inr z := by
    have aux (n : ℕ) : ∃ z, y (evenPos (n : Fin k)) = .inr z := by
      induction n with
      | zero => rw [Nat.cast_zero]; exact hy0
      | succ n ih => rw [Nat.cast_succ]; exact (step _ ih).2
    simpa using aux i.val
  choose a ha using fun i => (step i (ev i)).1
  choose b hb using ev
  refine ⟨a,b,fun i => ?_,?_⟩
  · have h := hy (evenPos i)
    have g := hy (oddPos i)
    rw [evenNext,ha,hb] at h
    rw [oddNext,ha,hb] at g
    exact ⟨h,g⟩
  · have eq (i : Fin k ⊕ Fin k) :
        Sum.elim (l ∘ a) (d ∘ b) i = Sum.elim l d (y (atPos i)) := by
      cases i <;> simp [atPos,ha,hb]
    intro i j h
    rw [eq,eq]
    exact he _ _ (atPos_inj.ne h)

def liftNb {δ : Type} (t : Finset α) (p : α → Prop) (e : ↥t ↪ δ) :=
  (t.attach.filter (fun v => p v.val)).map e

lemma lift_card {δ : Type} (t : Finset α) (p : α → Prop) (e : ↥t ↪ δ) :
    #(liftNb t p e) = #(t.filter p) := by
  rw [liftNb,card_map]
  apply card_bij (fun v _ => v.val)
  · intro v h
    exact mem_filter.mpr ⟨v.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro v hv
    exact ⟨⟨v,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_attach _ _,(mem_filter.mp hv).2⟩,rfl⟩

lemma lift_rare {δ : Type} (t : Finset α) (p : α → Prop) (e : ↥t ↪ δ)
    (q : δ → Prop) (r : α → Prop) [DecidablePred q] [DecidablePred r] (h : ∀ v : ↥t, q (e v) ↔ r v.val) :
    #{j ∈ liftNb t p e | q j} = #{j ∈ t.filter p | r j} := by
  rw [liftNb,filter_map,card_map]
  apply card_bij (fun v _ => v.val)
  · intro v hv
    simp only [mem_filter] at hv ⊢
    exact ⟨⟨v.property,hv.1.2⟩,(h v).mp hv.2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro v hv
    simp only [mem_filter] at hv
    refine ⟨⟨v,hv.1.1⟩,?_,rfl⟩
    simp only [mem_filter]
    exact ⟨⟨mem_attach _ _,hv.1.2⟩,(h _).mpr hv.2⟩

variable [Fintype β]

lemma bicycle (s t : Finset α) (r : α → α → Prop) (L : α → Finset β)
    (dis : ∀ i ∈ s, ∀ j ∈ t, r i j → Disjoint (L i) (L j))
    (size : ∀ i, #(L i) ≤ 3) (a b ρ : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ ρ)
    (big : a * #s + b * #t < (#(block r s t) : ℝ))
    (rare₁ : ∀ i ∈ s, ∀ l, (#{j ∈ nb r t i | l ∈ L j} : ℝ) ≤ ρ * a)
    (rare₂ : ∀ j ∈ t, ∀ l, (#{i ∈ nb (flip r) s j | l ∈ L i} : ℝ) ≤ ρ * b)
    (hk : 2 ≤ k) (R : ℝ) (hR : 0 < R)
    (hcard : (#s : ℝ) + #t < R^k)
    (hsmall : ((k:ℝ)+k)^2 * (3*ρ*R) < 1) :
    ∃ x y : Fin k → α, (∀ i, r (x i) (y i) ∧ r (x i) (y (i+1))) ∧
      (∀ i, x i ∈ s ∧ y i ∈ t) ∧
      ∀ i j : Fin k ⊕ Fin k, i ≠ j →
        Disjoint (Sum.elim (L ∘ x) (L ∘ y) i) (Sum.elim (L ∘ x) (L ∘ y) j) := by
  obtain ⟨S,hS,T,hT,⟨⟨u,v⟩,huv⟩,_,h1,h2⟩ := trim r s t a b ha.le hb.le big
  let e : ↥S ↪ ↥S ⊕ ↥T := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let f : ↥T ↪ ↥S ⊕ ↥T := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  let M : ↥S ⊕ ↥T → Finset (↥S ⊕ ↥T) := Sum.elim
    (fun i => liftNb T (r i.val) f) (fun j => liftNb S (flip r j.val) e)
  let lab : ↥S ⊕ ↥T → Finset β := Sum.elim (fun i => L i.val) (fun j => L j.val)
  have mm (i j : ↥S ⊕ ↥T) : j ∈ M i ↔ alt (fun a b => r a.val b.val) i j := by
    have ml (i : ↥S) (j : ↥S ⊕ ↥T) : j ∈ M (.inl i) ↔ ∃ v : ↥T, r i.val v.val ∧ Sum.inr v = j := by
      change j ∈ liftNb T (r i.val) f ↔ _
      rw [liftNb,mem_map]
      simp only [mem_filter,mem_attach,true_and]
      rfl
    have mr (i : ↥T) (j : ↥S ⊕ ↥T) : j ∈ M (.inr i) ↔ ∃ v : ↥S, r v.val i.val ∧ Sum.inl v = j := by
      change j ∈ liftNb S (flip r i.val) e ↔ _
      rw [liftNb,mem_map]
      simp only [mem_filter,mem_attach,true_and]
      rfl
    cases i <;> cases j <;> simp only [ml,mr,alt,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,and_false,exists_false,exists_eq_right]
  have ms (i j : ↥S ⊕ ↥T) : j ∈ M i → i ∈ M j := by
    rw [mm,mm]
    cases i <;> cases j <;> exact id
  have md (i j : ↥S ⊕ ↥T) : j ∈ M i → Disjoint (lab i) (lab j) := by
    rw [mm]
    rcases i with i|i <;> rcases j with j|j <;> intro h
    · exact h.elim
    · exact dis _ (hS i.property) _ (hT j.property) h
    · exact (dis _ (hS j.property) _ (hT i.property) h).symm
    · exact h.elim
  have mp (i : ↥S ⊕ ↥T) : (M i).Nonempty := by
    apply card_pos.mp
    rcases i with i|i
    · change 0 < #(liftNb T (r i.val) f)
      rw [lift_card]
      exact_mod_cast ha.trans_le (h1 _ i.property)
    · change 0 < #(liftNb S (flip r i.val) e)
      rw [lift_card]
      exact_mod_cast hb.trans_le (h2 _ i.property)
  have mr (i : ↥S ⊕ ↥T) (l : β) :
      (#{j ∈ M i | l ∈ lab j} : ℝ) ≤ ρ * #(M i) := by
    rcases i with i|i
    · simp only [M,Sum.elim_inl,lift_card,
        lift_rare T (r i.val) f (fun j => l ∈ lab j) (fun j => l ∈ L j) (fun _ => Iff.rfl)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 _ i.property) hr)
      refine le_trans ?_ (rare₁ _ (hS i.property) l)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset_filter (r i.val) hT)))
    · simp only [M,Sum.elim_inr,lift_card,
        lift_rare S (flip r i.val) e (fun j => l ∈ lab j) (fun j => l ∈ L j) (fun _ => Iff.rfl)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 _ i.property) hr)
      refine le_trans ?_ (rare₂ _ (hT i.property) l)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset_filter (flip r i.val) hS)))
  have ne : Nonempty (↥S ⊕ ↥T) := ⟨.inl ⟨u,(block_mem.mp huv).1⟩⟩
  have mc : (Fintype.card (↥S ⊕ ↥T) : ℝ) < R^k := by
    simp only [Fintype.card_sum,Fintype.card_coe,Nat.cast_add]
    exact lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr (card_le_card hS))
      (Nat.cast_le.mpr (card_le_card hT))) hcard
  obtain ⟨w,hw,hd⟩ := color_cycle lab M ms mp ρ hr (by rintro (i|i) <;> exact size i.val)
    mr md ne k hk R hR mc hsmall
  obtain ⟨x,y,hxy,hdis⟩ := alternate (fun (i : ↥S) (j : ↥T) => r i.val j.val)
    (fun i => L i.val) (fun j => L j.val) w (fun i => (mm _ _).mp (hw i)) hd
  exact ⟨fun i => (x i).val,fun i => (y i).val,hxy,fun i =>
    ⟨hS (x i).property,hT (y i).property⟩,hdis⟩
end HMST
namespace HMST
open N
open scoped Classical
variable {k : ℕ} [NeZero k] {β γ : Type}

variable {α : Type}
open scoped Classical

/- Embedding the pattern from a cycle of disjoint triples -/

abbrev Tri (α : Type) := α × α × α
def labs (t : Tri α) : Finset α := {t.1,t.2.1,t.2.2}

lemma labs_size (t : Tri α) : #(labs t) ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))

structure Star (G : SimpleGraph α) (u v : α) (t : Tri α) : Prop where
  center : G.Adj u t.1
  first : G.Adj t.1 t.2.1
  second : G.Adj t.1 t.2.2
  distinct : t.2.1 ≠ t.2.2
  avoid : u ∉ labs t ∧ v ∉ labs t

def val3 (t : Tri α) : Fin 3 → α := ![t.1,t.2.1,t.2.2]

lemma val3_mem (t : Tri α) (i : Fin 3) : val3 t i ∈ labs t := by
  fin_cases i <;> simp [labs,val3]

lemma val3_inj {G : SimpleGraph α} {u v : α} {t : Tri α}
    (h : Star G u v t) : Function.Injective (val3 t) := by
  intro i j e
  fin_cases i <;> fin_cases j <;>
    simp [val3,h.first.ne,h.second.ne,h.distinct,h.first.ne.symm,h.second.ne.symm,
      h.distinct.symm] at e ⊢

abbrev Slots (k : ℕ) := Bool ⊕ ((Fin k ⊕ Fin k) × Fin 3)

def slot : V k → Slots k
  | .inl hub => .inl false
  | .inr hub => .inl true
  | .inl (mid i) => .inr (.inr i,0)
  | .inr (mid i) => .inr (.inl i,0)
  | .inl (fst i) => .inr (.inl i,1)
  | .inl (snd i) => .inr (.inl i,2)
  | .inr (fst i) => .inr (.inr i,1)
  | .inr (snd i) => .inr (.inr i,2)

lemma slot_inj {m : ℕ} : Function.Injective (slot (k := m)) := by
  let decode : Slots m → V m
    | .inl false => .inl hub
    | .inl true => .inr hub
    | .inr (.inl i,j) => ![.inr (mid i),.inl (fst i),.inl (snd i)] j
    | .inr (.inr i,j) => ![.inl (mid i),.inr (fst i),.inr (snd i)] j
  have inv : Function.LeftInverse decode slot := by
    rintro (a|a) <;> cases a <;> rfl
  exact inv.injective

lemma star_copy (G : SimpleGraph α) {c w : α} (cw : c ≠ w) (x y : Fin k → Tri α)
    (xs : ∀ i, Star G c w (x i)) (ys : ∀ i, Star G w c (y i))
    (cross : ∀ i j, i = j ∨ i+1 = j →
      G.Adj (x i).2.1 (y j).2.1 ∧ G.Adj (x i).2.2 (y j).2.2)
    (dis : ∀ i j : Fin k ⊕ Fin k, i ≠ j →
        Disjoint (Sum.elim (labs ∘ x) (labs ∘ y) i) (Sum.elim (labs ∘ x) (labs ∘ y) j)) :
    (pattern k) ⊑ G := by
  let tr := Sum.elim x y
  let root (b : Bool) := if b then w else c
  let f : Slots k → α := Sum.elim root (fun p => val3 (tr p.1) p.2)
  have av (b : Bool) (i : Fin k ⊕ Fin k) : root b ∉ labs (tr i) := by
    cases b <;> rcases i with i|i
    · exact (xs i).avoid.1
    · exact (ys i).avoid.2
    · exact (xs i).avoid.2
    · exact (ys i).avoid.1
  have fi : Function.Injective f := by
    rintro (b|⟨i,u⟩) (d|⟨j,v⟩) he
    · cases b <;> cases d <;> simp [f,root,cw,cw.symm] at he ⊢
    · exact (av b j (he.symm ▸ val3_mem (tr j) v : f (.inl b) ∈ labs (tr j))).elim
    · exact (av d i (he ▸ val3_mem (tr i) u : f (.inl d) ∈ labs (tr i))).elim
    · change val3 (tr i) u = val3 (tr j) v at he
      have eq : i = j := by
        by_contra h
        have h0 : Disjoint (labs (tr i)) (labs (tr j)) := by
          cases i <;> cases j <;> exact dis _ _ h
        exact Finset.disjoint_left.mp h0 (val3_mem (tr i) u)
          (show val3 (tr i) u ∈ labs (tr j) from he.symm ▸ val3_mem (tr j) v)
      subst j
      have hi : Function.Injective (val3 (tr i)) := by
        cases i with
        | inl i => exact val3_inj (xs i)
        | inr i => exact val3_inj (ys i)
      rw [hi he]
  have adj (a b : N k) (h : link a b) : G.Adj (f (slot (.inl a))) (f (slot (.inr b))) := by
    cases a <;> cases b <;> simp only [link] at h <;> try contradiction
    · exact (xs _).center
    · exact (ys _).center.symm
    · subst_vars; exact (ys _).first
    · subst_vars; exact (ys _).second
    · subst_vars; exact (xs _).first.symm
    · exact (cross _ _ (h.imp_left And.left)).1
    · subst_vars; exact (xs _).second.symm
    · exact (cross _ _ h).2
  refine ⟨⟨⟨f ∘ slot,?_⟩, fi.comp slot_inj⟩⟩
  rintro (a|a) (b|b) h
  · exact h.elim
  · exact adj a b h
  · exact (adj b a h).symm
  · exact h.elim

lemma fiber_bound (s : Finset α) (t : Finset β) (f : α → β) (b : ℝ)
    (hf : ∀ i ∈ s, f i ∈ t)
    (hs : ∀ j ∈ t, (#{i ∈ s | f i = j} : ℝ) ≤ b) :
    (#s : ℝ) ≤ #t * b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (s := s) (fun _ h => hf _ h),Nat.cast_sum]
  simpa using sum_le_sum hs

lemma by_inj (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ i ∈ s, f i ∈ t) (he : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) :
    (#s : ℝ) ≤ (#t : ℝ) :=
  Nat.cast_le.mpr (card_le_card_of_injOn f (fun _ h => hf _ h) (fun _ h _ g e => he _ h _ g e))

lemma bound3 (s : Finset α) (p q r : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (h : ∀ i ∈ s, p i ∨ q i ∨ r i) :
    (#s : ℝ) ≤ (#(s.filter p) : ℝ) + #(s.filter q) + #(s.filter r) := by
  have he : s ⊆ s.filter p ∪ s.filter q ∪ s.filter r := by
    intro i hi
    simp [hi,h _ hi]
  exact_mod_cast (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/- Bounding labels on auxiliary neighbors by codegrees -/

def co (G : SimpleGraph α) (s : Finset α) (x y : α) :=
  s.filter fun z => G.Adj x z ∧ G.Adj y z

def low (G : SimpleGraph α) (s : Finset α) (D : ℝ) (x y : α) :=
  if (#(co G s x y) : ℝ) ≤ D then co G s x y else ∅

lemma low_card (G : SimpleGraph α) (s : Finset α) {D : ℝ} (h : 0 ≤ D) (x y : α) :
    (#(low G s D x y) : ℝ) ≤ D := by
  unfold low
  split
  · assumption
  · simpa

lemma low_mem {G : SimpleGraph α} {s : Finset α} {D : ℝ} {x y z : α} :
    z ∈ low G s D x y ↔ z ∈ s ∧ G.Adj x z ∧ G.Adj y z ∧ (#(co G s x y) : ℝ) ≤ D := by
  unfold low
  split <;> simp_all [co]

lemma co_comm (G : SimpleGraph α) (s : Finset α) (x y : α) :
    co G s x y = co G s y x := by
  ext; simp [co,and_comm]

def fits (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) (c : α)
    (l r : Tri α) : Prop :=
  r.1 ∈ low G t D c r.2.1 ∧ r.1 ∈ low G t D c r.2.2 ∧
  r.2.1 ∈ low G s E l.2.1 r.1 ∧ r.2.2 ∈ low G s E l.2.2 r.1

lemma fits_rare (G : SimpleGraph α) (s t : Finset α) (D E : ℝ)
    (hd : 0 ≤ D) (he : 0 ≤ E) (c : α) (l : Tri α) (Y : Finset (Tri α))
    (hy : ∀ r ∈ Y, fits G s t D E c l r) (v : α) :
    (#{r ∈ Y | v ∈ labs r} : ℝ) ≤ E^2 + 2*D*E := by
  let B := Y.filter (fun r => v ∈ labs r)
  have hh (r : Tri α) (hr : r ∈ B) := hy r (mem_filter.mp hr).1
  have h0 (r : Tri α) (hr : r ∈ B) : r.1 = v ∨ r.2.1 = v ∨ r.2.2 = v := by
    simpa [labs,eq_comm] using (mem_filter.mp hr).2
  refine (bound3 B (fun r => r.1 = v) (fun r => r.2.1 = v) (fun r => r.2.2 = v) h0).trans ?_
  have h1 : (#{r ∈ B | r.1 = v} : ℝ) ≤ E^2 := by
    refine (by_inj _ ((low G s E l.2.1 v) ×ˢ (low G s E l.2.2 v)) Prod.snd ?_ ?_).trans ?_
    · intro r hr
      obtain ⟨h,e⟩ := mem_filter.mp hr
      rw [← e]
      exact mem_product.mpr (hh _ h).2.2
    · intro i hi j hj h
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
    · rw [card_product,Nat.cast_mul,pow_two]
      exact mul_le_mul (low_card _ _ he _ _) (low_card _ _ he _ _) (by positivity) he
  have h2 : (#{r ∈ B | r.2.1 = v} : ℝ) ≤ D*E := by
    refine (fiber_bound _ (low G t D c v) Prod.fst E ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (low_card _ _ hd _ _) he)
    · intro r hr
      obtain ⟨h,e⟩ := mem_filter.mp hr
      rw [← e]
      exact (hh _ h).1
    · intro z _
      refine (by_inj _ (low G s E l.2.2 z) (fun r => r.2.2) ?_ ?_).trans (low_card _ _ he _ _)
      · intro r hr
        obtain ⟨h,e⟩ := mem_filter.mp hr
        rw [← e]
        exact (hh _ (mem_filter.mp h).1).2.2.2
      · intro i hi j hj h
        simp only [mem_filter] at hi hj
        exact Prod.ext (hi.2.trans hj.2.symm) (Prod.ext (hi.1.2.trans hj.1.2.symm) h)
  have h3 : (#{r ∈ B | r.2.2 = v} : ℝ) ≤ D*E := by
    refine (fiber_bound _ (low G t D c v) Prod.fst E ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (low_card _ _ hd _ _) he)
    · intro r hr
      obtain ⟨h,e⟩ := mem_filter.mp hr
      rw [← e]
      exact (hh _ h).2.1
    · intro z _
      refine (by_inj _ (low G s E l.2.1 z) (fun r => r.2.1) ?_ ?_).trans (low_card _ _ he _ _)
      · intro r hr
        obtain ⟨h,e⟩ := mem_filter.mp hr
        rw [← e]
        exact (hh _ (mem_filter.mp h).1).2.2.1
      · intro i hi j hj h
        simp only [mem_filter] at hi hj
        exact Prod.ext (hi.2.trans hj.2.symm) (Prod.ext h (hi.1.2.trans hj.1.2.symm))
  linarith

def stars (G : SimpleGraph α) (s t : Finset α) (w c : α) :=
  (s ×ˢ t ×ˢ t).filter (Star G w c)

def capDeg (G : SimpleGraph α) (s t : Finset α) (a : ℝ) :=
  ∀ x ∈ s, (#(nb G.Adj t x) : ℝ) ≤ a

lemma stars_size (G : SimpleGraph α) (s t : Finset α) {a b : ℝ}
    (_ha : 0 ≤ a) (h1 : capDeg G s t a) (h2 : capDeg G t s b)
    {w : α} (hw : w ∈ t) (c : α) : (#(stars G s t w c) : ℝ) ≤ b * a^2 := by
  refine (fiber_bound _ (nb G.Adj s w) Prod.fst (a^2) ?_ ?_).trans
    (mul_le_mul_of_nonneg_right (h2 w hw) (sq_nonneg _))
  · intro r hr
    obtain ⟨h,g⟩ := mem_filter.mp hr
    exact nb_mem.mpr ⟨(mem_product.mp h).1,g.center⟩
  · intro z hz
    let S := nb G.Adj t z
    refine (by_inj _ (S ×ˢ S) Prod.snd ?_ ?_).trans ?_
    · intro r hr
      obtain ⟨hr,e⟩ := mem_filter.mp hr
      obtain ⟨h,g⟩ := mem_filter.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_product.mp h).2
      subst z
      exact mem_product.mpr ⟨nb_mem.mpr ⟨hx,g.first⟩,nb_mem.mpr ⟨hy,g.second⟩⟩
    · intro i hi j hj e
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
    · rw [card_product,Nat.cast_mul,← pow_two]
      exact pow_le_pow_left₀ (by positivity) (h1 z (nb_mem.mp hz).1) _

def auxR (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) (w c : α) (l r : Tri α) : Prop :=
  w ≠ c ∧ Disjoint (labs l) (labs r) ∧ fits G s t D E c l r ∧ fits G t s E D w r l

def auxE (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) (w c : α) :=
  block (auxR G s t D E w c) (stars G s t w c) (stars G t s c w)

lemma aux_copy [Fintype α] {k : ℕ} [NeZero k] (G : SimpleGraph α) (s t : Finset α)
    (D E : ℝ) (hd : 0 ≤ D) (he : 0 ≤ E) (w c : α)
    (a b ρ : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ ρ)
    (big : a * #(stars G s t w c) + b * #(stars G t s c w) < (#(auxE G s t D E w c) : ℝ))
    (rare₁ : E^2 + 2*D*E ≤ ρ*a) (rare₂ : D^2 + 2*E*D ≤ ρ*b)
    (hk : 2 ≤ k) (R : ℝ) (hR : 0 < R)
    (hcard : (#(stars G s t w c) : ℝ) + #(stars G t s c w) < R^k)
    (hsmall : ((k:ℝ)+k)^2 * (3*ρ*R) < 1) :
    (pattern k) ⊑ G := by
  let X := stars G s t w c
  let Y := stars G t s c w
  let r := auxR G s t D E w c
  have h : b * #Y + a * #X < (#(block (flip r) Y X) : ℝ) := by
    rw [← block_flip, add_comm]
    exact big
  have h1 (j : Tri α) (_ : j ∈ Y) (l : α) :
      (#{i ∈ nb (flip r) X j | l ∈ labs i} : ℝ) ≤ ρ*b :=
    (fits_rare G t s E D he hd w j _ (fun _ h => (nb_mem.mp h).2.2.2.2) l).trans rare₂
  have h2 (i : Tri α) (_ : i ∈ X) (l : α) :
      (#{j ∈ nb (flip (flip r)) Y i | l ∈ labs j} : ℝ) ≤ ρ*a :=
    (fits_rare G s t D E hd he c i _ (fun _ h => (nb_mem.mp h).2.2.2.1) l).trans rare₁
  obtain ⟨x,y,hxy,hm,hdis⟩ := bicycle Y X (flip r) labs
    (fun _ _ _ _ h => h.2.1.symm) labs_size b a ρ hb ha hr h h1 h2 hk R hR
    (by rw [add_comm]; exact hcard) hsmall
  refine star_copy G (c := c) (w := w) (hxy 0).1.1.symm x y
    (fun i => (mem_filter.mp (hm i).1).2) (fun i => (mem_filter.mp (hm i).2).2) ?_ hdis
  intro i j hij
  have he : r (y j) (x i) := by
    rcases hij with rfl|rfl
    · exact (hxy _).1
    · exact (hxy _).2
  exact ⟨(low_mem.mp he.2.2.1.2.2.1).2.1.symm,(low_mem.mp he.2.2.1.2.2.2).2.1.symm⟩

/- Extending paths while avoiding repeated vertices and large codegrees -/

def waste (G : SimpleGraph α) (s t : Finset α) (D : ℝ) :=
  ∑ j ∈ s, ∑ a ∈ s, if D < (#(co G t j a) : ℝ) then (#(co G t j a) : ℝ) else 0

def discard (G : SimpleGraph α) (s t : Finset α) (D : ℝ) (x j : α) :=
  (nb G.Adj s x).filter (fun a => D < (#(co G t j a) : ℝ))

lemma waste_count (G : SimpleGraph α) (s t : Finset α) (D : ℝ) :
    waste G s t D = ∑ p ∈ t ×ˢ s, if G.Adj p.1 p.2 then
      (#(discard G s t D p.1 p.2) : ℝ) else 0 := by
  rw [sum_product,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [discard,nb,filter_filter,← sum_boole]
  rw [show (∑ x ∈ t, if G.Adj x j then
     ∑ a ∈ s, (if G.Adj x a ∧ D < (#(co G t j a) : ℝ) then (1:ℝ) else 0) else 0) =
      ∑ x ∈ t, ∑ a ∈ s, if G.Adj x j ∧ G.Adj x a ∧ D < (#(co G t j a) : ℝ) then (1:ℝ) else 0 by
        refine sum_congr rfl fun x _ => ?_
        by_cases h : G.Adj x j <;> simp [h],sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : D < (#(co G t j a) : ℝ)
  · rw [if_pos h]
    simp only [h,and_true]
    rw [show co G t j a = t.filter (fun x => G.Adj x j ∧ G.Adj x a) by
        ext; simp [co,adj_comm]]
    rw [sum_boole]
  · simp [h]

def prependSet (S : Finset β) (f : β → Finset α) :=
  S.biUnion (fun p => (f p).image (fun a => (a,p)))

lemma prepend_mem {S : Finset β} {f : β → Finset α} {a : α} {p : β} :
    (a,p) ∈ prependSet S f ↔ p ∈ S ∧ a ∈ f p := by
  simp [prependSet]

lemma prepend_card (S : Finset β) (f : β → Finset α) :
    (#(prependSet S f) : ℝ) = ∑ p ∈ S, (#(f p) : ℝ) := by
  unfold prependSet
  rw [card_biUnion,Nat.cast_sum]
  · refine sum_congr rfl fun p _ => ?_
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  · intro i _ j _ h
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨a,b⟩ hi hj
    simp at hi hj
    exact h (hi.2.trans hj.2.symm)

def floorDeg (G : SimpleGraph α) (s t : Finset α) (a : ℝ) :=
  ∀ i ∈ s, a ≤ (#(nb G.Adj t i) : ℝ)

structure Bundle (G : SimpleGraph α) (t s : Finset α) (q : β → α) (P : Finset (α × β))
    (m : ℝ) : Prop where
  edge : ∀ p ∈ P, p.1 ∈ t ∧ q p.2 ∈ s ∧ G.Adj p.1 (q p.2)
  mult : ∀ x j, (#{p ∈ P | (p.1,q p.2) = (x,j)} : ℝ) ≤ m
  pos : 0 ≤ m

def choices (G : SimpleGraph α) (s t : Finset α) (D : ℝ) (q : β → α)
    (L : α × β → Finset α) (p : α × β) :=
  (nb G.Adj s p.1 \ L p) \ discard G s t D p.1 (q p.2)

def grow (G : SimpleGraph α) (s t : Finset α) (D : ℝ) (q : β → α)
    (L : α × β → Finset α) (P : Finset (α × β)) :=
  prependSet P (choices G s t D q L)

lemma grow_mem {G : SimpleGraph α} {s t : Finset α} {D : ℝ} {q : β → α}
    {L : α × β → Finset α} {P : Finset (α × β)} {x : α} {p : α × β} :
    (x,p) ∈ grow G s t D q L P ↔ p ∈ P ∧ x ∈ s ∧ G.Adj p.1 x ∧
      x ∉ L p ∧ (#(co G t (q p.2) x) : ℝ) ≤ D := by
  rw [grow,prepend_mem]
  simp only [choices,mem_sdiff,nb_mem,discard,mem_filter]
  constructor
  · rintro ⟨h,⟨⟨hx,hg⟩,hn⟩,hd⟩
    exact ⟨h,hx,hg,hn,le_of_not_gt (fun g => hd ⟨⟨hx,hg⟩,g⟩)⟩
  · rintro ⟨h,hx,hg,hn,hd⟩
    exact ⟨h,⟨⟨hx,hg⟩,hn⟩,fun e => hd.not_gt e.2⟩

lemma bundle_next {G : SimpleGraph α} {s t : Finset α} {q : β → α}
    {P : Finset (α × β)} {m b : ℝ} (h : Bundle G t s q P m)
    (hb : 0 ≤ b) (hb' : capDeg G t s b)
    (D : ℝ) (L : α × β → Finset α) :
    Bundle G s t Prod.fst (grow G s t D q L P) (b*m) := by
  constructor
  · rintro ⟨x,p⟩ hp
    obtain ⟨h1,h2,h3,_⟩ := grow_mem.mp hp
    exact ⟨h2,(h.edge p h1).1,h3.symm⟩
  · intro x j
    let U := (grow G s t D q L P).filter fun p => (p.1,p.2.1) = (x,j)
    have prop (z : α × α × β) (hz : z ∈ U) :
        z.1 = x ∧ z.2.1 = j ∧ z.2 ∈ P := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact ⟨(Prod.mk.inj h2).1,(Prod.mk.inj h2).2,(grow_mem.mp h1).1⟩
    by_cases ne : U.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have hj : j ∈ t := (prop z hz).2.1 ▸ (h.edge _ (prop z hz).2.2).1
      refine (fiber_bound U (nb G.Adj s j) (fun p => q p.2.2) m ?_ ?_).trans
        (mul_le_mul_of_nonneg_right (hb' j hj) h.pos)
      · intro p hp
        obtain ⟨_,e,hp'⟩ := prop p hp
        rw [← e]
        exact nb_mem.mpr (h.edge _ hp').2
      · intro a _
        refine le_trans ?_ (h.mult j a)
        refine by_inj _ _ Prod.snd ?_ ?_
        · intro p hp
          obtain ⟨hp,e⟩ := mem_filter.mp hp
          have hy := prop _ hp
          exact mem_filter.mpr ⟨hy.2.2,Prod.ext hy.2.1 e⟩
        · intro i hi j hj e
          exact Prod.ext ((prop i (mem_filter.mp hi).1).1.trans
            (prop j (mem_filter.mp hj).1).1.symm) e
    · change (#U : ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
      exact mul_nonneg hb h.pos
  · exact mul_nonneg hb h.pos

lemma choices_lower {G : SimpleGraph α} {s t : Finset α} {D : ℝ} {q : β → α}
    {L : α × β → Finset α} {p : α × β} :
    (#(nb G.Adj s p.1) : ℝ) - #(L p) - #(discard G s t D p.1 (q p.2)) ≤
      #(choices G s t D q L p) := by
  have hh (A B : Finset α) : (#A : ℝ) - #B ≤ #(A \ B) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (card_le_card (show A ⊆ (A \ B) ∪ B from fun x hx => by
      by_cases h : x ∈ B <;> simp [h,hx])).trans (card_union_le _ _)
  exact (sub_le_sub (hh (nb G.Adj s p.1) (L p)) le_rfl).trans (hh _ _)

lemma grow_lower {G : SimpleGraph α} {s t : Finset α} {q : β → α}
    {P : Finset (α × β)} {m b : ℝ} (h : Bundle G t s q P m)
    (hb : floorDeg G t s (b+5)) (D : ℝ) (L : α × β → Finset α)
    (hl : ∀ p, #(L p) ≤ 5) :
    (#P : ℝ) * b - waste G s t D * m ≤ #(grow G s t D q L P) := by
  let f (p : α × β) := (p.1,q p.2)
  let g (z : α × α) := if G.Adj z.1 z.2 then (#(discard G s t D z.1 z.2) : ℝ) else 0
  have hf (p : α × β) (hp : p ∈ P) : f p ∈ t ×ˢ s :=
    mem_product.mpr ⟨(h.edge p hp).1,(h.edge p hp).2.1⟩
  have loss : ∑ p ∈ P, g (f p) ≤ waste G s t D * m := by
    rw [← sum_fiberwise_of_maps_to' hf g,waste_count,sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (h.mult z.1 z.2) (by unfold g; split <;> positivity)
  rw [grow,prepend_card]
  calc
    _ ≤ (#P : ℝ)*b - ∑ p ∈ P, g (f p) := sub_le_sub_left loss _
    _ = ∑ p ∈ P, (b - g (f p)) := by simp [sum_sub_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      refine le_trans ?_ (choices_lower (G := G) (D := D) (t := t) (s := s)
        (L := L) (p := p) (q := q))
      simp only [g,f,if_pos (h.edge p hp).2.2]
      have hx : (#(L p) : ℝ) ≤ 5 := by exact_mod_cast hl p
      linarith [hb _ (h.edge p hp).1]

abbrev Six (α : Type) := α × α × α × α × α × α

def used2 (p : α × α) : Finset α := {p.1,p.2}
def used3 (p : Tri α) : Finset α := insert p.1 (used2 p.2)
def used4 (p : α × Tri α) : Finset α := insert p.1 (used3 p.2)
def used5 (p : α × α × Tri α) : Finset α := insert p.1 (used4 p.2)

lemma used2_le (p : α × α) : #(used2 p) ≤ 2 := card_le_two
lemma used3_le (p : Tri α) : #(used3 p) ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (used2_le _))
lemma used4_le (p : α × Tri α) : #(used4 p) ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (used3_le _))
lemma used5_le (p : α × α × Tri α) : #(used5 p) ≤ 5 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (used4_le _))

def paths (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) : Finset (Six α) :=
  grow G t s E Prod.fst used5
    (grow G s t D Prod.fst used4 (grow G t s E Prod.fst used3
      (grow G s t D id used2 (block G.Adj t s))))

set_option maxHeartbeats 600000 in
lemma paths_lower (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (fa : floorDeg G s t (a+5)) (fb : floorDeg G t s (b+5))
    (ca : capDeg G s t A) (cb : capDeg G t s B) :
    (#(block G.Adj t s) : ℝ)*a^2*b^2 - 2*A^2*B*waste G s t D -
      2*B^2*A*waste G t s E ≤ #(paths G s t D E) := by
  have h : Bundle G t s id (block G.Adj t s) 1 := by
    refine ⟨fun p hp => block_mem.mp hp,?_,by norm_num⟩
    intro x j
    have h0 : ((block G.Adj t s).filter fun p => (p.1,id p.2) = (x,j)) ⊆ {(x,j)} :=
      fun p hp => mem_singleton.mpr (mem_filter.mp hp).2
    exact_mod_cast (card_le_card h0).trans (card_singleton _).le
  have h2 := bundle_next h (hb.trans hB) cb D used2
  have h3 := bundle_next h2 (ha.trans hA) ca E used3
  have h4 := bundle_next h3 (hb.trans hB) cb D used4
  have g2 := grow_lower h fb D used2 (fun p => (used2_le p).trans (by decide))
  have g3 := grow_lower h2 fa E used3 (fun p => (used3_le p).trans (by decide))
  have g4 := grow_lower h3 fb D used4 (fun p => (used4_le p).trans (by decide))
  have g5 := grow_lower h4 fa E used5 used5_le
  have wd : 0 ≤ waste G s t D :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have we : 0 ≤ waste G t s E :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have z1 : a^2*b*waste G s t D ≤ A^2*B*waste G s t D := by gcongr
  have z2 : a*A*B*waste G s t D ≤ A*A*B*waste G s t D := by
    have := ha.trans hA
    have := hb.trans hB
    gcongr
  have z3 : a*b*B*waste G t s E ≤ A*B*B*waste G t s E := by
    have := ha.trans hA
    have := hb.trans hB
    gcongr
  unfold paths
  linarith only [mul_le_mul_of_nonneg_right g2 (show 0 ≤ a^2*b by positivity),
    mul_le_mul_of_nonneg_right g3 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right g4 ha,g5,z1,z2,z3]

/- Pairing paths with common boundary by Cauchy–Schwarz -/

def paired [DecidableEq β] (S : Finset α) (f : α → β) (ok : α → α → Prop) :=
  prependSet S (fun i => (S.filter (fun j => f j = f i)).filter (ok i))

lemma matches_bound [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β) (ok : α → α → Prop)
    (hf : ∀ i ∈ S, f i ∈ T) (B : ℝ)
    (loss : ∀ i ∈ S,
      (#{j ∈ S | f j = f i} : ℝ) ≤ #((S.filter fun j => f j = f i).filter (ok i)) + B) :
    (#S : ℝ)^2 ≤ #T * ((#(paired S f ok) : ℝ) + #S * B) := by
  let g (b : β) := (#{j ∈ S | f j = b} : ℝ)
  have he : ∑ b ∈ T, g b = (#S : ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := T) (f := f) hf,Nat.cast_sum]
  have hg : ∑ b ∈ T, (g b)^2 = ∑ i ∈ S, g (f i) := by
    rw [← sum_fiberwise_of_maps_to' hf g]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_const,nsmul_eq_mul,pow_two]
  have hc : (∑ b ∈ T, g b)^2 ≤ (#T : ℝ) * ∑ b ∈ T, (g b)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [he,hg] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [paired,prepend_card]
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using sum_le_sum loss

def boundary (p : Six α) : (α × α) × α × α := ((p.1,p.2.1),p.2.2.2.2)
def inside (p : Six α) := p.2.2.1
def later (p : Six α) := p.2.2.2.1
def sep (p q : Six α) : Prop :=
  inside p ≠ inside q ∧ inside p ≠ later q ∧ later p ≠ inside q ∧ later p ≠ later q

structure Valid (G : SimpleGraph α) (s t : Finset α) (D E : ℝ)
    (w a x j z c : α) : Prop where
  wmem : w ∈ t
  amem : a ∈ s
  xmem : x ∈ t
  jmem : j ∈ s
  zmem : z ∈ t
  cmem : c ∈ s
  aw : G.Adj a w
  xa : G.Adj x a
  jx : G.Adj j x
  zj : G.Adj z j
  zc : G.Adj z c
  dw : w ∉ used5 (a,x,j,z,c)
  da : a ∉ used4 (x,j,z,c)
  dx : x ∉ used3 (j,z,c)
  dj : j ∉ used2 (z,c)
  wx : (#(co G s x w) : ℝ) ≤ E
  aj : (#(co G t j a) : ℝ) ≤ D
  xz : (#(co G s z x) : ℝ) ≤ E
  jc : (#(co G t c j) : ℝ) ≤ D

lemma valid {G : SimpleGraph α} {s t : Finset α} {D E : ℝ} {w a x j z c : α}
    (h : (w,a,x,j,z,c) ∈ paths G s t D E) : Valid G s t D E w a x j z c := by
  simp only [paths,grow_mem,block_mem,id_eq] at h
  obtain ⟨⟨⟨⟨⟨zmem,cmem,zc⟩,jmem,zj,dj,jc⟩,xmem,jx,dx,xz⟩,amem,xa,da,aj⟩,wmem,aw,dw,wx⟩ := h
  exact ⟨wmem,amem,xmem,jmem,zmem,cmem,aw,xa,jx,zj,zc,dw,da,dx,dj,wx,aj,xz,jc⟩

lemma valid_p {G : SimpleGraph α} {s t : Finset α} {D E : ℝ} {p : Six α}
    (h : p ∈ paths G s t D E) :
    Valid G s t D E p.1 p.2.1 (inside p) (later p) p.2.2.2.2.1 p.2.2.2.2.2 := valid h

lemma same_six {p q : Six α} (e : boundary p = boundary q) (h : inside p = inside q)
    (g : later p = later q) : p = q := by
  simp only [boundary,Prod.mk.injEq] at e
  exact Prod.ext e.1.1 (Prod.ext e.1.2 (Prod.ext h (Prod.ext g e.2)))

lemma pair_loss (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) (hd : 0 ≤ D)
    (he : 0 ≤ E) (p : Six α) :
    let S := (paths G s t D E).filter (fun q => boundary q = boundary p)
    (#S : ℝ) ≤ #(S.filter (sep p)) + 2*(D+E) := by
  intro S
  have eq (q : Six α) (hq : q ∈ S) : boundary q = boundary p := (mem_filter.mp hq).2
  have h1 (v : α) : (#{q ∈ S | inside q = v} : ℝ) ≤ E := by
    refine (by_inj _ (low G s E p.2.2.2.2.1 v) later ?_ ?_).trans (low_card _ _ he _ _)
    · intro q hq
      obtain ⟨h,hv⟩ := mem_filter.mp hq
      have z := congrArg Prod.fst (Prod.mk.inj (eq q h)).2
      have g := valid_p (mem_filter.mp h).1
      rw [← hv,← z]
      exact low_mem.mpr ⟨g.jmem,g.zj,g.jx.symm,g.xz⟩
    · intro i hi j hj h
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨hj,ej⟩ := mem_filter.mp hj
      exact same_six ((eq _ hi).trans (eq _ hj).symm) (ei.trans ej.symm) h
  have h2 (v : α) : (#{q ∈ S | later q = v} : ℝ) ≤ D := by
    refine (by_inj _ (low G t D v p.2.1) inside ?_ ?_).trans (low_card _ _ hd _ _)
    · intro q hq
      obtain ⟨h,hv⟩ := mem_filter.mp hq
      have z := (Prod.mk.inj (Prod.mk.inj (eq q h)).1).2
      have g := valid_p (mem_filter.mp h).1
      rw [← hv,← z]
      exact low_mem.mpr ⟨g.xmem,g.jx,g.xa.symm,g.aj⟩
    · intro i hi j hj h
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨hj,ej⟩ := mem_filter.mp hj
      exact same_six ((eq _ hi).trans (eq _ hj).symm) h (ei.trans ej.symm)
  let I (v : α) := S.filter (fun q => inside q = v)
  let J (v : α) := S.filter (fun q => later q = v)
  let U := S.filter (sep p)
  have sub : S ⊆ U ∪ (I (inside p) ∪ I (later p)) ∪ (J (inside p) ∪ J (later p)) := by
    intro q hq
    simp only [U,I,J,mem_union,mem_filter,hq,true_and,sep]
    by_cases hx : inside p = inside q
    · exact .inl (.inr (.inl hx.symm))
    by_cases hy : inside p = later q
    · exact .inr (.inl hy.symm)
    by_cases hz : later p = inside q
    · exact .inl (.inr (.inr hz.symm))
    by_cases hw : later p = later q
    · exact .inr (.inr hw.symm)
    exact .inl (.inl ⟨hx,hy,hz,hw⟩)
  have z := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) (card_union_le _ _)))
  have g : (#S : ℝ) ≤ (#U : ℝ) + (#(I (inside p)) + (#(I (later p)) : ℝ)) +
      (#(J (inside p)) + (#(J (later p)) : ℝ)) := by exact_mod_cast z
  change _ ≤ (#U : ℝ) + _
  linarith only [g,h1 (inside p),h1 (later p),h2 (inside p),h2 (later p)]

lemma block_sym (G : SimpleGraph α) (s t : Finset α) :
    #(block G.Adj s t) = #(block G.Adj t s) := by
  rw [block_flip,show flip G.Adj = G.Adj from funext fun i => funext fun j => propext (G.adj_comm j i)]

lemma pair_count (G : SimpleGraph α) (s t : Finset α) (D E : ℝ)
    (hd : 0 ≤ D) (he : 0 ≤ E) :
    let P := paths G s t D E
    (#P : ℝ)^2 ≤ (#(block G.Adj t s) : ℝ)^2 *
      ((#(paired P boundary sep) : ℝ) + #P * (2*(D+E))) := by
  intro P
  have hf (p : Six α) (hp : p ∈ P) :
      boundary p ∈ block G.Adj t s ×ˢ block G.Adj t s := by
    have g := valid_p hp
    exact mem_product.mpr ⟨block_mem.mpr ⟨g.wmem,g.amem,g.aw.symm⟩,
      block_mem.mpr ⟨g.zmem,g.cmem,g.zc⟩⟩
  have h := matches_bound P _ boundary sep hf (2*(D+E)) (fun p _ => pair_loss G s t D E hd he p)
  rwa [card_product,Nat.cast_mul,← pow_two] at h

/- Converting pairs into auxiliary edges without multiplicity -/

lemma paired_aux {G : SimpleGraph α} {s t : Finset α} {D E : ℝ} {w a x j y b z c : α}
    (p : Valid G s t D E w a x j z c) (q : Valid G s t D E w a y b z c)
    (xy : x ≠ y) (xb : x ≠ b) (jy : j ≠ y) (jb : j ≠ b) :
    ((a,x,y),(z,j,b)) ∈ auxE G s t D E w c := by
  have dw := p.dw
  have da := p.da
  have dx := p.dx
  have dj := p.dj
  have dw' := q.dw
  have da' := q.da
  have dy := q.dx
  have db := q.dj
  simp only [used5,used4,used3,used2,mem_insert,mem_singleton,not_or] at dw da dx dj dw' da' dy db
  refine block_mem.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨p.amem,mem_product.mpr ⟨p.xmem,q.xmem⟩⟩,⟨p.aw.symm,p.xa.symm,q.xa.symm,xy,?_⟩⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨p.zmem,mem_product.mpr ⟨p.jmem,q.jmem⟩⟩,
      ⟨p.zc.symm,p.zj,q.zj,jb,?_⟩⟩,dw.2.2.2.2,?_,?_,?_⟩
  · simp only [labs,mem_insert,mem_singleton,not_or]
    exact ⟨⟨dw.1,dw.2.1,dw'.2.1⟩,Ne.symm da.2.2.2,Ne.symm dx.2.2,Ne.symm dy.2.2⟩
  · simp only [labs,mem_insert,mem_singleton,not_or]
    exact ⟨⟨p.zc.ne.symm,Ne.symm dj.2,Ne.symm db.2⟩,dw.2.2.2.1,dw.2.2.1,dw'.2.2.1⟩
  · apply Finset.disjoint_left.mpr
    intro u hu
    simp only [labs,mem_insert,mem_singleton,not_or] at hu ⊢
    rcases hu with rfl|rfl|rfl
    · exact ⟨da.2.2.1,da.2.1,da'.2.1⟩
    · exact ⟨dx.2.1,dx.1,xb⟩
    · exact ⟨dy.2.1,jy.symm,dy.1⟩
  · have h1 := p.xz
    have h2 := q.xz
    rw [co_comm] at h1 h2
    exact ⟨low_mem.mpr ⟨p.zmem,p.zc.symm,p.zj.symm,p.jc⟩,
      low_mem.mpr ⟨q.zmem,q.zc.symm,q.zj.symm,q.jc⟩,
      low_mem.mpr ⟨p.jmem,p.jx.symm,p.zj,h1⟩,low_mem.mpr ⟨q.jmem,q.jx.symm,q.zj,h2⟩⟩
  · have h1 := p.wx
    have h2 := q.wx
    rw [co_comm] at h1 h2
    exact ⟨low_mem.mpr ⟨p.amem,p.aw.symm,p.xa,h1⟩,
      low_mem.mpr ⟨q.amem,q.aw.symm,q.xa,h2⟩,
      low_mem.mpr ⟨p.xmem,p.jx,p.xa.symm,p.aj⟩,low_mem.mpr ⟨q.xmem,q.jx,q.xa.symm,q.aj⟩⟩

def labelPair (p : Six α × Six α) : (Tri α × Tri α) × α × α :=
  (((p.1.2.1,inside p.1,inside p.2),(p.1.2.2.2.2.1,later p.1,later p.2)),
    p.1.1,p.1.2.2.2.2.2)

lemma aux_total (G : SimpleGraph α) (s t : Finset α) (D E : ℝ) :
    (#(paired (paths G s t D E) boundary sep) : ℝ) ≤
      ∑ p ∈ t ×ˢ s, (#(auxE G s t D E p.1 p.2) : ℝ) := by
  rw [← prepend_card (t ×ˢ s) (fun p => auxE G s t D E p.1 p.2)]
  refine by_inj _ _ labelPair ?_ ?_
  · rintro ⟨⟨w,a,x,j,z,c⟩,⟨w',a',y,b,z',c'⟩⟩ h
    simp only [paired,prepend_mem,mem_filter,boundary,Prod.mk.injEq,sep,inside,later] at h
    obtain ⟨hq,⟨hp,⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩,xy,xb,jy,jb⟩ := h
    exact prepend_mem.mpr ⟨mem_product.mpr ⟨(valid hp).wmem,(valid hp).cmem⟩,
      paired_aux (valid hp) (valid hq) xy.symm jy.symm xb.symm jb.symm⟩
  · rintro ⟨p,q⟩ hp ⟨r,u⟩ hr h
    have hq := (mem_filter.mp (mem_filter.mp (prepend_mem.mp hp).2).1).2
    have hu := (mem_filter.mp (mem_filter.mp (prepend_mem.mp hr).2).1).2
    simp only [labelPair,Prod.mk.injEq] at h
    obtain ⟨⟨⟨ha,hx,hy⟩,hz,hj,hb⟩,hw,hc⟩ := h
    have e : boundary p = boundary r := Prod.ext (Prod.ext hw ha) (Prod.ext hz hc)
    exact Prod.ext (same_six e hx hj) (same_six (hq.symm.trans (e.trans hu)) hy hb)

lemma paired_lower {e a b u P Q : ℝ} (he : 0 < e) (_hu : 0 ≤ u)
    (hp : e*a^2*b^2 ≤ 2*P) (hq : 8*e*u ≤ a^2*b^2)
    (hc : P^2 ≤ e^2*(Q + P*(2*u))) :
    (a*b)^4 ≤ 8*Q := by
  have he' : 0 ≤ e*a^2*b^2 := by positivity
  have hpp : 0 ≤ P := by linarith
  have hpu : 4*e^2*u ≤ P := by
    linarith [mul_le_mul_of_nonneg_left hq he.le]
  have hpq : P^2 ≤ 2*e^2*Q := by
    linarith only [mul_le_mul_of_nonneg_right hpu hpp,hc]
  apply le_of_mul_le_mul_left _ (pow_pos he 2)
  linarith only [pow_le_pow_left₀ he' hp 2,hpq]

lemma path_density (G : SimpleGraph α) (s t : Finset α) (D E : ℝ)
    (hd : 0 ≤ D) (he : 0 ≤ E) {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (fa : floorDeg G s t (a+5)) (fb : floorDeg G t s (b+5))
    (ca : capDeg G s t A) (cb : capDeg G t s B)
    (pos : 0 < (#(block G.Adj t s) : ℝ))
    (h1 : 8*A^2*B*waste G s t D ≤ (#(block G.Adj t s) : ℝ)*a^2*b^2)
    (h2 : 8*B^2*A*waste G t s E ≤ (#(block G.Adj t s) : ℝ)*a^2*b^2)
    (h3 : 8*(#(block G.Adj t s) : ℝ)*(D+E) ≤ a^2*b^2) :
    (a*b)^4 ≤ 8 * ∑ p ∈ t ×ˢ s, (#(auxE G s t D E p.1 p.2) : ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aux_total G s t D E) (by norm_num))
  refine paired_lower pos (add_nonneg hd he) ?_ h3 (pair_count G s t D E hd he)
  linarith only [h1,h2,paths_lower G s t D E ha hb hA hB fa fb ca cb]

def price (D E T : ℝ) := (E^2+2*D*E)*T^3

def bill (D E T A B : ℝ) :=
  price D E T * (B*A^2) + price E D T * (A*B^2)

lemma cost_upper [Fintype α] {k : ℕ} [NeZero k] (G : SimpleGraph α) (s t : Finset α)
    {D E A B T : ℝ} (hd : 0 < D) (he : 0 < E) (ha : 0 < A) (hb : 0 < B)
    (ca : capDeg G s t A) (cb : capDeg G t s B)
    (hk : 2 ≤ k) (ht : 0 < T)
    (hl : B*A^2 + A*B^2 < T^k)
    (hs : ((k:ℝ)+k)^2 * 3 < T^2)
    (no : (pattern k).Free G) :
    (∑ p ∈ t ×ˢ s, (#(auxE G s t D E p.1 p.2) : ℝ)) ≤
      (#t : ℝ) * #s * bill D E T A B := by
  have hsmall : ((k:ℝ)+k)^2 * (3*(T^3)⁻¹*T) < 1 := by
    field_simp
    linarith only [hs]
  have hp : 0 < price D E T := by unfold price; positivity
  have hq : 0 < price E D T := by unfold price; positivity
  have key (p : α × α) (h : p ∈ t ×ˢ s) :
      (#(auxE G s t D E p.1 p.2) : ℝ) ≤ bill D E T A B := by
    have hx := stars_size G s t ha.le ca cb (mem_product.mp h).1 p.2
    have hy := stars_size G t s hb.le cb ca (mem_product.mp h).2 p.1
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hx hp.le)
      (mul_le_mul_of_nonneg_left hy hq.le))
    by_contra! hbig
    exact no (aux_copy G s t D E hd.le he.le p.1 p.2 _ _ _ hp hq (by positivity : 0 ≤ (T^3)⁻¹)
      hbig (by unfold price; field_simp; exact le_rfl) (by unfold price; field_simp; exact le_rfl)
      hk T ht ((add_le_add hx hy).trans_lt hl) hsmall)
  simpa only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul] using sum_le_sum key

lemma waste_mono (G : SimpleGraph α) {s t S U : Finset α} (hs : S ⊆ s) (ht : U ⊆ t)
    (D : ℝ) : waste G S U D ≤ waste G s t D := by
  unfold waste
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => by split <;> positivity))
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;> positivity))
  refine sum_le_sum fun i _ => ?_
  have he : (#(co G U j i) : ℝ) ≤ #(co G t j i) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ht))
  split_ifs <;> first | exact he | positivity | linarith

lemma cap_mono {G : SimpleGraph α} {s t S U : Finset α} {a : ℝ}
    (h : capDeg G s t a) (hs : S ⊆ s) (ht : U ⊆ t) : capDeg G S U a := by
  intro i hi
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ht))) (h i (hs hi))

/- Sufficient numerical hypotheses for embedding the pattern -/

structure GoodScale (k : ℕ) (T m n H J A B a b D E X Y : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hd : 0 < D
  he : 0 < E
  hA : a ≤ A
  hB : b ≤ B
  hh : 0 < H
  ht : 0 < T
  long : B*A^2 + A*B^2 < T^k
  small : ((k:ℝ)+k)^2 * 3 < T^2
  low₁ : 8*A^2*B*X ≤ H*a^2*b^2
  low₂ : 8*B^2*A*Y ≤ H*a^2*b^2
  rich : 8*J*(D+E) ≤ a^2*b^2
  many : 8*(n*m*bill D E T A B) < (a*b)^4

lemma rectangle [Fintype α] {k : ℕ} [NeZero k] (hk : 2 ≤ k) (G : SimpleGraph α)
    {T m n H J A B a b D E X Y : ℝ} (h : GoodScale k T m n H J A B a b D E X Y)
    (s t : Finset α) (hm : (#s : ℝ) ≤ m) (hn : (#t : ℝ) ≤ n)
    (ca : capDeg G s t A) (cb : capDeg G t s B)
    (h0 : H + ((a+5)*m + (b+5)*n) ≤ (#(block G.Adj s t) : ℝ))
    (hJ : (#(block G.Adj s t) : ℝ) ≤ J)
    (wx : waste G s t D ≤ X) (wy : waste G t s E ≤ Y) :
    (pattern k) ⊑ G := by
  have hA := h.ha.trans_le h.hA
  have hB := h.hb.trans_le h.hB
  have hD := h.hd
  have hE := h.he
  have hT := h.ht
  have pa := h.ha
  have pb := h.hb
  have hcost := add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ a+5))
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ b+5))
  obtain ⟨S,hS,U,hU,_,h1,fa,fb⟩ := trim G.Adj s t (a+5) (b+5)
    (by positivity) (by positivity) (by linarith [h.hh])
  rw [show flip G.Adj = G.Adj from funext fun i => funext fun j => propext (G.adj_comm j i)] at fb
  have c1 := cap_mono ca hS hU
  have c2 := cap_mono cb hU hS
  have el : H ≤ (#(block G.Adj U S) : ℝ) := by
    rw [block_sym]
    linarith
  have eu : (#(block G.Adj U S) : ℝ) ≤ J := by
    rw [block_sym]
    exact le_trans (Nat.cast_le.mpr (card_le_card (block_sub hS hU))) hJ
  have lo := path_density G S U D E hD.le hE.le pa.le pb.le h.hA h.hB fa fb c1 c2
    (h.hh.trans_le el)
    (calc
      _ ≤ 8*A^2*B*X := mul_le_mul_of_nonneg_left ((waste_mono G hS hU D).trans wx) (by positivity)
      _ ≤ _ := h.low₁.trans (by gcongr))
    (calc
      _ ≤ 8*B^2*A*Y := mul_le_mul_of_nonneg_left ((waste_mono G hU hS E).trans wy) (by positivity)
      _ ≤ _ := h.low₂.trans (by gcongr))
    (le_trans (by gcongr) h.rich)
  by_contra no
  have hi := cost_upper G S U hD hE hA hB c1 c2 hk hT h.long h.small no
  have hn' := (Nat.cast_le.mpr (card_le_card hU)).trans hn
  have hm' := (Nat.cast_le.mpr (card_le_card hS)).trans hm
  have hbill : 0 ≤ bill D E T A B := by unfold bill price; positivity
  apply h.many.not_ge
  refine lo.trans (mul_le_mul_of_nonneg_left (hi.trans ?_) (by norm_num))
  have n0 := (Nat.cast_nonneg _).trans hn
  gcongr

/- Controlling high codegrees by an upper bound on all rectangles -/

def Uniform (G : SimpleGraph α) (U : Finset α) (K : ℝ) :=
  ∀ s ⊆ U, ∀ t ⊆ U,
    (#(block G.Adj s t) : ℝ)^2 ≤ K^2 * #s * #t * ((#s : ℝ) + #t)

def heavy (G : SimpleGraph α) (s t : Finset α) (D : ℝ) (j : α) :=
  s.filter (fun a => D < (#(co G t j a) : ℝ))

def rowSum (G : SimpleGraph α) (s t : Finset α) (D : ℝ) (j : α) :=
  ∑ a ∈ s, if D < (#(co G t j a) : ℝ) then (#(co G t j a) : ℝ) else 0

lemma co_nb (G : SimpleGraph α) (t : Finset α) (j a : α) :
    nb G.Adj (nb G.Adj t j) a = co G t j a := by
  ext; simp [nb,co,and_assoc]

lemma row_eq (G : SimpleGraph α) (s t : Finset α) (D : ℝ) (j : α) :
    rowSum G s t D j = (#(block G.Adj (nb G.Adj t j) (heavy G s t D j)) : ℝ) := by
  rw [block_sym,block_count]
  simp only [co_nb,heavy,sum_filter,rowSum]

lemma block_cap {G : SimpleGraph α} {s t : Finset α} {A : ℝ} (h : capDeg G s t A) :
    (#(block G.Adj s t) : ℝ) ≤ #s * A := by
  rw [block_count]
  simpa using sum_le_sum (show ∀ x ∈ s, (#(nb G.Adj t x) : ℝ) ≤ A from h)

lemma heavy_bound {G : SimpleGraph α} {s t : Finset α} {A B : ℝ}
    (ca : capDeg G s t A) (cb : capDeg G t s B) (hb : 0 ≤ B)
    (D : ℝ) {j : α} (hj : j ∈ s) :
    (#(heavy G s t D j) : ℝ)*D ≤ A*B := by
  have hn : nb G.Adj t j ⊆ t := filter_subset _ _
  calc
    _ ≤ rowSum G s t D j := by
      rw [row_eq,block_sym,block_count]
      have h (a : α) (ha : a ∈ heavy G s t D j) :
          D ≤ (#(nb G.Adj (nb G.Adj t j) a) : ℝ) := by
        rw [co_nb]; exact (mem_filter.mp ha).2.le
      simpa using sum_le_sum h
    _ ≤ _ := by
      rw [row_eq]
      exact (block_cap (cap_mono cb hn (show heavy G s t D j ⊆ s from filter_subset _ _))).trans
        (mul_le_mul_of_nonneg_right (ca _ hj) hb)

lemma row_bound {G : SimpleGraph α} {s t U : Finset α} {A B D w K : ℝ}
    (h : Uniform G U K) (hs : s ⊆ U) (ht : t ⊆ U)
    (ca : capDeg G s t A) (cb : capDeg G t s B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 < D) (hw : 0 ≤ w)
    (num : K^2*A*(A*B)*(A*D+A*B) ≤ w^2*D^2)
    {j : α} (hj : j ∈ s) : rowSum G s t D j ≤ w := by
  let X := nb G.Adj t j
  let Y := heavy G s t D j
  have hx : (#X : ℝ) ≤ A := ca j hj
  have hy : (#Y : ℝ)*D ≤ A*B := heavy_bound ca cb hb D hj
  have hv := h X ((filter_subset _ _).trans ht) Y ((filter_subset _ _).trans hs)
  rw [row_eq]
  apply le_of_sq_le_sq _ hw
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  refine (mul_le_mul_of_nonneg_right hv (sq_nonneg D)).trans ?_
  have hh : ((#X : ℝ) + #Y)*D ≤ A*D+A*B := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hx hd.le) hy
  calc
    _ = K^2*(#X : ℝ)*(#Y*D)*(((#X : ℝ)+#Y)*D) := by ring
    _ ≤ _ := le_trans (by gcongr) num

lemma waste_bound {G : SimpleGraph α} {s t U : Finset α} {A B D w K m : ℝ}
    (h : Uniform G U K) (hs : s ⊆ U) (ht : t ⊆ U)
    (ca : capDeg G s t A) (cb : capDeg G t s B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 < D) (hw : 0 ≤ w)
    (num : K^2*A*(A*B)*(A*D+A*B) ≤ w^2*D^2)
    (hm : (#s : ℝ) ≤ m) : waste G s t D ≤ m*w := by
  have h1 (j : α) (hj : j ∈ s) := row_bound h hs ht ca cb ha hb hd hw num hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hw)
  simpa only [waste,rowSum,sum_const,nsmul_eq_mul] using sum_le_sum h1

lemma dense_row {G : SimpleGraph α} {s : Finset α} {D w m : ℝ}
    (hm : (#s : ℝ) ≤ m) (hw : 0 ≤ w) (h : m*w < waste G s s D) :
    ∃ j ∈ s, w < rowSum G s s D j := by
  by_contra! h0
  apply h.not_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hw)
  simpa only [waste,rowSum,sum_const,nsmul_eq_mul] using sum_le_sum h0

lemma row_restrict (G : SimpleGraph α) (s : Finset α) (D F : ℝ) (j : α) :
    let P := heavy G s s D j \ heavy G s s F j
    rowSum G s s D j - rowSum G s s F j ≤ (#(block G.Adj (nb G.Adj s j) P) : ℝ) := by
  intro P
  rw [row_eq,row_eq,sub_le_iff_le_add]
  let t := nb G.Adj s j
  have h : block G.Adj t (heavy G s s D j) ⊆
      block G.Adj t P ∪ block G.Adj t (heavy G s s F j) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy⟩ := block_mem.mp h
    by_cases g : y ∈ heavy G s s F j
    · exact mem_union_right _ (block_mem.mpr ⟨hx,g,hxy⟩)
    · exact mem_union_left _ (block_mem.mpr ⟨hx,mem_sdiff.mpr ⟨hy,g⟩,hxy⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

lemma cap_restrict (G : SimpleGraph α) (s : Finset α) (D F : ℝ) (j : α) :
    capDeg G (heavy G s s D j \ heavy G s s F j) (nb G.Adj s j) F := by
  intro i hi
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  rw [co_nb]
  exact le_of_not_gt (fun g => h' (mem_filter.mpr ⟨(mem_filter.mp h).1,g⟩))

/- Two choices of scale for the rectangular embedding lemma -/

lemma monomial {T : ℝ} (ht : 1 ≤ T) {m n : ℕ} (h : m < n)
    {c : ℝ} (hc : c < T) : c*T^m < T^n := by
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one ht
  calc
    _ < T*T^m := mul_lt_mul_of_pos_right hc (by positivity)
    _ = T^(m+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ ht h

lemma weight {T : ℝ} (ht : 100000000 ≤ T) (m n : ℕ) (h : m < n) :
    1000*T^m < T^n := monomial (by linarith) h (by linarith)

abbrev lengthK : ℕ := 1000000

lemma longK {T : ℝ} (ht : 100000000 ≤ T) :
    ((lengthK:ℝ)+lengthK)^2*3 < T^2 := by
  norm_num [lengthK]
  nlinarith

lemma heavy_scale {T : ℝ} (ht : 100000000 ≤ T) :
    GoodScale lengthK T (T^100204) (T^150608) (T^199975) (T^200408)
      (T^100204) (T^50380) (T^99760) (T^49360) (T^59000) (T^30000)
      (T^100204*T^146900) (T^150608*T^146500) := by
  have h : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  constructor
  · positivity
  · positivity
  · positivity
  · positivity
  · exact pow_le_pow_right₀ h (by decide)
  · exact pow_le_pow_right₀ h (by decide)
  · positivity
  · exact hp
  · ring_nf
    linarith only [weight ht 200964 1000000 (by decide),weight ht 250788 1000000 (by decide),
      pow_pos hp 1000000]
  · exact longK ht
  · ring_nf
    rw [mul_comm]
    exact (monomial h (by decide) (by linarith)).le
  · ring_nf
    rw [mul_comm]
    exact (monomial h (by decide) (by linarith)).le
  · ring_nf
    linarith only [weight ht 230408 298240 (by decide),weight ht 259408 298240 (by decide),
      pow_pos hp 298240]
  · unfold bill price
    ring_nf
    linarith only [weight ht 540779 596480 (by decide),weight ht 561603 596480 (by decide),
      weight ht 569779 596480 (by decide),weight ht 590603 596480 (by decide),pow_pos hp 596480]

lemma light_waste {T d : ℝ} (ht : 100000000 ≤ T)
    (hd : T^99999 ≤ d) :
    (d/T^99998)^2 * (T^4*d) * ((T^4*d)*(T^4*d)) *
     ((T^4*d)*(d^2/T^149950)+(T^4*d)*(T^4*d)) ≤
     (d^2/T^21)^2*(d^2/T^149950)^2 := by
  have h : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  have hdp : 0 < d := (pow_pos hp _).trans_le hd
  field_simp
  ring_nf
  have h1 := mul_le_mul_of_nonneg_right hd (pow_pos hp 49988).le
  rw [← pow_add,show 99999 + 49988 = (149987:ℕ) from rfl] at h1
  have h2 := mul_le_mul_of_nonneg_left (weight ht 0 49988 (by decide)).le hdp.le
  rw [pow_zero] at h2
  linarith only [h1,h2,weight ht 149954 149987 (by decide),hdp]

lemma heavy_waste {T : ℝ} (ht : 100000000 ≤ T) :
    (T^202)^2*T^100204*(T^100204*T^50380)*(T^100204*T^59000+T^100204*T^50380)
        ≤ (T^146900)^2*(T^59000)^2 ∧
    (T^202)^2*T^50380*(T^50380*T^100204)*(T^50380*T^30000+T^50380*T^100204)
        ≤ (T^146500)^2*(T^30000)^2 := by
  constructor <;> ring_nf
  · linarith only [weight ht 401776 411800 (by decide),weight ht 410396 411800 (by decide),
      pow_pos (show 0 < T by linarith) 411800]
  · linarith only [weight ht 281748 353000 (by decide),weight ht 351952 353000 (by decide),
      pow_pos (show 0 < T by linarith) 353000]

lemma balanced_scale {T d D : ℝ} (ht : 100000000 ≤ T)
    (hd : T^99999 ≤ d) (hu : d ≤ T^200000)
    (hd' : 0 < D)
    (cond : D = T^49800 ∨ (T^100160 ≤ d ∧ D = d^2/T^149950)) :
    GoodScale lengthK T (T^200000) (T^200000) (T^200000*d/T) (T^200000*d)
      (T^4*d) (T^4*d) (d/T) (d/T) D D
      (T^200000*(d^2/T^20)) (T^200000*(d^2/T^20)) := by
  have h : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  have hdp : 0 < d := (pow_pos hp _).trans_le hd
  have ham : d/T ≤ T^4*d := by
    rw [div_le_iff₀ hp,mul_right_comm]
    exact le_mul_of_one_le_left hdp.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) h)
  have h8 : 8 ≤ T^3 := by linarith only [weight ht 0 3 (by decide)]
  constructor
  · positivity
  · positivity
  · exact hd'
  · exact hd'
  · exact ham
  · exact ham
  · positivity
  · exact hp
  · refine lt_of_le_of_lt (b := T^4*T^200000*(T^4*T^200000)^2 +
      T^4*T^200000*(T^4*T^200000)^2) (by gcongr) ?_
    ring_nf
    rw [mul_comm]
    exact monomial h (by decide) (by linarith)
  · exact longK ht
  · field_simp; exact h8
  · field_simp; exact h8
  · rcases cond with rfl|⟨hd2,rfl⟩ <;> field_simp <;> ring_nf
    · rw [mul_comm]
      have g := pow_le_pow_left₀ (by positivity) hd 3
      rw [← pow_mul] at g
      refine le_trans ?_ g
      exact (monomial h (by decide) (by linarith)).le
    · rw [mul_comm]
      refine le_trans ?_ hd
      exact (monomial h (by decide) (by linarith)).le
  · unfold bill price
    rcases cond with rfl|⟨hd2,rfl⟩ <;> field_simp <;> ring_nf
    · rw [mul_comm]
      have g := pow_le_pow_left₀ (by positivity) hd 5
      rw [← pow_mul] at g
      refine lt_of_lt_of_le ?_ g
      exact monomial h (by decide) (by linarith)
    · rw [mul_comm]
      refine lt_of_lt_of_le ?_ hd2
      exact monomial h (by decide) (by linarith)

lemma budget_bal {T d : ℝ} (ht : 100000000 ≤ T) (hd : T^99999 ≤ d) :
    T^200000*d/T + ((d/T+5)*T^200000+(d/T+5)*T^200000) ≤ T^200000*d/2 := by
  have hp : 0 < T := by linarith
  have h : 1 ≤ T := by linarith
  have h1 := (one_le_pow₀ (n := 99999) h).trans hd
  have hdp : 0 < d := by linarith
  have h2 : 3*(d/T)+10 ≤ d/2 := by
    have h3 : d/T ≤ d/100 := div_le_div_of_nonneg_left hdp.le (by norm_num) (by linarith)
    have h100 : 100 ≤ d := by
      linarith only [hd, weight ht 0 99999 (by decide)]
    linarith
  calc
    _ = T^200000 * (3*(d/T)+10) := by ring
    _ ≤ T^200000 * (d/2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

lemma budget_heavy {T d : ℝ} (ht : 100000000 ≤ T) (hd : T^99999 ≤ d) :
    T^199975 + ((T^99760+5)*T^100204+(T^49360+5)*T^150608) ≤ d^2/T^20 - d^2/T^21 := by
  have hp : 0 < T := by linarith
  have h1 := pow_le_pow_left₀ (by positivity) hd 2
  rw [← pow_mul] at h1
  have h2 : T^199978 ≤ d^2/T^20 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact h1
  have h3 : 2*(d^2/T^21) ≤ d^2/T^20 := by
    field_simp
    nlinarith
  linarith only [h2,h3,weight ht 199975 199978 (by decide),weight ht 199964 199978 (by decide),
    weight ht 199968 199978 (by decide),weight ht 100204 199978 (by decide),
    weight ht 150608 199978 (by decide),pow_pos hp 199978]

lemma upper_heavy {T d : ℝ} (ht : 100000000 ≤ T) (hd : T^99999 ≤ d) (hu : d ≤ T^100160) :
    d/T^99998 ≤ T^202 ∧ T^4*d ≤ T^100204 ∧ d^2/T^149950 ≤ T^50380 ∧
    (T^4*d)*(T^4*d) ≤ T^150608*T^49800 := by
  have hp : 0 < T := by linarith
  have h : 1 ≤ T := by linarith
  have hdp : 0 < d := (pow_pos hp _).trans_le hd
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),← pow_add]
    exact hu.trans (pow_le_pow_right₀ h (by decide))
  · refine le_trans (mul_le_mul_of_nonneg_left hu (pow_pos hp 4).le) ?_
    rw [← pow_add]; exact pow_le_pow_right₀ h (by decide)
  · rw [div_le_iff₀ (by positivity),← pow_add]
    refine le_trans (pow_le_pow_left₀ hdp.le hu 2) ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ h (by decide)
  · have g := mul_le_mul_of_nonneg_left hu (pow_pos hp 4).le
    refine le_trans (mul_self_le_mul_self (by positivity) g) ?_
    simp only [← pow_add]
    exact pow_le_pow_right₀ h (by decide)

/- Passing to a neighborhood when too many paths have high codegree -/

lemma select_heavy [Fintype α] {G : SimpleGraph α} {s U : Finset α} {T d : ℝ}
    (ht : 100000000 ≤ T) (hd : T^99999 ≤ d) (hu : d ≤ T^100160)
    (un : Uniform G U (d/T^99998)) (hs : s ⊆ U)
    (cap : capDeg G s s (T^4*d)) (j : α) (hj : j ∈ s)
    (h1 : d^2/T^20 < rowSum G s s (T^49800) j)
    (h2 : rowSum G s s (d^2/T^149950) j ≤ d^2/T^21) :
    (pattern lengthK) ⊑ G := by
  have hp : 0 < T := by linarith
  have hdp : 0 < d := (pow_pos hp _).trans_le hd
  obtain ⟨uk,ua,ub,uv⟩ := upper_heavy ht hd hu
  let S := nb G.Adj s j
  let P := heavy G s s (T^49800) j \ heavy G s s (d^2/T^149950) j
  have hS : S ⊆ s := filter_subset _ _
  have hP : P ⊆ s := (sdiff_subset).trans (filter_subset _ _)
  have sm : (#S : ℝ) ≤ T^100204 := (cap _ hj).trans ua
  have pn : (#P : ℝ) ≤ T^150608 := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 49800)
    refine le_trans ?_ ((heavy_bound cap cap (by positivity) (T^49800) hj).trans uv)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
  have c1 : capDeg G S P (T^100204) := fun x hx => (cap_mono cap hS hP x hx).trans ua
  have c2 : capDeg G P S (T^50380) :=
    fun x hx => (cap_restrict G s (T^49800) (d^2/T^149950) j x hx).trans ub
  have up : Uniform G U (T^202) := by
    intro X x Y y
    exact (un X x Y y).trans (by gcongr)
  have g := heavy_waste ht
  refine rectangle (by decide) G (heavy_scale ht) S P sm pn c1 c2 ?_ ?_ ?_ ?_
  · exact (budget_heavy ht hd).trans ((sub_le_sub h1.le h2).trans
      (row_restrict G s (T^49800) (d^2/T^149950) j))
  · refine (block_cap c1).trans ?_
    refine (mul_le_mul_of_nonneg_right sm (pow_pos hp 100204).le).trans ?_
    rw [← pow_add]
  · exact waste_bound up (hS.trans hs) (hP.trans hs) c1 c2 (by positivity)
      (by positivity) (by positivity) (by positivity) g.1 sm
  · exact waste_bound up (hP.trans hs) (hS.trans hs) c2 c1 (by positivity)
      (by positivity) (by positivity) (by positivity) g.2 pn

lemma selection [Fintype α] {G : SimpleGraph α} {s U : Finset α} {T d : ℝ}
    (ht : 100000000 ≤ T) (hd : T^99999 ≤ d) (hu : d ≤ T^200000)
    (un : Uniform G U (d/T^99998)) (hs : s ⊆ U) (sm : (#s : ℝ) ≤ T^200000)
    (cap : capDeg G s s (T^4*d))
    (el : T^200000*d/2 ≤ (#(block G.Adj s s) : ℝ))
    (eu : (#(block G.Adj s s) : ℝ) ≤ T^200000*d) :
    (pattern lengthK) ⊑ G := by
  have hp : 0 < T := by linarith
  have hdp : 0 < d := (pow_pos hp _).trans_le hd
  have hA : 0 ≤ T^4*d := by positivity
  have use (D : ℝ) (hD : 0 < D)
      (hc : D = T^49800 ∨ (T^100160 ≤ d ∧ D = d^2/T^149950))
      (hw : waste G s s D ≤ T^200000*(d^2/T^20)) : (pattern lengthK) ⊑ G :=
    rectangle (by decide) G (balanced_scale ht hd hu hD hc) s s sm sm cap cap
      ((budget_bal ht hd).trans el) eu hw hw
  have hn := light_waste ht hd
  by_cases big : T^100160 ≤ d
  · refine use _ (by positivity : 0 < d^2/T^149950) (.inr ⟨big,rfl⟩) ?_
    refine (waste_bound un hs hs cap cap hA hA (by positivity) (by positivity) hn sm).trans ?_
    have ht' : 1 ≤ T := by linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ ht' (by decide))) (by positivity)
  by_cases ok : waste G s s (T^49800) ≤ T^200000*(d^2/T^20)
  · exact use _ (by positivity) (.inl rfl) ok
  obtain ⟨j,hj,h0⟩ := dense_row sm (by positivity) (lt_of_not_ge ok)
  exact select_heavy ht hd (le_of_not_ge big) un hs cap j hj h0
    (row_bound un hs hs cap cap hA hA (by positivity) (by positivity) hn hj)

/- Sampling the larger side down to the size of the smaller side -/

lemma sample (t : Finset α) (f : α → ℝ) (m : ℕ) (hm : m ≤ #t) :
    ∃ u ⊆ t, #u = m ∧ (m:ℝ)*(∑ i ∈ t, f i) ≤ (#t : ℝ)*∑ i ∈ u, f i := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases eq_or_lt_of_le hm with he|he
    · exact ⟨t,Subset.rfl,he.symm,by rw [he]⟩
    have hp : 0 < #t := lt_of_le_of_lt (Nat.zero_le _) he
    obtain ⟨x,hx,hf⟩ := exists_min_image t f (card_pos.mp hp)
    obtain ⟨u,hu,hum,hb⟩ := ih (t.erase x) (erase_ssubset hx)
      (by rw [card_erase_of_mem hx]; omega)
    refine ⟨u,hu.trans (erase_subset _ _),hum,?_⟩
    rw [sum_erase_eq_sub hx,card_erase_of_mem hx,Nat.cast_sub hp,Nat.cast_one] at hb
    have h1 : (m : ℝ)*f x ≤ ∑ i ∈ u, f i := by
      simpa [hum] using sum_le_sum (fun i hi => hf i ((hu.trans (erase_subset _ _)) hi))
    linarith

lemma sample_block (G : SimpleGraph α) (s t : Finset α) (h : #s ≤ #t) :
    ∃ u ⊆ t, #u = #s ∧
      (#s : ℝ)*#(block G.Adj s t) ≤ (#t : ℝ)*#(block G.Adj s u) := by
  obtain ⟨u,hu,he,hc⟩ := sample t (fun i => (#(nb G.Adj s i) : ℝ)) _ h
  refine ⟨u,hu,he,?_⟩
  rw [block_sym G s t,block_sym G s u,block_count,block_count]
  exact hc

lemma rect_bound (G : SimpleGraph α) (U : Finset α) (B : ℝ)
    (square : ∀ W ⊆ U, (#(block G.Adj W W) : ℝ)^2 ≤ B^2*(#W : ℝ)^3)
    (s t : Finset α) (hs : s ⊆ U) (ht : t ⊆ U) (h : #s ≤ #t) :
    (#(block G.Adj s t) : ℝ)^2 ≤ (4*B)^2 * #s * #t * ((#s : ℝ)+#t) := by
  by_cases hz : s = ∅
  · simp [hz,block]
  have hp : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  obtain ⟨u,hu,he,hc⟩ := sample_block G s t h
  have sub : block G.Adj s u ⊆ block G.Adj (s ∪ u) (s ∪ u) :=
    block_sub subset_union_left subset_union_right
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr (card_le_card sub)) 2
  have h2 : (#(s ∪ u) : ℝ) ≤ 2*#s := by
    rw [two_mul]
    exact_mod_cast (card_union_le s u).trans (by rw [he])
  have h3 : (#(block G.Adj s u) : ℝ)^2 ≤ B^2*(2*#s)^3 :=
    (h1.trans (square _ (union_subset hs (hu.trans ht)))).trans (by gcongr)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hc 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ?_
  have extra : 0 ≤ B^2*(#s : ℝ)^4*#t := by positivity
  have more : 0 ≤ B^2*(#s : ℝ)^3*(#t : ℝ)^2 := by positivity
  linarith only [extra,more]

lemma make_uniform (G : SimpleGraph α) (U : Finset α) (B K : ℝ)
    (hb : 0 ≤ B) (hb' : 4*B ≤ K)
    (square : ∀ W ⊆ U, (#(block G.Adj W W) : ℝ)^2 ≤ B^2*(#W : ℝ)^3) :
    Uniform G U K := by
  intro s hs t ht
  have h1 : (#(block G.Adj s t) : ℝ)^2 ≤ (4*B)^2 * #s * #t * ((#s : ℝ)+#t) := by
    rcases le_total #s #t with h|h
    · exact rect_bound G U B square s t hs ht h
    · rw [block_sym,mul_right_comm ((4*B)^2),add_comm]
      exact rect_bound G U B square t s ht hs h
  exact h1.trans (by gcongr)

/- Discarding vertices with very high degree -/

def hubs (G : SimpleGraph α) (U : Finset α) (A : ℝ) :=
  U.filter fun x => A < (#(nb G.Adj U x) : ℝ)

lemma high_size (G : SimpleGraph α) (U : Finset α) (A : ℝ) :
    (#(hubs G U A) : ℝ)*A ≤ (#(block G.Adj U U) : ℝ) := by
  have h (x : α) (hx : x ∈ hubs G U A) : A ≤ (#(nb G.Adj U x) : ℝ) :=
    (mem_filter.mp hx).2.le
  have g := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← block_count] at g
  exact g.trans (Nat.cast_le.mpr (card_le_card (block_sub (filter_subset _ _) Subset.rfl)))

lemma remove_hubs (G : SimpleGraph α) (U : Finset α) (A : ℝ) :
    let H := hubs G U A
    (#(block G.Adj U U) : ℝ) ≤ (#(block G.Adj (U \ H) (U \ H)) : ℝ) +
      2*(#(block G.Adj H U) : ℝ) := by
  intro H
  have hs : block G.Adj U U ⊆ block G.Adj (U \ H) (U \ H) ∪
      (block G.Adj H U ∪ block G.Adj U H) := by
    rintro ⟨x,y⟩ h
    simp only [mem_union,block_mem,mem_sdiff] at h ⊢
    by_cases hx : x ∈ H
    · exact .inr (.inl ⟨hx,h.2⟩)
    by_cases hy : y ∈ H
    · exact .inr (.inr ⟨h.1,hy,h.2.2⟩)
    exact .inl ⟨⟨h.1,hx⟩,⟨h.2.1,hy⟩,h.2.2⟩
  have h := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [block_sym G U H] at h
  rw [two_mul]
  exact_mod_cast h

lemma high_estimate {T d : ℝ} (ht : 100000000 ≤ T) (hd : 0 < d) :
    (4*(d/T^99999))^2*(T^200000/T^4)*T^200000*(T^200000+T^200000) ≤
      (T^200000*d/4)^2 := by
  have hp : 0 < T := by linarith
  field_simp
  nlinarith

lemma regular_cut (G : SimpleGraph α) (U : Finset α) {d T : ℝ}
    (ht : 100000000 ≤ T) (hd : 0 < d)
    (hM : (#U : ℝ) = T^200000) (hed : (#(block G.Adj U U) : ℝ) = T^200000*d)
    (un : Uniform G U (4*(d/T^99999))) :
    ∃ s ⊆ U, capDeg G s s (T^4*d) ∧ T^200000*d/2 ≤ (#(block G.Adj s s) : ℝ) := by
  have hp : 0 < T := by linarith
  let H := hubs G U (T^4*d)
  have hu : H ⊆ U := filter_subset _ _
  have hu' : (#H : ℝ) ≤ T^200000 := (Nat.cast_le.mpr (card_le_card hu)).trans_eq hM
  have hh : (#H : ℝ) ≤ T^200000/T^4 := by
    apply (le_div_iff₀ (pow_pos hp 4)).2
    apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc,← hed]
    exact high_size G U _
  have he : (#(block G.Adj H U) : ℝ) ≤ T^200000*d/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hx := un H hu U Subset.rfl
    rw [hM] at hx
    exact hx.trans (le_trans (by gcongr) (high_estimate ht hd))
  refine ⟨U \ H,sdiff_subset,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have g : (#(nb G.Adj U i) : ℝ) ≤ T^4*d :=
      le_of_not_gt fun gt => hn (mem_filter.mpr ⟨hi,gt⟩)
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))) g
  · have h := remove_hubs G U (T^4*d)
    change (#(block G.Adj U U) : ℝ) ≤ (#(block G.Adj (U \ H) (U \ H)) : ℝ) +
      2*(#(block G.Adj H U) : ℝ) at h
    linarith only [h,he,hed]

/- Maximizing average degree divided by order to the power 99999 / 200000 -/

def avgDeg (G : SimpleGraph α) (U : Finset α) : ℝ := #(block G.Adj U U) / (#U : ℝ)
def rating (G : SimpleGraph α) (U : Finset α) : ℝ := (avgDeg G U)^200000 / (#U : ℝ)^99999

lemma avg_edges (G : SimpleGraph α) (U : Finset α) :
    (#(block G.Adj U U) : ℝ) = (#U : ℝ) * avgDeg G U := by
  by_cases h : U = ∅
  · simp [h,block]
  have hp : 0 < (#U : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rw [avgDeg,mul_div_cancel₀ _ hp.ne']

lemma avg_le (G : SimpleGraph α) (U : Finset α) : avgDeg G U ≤ (#U : ℝ) := by
  by_cases h : U = ∅
  · simp [h,avgDeg]
  have hp : 0 < (#U : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rw [avgDeg,div_le_iff₀ hp]
  have g : block G.Adj U U ⊆ U ×ˢ U := filter_subset _ _
  exact_mod_cast (card_le_card g).trans (card_product _ _).le

lemma rating_bound (G : SimpleGraph α) (s : Finset α) {B : ℝ} (hb : 0 ≤ B)
    (h : rating G s ≤ B^200000) :
    (#(block G.Adj s s) : ℝ)^2 ≤ B^2*(#s : ℝ)^3 := by
  by_cases hz : s = ∅
  · simp [hz,block]
  have hp : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have h1 := (div_le_iff₀ (pow_pos hp 99999)).mp h
  have h2 : (avgDeg G s)^2 ≤ B^2*(#s : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 100000) (by decide) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul]
    have h3 : 1 ≤ (#s : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    rw [show 2*100000 = (200000:ℕ) from rfl]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by decide)) (pow_nonneg hb _))
  rw [avg_edges,mul_pow]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by ring_nf; exact le_rfl)

lemma rating_eq (G : SimpleGraph α) (U : Finset α) {T : ℝ} (h : (#U : ℝ) = T^200000) :
    rating G U = (avgDeg G U / T^99999)^200000 := by
  rw [rating,h,div_pow,← pow_mul,← pow_mul T,mul_comm (200000 : ℕ)]

lemma get_scale {G : SimpleGraph α} {U : Finset α} {Z : ℝ} (hz : 100000000 ≤ Z)
    (h : (Z^200000)^200000 ≤ rating G U) :
    ∃ T : ℝ, (#U : ℝ) = T^200000 ∧ 100000000 ≤ T ∧ T^99999 ≤ avgDeg G U := by
  have hz' : 0 < Z := by linarith
  have hn : U.Nonempty := by
    by_contra! he
    have h0 : rating G U = 0 := by simp [rating,he]
    exact (pow_pos (pow_pos hz' 200000) 200000).not_ge (h.trans_eq h0)
  have hu : 0 < (#U : ℝ) := by exact_mod_cast card_pos.mpr hn
  let T : ℝ := (#U : ℝ)^(((200000 : ℕ) : ℝ)⁻¹)
  have hp : 0 < T := Real.rpow_pos_of_pos hu _
  have hm : (#U : ℝ) = T^200000 := by
    have h0 := Real.rpow_inv_natCast_pow hu.le (n := 200000) (by decide)
    exact h0.symm
  have hu' : 1 ≤ (#U : ℝ) := by exact_mod_cast card_pos.mpr hn
  have h1 : 1 ≤ T := by
    apply le_of_pow_le_pow_left₀ (n := 200000) (by decide) hp.le
    rw [one_pow,← hm]; exact hu'
  rw [rating_eq G U hm] at h
  have hav : 0 ≤ avgDeg G U := div_nonneg (Nat.cast_nonneg _) hu.le
  have gl := le_of_pow_le_pow_left₀ (by decide) (div_nonneg hav (pow_pos hp _).le) h
  have g := (le_div_iff₀ (pow_pos hp 99999)).mp gl
  have h2 := one_le_pow₀ (n := 99999) h1
  have h3 := one_le_pow₀ (n := 200000) (show 1 ≤ Z by linarith)
  have zz : Z^200000 ≤ T^200000 :=
    (le_mul_of_one_le_right (pow_pos hz' 200000).le h2).trans
      (g.trans ((avg_le _ _).trans_eq hm))
  exact ⟨T,hm,hz.trans (le_of_pow_le_pow_left₀ (by decide) hp.le zz),
    (le_mul_of_one_le_left (pow_pos hp 99999).le h3).trans g⟩

lemma large_rating [Fintype α] (G : SimpleGraph α) (Z : ℝ) (hz : 100000000 ≤ Z)
    (h : (Z^200000)^200000 ≤ rating G univ) : (pattern lengthK) ⊑ G := by
  obtain ⟨U,_,hm⟩ := exists_max_image (univ : Finset (Finset α)) (rating G) univ_nonempty
  obtain ⟨T,hu,ht,hd⟩ := get_scale hz (h.trans (hm _ (mem_univ _)))
  let d := avgDeg G U
  have hp : 0 < T := by linarith
  have hdp : 0 < d := (pow_pos hp _).trans_le hd
  have eu : (#(block G.Adj U U) : ℝ) = T^200000*d := by rw [avg_edges,hu]
  have sq (W : Finset α) (_ : W ⊆ U) :
      (#(block G.Adj W W) : ℝ)^2 ≤ (d/T^99999)^2 * (#W : ℝ)^3 :=
    rating_bound G W (by positivity) ((hm _ (mem_univ _)).trans_eq (rating_eq G U hu))
  have un := make_uniform G U (d/T^99999) _ (by positivity) le_rfl sq
  obtain ⟨s,hs,cap,el⟩ := regular_cut G U ht hdp hu eu un
  have hb : 4*(d/T^99999) ≤ d/T^99998 := by field_simp; linarith
  exact selection ht hd ((avg_le G U).trans_eq hu) (make_uniform G U _ _ (by positivity) hb sq)
    hs ((Nat.cast_le.mpr (card_le_card hs)).trans_eq hu) cap el
    ((Nat.cast_le.mpr (card_le_card (block_sub hs hs))).trans_eq eu)

/- Contradiction from large prime polarity graphs -/

lemma all_edges [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    (#(block G.Adj univ univ) : ℝ) = 2*(#G.edgeFinset : ℝ) := by
  have eq (i : α) : #(nb G.Adj univ i) = G.degree i := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext; simp [nb]
  rw [block_count]
  simp only [eq,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

lemma obtain_rating {p C H d : ℝ} (hp : 1 ≤ p) (hc : 0 < C) (_hh : 0 < H)
    (hlarge : (C*H)^200000 ≤ p) (he : p ≤ C*d) :
    H^200000 ≤ d^200000 / (p^2)^99999 := by
  have hp0 : 0 < p := by linarith
  have h1 : (C*H)^200000 ≤ p^2 := hlarge.trans (le_self_pow₀ hp (by decide))
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (pow_pos hc 200000)
  rw [← mul_assoc,← mul_pow,← pow_mul,← mul_pow]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_left₀ hp0.le he 200000

lemma end_contradiction (C Z : ℝ) (hc : 0 < C) (hz : 100000000 ≤ Z)
    (h : ∀ p : ℕ, p.Prime →
      (p : ℝ)^2 * (p - 1 : ℝ) ≤ C * extremalNumber (p^2) (pattern lengthK)) :
    False := by
  have hz' : 0 < Z := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((C*Z^200000)^200000)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes n
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have bound := h p hprime
  let e := extremalNumber (p^2) (pattern lengthK)
  have he : 0 < e := by
    by_contra! h0
    have heq : extremalNumber (p^2) (pattern lengthK) = 0 := Nat.eq_zero_of_le_zero h0
    rw [heq,Nat.cast_zero,mul_zero] at bound
    exact (mul_pos (pow_pos hp0 2) (by linarith : (0:ℝ) < p - 1)).not_ge bound
  have hlt : e-1 < extremalNumber (Fintype.card (Fin (p^2))) (pattern lengthK) := by
    rw [Fintype.card_fin]
    exact Nat.sub_lt he Nat.one_pos
  obtain ⟨G,inst,hfree,hg⟩ := (lt_extremalNumber_iff _ _).mp hlt
  let _ := inst
  have hy : e ≤ #G.edgeFinset := by omega
  have hG : (p : ℝ)^2 * (p-1:ℝ) ≤ C * (#G.edgeFinset : ℝ) :=
    bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) hc.le)
  have hcard : (#(univ : Finset (Fin (p^2))) : ℝ) = (p:ℝ)^2 := by simp
  have hc' : (p:ℝ) ≤ C*avgDeg G univ := by
    apply le_of_mul_le_mul_left _ (pow_pos hp0 2)
    have eq := avg_edges G univ
    rw [hcard,all_edges] at eq
    linarith only [congrArg (C * ·) eq,hG,mul_le_mul_of_nonneg_left hp2 (sq_nonneg (p:ℝ))]
  apply hfree
  apply large_rating G Z hz
  rw [rating,hcard]
  exact obtain_rating (by linarith : (1:ℝ) ≤ p) hc (pow_pos hz' 200000)
    (hn.le.trans (Nat.cast_le.mpr hp)) hc'
end HMST
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_10853.main) := by
  intro h
  obtain ⟨C,hc,hp⟩ := HMST.lower_consequence (k := HMST.lengthK) (by decide) h
  exact HMST.end_contradiction C 100000000 hc le_rfl hp
