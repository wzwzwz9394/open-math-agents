import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

-- === MOD 470: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSocket ===
section
noncomputable section
namespace Multiset
variable {I J X Y : Type*}
public def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f
theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!
theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  rw [map_map]; rfl
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl
theorem sum_tab [Fintype I] [AddCommMonoid X] (f : I → X) : (tab f).sum = ∑ i, f i := by
  rw [tab_def]; rfl
theorem bind_tab [Fintype I] (f : I → X) (g : X → Multiset Y) :
    (tab f).bind g = ∑ i, g (f i) := by
  rw [tab_def, bind_map]; rfl
variable [Finite I] [Finite J]
@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..
@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]
@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]
theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]
theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl
theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})
theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]
universe u
theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩
theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]
theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]
theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]
theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public abbrev Socket (K : Type*) := K × K
variable {K K' X : Type*} {V W : Type}
public def InBal (s : Multiset (Socket K)) : Prop := s.map Prod.swap = s
public def sockets (sock : X → Port → Socket K) (m : Multiset X) : Multiset (Socket K) :=
  m.bind fun x => Multiset.tab (sock x)
public def Bal (sock : X → Port → Socket K) (m : Multiset X) : Prop :=
  InBal (sockets sock m)
public abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) : K :=
  sock (f d.1) d.2
public def Map.Match (G : Map V) (s : Dart V → Socket K) : Prop :=
  ∀ d, s (G.flip d) = (s d).swap
@[simp]  theorem inBal_zero : InBal (0 : Multiset (Socket K)) := rfl
theorem InBal.add {s t : Multiset (Socket K)} (hs : InBal s) (ht : InBal t) :
    InBal (s + t) := by rw [InBal, Multiset.map_add, hs, ht]
theorem InBal.map {s : Multiset (Socket K)} (hs : InBal s)
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap) :
    InBal (s.map f) := by
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map, hs]
theorem inBal_map {s : Multiset (Socket K)}
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap)
    (hi : Function.Injective f) :
    InBal (s.map f) ↔ InBal s := by
  refine ⟨fun h => ?_, fun h => h.map f hf⟩
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map] at h
  exact Multiset.map_injective hi h
theorem InBal.filter {s : Multiset (Socket K)} (hs : InBal s)
    (p : Socket K → Prop) [DecidablePred p] (hp : ∀ k, p k.swap ↔ p k) :
    InBal (s.filter p) := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr (p := p ∘ Prod.swap) (q := p) (fun k _ => hp k))
theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]
theorem inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ g : I → I, Function.Involutive g ∧
      ∀ i, p (g i) = (p i).swap := by
  rw [InBal, Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm, ?_⟩
  rintro ⟨g,hg,h⟩
  exact Multiset.tab_eq_iff.mpr ⟨hg.toPerm, fun i => (h i).symm⟩
theorem sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod (onPorts sock f)]
  rfl
theorem bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal, sockets_tab, inBal_tab]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩, h⟩, fun ⟨G,h⟩ => ⟨_, G.involutive, h⟩⟩
theorem Map.Match.unique {s : Dart V → Socket K} {G H : Map V}
    (hG : G.Match s) (hH : H.Match s) (hi : Function.Injective s) : G = H := by
  exact Map.ext fun d => hi ((hG d).trans (hH d).symm)
theorem Map.Match.rename {s : Dart V → Socket K} {G : Map V}
    (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match (s ∘ onDart e.symm) := by
  intro d
  simpa [Map.rename_flip, onDart] using h (onDart e.symm d)
variable {A : Type}
public def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i), e.nbr i)
theorem Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun u => (e u).self) v := by
  constructor
  · intro h v
    apply Env.ext
    · rfl
    exact funext fun i => congrArg Prod.fst (h (v,i)).symm
  · intro h d
    dsimp only [onPorts]
    conv_lhs => rw [h]
    conv_rhs => rw [h d.1]
    simp [Env.sock]
theorem Map.match_env_of (G : Map V) (f : V → A) :
    G.Match (onPorts Env.sock (G.env f)) :=
  match_env.mpr fun _ => rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 471: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarKnit ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure Knit (b : ℕ) (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (hm : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
public instance {b : ℕ} {D : Type} (K : Knit b D) : Finite K.R := K.finite
namespace Knit
variable {b : ℕ} {D : Type} (L : Knit b D)
public def roots (m : Multiset L.R) : ℕ :=
  (m.map L.terminal).count (some ⟨0, L.pos⟩)
public def Exposes (x : Fin b → Bool) (m : Multiset L.R) : Prop :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i
public structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m
public structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows
theorem Cfg.ext {x : Fin b → Bool} {c₁ c₂ : L.Cfg x} (h : c₁.rows = c₂.rows) : c₁ = c₂ := by cases c₁; cases c₂; simp_all
public def cost (m : Multiset L.R) : D → ℤ :=
  (m.map L.charge).sum
variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]
@[simp]  theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]
theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R}
    (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq hcount.symm)).1
  exact ⟨v⟩
theorem Valid.sound (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le
theorem Valid.exists_match (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal
theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1
theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := by
  intro v w h'
  have : ((v,0) : Dart V) = (w,0) := h.sock_inj hf (by simp [onPorts, h'])
  exact congrArg Prod.fst this
theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)
public instance : Fintype (L.Cfg x) := by
  letI := Fintype.ofFinite L.R
  have : Finite (L.Cfg x) :=
    Finite.of_injective (fun c => (⟨c.rows, c.valid.nodup⟩ : Finset L.R))
      fun c₁ c₂ h => by cases c₁; cases c₂; simp only [Cfg.mk.injEq]; exact congrArg Finset.val h
  exact Fintype.ofFinite _
theorem roots_eq_of_panel {f : V → L.R} {G : Map V} (hp : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((huniq a a.2).trans (huniq b b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem existsUnique_valid (hb : Bal L.sock m) (hroot : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have hV : Nonempty V := by
    exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by simpa [← Multiset.card_eq_zero] using hne))
  obtain ⟨_,hp⟩ := L.sound hV G f hm hroot
  refine ⟨(fun i => L.bit (f (hp.root i))), ⟨hb, roots_eq_of_panel hp, ?_⟩, ?_⟩
  · rw [exposes_tab]
    intro v i hv
    rw [hp.eq_root hv]
  · intro x hx
    funext i
    exact (exposes_tab.mp hx.exposes _ i (hp.terminal_root i)).symm
end Knit
public structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1
public def Kit.weight {b : ℕ} {D : Type} (L : Kit b D) (m : Multiset L.R) : ℤ :=
  (m.map L.wt).prod
public structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D
namespace CostGate
variable {D : Type}
public def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
public def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ
end CostGate
variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)
open Classical in
public def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      (2:ℝ) ^ C.exponent j cost * ((∏ i, (bundle i).weight (c i).rows : ℤ) : ℝ)
    else 0
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 472: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
public instance {b : ℕ} (S : Slab b) : Finite S.V := S.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
public structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w
theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩
open Classical in
public def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0
end Slab
namespace Grammar
public structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height
public structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
public instance {s : Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)} (C : Compression s z t S) : Finite C.D := C.finite
end Grammar
public def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)
public def PatchImpliesCompression : Prop := PatchRule → HasCompression
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 473: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)
public def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA
public def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB
theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 474: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskWindow ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub
namespace Window
open Map
public instance {b k : ℕ} (W : Window b k) : Finite W.V := W.finite
public instance {b k : ℕ} (W : Window b k) : Nonempty W.V := W.nonempty
variable {b : ℕ}
section
variable {k : ℕ}
public inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift (List.ofFn old.stub))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW
private structure Admissible (W : Window b k) (x : Fin b → Map.Plane)
    (u : Dart W.V → Map.Plane) : Prop where
  sum (v : W.V) : ∑ p, u (v,p) = 0
  neg (d : Dart W.V) (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val (v : W.V) (t : Fin b) (ht : W.terminal v = some t) : u (v,0) = x t
private theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x : Fin b → Map.Plane} {u : Dart W.V → Map.Plane} :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ (fun _ => h _)⟩, ?_⟩
  · simpa using hd
  · intro hu
    refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
    · simpa using hd
    · simp [h]
private theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → Map.Plane} {u : Dart newW.V → Map.Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)
theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]
theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]
end
variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)
public def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv
public def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2
public abbrev embedStub := Map.embedStub fun i => (W i).stub
theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..
theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd
theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])
theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)
private theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → Map.Plane) (x : Fin b → Map.Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have not_mem (i : I) (d : Dart (W i).V) :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        (d.2 = 0 → (W i).terminal d.1 = none) := by
    rw [List.mem_ofFn]
    obtain ⟨v,p⟩ := d
    constructor
    · rintro h rfl
      cases he : (W i).terminal v with
      | none => rfl
      | some t =>
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) he
        exact (h ⟨t, by rw [this]⟩).elim
    · rintro h ⟨t,he⟩
      have hp : p = 0 := congrArg Prod.snd he.symm
      have hv : r t = ⟨i,v⟩ := congrArg Prod.fst he
      have := hr t
      rw [hv, terminals, h hp] at this
      cases this
  constructor
  · rintro ⟨hu,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => hu.sum ⟨i,v⟩, ?_, ?_⟩
      · intro d hd hn
        rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
        exact hu.neg _ ((not_mem i d).mpr hn)
      · intro v t ht
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) ht
        rw [this]
        rfl
    · rintro ⟨i,s⟩
      rw [← flip_stub W φ hinv]
      refine hu.neg _ ((not_mem i ((W i).stub s)).mpr fun hp => ?_)
      by_contra h
      exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  · rintro ⟨h,k1⟩
    refine ⟨⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t (hr t)⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact k1 s
    · intro i d hd hm
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg _ hd ((not_mem i d).mp hm)
variable {W φ hinv}
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)
  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl
end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 475: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarProject ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {b : ℕ} {D : Type}
namespace Knit
public def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum
public structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap
namespace Proj
variable {U L : Knit b D} {V : Type} (p : U.Proj L)
theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) :=
  fun d => p.compatible (h d)
variable {x : Fin b → Bool}
theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) :
    Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩
@[simp]  theorem cost_map (m : Multiset U.R) :
    L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]
@[simp]  theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by
  simp [mass, p.heat]
@[simp]  theorem roots_map (m : Multiset U.R) :
    L.roots (m.map p.forget) = U.roots m := by
  simp [roots, p.terminal]
@[simp]  theorem exposes_map (m : Multiset U.R) :
    L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes, p.terminal, p.bit]
theorem valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  constructor
  · rintro ⟨h, hr, he⟩
    exact ⟨h, p.bal_of h, by simpa, by simpa⟩
  · rintro ⟨h, -, hr, he⟩
    exact ⟨h, by simpa using hr, by simpa using he⟩
public def cfg (c : U.Cfg x) : L.Cfg x :=
  ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩
@[simp]  theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl
theorem equiv_fiber [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
           {u : U.Cfg x // p.cfg u = c},
       ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  have hv (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
      U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
    rw [p.valid_iff, Multiset.map_tab, funext hg, hf,
      and_iff_left c.valid, bal_tab]
    refine ⟨?_, fun h => ⟨G,h⟩⟩
    rintro ⟨H,h⟩
    have hp := p.matches_of h
    rw [funext hg] at hp
    rwa [hm.unique hp (c.valid.sock_inj hf)]
  refine ⟨Equiv.ofBijective (fun g => ⟨⟨_, (hv _ g.2.1).mpr g.2.2⟩, ?_⟩) ?_, fun _ => rfl⟩
  · rename_i g
    apply Cfg.ext
    change (Multiset.tab _).map _ = _
    rw [Multiset.map_tab, funext g.2.1, hf]
  · constructor
    · intro g g' h
      apply Subtype.ext
      apply Multiset.tab_ext (c.valid.inj hf) g.2.1 g'.2.1
      exact congrArg (fun u => (Subtype.val u).rows) h
    · rintro ⟨u,hu⟩
      have : u.rows.map p.forget = Multiset.tab f :=
        (congrArg Cfg.rows hu).trans hf.symm
      obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq this
      exact ⟨⟨g,hf',(hv _ hf').mp (hg.symm ▸ u.valid)⟩, Subtype.ext (by cases u; simp only [Knit.Cfg.mk.injEq]; exact hg)⟩
theorem bijective_cfg
    (h : ∀ (W : Type) [Finite W] (G : Map W) (f : W → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Function.Bijective (p.cfg (x := x)) := by
  have unique (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨W, _, f, hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    obtain ⟨g,hg,huniq⟩ := h W G f (hf.symm ▸ c.valid) hm
    refine ⟨(e ⟨g,hg⟩).1, (e ⟨g,hg⟩).2, fun u hu => ?_⟩
    obtain ⟨g',hg'⟩ := e.surjective ⟨u,hu⟩
    exact congrArg Subtype.val (hg'.symm.trans (congrArg e (Subtype.ext (huniq _ g'.2))))
  exact ⟨fun _ _ hh => (unique _).unique hh rfl, fun c => (unique c).exists⟩
end Proj
end Knit
namespace Kit
public structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))
namespace Refines
@[simp]  theorem weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by
  simp [weight, p.wt]
variable {I : Type} [Fintype I] {b : I → ℕ} {U L : ∀ i, Kit (b i) D}
theorem value (p : ∀ i, (U i).Refines (L i)) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  classical
  unfold bundleValue
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ ((p i).bijective (x i))) _ _ (fun c => ?_)
  simp
end Refines
end Kit
private theorem code_one {X K : Type} [Finite X] (f : X → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧ (∀ x, enc (f x) < Nat.card X) := by
  classical
  refine ⟨fun k => if h : ∃ x, f x = k then Finite.equivFin X h.choose else 0,
    ?_, ?_⟩
  · intro k hk k' hk'
    change ∃ x, f x = _ at hk hk'
    simp only [dif_pos hk, dif_pos hk']
    intro he
    have : hk.choose = hk'.choose := (Finite.equivFin X).injective (Fin.ext he)
    exact hk.choose_spec.symm.trans ((congrArg f this).trans hk'.choose_spec)
  · intro x
    dsimp only
    rw [dif_pos (show ∃ x', f x' = f x from ⟨_,rfl⟩)]
    exact Fin.isLt _
private theorem code_two {X Y K : Type} [Finite X] [Finite Y] (f : X → K) (g : Y → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧
      (∀ x, enc (f x) < Nat.card X + Nat.card Y) ∧
      (∀ y, enc (g y) < Nat.card Y) := by
  classical
  obtain ⟨a, ha, hA⟩ := code_one f
  obtain ⟨e, he, hE⟩ := code_one g
  have hE' (k) (hk : k ∈ Set.range g) : e k < Nat.card Y := by
    obtain ⟨_, rfl⟩ := hk
    exact hE _
  refine ⟨fun k => if k ∈ Set.range g then e k else a k + Nat.card Y, ?_, ?_, ?_⟩
  · intro k hk k' hk'
    dsimp only
    split_ifs with h h' h'
    · exact he h h'
    · have := hE' _ h
      omega
    · have := hE' _ h'
      omega
    · exact fun hy => ha hk hk' (Nat.add_right_cancel hy)
  · intro x
    dsimp only
    split_ifs with h
    · exact (hE' _ h).trans_le (Nat.le_add_left ..)
    · gcongr
      exact hA _
  · simp [hE]
public def SameMatches {X K K' : Type} (s : X → Port → Socket K)
    (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap
theorem Socket.recode {X K : Type} [Finite X] (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  let f (z : X × Port × Bool) :=
    if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2
  obtain ⟨enc, hi, ha, he⟩ := code_two f (fun z : Subtype P × Port × Bool => f (z.1,z.2))
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨fun x i => (enc (s x i).1, enc (s x i).2), ?_, ?_, ?_⟩
  · intro x i y j
    constructor
    · intro h
      dsimp only
      rw [h]
      rfl
    · intro h
      apply Prod.ext
      · exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ (congrArg Prod.fst h)
      · exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ (congrArg Prod.snd h)
  · intro x i
    have h : Nat.card (Subtype P) ≤ Nat.card X := Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (max_lt (ha (x,i,true)) (ha (x,i,false))).trans_le (by omega)
  · intro x hx i
    exact max_lt (he (⟨x,hx⟩,i,true)) (he (⟨x,hx⟩,i,false))
theorem SameMatches.match_iff {X K K' V : Type} {s : X → Port → Socket K}
    {t : X → Port → Socket K'} (h : SameMatches s t)
    {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun hf d => h.mp (hf d), fun hf d => h.mpr (hf d)⟩
namespace Kit
public def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩
public instance (U : Kit b D) : Finite U.trim.K := Set.finite_range _
theorem card_trim_key (U : Kit b D) : Nat.card U.trim.K ≤ Nat.card U.R * 8 := by
  change Nat.card (Set.range _) ≤ _
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
    (by simp [Nat.card_prod, Port])
theorem same_trim (U : Kit b D) : SameMatches U.sock U.trim.sock := by
  intro _ _ _ _
  simp [trim, Prod.ext_iff, Subtype.ext_iff]
public def trimRefines (U : Kit b D) : U.trim.Refines U where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := fun h => U.same_trim.mpr h
  wt _ := rfl
  bijective _ := by
    apply Knit.Proj.bijective_cfg
    intro W _ G f _ hm
    refine ⟨f, ⟨(fun _ => rfl), (SameMatches.match_iff U.same_trim).mp hm⟩, fun g hg => ?_⟩
    exact funext hg.1
end Kit
public def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))
theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto
public structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1
namespace Deck
variable (L : Deck b D)
public def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    refine ⟨?_, hp⟩
    intro d e h
    exact hi (congrArg (fun p => (p.1.1,p.2.1)) h)
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _
public def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1
variable {V : Type}
theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap
variable {x : Fin b → Bool}
public def weight (c : L.Cfg x) : ℤ :=
  ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows
theorem lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) :
    ∃ u, L.proj.cfg u = c := by
  classical
  by_contra! hnone
  have hempty : IsEmpty {u // L.proj.cfg u = c} :=
    ⟨fun u => hnone u.1 u.2⟩
  exact h (by simp [weight, finsum_eq_sum_of_fintype])
private theorem sigma_decompose {X : Type} {Y : X → Type}
    (g : V → Sigma Y) {f : V → X} (hf : ∀ v, (g v).1 = f v) :
    ∃ s : ∀ v, Y (f v), g = fun v => ⟨_, s v⟩ := by
  rw [← funext hf]
  exact ⟨fun v => (g v).2, rfl⟩
open Classical in
theorem weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  obtain ⟨e,he⟩ := L.proj.equiv_fiber c hf hm
  let S := {s : (v : V) → (L.rule (f v)).state //
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)}
  let A := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧
    G.Match (onPorts L.full.sock g)}
  let lift (s : S) : A :=
    ⟨(fun v => ⟨f v,s.1 v⟩), (fun _ => rfl), L.match_full.mpr ⟨hm,s.2⟩⟩
  have hlift : Function.Bijective lift := by
    constructor
    · intro s t h
      ext v
      exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val h) v)).2
    · rintro ⟨g,hg,h⟩
      obtain ⟨s,rfl⟩ := sigma_decompose g hg
      exact ⟨⟨s,(L.match_full.mp h).2⟩,rfl⟩
  let := Fintype.ofFinite V
  let := Fintype.ofFinite ((v : V) → (L.rule (f v)).state)
  rw [weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun s => G.Match (LocalRule.messages (fun v => L.rule (f v)) s))
      _ (by simp)]
  symm
  refine Fintype.sum_equiv ((Equiv.ofBijective _ hlift).trans e) _ _ (fun s => ?_)
  change ∏ᶠ v, _ = L.full.weight (e (lift s)).1.rows
  rw [he, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
end Deck
open Classical
variable {I : Type} [Fintype I]
variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
theorem Grammar.sum_pi_fiber {R : Type*} [AddCommMonoid R]
    (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → R) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let rearr : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
              (∀ i, (x : X i) × {y // π i y = x}) := {
    toFun p i := ⟨p.1 i, p.2 i⟩
    invFun q := ⟨fun i => (q i).1, fun i => (q i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let e := rearr.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl
public def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then 2 ^ (C.exponent j q) else 0
theorem Deck.bundle_eq {b : I → ℕ} (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  unfold bundleValue
  rw [Grammar.sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
    simpa using (congrArg (fun c => (L i).cost c.rows) (u i).2.symm)
  simp only [hc, CostGate.coeff, ite_mul, zero_mul]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 476: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarZipper ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
variable {K X V W I : Type} {b : ℕ}
theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (hf : G.Match (onPorts sock f)) (hg : H.Match (onPorts sock g))
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective (onPorts sock f)) (hp : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective (onPorts sock f ∘ onDart e) := by
    refine hi.comp ?_
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa [onDart] using h
  have h := hf.rename e.symm
  rw [hg.unique h hi']
  exact ⟨hi', hp.rename e.symm⟩
theorem sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {p : Port}
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext (Prod.ext rfl (hx _ _ d.2).2.symm)
    right_inv _ := rfl
  }
theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m : Multiset X} (h : Bal sock m) {x y : X} {p q : Port}
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q)
    (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]
public def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap
namespace Window
variable {k : I → ℕ}
open Map (embedDart)
public def Inside {n : ℕ} (w : Window b n) (s : Dart w.V → Socket K) : Prop :=
  ∀ d, d ∉ Set.range w.stub → s (w.G.flip d) = (s d).swap
theorem dart_cases {n : ℕ} (w : Window b n) {P : Dart w.V → Prop}
    (hs : ∀ i, P (w.stub i)) (ho : ∀ d, d ∉ Set.range w.stub → P d) (d) : P d := by
  by_cases h : d ∈ Set.range w.stub
  · obtain ⟨_,rfl⟩ := h
    exact hs _
  · exact ho d h
theorem flip_out {n : ℕ} (w : Window b n) {d : Dart w.V}
    (hd : d ∉ Set.range w.stub) : w.G.flip d ∉ Set.range w.stub := by
  rintro ⟨s,h⟩
  exact hd ⟨s, by simpa [w.fixed] using congrArg w.G.flip h⟩
public abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)
variable (w : ∀ i, Window b (k i))
public abbrev Vert := (i : I) × (w i).V
public abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) :=
  embedDart (V := fun i => (w i).V) i
theorem embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (fun d => d.1.1) h
  subst j
  congr 1
  apply (w i).inj
  simpa [embedStub, Map.embedStub, embedDart, onDart, Prod.ext_iff] using h
theorem stub_bijective {p : Dart (Vert w) → Prop}
    (hp : ∀ i d, p (embedDart i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, ↑(e s) = embedStub w s := by
  refine ⟨Equiv.ofBijective (fun s => ⟨embedStub w s, (hp _ _).mpr ⟨_,rfl⟩⟩) ?_,
    fun _ => rfl⟩
  refine ⟨fun _ _ h => embedStub_injective w (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := (hp i (v,p')).mp h
  exact ⟨⟨i,s⟩, Subtype.ext (congrArg (embedDart (V := fun i => (w i).V) i) he)⟩
theorem inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ k, p k.swap ↔ p k)
    (h : ∀ i d, p (s (embedDart i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) :
    InBal (Multiset.tab (s ∘ embedStub w)) := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective w (p := p ∘ s) h
  convert bdy using 1
  exact Multiset.tab_eq_iff.mpr ⟨e, fun i => congrArg s (he i).symm⟩
theorem match_glue_iff (φ : Stubs k → Stubs k) (hinv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ hinv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro h
    constructor
    · intro i d hd
      simpa only [flip_other w φ hinv i d hd] using! h (embedDart i d)
    · intro p
      simpa only [flip_stub] using! h (embedStub w p)
  · rintro ⟨hi,hf⟩
    refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
    · intro p
      rw [flip_stub]
      exact hf p
    · intro i d hd
      rw [flip_other _ _ _ _ _ hd]
      exact hi i d hd
end Window
namespace Grammar.Zipper
open Window
variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)
public def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)
public abbrev Key (K : Type) := Dart (Vert w) ⊕ K
public def external (s : Socket K) : Socket (Key w K) := (.inr s.1, .inr s.2)
theorem external_injective : Injective (external w (K := K)) := by
  simp [Injective, external]
open Classical in
public def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then
    external w (edge t h.choose)
  else
    (.inl (inc w t d), .inl (inc w t ((w t).G.flip d)))
public def sock (r : Vert w) (p : Port) : Socket (Key w K) :=
  socket w edge r.1 (r.2,p)
theorem socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = external w (edge t i) := by
  have h : (w t).stub i ∈ Set.range (w t).stub := ⟨_,rfl⟩
  rw [socket, dif_pos h, (w t).inj h.choose_spec]
theorem inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d hd
  simp [socket, hd, (w t).flip_out hd]
theorem socket_unique (t : T) (d : Dart (w t).V) (hd : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port)
    (h : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  rw [socket, dif_neg hd, sock, socket] at h
  split at h
  · simp [external] at h
  · have he := Sum.inl.inj (congrArg Prod.fst h)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
theorem count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (v v' : (w t).V) :
    m.count ⟨t,v⟩ = m.count ⟨t,v'⟩ := by
  refine ((w t).conn v v').const (fun v => m.count ⟨t,v⟩) ?_
  refine (w t).dart_cases (fun i => by rw [(w t).fixed]) ?_
  intro d hd
  exact h.count_eq (socket_unique w edge t d hd)
    (socket_unique w edge t _ ((w t).flip_out hd)) (inside w edge t d hd)
public def leader (t : T) : Vert w := ⟨t,Classical.ofNonempty⟩
open Classical in
public def pack (m : Multiset (Vert w)) : Multiset T :=
  (m.filter (fun r => leader w r.1 = r)).map Sigma.fst
section
open Classical
private theorem count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons r m ih =>
    rw [pack, Multiset.filter_cons]
    split
    · rename_i h
      have he : leader w t = r ↔ t = r.1 :=
        ⟨fun e => congrArg Sigma.fst e, fun e => by rw [e, h]⟩
      simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.count_cons, he, ← ih]
      rfl
    · have he : leader w t ≠ r := by rintro rfl; contradiction
      rwa [zero_add, Multiset.count_cons_of_ne he]
private theorem count_flat (m : Multiset T) (r : Vert w) :
    (m.bind (rows w)).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, Nat.add_right_inj, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    · rename_i h
      change s = t at h
      subst s
      simp
    · rename_i h
      have : t ≠ s := Ne.symm h
      simp [this]
@[simp]  theorem pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  rw [Multiset.ext]
  intro t
  rw [count_pack, count_flat]
  rfl
theorem flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact count_eq w edge h t _ _
end
variable (f : I → T)
public abbrev windows (i : I) : Window b (k (f i)) := w (f i)
public abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩
theorem tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl
public abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2
theorem sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      external w (stubs edge f s) :=
  socket_stub ..
theorem matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (hinv : Involutive φ) (hφ : Fits φ (stubs edge f)) :
    (glue (windows w f) φ hinv).Match (onPorts (sock w edge) (present w f)) := by
  rw [match_glue_iff]
  refine ⟨fun i => inside w edge (f i), ?_⟩
  intro s
  simp only [comp_apply, sock_stub, hφ s]
  rfl
theorem balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔
      InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    let p (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have hstub (i : I) (d : Dart (w (f i)).V) :
        p (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases hd : d ∈ Set.range (w (f i)).stub <;> simp [socket, p, external, hd]
    rw [← inBal_map (external w) (fun _ => rfl) (external_injective w),
        Multiset.map_tab, ← funext (sock_stub w edge f)]
    exact inBal_boundary (windows w f) (s := onPorts (sock w edge) (present w f))
      p (fun _ => and_comm) hstub h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,matches_glue w edge f hinv hφ⟩
theorem injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  simpa [present] using h
theorem injective_sock (hf : Injective f) (hs : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let s := onPorts (sock w edge) (present w f)
  have internal (i : I) (d : Dart (windows w f i).V)
      (hd : d ∉ Set.range (windows w f i).stub) (e : Dart (Vert (windows w f)))
      (he : s e = s (inc (windows w f) i d)) :
      e = inc (windows w f) i d := by
    obtain ⟨h₁,h₂⟩ := socket_unique w edge (f i) d hd _ _ he
    exact Prod.ext (injective_present w f hf h₁) h₂
  rw [Injective]
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h e he => (internal i d h e he.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h he => internal i d h _ he)
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs (external_injective w he)]
end Grammar.Zipper
namespace Window
variable {k : I → ℕ} (w : ∀ i, Window b (k i))
public structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l
namespace Boundary
theorem ext {φ : Stubs k → Stubs k} {l : ℕ} {y z : Boundary φ l} (h : y.msg = z.msg) : y = z := by cases y; cases z; simp_all
variable {φ : Stubs k → Stubs k} {l : ℕ}
public def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩
public def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)
public instance [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _
theorem card [Fintype I] (φ : Stubs k → Stubs k) (l : ℕ) :
    Fintype.card (Boundary φ l) ≤ 2^(2*l * ∑ i, k i) := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ (code φ l).injective).trans ?_
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sigma, two_mul,
    pow_mul, pow_add]
  simp only [Nat.card_fin]
  exact le_rfl
end Boundary
open Classical
private theorem match_filter [Finite I] {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (s : Dart (Vert w) → Socket ℕ)
    (hsmall : ∀ d, (s d).1 < 2^l ∧ (s d).2 < 2^l) (r : ℤ) :
    (if (glue w φ hinv).Match s then r else 0) =
      ∑ y : Boundary φ l,
        if ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)
        then r else 0 := by
  have leg (y : Boundary φ l)
      (h : ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)) :
      y.msg = s ∘ embedStub w :=
    funext fun d => ((h d.1).leg d.2).symm
  split
  · rename_i hm
    obtain ⟨hi,hf⟩ := (match_glue_iff ..).mp hm
    let y : Boundary φ l := ⟨_,hf,fun _ => hsmall _⟩
    rw [Fintype.sum_eq_single y]
    · exact (if_pos fun i => ⟨hi i, fun _ => rfl⟩).symm
    · exact fun z hz => if_neg fun h => hz (Boundary.ext (leg z h))
  · rename_i hm
    symm
    refine Finset.sum_eq_zero fun y _ => if_neg fun h => hm ?_
    refine (match_glue_iff ..).mpr ⟨fun i => (h i).flip, ?_⟩
    rw [← leg y h]
    exact y.fits
public def part {n : ℕ} (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub
variable [Fintype I]
theorem factor {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (r : Vert w → LocalRule)
    (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ hinv).Match (LocalRule.messages r s) then
        ∏ᶠ v, (r v).wt (s v)
      else 0)
    = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let (i : I) := Fintype.ofFinite (w i).V
  let (v : Vert w) := Fintype.ofFinite (r v).state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w hinv (l := l) (LocalRule.messages r s)
    (fun d => ⟨(h d.1).fst (s d.1) d.2, (h d.1).snd (s d.1) d.2⟩)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [part, Map.partition_eq]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry fun i v => (r ⟨i,v⟩).state) _ _ fun s => ?_
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!
theorem deck_factor {D : Type} (L : Deck b D)
    {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {x : Fin b → Bool} (c : L.Cfg x) {f : Vert w → L.R}
    (hf : Multiset.tab f = c.rows)
    (hm : (glue w φ hinv).Match (onPorts L.sock f))
    {l : ℕ} (h : ∀ v, (L.rule (f v)).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule (f ⟨i,v⟩)) (y.get i) := by
  rw [L.weight_eq c hf hm]
  exact factor w hinv (fun v => L.rule (f v)) h
end Window
variable {Y D : Type}
public def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}
section
variable (t : X → Option (Fin b)) (β : X → Bool)
theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]
theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he
theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]
theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl
theorem observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map, Multiset.map_tab]
  rfl
theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..
end
namespace Knit
variable (L : Knit b D) {x : Fin b → Bool}
public def obs (m : Multiset L.R) := observations L.terminal L.bit m
public def terms (m : Multiset L.R) := (L.obs m).card
theorem roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ :=
  (count_observations ..).symm
theorem exposes_obs (m : Multiset L.R) :
    L.Exposes x m ↔ ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  simp only [obs, mem_observations]
  constructor
  · rintro h i y ⟨r,hr,he,rfl⟩
    exact h r hr i he
  · exact fun h r hr i he => h i _ ⟨r,hr,he,rfl⟩
theorem valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧
      ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs, ← exposes_obs]
  exact ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
theorem terms_zero (m : Multiset L.R) :
    L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms, obs, Multiset.card_eq_zero, observations_eq_zero]
theorem Valid.terms {L} {m : Multiset (L : Knit b D).R} (h : L.Valid x m) :
    L.terms m = b := by
  suffices (L.obs m).map Prod.fst = Finset.univ.val by
    simpa [Knit.terms] using congrArg Multiset.card this
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := h.exists_match rfl
  rw [Multiset.ext]
  intro i
  rw [obs, count_observations, Multiset.map_tab, Multiset.count_tab]
  obtain ⟨v,hv,hu⟩ := (h.sound rfl hm).2.each i
  simp
  exact Fintype.card_eq_one_iff.mpr ⟨⟨v,hv⟩, fun y => Subtype.ext (hu y y.2)⟩
theorem terms_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.terms (m.bind f) = (m.map (fun x => L.terms (f x))).sum := by
  rw [terms, obs, observations_bind, Multiset.card_bind]
  rfl
theorem mass_bind (q : ℕ) (m : Multiset X) (f : X → Multiset L.R) :
    L.mass q (m.bind f) = (m.map (fun x => L.mass q (f x))).sum := by
  rw [mass, Multiset.map_bind, Multiset.sum_bind]
  rfl
theorem cost_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.cost (m.bind f) = (m.map (fun x => L.cost (f x))).sum := by
  rw [cost, Multiset.map_bind, Multiset.sum_bind]
  rfl
theorem card_le_mass {q : ℕ} (hq : 0 < q) (m : Multiset L.R) :
    m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact Nat.add_le_add (Nat.one_le_pow _ _ hq) ih
end Knit
namespace Grammar
theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩
theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y
private theorem read_list {a b : List X} {c d : List (Option X)}
    (h : a.map some ++ none :: c = b.map some ++ none :: d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      simpa using ih h
theorem card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X + 2)^(n + Fintype.card I) := by
  let enc (is : List I) (y : Y) := is.flatMap fun i => (f y i).map some ++ [none]
  have read (is : List I) (y z : Y) (h : enc is y = enc is z) :
      ∀ i ∈ is, f y i = f z i := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have he : (f y i).map some ++ none :: enc is y =
          (f z i).map some ++ none :: enc is z := by simpa [enc] using h
      obtain ⟨h₁,h₂⟩ := read_list he
      simpa using And.intro h₁ (ih h₂)
  have inj : Injective (enc Finset.univ.toList) :=
    fun y z h => hf (funext fun i => read _ y z h i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj fun y => ?_).2
  simpa [enc, List.length_flatMap, Finset.sum_add_distrib] using hn y
theorem card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m)
    {f : Y → ∀ i, Multiset (Z i)} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m + 2)^(n + Fintype.card I) := by
  let key (i : I) : Z i ↪ Fin m :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hm i))
  have inj : Injective (fun y i => ((f y i).map (key i)).toList) := by
    intro y z h
    refine hf (funext fun i => Multiset.map_injective (key i).injective ?_)
    simpa using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun h i)
  simpa using card_lists inj (n := n) (fun y => by simpa using hn y)
end Grammar
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 477: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReplace ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open Function Window
public structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap
namespace CutDeck
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)
public def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2
theorem outer_iff {V : Type} {G : Map V} {f : V → L.R} (hm : G.Match (onPorts L.sock f))
    (d : Dart V) :
    L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  have : (onPorts L.sock f d).2 = (onPorts L.sock f (G.flip d)).1 :=
    congrArg Prod.fst (hm d).symm
  rw [outer, this, onPorts, onPorts, L.own, L.own]
public structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part (v : W.V) : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term (v : W.V) : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross (d : Dart W.V) : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k
public structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows
variable {L}
namespace Desc
theorem ext {d₁ d₂ : L.Desc} (h : d₁.rows = d₂.rows) : d₁ = d₂ := by cases d₁; cases d₂; simp_all
variable (d : L.Desc)
public def layout : L.Layout := d.spec.choose
public abbrev k := d.layout.k
public abbrev W : Window b d.k := d.layout.W
public abbrev row (v : d.W.V) : L.R := d.layout.row v
theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec
public def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)
public abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)
public abbrev size := d.rows.card
public abbrev terms := L.terms d.rows
public abbrev mass (q : ℕ) := L.mass q d.rows
public abbrev cost := L.cost d.rows
theorem card : Nat.card d.W.V = d.size := by
  rw [size, ← d.tab_row, Multiset.card_tab]
theorem small : d.size ≤ cap := d.card ▸ d.layout.small
theorem k_le : d.k ≤ 4 * d.size := by
  simpa [Nat.card_prod, d.card, mul_comm] using
    Nat.card_le_card_of_injective _ d.W.inj
theorem size_pos : 0 < d.size := d.card ▸ Nat.card_pos
theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms, Knit.terms_zero, ← d.tab_row]
  simp [W, row, d.layout.term]
theorem k_pos (h : d.terms = 0) : 0 < d.k :=
  d.layout.pos (d.terms_zero.mp h)
end Desc
variable (L) in
theorem card_desc : Nat.card L.Desc ≤ (Nat.card L.R + 1)^cap :=
  (finite_card_soup (fun _ _ => Desc.ext) Desc.small).2
public instance : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1
theorem realize [HasOpenLift] {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id)
    (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hp := (hv.sound rfl hm).2
  have cut := (L.guarantee hv hm).2
  let p (v : V) := L.part (f v) = i
  let H := G.induce p
  have conn : H.Preconn := cut.part i
  let g (v : Subtype p) := f v.1
  let S (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have fixed (d) (hd : S d) : H.flip d = d := G.induce_flip_of_neg _ _ hd
  obtain ⟨k,stub,inj,range,lift⟩ := HasOpenLift.order H conn S fixed
  have sep (v : Subtype p) (ht : L.terminal (g v) ≠ none) :
      p (G.flip (v,0)).1 := by
    rw [hp.stub v.1 ht]
    exact v.2
  obtain ⟨v,hv⟩ := hi
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := H
    conn := conn
    stub := stub
    inj := inj
    fixed := fun s => fixed _ ((range _).mp ⟨_,rfl⟩)
    terminal := L.terminal ∘ g
    term_fixed := by
      intro u ht
      rw [show H = G.induce p from rfl, G.induce_flip_of_pos _ _ (sep u ht)]
      simp [hp.stub u.1 ht]
    sep := fun u ht h => (range _).mp h (sep u ht)
  }
  refine ⟨⟨Multiset.tab g, ⟨{
    k := k
    W := W
    row := g
    id := i
    part := fun u => u.2
    leader := ?_
    term := fun _ => rfl
    small := cut.small i
    cross := ?_
    inside := ?_
    lift := lift
    pos := ?_
  }, rfl⟩⟩, rfl⟩
  · obtain ⟨w,hw,hn⟩ := cut.leader v
    exact ⟨⟨w,hw.trans hv⟩, hn.trans hv⟩
  · rintro ⟨⟨u,hu⟩,j⟩
    refine (L.outer_iff hm (u,j)).trans (Iff.trans ?_ (range _).symm)
    change L.part (f u) ≠ _ ↔ L.part (f (G.flip (u,j)).1) ≠ i
    change L.part (f u) = i at hu
    rw [hu]
    exact ne_comm
  · rintro ⟨u,j⟩ hd
    have hn : p (G.flip (u.1,j)).1 := not_not.mp (fun h => hd ((range _).mpr h))
    dsimp only [W, H]
    rw [G.induce_flip_of_pos _ _ hn]
    exact hm (u.1,j)
  · intro he
    by_contra hk
    have all (w : V) : p w := (hp.preconn v w).induct hv (by
      intro u j hu
      by_contra hc
      obtain ⟨s,_⟩ := (range (⟨u,hu⟩,j)).mpr hc
      exact hk (Fin.pos s))
    obtain ⟨w,hw,_⟩ := hp.each ⟨0,L.pos⟩
    cases hw.symm.trans (he ⟨w,all w⟩)
public def flat (p : Multiset L.Desc) := p.bind Desc.rows
theorem cover [HasOpenLift] (c : L.Cfg x) :
    ∃ p : Multiset L.Desc, flat p = c.rows := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  let pid (v : V) := L.part (f v)
  let I := Set.range pid
  choose d hd using fun i : I => realize hv i i.2
  let e : ((i : I) × {v // pid v = i}) ≃ V := {
    toFun p := p.2.1
    invFun v := ⟨⟨pid v, v,rfl⟩,⟨v,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨v,h⟩⟩
      change pid v = i at h
      subst i
      rfl
    right_inv _ := rfl
  }
  have : Finite I := Set.finite_range pid
  refine ⟨Multiset.tab d, ?_⟩
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl
section
variable {I : Type} (d : I → L.Desc)
public abbrev arity (i : I) := (d i).k
public abbrev windows (i : I) : Window b (arity d i) := (d i).W
public abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2
theorem tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,
      ← funext (fun i => (d i).tab_row)]
  rfl
theorem terminal_present :
    L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => (Desc.layout (d v.1)).term v.2 |>.symm
public abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2
theorem cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub :=
  (d i).layout.cross p
theorem glue_match {φ : Stubs (arity d) → Stubs (arity d)} (hinv : Involutive φ)
    (hφ : Fits φ (stubs d)) :
    (glue (windows d) φ hinv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside, hφ⟩
variable [Finite I]
theorem bal_flat :
    Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    exact inBal_boundary (windows d) (s := onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d) h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,glue_match d hinv hφ⟩
theorem id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hinj := (L.guarantee hv hm).1
  intro i j he
  obtain ⟨u,hu⟩ := (d i).layout.leader
  obtain ⟨v,hv⟩ := (d j).layout.leader
  have : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := hinj ((hu.trans he).trans hv.symm)
  exact congrArg Sigma.fst this
theorem desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ h => id_injective d hv (congrArg (fun d => d.layout.id) h)
open Classical in
private theorem filter_flat (hv : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨⟨i,v⟩,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  · intro v w h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨j,v⟩,he⟩
    have : j = i := id_injective d hv (((d j).layout.part v).symm.trans he)
    subst j
    exact ⟨v,rfl⟩
end
open Classical in
private theorem mem_flat {p : Multiset L.Desc} (hv : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d hv i
  · intro he
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
    rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
    obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
    have : (d i).layout.id = r.layout.id := ((d i).layout.part v).symm.trans ha
    refine ⟨i,Desc.ext ?_⟩
    rw [← filter_flat d hv i, this, he]
theorem nodup {p : Multiset L.Desc} (hv : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d hv)
theorem unique {p q : Multiset L.Desc} (hv : L.Valid x (flat p))
    (he : flat p = flat q) : p = q := by
  have hq : L.Valid x (flat q) := he ▸ hv
  rw [Multiset.Nodup.ext (nodup hv) (nodup hq)]
  intro r
  rw [mem_flat hv, mem_flat hq, he]
public structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)
public instance {b : ℕ} {D : Type} {rate cap : ℕ} {L : CutDeck b D rate cap} {x : Fin b → Bool} {c : L.Cfg x} (E : Exhibit L c) : Fintype E.I := E.finite
theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨p,hp⟩ := cover c
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp (hp.symm ▸ c.valid.bal))
  exact ⟨⟨I,d,hp,φ,hinv,hφ⟩⟩
namespace Exhibit
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid
theorem inj : Injective P.d := desc_injective P.d P.valid
theorem tab : Multiset.tab (present P.d) = c.rows :=
  (tab_present _).trans P.rows
theorem tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d :=
  (unique P.valid (P.rows.trans hp.symm)).symm
public abbrev disk : Map (Vert (windows P.d)) := glue (windows P.d) P.φ P.inv
theorem realized : P.disk.Match (onPorts L.sock (present P.d)) :=
  glue_match P.d P.inv P.fits
theorem panel : P.disk.Panel (terminals (windows P.d)) := by
  rw [← terminal_present]
  exact (c.valid.sound P.tab P.realized).2
theorem stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))
theorem size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  rfl
theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ (P.d i).size from (P.d i).size_pos)
theorem terms : ∑ i, (P.d i).terms = b := by
  refine Eq.trans ?_ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]
theorem mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
theorem cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
theorem bound [SparseGenus] : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hcut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have hb := hcut.bound 0 P.panel.sparse
  rw [mul_zero, add_zero] at hb
  rw [← P.tab, Multiset.card_tab]
  suffices (∑ i, (P.d i).k) = P.disk.cross pid by
    rw [this]; exact hb
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p := fun d => pid d.1 ≠ pid (P.disk.flip d).1)
    (fun i d => (L.outer_iff P.realized _).symm.trans (cross P.d i d))
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp [arity]
public abbrev Data (l : ℕ) := Boundary P.φ l
theorem data_card (l : ℕ) :
    Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..
end Exhibit
public def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule
theorem Exhibit.weight {c : L.Cfg x} (P : L.Exhibit c) {l : ℕ}
    (hs : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) L.toDeck P.inv c P.tab P.realized (fun v => hs (present P.d v))
public structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap (v : W.V) (s : (rule v).state) : |(rule v).wt s| ≤ 1
  e : ℤ
namespace Alt
variable {d : L.Desc} (a : Alt d)
public def size := Nat.card a.W.V
public def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum
public def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule
end Alt
public structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)
namespace Catalog
variable {E : Type} (C : L.Catalog E)
public abbrev J (d : L.Desc) := Fin (C.count d)
public abbrev Tag := (d : L.Desc) × C.J d
public abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W
public abbrev edge (t : C.Tag) := t.1.edge
public abbrev R := Vert C.win
public def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2
public def terminal (r : C.R) := (C.win r.1).terminal r.2
public abbrev sock := Zipper.sock C.win C.edge
public def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)
public def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)
public abbrev pack := Zipper.pack C.win
theorem bal_after (p : Multiset C.Tag) :
    Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, sock, Zipper.balanced, before, Multiset.map_tab, bal_flat]
theorem obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [after, observations_bind, before, flat, Knit.obs, observations_bind,
      Multiset.bind_map]
  congr 1
  funext t
  rw [Zipper.rows, observations_tab]
  exact (C.alt _ _).obs
theorem pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p :=
  Zipper.pack_flat ..
theorem after_pack {m : Multiset C.R} (h : Bal C.sock m) :
    C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h
private theorem sound_valid {V : Type} [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match (onPorts C.sock g))
    {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  replace hv : L.Valid x (flat (Multiset.tab d)) := by
    rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,hinv,hφ⟩
  have hf : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  rw [after, ← Zipper.tab_present] at he
  refine Map.Match.transfer
    (Zipper.matches_glue C.win C.edge f hinv hφ) hm he
    (Zipper.injective_sock C.win C.edge f hf P.stubs_inj) ?_
  change (glue (Zipper.windows C.win f) φ hinv).Panel (terminals _)
  exact glue_subs (W := windows d) (fun i => (C.alt _ _).subs) P.panel
theorem sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  have hb' := (C.bal_after p).mp (hp.symm ▸ hb)
  have hr' : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs, ← C.obs_after p, hp, count_observations]
    exact hr
  have hn : C.before p ≠ 0 := by
    obtain ⟨v⟩ := hne
    have : g v ∈ C.after p := hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp this
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p :=
      (Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩)
    intro h
    rw [h] at this
    simp at this
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid hb' hr' hn
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv
open Classical in
public def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2
theorem valid_after (p : Multiset C.Tag) :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  change C.output.toKnit.Valid x (C.after p) ↔ L.toDeck.toKnit.Valid x (C.before p)
  have hout := C.output.toKnit.valid_obs (x := x) (C.after p)
  have hin := L.toDeck.toKnit.valid_obs (x := x) (C.before p)
  refine hout.trans (Iff.trans ?_ hin.symm)
  exact and_congr (C.bal_after p) (he ▸ Iff.rfl)
public def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows), (C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩
section
variable {c : L.Cfg x} (P : L.Exhibit c)
public abbrev Choices := (i : P.I) → C.J (P.d i)
public abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩
public abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)
theorem before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before, tags, Multiset.map_tab]
  exact P.rows
public def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j), by
    rw [C.valid_after, C.before_tags]
    exact c.valid⟩
theorem back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after, C.before_tags]
private theorem lift_multiset {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X}
    (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : (i : I) → Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq h
  rw [← funext hg]
  exact ⟨fun i => (g i).2, rfl⟩
theorem surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have e : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,hj⟩ := lift_multiset e
  refine ⟨j, ?_⟩; dsimp [expand]; cases u with | mk rows valid => congr 1; exact (congrArg C.after hj).trans (C.after_pack valid.bal)
theorem injective : Injective (C.expand P) := by
  intro j k h
  have he : C.tags P j = C.tags P k := by
    rw [← C.pack_after (C.tags P j), ← C.pack_after (C.tags P k)]
    exact congrArg (fun u => C.pack u.rows) h
  have ht : C.tag P j = C.tag P k :=
    Multiset.tab_ext P.inj (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl) he
  exact funext fun i => eq_of_heq (Sigma.mk.inj (congrFun ht i)).2
public def equiv : C.Choices P ≃ {u // C.back u = c} :=
  Equiv.ofBijective (fun j => ⟨C.expand P j,C.back_expand P j⟩) ⟨
    fun _ _ h => C.injective P (congrArg Subtype.val h),
    fun u => (C.surj P u.1 u.2).imp fun _ h => Subtype.ext h⟩
theorem equiv_apply (j : C.Choices P) : (C.equiv P j).1 = C.expand P j := rfl
end
theorem charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact .inl rfl
  · exact .inr rfl
theorem cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let := Fintype.ofFinite (C.win t).V
  erw [Knit.cost, Zipper.rows, Multiset.map_tab, Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  · rw [if_pos rfl]
  · exact fun _ h => if_neg h
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem size (j : C.Choices P) :
    (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after _).card = _
  rw [after, tags, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl
theorem mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after _) = _
  erw [after, tags, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass, Zipper.rows, Multiset.map_tab]
  rfl
theorem cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after _) = _
  erw [after, tags, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _
theorem weight {l : ℕ} (hs : ∀ d j v, ((C.alt d j).rule v).Small l)
    (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) C.output P.inv _
    (Zipper.tab_present ..)
    (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => hs (P.d v.1) (j v.1) v.2)
end Catalog
end CutDeck
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end

-- === MOD 478: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReset ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
public structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)
theorem Well.card {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  le_trans (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)) (h.records K)
public structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)
public def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K
theorem overhead_mono {e n' Z' d d' : ℕ}
    (hn : n ≤ n') (hZ : Z ≤ Z') (hd : d ≤ d') :
    overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega
section
variable [NeZero b] {U : Kit b D}
public structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)
namespace Reset
variable (p : Reset U rate K w Z n)
public abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))
public def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩)
public abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
public def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))
public abbrev Tile := {e // p.test e}
public abbrev data (r : p.Tile) : Profile b D K Z := r.1.self.1
public def terminal (r : p.Tile) := (p.data r).1
public def name (r : p.Tile) := p.cert.name r.1.self.2.1
public def part (r : p.Tile) := p.sep.key r.1.self.2.2
public abbrev sock (r : p.Tile) := r.1.sock
public def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
variable {V : Type}
theorem realize {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    (f v).1 = G.env (fun u => (f u).1.self) v :=
  (Map.match_env (e := fun u => (f u).1)).mp hm v
theorem pass {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    p.test (G.env (fun u => (f u).1.self) v) :=
  p.realize hm v ▸ (f v).2
theorem sound [Finite V] (hne : Nonempty V)
    {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f))
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).1.self.2.1
  have hc (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) :=
    (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc (Classical.choice hne)
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val (hr.1 ⟨u,hu⟩ ⟨v,hv⟩)⟩ c hc
  refine ⟨⟨?_,hp⟩,hi,
    p.sep.cut G (p.name ∘ f) hi (fun u => (f u).1.self.2.2) (fun u => (p.pass hm u).2),
    hs⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a => p.cert.name a.1.2.1) he))
    (congrArg (fun a : Dart p.Label => a.2) he)
theorem unique_lift [Finite V] {G : Map V} (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t (v : V) := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  have hi := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ hi
  let l (v : V) : p.Label := (a v,c v,s v)
  refine ⟨fun v => ⟨G.env l v,hc v,hcert v⟩,
    ⟨(fun _ => rfl), G.match_env_of l⟩, ?_⟩
  rintro f ⟨ha,hm⟩
  have he : (fun v => (f v).1.self.2.1) = c := uc _ (fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1)
  have he' : (fun v => (f v).1.self.2.2) = s := us _ (fun v => by
    rw [← he]
    exact (p.pass hm v).2)
  have : (fun v => (f v).1.self) = l :=
    funext fun v => Prod.ext (ha v).symm (Prod.ext (congrFun he v) (congrFun he' v))
  exact funext fun v => Subtype.ext ((p.realize hm v).trans (by rw [this]))
variable [Finite D]
public def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    exact ⟨hi,hc⟩
public def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2
theorem full_ext {r s : p.deck.full.R} (hrt : r.1 = s.1)
    (hs : p.proj.forget r = p.proj.forget s) : r = s := by
  obtain ⟨r,a⟩ := r
  obtain ⟨s,b⟩ := s
  change r = s at hrt
  subst s
  exact congrArg _ (Subtype.ext hs)
public def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    change (Multiset.tab f).card ≤ _ at hs
    rw [Multiset.card_tab] at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    refine ⟨(fun v => ⟨t v, f v, ha v⟩), ⟨(fun _ => rfl),
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩, ?_⟩
    rintro g ⟨hf,hg⟩
    have : (fun v => (g v).1) = t := hu _ ⟨
      (fun v => by rw [comp_apply, ← hf]; exact (g v).2.2),
      (p.deck.toDeck.match_full.mp hg).1⟩
    exact funext fun v => p.full_ext (congrFun this v) (hf v)
theorem deck_heat (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem states (r : p.deck.R) :
    Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r + 1)*w) := by
  refine le_trans ?_ (p.well.records _)
  exact Nat.card_le_card_of_injective (fun s => ⟨s.1, (p.proj.heat ⟨r,s⟩).le⟩)
    (fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e)
theorem footprint {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.deck.R + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  let maxLabel :=
    (n+1) * (2 * ((K+1) * (2*Z+1)^Nat.card D)) *
      ((n+n+2)^1000 * (n+2)^e)
  have c : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have lab : Nat.card p.Label ≤ maxLabel := by
    unfold Label Profile maxLabel
    simp only [Nat.card_prod, show Nat.card (Option (Fin b)) = b+1 by simp,
      Nat.card_fin, Nat.card_fun, c,
      show Nat.card Bool = 2 by simp]
    gcongr
    exact p.cert.card.trans (by gcongr)
  change _ ≤ (maxLabel * (maxLabel * 4)^4 + 2)^K
  have r : Nat.card p.deck.R ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at r
  gcongr
  exact r.trans (by gcongr)
theorem ready {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound (hv.nonempty rfl) hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).2)
  vocabulary := (p.footprint hb hsep).trans hc
  states := p.states
  small r := {
    card := (p.states r).trans (by
      have := p.deck_heat r
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega)))
    fst s i := (le_max_left ..).trans_lt (p.max_send s.1 i)
    snd s i := (le_max_right ..).trans_lt (p.max_send s.1 i)
    wt := p.deck.cheap r
  }
  clean r h := {
    card := (p.states r).trans (by
      rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega))
    fst s i := (le_max_left ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    snd s i := (le_max_right ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    wt := p.deck.cheap r
  }
end Reset
end
theorem reset [Finite D] [HasPanelCert] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  have : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  let p : Reset U rate K w Z n := {
    well := h
    cert := cert
    sep := sep
    send := send
    same := hs
    max_send := by
      intro r i
      refine (h₁ r i).trans_le ((Nat.mul_le_mul_right _ h.card).trans ?_)
      rw [show 16 = 2^4 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [two_mul, mul_add]
      have : w ≤ (K+1)*w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    max_clean := by
      intro r hr i
      refine (h₂ r hr.le i).trans_le ((Nat.mul_le_mul_right _ (h.records 0)).trans ?_)
      rw [show 8 = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  }
  exact ⟨p.deck, ⟨p.refines⟩, p.ready hb hsep hc⟩
theorem card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (hm : Nat.card X ≤ m) (hn : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m * n := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _i : X, n := Finset.sum_le_sum fun i _ => hn i
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n hm
namespace Init
variable (S : Slab b)
public def socket (v : S.V) (i : Port) : Socket (Dart S.V) :=
  ((v,i), S.G.flip (v,i))
theorem socket_match : S.G.Match (onPorts (socket S) id) := by
  intro d
  simp [socket, onPorts]
theorem socket_inj : Injective (onPorts (socket S) id) :=
  fun _ _ h => congrArg Prod.fst h
theorem uniform [DecidableEq S.V] {m : Multiset S.V}
    (hm : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have h1 {x : S.V} {i : Port} (y j) (e : socket S y j = socket S x i) :
      y = x ∧ j = i :=
    Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    (fun d => hm.count_eq h1 h1 (socket_match S d))
theorem canonical (r : Fin b) {m : Multiset S.V} (hne : m ≠ 0)
    (hm : Bal (socket S) m) (hr : (m.map S.terminal).count (some r) ≤ 1) :
    m = Multiset.tab id := by
  classical
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  have hup : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    have h := le_trans (Multiset.count_le_card v _) hr
    simpa [Multiset.count_filter, hv] using h
  rw [Multiset.ext]
  intro u
  have : m.count u = 1 := le_antisymm
    (le_trans (uniform S hm u v).le hup)
    (le_trans (Multiset.count_pos.mpr hw) (uniform S hm w u).le)
  rw [this, Multiset.count_tab]
  simp
public abbrev R := (v : S.V) × (S.rule v).state
public def sock (r : R S) (i : Port) :=
  Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)
variable {V : Type}
theorem canonical_of [Finite V] (hne : Nonempty V) (r : Fin b)
    {G : Map V} {f : V → R S}
    (hm : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun r => S.terminal r.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne, ← Multiset.card_eq_zero, Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G, fun d => (Socket.pair_swap.mp (hm d)).1⟩
  · simpa using hr
variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)
public def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne ⟨0,hb⟩ hm hr
    rw [Multiset.map_tab] at h
    have pm : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := (socket_match S).transfer pm h.symm (terminal := S.terminal)
      (socket_inj S) S.panel
    refine ⟨fun _ _ e => hi ?_,hp⟩
    exact congrArg (fun p : Socket (Dart S.V × ℕ) => (p.1.1,p.2.1)) e
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2
theorem rows_map {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  exact canonical_of S (hv.nonempty rfl) ⟨0,hb⟩ hm hv.roots.le
public abbrev Assignment := (v : S.V) → (S.rule v).state
public abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
public def Good (x : Fin b → Bool) (a : Assignment S) : Prop :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i
theorem good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨hm,hx⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,hm d⟩⟩,
      ?_, Knit.exposes_tab.mpr hx⟩
    exact Knit.roots_eq_of_panel (G := S.G) S.panel
  · intro hv
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    have pm : G.Match (onPorts (socket S) id) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain rfl := pm.unique (socket_match S) (socket_inj S)
    exact ⟨fun d => (Socket.pair_swap.mp (hm d)).2, Knit.exposes_tab.mp hv.exposes⟩
private theorem tile_exists {m : Multiset (R S)}
    (he : m.map Sigma.fst = Multiset.tab id) :
    ∃ a, Multiset.tab (tile S a) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq he
  have h (v : S.V) : ∃ s, (⟨v,s⟩ : R S) = g v :=
    (show ∀ (r : R S), r.1 = v → ∃ s, (⟨v,s⟩ : R S) = r from
      by rintro ⟨_,s⟩ rfl; exact ⟨s,rfl⟩) _ (hg v)
  choose a ha using h
  exact ⟨a,congrArg _ (funext ha)⟩
theorem value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite (Assignment S)
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S,
      if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun a _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good S x) _ (by simp)]
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x :=
    ⟨_, (good_iff S hb hs ..).mp a.2⟩
  have hf : Bijective f := by
    constructor
    · intro a c h
      have he : tile S a = tile S c :=
        Multiset.tab_ext injective_id (p := Sigma.fst)
          (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows h)
      exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun he v)).2)
    · intro c
      obtain ⟨a,ha⟩ := tile_exists S (rows_map S hb hs c)
      exact ⟨⟨a,(good_iff S hb hs ..).mpr (ha.symm ▸ c.valid)⟩, by dsimp [f]; cases c; congr 1⟩
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun a => ?_
  change _ = (kit S hb hs).weight (Multiset.tab _)
  erw [Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
theorem size {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map S hb hs, Multiset.card_tab]
  exact hs.size
theorem mass {x : Fin b → Bool} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  refine le_trans ?_ (size S hb hs c)
  simp [Knit.mass, kit]
theorem well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card (kit S hb hs).R :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * 2^u := card_semidirect hs.size (fun v => (hs.small v).card)
      _ ≤ 2^w := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
theorem cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost, kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, zero_add, ih]
public def gate : CostGate Unit := ⟨fun _ => 1, fun _ => 0, ()⟩
end Init
variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
public def volume {L : ∀ i, Knit (b i) D} (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) : ℕ :=
  ∑ i, (L i).mass q (c i).rows
public def bill {L : ∀ i, Knit (b i) D} (c : ∀ i, (L i).Cfg (x i)) : D → ℤ :=
  ∑ i, (L i).cost (c i).rows
theorem size_le_volume {L : ∀ i, Knit (b i) D} {q : ℕ} (hq : 0 < q)
    (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c :=
  Finset.sum_le_sum fun _ _ => Knit.card_le_mass _ hq _
section
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
theorem volume_proj (q : ℕ) (u : ∀ i, (U i).Cfg (x i)) :
    volume q (fun i => (p i).cfg (u i)) = volume q u := by simp [volume]
theorem bill_proj (u : ∀ i, (U i).Cfg (x i)) :
    bill (fun i => (p i).cfg (u i)) = bill u := by simp [bill]
end
public def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}
theorem Budgeted.of_proj {U L : ∀ i, Kit (b i) D}
    (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) :
    Budgeted U G x j q N P := by
  intro u
  rw [← volume_proj p, ← bill_proj p]
  exact h _
theorem Budgeted.on_deck {L : ∀ i, Deck (b i) D}
    (h : Budgeted (fun i => (L i).full) G x j q N P) (c : ∀ i, (L i).Cfg (x i))
    (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) :
    volume q c ≤ N := by
  rw [Finset.prod_ne_zero_iff] at hw
  choose u hu using fun i => (L i).lift_weight (hw i (Finset.mem_univ _))
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact (h u hc).1
theorem card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ b i from hb i)
namespace Init
variable {u : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)
theorem bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      (2:ℝ)^j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  classical
  have ha : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue, cost, Finset.sum_const_zero, ha, ↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  simp [CostGate.exponent]
theorem budgeted (h : (∑ i, b i) * n ≤ N) (hP : ∀ e, P e) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  intro c _
  refine ⟨le_trans ?_ h,hP _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))
end Init
theorem Ready.count {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n)
    (hq : 0 < q) (hK : 0 < K) (hw : 0 < w) (hN : (∑ i, b i) ≤ N)
    (A : Finset (∀ i, (L i).Cfg (x i))) (hA : ∀ c ∈ A, volume q c ≤ N) :
    A.card ≤ 2^(2*w*N) := by
  have hc (i) : Nat.card (L i).R ≤ 2^w - 2 := by
    exact Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  have count := card_soups hc
    (f := fun c : A => fun i => (c.1 i).rows)
    (fun c₁ c₂ e => Subtype.ext (funext fun i => by have hi := congrFun e i; dsimp at hi; cases h1 : c₁.1 i; cases h2 : c₂.1 i; simp_all))
    (fun c => (size_le_volume hq c.1).trans (hA _ c.2))
  have hI := (card_le_terms fun i => (L i).pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _), ← pow_mul] at count
  refine count.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_comm 2 w, mul_assoc, two_mul]
  gcongr
theorem Well.tiny_trim {b : ℕ} {U : Kit b D} (h : Well U K w Z n)
    {width height : ℕ} (hr : (K+1)*w + 3 ≤ width) (hz : Z ≤ 2^height) :
    Tiny U.trim width height where
  records := h.card.trans (Nat.pow_le_pow_right (by decide) (by omega))
  finiteKey := inferInstance
  alphabet := by
    calc
      _ ≤ Nat.card U.R * 8 := U.card_trim_key
      _ ≤ 2^((K+1)*w + 3) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h.card
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  charge r d := (h.charge r d).trans (by exact_mod_cast hz)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end

-- === MOD 479: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {I : Type} [Fintype I]
open Finset
omit [Fintype I] in
theorem prod_two_zpow (s : Finset I) (e : I → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
theorem err_eq_zpow (n : ℕ) : err n = 2 ^ (-(n : ℤ)) := by
  rw [err, zpow_neg, zpow_natCast]
omit [Fintype I] in
theorem abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e i) {m : ℤ} (hm : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2 ^ m := by
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  rw [← prod_two_zpow]
  apply le_trans (map_prod absHom f _).le
  exact prod_le_prod (fun i _ => abs_nonneg _) h
omit [Fintype I] in
theorem abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e) {b : ℕ} (hc : s.card ≤ 2^b)
    {m : ℤ} (hm : b + e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2 ^ m := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℝ)^e := sum_le_sum h
    _ ≤ 2 ^ ((b:ℤ)+e) := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm
private theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) (hc : a+b ≤ c) :
    |x*y| ≤ 2 ^ c := by
  rw [abs_mul]
  apply le_trans (mul_le_mul hx hy (abs_nonneg _) (zpow_nonneg (by norm_num) _))
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) hc
private theorem abs_sub_le_two {x y : ℝ} {a b : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ a) (hab : a+1 ≤ b) :
    |x-y| ≤ 2 ^ b := by
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add hx hy)
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_two]
private theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ 2 ^ a :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le
private theorem abs_sum_product_tail [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]
    (omitSet : Finset I → Prop) [DecidablePred omitSet]
    (a fee : ℤ)
    (hlo : ∀ i, |∑ j with low i j, f i j| ≤ 2 ^ (a - fee))
    (hrest : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2 ^ a)
    (b : ℤ)
    (hcost : ∀ S, omitSet S → Fintype.card I * (a+1) - S.card * fee ≤ b) :
    |∑ j : ∀ i, J i with omitSet {i | low i (j i)}, ∏ i, f i (j i)| ≤ 2 ^ b := by
  let L (j : ∀ i, J i) : Finset I := {i | low i (j i)}
  rw [← sum_fiberwise_of_maps_to (t := univ.filter omitSet) (g := L)
    (by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)]
  apply abs_sum_le_two_zpow (e := b - Fintype.card I) (b := Fintype.card I)
  · intro S hS
    have hs := (mem_filter.mp hS).2
    rw [show (univ.filter (fun j => omitSet (L j))).filter (L · = S) =
        univ.filter (L · = S) by ext j; simp; intro h; rwa [h]]
    have expand :
        (∏ i, ∑ j with (low i j ↔ i ∈ S), f i j) =
          ∑ j with L j = S, ∏ i, f i (j i) := by
      simp only [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]
      apply sum_congr rfl
      intro j _
      simp [Finset.ext_iff, L]
    rw [← expand]
    apply abs_prod_le_two_zpow (e := fun i => a - if i ∈ S then fee else 0)
    · intro i _
      by_cases hi : i ∈ S
      · simpa [hi] using hlo i
      · simpa [hi] using hrest i
    · rw [sum_sub_distrib, ← sum_filter]
      simpa using show (Fintype.card I : ℤ)*a - S.card*fee ≤ b - Fintype.card I by
        linarith [hcost S hs]
  · simpa using card_le_card (filter_subset omitSet univ)
  · omega
public def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0
public instance (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem Clip.lower {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N) :
    -2*(L : ℤ)*w*N ≤ d + ∑ i, e i := by
  have s := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc)
    (show 0 ≤ (L : ℤ)*w by positivity)
  linarith [h.1]
theorem Clip.high_bound {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N)
    (hL : 0 < L) (hw : 0 < w) :
    B * #{i | 2*(B : ℤ)*L*w ≤ e i} ≤ N := by
  let bit := 2*(B : ℤ)*L*w
  have p : 0 ≤ (L : ℤ)*w := by positivity
  have s : ∑ i, (if bit ≤ e i then bit else 0) ≤ ∑ i, (e i + (L : ℤ)*w) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [he i]
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc) p
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L : ℤ)*w by positivity)
  unfold bit at s
  linarith [h.1, h.2.2]
theorem Near.omit_pos {d : ℤ} (hd : 0 < d) (v : ℤ) :
    Near 0 (2 ^ d * v) 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  refine ⟨2 ^ n * v, ?_⟩
  rw [hn, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [abs_nonpos_iff]
  ring
omit [Fintype I] in
theorem Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have zero : (0 : ℝ) = ∑ _i ∈ s, 0 := by simp
  nth_rw 1 [zero]
  apply Near.sum
  intro i _
  split
  · exact Near.refl _
  · exact Near.omit_pos (by omega) _
private theorem factor_bounds (B C L w : ℕ)
    (hB : 0 < B) (hL : 8*B*(C+2) ≤ L)
    (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2 ^ (C*w))
    (hv : ∀ j, |v j| ≤ 2 ^ (C*w))
    (hc : Fintype.card I ≤ 2 ^ (C*w))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (((C:ℤ)*w + 1) - 2*B*(C+2)*w) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ ((C:ℤ)*w + 1) := by
  have hL' : 8*(B:ℤ)*(C+2)*w ≤ L*w := by
    exact_mod_cast Nat.mul_le_mul_right w hL
  have hB' : (C:ℤ)*w ≤ B*(C+2)*w := by
    rw [← one_mul (C:ℤ)]
    gcongr <;> omega
  have low :
      |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (-(2*(B:ℤ)*(C+2)*w)) := by
    apply abs_sum_le_two_zpow (e := -(3*(B:ℤ)*(C+2)*w)) (b := C*w)
    · intro j hj
      apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w:ℕ):ℤ))
      · rw [zpow_natCast]
        exact_mod_cast hv j
      · push_cast
        linarith [(mem_filter.mp hj).2]
    · exact (card_filter_le ..).trans (by simpa using hc)
    · push_cast
      linarith
  constructor
  · apply le_trans low (zpow_le_zpow_right₀ (by norm_num) _)
    linarith [show 0 ≤ (C:ℤ)*w by positivity]
  · rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*w)] at he
    rw [← sub_eq_of_eq_add' he]
    apply abs_sub_le_two (a := (C:ℤ)*w)
    · rwa [← Int.natCast_mul, zpow_natCast]
    · exact low.trans (zpow_le_zpow_right₀ (by norm_num)
        ((neg_nonpos.mpr (by positivity)).trans (by positivity)))
    · exact le_rfl
theorem clip_prod [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (B C L w N : ℕ) (d : ℤ)
    (e v : (i : I) → J i → ℤ) (x : I → ℝ)
    (hB : 0 < B) (hw : 0 < w) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0)
    (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w))
    (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*w*N))
      (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Clip B L w N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  have hI' : (Fintype.card I : ℤ) ≤ N := by exact_mod_cast hI
  by_cases deep : -(L:ℤ)*w*N ≤ d
  swap
  · simp only [Clip, deep, false_and, filter_false, sum_empty]
    apply Near.of_abs
    rw [sub_zero, err_eq_zpow]
    apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w*N:ℕ):ℤ))
    · apply abs_prod_le_two_zpow (e := fun _ => ((C*w:ℕ):ℤ))
      · simpa only [zpow_natCast, mem_univ, forall_const] using hx
      · rw [sum_const, nsmul_eq_mul, card_univ]
        push_cast
        linarith [mul_le_mul_of_nonneg_right hI' (show 0 ≤ (C:ℤ)*w by positivity)]
    · have h2 : 2*C ≤ L :=
        le_trans (Nat.mul_le_mul (by omega) (show C ≤ C+2 by omega)) hL
      have : 2*(C:ℤ)*w*N ≤ L*w*N := by
        exact_mod_cast Nat.mul_le_mul_right N (Nat.mul_le_mul_right w h2)
      push_cast
      linarith
  let good (j : ∀ i, J i) := B * #{i | 2*e i (j i) ≤ -(L : ℤ)*w} ≤ N
  let clipped (j : ∀ i, J i) : ℝ :=
    2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)
  have mid : Near (err (C*w*N)) (2 ^ d * ∏ i, x i) (∑ j with good j, clipped j) := by
    have identity : 2 ^ d * ∏ i, x i = ∑ j, clipped j := by
      simp only [he, Fintype.prod_sum, mul_sum, clipped, prod_mul_distrib,
        prod_two_zpow, Int.cast_prod, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    apply Near.of_abs
    rw [identity, ← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, err_eq_zpow]
    let f (i : I) (j : J i) : ℝ := 2 ^ e i j * (v i j : ℝ)
    have ce (j : ∀ i, J i) : clipped j = 2 ^ d * ∏ i, f i (j i) := by
      simp only [clipped, f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    simp_rw [ce, ← mul_sum]
    apply abs_mul_le_two (abs_two_zpow_le _) _ (add_le_of_nonpos_left hd)
    have factors (i : I) :=
      factor_bounds B C L w hB hL _ _ _ (hx i) (hv i) (hJ i) (he i)
    apply abs_sum_product_tail f (fun i j => 2*e i j ≤ -(L:ℤ)*w) (fun S => ¬B*S.card ≤ N)
      _ _ (fun i => (factors i).1) (fun i => (factors i).2)
    intro S hS
    have c := mul_le_mul_of_nonneg_right hI' (show 0 ≤ ((C:ℤ)*w+1+1) by positivity)
    have s : (N:ℤ) ≤ B*S.card := by exact_mod_cast (not_le.mp hS).le
    push_cast
    linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ ((C:ℤ)+2)*w by positivity),
      mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ w by omega) (show 0 ≤ (N:ℤ) by positivity)]
  have z := Near.omit_pos_sum (univ.filter good)
    (fun j => d + ∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at z
  simpa only [Clip, deep, true_and, add_zero] using mid.trans z
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 480: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarExpand ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open CutDeck
public structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K
public def patchBits (w : ℕ) := 2*w
namespace Params
variable (p : Params)
public def rate := 12*p.a
public def q := 4*p.a*(p.K+1)
public def damage := 48*p.a*p.K * p.q^p.K
public def B := 2*p.damage
public def F := 1000*(p.K+1)
public def C := p.F*(12*p.K) + 2*p.F + 4
public def L := max (8*p.B*(p.C+2)) (2*p.M+1)
public def H := 2*p.B*p.L
public def bits (w : ℕ) := p.F * patchBits w
theorem qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) (Nat.succ_pos _)
theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))
theorem rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos
theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)
theorem lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML
theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)
public def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0
public def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0
theorem low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> simp
end Params
variable {D : Type}
public structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0
theorem GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (ha : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ
public inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq
public instance : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩
public abbrev Extended (D : Type) := D ⊕ Field4
theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Field4),
    show Fintype.card Field4 = 4 from by decide]
public def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e
theorem four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hn : |n| ≤ A) (hl : |l| ≤ A) (he : |e| ≤ A) :
    ∀ d, |four old v n l e d| ≤ A := by
  rintro (d|f)
  · exact h d
  · cases f <;> assumption
namespace Params
variable (p : Params)
public def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent
public def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)
public def depth (w N : ℕ) := 2*p.L * patchBits w * N
theorem gate_ok {w N S : ℕ} {G : CostGate D}
    (h : GateOK G S) (hw : 0 < w) (hd : p.depth w N ≤ S) :
    GateOK (p.gate w N G) S := by
  have hL : p.L * patchBits w * N ≤ S :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) hd
  have hN : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) (by simp),
    four_bound h.limit (by simpa) ?_ (by simpa) (by simp), rfl, rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hL
section
variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)
theorem exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]
theorem sum_low : ∑ i, p.low w (e i) =
    Finset.card {i | 2*e i ≤ -(p.L:ℤ) * patchBits w} := by simp [low]
theorem sum_high : ∑ i, p.high w (e i) =
    Finset.card {i | 2*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by simp [high]
private theorem forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔
      (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun d => h _,h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨h,_,_,_,_⟩ (d|f)
  · exact h d
  · cases f <;> assumption
theorem accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
    G.Accept j (∑ i, old i) ∧ (∑ i, m i) ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept, forall_fields]
  simp only [Finset.sum_apply, gate, tariff, four, zero_mul, add_zero, one_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  apply and_congr Iff.rfl
  omega
end
variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}
public def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)
public structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e
theorem wide (h : Ready U w Z n) (r : U.R) :
    (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))
private def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0
private theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : p.q * (cooled p d).mass p.q ≤ d.mass p.q + p.q * p.K := by
    change p.q * (Multiset.tab fun v => p.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (p.q ^ g v + p.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [q, mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : p.q ≤ d.mass p.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => p.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega
private theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    omega
  shrink := (cooled_shrink p d hf).trans (by unfold allowance; omega)
section
variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))
private def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e
private theorem mild {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ) * patchBits w := by
  have he := h
  simp [low, high] at he
  constructor
  · have hL : 2*(p.M:ℤ) * patchBits w ≤ (p.L:ℤ)*patchBits w := by
      exact_mod_cast Nat.mul_le_mul_right (patchBits w) p.ML.le
    linarith
  · unfold H
    push_cast
    omega
private theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤
      2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      have : 4*p.a*(3*d.k) = p.rate*d.k := by unfold rate; ring
      omega
    · rename_i he
      have : t.n ≤ 12*p.K := by
        have := t.size
        have := d.k_le
        have := d.small
        omega
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      exact le_of_eq (by unfold damage; ring)
end
public def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)
private theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change _ = ∑ _i : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
    simp
  push_neg at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (by have := hf.2 v; omega)
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc,
    fun i => fresh_bounds p d hd (t i) (ht i), he⟩
public structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e
theorem catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using alternatives p h patch
  exact ⟨⟨c,a, fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩,
    h,hc,ha,he,fun _ _ => rfl⟩
public def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w
namespace Correct
variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h
theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size :=
      Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)
theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)
omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let e : {r // L.full.heat r ≤ t} ≃
      ((r : {r // L.heat r ≤ t}) × (L.rule r.1).state) := {
    toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)
theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; ring_nf; omega)
theorem desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, p.q^p.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right p.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small
theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small
theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    constructor
    · refine le_trans ?_ (h.alt d i).lower
      rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
        (p.LH.trans (Nat.le_add_right _ p.M))).trans (show (p.H+p.M)*patchBits w ≤ Z by omega)
    · refine (h.alt d i).upper.trans ?_
      exact_mod_cast (show (p.H+p.M)*patchBits w ≤ Z by omega)
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  refine four_bound (fun f => (h.desc_cost d f).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have := h.desc_mass d
    omega
  · rw [abs_neg]
    exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]
    have : (p.B:ℤ) * p.low w (A.alt d i).e ≤ p.B := by
      exact_mod_cast Nat.mul_le_mul_left p.B (p.low_le_one w (A.alt d i).e) |>.trans
        (Nat.mul_one _).le
    omega
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans (by omega)))
theorem well [HasOpenLift] (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw
omit h in
private theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left p.F hc).trans (by unfold C; omega))
theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (by omega)) y
theorem factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y
theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))
end Correct
variable {I : Type} [Fintype I]
    {N S : ℕ} {G : CostGate D} {j : ℤ}
theorem joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N)
    (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(2 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, (x y i : ℝ) = ∑ z, (2:ℝ) ^ e i z * v y i z) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j
        (∑ i, p.tariff w G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  classical
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits w * N)
    (k := 2 * p.bits w * N) ?_ (by simpa using hy) ?_
  · intro y _
    have h := clip_prod p.B p.C p.L (patchBits w) N _ e (v y)
      (fun i => (x y i : ℝ)) p.bpos (Nat.mul_pos (by decide) hw) (le_max_left ..)
      (hg.nonpos ha) hc hj (fun i => by exact_mod_cast hx y i) (hv y) (hex y)
    rw [Finset.sum_filter] at h
    simp only [CostGate.coeff, accept_sum, exponent_sum,
      ha, hm, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Int.cast_prod]
    exact h
  · unfold C bits
    ring_nf
    omega
theorem joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N)
    (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N)
    (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (hclip : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ) * patchBits w ≤ e i)
    (hlocal : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  constructor
  · have lo := hclip.2.1
    have hi := hclip.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
    rw [← sum_low, B, mul_assoc] at lo
    rw [← sum_high] at hi
    change (2*p.damage) * (∑ i, p.high w (e i)) ≤ N at hi
    rw [mul_assoc] at hi
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [mul_add p.damage, mul_assoc] at h
    omega
  · have h := hclip.lower he hc
    unfold depth
    push_cast
    simpa only [neg_mul] using h
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end

-- === MOD 481: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
namespace Step
open Classical CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}
public abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}
variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))
public abbrev Parts := (i : I) × (P i).I
public abbrev desc (s : Parts P) := (P s.1).d s.2
public abbrev J (s : Parts P) := (A s.1).J (desc P s)
public abbrev Choices := ∀ s, J A P s
public abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t
public def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))
public abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)
public abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)
theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q
theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms
theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost
theorem arity [SparseGenus] : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)
theorem data_count [SparseGenus] (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(2 * p.bits w * N) := by
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (P i).data_card (p.bits w))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have h := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans hv)
  rwa [Fintype.sum_sigma] at h
theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h
theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)
theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]
theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]
theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]
include P in
theorem fiber [SparseGenus] (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw hg (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)
theorem bound_next [SparseGenus] (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨-,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans hv) (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) hclip
    (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)
variable [HasOpenLift]
theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩
variable [SparseGenus]
theorem bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hw ht z ha
theorem budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩
omit h [HasOpenLift] [SparseGenus] in
private theorem sum_near {X : Type} [Fintype X] {f g : X → ℝ}
    {n m k : ℕ} (B : Finset X) (hf : ∀ x, x ∉ B → f x = 0)
    (hg : ∀ x, x ∉ B → g x = 0)
    (hb : ∀ x ∈ B, Near (err n) (f x) (g x))
    (hc : B.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ x, f x) (∑ x, g x) := by
  rw [← Finset.sum_subset (B.subset_univ) (fun x _ => hf x),
    ← Finset.sum_subset (B.subset_univ) (fun x _ => hg x)]
  exact Near.sum_budget hb hc hm
theorem near {P : ℤ → Prop}
    (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err (2*N))
      (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  refine sum_near (n := 4 * patchBits w * N) (k := 2*w*N) B ?_ ?_ ?_ ?_ ?_
  · intro c hc
    unfold CostGate.coeff
    split
    · rename_i ha
      have hz : ∏ i, (L i).weight (c i) = 0 := by
        by_contra hz
        exact hc ((hB c).mpr ⟨ha,hb.on_deck c ha hz⟩)
      rw [hz, Int.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro c hc
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    · rename_i ha
      exact False.elim (hc ((hB c).mpr (descend h u ha)))
    · rw [zero_mul]
  · intro c hc
    obtain ⟨ha,hv⟩ := (hB c).mp hc
    exact fiber (fun i => Classical.choice (exhibit (c i))) h hw hg ha hv
  · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
      (fun c hc => ((hB c).mp hc).2)
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)
end Step
namespace Params
variable (p : Params)
public def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m
public def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)
public def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)
public def dim (r : ℕ) := 1 + 4*r
public def terminals (z : ℕ) (s : Scale) := s.N * s.B z
public def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)
public structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (w : ℕ) : s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)
variable (m z t : ℕ) (s : Scale)
theorem width_mono : Monotone (width t s) := by
  intro x y h
  unfold width
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
theorem start_width (r) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)
theorem area_mono : Monotone (area m s) := by
  intro x y h
  unfold area
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)
theorem cap_mono : Monotone (p.cap t s) := by
  intro x y h
  unfold cap
  gcongr
  omega
theorem dim_mono : Monotone dim := by intro x y h; unfold dim; omega
theorem quota_anti : Antitone (p.quota z s) := by
  intro x y h
  unfold quota
  gcongr
  exact p.apos
theorem quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos)
    (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
theorem quota_step {r} (hr : r < s.T) :
    p.quota z s r = p.a * p.quota z s (r+1) := by
  rw [quota, quota, show s.T-r = s.T-(r+1)+1 by omega, pow_succ', mul_assoc]
theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by
  simp [quota, terminals]
namespace Plan
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))
theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)
theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))
theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)
theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr
theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))
theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)
end Plan
variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))
public structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)
public instance {r : ℕ} (St : p.Stage m z t s S r) : Finite St.D := St.finite
namespace Plan
variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)
theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch _ (start_width _ _ _)) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [if_neg (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)
theorem finish (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z t S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim π.final_width π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [if_neg s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩
theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep (area m s r)
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)
end Plan
open Filter
public abbrev large : Filter Scale := comap Scale.T atTop
theorem large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ he => he.symm ▸ h)
theorem large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 := by
  filter_upwards [large_T i] with s h
  rw [s.B_one]
  exact h.trans Nat.lt_two_pow_self.le
public def Cost (d : ℕ) (x : Scale → ℕ) : Prop :=
  ∀ᶠ s in large, x s ≤ 2^(s.T^d)
namespace Cost
variable {d e : ℕ} {x y : Scale → ℕ}
theorem const (x : ℕ) : Cost 1 (fun _ => x) := by
  simpa [Cost, Scale.B_one] using large_B x
theorem B (i : ℕ) : Cost 2 (fun s => s.B i) := by
  filter_upwards [large_T i] with s h
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
private theorem budget (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => max (x s + y s) (x s * y s)) := by
  filter_upwards [hx,hy,large_T 2] with s h₁ h₂ hs
  let m := s.T^(d+e)
  have hm : 2 ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ m from Nat.pow_pos s.T_pos)
  have hx' : x s ≤ 2^m := h₁.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  have hy' : y s ≤ 2^m := h₂.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  calc
    _ ≤ 2^m * 2^m := by
      refine max_le ?_ (Nat.mul_le_mul hx' hy')
      refine (Nat.add_le_add hx' hy').trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hm
    _ ≤ _ := by
      rw [← pow_add, ← mul_two, pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
theorem add (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s + y s) :=
  (budget hx hy).mono fun _ h => (le_max_left ..).trans h
theorem mul (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s * y s) :=
  (budget hx hy).mono fun _ h => (le_max_right ..).trans h
theorem pow_aux (hx : Cost d x) (hy : ∀ᶠ s in large, y s ≤ s.T^e) :
    Cost (d+e) (fun s => x s ^ y s) := by
  filter_upwards [hx,hy] with s h₁ h₂
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h₂)
theorem pow (hx : Cost d x) (n : ℕ) : Cost (d+1) (fun s => x s ^ n) :=
  hx.pow_aux (by simpa using large_T n)
theorem powT (hx : Cost d x) : Cost (d+1) (fun s => x s ^ s.T) :=
  hx.pow_aux (by simp)
theorem below (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      ((show 10^3 ≤ horizon by
        unfold horizon
        exact le_trans (Nat.pow_le_pow_right (by decide) (by decide : 3 ≤ 200))
          (Nat.le_self_pow (by decide) _)).trans s.far_large)))
    s.T_small
theorem close (hx : Cost d x) (h : d ≤ 1000) :
    ∀ᶠ s in large, x s ≤ 2^(s.B 1) :=
  hx.mono fun s h' => h'.trans (Nat.pow_le_pow_right (by decide) (below s h).le)
end Cost
theorem dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s h
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ h)
theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl
theorem width_slack (C Z : ℕ) :
    ∀ᶠ s in large, Z + C * width t s s.T ≤ s.B (t+14) := by
  filter_upwards [large_B (Z+C)] with s h
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _
theorem initial_slack :
    ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m] with s h
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _
theorem area_cost : Cost 5 (fun s => area m s s.T) :=
  (Cost.const 12).powT.mul (Cost.B m)
theorem cap_cost : Cost 5 (fun s => p.cap t s s.T) :=
  (Cost.const (p.K+2)).powT.mul (Cost.B (t+50))
theorem label_slack (e : ℕ) :
    ∀ᶠ s in large,
      overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have area := area_cost m
  have cap := cap_cost p t
  have one := Cost.const 1
  have two := Cost.const 2
  have profile :=
    (area.add one).mul (two.mul
      ((Cost.const (p.K+1)).mul (((two.mul cap).add one).pow_aux dim_bound)))
  have cert :=
    (((area.add area).add two).pow 1000).mul ((area.add two).pow e)
  have label := profile.mul cert
  exact (((label.mul ((label.mul (Cost.const 4)).pow 4)).add two).pow p.K).close (by decide)
theorem depth_slack :
    ∀ᶠ s in large,
      p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Cost.const (2*p.L)).mul ((Cost.const 2).mul (Cost.B (t+13)))
  have y := (Cost.const p.a).powT.mul ((Cost.B z).mul (Cost.B 1))
  filter_upwards [(x.mul y).close (by decide)] with s h
  have h' : 2^(s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
  exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans h'))
theorem plan (e : ℕ) (ha : p.a = 2^(m+1))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∃ T, ∀ s : Scale, T ≤ s.T → p.Plan m z t s e := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp patch
  suffices h : ∀ᶠ s in large, p.Plan m z t s e by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨T, fun s hs => hT s.T hs s rfl⟩
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, large_B w, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hw' hdim hwidth hcap
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · intro u hu
    exact hw _ (((hw'.trans hb).trans hu).trans (by unfold patchBits; omega))
  · rw [add_comm]
    exact hwidth.trans (s.B_mono (by omega))
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := by
  intro patch m z t _
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme (12 * 2^(m+1))
  obtain ⟨M, -, exp⟩ := patch K
  let p : Grammar.Params := ⟨2^(m+1), K, M, Nat.pow_pos (by decide), hK⟩
  obtain ⟨T,hT⟩ := p.plan m z t e rfl (exp p.L p.H p.ML (p.ML.trans_le p.LH))
  exact ⟨T, fun s hs _ _ _ => (hT s hs).compress sep⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 482: OAI.NumberTheory.Transcendence.Shared.Batcher ===
section
namespace OAI.NumberTheory.Transcendence.Batcher
section Network
public abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α
private theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]
public def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩
public def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩
public def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩
@[simp]  theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]
@[simp]  theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]
@[simp]  theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]
variable {α : Type*} [LinearOrder α]
public def lower (up : Bool) (x y : α) : α := if up then min x y else max x y
public def upper (up : Bool) (x y : α) : α := if up then max x y else min x y
public def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))
public def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))
section Map
variable {β : Type*} [LinearOrder β]
omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl
end Map
end Network
section Perm
variable {α : Type*}
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]
private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]
variable [LinearOrder α]
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)
end Perm
section Pulse
public def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)
private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [if_pos (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega
end Pulse
section Correct
private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]
private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i
public def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)
private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl
private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl
private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl
private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega
private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]
private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))
theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)
end Correct
section Routing
public def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j
@[simp]  theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)
theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner] at h
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)
private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]
end Routing
section Layers
variable {α : Type*}
public def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)
private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl
private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]
@[simp]  theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]
@[simp]  theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega
variable [LinearOrder α]
public def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)
public def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)
private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [if_pos (by have := Nat.two_pow_pos k; omega)]
private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    if_neg (by omega)]
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega
public def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)
@[simp]  theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]
public def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]
end Layers
theorem phaseDirection_eq (a i : ℕ) : phaseDirection a i = !(i.testBit a) := by
  simp [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]
theorem lt_partner_iff (j i : ℕ) : i < partner j i ↔ i.testBit j = false := by
  have h : (partner j i).testBit j = !(i.testBit j) := by
    simp [partner]
  have h' (k : ℕ) (hk : j < k) : i.testBit k = (partner j i).testBit k := by
    simp [partner, hk.ne]
  constructor
  · intro hi
    by_contra! hj
    simp at hj
    exact hi.asymm (Nat.lt_of_testBit j (by simp [h, hj]) hj (fun k hk => (h' k hk).symm))
  · intro hj
    exact Nat.lt_of_testBit j hj (by simp [h, hj]) h'
variable {α : Type*} [LinearOrder α]
theorem comparatorLayer_eq (j a : ℕ) (x : ℕ → α) (i : ℕ) :
    comparatorLayer j (phaseDirection a) x i =
      if i.testBit j = i.testBit a then min (x i) (x (partner j i))
      else max (x i) (x (partner j i)) := by
  unfold comparatorLayer
  simp only [phaseDirection_eq, lt_partner_iff, lower, upper]
  cases i.testBit j <;> cases i.testBit a <;> simp [min_comm, max_comm]
public structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ
variable {b : ℕ}
public def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩
public def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)
public def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b
public def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i
theorem advance_firstBlock (l : Layer b) (x : ℕ → α) :
    advance (firstBlock b x) l =
      firstBlock b (comparatorLayer l.j (phaseDirection l.a) x) := by
  funext i
  simp [advance, firstBlock, Layer.minSel, comparatorLayer_eq, xorBit]
public def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)
@[simp]  theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]
theorem strides_fold (a k : ℕ) (h : k ≤ b) (x : ℕ → α) :
    (strides b a k h).foldl advance (firstBlock b x) =
      firstBlock b (runStrides k (phaseDirection a) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [strides, List.foldl_cons, advance_firstBlock, ih]
    rfl
public def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h
theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
theorem phases_fold (a : ℕ) (h : a ≤ b) (x : ℕ → α) :
    (phases b a h).foldl advance (firstBlock b x) = firstBlock b (runPhases a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.foldl_append, ih, strides_fold]
    rfl
public def layers (b : ℕ) : List (Layer b) := phases b b le_rfl
theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _
theorem layers_fold (x : Wires b α) :
    (layers b).foldl advance x = sort b true x := by
  let y (i : ℕ) := if h : i < 2 ^ b then x ⟨i,h⟩ else x 0
  have hx : x = firstBlock b y := by funext i; simp [firstBlock,y,i.isLt]
  rw [hx, layers, phases_fold]
  have hb (z : ℕ → α) : block b 0 z = firstBlock b z := by
    funext i; simp [block,firstBlock]
  simpa [hb] using block_runPhases b 0 y
public def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x
@[simp]  theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]
@[simp]  theorem logbook_last (x : Wires b α) :
    logbook x (Fin.last _) = sort b true x := by simp [logbook, layers_fold]
theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl
theorem eq_logbook_iff (x : Wires b α) (w : Fin ((layers b).length + 1) → Wires b α) :
    w = logbook x ↔ w 0 = x ∧
      ∀ i : Fin (layers b).length, w i.succ = advance (w i.castSucc) ((layers b).get i) := by
  constructor
  · rintro rfl
    exact ⟨logbook_first x, logbook_succ x⟩
  · rintro ⟨h₀,h⟩
    funext j
    induction j using Fin.induction with
    | zero => simp [h₀]
    | succ i ih => rw [h,logbook_succ,ih]
end OAI.NumberTheory.Transcendence.Batcher
end

-- === MOD 483: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ
theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h
theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h
theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))
namespace Bit
theorem gate [Finite I] {a : I → σ → Bool}
    (h : ∀ i, Bit w S k (a i)) (hw : Nat.card I ≤ max 4 w) (f : (I → Bool) → Bool) :
    Bit w S (Nat.card I * k + 1) (fun s => f (a · s)) := by
  let e := Finite.equivFin I
  simpa using (Makes.range h).gateFin hw (fun i => a (e.symm i))
    (fun i => ⟨_, rfl⟩) (fun u => f fun i => u (e i))
variable {a b c : σ → Bool}
theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))
theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))
theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))
theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _
theorem and (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s && b s) := h.map₂ g _
theorem or (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s || b s) := h.map₂ g _
theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)
end Bit
namespace Test
variable {P Q : σ → Prop}
theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)
theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)
theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _
theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)
theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)
theorem imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s → Q s) := h.map₂ g (· → ·)
theorem iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ↔ Q s) := h.map₂ g (· ↔ ·)
theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem bex (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∃ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const False : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).or (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)
theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∃ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)
end Test
public def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S
theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq
theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl
theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl
theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..
theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩
theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩
theorem Test.pull {P : σ → Prop} (h : Test w S k P) (f : τ → σ) :
    Test w (S.pull f) k (fun t => P (f t)) := Bit.pull h f
theorem Digits.pull {z : σ → ℤ} (h : Digits w S k z) (f : τ → σ) :
    Digits w (S.pull f) k (fun t => z (f t)) :=
  fun i => (h i).pull f
theorem Codec.Easy.pull {c : Codec α} {x : σ → α} (h : c.Easy w S k x) (f : τ → σ) :
    c.Easy w (S.pull f) k (fun t => x (f t)) :=
  fun i => (h i).pull f
section Comp
variable {c : Codec τ} {y : σ → τ}
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make
theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g
theorem Digits.comp {z : τ → ℤ} (h : Digits w c.src k z) (g : c.Easy w S l y) :
    Digits w S (c.len*l + k) (fun s => z (y s)) :=
  fun i => (h i).comp g
theorem Codec.Easy.comp {d : Codec α} {x : τ → α} (h : d.Easy w c.src k x)
    (g : c.Easy w S l y) :
    d.Easy w S (c.len*l + k) (fun s => x (y s)) :=
  fun i => (h i).comp g
end Comp
section CompWord
variable [Finite I] {u : σ → I → Bool}
theorem Bit.comp_word {b : (I → Bool) → Bool} (h : Bit w (coords I) k b) (g : ∀ i, Bit w S l (u · i)) :
    Bit w S (Nat.card I*l + k) (fun s => b (u s)) :=
  Bit.comp (c := Codec.word I) h g
theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g
theorem Test.rewire {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => P (u s)) := by
  simpa using h.comp_word g
end CompWord
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩
theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩
theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩
theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..
theorem Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = b x :=
  Bit.extend (by rwa [coords_pull_val])
theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])
theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)
theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])
theorem Digits.ite {P : σ → Prop} [DecidablePred P] {x y : σ → ℤ}
    (h : Test w S k P) (g : Digits w S l x) (i : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Codec.Easy.ite {c : Codec α} {P : σ → Prop} [DecidablePred P] {x y : σ → α}
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Bit.by_cases {P : σ → Prop} {a : σ → Bool}
    (h : Test w S k P)
    (yes : Bit w (S.pull Subtype.val) l (fun s : {s // P s} => a s.val))
    (no : Bit w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => a s.val)) :
    Bit w S (k+l+m+1) a := by
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply (ite h hy hn).congr
  intro s
  split
  · exact hy' ⟨_, by assumption⟩
  · exact hn' ⟨_, by assumption⟩
theorem Test.by_cases {P Q : σ → Prop}
    (h : Test w S k P)
    (yes : Test w (S.pull Subtype.val) l (fun s : {s // P s} => Q s.val))
    (no : Test w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => Q s.val)) :
    Test w S (k+l+m+1) Q :=
  Bit.by_cases h yes no
theorem Digits.by_cases {P : σ → Prop} {x : σ → ℤ}
    (h : Test w S k P)
    (yes : Digits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : Digits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    Digits w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
theorem Codec.Easy.by_cases {c : Codec α} {P : σ → Prop} {x : σ → α}
    (h : Test w S k P)
    (yes : c.Easy w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : c.Easy w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    c.Easy w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
section Cover
variable [Finite I] {P : I → σ → Prop}
theorem Bit.cover {a : σ → Bool}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Bit w (S.pull Subtype.val) l (fun s : {s // P i s} => a s.val)) :
    Bit w S (Nat.card I * (k+l+2)) a := by
  choose b hb he using fun i => (g i).extend
  apply test_bit_iff.mp
  apply (Test.ex (fun i => (h i).and (hb i).test)).congr
  intro s
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact (he i ⟨s,hi⟩).symm.trans hi'
  · intro hs
    obtain ⟨i, hi⟩ := hall s
    exact ⟨i, hi, (he i ⟨s,hi⟩).trans hs⟩
theorem Test.cover {Q : σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Test w (S.pull Subtype.val) l (fun s : {s // P i s} => Q s.val)) :
    Test w S (Nat.card I * (k+l+2)) Q :=
  Bit.cover h hall g
theorem Digits.cover {x : σ → ℤ}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Digits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    Digits w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
theorem Codec.Easy.cover {c : Codec α} {x : σ → α}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, c.Easy w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    c.Easy w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
end Cover
namespace Codec
variable {c : Codec α} {d : Codec β} {x y : σ → α}
theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr
    (fun _ => ⟨fun ha => c.inj (funext ha), by simp +contextual⟩)
theorem Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len * (k+2)) (fun s => x s = a) :=
  h.eq (l:=0) (.const a)
theorem Easy.gate (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → Bool) :
    Bit w S (c.len*k+1) (fun s => f (x s)) := by
  let g := Function.extend c.val f (fun _ => false)
  exact (Bit.gate h hw g).congr (fun s => c.inj.extend_apply ..)
theorem Easy.gate_test (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (P : α → Prop) :
    Test w S (c.len*k+1) (fun s => P (x s)) :=
  h.gate hw (fun a => decide (P a))
theorem Easy.gate_digits (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℤ) :
    Digits w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => (f a).testBit j)
theorem Easy.gate_easy (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → β) :
    d.Easy w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => d.val (f a) j)
theorem fast_short (hw : c.len ≤ max 4 w) : c.Fast w (c.len+1) where
  len_le := by omega
  test := by
    have h := Bit.gate (I:=c.idx) (fun i => Bit.coord (k:=0) i) hw
      (fun u => decide (u ∈ Set.range c.val))
    exact (h.test.congr (by simp)).mono (by simp)
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩
theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu
theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu
@[simp]  theorem len_word [Finite I] : (word I).len = Nat.card I := rfl
theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)
@[simp]  theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp
theorem easy_bool_iff {a : σ → Bool} : bool.Easy w S k a ↔ Bit w S k a :=
  ⟨fun h => h (), fun h _ => h⟩
theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)
@[simp]  theorem len_trivial [Subsingleton α] : (Codec.trivial α).len = 0 := by
  change Nat.card Empty = 0
  simp
theorem easy_trivial [Subsingleton α] : (Codec.trivial α).Easy w S k x := fun i => Empty.elim i
theorem fast_trivial (α : Type) [Subsingleton α] : (Codec.trivial α).Fast w 0 where
  len_le := len_trivial.le
  test := (Test.const (Nonempty α)).congr
    (fun _ => ⟨fun ⟨a⟩ => ⟨a,funext fun i => Empty.elim i⟩, fun ⟨a,_⟩ => ⟨a⟩⟩)
@[simp]  theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp]  theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp]  theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl
theorem easy_restrict_iff {f : β → α} {hf} {z : σ → β} :
    (c.restrict f hf).Easy w S k z ↔ c.Easy w S k (fun s => f (z s)) := Iff.rfl
theorem easy_equiv_iff {e : β ≃ α} {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k (fun s => e (z s)) := Iff.rfl
theorem easy_subtype_iff {p : α → Prop} {z : σ → {a // p a}} :
    (c.subtype p).Easy w S k z ↔ c.Easy w S k (fun s => (z s).val) := Iff.rfl
theorem Easy.val {p : α → Prop} {z : σ → {a // p a}} (h : (c.subtype p).Easy w S k z) :
    c.Easy w S k (fun s => (z s).val) := h
theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)
theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)
theorem Fast.subtype (h : c.Fast w k) {p : α → Prop} (g : Test w c.src l p) :
    (c.subtype p).Fast w (k+l+1) :=
  h.restrict (g.congr (fun a => ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,
    by rintro ⟨b,rfl⟩; exact b.property⟩))
@[simp]  theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl
theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩
theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1
theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2
theorem Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s, z s)) :=
  easy_prod_iff.mpr ⟨h,g⟩
theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}
@[simp]  theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl
variable [Finite I]
theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩
theorem Easy.apply {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
    (e i).Easy w S k (fun s => z s i) := easy_pi_iff.mp h i
theorem Easy.pi {z : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (z i)) :
    (Codec.pi e).Easy w S k (fun s i => z i s) := easy_pi_iff.mpr h
theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩
end Pi
@[simp]  theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]
theorem Easy.some (h : c.Easy w S k x) : c.option.Easy w S k (fun s => some (x s)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact h i
theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())
theorem Easy.of_some (h : c.option.Easy w S k (fun s => Option.some (x s))) :
    c.Easy w S k x := fun i => h (.inr i)
theorem Easy.get {z : σ → Option α} (h : c.option.Easy w S k z)
    (g : ∀ s, (z s).isSome) :
    c.Easy w S k (fun s => (z s).get (g s)) :=
  of_some (h.congr (by simp))
theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [if_neg (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [if_pos (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega
@[simp]  theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by change (c.option.prod d.option).len = _; rw [len_prod, len_option, len_option]
theorem Easy.inl (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun s => Sum.inl (x s)) :=
  h.some.prod (.const none : d.option.Easy w S k _)
theorem Easy.inr {z : σ → β} (h : d.Easy w S k z) :
    (c.sum d).Easy w S k (fun s => Sum.inr (z s)) :=
  (.const none : c.option.Easy w S k _).prod h.some
namespace Easy
variable {z : σ → α ⊕ β}
theorem getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun s => (z s).getLeft?) :=
  ((easy_restrict_iff.mp h).fst).congr (by intro s; cases z s <;> rfl)
theorem getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun s => (z s).getRight?) :=
  ((easy_restrict_iff.mp h).snd).congr (by intro s; cases z s <;> rfl)
theorem isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isLeft) :=
  h.getLeft?.isSome.congr (by intro s; cases z s <;> rfl)
theorem isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isRight) :=
  h.getRight?.isSome.congr (by intro s; cases z s <;> rfl)
theorem getLeft (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isLeft) :
    c.Easy w S k (fun s => (z s).getLeft (g s)) :=
  of_some (h.getLeft?.congr (by simp))
theorem getRight (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isRight) :
    d.Easy w S k (fun s => (z s).getRight (g s)) :=
  of_some (h.getRight?.congr (by simp))
end Easy
theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
end Codec
section Lookup
variable [Finite I] {c : Codec I} {i : σ → I}
theorem Bit.lookup {a : I → σ → Bool}
    (hi : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  cover hi.eq_const (fun s => ⟨_, rfl⟩)
    (fun j => ((h j).pull Subtype.val).congr (fun s => by rw [s.property]))
theorem Test.lookup {p : I → σ → Prop}
    (hi : c.Easy w S k i) (h : ∀ j, Test w S l (p j)) :
    Test w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => p (i s) s) :=
  Bit.lookup hi h
theorem Digits.lookup {a : I → σ → ℤ}
    (hi : c.Easy w S k i) (h : ∀ j, Digits w S l (a j)) :
    Digits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
theorem Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (hi : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
end Lookup
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 484: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}
public abbrev Pos (b : ℕ) := Fin (2 ^ b)
public abbrev Block (h : ℕ) (α : Type) := Pos h → α
public abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c
theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)
theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))
public def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)
public def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm
theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩
theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]
theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]
public def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)
theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl
public def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))
theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [if_pos hj]; exact Bit.const _
  · simp only [if_neg hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _
public abbrev Dir (s : Scale) := Option (Fin s.L)
public def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)
theorem look_none (p : s.pid) : look p none = p := rfl
public abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p
public def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)
theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)
theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)
public structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))
namespace Net
public def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)
variable (N : Net (s.L+h) α)
public abbrev Trace := Fin (N.depth+1) → Block h α
public abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)
public def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))
public def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)
theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]
theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)
public def last (v : N.Trace) : Block h α := v (Fin.last _)
theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl
public def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1
variable {c : Codec α}
theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)
public def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))
theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))
end Net
public def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i
section
variable [LinearOrder α]
private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x
theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..
theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq
theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))
theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp
public def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i
theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]
theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))
end
public def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
namespace Shift
open Classical
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false
private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)
private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]
private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']
private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩
private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]
private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm
private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]
end Shift
open Shift
open Classical in
public def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl
theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl
theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)
private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩
theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf
theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end

-- === MOD 485: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}
public def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)
public def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)
namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk
theorem more (h : Low w S k n x) {D : Signals σ} (hs : S ⊆ D) : Low w D k n x :=
  Makes.more h hs
theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h
theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h
theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)
theorem const (a : ℤ) : Low w S k n (fun _ => a) :=
  Makes.stop (by rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩)
theorem cut (h : Low w S k n x) (hle : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hle,rfl⟩)
theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩
theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)
theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩
theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)
theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩
theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have h' : Low w T 0 n x := input Set.subset_union_left
  have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
  apply after _ (Makes.union h ha)
  simpa only [Nat.mul_one, Nat.zero_add] using
    of_bit (x:=fun s => if a s then x s else 0) (fun i hi =>
      (Bit.ite ha'.test (h'.bit hi) (.const (k:=0) (Int.testBit 0 i))).congr
        (by intro s; cases a s <;> rfl))
private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def parity (a b c : Bool) : Bool := xor (xor a b) c
private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega
theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)
theorem add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)
theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)
private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]
theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih (h'.cut (by omega)) g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        omega)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
end Low
namespace Digits
variable {x y : σ → ℤ}
theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)
theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]
theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx
theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd
theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd
theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd
theorem neg (h : Digits w S k x) (n : ℕ) (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) (fun s => -x s) := by
  simpa using (const (k:=0) 0).sub h n (fun s => by simpa using bd s)
theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)
theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)
theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (2)]
  exact of_low (.sum t (fun i hi => (h i hi).low _)) bd
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low (.prod t (fun i hi => (h i hi).low _)) bd
theorem prod_sign (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  apply prod t h 0
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Int.natAbs_mul]
    exact Nat.mul_le_mul (bd i (by simp) s)
      (ih (fun j hj => bd j (by simp [hj])))
end Digits
namespace Codec
@[simp]  theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp
theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩
theorem Easy.signed_val {x : σ → Signed n} (h : (signed n).Easy w S k x) :
    Digits w S k (fun s => (x s).val) := easy_signed_iff.mp h
end Codec
theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h
theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq (g.signed n hy)
public def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)
namespace NDigits
variable {x y : σ → ℕ}
theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h
theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i
theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk
theorem widen (h : NDigits w S k x) {w' : ℕ} (hw : w ≤ w') :
    NDigits w' S k x := h.cast.widen hw
theorem more (h : NDigits w S k x) {D : Signals σ} (hs : S ⊆ D) :
    NDigits w D k x := h.cast.more hs
theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _
theorem congr (h : NDigits w S k x) (he : ∀ s, x s = y s) : NDigits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : NDigits w S k x) {T : Signals σ} (g : Makes w T l S) :
    NDigits w T (l+k) x := h.cast.after g
theorem pull (h : NDigits w S k x) (f : τ → σ) :
    NDigits w (S.pull f) k (fun t => x (f t)) := h.cast.pull f
theorem comp {c : Codec α} {z : α → ℕ} {a : σ → α} (h : NDigits w c.src k z)
    (g : c.Easy w S l a) :
    NDigits w S (c.len*l+k) (fun s => z (a s)) := h.cast.comp g
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : NDigits w S l x) (i : NDigits w S m y) :
    NDigits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  (Digits.ite h g.cast i.cast).congr (fun s => by by_cases hs : P s <;> simp [hs])
theorem by_cases {P : σ → Prop}
    (h : Test w S k P)
    (yes : NDigits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : NDigits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    NDigits w S (k+l+m+1) x :=
  Digits.by_cases h yes no
theorem cover [Finite I] {P : I → σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, NDigits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    NDigits w S (Nat.card I * (k+l+2)) x :=
  Digits.cover h hall g
theorem lookup [Finite I] {c : Codec I} {i : σ → I} {a : I → σ → ℕ}
    (hi : c.Easy w S k i) (h : ∀ j, NDigits w S l (a j)) :
    NDigits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  Digits.lookup hi (fun j => (h j).cast)
theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s
theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s
theorem sum (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_sum]
  apply Digits.sum t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_sum, Int.natAbs_natCast]
  exact bd s
theorem prod (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_prod]
  apply Digits.prod t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_prod, Int.natAbs_natCast]
  exact bd s
theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)
theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)
theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)
end NDigits
theorem Codec.Easy.gate_ndigits {c : Codec α} {x : σ → α}
    (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℕ) :
    NDigits w S (c.len*k+1) (fun s => f (x s)) :=
  h.gate_digits hw (fun a => f a)
theorem Digits.toNat {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+k+1) (fun s => (x s).toNat) :=
  (Digits.ite (h.sign_test n bd) (.const (k:=0) 0) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem Digits.natAbs {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+(n+2)*(k+3)+k+1) (fun s => (x s).natAbs) :=
  (Digits.ite (h.sign_test n bd) (h.neg n bd) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem NDigits.sub {x y : σ → ℕ} (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    NDigits w S (2*((n+2)*(k+l+3))+1) (fun s => x s - y s) := by
  have bd (s) : ((x s : ℤ) - y s).natAbs ≤ 2^n := by
    have := hx s
    have := hy s
    omega
  rw [two_mul]
  exact ((h.cast.sub g.cast n bd).toNat n bd).congr (by intro; omega)
namespace Codec
@[simp]  theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp
@[simp]  theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)
theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h
end Codec
theorem NDigits.fin {x : σ → ℕ} (h : NDigits w S k x) (m : ℕ) (hx : ∀ s, x s < m) :
    (Codec.fin m).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_fin_iff.mpr h
theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]
theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)
namespace Codec
theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))
theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩
theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
theorem fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) :=
  (fast_fin _).equiv _
theorem Easy.fin_lt {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)) (fun s => x s < y s) :=
  h.fin_val.lt g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem Easy.fin_le {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)+1) (fun s => x s ≤ y s) :=
  h.fin_val.le g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]
theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)
variable (c : Codec α)
public def pos : c.idx ≃ Fin c.len := Finite.equivFin _
public def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'
public def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)
theorem testBit_encNat (a : α) (i : c.idx) :
    (c.encNat a).val.testBit (c.pos i) = c.val a i := by
  change (Nat.ofBits (fun j => c.val a (c.pos.symm j))).testBit _ = _
  rw [testBit_ofBits_fin, Equiv.symm_apply_apply]
theorem range_embedFin (hm : 2^c.len ≤ m) (j : Fin m) :
    j ∈ Set.range (c.embedFin hm) ↔
      j.val < 2^c.len ∧ (fun i => j.val.testBit (c.pos i)) ∈ Set.range c.val := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(c.encNat a).isLt,a,funext (fun i => (c.testBit_encNat a i).symm)⟩
  · rintro ⟨hj,a,ha⟩
    refine ⟨a, Fin.ext ?_⟩
    change Nat.ofBits (fun i => c.val a (c.pos.symm i)) = j.val
    simp only [ha, Equiv.apply_symm_apply, Nat.ofBits_testBit, Nat.mod_eq_of_lt hj]
public abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective
variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  constructor
  · intro h i
    exact (h.testBit (c.pos i)).congr (fun _ => c.testBit_encNat ..)
  · intro h
    exact NDigits.ofBits_iff.mpr (fun i => h (c.pos.symm i))
theorem Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) := easy_encNat_iff.mpr h
theorem easy_embedFin_iff (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact (easy_fin_iff (x:=fun s => c.encNat (x s))).symm.trans easy_encNat_iff
theorem Easy.embedFin (h : c.Easy w S k x) (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) := (easy_embedFin_iff hm).mpr h
theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun s => c.order.lt (x s) (y s)) :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun s => c.order.le (x s) (y s)) :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Fast.range_embedFin (h : c.Fast w k) (hm : 2^c.len ≤ m) :
    Test w (fin m).src ((Nat.clog 2 m + 3) * 3 + k + 1)
      (fun j => j ∈ Set.range (c.embedFin hm)) := by
  have he := (Easy.id (w:=w) (k:=0) (fin m)).fin_val
  have hm' := Nat.le_pow_clog (b:=2) (by decide) m
  have hlt := he.lt (.const (k:=0) (2^c.len)) (Nat.clog 2 m)
    (fun j => j.isLt.le.trans hm') (fun _ => hm.trans hm')
  have hr := h.check_input (fun (j : Fin m) i => j.val.testBit (c.pos i))
    (fun i => he.testBit (c.pos i))
  exact (hlt.and hr).congr (fun j => (c.range_embedFin hm j).symm)
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 486: OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
public structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, Repr, Inhabited
public def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ horizon ∨
          a.t = b.t ∧ a.c < b.c))))
noncomputable section
variable (s : Scale)
private lemma evalBundle_ex : ∃ f : G → ℕ, ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  ⟨fun g => g.c * s.T^g.t * s.B g.b * s.N^g.n, fun _ => rfl⟩
public noncomputable def evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  ⟨Classical.choose (evalBundle_ex s), Classical.choose_spec (evalBundle_ex s)⟩
public def v (g : G) : ℕ := (evalBundle s).val g
theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g
private theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy
private theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  convert jump h hy hij using 1 <;> rw [← s.B_mul, Nat.one_mul]
private theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small
private theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N
theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt
theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]
theorem v_N : s.N = v s ⟨1,0,0,1⟩ := by simp [v_eq, s.B_zero]
public def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩
theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl
public def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩
theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]
public def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩
theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]
public def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)
theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h
theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'
theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'
theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _
theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'
theorem v_zero (a : G) : 0 = v s (a.coef 0) := by simp [v_eq,G.coef]
theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h
theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'
theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')
theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'
theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl
theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b
theorem L_T : s.T ≤ 2^(v s ⟨0,0,1,1⟩) := by
  rw [← v_T]
  exact Nat.le_of_lt Nat.lt_two_pow_self
public def _milestoneProp_8 : Prop := ∀ (s : Scale), 2^(v s ⟨0,0,0,0⟩) ≤ s.T
theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h
theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h
theorem L_lit_hi' (x : ℕ) : x ≤ 2^(v s ⟨0,0,0,x⟩) := by
  rw [← v_lit]
  exact Nat.lt_two_pow_self.le
theorem le_of_zeros (a b : G) :
    v s (a.coef 0) ≤ v s (b.coef 0) := by rw [← v_zero, ← v_zero]
theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)
end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end

-- === MOD 487: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public def span := s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))
public def ch := (peak-gap/20) * s.T
theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm
public abbrev Label := Fin (span s) → Bool
public abbrev labelCodec : Codec (Label s) := word _
public abbrev Box := Bool × Label s
public abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
public abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
public abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)
public abbrev Amt := Signed (span s)
public abbrev amtCodec : Codec (Amt s) := signed _
public structure Letter where
  addr : Addr s
  amt : Amt s
public def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
variable {s}
public def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false
public def limit (d : Addr s) : ℤ := (threshold d).toNat
theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _
theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide
public def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d
theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := if_neg h
public def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d
namespace Letter
public def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)
public instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))
private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h
theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))
end Letter
public instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]
theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]
namespace Cargo
public abbrev b (s : Scale) := s.L + ch s
public def accBits (s : Scale) := b s + span s
public abbrev Acc (s : Scale) := Signed (accBits s)
public abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
public abbrev Bundle (s : Scale) := Letter s × Acc s
public abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)
public def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr
open Classical
public def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)
section Running
variable (a : Block (b s) (Letter s))
public def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩
private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm
private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push_neg at hn
        have hp : (prev i).val = i.val - 1 := if_neg hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]
private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := if_pos hi
    omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm
private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm
private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩
theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := if_neg hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩
end Running
public abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
public abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)
public abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
public abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
public abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
public abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))
public def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)
public def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)
section
variable (x : s.pid → CargoBlock s)
public def sorted := (sortNet s).output (flatten s _ x)
public def totals := (flatten s _).symm (running (sorted x))
public def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)
public def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)
theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]
theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl
theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl
theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩
end
end Cargo
theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)
section
variable (s) (w : ℕ)
theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..
theorem fast_box : (boxCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) :=
  (fast_bool.prod (fast_label s w)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (1 + span s) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 2 } 2 1 (BoundCore.R_add s true 1 (span s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 11))))))
theorem fast_addr : (addrCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + (3 * ((2 + 3) * 3 + s.L) + 5))) 5 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true 3 (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + (3 * ((2 + 3) * 3 + s.L) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) (3 * ((2 + 3) * 3 + s.L) + 5) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 11))) (BoundCore.R_trans true (3 * ((2 + 3) * 3 + s.L) + 5) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 7 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 }) (BoundCore.R_add s true (3 * ((2 + 3) * 3 + s.L)) 5 { n := 0, b := 1000000, t := 0, c := 6 } 6 1 (BoundCore.R_mul s true 3 ((2 + 3) * 3 + s.L) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true ((2 + 3) * 3) s.L { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true ((2 + 3) * 3) (BoundCore.v s { n := 0, b := 0, t := 0, c := 15 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (2 + 3) 3 { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true 2 3 { n := 0, b := 0, t := 0, c := 2 } 2 3 (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 15 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 7 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 7 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12))))))
theorem fast_amt : (amtCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) :=
  (fast_signed (span s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (7 * span s) 37 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 7 } 7 1 (BoundCore.R_mul s true 7 (span s) { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10)))) (BoundCore.R_trans true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 8 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12))))))
theorem fast_letter : (letterCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13))))))
namespace Cargo
theorem fast_acc : (accCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) :=
  (fast_signed (accBits s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (7 * accBits s) 37 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 14 } 14 1 (BoundCore.R_mul s true 7 (accBits s) { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 2 } (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit s 7)) (BoundCore.R_add s true (b s) (span s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10))))) (BoundCore.R_trans true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 15 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13))))))
theorem fast_bundle : (bundleCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 14))))))
theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le
theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      exact (Nat.le_trans (BoundCore.R_add s true (((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + 1) + (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1) + 1) + 1)) 1 { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 12 } 12 1 (BoundCore.R_add s true (((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + 1)) (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1) + 1) + 1) { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } 1 11 (BoundCore.R_trans true (((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + 1)) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 15 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 }) (BoundCore.R_mul s true ((sortNet s).depth + 1) (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + 1) { n := 0, b := 2000000, t := 0, c := 5 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 3 } (BoundCore.R_add s true (sortNet s).depth 1 { n := 0, b := 2000000, t := 0, c := 4 } 4 1 (BoundCore.R_trans true (sortNet s).depth (b s ^ 2) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 4 }) (sort_depth s) (BoundCore.R_pow s true (b s) 2 { n := 0, b := 1000000, t := 0, c := 2 } (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 2000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1)) 1 { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 2 } 2 1 (BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 15 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) + ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1) + 1)) 1 { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 10 } 10 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1)) (((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1) + 1)) { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } 1 9 (BoundCore.R_trans true (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1)) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 }) (BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13)) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 2 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true ((shiftNet s).depth + 1) (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1) + 1) { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 14)), t := 0, c := 3 } (BoundCore.R_add s true (shiftNet s).depth 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (BoundCore.R_trans true (shiftNet s).depth (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (sh_depth s) (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1)) 1 { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 14)), t := 0, c := 2 } 2 1 (BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14)) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 14)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 14)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 13 } { n := 0, b := ((((((10 ^ 63) - 1) * (10 ^ 62) + (((10 ^ 31) - 1) * (10 ^ 31) + (9999999666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)))) * ((10 ^ 200) * 10 ^ 50) + ((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))))) * (((10 ^ 200) ^ 2) * 10 ^ 100) + (((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)))) * ((10 ^ 200) * 10 ^ 50) + ((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666667)))))), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (peak - gap / 30)) (BoundCore.v s { n := 0, b := ((((((10 ^ 63) - 1) * (10 ^ 62) + (((10 ^ 31) - 1) * (10 ^ 31) + (9999999666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)))) * ((10 ^ 200) * 10 ^ 50) + ((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))))) * (((10 ^ 200) ^ 2) * 10 ^ 100) + (((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)))) * ((10 ^ 200) * 10 ^ 50) + ((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666667)))))), t := 0, c := 1 }) (BoundCore.v_B s ((((((10 ^ 63) - 1) * (10 ^ 62) + (((10 ^ 31) - 1) * (10 ^ 31) + (9999999666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)))) * ((10 ^ 200) * 10 ^ 50) + ((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))))) * (((10 ^ 200) ^ 2) * 10 ^ 100) + (((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)))) * ((10 ^ 200) * 10 ^ 50) + ((((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666))) * (10 ^ 125) + (((6666666666666666 * (10 ^ 16) + 6666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666666)) * (10 ^ 62) + ((6666666666666666 * (10 ^ 15) + 666666666666666) * (10 ^ 31) + (6666666666666666 * (10 ^ 15) + 666666666666667)))))))))))
end Cargo
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl
theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)
theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff
namespace Cargo
theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (((addrCodec s).len + 3) * (1 + 1 + 3) + ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 26 } 26 1 (BoundCore.R_add s true (((addrCodec s).len + 3) * (1 + 1 + 3)) ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 10 } 10 16 (BoundCore.R_mul s true ((addrCodec s).len + 3) (1 + 1 + 3) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 5 } (BoundCore.R_add s true (addrCodec s).len 3 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (addrCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + 1) 3 { n := 0, b := 0, t := 0, c := 2 } 2 3 (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)))) (BoundCore.R_add s true ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 15 } 15 1 (BoundCore.R_add s true ((addrCodec s).len * (1 + 1 + 2)) (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 4 } 4 11 (BoundCore.R_mul s true (addrCodec s).len (1 + 1 + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } (BoundCore.R_trans true (addrCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12)))) (BoundCore.R_add s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } 2 2 (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_add s true (((amtCodec s).len + 3) * (1 + 1 + 3)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 10 } 10 1 (BoundCore.R_mul s true ((amtCodec s).len + 3) (1 + 1 + 3) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 5 } (BoundCore.R_add s true (amtCodec s).len 3 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (amtCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (fast_amt s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + 1) 3 { n := 0, b := 0, t := 0, c := 2 } 2 3 (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 27 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15))))))
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl
variable {p : σ → s.pid}
open Classical
theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by exact (Nat.le_trans (BoundCore.R_add s true ((s.L + ch s) * (1 + 2) + ((addrCodec s).len * (1 + 1 + 2) + 1)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 6 } 6 1 (BoundCore.R_add s true ((s.L + ch s) * (1 + 2)) ((addrCodec s).len * (1 + 1 + 2) + 1) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } 1 5 (BoundCore.R_trans true ((s.L + ch s) * (1 + 2)) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_mul s true (s.L + ch s) (1 + 2) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true 1 2 { n := 0, b := 0, t := 0, c := 1 } 1 2 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true ((addrCodec s).len * (1 + 1 + 2)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 4 } 4 1 (BoundCore.R_mul s true (addrCodec s).len (1 + 1 + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } (BoundCore.R_trans true (addrCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12)))) (BoundCore.R_add s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } 2 2 (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 7 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15))))))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) + 2) + 2) + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1)) 1 { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 89 } 89 1 (BoundCore.R_add s true (((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) + 2) + 2)) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 88 } 88 1 (BoundCore.R_mul s true ((accBits s).succ + 2) (1 + (accBits s + 1 + 2) * (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) + 2) + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 4 } { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 22 } (BoundCore.R_add s true (accBits s).succ 2 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (accBits s) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (b s) (span s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + (accBits s + 1 + 2) * (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) + 2)) 2 { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 21 } 21 1 (BoundCore.R_add s true 1 ((accBits s + 1 + 2) * (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) + 2)) { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 } 1 20 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (accBits s + 1 + 2) (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 4 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 5 } (BoundCore.R_add s true (accBits s + 1) 2 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (accBits s) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (b s) (span s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1)) 2 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 4 } 4 1 (BoundCore.R_add s true 1 (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 3 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0 + 1) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 0) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) 0 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 0 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (100001 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.R_trans true ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 19 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_add s true ((accBits s + 3) * (1 + (1 + 1) + 3)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 18 } 18 1 (BoundCore.R_mul s true (accBits s + 3) (1 + (1 + 1) + 3) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 6 } (BoundCore.R_add s true (accBits s) 3 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (b s) (span s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + (1 + 1)) 3 { n := 0, b := 0, t := 0, c := 3 } 3 3 (BoundCore.R_add s true 1 (1 + 1) { n := 0, b := 0, t := 0, c := 1 } 1 2 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 19 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 3 } { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (100002 * (((10 ^ 200) ^ 3) * 10 ^ 10)), t := 0, c := 90 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 20))))))
theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B ((((10 ^ 200) ^ 5) * 10 ^ 20))) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) + 1) + 1 + (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1 + s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20)) + 1) + 1)) 1 { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 5 } 5 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) + 1) + 1) (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1 + s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20)) + 1) + 1) { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 } 1 4 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) + 1) + 1) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 30 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) + 1)) 1 { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 29 } 29 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1)) ((sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) + 1)) { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 } 1 28 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1)) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 }) (BoundCore.R_mul s true (s.B (peak - gap / 20)) ((letterCodec s).len * (1 + 1 + 2) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 5 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true ((letterCodec s).len * (1 + 1 + 2)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 4 } 4 1 (BoundCore.R_mul s true (letterCodec s).len (1 + 1 + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } (BoundCore.R_trans true (letterCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (fast_letter s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13)))) (BoundCore.R_add s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } 2 2 (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 5 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (sortNet s).depth (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) + 1) { n := 0, b := 2000000, t := 0, c := 4 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 7 } (BoundCore.R_trans true (sortNet s).depth (b s ^ 2) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 4 }) (sort_depth s) (BoundCore.R_pow s true (b s) 2 { n := 0, b := 1000000, t := 0, c := 2 } (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1)) 1 { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true (s.B (peak - gap / 20)) ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (101 * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 6 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true ((letterCodec s).len * (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2)) 1 { n := 0, b := (101 * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 5 } 5 1 (BoundCore.R_mul s true (letterCodec s).len (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 5 } (BoundCore.R_trans true (letterCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (fast_letter s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 13))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 13), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 13)))) (BoundCore.R_add s true (1 + (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3)) 2 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 4 } 4 1 (BoundCore.R_add s true 1 (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + 3) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 3 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (4 * 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) 3 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (4 * 1) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (4 * 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_mul s true 4 1 { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 1 } (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit s 4)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (101 * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (101 * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (((10 ^ 200) ^ 3) * 10 ^ 13)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 92)) * (10 ^ 193) + 101) * (10 ^ 113)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 30 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1 + s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20)) + 1)) 1 { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) (s.B (peak - gap / 20) * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20)) + 1)) { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 28 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1)) 1 { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 27 } 27 1 (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1)) ((shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1)) { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 } 1 26 (BoundCore.R_trans true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1)) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 14)), t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 }) (BoundCore.R_mul s true (s.B (peak - gap / 20)) ((bundleCodec s).len * (1 + 1 + 2) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 5 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true ((bundleCodec s).len * (1 + 1 + 2)) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 4 } 4 1 (BoundCore.R_mul s true (bundleCodec s).len (1 + 1 + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } (BoundCore.R_trans true (bundleCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (fast_bundle s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 14)))) (BoundCore.R_add s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } 2 2 (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 14)), t := 0, c := 5 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (shiftNet s).depth (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 13 } (BoundCore.R_trans true (shiftNet s).depth (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (sh_depth s) (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_add s true (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1)) 1 { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 12 } 12 1 (BoundCore.R_mul s true (s.B (peak - gap / 20)) ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) * 10 ^ 107) * ((10 ^ 200) * 10 ^ 107) + 1000000), t := 0, c := 12 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2)) 1 { n := 0, b := (((10 ^ 200) * 10 ^ 107) * ((10 ^ 200) * 10 ^ 107) + 1000000), t := 0, c := 11 } 11 1 (BoundCore.R_mul s true (bundleCodec s).len (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 11 } (BoundCore.R_trans true (bundleCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (fast_bundle s w).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 14))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 14), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 14)))) (BoundCore.R_add s true (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1)) 2 { n := 0, b := 1000000, t := 0, c := 10 } 10 1 (BoundCore.R_add s true 1 ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) { n := 0, b := 1000000, t := 0, c := 1 } 1 9 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true ((s.L + ch s) * (1 + 2) + 1 + 1) 1 { n := 0, b := 1000000, t := 0, c := 8 } 8 1 (BoundCore.R_add s true ((s.L + ch s) * (1 + 2) + 1) 1 { n := 0, b := 1000000, t := 0, c := 7 } 7 1 (BoundCore.R_add s true ((s.L + ch s) * (1 + 2)) 1 { n := 0, b := 1000000, t := 0, c := 6 } 6 1 (BoundCore.R_mul s true (s.L + ch s) (1 + 2) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq true (peak - gap / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) }) (BoundCore.v_lit s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true 1 2 { n := 0, b := 0, t := 0, c := 1 } 1 2 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) * 10 ^ 107) * ((10 ^ 200) * 10 ^ 107) + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) * 10 ^ 107) * ((10 ^ 200) * 10 ^ 107) + 1000000), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((((10 ^ 102) - 5) * (10 ^ 91)) * (10 ^ 193) + 1) * (10 ^ 114)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 2000000), t := 0, c := 28 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B (peak - gap / 20)) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20)) + 1) { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 20))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((((10 ^ 102) - 5) * (10 ^ 88)) * (10 ^ 190) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 20)), t := 0, c := 6 } { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 5) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 5) * 10 ^ 20))))))
end Cargo
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end

-- === MOD 488: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β : Type} {w k : ℕ}
namespace Codec
variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q _root_.id) :
    ∃ g : β → c.idx → Bool, (word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩
lemma Easy.injective (h : c.Easy w (d.ofFn f) q _root_.id) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩
theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])
theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _
variable {I : Type}
public def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)
theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj
theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])
public def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable [Finite I]
variable {S : Signals σ} {x : σ → α}
theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)
theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)
end Codec
public def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j
lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩
namespace JointPairs
variable {S D : Signals σ} {q : ℕ}
public abbrev Script (k q : ℕ) := Fin k → Fin q → Bool
private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y
public def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y
theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx
section
open Codec
public abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _
public def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))
theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]
public def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)
private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm
private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))
private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]
variable {c : Codec σ} {n : ℕ}
public def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)
theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _
theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩
end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 489: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  exact (fast_fin _).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (Nat.clog 2 (s.D + 1) + 3) 3 { n := 0, b := 1000000, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (Nat.clog 2 (s.D + 1)) 3 { n := 0, b := 1000000, t := 0, c := 3 } 3 1 (BoundCore.R_trans true (Nat.clog 2 (s.D + 1)) (2 * s.L + 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) h (BoundCore.R_add s true (2 * s.L) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (BoundCore.R_mul s true 2 s.L { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 12 } { n := 0, b := 100000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 8)) (BoundCore.v s { n := 0, b := 100000000, t := 0, c := 1 }) (BoundCore.v_B s 100000000)))))
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.L + (1 + s.B (10 ^ 8) + 1)) 1 { n := 0, b := 100000000, t := 0, c := 4 } 4 1 (BoundCore.R_add s true s.L (1 + s.B (10 ^ 8) + 1) { n := 0, b := 100000000, t := 0, c := 1 } 1 3 (BoundCore.R_trans true s.L (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 100000000, t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 100000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (1 + s.B (10 ^ 8)) 1 { n := 0, b := 100000000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true 1 (s.B (10 ^ 8)) { n := 0, b := 100000000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 100000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 100000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 8)) (BoundCore.v s { n := 0, b := 100000000, t := 0, c := 1 }) (BoundCore.v_B s 100000000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 100000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 100000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 100000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 100000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 100000000, t := 0, c := 5 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by simp only [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_mul s true s.L (s.n + 1) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true s.n 1 { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B peak) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 5))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000), t := 0, c := 2 } { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (peak + 10 ^ 8)) (BoundCore.v s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 }) (BoundCore.v_B s ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000))))))
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (peak + 10 ^ 8)) 1 { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (peak + 10 ^ 8)) { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (peak + 10 ^ 8)) (BoundCore.v s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 }) (BoundCore.v_B s ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 100000000), t := 0, c := 3 } { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000000), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (peak + 10 ^ 9)) (BoundCore.v s { n := 0, b := ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000000), t := 0, c := 1 }) (BoundCore.v_B s ((((10 ^ 200) ^ 2) * 10 ^ 100) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1000000000))))))
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD 490: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev Weight := Signed 0
theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega
public abbrev arity := s.B (((10 ^ 200) ^ 3))
public abbrev Notes := Fin (arity s) → Box s × Amt s
public abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)
public structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s
public def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)
public abbrev Data := Option s.Header × Payload s
public abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)
public abbrev testBudget := s.B ((((10 ^ 200) ^ 3) * 10 ^ 100))
public abbrev arityGate := s.B 30000
public abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
public abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _
public structure Packet where
  body : Payload s
  script : Script s
public def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)
public instance : Finite (Packet s) := (packetCodec s).finite_dom
public instance : LinearOrder (Packet s) := (packetCodec s).order
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (span s + (7 * 0 + 37 + (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) + arity s * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1) + 1) + 1)) 1 { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 9 } 9 1 (BoundCore.R_add s true (span s) (7 * 0 + 37 + (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) + arity s * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1) + 1) + 1) { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } 1 8 (BoundCore.R_trans true (span s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (7 * 0 + 37 + (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) + arity s * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1) + 1)) 1 { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (7 * 0 + 37) (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) + arity s * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1) + 1) { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } 1 6 (BoundCore.R_trans true (7 * 0 + 37) (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 }) (BoundCore.R_add s true (7 * 0) 37 { n := 0, b := 0, t := 0, c := 0 } 0 37 (BoundCore.R_mul s true 7 0 { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := 0, t := 0, c := 0 } (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit s 37))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) + arity s * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1)) 1 { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 5 } 5 1 (BoundCore.R_add s true (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1)) (arity s * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1)) { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } 1 4 (BoundCore.R_trans true (3 * (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 }) (BoundCore.R_mul s true 3 (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 6 } { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (arity s) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1 + 1) { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 4 } (BoundCore.R_of_eq true (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12)) + 1) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11)) + s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 11))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 11))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 11), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 12))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 12)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 12), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (1000000000001 * ((10 ^ 200) ^ 3)), t := 0, c := 10 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15))))))
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15)) + testBudget s * (arityGate s + 1)) 1 { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (testBudget s * (arityGate s + 1)) { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (testBudget s) (arityGate s + 1) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 2 } (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 100))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 100))) (BoundCore.R_add s true (arityGate s) 1 { n := 0, b := 30000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) * 10 ^ 150) * ((10 ^ 200) * 10 ^ 150) + 30000), t := 0, c := 4 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 110))))))
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * s.B (10 ^ 9) + 1 + s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (3 * s.B (10 ^ 9) + 1) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (3 * s.B (10 ^ 9) + 1) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_add s true (3 * s.B (10 ^ 9)) 1 { n := 0, b := 1000000000, t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 4 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 15))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 15)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 15), t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 20))))))
public def requests := JointPairs.count (dataCodec s) (testBudget s)
theorem requests_le : requests s ≤ s.B ((((10 ^ 200) ^ 3) * 10 ^ 110)) := by
  rw [requests, JointPairs.count_eq]
  exact (Nat.le_trans (BoundCore.R_pow s true ((dataCodec s).len + testBudget s) 2 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 2 } (BoundCore.R_add s true (dataCodec s).len (testBudget s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (dataCodec s).len (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.R_trans true (dataCodec s).len (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 20)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 20), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 100))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 100))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (((10 ^ 200) ^ 3) * 10 ^ 100)), t := 0, c := 4 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 110)))))
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact (Nat.le_trans (BoundCore.R_trans true (requests s) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 3) * 10 ^ 110) })) (requests_le s) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 3) * 10 ^ 110) })) (BoundCore.L_B s (((10 ^ 200) ^ 3) * 10 ^ 110)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 3) * 10 ^ 110) } { n := 0, b := 1, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1)))))
  exact (Nat.le_trans (BoundCore.R_add s true (Nat.clog 2 (requests s)) (arityGate s + arityGate s) { n := 0, b := 30000, t := 0, c := 1 } 1 2 (BoundCore.R_trans true (Nat.clog 2 (requests s)) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.R_trans true (Nat.clog 2 (requests s)) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) h (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (arityGate s) (arityGate s) { n := 0, b := 30000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)) (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 30000, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))))
public def qh := (peak-gap/10) * s.T
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm
public abbrev Seat := Option (Pos (qh s))
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]
public abbrev Plan := Seat s → Packet s
public abbrev Plans := s.pid → Plan s
public abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (Nat.le_trans (BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110)) + 1) { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 2 } (BoundCore.R_add s true (s.B (peak - gap / 10)) 1 { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (peak - gap / 10)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) 1 { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 110))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 110)), t := 0, c := 4 } { n := 0, b := ((((((10 ^ 63) - 1) * (10 ^ 62) + (((10 ^ 31) - 1) * (10 ^ 31) + (9999999333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)))) * ((10 ^ 200) * 10 ^ 50) + ((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))))) * (((10 ^ 200) ^ 2) * 10 ^ 100) + (((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)))) * ((10 ^ 200) * 10 ^ 50) + ((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333334)))))), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (peak - gap / 15)) (BoundCore.v s { n := 0, b := ((((((10 ^ 63) - 1) * (10 ^ 62) + (((10 ^ 31) - 1) * (10 ^ 31) + (9999999333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)))) * ((10 ^ 200) * 10 ^ 50) + ((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))))) * (((10 ^ 200) ^ 2) * 10 ^ 100) + (((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)))) * ((10 ^ 200) * 10 ^ 50) + ((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333334)))))), t := 0, c := 1 }) (BoundCore.v_B s ((((((10 ^ 63) - 1) * (10 ^ 62) + (((10 ^ 31) - 1) * (10 ^ 31) + (9999999333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)))) * ((10 ^ 200) * 10 ^ 50) + ((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))))) * (((10 ^ 200) ^ 2) * 10 ^ 100) + (((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)))) * ((10 ^ 200) * 10 ^ 50) + ((((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333))) * (10 ^ 125) + (((3333333333333333 * (10 ^ 16) + 3333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333333)) * (10 ^ 62) + ((3333333333333333 * (10 ^ 15) + 333333333333333) * (10 ^ 31) + (3333333333333333 * (10 ^ 15) + 333333333333334)))))))))))
variable {s}
public def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
public def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
public def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b
public def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)
public def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none
public def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)
public def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
public def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val
public def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)
public def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
public structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0
public def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih
public def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
public def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
public def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
public abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
public def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩
public def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩
public abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
public def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j
public def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact (Nat.le_trans (BoundCore.R_add s true ((s.B (peak - gap / 10) + 1) * (arity s + (3 + requests s))) 1 { n := 0, b := (((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 110)), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (arity s + (3 + requests s)) { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 3 } (BoundCore.R_add s true (s.B (peak - gap / 10)) 1 { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (peak - gap / 10)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (arity s) (3 + requests s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (arity s) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (((10 ^ 200) ^ 3))) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.v_B s ((10 ^ 200) ^ 3))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true 3 (requests s) { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true (requests s) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (requests_le s) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 110), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 110))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 110)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 110)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * (((10 ^ 200) ^ 3) * 10 ^ 110)), t := 0, c := 7 } { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (peak - gap / 20)) (BoundCore.v s { n := 0, b := (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 102) - 5) * (((10 ^ 200) ^ 4) * 10 ^ 98))))))))
public def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)
public def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)
public def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]
public abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
public def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
public def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_one,
      Fintype.sum_option, req]
    congr 1
    · apply Finset.sum_congr rfl; intro _ _; split_ifs <;> simp
    · apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; split_ifs <;> simp
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact (Nat.le_trans (BoundCore.L_mul s true s.N ((s.B (peak - gap / 10) + 1) * requests s) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true ((s.B (peak - gap / 10) + 1) * requests s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * ((10 ^ 200) * 10 ^ 10)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_mul s true (s.B (peak - gap / 10) + 1) (requests s) { n := 0, b := 0, t := 1, c := ((((10 ^ 101) - 1) * ((10 ^ 200) * 10 ^ 199)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1) } ((((10 ^ 101) - 1) * ((10 ^ 200) * 10 ^ 199)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1) (((10 ^ 200) ^ 3) * 10 ^ 110) (BoundCore.R_trans true (s.B (peak - gap / 10) + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((((10 ^ 101) - 1) * ((10 ^ 200) * 10 ^ 199)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1) })) (BoundCore.L_add (s.B (peak - gap / 10)) 1 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) }) (BoundCore.R_of_eq true (s.B (peak - gap / 10)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) })) (BoundCore.L_B s (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) }).add 1) (BoundCore.v s { n := 0, b := 0, t := 1, c := ((((10 ^ 101) - 1) * ((10 ^ 200) * 10 ^ 199)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1) }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) }) 1 { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) } (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)) })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true (requests s) (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 3) * 10 ^ 110) })) (requests_le s) (BoundCore.R_of_eq true (s.B ((((10 ^ 200) ^ 3) * 10 ^ 110))) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 3) * 10 ^ 110) })) (BoundCore.L_B s (((10 ^ 200) ^ 3) * 10 ^ 110))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((((((10 ^ 101) - 1) * (10 ^ 44)) * (10 ^ 145) + 1) * ((10 ^ 200) * 10 ^ 10)) * (((10 ^ 200) ^ 2) * 10 ^ 100) + 1) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (span s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 3) * 10 ^ 10))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 3) * 10 ^ 10), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 3) * 10 ^ 10))))))
theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, if_neg hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl
theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff
theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)
theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B ((((10 ^ 200) ^ 5) * 10 ^ 20))) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact (Nat.le_trans (BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (2 * (0 + 6)) { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 12 } (BoundCore.R_add s true (s.B (peak - gap / 10)) 1 { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (peak - gap / 10)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_mul s true 2 (0 + 6) { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 6 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_add s true 0 6 { n := 0, b := 0, t := 0, c := 0 } 0 6 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit s 6))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * 10 ^ 99)), t := 0, c := 24 } { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B ((((10 ^ 200) ^ 5) * 10 ^ 20))) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * 10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (((10 ^ 200) ^ 5) * 10 ^ 20))))))
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end

namespace OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore._milestoneProp_8

def H2 : Prop := OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore._milestoneProp_8 → ∃ M : ℕ, 1 ≤ M ∧ ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
