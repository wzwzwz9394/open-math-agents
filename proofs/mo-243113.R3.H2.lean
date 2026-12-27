import OMAReductions.R_mo_243113_R3
open OMA.S_mo_243113 IsLocalRing OMA.R_mo_243113_R3
noncomputable section
namespace LinearClosure

/-!
# Detecting membership at finite height in the limit of complete rings

Credit: @PythonProgrammer77 and Codex (GPT-6).

Truncate the ith stage modulo the (i+1)st power of its maximal ideal.
The modules of projected homogeneous solutions of a finite linear system
stabilize in these Artinian truncations. A diagonal argument followed
by completeness solves the system. Thus finitely generated submodules
are closed.

Now take an arbitrary submodule and a prime P satisfying dP ⊆ I ⊆ P
with d outside P and I finitely generated. Modulo each power of I we
can bound the submodule by a finite one after multiplying by a single
element outside P. Apply closedness and Krull intersection in the
localized quotient. This permits the finite set of vectors used in
each projection to vary freely.
-/

section Bounds

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

/-- Finite approximation relative to the first power of I. -/
lemma once (P : Ideal A) [hp : P.IsPrime] (d : A) (hd : d ∉ P) (I : Ideal A)
    (hi : ∀ c ∈ P, d*c ∈ I) (hI : I.FG)
    (G : Submodule A M) (hg : G.FG) (N : Submodule A M) (incl : I • G ≤ N) :
    ∃ s ∉ P, ∃ F : Submodule A M, F.FG ∧ F ≤ N ∧ ∀ x ∈ G, x ∈ N → s • x ∈ F := by
  classical
  induction G, hg using Submodule.fg_sup_span_induction with
  | bot =>
    exact ⟨1,hp.one_notMem,⊥,Submodule.fg_bot,bot_le,fun x hx _ => by simpa using hx⟩
  | sup U v hu ih =>
    obtain ⟨s,hs,F,hf,hle,ht⟩ := ih ((Submodule.smul_mono le_rfl le_sup_left).trans incl)
    have hv : v ∈ U ⊔ Submodule.span A {v} :=
      (show Submodule.span A {v} ≤ _ from le_sup_right) (Submodule.mem_span_singleton_self _)
    by_cases h : ∃ a ∉ P, ∃ w ∈ U, w + a • v ∈ N
    · obtain ⟨a,ha,w,hw,he⟩ := h
      let y := w + a • v
      refine ⟨s*a,hp.mul_notMem hs ha,F ⊔ Submodule.span A {y},hf.sup
        (Submodule.fg_span_singleton _),sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)),?_⟩
      intro x hx hn
      obtain ⟨u,hu',z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hu'' : a • (u+b • v) - b • y ∈ U := by
        dsimp only [y]
        rw [smul_add,smul_add,smul_comm a b,add_sub_add_right_eq_sub]
        exact U.sub_mem (U.smul_mem a hu') (U.smul_mem b hw)
      have hm := ht _ hu'' (N.sub_mem (N.smul_mem a hn) (N.smul_mem b he))
      rw [smul_sub,← mul_smul,← mul_smul] at hm
      exact Submodule.mem_sup.mpr ⟨_,hm,_,Submodule.mem_span_singleton.mpr
        ⟨s*b,rfl⟩,sub_add_cancel _ _⟩
    · let L := I • (U ⊔ Submodule.span A {v})
      have hl : L.FG := Submodule.FG.smul hI (hu.sup (Submodule.fg_span_singleton _))
      refine ⟨s*d,hp.mul_notMem hs hd,F ⊔ L,hf.sup hl,sup_le hle incl,?_⟩
      intro x hx hn
      obtain ⟨u,hu',z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hb : b ∈ P := by_contra fun e => h ⟨b,e,u,hu',hn⟩
      have hm : d • b • v ∈ L := by
        rw [← mul_smul]
        exact Submodule.smul_mem_smul (hi b hb) hv
      have hdu : d • u ∈ N := by
        have t := N.smul_mem d hn
        rw [smul_add] at t
        exact (N.add_mem_iff_left (incl hm)).mp t
      rw [mul_smul,smul_add,smul_add]
      exact Submodule.mem_sup.mpr ⟨_,ht _ (U.smul_mem d hu') hdu,_,L.smul_mem s hm,rfl⟩

lemma finitePart (F N L : Submodule A M) (hf : F.FG) (hle : F ≤ N ⊔ L) :
    ∃ E : Submodule A M, E.FG ∧ E ≤ N ∧ F ≤ E ⊔ L := by
  classical
  obtain ⟨n,x,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hf
  choose y hy z hz he using fun i => Submodule.mem_sup.mp
    (hle (Submodule.subset_span (Set.mem_range_self (f := x) i)))
  exact ⟨Submodule.span A (Set.range y),Submodule.fg_span (Set.finite_range _),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hy),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      Submodule.mem_sup.mpr ⟨_,Submodule.subset_span (Set.mem_range_self i),_,hz i,he i⟩)⟩

lemma powers (P : Ideal A) [hp : P.IsPrime] (d : A) (hd : d ∉ P) (I : Ideal A)
    (hi : ∀ c ∈ P, d*c ∈ I) (hI : I.FG) (r : ℕ)
    (G : Submodule A M) (hg : G.FG) (N : Submodule A M) (incl : I^r • G ≤ N) :
    ∃ s ∉ P, ∃ F : Submodule A M, F.FG ∧ F ≤ N ∧ ∀ x ∈ G, x ∈ N → s • x ∈ F := by
  induction r generalizing G with
  | zero =>
    rw [pow_zero,one_smul] at incl
    exact ⟨1,hp.one_notMem,G,hg,incl,fun x hx _ => by simpa using hx⟩
  | succ r ih =>
    let L := I • G
    obtain ⟨s,hs,F,hf,hle,ht⟩ := once P d hd I hi hI G hg (N ⊔ L) le_sup_right
    obtain ⟨E,he,hen,hf'⟩ := finitePart F N L hf hle
    rw [pow_succ,Submodule.mul_smul] at incl
    obtain ⟨t,ht',D,hd',hdn,hx⟩ := ih L (Submodule.FG.smul hI hg) incl
    refine ⟨t*s,hp.mul_notMem ht' hs,E ⊔ D,he.sup hd',sup_le hen hdn,?_⟩
    intro x hxg hxn
    obtain ⟨y,hy,z,hz,heq⟩ := Submodule.mem_sup.mp (hf' (ht x hxg (Submodule.mem_sup_left hxn)))
    have hzn : z ∈ N := (N.add_mem_iff_right (hen hy)).mp (heq.symm ▸ N.smul_mem s hxn)
    rw [mul_smul,← heq,smul_add]
    exact Submodule.mem_sup.mpr ⟨_,E.smul_mem t hy,_,hx z hz hzn,rfl⟩
end Bounds
section Diagonal

lemma art {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ) :
    IsArtinianRing (A ⧸ maximalIdeal A ^ (n+1)) := by
  let I := maximalIdeal A ^ (n+1)
  have h : I ≠ ⊤ := (lt_of_le_of_lt (Ideal.pow_le_self (by omega : n+1 ≠ 0))
    (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply (isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr
  refine ⟨n+1,?_⟩
  change maximalIdeal (A ⧸ I) ^ (n+1) = 0
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

variable {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
  {ψ : ∀ i, S (i+1) →+* S i}

lemma lowerMod (hs : ∀ i, Function.Surjective (ψ i))
    (x y : projLimRing S ψ) {i j : ℕ} (hij : i ≤ j) (r : ℕ)
    (h : x.val j - y.val j ∈ maximalIdeal (S j) ^ r) :
    x.val i - y.val i ∈ maximalIdeal (S i) ^ r := by
  induction hij using Nat.decreasingInduction with
  | self => exact h
  | of_succ i _ ih =>
    have t := Ideal.mem_map_of_mem (ψ i) ih
    rwa [map_sub,x.property i,y.property i,Ideal.map_pow,
      map_maximalIdeal_of_surjective _ (hs i)] at t

variable [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]

lemma separated {A : Type} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (x y : A)
    (h : ∀ n : ℕ, x-y ∈ maximalIdeal A ^ n) : x = y := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)]
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
  exact h n

lemma diagonal (hs : ∀ i, Function.Surjective (ψ i))
    (x : ℕ → projLimRing S ψ)
    (step : ∀ i, (x i).val i - (x (i+1)).val i ∈ maximalIdeal (S i) ^ (i+1)) :
    ∃ z : projLimRing S ψ, ∀ j k r : ℕ, j ≤ k → r ≤ k+1 →
      (x k).val j - z.val j ∈ maximalIdeal (S j) ^ r := by
  have chain (j k m r : ℕ) (hj : j ≤ k) (hk : k ≤ m) (hr : r ≤ k+1) :
      (x k).val j - (x m).val j ∈ maximalIdeal (S j) ^ r := by
    induction m, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [← sub_add_sub_cancel _ ((x m).val j)]
      exact add_mem ih (Ideal.pow_le_pow_right (by omega : r ≤ m+1)
        (lowerMod hs _ _ (hj.trans hm) _ (step m)))
  have lim (j : ℕ) : ∃ z : S j, ∀ n : ℕ, (x (j+n)).val j - z ∈ maximalIdeal (S j) ^ n := by
    have c : IsPrecomplete (maximalIdeal (S j)) (S j) := inferInstance
    obtain ⟨v,hv⟩ := c.prec (f := fun n => (x (j+n)).val j) (by
      intro m n h
      rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
      exact chain j (j+m) (j+n) m (by omega) (by omega) (by omega))
    refine ⟨v,fun n => ?_⟩
    simpa only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] using hv n
  choose z hz using lim
  have final (j k r : ℕ) (hj : j ≤ k) (hr : r ≤ k+1) :
      (x k).val j - z j ∈ maximalIdeal (S j) ^ r := by
    rw [← sub_add_sub_cancel _ ((x (j+(k+r))).val j)]
    exact add_mem (chain _ _ _ _ hj (by omega) hr)
      (Ideal.pow_le_pow_right (by omega : r ≤ k+r) (hz j _))
  refine ⟨⟨z,fun i => separated _ _ (fun n => ?_)⟩,final⟩
  let k := i+1+n
  have h := Ideal.mem_map_of_mem (ψ i) (final (i+1) k n (by omega) (by omega))
  rw [map_sub,(x k).property i,Ideal.map_pow,map_maximalIdeal_of_surjective _ (hs i)] at h
  have t := sub_mem (final i k n (by omega) (by omega)) h
  rwa [sub_sub_sub_cancel_left] at t

end Diagonal
section Systems

/-- Stabilization in the Artinian quotient of the coordinate ring.
Use the images of the homogeneous solution modules, then translate
by a particular solution of the inhomogeneous problem. -/
lemma stable {A B : Type} [CommRing A] [CommRing B] [IsArtinianRing B]
    {k : ℕ} (p : A →+* B) (hp : Function.Surjective p)
    (K : ℕ → Submodule A (Fin k → A)) (h : Antitone K) :
    ∃ i, ∀ j ≥ i, ∀ x ∈ K i, ∃ y ∈ K j, ∀ l, p (x l) = p (y l) := by
  let F (i : ℕ) : Submodule B (Fin k → B) := {
    carrier := {v | ∃ x ∈ K i, ∀ l, v l = p (x l)}
    zero_mem' := ⟨0,(K i).zero_mem,fun _ => (map_zero p).symm⟩
    add_mem' := by
      rintro _ _ ⟨a,ha,e⟩ ⟨b,hb,d⟩
      exact ⟨a+b,(K i).add_mem ha hb,fun l => by simp [e,d]⟩
    smul_mem' := by
      rintro c _ ⟨a,ha,e⟩
      obtain ⟨r,rfl⟩ := hp c
      exact ⟨r • a,(K i).smul_mem r ha,fun l => by simp [e]⟩ }
  have mono : Antitone F := by
    intro i j hij
    rintro x ⟨a,ha,e⟩
    exact ⟨a,h hij ha,e⟩
  obtain ⟨i,hi⟩ := IsArtinian.monotone_stabilizes (R := B) (M := Fin k → B)
    ⟨fun i => OrderDual.toDual (F i),fun _ _ hij => mono hij⟩
  refine ⟨i,fun j hj x hx => ?_⟩
  have e : F i = F j := hi j hj
  have mem : (fun l => p (x l)) ∈ F j := e ▸ (show (fun l => p (x l)) ∈ F i from ⟨x,hx,fun _ => rfl⟩)
  exact mem

variable {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
  [∀ i, IsNoetherianRing (S i)] [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
  {ψ : ∀ i, S (i+1) →+* S i}

lemma solve (hs : ∀ i, Function.Surjective (ψ i)) {n k : ℕ}
    (v : Fin k → Fin n → projLimRing S ψ) (b : Fin n → projLimRing S ψ)
    (h : ∀ j : ℕ, ∃ y : Fin k → projLimRing S ψ, ∀ l,
      ((∑ t, y t • v t : Fin n → projLimRing S ψ) l).val j = (b l).val j) :
    ∃ y : Fin k → projLimRing S ψ, ∑ t, y t • v t = b := by
  classical
  let A := projLimRing S ψ
  let L : (Fin k → A) →ₗ[A] (Fin n → A) := {
    toFun := fun x => ∑ t, x t • v t
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  let K (i : ℕ) : Submodule A (Fin k → A) := {
    carrier := {x | ∀ l, (L x l).val i = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy l
      rw [map_add]
      change (L x l).val i + (L y l).val i = 0
      rw [hx,hy,add_zero]
    smul_mem' := by
      intro a x hx l
      rw [map_smul]
      change a.val i * (L x l).val i = 0
      rw [hx,mul_zero] }
  have mono : Antitone K := by
    intro i j hij x hx l
    exact Relations.lower (x := L x l) (y := 0) hij (hx l)
  let p (i : ℕ) := (Ideal.Quotient.mk (maximalIdeal (S i) ^ (i+1))).comp
    ((Pi.evalRingHom S i).comp (projLimRing S ψ).subtype)
  have hs' (i : ℕ) : Function.Surjective (p i) :=
    Ideal.Quotient.mk_surjective.comp (Relations.onto hs i)
  have art' (i : ℕ) : IsArtinianRing (S i ⧸ maximalIdeal (S i) ^ (i+1)) := art i
  choose c hc using fun i => stable (p i) (hs' i) K mono
  let W (i : ℕ) (x : Fin k → A) := ∀ l, (L x l).val (max i (c i)) = (b l).val (max i (c i))
  have start : ∃ x, W 0 x := h _
  have next (i : ℕ) (x : Fin k → A) (hx : W i x) :
      ∃ y, W (i+1) y ∧ ∀ l, p i (x l) = p i (y l) := by
    let r := max (c i) (max (i+1) (c (i+1)))
    obtain ⟨u,hu⟩ := h r
    change ∀ l, (L u l).val r = (b l).val r at hu
    have e : x-u ∈ K (c i) := by
      intro l
      rw [map_sub]
      change (L x l).val (c i) - (L u l).val (c i) = 0
      rw [Relations.lower (x := L x l) (y := b l) (le_max_right i _) (hx l),
        Relations.lower (x := L u l) (y := b l) (le_max_left _ _) (hu l),sub_self]
    obtain ⟨z,hz,ez⟩ := hc i r (le_max_left _ _) _ e
    refine ⟨z+u,fun l => ?_,fun l => ?_⟩
    · apply Relations.lower (x := L (z+u) l) (y := b l) (le_max_right (c i) _)
      rw [map_add]
      change (L z l).val r + (L u l).val r = _
      rw [hz l,zero_add,hu]
    · simp only [Pi.add_apply,map_add,← ez,Pi.sub_apply,map_sub,sub_add_cancel]
  let seq : ∀ i, {x // W i x} := Nat.rec ⟨_,start.choose_spec⟩
    (fun i x => ⟨_, (next i x.val x.property).choose_spec.1⟩)
  have agree (l : Fin k) (i : ℕ) :
      ((seq i).val l).val i - ((seq (i+1)).val l).val i ∈ maximalIdeal (S i) ^ (i+1) :=
    Ideal.Quotient.eq.mp ((next i _ (seq i).property).choose_spec.2 l)
  choose y hy using fun l => diagonal hs (fun i => (seq i).val l) (agree l)
  refine ⟨y,funext fun l => Subtype.ext (funext fun j => separated _ _ (fun r => ?_))⟩
  let i := max r j
  have ji : j ≤ i := le_max_right _ _
  have e := Relations.lower (x := L (seq i).val l) (y := b l)
    (ji.trans (le_max_left _ (c i))) ((seq i).property l)
  change (L y l).val j - (b l).val j ∈ _
  rw [← e]
  have calcL (x : Fin k → A) : (L x l).val j = ∑ t, (x t).val j * (v t l).val j := by
    dsimp only [L,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Finset.sum_apply]
    exact Relations.dot x (fun t => v t l) j
  rw [calcL,calcL,← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro t _
  rw [← sub_mul]
  exact Ideal.mul_mem_right _ _ (by
    rw [← neg_sub]
    exact neg_mem (hy t j i r ji (by dsimp [i];omega)))

end Systems
section Separation

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Krull intersection after localization, allowing the denominator
to vary with the order of approximation. -/
lemma separate (P : Ideal A) [P.IsPrime] [IsNoetherianRing (Localization.AtPrime P)]
    (N : Submodule A M) (x : M)
    (h : ∀ n : ℕ, ∃ s ∉ P, s • x ∈ N ⊔ P ^ n • (⊤ : Submodule A M)) :
    ∃ s ∉ P, s • x ∈ N := by
  let B := Localization.AtPrime P
  let W := LocalizedModule P.primeCompl (M ⧸ N)
  let f : M →ₗ[A] W := (LocalizedModule.mkLinearMap P.primeCompl (M ⧸ N)).comp N.mkQ
  have hv : f x ∈ (⨅ n : ℕ, (maximalIdeal B)^n • (⊤ : Submodule B W)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    obtain ⟨s,hs,hm⟩ := h n
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hm
    refine (IsLocalization.smul_mem_iff (R' := B) (s := (⟨s,hs⟩ : P.primeCompl))).mp ?_
    have he : f y = 0 := by
      have : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hy
      simp only [f,LinearMap.comp_apply,this,map_zero]
    change s • f x ∈ _
    rw [← map_smul,← e,map_add,he,zero_add]
    refine Submodule.smul_induction_on (p := fun u => f u ∈ (maximalIdeal B)^n • (⊤ : Submodule B W)) hz ?_ ?_
    · intro a ha u _
      rw [map_smul,← IsScalarTower.algebraMap_smul B a (f u)]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B,← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ha
    · intro a b ha hb; rw [map_add];exact add_mem ha hb
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _
    (IsLocalRing.maximalIdeal.isMaximal B).ne_top,Submodule.mem_bot] at hv
  let g := LocalizedModule.mkLinearMap P.primeCompl (M ⧸ N)
  have eq : g (N.mkQ x) = g 0 := hv.trans (map_zero g).symm
  obtain ⟨s,he⟩ := (IsLocalizedModule.eq_iff_exists P.primeCompl g).mp eq
  rw [smul_zero,Submonoid.smul_def,← map_smul] at he
  exact ⟨s.val,s.property,(Submodule.Quotient.mk_eq_zero N).mp he⟩

end Separation

lemma closedFG {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsNoetherianRing (S i)] [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    {ψ : ∀ i, S (i+1) →+* S i} (hs : ∀ i, Function.Surjective (ψ i))
    {n : ℕ} (F : Submodule (projLimRing S ψ) (Fin n → projLimRing S ψ))
    (hf : F.FG) (x : Fin n → projLimRing S ψ)
    (h : ∀ i : ℕ, ∃ y ∈ F, ∀ l, (y l).val i = (x l).val i) :
    x ∈ F := by
  obtain ⟨k,v,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hf
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  apply solve hs
  intro i
  obtain ⟨y,hy,he⟩ := h i
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  exact ⟨c,he⟩

lemma finiteSpan {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {V : Set M} {x : M} (hx : x ∈ Submodule.span A V) :
    ∃ (k : ℕ) (u : Fin k → M) (y : Fin k → A), (∀ t, u t ∈ V) ∧ ∑ t, y t • u t = x := by
  classical
  obtain ⟨F,hf,h⟩ := Submodule.mem_span_finite_of_mem_span hx
  let u (t : Fin F.card) : M := (F.equivFin.symm t).val
  have heq : (F : Set M) = Set.range u := by
    ext z
    refine ⟨fun hz => ⟨F.equivFin ⟨z,hz⟩,by simp [u]⟩,?_⟩
    rintro ⟨i,rfl⟩
    exact (F.equivFin.symm i).property
  rw [heq] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  exact ⟨_,u,c,fun i => hf (F.equivFin.symm i).property,hc⟩

/-- Local closedness for a possibly infinitely generated submodule. -/
theorem membership : H2 := by
  classical
  intro S _ _ _ ψ hs P _ _ _ hd n V x hx
  obtain ⟨d,hd,I,hi,hip,hdi⟩ := hd
  let A := projLimRing S ψ
  let M := Fin n → A
  let N := Submodule.span A V
  have approx (i : ℕ) : ∃ z ∈ N, ∀ l, (z l).val i = (x l).val i := by
    obtain ⟨k,u,y,hu,hy⟩ := hx i
    choose w hw using fun t => Relations.onto hs i (y t)
    change ∀ t, (w t).val i = y t at hw
    refine ⟨∑ t, w t • u t,N.sum_mem (fun t _ => N.smul_mem _
      (Submodule.subset_span (hu t))), fun l => ?_⟩
    rw [Finset.sum_apply]
    change (∑ t, w t * u t l : A).val i = _
    rw [Relations.dot w (fun t => u t l)]
    simpa only [hw,mul_comm] using (hy l).symm
  have hv : ∃ s ∉ P, s • x ∈ N := by
    apply separate P
    intro r
    let G : Submodule A M := ⊤
    let L := N ⊔ I^r • G
    obtain ⟨s,hs',F,hf,hfl,e⟩ := powers P d hd I hdi hi r G Module.Finite.fg_top L le_sup_right
    refine ⟨s,hs',?_⟩
    apply (hfl.trans (sup_le_sup_left (Submodule.smul_mono (Ideal.pow_right_mono hip r) le_rfl) N))
    refine closedFG hs F hf (s • x) ?_
    intro i
    obtain ⟨z,hz,he⟩ := approx i
    refine ⟨s • z,e z Submodule.mem_top (Submodule.mem_sup_left hz),fun l => ?_⟩
    change s.val i * (z l).val i = s.val i * (x l).val i
    rw [he]
  obtain ⟨s,hs',he⟩ := hv
  obtain ⟨k,u,y,hu,hy⟩ := finiteSpan he
  refine ⟨s,hs',k,u,y,hu,fun l => ?_⟩
  have e := congrFun hy l
  rw [Finset.sum_apply] at e
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using e.symm

end LinearClosure
end

theorem OMA.solution : OMA.R_mo_243113_R3.H2 := by
  exact LinearClosure.membership
