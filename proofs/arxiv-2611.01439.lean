import OMAStatements.S_arxiv_2611_01439

/-!
# Parameters are Q-sequences

The upper bound adds monomials in descending degree. For the lower bound
we extend filtrations along ring maps and pass to domains. The positive
characteristic argument compares Frobenius powers with growth along a
chain of primes. Equal characteristic zero uses finite specialization
with Weierstrass preparation.

For mixed characteristic we work with ordinary lengths in finite modules.
After choosing a coefficient ring and parameters, we construct extensions
by monic equations that preserve the Frobenius isomorphism modulo roots
of p. Scalar descent in a tensor square gives a common multiplier for a
finite set of generators. The finite approximations carry scaled
multiplicative maps. Their translation modules admit quantitative
regularity estimates, transferable between systems of parameters.
Comparing lengths of images under powers of the multiplier gives the
sharp bound. The last sections construct the base tower and handle
arbitrary residue fields.

Motivation and background include Hochster and Strahan on Q-sequences,
Hochster and Huneke on quasilength, Bhatt and Scholze on prismatic
cohomology, Cai, Lee, Ma, Schwede and Tucker on normalized length, and
the proof of Lech's conjecture by OpenAI. The Witt vector lift adapts
the ghost-component method of Mathlib's Fontaine theta construction.
-/

namespace OMA.S_arxiv_2611_01439

variable {R : Type*} [CommRing R]
open IsLocalRing

noncomputable def len (J : Ideal R) := Module.length R (R ⧸ J)

lemma len_anti {J K : Ideal R} (h : J ≤ K) : len K ≤ len J :=
  Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

lemma len_step (J : Ideal R) (a : R) :
    ∃ K : Ideal R, (∀ c, c ∈ K ↔ a*c ∈ J) ∧ len J = len K + len (J ⊔ Ideal.span {a}) := by
  let L := J ⊔ Ideal.span {a}
  have jl : J ≤ L := le_sup_left
  let u : R →ₗ[R] (R ⧸ J) := J.mkQ.comp (LinearMap.mul R R a)
  let g := Submodule.factor jl
  have hu : ∀ c, u c = J.mkQ (a*c) := fun _ => rfl
  have ex : Function.Exact u g := by
    intro q
    obtain ⟨b,rfl⟩ := J.mkQ_surjective q
    change Submodule.factor jl (J.mkQ b) = 0 ↔ ∃ y, u y = J.mkQ b
    rw [Submodule.factor_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hb
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hz
      have zy : J.mkQ y = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hy
      exact ⟨c,by rw [hu,map_add,zy,zero_add]⟩
    · rintro ⟨b',h⟩
      have hh : L.mkQ b = 0 := by
        rw [←Submodule.factor_mk jl,←h,hu,Submodule.factor_mk,Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      exact (Submodule.Quotient.mk_eq_zero _).mp hh
  refine ⟨u.ker, fun c => ?_,?_⟩
  · rw [LinearMap.mem_ker,hu,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  · change Module.length R (R ⧸ J) = Module.length R (R ⧸ u.ker) + _
    rw [Module.length_eq_add_of_exact g.ker.subtype g (Submodule.subtype_injective _)
      (Submodule.factor_surjective jl) (LinearMap.exact_subtype_ker_map g),LinearMap.exact_iff.mp ex,
      u.quotKerEquivRange.length_eq]
    rfl

variable [IsLocalRing R] [IsNoetherianRing R]
lemma len_finite (J : Ideal R) (hJ : J.radical = maximalIdeal R) : len J ≠ ⊤ := by
  have hj : J ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (by simp [←hJ,h])
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hj
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (R ⧸ J) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal,
      ←map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := J)), ← hJ,
      Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]),Ideal.map_quotient_self]
    exact IsNoetherianRing.isNilpotent_nilradical _
  unfold len
  rw [Module.length_eq_of_surjective (R := R ⧸ J) (S := R) (M := R ⧸ J)
    Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

omit [IsLocalRing R] in
lemma grow_step (I P Q : Ideal R) (hp : P.IsPrime) (hlt : P < Q) :
    ∃ k : ℕ, ∀ n : ℕ, len (P ⊔ I ^ n) + len (Q ⊔ I ^ n) ≤ len (P ⊔ I ^ (n+k)) := by
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (show (P : Set R) ⊂ Q from hlt)
  let U := P ⊔ Ideal.span {x}
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul U
  refine ⟨k, fun n => ?_⟩
  obtain ⟨K,hm,e⟩ := len_step (P ⊔ I ^ (n+k)) x
  rw [e]
  apply add_le_add
  · apply len_anti
    intro z hz
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp ((hm z).mp hz)
    have hb' : b ∈ U := by
      have h : a+b ∈ U := eq.symm ▸ (show x*z ∈ U from
        Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
      exact (U.add_mem_iff_right (Submodule.mem_sup_left ha)).mp h
    have h := hk (n+k) (by omega)
    simp only [Ideal.smul_eq_mul,Ideal.mul_top,Nat.add_sub_cancel] at h
    have hu : b ∈ I ^ n * U := (show I^(n+k) ⊓ U ≤ I^n * U from
      h.le.trans (Ideal.mul_le.mpr fun r hr s hs => Ideal.mul_mem_mul hr hs.2)) ⟨hb,hb'⟩
    rw [show U = P ⊔ Ideal.span {x} from rfl, Ideal.mul_sup] at hu
    obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_mul_span_singleton.mp hd
    have hv : x * (z-w) ∈ P := by
      rw [mul_sub, ←eq, mul_comm x w, ←add_assoc,add_sub_cancel_right]
      exact P.add_mem ha (Ideal.mul_le_right hc)
    have hz' := (hp.mem_or_mem hv).resolve_left hx'
    exact Submodule.mem_sup.mpr ⟨z-w,hz',w,hw,sub_add_cancel _ _⟩
  · apply len_anti
    exact sup_le (sup_le (hlt.le.trans le_sup_left)
      ((Ideal.pow_le_pow_right (Nat.le_add_right _ _)).trans le_sup_right))
      ((Q.span_singleton_le_iff_mem.mpr hx).trans le_sup_left)
lemma along_chain (I : Ideal R) (hi : I ≤ maximalIdeal R) (d : ℕ)
    (p : Fin (d+1) → PrimeSpectrum R) (hp : StrictMono p) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n →
      (n : ℕ∞)^d ≤ len ((p 0).asIdeal ⊔ I^(k*n)) := by
  induction d with
  | zero =>
    refine ⟨1,by decide,fun n hn => ?_⟩
    rw [one_mul,pow_zero]
    have le : (p 0).asIdeal ⊔ I^n ≤ maximalIdeal R :=
      sup_le (le_maximalIdeal (p 0).isPrime.ne_top) ((Ideal.pow_le_self hn.ne').trans hi)
    have : Nontrivial (R ⧸ ((p 0).asIdeal ⊔ I^n)) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top le)
    exact Order.one_le_iff_pos.mpr Module.length_pos
  | succ d ih =>
    let P := (p 0).asIdeal
    let Q := (p (Fin.succ (0 : Fin (d+1)))).asIdeal
    have lt : P < Q := hp (show (0 : Fin (d+2)) < Fin.succ (0 : Fin (d+1)) by simp)
    obtain ⟨k,hk⟩ := grow_step I P Q (p 0).isPrime lt
    obtain ⟨l,hl,u⟩ := ih (fun i => p i.succ) (fun _ _ h => hp (Fin.succ_lt_succ_iff.mpr h))
    refine ⟨l+k,by omega,fun n hn => ?_⟩
    have a (r : ℕ) : (r : ℕ∞) * n^d ≤ len (P ⊔ I^(l*n+k*r)) := by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Nat.cast_succ, add_mul,one_mul,Nat.mul_succ,←add_assoc]
        exact (add_le_add ihr ((u n hn).trans (len_anti
          (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_add_right _ _)) Q)))).trans
          (hk _)
    rw [add_mul,pow_succ']
    exact a n

lemma grow (I : Ideal R) (hi : I ≤ maximalIdeal R) (d : ℕ)
    (hd : (d : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → (n : ℕ∞)^d ≤ len (I^(k*n)) := by
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp hd
  subst d
  obtain ⟨k,hk,u⟩ := along_chain I hi _ p p.strictMono
  exact ⟨k,hk,fun n hn => (u n hn).trans (len_anti le_sup_right)⟩
variable {R : Type*} [CommRing R] {d t m : ℕ} (x : Fin d → R)

private def mon (a : Fin d → Fin t) : R := ∏ i, x i ^ (a i).val

private lemma raise_mon (A : Finset (Fin d → Fin t)) (a : Fin d → Fin t)
    (hm : ∀ b ∈ A, ∑ i, (b i).val ≤ ∑ i, (a i).val)
    (J : Ideal R) (powers : ∀ i, x i ^ t ∈ J)
    (done : ∀ b, b ∉ A → mon x b ∈ J) (k : Fin d) :
    x k * mon x a ∈ J := by
  classical
  have e (b : Fin d → Fin t) :
      mon x b = x k ^ (b k).val *
        ∏ i ∈ Finset.univ.erase k, x i ^ (b i).val :=
    (Finset.mul_prod_erase _ (fun i => x i ^ (b i).val) (Finset.mem_univ k)).symm
  rw [e, ← mul_assoc, ← pow_succ']
  by_cases lt : (a k).val + 1 < t
  · let b := Function.update a k (⟨_,lt⟩ : Fin t)
    have he : (b k).val = (a k).val + 1 := by simp [b]
    have hout : b ∉ A := by
      intro hb
      apply not_lt_of_ge (hm b hb)
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k,Finset.mem_univ _,by omega⟩
      by_cases h : i = k
      · subst i; omega
      · simp [b,h]
    have p := done b hout
    rw [e,he] at p
    convert p using 2
    apply Finset.prod_congr rfl
    intro i hi
    simp [b,(Finset.mem_erase.mp hi).1]
  · rw [show (a k).val + 1 = t by omega]
    exact J.mul_mem_right _ (powers k)

private def Steps (J : Ideal R) (n : ℕ) : Prop :=
  ∃ F : Fin (n+1) → Ideal R, F 0 = J ∧ F (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, ∃ a : R, F i.succ = F i.castSucc ⊔ Ideal.span {a} ∧
      ∀ k, x k * a ∈ F i.castSucc

private lemma prepend_step (J : Ideal R) (a : R) (h : ∀ k, x k * a ∈ J)
    (p : Steps x (J ⊔ Ideal.span {a}) m) : Steps x J (m+1) := by
  obtain ⟨F,f0,fl,s⟩ := p
  let G : Fin (m+1+1) → Ideal R := Fin.cases J F
  refine ⟨G, rfl, ?_, ?_⟩
  · simp only [G,← Fin.succ_last,Fin.cases_succ,fl]
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨a,by simpa only [G,Fin.castSucc_zero,Fin.cases_zero,Fin.cases_succ] using f0,by simpa [G] using h⟩
    | succ i => simpa only [G,Fin.castSucc_succ,Fin.cases_succ] using s i

private lemma complete_steps (ht : 0 < t) (A : Finset (Fin d → Fin t))
    (J : Ideal R) (powers : ∀ i, x i ^ t ∈ J)
    (done : ∀ b, b ∉ A → mon x b ∈ J) : Steps x J A.card := by
  classical
  induction A using Finset.strongInductionOn generalizing J with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image A (fun b => ∑ i, (b i).val) ne
      rw [← Finset.card_erase_add_one ha]
      apply prepend_step x J (mon x a) (raise_mon x A a hm J powers done)
      refine ih _ (Finset.erase_ssubset ha) _ (fun i => Submodule.mem_sup_left (powers i)) ?_
      intro b hb
      by_cases eq : b = a
      · subst b
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (done b fun h => hb (Finset.mem_erase.mpr ⟨eq,h⟩))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ne
      have h1 : (1 : R) ∈ J := by simpa [mon] using done (fun _ => ⟨0,ht⟩) (by simp)
      exact ⟨fun _ => J,rfl,top_unique (fun y _ => by simpa using J.mul_mem_left y h1),fun i => Fin.elim0 i⟩

theorem filtration_upper (ht : 0 < t) : HasFiltration x t (t^d) := by
  classical
  have q := complete_steps x ht Finset.univ
    (Ideal.span (Set.range fun i => x i ^ t))
    (fun i => Ideal.subset_span (Set.mem_range_self i)) (by simp)
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at q
  exact q

theorem filtration_map {S : Type*} [CommRing S] (g : R →+* S)
    (q : HasFiltration x t m) : HasFiltration (g ∘ x) t m := by
  obtain ⟨J,h0,hl,hs⟩ := q
  refine ⟨fun i => (J i).map g, ?_, ?_, ?_⟩
  · dsimp only
    rw [h0,Ideal.map_span,← Set.range_comp]
    simp [Function.comp_def]
  · simp only [hl,Ideal.map_top]
  · intro i
    obtain ⟨a,ha,he⟩ := hs i
    refine ⟨g a, ?_, fun k => ?_⟩
    · simp only [ha,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    · simpa only [map_mul,Function.comp_apply] using Ideal.mem_map_of_mem g (he k)
variable {d m n : ℕ} (x : Fin d → R)
def box (q : ℕ) : Ideal R := Ideal.span (Set.range fun i => x i ^ q)

lemma box_one : box x 1 = Ideal.span (Set.range x) := by simp [box]
lemma box_mul (a b : ℕ) : box x (a*b) = box (fun i => x i ^ a) b := by simp [box,pow_mul]
lemma box_le {a b : ℕ} (hab : a ≤ b) : box x b ≤ box x a := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Ideal.mem_of_dvd _ (pow_dvd_pow (x i) hab) (Ideal.subset_span (Set.mem_range_self i))
lemma box_power (n : ℕ) : box x n ≤ (Ideal.span (Set.range x)) ^ n := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n

lemma filtration_len (h : HasFiltration x n m) :
    len (box x n) ≤ m * len (box x 1) := by
  obtain ⟨J,h0,hl,hs⟩ := h
  have bound (i : Fin (m+1)) :
      len (box x n) ≤ i.val * len (box x 1) + len (J i) := by
    induction i using Fin.induction with
    | zero => simp [h0,box]
    | succ i ih =>
      obtain ⟨a,ha,hg⟩ := hs i
      obtain ⟨K,hk,he⟩ := len_step (J i.castSucc) a
      have le : box x 1 ≤ K := by
        rw [box_one]
        apply Ideal.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact (hk _).mpr (by rw [mul_comm];exact hg j)
      rw [he,Fin.val_castSucc] at ih
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc,ha]
      exact ih.trans (add_le_add le_rfl (add_le_add (len_anti le) le_rfl))
  have htop : len (⊤ : Ideal R) = 0 := Module.length_eq_zero
  simpa only [Fin.val_last,hl,htop,add_zero] using bound (Fin.last m)

lemma unscaled_len {a b : ℕ} (hb : 0 < b) :
    len (box x (a*b)) ≤ (b:ℕ∞)^d * len (box x a) := by
  rw [box_mul]
  simpa only [pow_one,Nat.cast_pow,box] using
    filtration_len (fun i => x i ^ a) (filtration_upper _ hb)

variable [IsLocalRing R] [IsNoetherianRing R]

lemma mul_finite (n : ℕ) {a : ℕ∞} (h : a ≠ ⊤) : (n : ℕ∞) * a ≠ ⊤ := by
  rw [← ENat.natCast_toNat h,← Nat.cast_mul];exact ENat.natCast_ne_top _

variable (hr : (Ideal.span (Set.range x)).radical = maximalIdeal R)
noncomputable def size (a : ℕ) := (len (box x a)).toNat

include hr in
lemma box_fin {a : ℕ} (ha : 0 < a) : len (box x a) ≠ ⊤ := by
  have h : len (box x 1) ≠ ⊤ := by rw [box_one];exact len_finite _ hr
  have e := unscaled_len x (a:=1) ha
  rw [one_mul] at e
  exact ne_top_of_le_ne_top (by rw [←Nat.cast_pow];exact mul_finite _ h) e

include hr in
lemma size_bound {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (le : u ≤ a*b) :
    size x u ≤ b^d * size x a := by
  have f := unscaled_len x (a:=a) hb
  have h := (len_anti (box_le x le)).trans f
  have hf : (b:ℕ∞)^d * len (box x a) ≠ ⊤ := by
    rw [← Nat.cast_pow]
    exact mul_finite _ (box_fin x hr ha)
  rw [← Nat.cast_pow] at h hf
  simpa only [size,box,ENat.toNat_mul,ENat.toNat_natCast] using ENat.toNat_le_toNat h hf

include hr in
lemma size_pos (hd : (d : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → n^d ≤ k^d * size x n := by
  obtain ⟨k,hk,z⟩ := grow _ (Ideal.le_radical.trans hr.le) d hd
  refine ⟨k,hk,fun n hn => ?_⟩
  have h := (z n hn).trans (len_anti (box_power x _))
  rw [←Nat.cast_pow] at h
  have h' := ENat.toNat_le_toNat h (box_fin x hr (Nat.mul_pos hk hn))
  rw [ENat.toNat_natCast] at h'
  exact h'.trans (size_bound x hr hn hk (Nat.mul_comm k n).le)

include hr in
lemma size_scaled {a n m : ℕ} (ha : 0 < a)
    (h : HasFiltration (fun i => x i ^ a) n m) :
    size x (a*n) ≤ m * size x a := by
  have u := filtration_len _ h
  rw [box_one, ← box_mul] at u
  simpa only [size,box,ENat.toNat_mul,ENat.toNat_natCast] using
    ENat.toNat_le_toNat u (mul_finite m (box_fin x hr ha))

open Filter Topology
lemma asym_bound (N : ℕ → ℕ) (d t m : ℕ)
    (upper : ∀ a b u : ℕ, 0 < a → 0 < b → u ≤ a*b → N u ≤ b^d * N a)
    (lower : ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → n^d ≤ k^d * N n)
    (scale : ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ N (q*t) ≤ m * N q) (ht : 0 < t) :
    t^d ≤ m := by
  obtain ⟨k,hk,low⟩ := lower
  let f (n : ℕ+) := (N n : ℝ) / (n.val:ℝ)^d
  let r := ⨅ n, f n
  have lk (n : ℕ+) : (1:ℝ)/(k:ℝ)^d ≤ f n := by
    have np : 0 < (n.val:ℝ) := by exact_mod_cast n.property
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_comm (N n:ℝ)]
    exact_mod_cast low n n.property
  have rp : 0 < r := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/(k:ℝ)^d) (le_ciInf lk)
  have lb (u : ℕ) (hu : 0 < u) : r * (u:ℝ)^d ≤ N u := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (u:ℝ)^d)).mp
    exact ciInf_le (show BddBelow (Set.range f) from ⟨_,Set.forall_mem_range.mpr lk⟩) ⟨u,hu⟩
  have basic (a : ℕ+) : r * (t:ℝ)^d ≤ m * f a := by
    have ap : 0 < (a.val:ℝ) := by exact_mod_cast a.property
    have tend : Tendsto (fun q : ℕ => (m:ℝ) * (1 + (a.val:ℝ) / q)^d * f a) atTop
        (𝓝 ((m:ℝ) * f a)) := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (a.val:ℝ)
      simpa using ((tendsto_const_nhds (x := (m:ℝ))).mul
        ((tendsto_const_nhds (x := (1:ℝ))).add h |>.pow d)).mul_const (f a)
    by_contra! hf
    obtain ⟨M,hM⟩ := eventually_atTop.1 (tend.eventually (gt_mem_nhds hf))
    obtain ⟨q,hq,s⟩ := scale (M+1)
    have qp : 0 < q := by omega
    let b : ℕ := q / a.val + 1
    have lo : q ≤ a.val * b := (Nat.lt_mul_div_succ q a.property).le
    have hi : a.val * b ≤ q + a.val := by
      unfold b;rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le q a.val) _
    have hi' : (b:ℝ) ≤ ((q:ℝ)+a.val)/a.val := by
      apply (le_div_iff₀ ap).mpr
      rw [mul_comm]
      exact_mod_cast hi
    apply (hM q (by omega)).not_ge
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (q:ℝ)^d)
    calc
      _ = r * (↑(q*t):ℝ)^d := by rw [Nat.cast_mul,mul_pow];ring
      _ ≤ N (q*t) := lb _ (Nat.mul_pos qp ht)
      _ ≤ (m:ℝ) * ((b:ℝ)^d * (N a:ℝ)) := by
        exact_mod_cast
        s.trans (Nat.mul_le_mul_left m (upper _ _ _ a.property (Nat.succ_pos _) lo))
      _ ≤ (m:ℝ) * ((((q:ℝ)+a.val)/a.val)^d * (N a:ℝ)) := by gcongr
      _ = _ := by
        dsimp [f]
        rw [show (1:ℝ) + a.val/q = (q+a.val:ℝ)/q by field_simp]
        rw [div_pow,div_pow]
        field_simp
  have mp : 0 < (m:ℝ) := by
    have h := (show 0 < r*(t:ℝ)^d by positivity).trans_le (basic 1)
    by_contra! hn
    exact (not_le.mpr h) (mul_nonpos_of_nonpos_of_nonneg hn (by unfold f;positivity))
  have h : r * (t:ℝ)^d / m ≤ r := le_ciInf fun n =>
    (div_le_iff₀ mp).mpr (by rw [mul_comm (f n)];exact basic n)
  have e := le_of_mul_le_mul_left ((div_le_iff₀ mp).mp h) rp
  exact_mod_cast e

include hr in
theorem from_scales (hd : (d : WithBot ℕ∞) ≤ ringKrullDim R)
    {t m : ℕ} (ht : 0 < t)
    (hs : ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ HasFiltration (fun i => x i ^ q) t m) :
    t^d ≤ m := by
  apply asym_bound (size x) d t m (fun _ _ _ => size_bound x hr) (size_pos x hr hd) _ ht
  intro M
  obtain ⟨q,hq,h⟩ := hs (M+1)
  exact ⟨q,by omega,size_scaled x hr (by omega : 0 < q) h⟩

include hr in
theorem prime_case (hd : (d : WithBot ℕ∞) ≤ ringKrullDim R)
    (p : ℕ) [ExpChar R p] (hp : 1 < p) {t : ℕ} (ht : 0 < t) :
    IsLeast {m | HasFiltration x t m} (t^d) := by
  refine ⟨filtration_upper x ht, fun m hm => from_scales x hr hd ht ?_⟩
  intro M
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hp).eventually (eventually_ge_atTop M)
    |>.exists
  refine ⟨p^n,hn,?_⟩
  simpa only [Function.comp_def,iterateFrobenius_def] using
    filtration_map x (iterateFrobenius R p n) hm

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem bottom_dim (p : Fin (d+1) → PrimeSpectrum R) (h : StrictMono p) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ (p 0).asIdeal) := by
  let P := (p 0).asIdeal
  let f := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have bot (i : Fin (d+1)) : RingHom.ker f ≤ (p i).asIdeal := by
    rw [show RingHom.ker f = P from Ideal.mk_ker]
    exact h.monotone (Fin.zero_le i)
  let q (i : Fin (d+1)) : PrimeSpectrum (R ⧸ P) :=
    ⟨Ideal.map f (p i).asIdeal, Ideal.map_isPrime_of_surjective hf (bot i)⟩
  have e (i : Fin (d+1)) : Ideal.comap f (q i).asIdeal = (p i).asIdeal :=
    (Ideal.comap_map_of_surjective' f hf _).trans (sup_eq_left.mpr (bot i))
  have hq : StrictMono q := by
    intro i j u
    refine lt_of_le_not_ge (Ideal.map_mono (show (p i).asIdeal ≤ (p j).asIdeal from (h u).le)) ?_
    intro hh
    apply (h u).not_ge
    change (p j).asIdeal ≤ (p i).asIdeal
    rw [←e i, ←e j]
    exact Ideal.comap_mono (show (q j).asIdeal ≤ (q i).asIdeal from hh)
  exact Order.le_krullDim_iff.mpr ⟨LTSeries.mk d q hq,rfl⟩

include hr in
omit [IsNoetherianRing R] in
lemma rad_image {S : Type*} [CommRing S] [IsLocalRing S] (f : R →+* S)
    (hf : Function.Surjective f) :
    (Ideal.span (Set.range (f ∘ x))).radical = maximalIdeal S := by
  have := IsLocalHom.of_surjective f hf
  rw [Set.range_comp,←Ideal.map_span]
  apply le_antisymm
  · have e : Ideal.map f (Ideal.span (Set.range x)) ≤ maximalIdeal S := by
      rw [←map_maximalIdeal_of_surjective f hf]
      exact Ideal.map_mono (Ideal.le_radical.trans hr.le)
    exact (Ideal.radical_mono e).trans (maximalIdeal.isMaximal S).isPrime.radical.le
  · rw [←map_maximalIdeal_of_surjective f hf,←hr]
    apply Ideal.map_radical_le

include hr in
theorem nonzero_case (hd : (d : WithBot ℕ∞) ≤ ringKrullDim R)
    (hn : ∃ n : ℕ, 0 < n ∧ (n:R) = 0) {t : ℕ} (ht : 0 < t) :
    IsLeast {m | HasFiltration x t m} (t^d) := by
  obtain ⟨p,e⟩ := Order.le_krullDim_iff.mp hd
  subst d
  let P := (p 0).asIdeal
  let S := R ⧸ P
  let f := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalRing S := IsLocalRing.of_surjective' f hf
  have hp : Nat.Prime (ringChar S) := by
    rcases CharP.char_is_prime_or_zero S (ringChar S) with h|hc
    · exact h
    obtain ⟨n,hn,h⟩ := hn
    have hz : (n:S) = 0 := by rw [←map_natCast f n,h,map_zero]
    have hdv := (ringChar.spec S n).mp hz
    rw [hc,zero_dvd_iff] at hdv
    exact (hn.ne' hdv).elim
  have : ExpChar S (ringChar S) := ExpChar.prime hp
  refine ⟨filtration_upper x ht,fun m h => ?_⟩
  exact (prime_case _ (rad_image x hr f hf) (bottom_dim p p.strictMono)
    (ringChar S) hp.one_lt ht).2 (filtration_map x f h)

section Relative
variable (A : Type*) [CommRing A] {R : Type*} [CommRing R] [Algebra A R]

noncomputable def relLen (J : Ideal R) := Module.length A (R ⧸ J)

lemma rel_anti {J K : Ideal R} (h : J ≤ K) : (relLen A) K ≤ (relLen A) J :=
  Module.length_le_of_surjective ((Submodule.factor h).restrictScalars A) (Submodule.factor_surjective h)

lemma rel_step (J : Ideal R) (a : R) :
    ∃ K : Ideal R, (∀ c, c ∈ K ↔ a*c ∈ J) ∧ (relLen A) J = (relLen A) K + (relLen A) (J ⊔ Ideal.span {a}) := by
  let L := J ⊔ Ideal.span {a}
  have jl : J ≤ L := le_sup_left
  let u : R →ₗ[R] (R ⧸ J) := J.mkQ.comp (LinearMap.mul R R a)
  let g := Submodule.factor jl
  have hu : ∀ c, u c = J.mkQ (a*c) := fun _ => rfl
  have ex : Function.Exact u g := by
    intro q
    obtain ⟨b,rfl⟩ := J.mkQ_surjective q
    change Submodule.factor jl (J.mkQ b) = 0 ↔ ∃ y, u y = J.mkQ b
    rw [Submodule.factor_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hb
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hz
      have zy : J.mkQ y = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hy
      exact ⟨c,by rw [hu,map_add,zy,zero_add]⟩
    · rintro ⟨b',h⟩
      have hh : L.mkQ b = 0 := by
        rw [←Submodule.factor_mk jl,←h,hu,Submodule.factor_mk,Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      exact (Submodule.Quotient.mk_eq_zero _).mp hh
  refine ⟨u.ker, fun c => ?_,?_⟩
  · rw [LinearMap.mem_ker,hu,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  · change Module.length A (R ⧸ J) = Module.length A (R ⧸ u.ker) + _
    rw [Module.length_eq_add_of_exact (g.ker.subtype.restrictScalars A) (g.restrictScalars A) (Submodule.subtype_injective _)
      (Submodule.factor_surjective jl) (LinearMap.exact_subtype_ker_map g),LinearMap.exact_iff.mp ex,
      (u.quotKerEquivRange.restrictScalars A).length_eq]
    rfl

variable {d m n : ℕ} (x : Fin d → R)
lemma rel_filtration (h : HasFiltration x n m) :
    (relLen A) (box x n) ≤ m * (relLen A) (box x 1) := by
  obtain ⟨J,h0,hl,hs⟩ := h
  have bound (i : Fin (m+1)) :
      (relLen A) (box x n) ≤ i.val * (relLen A) (box x 1) + (relLen A) (J i) := by
    induction i using Fin.induction with
    | zero => simp [h0,box]
    | succ i ih =>
      obtain ⟨a,ha,hg⟩ := hs i
      obtain ⟨K,hk,he⟩ := rel_step A (J i.castSucc) a
      have le : box x 1 ≤ K := by
        rw [box_one]
        apply Ideal.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact (hk _).mpr (by rw [mul_comm];exact hg j)
      rw [he,Fin.val_castSucc] at ih
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc,ha]
      exact ih.trans (add_le_add le_rfl (add_le_add (rel_anti A le) le_rfl))
  have htop : (relLen A) (⊤ : Ideal R) = 0 := Module.length_eq_zero
  simpa only [Fin.val_last,hl,htop,add_zero] using bound (Fin.last m)

end Relative

section FiniteTorsion
variable {T : Type*} [AddCommGroup T] [Module R T]
open Module

lemma length_of_torsion [Module.Finite R T] {d : ℕ} (x : Fin d → R)
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal R)
    (h : ∀ y : T, ∀ i, ∃ n : ℕ, x i ^ n • y = 0) : length R T ≠ ⊤ := by
  rw [←Module.length_top]
  apply Submodule.fg_induction (motive := fun N _ => length R N ≠ ⊤) _ _ _ Module.Finite.fg_top
  · intro y
    let f := LinearMap.toSpanSingleton R T y
    have e : f.range = Submodule.span R {y} := LinearMap.range_toSpanSingleton y
    rw [←e,←f.quotKerEquivRange.length_eq]
    by_cases hf : f.ker = ⊤
    · rw [hf,Module.length_eq_zero]; exact ENat.zero_ne_top
    have he : Ideal.span (Set.range x) ≤ Ideal.radical f.ker := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨n,hn⟩ := h y i
      exact ⟨n,hn⟩
    apply len_finite
    apply le_antisymm
    · exact (Ideal.radical_mono (le_maximalIdeal hf)).trans (maximalIdeal.isMaximal R).isPrime.radical.le
    · rw [← hr];exact (Ideal.radical_mono he).trans (Ideal.radical_idem _).le
  · intro M N _ _ hm hn
    let g := M.subtype.coprod N.subtype
    have eg : g.range = M ⊔ N := by rw [LinearMap.range_coprod,Submodule.range_subtype,Submodule.range_subtype]
    rw [←eg]
    apply ne_top_of_le_ne_top _ (Module.length_le_of_surjective g.rangeRestrict g.surjective_rangeRestrict)
    rw [Module.length_prod]
    exact WithTop.add_ne_top.mpr ⟨hm,hn⟩
end FiniteTorsion

section Low
variable {e : ℕ} (y : Fin e → R)
    (hr' : (Ideal.span (Set.range y)).radical = maximalIdeal R)
    (hd' : (e : WithBot ℕ∞) ≤ ringKrullDim R)

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma loewy {t m : ℕ} (h : HasFiltration y t m) : Ideal.span (Set.range y) ^ m ≤ box y t := by
  let I := Ideal.span (Set.range y)
  obtain ⟨J,h0,hl,hs⟩ := h
  have s (i : Fin m) : I * J i.succ ≤ J i.castSucc := by
    obtain ⟨a,ha,hg⟩ := hs i
    rw [ha,Ideal.mul_sup]
    apply sup_le Ideal.mul_le_right
    rw [Ideal.mul_le]
    intro r hr u hu
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hu
    rw [←mul_assoc]
    apply Ideal.mul_mem_right
    have he : I ≤ LinearMap.ker ((J i.castSucc).mkQ.comp (LinearMap.mul R R a)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change (J i.castSucc).mkQ (a*y k) = 0
      rw [mul_comm,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hg k
    rw [mul_comm]
    exact (Submodule.Quotient.mk_eq_zero _).mp (he hr)
  have b (i : Fin (m+1)) : I ^ i.val * J i ≤ box y t := by
    induction i using Fin.induction with
    | zero => simp [h0,box]
    | succ i ih =>
      rw [Fin.val_succ,pow_succ,mul_assoc]
      exact (Ideal.mul_mono_right (s i)).trans ih
  simpa [hl,I] using b (Fin.last m)

include hr' hd' in
lemma dim_small (he : e ≤ 1) {t : ℕ} (ht : 0 < t) :
    IsLeast {m | HasFiltration y t m} (t^e) := by
  interval_cases e
  · refine ⟨filtration_upper y ht,fun m hm => ?_⟩
    rw [pow_zero]
    by_contra! le
    have h := loewy y hm
    rw [show m = 0 by omega,pow_zero,Ideal.one_eq_top] at h
    have hle := (box_power y t).trans ((Ideal.pow_le_self ht.ne').trans
      (Ideal.le_radical.trans hr'.le))
    exact (maximalIdeal.isMaximal R).ne_top (top_unique (h.trans hle))
  · refine ⟨filtration_upper y ht,fun m hm => ?_⟩
    rw [pow_one]
    by_contra! le
    let I := Ideal.span (Set.range y)
    have hn : I ^ m ≤ I • (I ^ m : Ideal R) := by
      change I ^ m ≤ I * I ^ m
      rw [←pow_succ']
      exact (loewy y hm).trans ((box_power y t).trans (Ideal.pow_le_pow_right le))
    have hz := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ (IsNoetherian.noetherian _) hn
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top];exact Ideal.le_radical.trans hr'.le)
    obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp hd'
    let i : Fin (p.length+1) := ⟨1,by omega⟩
    have lt : (p 0).asIdeal < (p i).asIdeal := p.strictMono (show 0 < i by change (0:ℕ) < 1;decide)
    have hi : I ≤ (p 0).asIdeal := by
      intro a ha
      exact (p 0).isPrime.mem_of_pow_mem m ((show I ^ m ≤ (p 0).asIdeal by rw [hz];exact bot_le)
        (Ideal.pow_mem_pow ha m))
    apply lt.not_ge
    apply (le_maximalIdeal (p i).isPrime.ne_top).trans
    rw [←hr']
    exact (Ideal.radical_mono hi).trans (p 0).isPrime.radical.le
end Low

section Complete
open AdicCompletion IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B]
lemma completed_hom (f : A →+* B) (I : Ideal A) (J : Ideal B) (h : I.map f = J) :
    ∃ g : AdicCompletion I A →+* AdicCompletion J B,
    g.comp (algebraMap A _) = (algebraMap B _).comp f := by
  have ann (n : ℕ) : ∀ a ∈ I ^ n, ((Ideal.Quotient.mk (J^n)).comp f) a = 0 := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [←h,←Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  let q (n : ℕ) := Ideal.Quotient.lift (I ^ n) _ (ann n)
  let u (n : ℕ) := (q n).comp (evalₐ I n).toRingHom
  have hu : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (u n) = u m := by
    intro m n le
    apply RingHom.ext
    intro x
    obtain ⟨r,rfl⟩ := AdicCompletion.mk_surjective I A x
    change Ideal.Quotient.factorPow J le (q n (evalₐ I n (mk I A r))) =
      q m (evalₐ I m (mk I A r))
    rw [evalₐ_mk,evalₐ_mk,← AdicCompletion.Ideal.mk_eq_mk I le r]
    rfl
  refine ⟨AdicCompletion.liftRingHom J u hu,?_⟩
  apply RingHom.ext
  intro a
  apply ext_evalₐ
  intro n
  rw [RingHom.comp_apply,RingHom.comp_apply,AdicCompletion.algebraMap_apply,AdicCompletion.algebraMap_apply,
    evalₐ_liftRingHom,evalₐ_of]
  change q n (evalₐ I n (of I A a)) = _
  rw [evalₐ_of]
  rfl

variable [IsNoetherianRing B] [IsLocalRing B]
lemma complete_surj (f : A →+* B) (I : Ideal A) (h : I.map f = maximalIdeal B)
    (fg : I.FG) (hf : Function.Surjective f) :
    ∃ g : AdicCompletion I A →+* AdicCompletion (maximalIdeal B) B, Function.Surjective g := by
  obtain ⟨g,hg⟩ := completed_hom f I _ h
  let C := AdicCompletion I A
  let D := AdicCompletion (maximalIdeal B) B
  let V := I.map (algebraMap A C)
  have : IsAdicComplete V C := isAdicComplete_self _ fg
  have e : V.map g = maximalIdeal D := by
    rw [show V = I.map (algebraMap A C) from rfl,Ideal.map_map,hg,← Ideal.map_map,h]
    exact AdicCompletion.maximalIdeal_eq_map.symm
  have : IsHausdorff (V.map g) D := by rw [e];infer_instance
  refine ⟨g,surjective_of_mk_map_comp_surjective (I:=V) g ?_⟩
  rw [e]
  intro x
  obtain ⟨y,hy⟩ := (AdicCompletion.residueField_map_bijective B).2 x
  obtain ⟨z,rfl⟩ := residue_surjective y
  obtain ⟨w,rfl⟩ := hf z
  refine ⟨algebraMap A C w,?_⟩
  rw [ResidueField.map_residue] at hy
  change residue D ((g.comp (algebraMap A C)) w) = x
  rw [hg];exact hy

lemma complete_noeth : IsNoetherianRing (AdicCompletion (maximalIdeal B) B) := by
  obtain ⟨s,hs⟩ := (maximalIdeal B).fg_of_isNoetherianRing
  let f : MvPolynomial s B →+* B := (MvPolynomial.aeval (R:=B) (fun i : s => (i : B))).toRingHom
  have hf : Function.Surjective f := fun b => ⟨MvPolynomial.C b,by simp [f]⟩
  have h : (MvPolynomial.idealOfVars s B).map f = maximalIdeal B := by
    rw [MvPolynomial.idealOfVars,Ideal.map_span,←Set.range_comp]
    have u : f ∘ MvPolynomial.X = fun i : s => (i : B) := by ext;simp [f]
    rw [u, show Set.range (fun i : s => (i : B)) = (s : Set B) by ext; simp]
    exact hs
  obtain ⟨g,hg⟩ := complete_surj f _ h (MvPolynomial.idealOfVars_fg _ _) hf
  let E := MvPowerSeries.toAdicCompletionAlgEquiv s B
  exact isNoetherianRing_of_surjective _ _ (g.comp E.toAlgHom.toRingHom) (hg.comp E.surjective)
end Complete

section Closed
open AdicCompletion IsLocalRing
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
lemma complete_quot [IsAdicComplete (maximalIdeal A) A] (P : Ideal A)
    [IsLocalRing (A ⧸ P)] : IsAdicComplete (maximalIdeal (A ⧸ P)) (A ⧸ P) := by
  let I := maximalIdeal A
  let f := P.mkQ
  let B := A ⧸ P
  rw [←map_maximalIdeal_of_surjective (algebraMap A B) Ideal.Quotient.mk_surjective,
    IsAdicComplete.map_algebraMap_iff]
  have s : Function.Surjective (AdicCompletion.map I f) :=
    map_surjective_of_mkQ_comp_surjective ((Submodule.mkQ_surjective _).comp P.mkQ_surjective)
  have : IsPrecomplete I B := by
    apply AdicCompletion.of_surjective_iff.mp
    intro x
    obtain ⟨y,rfl⟩ := s x
    obtain ⟨a,rfl⟩ := AdicCompletion.of_surjective I A y
    exact ⟨f a,(map_of _ _ _).symm⟩
  exact IsAdicComplete.mk

lemma flat_local_dim (B : Type*) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    ringKrullDim A ≤ ringKrullDim B := by
  rw [←maximalIdeal_height_eq_ringKrullDim,←maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_le_coe,Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (maximalIdeal A) (maximalIdeal B)]
  exact le_self_add
end Closed

section LastCases
universe w
variable {R : Type w} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {e : ℕ} (y : Fin e → R)
    (hr' : (Ideal.span (Set.range y)).radical = maximalIdeal R)
    (hd' : (e : WithBot ℕ∞) ≤ ringKrullDim R)

include hr' hd' in
theorem suffice_complete_domains {t : ℕ} (ht : 0 < t)
    (H : ∀ (A : Type w) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (maximalIdeal A) A] [IsDomain A] [CharZero A] (u : Fin e → A), 2 ≤ e → 2 ≤ t →
      (e : WithBot ℕ∞) ≤ ringKrullDim A →
      (Ideal.span (Set.range u)).radical = maximalIdeal A →
      ∀ m : ℕ, HasFiltration u t m → t^e ≤ m) :
    IsLeast {m | HasFiltration y t m} (t^e) := by
  by_cases he : e ≤ 1
  · exact dim_small y hr' hd' he ht
  by_cases h : 2 ≤ t
  · let S := AdicCompletion (maximalIdeal R) R
    have : IsNoetherianRing S := complete_noeth
    let g := algebraMap R S
    have hS : (Ideal.span (Set.range (g ∘ y))).radical = maximalIdeal S := by
      rw [Set.range_comp,←Ideal.map_span]
      have e : maximalIdeal S = (maximalIdeal R).map g := AdicCompletion.maximalIdeal_eq_map
      have le : Ideal.map g (Ideal.span (Set.range y)) ≤ maximalIdeal S := by
        rw [e];exact Ideal.map_mono (Ideal.le_radical.trans hr'.le)
      apply le_antisymm ((Ideal.radical_mono le).trans (maximalIdeal.isMaximal S).isPrime.radical.le)
      rw [e]
      apply (Ideal.map_mono (f:=g) hr'.ge).trans
      exact Ideal.map_radical_le g
    obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp (hd'.trans (flat_local_dim S))
    subst e
    let P := (p 0).asIdeal
    let f := Ideal.Quotient.mk P
    have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
    have : IsLocalRing (S ⧸ P) := IsLocalRing.of_surjective' f hf
    have : IsAdicComplete (maximalIdeal (S ⧸ P)) (S ⧸ P) := complete_quot P
    have hr := rad_image (g ∘ y) hS f hf
    have hd := bottom_dim p p.strictMono
    refine ⟨filtration_upper y ht,fun m hm => ?_⟩
    have hh := filtration_map _ f (filtration_map y g hm)
    rcases CharP.char_is_prime_or_zero (S ⧸ P) (ringChar (S ⧸ P)) with hP|hZ
    · exact (nonzero_case _ hr hd ⟨_,hP.pos,ringChar.Nat.cast_ringChar⟩ ht).2 hh
    · have : CharP (S ⧸ P) 0 := by rw [←hZ];infer_instance
      have : CharZero (S ⧸ P) := CharP.charP_to_charZero (S ⧸ P)
      exact H (S ⧸ P) _ (by omega) h hd hr m hh
  · refine ⟨filtration_upper y ht,fun m hm => ?_⟩
    rw [show t = 1 by omega,one_pow]
    by_contra! lt
    have l := loewy y hm
    rw [show m = 0 by omega,pow_zero,Ideal.one_eq_top,show t = 1 by omega,box_one] at l
    exact (maximalIdeal.isMaximal R).ne_top (top_unique (l.trans (Ideal.le_radical.trans hr'.le)))
end LastCases

section Lifting
open IsLocalRing
variable {A : Type*} [CommRing A]
theorem coeff_zero (A : Type*) [CommRing A] [IsLocalRing A] [Algebra ℚ A]
    [IsAdicComplete (maximalIdeal A) A] :
    ∃ s : ResidueField A →+* A, (residue A).comp s = RingHom.id _ := by
  have : CharZero (ResidueField A) := algebraRat.charZero _
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' ℚ (ResidueField A)
  have := hv.isAlgebraic_field
  have : Algebra.FormallySmooth ℚ (ResidueField A) :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hv.1
  let e : ResidueField A →ₐ[ℚ] A ⧸ maximalIdeal A :=
    { (RingHom.id (ResidueField A)) with
      commutes' := fun x => DFunLike.congr_fun (Subsingleton.elim
        (algebraMap ℚ (ResidueField A)) (algebraMap ℚ (A ⧸ maximalIdeal A))) x }
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I:=maximalIdeal A) e
  exact ⟨g.toRingHom,congrArg AlgHom.toRingHom hg⟩
open AdicCompletion
lemma finite_precomplete (I : Ideal A) [IsPrecomplete I A] (M : Type*) [AddCommGroup M]
    [Module A M] [Module.Finite A M] : IsPrecomplete I M := by
  apply AdicCompletion.of_surjective_iff.mp
  intro x
  obtain ⟨z,rfl⟩ := ofTensorProduct_surjective_of_finite I M x
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul r x =>
    obtain ⟨a,rfl⟩ := of_surjective I A r
    refine ⟨a • x,?_⟩
    rw [ofTensorProduct_tmul,map_smul]
    change _ = algebraMap A (AdicCompletion I A) a • _
    rw [IsScalarTower.algebraMap_smul]
  | add r s hr hs =>
    obtain ⟨x,hx⟩ := hr
    obtain ⟨y,hy⟩ := hs
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩

lemma finite_lift (I : Ideal A) [IsPrecomplete I A] (M : Type*) [AddCommGroup M]
    [Module A M] [IsHausdorff I M] (P : Submodule A M)
    (h : P = I • (⊤ : Submodule A M)) [Module.Finite A (M ⧸ P)] :
    Module.Finite A M := by
  obtain ⟨n,t,ht⟩ := Module.Finite.exists_fin (R:=A) (M:=M ⧸ P)
  choose s hs using fun i => P.mkQ_surjective (t i)
  let N := Submodule.span A (Set.range s)
  have : Module.Finite A N := Module.Finite.span_of_finite _ (Set.finite_range s)
  have := finite_precomplete I N
  have sur : Function.Surjective (P.mkQ.comp N.subtype) := by
    rw [← LinearMap.range_eq_top,←top_le_iff,←ht,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨s i, Submodule.subset_span (Set.mem_range_self i)⟩, hs i⟩
  subst P
  exact Module.Finite.of_surjective N.subtype (surjective_of_mkQ_comp_surjective sur)
end Lifting

section CompleteRing
open IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

lemma complete_primary [IsAdicComplete (maximalIdeal B) B] (J : Ideal B)
    (hr : J.radical = maximalIdeal B) : IsAdicComplete J B := by
  have le : J ≤ maximalIdeal B := Ideal.le_radical.trans hr.le
  have : IsHausdorff J B := IsHausdorff.of_le_jacobson J B
    (le.trans (maximalIdeal_le_jacobson _))
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr.ge (maximalIdeal B).fg_of_isNoetherianRing
  have : IsPrecomplete J B := by
    constructor
    intro f h
    have hm : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD ((maximalIdeal B) ^ m • ⊤ : Ideal B)] := by
      intro m n hmn
      exact SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono le m)) (h hmn)
    obtain ⟨L,u⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal B) B) hm
    refine ⟨L,fun n => ?_⟩
    have e : maximalIdeal B ^ (k*n+n) ≤ J ^ n := by
      apply (Ideal.pow_le_pow_right (Nat.le_add_right (k*n) n)).trans
      rw [pow_mul]
      exact Ideal.pow_right_mono hk n
    exact (h (Nat.le_add_left n (k*n))).trans (SModEq.mono (Submodule.smul_mono_left e) (u _))
  exact IsAdicComplete.mk

lemma finite_of_primary (f : A →+* B) (V : Ideal A) [IsPrecomplete V A]
    (hv : (V.map f).radical = maximalIdeal B)
    (hs : Function.Surjective ((residue B).comp f)) : f.Finite := by
  let := f.toAlgebra
  let J := V.map (algebraMap A B)
  have le : J ≤ maximalIdeal B := Ideal.le_radical.trans hv.le
  have : IsHausdorff V B := IsHausdorff.map_algebraMap_iff.mp
    (IsHausdorff.of_le_jacobson J B (le.trans (maximalIdeal_le_jacobson _)))
  have : Module.Finite A (B ⧸ maximalIdeal B) :=
    Module.Finite.of_surjective (Algebra.linearMap A (B ⧸ maximalIdeal B)) hs
  have hfinite : Module.Finite A (B ⧸ J) := by
    apply Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ A le)
      (Ideal.Quotient.factor_surjective le) _ (Ideal.fg_of_isNoetherianRing _)
    change RingHom.ker (Ideal.Quotient.factor le) ≤ _
    rw [Ideal.Quotient.factor_ker]
    intro z hz
    obtain ⟨r,hr,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    obtain ⟨k,hk⟩ := show r ∈ J.radical from hv.ge hr
    exact ⟨k, by rw [←map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr hk⟩
  have : Module.Finite A (B ⧸ J.restrictScalars A) := hfinite
  exact finite_lift V B (J.restrictScalars A) (Ideal.smul_top_eq_map V).symm
end CompleteRing

section PowerSeriesBase
open IsLocalRing AdicCompletion
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B]
lemma ps_hom {d : ℕ} (s : A →+* B) (y : Fin d → B)
    (hy : (Ideal.span (Set.range y)).radical = maximalIdeal B) :
    ∃ g : MvPowerSeries (Fin d) A →+* B,
      (∀ i, g (MvPowerSeries.X i) = y i) ∧ (∀ a, g (MvPowerSeries.C a) = s a) := by
  let J := Ideal.span (Set.range y)
  have : IsAdicComplete J B := complete_primary _ hy
  let X := MvPolynomial.idealOfVars (Fin d) A
  let P := MvPolynomial (Fin d) A
  let f : P →+* B := MvPolynomial.eval₂Hom s y
  have he : X.map f = J := by
    have u : f ∘ MvPolynomial.X = y := funext (MvPolynomial.eval₂Hom_X' s y)
    rw [show X = Ideal.span (Set.range MvPolynomial.X) from rfl,Ideal.map_span,←Set.range_comp,u]
  obtain ⟨F,hF⟩ := completed_hom f X J he
  let E := MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) A
  let G := (ofAlgEquiv J).symm.toAlgHom.toRingHom.comp (F.comp E.toAlgHom.toRingHom)
  have hG (p : MvPolynomial (Fin d) A) : G p = f p := by
    change (ofAlgEquiv J).symm (F (MvPowerSeries.toAdicCompletion _ _ p)) = _
    rw [MvPowerSeries.toAdicCompletion_coe]
    change (ofAlgEquiv J).symm ((F.comp (algebraMap P _)) p) = _
    rw [hF,RingHom.comp_apply,AdicCompletion.algebraMap_apply,Algebra.algebraMap_self_apply,
      ofAlgEquiv_symm_of]
  refine ⟨G,fun i => ?_,fun a => ?_⟩
  · rw [← MvPolynomial.coe_X,hG];exact MvPolynomial.eval₂Hom_X' s y i
  · rw [← MvPolynomial.coe_C,hG];exact MvPolynomial.eval₂Hom_C s y a

lemma ps_finite {d : ℕ} (s : A →+* B) (hs : Function.Surjective ((residue B).comp s))
    (y : Fin d → B) (hy : (Ideal.span (Set.range y)).radical = maximalIdeal B) :
    ∃ g : MvPowerSeries (Fin d) A →+* B, g.Finite ∧
      (∀ i, g (MvPowerSeries.X i) = y i) ∧ (∀ a, g (MvPowerSeries.C a) = s a) := by
  obtain ⟨g,hg,h⟩ := ps_hom s y hy
  refine ⟨g,?_,hg,h⟩
  apply finite_of_primary g (Ideal.span (Set.range MvPowerSeries.X))
  · rw [Ideal.map_span,←Set.range_comp,show g ∘ MvPowerSeries.X = y from funext hg]
    exact hy
  · intro z
    obtain ⟨a,ha⟩ := hs z
    exact ⟨MvPowerSeries.C a,by rw [RingHom.comp_apply,h];exact ha⟩

theorem eqzero_cover [Algebra ℚ B] {d : ℕ} (y : Fin d → B)
    (hy : (Ideal.span (Set.range y)).radical = maximalIdeal B) :
    ∃ g : MvPowerSeries (Fin d) (ResidueField B) →+* B, g.Finite ∧
      ∀ i, g (MvPowerSeries.X i) = y i := by
  obtain ⟨s,hs⟩ := coeff_zero B
  obtain ⟨g,hg,h,_⟩ := ps_finite s (by rw [hs];exact Function.surjective_id) y hy
  exact ⟨g,hg,h⟩
end PowerSeriesBase

section PowerDim
open IsLocalRing AdicCompletion
variable {K : Type*} [Field K] {d : ℕ}

lemma vars_max : (MvPolynomial.idealOfVars (Fin d) K).IsMaximal := by
  let c : MvPolynomial (Fin d) K →+* K := MvPolynomial.constantCoeff
  have eq : MvPolynomial.idealOfVars (Fin d) K = RingHom.ker c := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact MvPolynomial.constantCoeff_X _ _
    · intro p hp
      rw [←pow_one (MvPolynomial.idealOfVars (Fin d) K),MvPolynomial.mem_pow_idealOfVars_iff']
      intro x hx
      rw [(Finsupp.degree_eq_zero_iff x).mp (by omega)]
      exact hp
  rw [eq]
  exact RingHom.ker_isMaximal_of_surjective c (fun a => ⟨MvPolynomial.C a,MvPolynomial.constantCoeff_C _ _⟩)

lemma power_max : (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin d) K)).IsMaximal := by
  let E := MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) K
  let I := MvPolynomial.idealOfVars (Fin d) K
  have : I.IsMaximal := vars_max
  have h : Ideal.map E.toRingEquiv (Ideal.span (Set.range MvPowerSeries.X)) =
      I.map (algebraMap _ (AdicCompletion I (MvPolynomial (Fin d) K))) := by
    simp_rw [I,MvPolynomial.idealOfVars,Ideal.map_span,←Set.range_comp]
    congr 2
    ext1
    simp [E,AdicCompletion.algebraMap_apply,←MvPolynomial.coe_X,MvPowerSeries.toAdicCompletion_coe]
  have := AdicCompletion.isMaximal_map_of_le I I le_rfl (MvPolynomial.idealOfVars_fg _ _)
  have hm := Ideal.comap_isMaximal_of_surjective E.toRingEquiv E.surjective
    (K:=I.map (algebraMap _ (AdicCompletion I (MvPolynomial (Fin d) K))))
  rw [←h,Ideal.comap_map_of_bijective E.toRingEquiv E.bijective] at hm
  exact hm

lemma power_dim_le (K : Type*) [Field K] (d : ℕ) :
    ringKrullDim (MvPowerSeries (Fin d) K) ≤ (d : WithBot ℕ∞) := by
  let A := MvPowerSeries (Fin d) K
  let x : Fin d → A := MvPowerSeries.X
  have eq : Ideal.span (Set.range x) = maximalIdeal A := eq_maximalIdeal power_max
  have h : maximalIdeal A ∈ (Ideal.span (Set.range x)).minimalPrimes := by
    rw [eq]
    exact ⟨⟨(maximalIdeal.isMaximal _).isPrime,le_rfl⟩,fun _ u _ => u.2⟩
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range x) h
  have hi : Function.Injective x := fun _ _ h => MvPowerSeries.X_inj.mp h
  rw [Set.ncard_range_of_injective hi,Nat.card_fin] at hh
  rw [←maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hh

lemma integral_inj_aux {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (f : A →+* B) (hf : f.Finite) (hd : (d : WithBot ℕ∞) ≤ ringKrullDim B)
    (ha : ringKrullDim A ≤ (d : WithBot ℕ∞)) : Function.Injective f := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp hd
  subst d
  let q := PrimeSpectrum.comap f ∘ p
  have hq : StrictMono q := by
    intro i j hij
    exact Ideal.IsIntegral.comap_lt_comap (R:=A)
      (show (p i).asIdeal < (p j).asIdeal from p.strictMono hij)
  let l := LTSeries.mk p.length q hq
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra he
  let z : PrimeSpectrum A := ⟨⊥,Ideal.isPrime_bot⟩
  have lt : z < l.head := by
    have le : RingHom.ker f ≤ (q 0).asIdeal := by
      intro a ha
      change f a ∈ (p 0).asIdeal
      rw [RingHom.mem_ker.mp ha]
      exact Ideal.zero_mem _
    change (⊥ : Ideal A) < (q 0).asIdeal
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr he) le
  have hh : ((p.length+1:ℕ) : WithBot ℕ∞) ≤ ringKrullDim A :=
    Order.le_krullDim_iff.mpr ⟨l.cons z lt,by rw [RelSeries.cons_length];rfl⟩
  have hle := hh.trans ha
  exact (Nat.not_succ_le_self p.length) (by exact_mod_cast hle)
end PowerDim

open IsLocalRing in
theorem eqzero_normalization {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra ℚ B] {d : ℕ} (y : Fin d → B)
    (hy : (Ideal.span (Set.range y)).radical = maximalIdeal B)
    (hd : (d : WithBot ℕ∞) ≤ ringKrullDim B) :
    ∃ g : MvPowerSeries (Fin d) (ResidueField B) →+* B, g.Finite ∧
      Function.Injective g ∧ ∀ i, g (MvPowerSeries.X i) = y i := by
  have : IsDomain (MvPowerSeries (Fin d) (ResidueField B)) := NoZeroDivisors.to_isDomain _
  obtain ⟨g,hg,h⟩ := eqzero_cover y hy
  exact ⟨g,hg,integral_inj_aux g hg hd (power_dim_le _ _),h⟩

section Equations
universe v
variable {B : Type*} [CommRing B] {e : ℕ} (y : Fin e → B)
private lemma span_witness (U : Set B) {z : B} (hz : z ∈ Ideal.span U) :
    ∃ W : Set B, W.Finite ∧
    ∀ {C : Type v} [CommRing C] (f : C →+* B) (_ : W ⊆ f.range)
      (J : Ideal C), U ⊆ f '' (J : Set C) → z ∈ f '' (J : Set C) := by
  induction hz using Submodule.span_induction with
  | mem a ha => exact ⟨∅,Set.finite_empty,fun _ _ _ h => h ha⟩
  | zero => exact ⟨∅,Set.finite_empty,fun f _ J _ => ⟨0,J.zero_mem,map_zero f⟩⟩
  | add a b _ _ ia ib =>
    obtain ⟨W,hw,aw⟩ := ia
    obtain ⟨V,hv,bv⟩ := ib
    refine ⟨W ∪ V,hw.union hv,?_⟩
    intro C _ f h J hj
    obtain ⟨c,hc,rfl⟩ := aw f (Set.subset_union_left.trans h) J hj
    obtain ⟨d,hd,rfl⟩ := bv f (Set.subset_union_right.trans h) J hj
    exact ⟨c+d,J.add_mem hc hd,map_add f _ _⟩
  | smul r a _ ia =>
    obtain ⟨W,hw,aw⟩ := ia
    refine ⟨insert r W,hw.insert _,?_⟩
    intro C _ f h J hj
    obtain ⟨b,rfl⟩ := h (Set.mem_insert _ _)
    obtain ⟨c,hc,rfl⟩ := aw f ((Set.subset_insert _ _).trans h) J hj
    exact ⟨b*c,J.mul_mem_left b hc,map_mul f _ _⟩

private lemma descend_steps (U : Set B) {m : ℕ} (h : Steps y (Ideal.span U) m) :
    ∃ W : Set B, W.Finite ∧
    ∀ {C : Type v} [CommRing C] (f : C →+* B), Function.Injective f → W ⊆ f.range →
      ∀ (z : Fin e → C), (∀ i, f (z i) = y i) →
      ∀ J : Ideal C, U ⊆ f '' (J : Set C) → Steps z J m := by
  induction m generalizing U with
  | zero =>
    obtain ⟨F,h0,hl,_⟩ := h
    have ht : Ideal.span U = ⊤ := h0.symm.trans hl
    obtain ⟨W,hW,h⟩ := span_witness.{v} U ((Ideal.eq_top_iff_one _).mp ht)
    refine ⟨W,hW,?_⟩
    intro C _ f hf hw z _ J hj
    obtain ⟨u,hu,he⟩ := h f hw J hj
    have eq : u = 1 := hf (he.trans (map_one f).symm)
    exact ⟨fun _ => J,rfl,(Ideal.eq_top_iff_one _).mpr (eq ▸ hu),fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨F,h0,hl,hs⟩ := h
    obtain ⟨a,ha,hg⟩ := hs 0
    rw [Fin.castSucc_zero,h0] at ha hg
    have tail : Steps y (Ideal.span (U ∪ {a})) n := by
      refine ⟨fun i => F i.succ,?_,hl,fun i => ?_⟩
      · rw [Ideal.span_union];exact ha
      · simpa only [Fin.castSucc_succ] using hs i.succ
    obtain ⟨W,hW,h⟩ := ih _ tail
    choose V hV hV' using fun i => span_witness.{v} U (hg i)
    refine ⟨insert a (W ∪ ⋃ i, V i),(hW.union (Set.finite_iUnion hV)).insert _,?_⟩
    intro C _ f hf hw z hz J hj
    obtain ⟨b,hb⟩ := hw (Set.mem_insert _ _)
    have fW := (Set.subset_insert _ _).trans hw
    apply prepend_step z J b
    · intro i
      obtain ⟨u,hu,he⟩ := hV' i f ((Set.subset_iUnion V i).trans (Set.subset_union_right.trans fW)) J hj
      have eq : u = z i * b := hf (by rw [he,map_mul,hz,hb])
      exact eq ▸ hu
    · apply h f hf (Set.subset_union_left.trans fW) z hz
      rintro r (hr|hr)
      · obtain ⟨u,hu,rfl⟩ := hj hr
        exact ⟨u,Submodule.mem_sup_left hu,rfl⟩
      · exact ⟨b,Submodule.mem_sup_right (Ideal.mem_span_singleton_self _),hb.trans hr.symm⟩

theorem finite_equations {t m : ℕ} (h : HasFiltration y t m) :
    ∃ W : Set B, W.Finite ∧
    ∀ {C : Type v} [CommRing C] (f : C →+* B), Function.Injective f → W ⊆ f.range →
      ∀ (z : Fin e → C), (∀ i, f (z i) = y i) → HasFiltration z t m := by
  obtain ⟨W,hW,hw⟩ := descend_steps.{v} y (Set.range fun i => y i ^ t) h
  refine ⟨W,hW,?_⟩
  intro C _ f hf fw z hz
  apply hw f hf fw z hz
  rintro _ ⟨i,rfl⟩
  exact ⟨z i ^ t,Ideal.subset_span (Set.mem_range_self i),by rw [map_pow,hz]⟩
end Equations

section FiniteWitnesses
universe u
open Polynomial
variable {A B : Type u} [CommRing A] [CommRing B] {e t m : ℕ}

def FiniteWitness (x : Fin e → A) (t m : ℕ) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (g : A →+* D), g.Finite ∧
    Function.Injective g ∧ HasFiltration (g ∘ x) t m

lemma integral_coeffs (f : A →+* B) (hf : f.Finite) (w : B) :
    ∃ V : Set A, V.Finite ∧ ∀ S : Subring A, V ⊆ S →
      let := (f.comp S.subtype).toAlgebra
      IsIntegral S w := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨p,hp,he⟩ := IsIntegral.of_finite A w
  refine ⟨p.coeff '' (p.support : Set ℕ),p.support.finite_toSet.image _,?_⟩
  intro S hS
  have hl : p ∈ lifts S.subtype := by
    apply (lifts_iff_coeff_lifts p).mpr
    intro n
    by_cases h : n ∈ p.support
    · exact ⟨⟨_,hS ⟨n,h,rfl⟩⟩,rfl⟩
    · exact ⟨0,by simp [notMem_support_iff.mp h]⟩
  obtain ⟨q,hq⟩ := hl
  change q.map S.subtype = p at hq
  refine ⟨q,monic_of_injective S.subtype_injective (by rw [hq];exact hp),?_⟩
  rw [←hq,eval₂_map] at he
  exact he

theorem finite_witness_descend (x : Fin e → A) (H : FiniteWitness x t m) :
    ∃ V : Set A, V.Finite ∧ ∀ S : Subring A, V ⊆ S → ∀ z : Fin e → S,
      (∀ i, (z i : A) = x i) → FiniteWitness z t m := by
  obtain ⟨B,b,f,hf,hi,h⟩ := H
  obtain ⟨W,hW,w⟩ := finite_equations.{u,u} (f ∘ x) h
  choose V hV hv using integral_coeffs f hf
  refine ⟨⋃ w ∈ W, V w,hW.biUnion (fun a _ => hV a),?_⟩
  intro S hS z hz
  let g := f.comp S.subtype
  let := g.toAlgebra
  let D := Algebra.adjoin S W
  have hD : Module.Finite S D := Algebra.finite_adjoin_of_finite_of_isIntegral hW
    (fun a ha => hv a S ((Set.subset_iUnion₂_of_subset a ha Set.Subset.rfl).trans hS))
  let q := algebraMap S D
  have iq : Function.Injective q := by
    intro a b e
    exact (hi.comp S.subtype_injective) (congrArg (fun z : D => z.val) e)
  refine ⟨D,inferInstance,q,RingHom.finite_algebraMap.mpr hD,iq,?_⟩
  apply w D.val.toRingHom Subtype.val_injective
  · intro a ha
    exact ⟨⟨a,Algebra.subset_adjoin ha⟩,rfl⟩
  · intro i
    change f (z i : A) = f (x i)
    rw [hz]
end FiniteWitnesses

section FiniteBaseChange
variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

lemma lift_fd {K : Type*} [Field K] [IsAlgClosed K]
    (f : A →+* D) (hf : f.Finite) (hi : Function.Injective f) (j : A →+* K) :
    ∃ F : D →+* K, ∀ a, F (f a) = j a := by
  let := f.toAlgebra
  have : Module.Finite A D := hf
  let P := RingHom.ker j
  have : P.IsPrime := RingHom.ker_isPrime j
  have le : (⊥ : Ideal D).comap (algebraMap A D) ≤ P := by
    rw [Ideal.comap_bot_of_injective (algebraMap A D) hi]; exact bot_le
  obtain ⟨Q,_,hq,eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal D) le
  have : Q.LiesOver P := ⟨eq.symm⟩
  have : Module.Finite (A ⧸ P) (D ⧸ Q) := Module.Finite.of_restrictScalars_finite A _ _
  let := j.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr j.kerLift_injective
  have : Module.IsTorsionFree (A ⧸ P) K := by infer_instance
  have : FaithfulSMul (A ⧸ P) (D ⧸ Q) := Ideal.Quotient.instFaithfulSMul Q P
  have : Module.IsTorsionFree (A ⧸ P) (D ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  let l : (D ⧸ Q) →ₐ[A ⧸ P] K := IsAlgClosed.lift
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk Q),fun a => ?_⟩
  exact (l.commutes (Ideal.Quotient.mk P a)).trans (j.kerLift_mk a)

open TensorProduct
lemma inj_finite_base [IsDomain B] [Algebra A B] [Algebra A D] [Module.Finite A D]
    (hi : Function.Injective (algebraMap A D)) :
    Function.Injective (algebraMap B (B ⊗[A] D)) := by
  let K := AlgebraicClosure (FractionRing B)
  let k := (algebraMap (FractionRing B) K).comp (algebraMap B (FractionRing B))
  let g := k.comp (algebraMap A B)
  have hk : Function.Injective k := (algebraMap (FractionRing B) K).injective.comp (IsFractionRing.injective B _)
  obtain ⟨F,hF⟩ := lift_fd _ (RingHom.finite_algebraMap.mpr inferInstance) hi g
  let := g.toAlgebra
  let l : B →ₐ[A] K := { k with commutes' := fun _ => rfl }
  let r : D →ₐ[A] K := { F with commutes' := hF }
  let v := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  have hv (b : B) : v (algebraMap B (B ⊗[A] D) b) = k b := by
    change v (b ⊗ₜ[A] 1) = _
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one];rfl
  exact fun x y e => hk (by rw [←hv,←hv,e])

end FiniteBaseChange

section Transport
open TensorProduct
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] {e t m : ℕ}

theorem finite_witness_map (x : Fin e → A) (h : FiniteWitness x t m) (g : A →+* B) :
    FiniteWitness (g ∘ x) t m := by
  obtain ⟨D,_,f,hf,hi,hd⟩ := h
  let := g.toAlgebra
  let := f.toAlgebra
  have : Module.Finite A D := hf
  let T := B ⊗[A] D
  let i := algebraMap B T
  let j : D →+* T := Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨T,inferInstance,i,RingHom.finite_algebraMap.mpr inferInstance,
    inj_finite_base (A:=A) (D:=D) (B:=B) hi,?_⟩
  have eq : i ∘ (g ∘ x) = j ∘ (f ∘ x) := by
    funext n
    change (algebraMap A B (x n)) ⊗ₜ[A] (1:D) = (1:B) ⊗ₜ[A] (algebraMap A D (x n))
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul]
  rw [eq]
  exact filtration_map _ _ hd

end Transport

section GrowthOverBase
open IsLocalRing
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  (D : Type*) [CommRing D] [Algebra A D] [Module.Finite A D]
  {e : ℕ} (y : Fin e → A)
  (hr' : (Ideal.span (Set.range y)).radical = maximalIdeal A)

omit [IsLocalRing A] in
lemma extension_ar (hi : Function.Injective (algebraMap A D)) (I : Ideal A) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ J : Ideal D, J ≤ (I ^ (k+n)).map (algebraMap A D) →
      len (I ^ n) ≤ relLen A J := by
  let u := Algebra.linearMap A D
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul u.range
  refine ⟨k,fun n J h => ?_⟩
  let g := (J.mkQ.restrictScalars A).comp u
  have le : g.ker ≤ I ^ n := by
    intro a ha
    have mem : u a ∈ J := (Submodule.Quotient.mk_eq_zero _).mp ha
    have b : u a ∈ I ^ (k+n) • (⊤ : Submodule A D) ⊓ u.range := by
      rw [Ideal.smul_top_eq_map]
      exact ⟨h mem,⟨a,rfl⟩⟩
    rw [hk _ (Nat.le_add_right k n),Nat.add_sub_cancel_left] at b
    have a' : u a ∈ I ^ n • u.range := Submodule.smul_mono le_rfl inf_le_right b
    rw [← Submodule.map_top,← Submodule.map_smul'',smul_eq_mul,Ideal.mul_top] at a'
    obtain ⟨z,hz,eq⟩ := a'
    exact hi eq ▸ hz
  apply (len_anti le).trans
  unfold len relLen
  rw [g.quotKerEquivRange.length_eq]
  exact Module.length_le_of_injective g.range.subtype (Submodule.subtype_injective _)

include hr' in
lemma extension_growth (hi : Function.Injective (algebraMap A D))
    (hd : (e : WithBot ℕ∞) ≤ ringKrullDim A) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n →
    (n:ℕ∞)^e ≤ relLen A (box (algebraMap A D ∘ y) (k*n)) := by
  let I := Ideal.span (Set.range y)
  obtain ⟨k,hk⟩ := extension_ar D hi I
  obtain ⟨l,hl,hm⟩ := grow I (Ideal.le_radical.trans hr'.le) e hd
  refine ⟨k+l,by omega,fun n hn => (hm n hn).trans (hk (l*n) _ ?_)⟩
  apply (box_power _ _).trans
  rw [Set.range_comp,← Ideal.map_span,←Ideal.map_pow]
  exact Ideal.map_mono (Ideal.pow_le_pow_right (by
    rw [add_mul];exact Nat.add_le_add_right (Nat.le_mul_of_pos_right k hn) _))

include hr' in
lemma extension_finite :
    relLen A (box (algebraMap A D ∘ y) 1) ≠ ⊤ := by
  let f := algebraMap A D
  let J := box (f ∘ y) 1
  let q := J.mkQ.restrictScalars A
  have : Module.Finite A (D ⧸ J) := Module.Finite.of_surjective q J.mkQ_surjective
  apply length_of_torsion (T:=D ⧸ J) y hr'
  intro z i
  obtain ⟨w,rfl⟩ := J.mkQ_surjective z
  refine ⟨1,?_⟩
  rw [pow_one]
  change y i • q w = 0
  rw [←map_smul,Algebra.smul_def]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply J.mul_mem_right
  dsimp [J]
  rw [box_one]
  exact Ideal.subset_span (Set.mem_range_self i)
end GrowthOverBase

section LengthGrowth
variable (A : Type*) [CommRing A] {D : Type*} [CommRing D] [Algebra A D]
    {e : ℕ} (z : Fin e → D) (hz : relLen A (box z 1) ≠ ⊤)

lemma weight_mul {a b : ℕ} (hb : 0 < b) :
    relLen A (box z (a*b)) ≤ (↑(b^e) : ℕ∞) * relLen A (box z a) := by
  rw [box_mul]
  simpa only [pow_one,box] using rel_filtration A (fun i => z i ^ a) (filtration_upper _ hb)

include hz in
theorem relative_scale_bound (hl : ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n →
      (n : ℕ∞)^e ≤ relLen A (box z (k*n)))
    {t m : ℕ} (ht : 0 < t)
    (sc : ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ HasFiltration (fun i => z i ^ q) t m) :
    t^e ≤ m := by
  let N n := (relLen A (box z n)).toNat
  have fin {a : ℕ} (ha : 0 < a) : relLen A (box z a) ≠ ⊤ := by
    have e := weight_mul A z (a:=1) ha
    rw [one_mul] at e
    exact ne_top_of_le_ne_top (mul_finite _ hz) e
  have upper (a b u : ℕ) (ha : 0 < a) (hb : 0 < b) (le : u ≤ a*b) :
      N u ≤ b^e * N a := by
    have f := (rel_anti A (box_le z le)).trans (weight_mul A z hb)
    simpa only [N,ENat.toNat_mul,ENat.toNat_natCast] using
      ENat.toNat_le_toNat f (mul_finite _ (fin ha))
  apply asym_bound N e t m upper _ _ ht
  · obtain ⟨k,hk,u⟩ := hl
    refine ⟨k,hk,fun n hn => ?_⟩
    have h := u n hn
    rw [← Nat.cast_pow] at h
    have h' := ENat.toNat_le_toNat h (fin (Nat.mul_pos hk hn))
    rw [ENat.toNat_natCast] at h'
    exact h'.trans (upper n k _ hn hk (Nat.mul_comm k n).le)
  · intro M
    obtain ⟨q,hq,h⟩ := sc (M+1)
    refine ⟨q,by omega,?_⟩
    have u := rel_filtration A _ h
    rw [box_one,←box_mul] at u
    simpa only [N,box,ENat.toNat_mul,ENat.toNat_natCast] using
      ENat.toNat_le_toNat u (mul_finite m (fin (by omega : 0 < q)))
end LengthGrowth

section Specialization
open IsLocalRing Filter
universe w
variable {A : Type w} [CommRing A] {e m t : ℕ} (y : Fin e → A)
lemma finite_witness_prime [IsLocalRing A] [IsNoetherianRing A]
    (hr' : (Ideal.span (Set.range y)).radical = maximalIdeal A)
    (hd' : (e : WithBot ℕ∞) ≤ ringKrullDim A)
    (p : ℕ) [CharP A p] (hp : Nat.Prime p) (ht : 0 < t) (h : FiniteWitness y t m) :
    t^e ≤ m := by
  obtain ⟨D,_,f,hf,hi,hh⟩ := h
  let := f.toAlgebra
  have : Module.Finite A D := hf
  have : CharP D p := charP_of_injective_ringHom hi p
  have : ExpChar D p := ExpChar.prime hp
  apply relative_scale_bound A (f ∘ y) (extension_finite D y hr')
    (extension_growth D y hr' hi hd') ht
  intro M
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually (eventually_ge_atTop M)
    |>.exists
  refine ⟨p^n,hn,?_⟩
  simpa only [Function.comp_def,iterateFrobenius_def] using
    filtration_map (f ∘ y) (iterateFrobenius D p n) hh

def Specializes : Prop :=
  ∀ V : Set A, V.Finite →
  ∃ (S : Subring A) (_ : V ⊆ S) (z : Fin e → S) (_ : ∀ i, (z i : A) = y i)
    (B : Type w) (_ : CommRing B) (_ : IsDomain B) (_ : IsLocalRing B)
    (_ : IsNoetherianRing B) (p : ℕ) (_ : CharP B p) (_ : Nat.Prime p)
    (g : S →+* B), (e : WithBot ℕ∞) ≤ ringKrullDim B ∧
      (Ideal.span (Set.range (g ∘ z))).radical = maximalIdeal B

theorem specialize_lower (h : Specializes y) (ht : 0 < t) (hw : FiniteWitness y t m) :
    t^e ≤ m := by
  obtain ⟨V,hV,hv⟩ := finite_witness_descend y hw
  obtain ⟨S,hs,z,hz,B,_,_,_,_,p,_,hp,g,hd,hr⟩ := h V hV
  exact finite_witness_prime (g ∘ z) hr hd p hp ht (finite_witness_map z (hv S hs z hz) g)

lemma equichar_via_specialization [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Algebra ℚ A]
    (hr' : (Ideal.span (Set.range y)).radical = maximalIdeal A)
    (hd' : (e : WithBot ℕ∞) ≤ ringKrullDim A)
    (h : Specializes (MvPowerSeries.X (σ:=Fin e) (R:=ResidueField A)))
    (ht : 0 < t) (hm : HasFiltration y t m) : t^e ≤ m := by
  obtain ⟨g,hg,hi,hx⟩ := eqzero_normalization y hr' hd'
  refine specialize_lower _ h ht ⟨A,inferInstance,g,hg,hi,?_⟩
  rwa [show g ∘ MvPowerSeries.X = y from funext hx]
end Specialization

section Contract
open Polynomial
variable {A : Type*} [CommRing A]
lemma contract_poly (I : Ideal A) [IsAdicComplete I A] {w : A} (hw : w ∈ I)
    (b : A) (P : A[X]) : ∃ a, a = b + w * P.eval a := by
  let f : A → A := fun x => b + w * P.eval x
  have step {n : ℕ} {x y : A} (h : x ≡ y [SMOD I ^ n]) :
      f x ≡ f y [SMOD I ^ (n+1)] := by
    rw [SModEq.sub_mem] at *
    simp only [f, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact Ideal.mul_mem_mul hw (SModEq.sub_mem.mp ((SModEq.sub_mem.mpr h).eval P))
  let c : ℕ → A := fun i => f^[i] 0
  have hc (n : ℕ) : c (n+1) = f (c n) := Function.iterate_succ_apply' _ _ _
  have aux (m n : ℕ) (hmn : m ≤ n) : c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal A)] := by
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    induction m generalizing n with
    | zero => simp [SModEq.sub_mem]
    | succ m ih =>
      obtain _|n := n
      · omega
      rw [hc,hc]
      exact step (ih n (by omega))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
  refine ⟨a, sub_eq_zero.mp (IsHausdorff.haus' (I:=I) (a - f a) ?_)⟩
  intro n
  have h := ha n
  have h' := ha (n+1)
  rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at h h' ⊢
  rw [hc] at h'
  rw [SModEq.zero]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (SModEq.sub_mem.mp (h'.symm.trans (step h)))

lemma small_root (I : Ideal A) [IsAdicComplete I A] {w a : A} (hw : w ∈ I)
    (P : A[X]) {r : ℕ} (hr : 0 < r)
    (hd : P.derivative.eval a ∣ w) (hp : w^(r+3) ∣ P.eval a) :
    ∃ z, P.eval z = 0 ∧ w^r ∣ z - a := by
  let d := P.derivative.eval a
  have hq : X^2 ∣ taylor a P - C (P.eval a) - C d * X := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i <;> simp [d,taylor_coeff_zero,taylor_coeff_one]
  obtain ⟨Q,hQ⟩ := hq
  have ht : taylor a P = X^2 * Q + C d * X + C (P.eval a) := by
    rw [← hQ]
    ring
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hp
  have hval : P.eval a = d^2 * w^r * (w * (u^2 * v)) := by
    rw [hv,pow_add,show w^3 = w * (d*u)^2 by rw [← show w = d*u from hu]; ring]
    ring
  obtain ⟨b,hb⟩ := contract_poly I (Ideal.pow_mem_of_mem I hw r hr)
    (-(w * (u^2 * v))) (-(X^2 * Q.comp (C (d*w^r) * X)))
  simp only [eval_neg,eval_mul,eval_pow,eval_X,eval_comp,eval_C] at hb
  refine ⟨d*w^r*b + a, ?_, ⟨d*b,by ring⟩⟩
  rw [← taylor_eval,ht,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_X,hval]
  linear_combination d^2*w^r * hb
end Contract

section ShortRelation
open Polynomial
variable {A B D : Type*} [CommRing A] [IsDomain A] [CharZero A] [CommRing B]
theorem short_relation (f : A[X] →+* B)
    (hf : ∀ a, f (C a) = 0 → a = 0)
    (hex : ∃ P, P ≠ 0 ∧ f P = 0) :
    ∃ P, f P = 0 ∧ f (C P.leadingCoeff) ≠ 0 ∧ f P.derivative ≠ 0 ∧
      ∀ (D : Type*) [CommRing D] [IsDomain D] (g : A[X] →+* D),
        g P = 0 → g (C P.leadingCoeff) ≠ 0 → RingHom.ker f ≤ RingHom.ker g := by
  obtain ⟨P, ⟨hp,hfp⟩, hm⟩ := degree_lt_wf.has_min {P : A[X] | P ≠ 0 ∧ f P = 0} hex
  have hl := leadingCoeff_ne_zero.mpr hp
  refine ⟨P,hfp,fun e => hl (hf _ e),?_,?_⟩
  · intro h
    apply hm P.derivative _ (degree_derivative_lt hp)
    refine ⟨fun he => hp ?_, h⟩
    have he' := eq_C_of_derivative_eq_zero he
    exact he'.trans (by rw [hf _ (he' ▸ hfp : f (C (P.coeff 0)) = 0),map_zero])
  intro D _ _ g hg hgl Q
  simp only [RingHom.mem_ker]
  induction Q using degree_lt_wf.induction with
  | h Q ih =>
    intro hq
    by_cases h : Q = 0
    · rw [h,map_zero]
    have hle : P.degree ≤ Q.degree := le_of_not_gt (hm Q ⟨h,hq⟩)
    have hle' : P.natDegree ≤ Q.natDegree := natDegree_le_natDegree hle
    let R := C Q.leadingCoeff * X^(Q.natDegree - P.natDegree) * P
    have hlt : (C P.leadingCoeff * Q - R).degree < Q.degree := by
      have hd : (C P.leadingCoeff * Q).degree = Q.degree := by rw [degree_mul,degree_C hl,zero_add]
      refine lt_of_lt_of_eq (degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr hl) h) ?_) hd
      · dsimp [R]
        rw [hd,degree_mul,degree_mul,degree_C (leadingCoeff_ne_zero.mpr h),zero_add,
          degree_X_pow,degree_eq_natDegree hp,degree_eq_natDegree h,← Nat.cast_add,
          Nat.sub_add_cancel hle']
      · simp only [R,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]; exact mul_comm _ _
    have hred := ih _ hlt (by simp [R,hfp,hq])
    simp only [map_sub,map_mul,R,hg,mul_zero,sub_zero] at hred
    exact (mul_eq_zero.mp hred).resolve_left hgl
end ShortRelation

section Approx
open IsLocalRing
universe v
variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
abbrev precI (w : D) (n : ℕ) : Ideal D := Ideal.span {w^n}
abbrev redP (w : D) (n : ℕ) := Ideal.Quotient.mk (precI w n)
def truncP (w : D) {m n : ℕ} (h : m ≤ n) :
    (D ⧸ precI w n) →+* D ⧸ precI w m :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w h))
@[simp] lemma truncP_mk (w : D) {m n : ℕ} (h : m ≤ n) (x : D) :
    truncP w h (redP w n x) = redP w m x := rfl

lemma dvd_lift_red [IsLocalRing D] {w x : D} (hw : w ∈ maximalIdeal D)
    {n : ℕ} (hn : 2 ≤ n) (hd : redP w n x ∣ redP w n w) : x ∣ w := by
  obtain ⟨y,hy⟩ := hd
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul,Ideal.Quotient.eq,Ideal.mem_span_singleton] at hy
  obtain ⟨a,ha⟩ := hy
  have hmem : w^(n-1)*a ∈ maximalIdeal D := Ideal.mul_mem_right _ _
    (Ideal.pow_mem_of_mem _ hw _ (by omega))
  apply (isUnit_one_sub_self_of_mem_nonunits _ hmem).dvd_mul_right.mp
  refine ⟨z,?_⟩
  rw [mul_sub,mul_one,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [← ha,sub_sub_cancel]

def CanLift (i : A →+* B) : Prop :=
  ∃ b : B, b ≠ 0 ∧ ∀ r : ℕ, 0 < r → ∃ n : ℕ, ∃ hn : r ≤ n,
    ∀ (D : Type v) [CommRing D] [IsDomain D] [IsLocalRing D]
      [IsAdicComplete (maximalIdeal D) D] (w : D), w ≠ 0 → w ∈ maximalIdeal D →
      ∀ (ψ : A →+* D) (φ : B →+* D ⧸ precI w n),
      (∀ a, φ (i a) = redP w n (ψ a)) → φ b ∣ redP w n w →
      ∃ f : B →+* D, (∀ a, f (i a) = ψ a) ∧
        ∀ x, redP w r (f x) = truncP w hn (φ x)
end Approx

section LiftOne
open Polynomial IsLocalRing
universe v
variable {A B : Type*} [CommRing A] [IsDomain A] [CharZero A] [CommRing B] [IsDomain B]
lemma lift_one (f : A[X] →+* B) (hs : Function.Surjective f)
    (hf : ∀ a, f (C a) = 0 → a = 0) : CanLift.{v} (f.comp C) := by
  classical
  obtain ⟨b,hb,aux⟩ : ∃ b : B, b ≠ 0 ∧
      ∀ (D : Type v) [CommRing D] [IsDomain D] [IsLocalRing D]
        [IsAdicComplete (maximalIdeal D) D] (w : D), w ≠ 0 → w ∈ maximalIdeal D →
        ∀ (ψ : A →+* D) (a : D) (r : ℕ), 0 < r →
        (∀ P, f P = 0 → w^(r+3) ∣ eval₂RingHom ψ a P) →
        (∀ P, f P ∣ b → eval₂RingHom ψ a P ∣ w) →
        ∃ z : D, w^r ∣ z-a ∧ RingHom.ker f ≤ RingHom.ker (eval₂RingHom ψ z) := by
    by_cases hex : ∃ P, P ≠ 0 ∧ f P = 0
    · obtain ⟨P,hp,hl,hd,he⟩ := short_relation f hf hex
      refine ⟨_,mul_ne_zero hl hd,?_⟩
      intro D _ _ _ _ w hw hwm ψ a r hr h0 h1
      have hdw := h1 P.derivative (dvd_mul_left _ _)
      have hlw := h1 (C P.leadingCoeff) (dvd_mul_right _ _)
      obtain ⟨z,hz,hwz⟩ := small_root _ (a:=a) hwm (P.map ψ) hr
        (by rw [derivative_map,eval_map]; exact hdw)
        (by rw [eval_map]; exact h0 P hp)
      refine ⟨z,hwz,he D _ ?_ ?_⟩
      · rw [eval_map] at hz
        exact hz
      · intro hu
        simp only [coe_eval₂RingHom,eval₂_C] at hu hlw
        rw [hu,zero_dvd_iff] at hlw
        exact hw hlw
    · refine ⟨1,one_ne_zero,?_⟩
      intro D _ _ _ _ w _ _ ψ a r _ _ _
      refine ⟨a,by simp,?_⟩
      intro P hp
      have hp0 : P = 0 := Classical.byContradiction fun he => hex ⟨P,he,hp⟩
      rw [hp0]
      exact Ideal.zero_mem _
  refine ⟨b,hb, fun r hr => ⟨r+3,Nat.le_add_right _ _,?_⟩⟩
  intro D _ _ _ _ w hw hwm ψ φ hφ hdiv
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (φ (f X))
  have hv : ∀ P, redP w (r+3) (eval₂RingHom ψ a P) = φ (f P) := by
    suffices H : (redP w (r+3)).comp (eval₂RingHom ψ a) = φ.comp f from
      DFunLike.congr_fun H
    apply Polynomial.ringHom_ext
    · intro x
      simpa only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_C] using (hφ x).symm
    · simpa only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X] using ha
  obtain ⟨z,hz,hker⟩ := aux D w hw hwm ψ a r hr
    (fun P hp => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      ((hv P).trans (by rw [hp,map_zero]))))
    (fun P hp => dvd_lift_red hwm (n:=r+3) (by omega)
      (by rw [hv]; exact dvd_trans (map_dvd φ hp) hdiv))
  let g := f.liftOfSurjective hs ⟨eval₂RingHom ψ z,hker⟩
  have hg (P) : g (f P) = eval₂RingHom ψ z P := RingHom.liftOfSurjective_comp_apply ..
  refine ⟨g,fun x => ?_,?_⟩
  · rw [RingHom.comp_apply,hg,coe_eval₂RingHom,eval₂_C]
  · suffices H : ((redP w r).comp g).comp f = ((truncP w (Nat.le_add_right r 3)).comp φ).comp f by
      intro x
      obtain ⟨P,rfl⟩ := hs x
      exact DFunLike.congr_fun H P
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply,hg,← hv,coe_eval₂RingHom,eval₂_C,truncP_mk]
    · simp only [RingHom.comp_apply,hg,← hv,coe_eval₂RingHom,eval₂_X,truncP_mk]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hz)
end LiftOne

section ComposeLift
open Polynomial
universe v
variable {A B E : Type*} [CommRing A] [CommRing B] [CommRing E]
lemma CanLift.comp [IsDomain E] {i : A →+* B} {j : B →+* E}
    (hi : CanLift.{v} i) (hj : CanLift.{v} j) (hji : Function.Injective j) :
    CanLift.{v} (j.comp i) := by
  obtain ⟨b,hb,hB⟩ := hi
  obtain ⟨e,he,hE⟩ := hj
  refine ⟨j b*e,mul_ne_zero ((map_ne_zero_iff j hji).mpr hb) he,?_⟩
  intro r hr
  obtain ⟨m,hm,hMe⟩ := hE r hr
  obtain ⟨n,hn,hNb⟩ := hB m (hr.trans_le hm)
  refine ⟨n,hm.trans hn,?_⟩
  intro D _ _ _ _ w hw hw' ψ φ hφ hd
  rw [map_mul] at hd
  obtain ⟨g,hg,hg'⟩ := hNb D w hw hw' ψ (φ.comp j) hφ
    (dvd_trans (dvd_mul_right _ _) hd)
  have he' := map_dvd (truncP w hn) (dvd_trans (dvd_mul_left _ _) hd)
  obtain ⟨f,hf,hf'⟩ := hMe D w hw hw' g ((truncP w hn).comp φ) (fun a => (hg' a).symm) he'
  refine ⟨f,fun a => (hf (i a)).trans (hg a),fun x => (hf' x).trans ?_⟩
  change truncP w hm (truncP w hn (φ x)) = _
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (φ x)
  rw [← hy]
  rfl

lemma lift_bijective [Nontrivial B] (i : A →+* B) (hi : Function.Bijective i) :
    CanLift.{v} i := by
  refine ⟨1,one_ne_zero,fun r _ => ⟨r,le_rfl,?_⟩⟩
  intro D _ _ _ _ w _ _ ψ φ hφ _
  let j := (RingEquiv.ofBijective i hi).symm
  have hj (a) : j (i a) = a := (RingEquiv.ofBijective i hi).symm_apply_apply a
  refine ⟨ψ.comp j.toRingHom,fun a => congrArg ψ (hj a),?_⟩
  intro x
  obtain ⟨a,rfl⟩ := hi.2 x
  rw [hφ,truncP_mk,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,hj]

lemma lift_finite_data [Algebra ℤ A] [Algebra.FiniteType ℤ A] [IsDomain B] [CharZero B] (i : A →+* B)
    (hi : Function.Injective i) (V : Set B) (hV : V.Finite) :
    ∃ (S : Subring B) (_ : V ⊆ S) (j : A →+* S),
      (∀ a, (j a : B) = i a) ∧ CanLift.{v} j ∧ Algebra.FiniteType ℤ S := by
  classical
  induction V, hV using Set.Finite.induction_on with
  | empty =>
    refine ⟨i.range,Set.empty_subset _,i.rangeRestrict,fun _ => rfl,
      lift_bijective _ ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩,
      Algebra.FiniteType.of_surjective (show A →ₐ[ℤ] i.range from
        { i.rangeRestrict with commutes' := fun z => by simp }) i.rangeRestrict_surjective⟩
    exact i.rangeRestrict_surjective
  | @insert a V ha hV ih =>
    obtain ⟨S,hS,j,hj,hjl,hfg⟩ := ih
    let t := eval₂RingHom S.subtype a
    have hc (x : S) : t (C x) = x := eval₂_C ..
    let f := t.rangeRestrict
    have hf (x : S) : (f (C x) : B) = x := hc x
    have hinj : Function.Injective (f.comp C) := by
      intro x y he
      exact Subtype.ext ((hf x).symm.trans ((congrArg Subtype.val he).trans (hf y)))
    have hl : CanLift.{v} (f.comp C) := lift_one f t.rangeRestrict_surjective
      (fun x hx => hinj (hx.trans (map_zero _).symm))
    refine ⟨t.range,Set.insert_subset_iff.mpr ⟨⟨X, eval₂_X ..⟩,?_⟩,
      (f.comp C).comp j,fun x => (hf _).trans (hj x),hjl.comp hl hinj,?_⟩
    · intro x hx
      exact ⟨C (⟨x,hS hx⟩ : S),hc _⟩
    · have : Algebra.FiniteType ℤ S := hfg
      let t' : S[X] →ₐ[ℤ] t.range := { f with commutes' := fun z => by simp }
      exact Algebra.FiniteType.of_surjective t' t.rangeRestrict_surjective
end ComposeLift

section MapMonic
open Polynomial
variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
noncomputable def pmapQ (f : A →+* B) {P : A[X]} {Q : B[X]} (h : P.map f = Q) (n : ℕ) :
    (A[X] ⧸ precI P n) →+* (B[X] ⧸ precI Q n) :=
  Ideal.quotientMap _ (mapRingHom f) (by
    rw [precI,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap, map_pow,show mapRingHom f P = Q from h]
    exact Ideal.subset_span (Set.mem_singleton _))

@[simp] lemma pmapQ_mk (f : A →+* B) {P : A[X]} {Q : B[X]} (h : P.map f = Q) (n : ℕ)
    (g : A[X]) : pmapQ f h n (redP P n g) = redP Q n (g.map f) := rfl

lemma pmapQ_inj (f : A →+* B) (hi : Function.Injective f)
    {P : A[X]} {Q : B[X]} (h : P.map f = Q) (hm : P.Monic) (n : ℕ) :
    Function.Injective (pmapQ f h n) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro x hx
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
  change pmapQ _ _ _ (redP _ _ _) = 0 at hx
  rw [pmapQ_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,← h,
    ← Polynomial.map_pow,Polynomial.map_dvd_map f hi (hm.pow _)] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)

lemma finite_test [Algebra.FiniteType ℤ T] (f : T →+* A) :
    ∃ s : Set A, s.Finite ∧ ∀ S : Subring A, s ⊆ S → ∀ t, f t ∈ S := by
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType ℤ T).out
  refine ⟨f '' (s : Set T),s.finite_toSet.image _,?_⟩
  intro S hS t
  have ht : t ∈ Algebra.adjoin ℤ (s : Set T) := by rw [hs]; trivial
  induction ht using Algebra.adjoin_induction with
  | mem a ha => exact hS ⟨a,ha,rfl⟩
  | algebraMap z => simpa using S.intCast_mem z
  | add a b _ _ ha hb => rw [map_add];exact S.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul];exact S.mul_mem ha hb

lemma factor_inj (f : T →+* A) (g : B →+* A) (hg : Function.Injective g)
    (h : ∀ a, f a ∈ g.range) : ∃ u : T →+* B, ∀ a, g (u a) = f a := by
  let e := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he => hg (congrArg Subtype.val he),g.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (f.codRestrict g.range h),fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict g.range h a))

lemma descend_quot [Algebra.FiniteType ℤ T] {W : A[X]} (hw : W.Monic) (n : ℕ)
    (f : T →+* A[X] ⧸ precI W n) (b : T) (hb : f b ∣ redP W n W) :
    ∃ s : Set A, s.Finite ∧ ∀ L : Subring A, s ⊆ L →
      ∃ (P : L[X]) (h : P.map L.subtype = W) (u : T →+* L[X] ⧸ precI P n),
        P.Monic ∧ (∀ a, pmapQ L.subtype h n (u a) = f a) ∧ u b ∣ redP P n P := by
  classical
  obtain ⟨z,hz⟩ := hb
  obtain ⟨v,hv,hh⟩ := finite_test f
  choose R hR using fun x : A[X] ⧸ precI W n => Ideal.Quotient.mk_surjective x
  let F := insert z v
  refine ⟨(W.coeffs : Set A) ∪ ⋃ x ∈ F, ((R x).coeffs : Set A),
    W.coeffs.finite_toSet.union ((hv.insert _).biUnion fun _ _ => Finset.finite_toSet _),?_⟩
  intro L hL
  have lt (p : A[X]) (hp : (p.coeffs : Set A) ⊆ L) : ∃ q, Polynomial.map L.subtype q = p :=
    (mem_lifts p).mp ((lifts_iff_coeffs_subset_range p).mpr fun a ha => ⟨⟨a,hp ha⟩,rfl⟩)
  obtain ⟨P,hP⟩ := lt W (Set.subset_union_left.trans hL)
  have hm := monic_of_injective L.subtype_injective (hP.symm ▸ hw : (P.map L.subtype).Monic)
  let g := pmapQ L.subtype hP n
  have hi := pmapQ_inj L.subtype L.subtype_injective hP hm n
  have hF : F ⊆ g.range := by
    intro x hx
    obtain ⟨q,hq⟩ := lt (R x) fun a ha => hL (Or.inr (Set.mem_iUnion₂.mpr ⟨x,hx,ha⟩))
    exact ⟨redP P n q,by dsimp only [g]; rw [pmapQ_mk,hq];exact hR x⟩
  obtain ⟨u,hu⟩ := factor_inj f g hi (hh _ ((Set.subset_insert _ _).trans hF))
  obtain ⟨z',hz'⟩ := hF (Set.mem_insert _ _)
  refine ⟨P,hP,u,hm,hu,z',hi ?_⟩
  change g _ = g _
  rw [map_mul,hu,hz',← hz]
  exact (pmapQ_mk _ hP _ _).trans (congrArg (redP W n) hP)
end MapMonic

section Cut
open Polynomial IsLocalRing
variable {A T : Type*} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [CommRing T]
lemma weier_cut (f : T →+* PowerSeries A) (b : T)
    (hb : PowerSeries.map (residue A) (f b) ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ (W : A[X]) (F : T →+* A[X] ⧸ precI W n),
      W.Monic ∧ W.coeff 0 ∈ maximalIdeal A ∧ F b ∣ redP W n W ∧
      ∀ (a : T) (P : A[X]), f a = ↑P → F a = redP W n P := by
  have hg : PowerSeries.map (residue A) (f b * PowerSeries.X) ≠ 0 := by
    rw [map_mul,PowerSeries.map_X]
    exact mul_ne_zero hb PowerSeries.X_ne_zero
  obtain ⟨W,u,h⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  have hm := h.isDistinguishedAt
  have hw : (W^n).IsDistinguishedAt (maximalIdeal A) := by
    clear hg
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pow_succ]
      by_cases he : n = 0
      · rwa [he,pow_zero,one_mul]
      · exact (ih (by omega)).mul hm
  let e := hw.algEquivQuotient
  let π := Ideal.Quotient.mk (Ideal.span {((W^n : A[X]) : PowerSeries A)})
  let F := e.symm.toRingEquiv.toRingHom.comp (π.comp f)
  have he (a : T) : e (F a) = π (f a) := e.apply_symm_apply _
  have he' (P : A[X]) : e (redP W n P) = π ↑P := by
    dsimp only [e]
    rw [IsDistinguishedAt.algEquivQuotient_apply]
    rfl
  refine ⟨W,F,hm.monic,?_,?_,fun a P hP => e.injective (by rw [he,hP,he'])⟩
  · change ¬ IsUnit (W.coeff 0)
    intro hu
    have hW : IsUnit (W : PowerSeries A) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr hu
    have ha := hW.mul h.isUnit
    rw [← h.eq_mul,PowerSeries.isUnit_iff_constantCoeff,map_mul,PowerSeries.constantCoeff_X,
      mul_zero] at ha
    exact not_isUnit_zero ha
  · have hd : f b ∣ (W : PowerSeries A) :=
      h.isUnit.dvd_mul_right.mp (by rw [← h.eq_mul];exact dvd_mul_right _ _)
    obtain ⟨z,hz⟩ := map_dvd π hd
    refine ⟨e.symm z, e.injective ?_⟩
    rw [map_mul,he,he',e.apply_symm_apply,hz]

noncomputable def polyQpow {B : Type*} [CommRing B] (W : B[X]) (n : ℕ) :
    (B[X] ⧸ precI W n) →+* (PowerSeries B ⧸ precI (W : PowerSeries B) n) :=
  Ideal.quotientMap _ coeToPowerSeries.ringHom (by
    rw [precI,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_pow,coeToPowerSeries.ringHom_apply]
    exact Ideal.subset_span (Set.mem_singleton _))

@[simp] lemma polyQpow_mk {B : Type*} [CommRing B] (W : B[X]) (n : ℕ) (P : B[X]) :
    polyQpow W n (redP W n P) = redP (W : PowerSeries B) n ↑P := rfl

end Cut

section Direction
open AdicCompletion MvPowerSeries
variable {K : Type*} [Field K] {σ : Type*} [Finite σ]

lemma mps_trunc_approx (p : MvPowerSeries σ K) (n : ℕ) :
    p - (truncTotal n p : MvPowerSeries σ K) ∈
      (Ideal.span (Set.range X) : Ideal (MvPowerSeries σ K)) ^ n := by
  let E := toAdicCompletionAlgEquiv σ K
  let I := MvPolynomial.idealOfVars σ K
  let R := MvPolynomial σ K
  have he : Ideal.map E.toRingEquiv (Ideal.span (Set.range X)) =
      I.map (algebraMap R (AdicCompletion I R)) := by
    simp_rw [I,MvPolynomial.idealOfVars,Ideal.map_span,← Set.range_comp]
    congr 2
    ext1
    simp [E,R,AdicCompletion.algebraMap_apply,← MvPolynomial.coe_X,toAdicCompletion_coe]
  rw [← Ideal.comap_map_of_bijective E.toRingEquiv E.bijective (I:=(Ideal.span (Set.range X) : Ideal (MvPowerSeries σ K)) ^ n),Ideal.mem_comap,Ideal.map_pow,he,
    ← Ideal.map_pow]
  change E _ ∈ ((I ^ n).map (algebraMap R (AdicCompletion I R))).restrictScalars R
  rw [← Ideal.smul_top_eq_map,pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ K),
    LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero]
  change eval I R n (toAdicCompletion σ K p) =
    eval I R n (toAdicCompletion σ K ↑(truncTotal n p))
  rw [toAdicCompletion_coe]
  rfl
end Direction

section LinePolynomial
open MvPolynomial
variable {K : Type*} [Field K] {σ : Type*}
noncomputable def ray (v : σ → K) :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)
lemma ray_degree (p : MvPolynomial σ K) (v : σ → K) :
    (ray v p).natDegree ≤ p.totalDegree := by
  change (eval₂ Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) p).natDegree ≤ _
  rw [eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans
    (by simpa using Nat.mul_le_mul_left (d i) (Polynomial.natDegree_mul_le
      (p:=Polynomial.C (v i)) (q:=Polynomial.X)))

lemma good_ray [Infinite K] (o : σ) (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ v : σ → K, v o = 1 ∧ ray v p ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a : σ → K, eval a (X o * p) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (X_ne_zero o) hp (MvPolynomial.funext fun a => by rw [h,map_zero])
  rw [map_mul,eval_X,mul_ne_zero_iff] at ha
  let v := fun i => a i / a o
  have he : (Polynomial.evalRingHom (a o)).comp (ray v) = eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ray]
    · intro i
      simp [ray,v,div_mul_cancel₀ _ ha.1]
  refine ⟨v,div_self ha.1,fun h => ha.2 ?_⟩
  rw [← he,RingHom.comp_apply,h,map_zero]
end LinePolynomial

section Detect
open MvPowerSeries
variable {K : Type*} [Field K] [Infinite K] {σ : Type*} [Finite σ]
lemma good_direction {F : Type*} [Field F] (s : K →+* F) (o : σ)
    (b : MvPowerSeries σ K) (hb : b ≠ 0) :
    ∃ v : σ → K, v o = 1 ∧ ∀ f : MvPowerSeries σ K →+* PowerSeries F,
      (∀ i, f (X i) = PowerSeries.C (s (v i)) * PowerSeries.X) →
      (∀ a, f (C a) = PowerSeries.C (s a)) → f b ≠ 0 := by
  obtain ⟨m,hm⟩ : ∃ m, coeff m b ≠ 0 := by
    by_contra! h
    exact hb (MvPowerSeries.ext fun m => by rw [h,map_zero])
  let n := m.degree+1
  let P := truncTotal n b
  have hp : P ≠ 0 := by
    intro h
    exact hm ((coeff_truncTotal b (Nat.lt_succ_self m.degree)).symm.trans (by rw [show truncTotal _ b = 0 from h];simp))
  obtain ⟨v,hv,hr⟩ := good_ray o P hp
  refine ⟨v,hv,?_⟩
  intro f hf hc h
  let T := Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom s)
  have he : f.comp MvPolynomial.coeToMvPowerSeries.ringHom = T.comp (ray v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (MvPolynomial.C a : MvPolynomial σ K) = ↑((ray v (MvPolynomial.C a)).map s)
      simp [hc,ray]
    · intro i
      change f (MvPolynomial.X i : MvPolynomial σ K) = ↑((ray v (MvPolynomial.X i)).map s)
      simp [hf,ray]
  have hd : PowerSeries.X ^ n ∣ f (P : MvPowerSeries σ K) := by
    have ht : Ideal.map f (Ideal.span (Set.range X)) ≤ Ideal.span {PowerSeries.X} := by
      rw [Ideal.map_span,Ideal.span_le]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [hf]
      apply Ideal.mem_span_singleton.mpr
      exact dvd_mul_left _ _
    have hh := Ideal.mem_map_of_mem f (mps_trunc_approx b n)
    rw [Ideal.map_pow,map_sub,h,zero_sub,Ideal.neg_mem_iff] at hh
    have hh2 := (pow_le_pow_left' ht n) hh
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hh2
  have hfe : f (P : MvPowerSeries σ K) = ↑((ray v P).map s) := DFunLike.congr_fun he P
  rw [hfe,PowerSeries.X_pow_dvd_iff] at hd
  have hd' : Polynomial.X ^ n ∣ (ray v P).map s :=
    Polynomial.X_pow_dvd_iff.mpr fun d hlt => by simpa using hd d hlt
  have hne : (ray v P).map s ≠ 0 := Polynomial.map_ne_zero hr
  have hle := Polynomial.natDegree_le_of_dvd hd' hne
  rw [Polynomial.natDegree_X_pow] at hle
  exact (Nat.not_le_of_lt (totalDegree_truncTotal_lt b (Nat.succ_ne_zero _)))
    (hle.trans (Polynomial.natDegree_map_le.trans (ray_degree P v)))
end Detect

section Axes
open Polynomial IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}
noncomputable def shear (y c : Fin n → A) : Fin (n+1) → A[X] :=
  Fin.cases X (fun i => C (y i) + C (c i)*X)

@[simp] lemma shear_zero (y c : Fin n → A) : shear y c 0 = X := rfl
@[simp] lemma shear_succ (y c : Fin n → A) (i : Fin n) :
    shear y c i.succ = C (y i) + C (c i)*X := by simp [shear]

lemma shear_map (f : A →+* B) (y c : Fin n → A) (i : Fin (n+1)) :
    (shear y c i).map f = shear (f ∘ y) (f ∘ c) i := by
  cases i using Fin.cases <;> simp

noncomputable def axes (y c : Fin n → A) : Fin (n+1) → PowerSeries A :=
  fun i => ↑(shear y c i)

lemma axes_max [IsLocalRing A] {y : Fin n → A} (hy : Ideal.span (Set.range y) = maximalIdeal A)
    (c : Fin n → A) : Ideal.span (Set.range (axes y c)) = maximalIdeal (PowerSeries A) := by
  let J := Ideal.span (Set.range (axes y c))
  have hm (i) : axes y c i ∈ J := Ideal.subset_span (Set.mem_range_self _)
  have hx : PowerSeries.X ∈ J := by simpa [axes] using hm 0
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ¬ IsUnit (axes y c i)
    rw [PowerSeries.isUnit_iff_constantCoeff]
    cases i using Fin.cases with
    | zero => simp [axes]
    | succ i =>
      have hi : y i ∈ maximalIdeal A := hy ▸ Ideal.subset_span (Set.mem_range_self i)
      simpa [axes] using (show ¬ IsUnit (y i) from hi)
  · have hc : maximalIdeal A ≤ J.comap PowerSeries.C := by
      rw [←hy,Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      have h := hm i.succ
      simp [axes] at h
      exact (J.add_mem_iff_left (J.mul_mem_left (PowerSeries.C (c i)) hx)).mp h
    intro a ha
    have ha' : PowerSeries.constantCoeff a ∈ maximalIdeal A :=
      fun hu => ha (PowerSeries.isUnit_iff_constantCoeff.mpr hu)
    have hdiv : PowerSeries.X ∣ a - PowerSeries.C (PowerSeries.constantCoeff a) :=
      PowerSeries.X_dvd_iff.mpr (by simp)
    exact (J.sub_mem_iff_left (hc ha')).mp (J.mem_of_dvd hdiv hx)
end Axes

section PSFacts
open IsLocalRing MvPowerSeries
variable {K : Type*} [Field K] {n : ℕ}
lemma mps_complete : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) K))
    (MvPowerSeries (Fin n) K) := by
  rw [← eq_maximalIdeal power_max]
  infer_instance
lemma axis_complete : IsAdicComplete (maximalIdeal (PowerSeries (MvPowerSeries (Fin n) K)))
    (PowerSeries (MvPowerSeries (Fin n) K)) := by
  let e := (finSuccEquiv K n).toRingEquiv
  rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective]
  exact (IsAdicComplete.congr_ringEquiv _ e).mpr mps_complete
lemma power_dim_ge (K : Type*) [Field K] (n : ℕ) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) K) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact Order.krullDim_nonneg
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (finSuccEquiv K n).toRingEquiv, Nat.cast_succ]
    exact (add_le_add_left ih _).trans ringKrullDim_succ_le_ringKrullDim_powerseries
end PSFacts

section PowerSpec
open MvPowerSeries IsLocalRing
universe v
def PowerSpec (K : Type v) [Field K] (n : ℕ) : Prop :=
  ∀ V : Set (MvPowerSeries (Fin n) K), V.Finite →
    ∃ (L : Subring (MvPowerSeries (Fin n) K)) (_ : V ⊆ L) (z : Fin n → L)
      (_ : ∀ i, (z i : MvPowerSeries (Fin n) K) = X i)
      (F : Type v) (_ : Field F) (p : ℕ) (_ : CharP F p) (_ : Nat.Prime p)
      (g : L →+* MvPowerSeries (Fin n) F),
      Ideal.span (Set.range (g ∘ z)) = maximalIdeal _

lemma fg_field_char (F : Type*) [Field F] {G : Type*} [CommRing G] [Algebra ℤ G] [Algebra.FiniteType ℤ G]
    (π : G →+* F) (hπ : Function.Surjective π) :
    ∃ p : ℕ, CharP F p ∧ Nat.Prime p := by
  let u : G →ₐ[ℤ] F := { π with commutes' := fun z => by simp }
  have : Algebra.FiniteType ℤ F := Algebra.FiniteType.of_surjective u hπ
  obtain ⟨p,hp⟩ := CharP.exists F
  refine ⟨p,hp,(CharP.char_is_prime_or_zero F p).resolve_right ?_⟩
  intro h
  subst p
  have := CharP.charP_to_charZero F
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hP
    by_cases h : P = ⊥
    · subst P
      rw [eq_bot_iff]
      intro x hx
      have h := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx x)
      change x = 0
      rcases h with h|h <;> nlinarith [sq_nonneg x]
    · have := hP.isMaximal_of_ne_bot h
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := finite_of_finite_type_of_isJacobsonRing ℤ F
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective ℤ F) (Field.toIsField F))

lemma power_base (K : Type v) [Field K] : PowerSpec K 0 := by
  intro V hv
  let L := Algebra.adjoin ℤ V
  have : Algebra.FiniteType ℤ L := L.fg_iff_finiteType.mp
    ⟨hv.toFinset,by simp [L]⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal L
  let F := L ⧸ m
  letI : Field F := Ideal.Quotient.field m
  obtain ⟨p,hp,hp'⟩ := fg_field_char F (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
  refine ⟨L.toSubring,Algebra.subset_adjoin,Fin.elim0,fun i => Fin.elim0 i,F,
    inferInstance,p,hp,hp',C.comp (Ideal.Quotient.mk m),?_⟩
  rw [← eq_maximalIdeal power_max]
  congr 2
  exact funext fun i => Fin.elim0 i
end PowerSpec

section ShearDirection
open MvPowerSeries IsLocalRing
variable {K : Type*} [Field K] [Infinite K] {n : ℕ}
lemma good_shear (b : MvPowerSeries (Fin (n+1)) K) (hb : b ≠ 0) :
    ∃ (c : Fin n → MvPowerSeries (Fin n) K)
      (g : MvPowerSeries (Fin (n+1)) K →+* PowerSeries (MvPowerSeries (Fin n) K)),
      (∀ i, g (X i) = axes X c i) ∧
      PowerSeries.map (residue (MvPowerSeries (Fin n) K)) (g b) ≠ 0 := by
  let A := MvPowerSeries (Fin n) K
  let s := (residue A).comp (C : K →+* A)
  obtain ⟨v,h0,hv⟩ := good_direction s 0 b hb
  let c : Fin n → A := fun i => C (v i.succ)
  have hm : Ideal.span (Set.range (X : Fin n → A)) = maximalIdeal A := eq_maximalIdeal power_max
  have : IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := axis_complete
  obtain ⟨g,hg,hc⟩ := ps_hom (PowerSeries.C.comp (C : K →+* A)) (axes X c)
    (by rw [axes_max hm,(maximalIdeal.isMaximal _).isPrime.radical])
  refine ⟨c,g,hg,hv ((PowerSeries.map (residue A)).comp g) ?_ ?_⟩
  · intro i
    rw [RingHom.comp_apply,hg]
    cases i using Fin.cases with
    | zero => simp [axes,h0]
    | succ i =>
      have hx : (residue A) (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (hm ▸ Ideal.subset_span (Set.mem_range_self i))
      simp [axes,c,s,hx]
  · intro a
    simp [hc,s]
end ShearDirection

section SpecCut
open IsLocalRing MvPowerSeries
universe v
variable {K : Type v} [Field K] {n : ℕ} {T : Type*} [CommRing T] [Algebra.FiniteType ℤ T]

lemma spec_cut (ih : PowerSpec K n) (N : ℕ) (b : T)
    (W : Polynomial (MvPowerSeries (Fin n) K)) (hw : W.Monic) (h0 : W.coeff 0 ∈ maximalIdeal (MvPowerSeries (Fin n) K))
    (c : Fin n → (MvPowerSeries (Fin n) K)) (t : Fin (n+1) → T) (f : T →+* (Polynomial (MvPowerSeries (Fin n) K) ⧸ precI W N))
    (hb : f b ∣ redP W N W) (ht : ∀ i, f (t i) = redP W N (shear X c i)) :
    ∃ (F : Type v) (_ : Field F) (p : ℕ) (_ : CharP F p) (_ : Nat.Prime p)
      (w : PowerSeries (MvPowerSeries (Fin n) F))
      (y : Fin (n+1) → PowerSeries (MvPowerSeries (Fin n) F))
      (φ : T →+* PowerSeries (MvPowerSeries (Fin n) F) ⧸ precI w N),
      w ≠ 0 ∧ w ∈ maximalIdeal _ ∧ φ b ∣ redP w N w ∧
      (∀ i, φ (t i) = redP w N (y i)) ∧ Ideal.span (Set.range y) = maximalIdeal _ := by
  obtain ⟨s,hs,hs'⟩ := descend_quot hw N f b hb
  rw [← eq_maximalIdeal power_max] at h0
  obtain ⟨V,hV,hV'⟩ := span_witness.{v} _ h0
  obtain ⟨L,hL,z,hz,F,_,p,hp,hp',g,hg⟩ := ih (s ∪ V ∪ Set.range c)
    ((hs.union hV).union (Set.finite_range _))
  obtain ⟨P,hP,u,hm,hu,hb'⟩ := hs' L fun a ha => hL (Or.inl (Or.inl ha))
  let Q := P.map g
  let w : PowerSeries (MvPowerSeries (Fin n) F) := ↑Q
  let c' : Fin n → L := fun i => ⟨c i,hL (Or.inr ⟨i,rfl⟩)⟩
  let U := pmapQ g (show P.map g = Q from rfl) N
  let B := MvPowerSeries (Fin n) F
  let φ := (polyQpow Q N).comp (U.comp u)
  refine ⟨F,inferInstance,p,hp,hp',w,axes (g ∘ z) (g ∘ c'),φ,?_,?_,?_,?_,axes_max hg _⟩
  · exact fun h => (hm.map g).ne_zero (Polynomial.coe_injective B
      (show (Q : PowerSeries B) = ↑(0 : Polynomial B) by rw [Polynomial.coe_zero];exact h))
  · let J := (maximalIdeal B).comap g
    have hvl : V ⊆ L.subtype.range := fun a ha => ⟨⟨a,hL (Or.inl (Or.inr ha))⟩,rfl⟩
    obtain ⟨a,ha,he⟩ := hV' L.subtype hvl J (by
      rintro _ ⟨i,rfl⟩
      refine ⟨z i,?_,hz i⟩
      change (g ∘ z) i ∈ maximalIdeal B
      rw [← hg]
      exact Ideal.subset_span (Set.mem_range_self _))
    have ha' : P.coeff 0 = a := L.subtype_injective (by
      rw [he,← hP,Polynomial.coeff_map])
    change ¬ IsUnit (Q : PowerSeries B)
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,
      show Q = P.map g from rfl,Polynomial.coeff_map,ha']
    exact ha
  · have hd := map_dvd ((polyQpow Q N).comp U) hb'
    exact hd
  · intro i
    have ht' : u (t i) = redP P N (shear z c' i) := by
      apply pmapQ_inj L.subtype L.subtype_injective hP hm N
      rw [hu,ht,pmapQ_mk,shear_map,show L.subtype ∘ z = X from funext hz]
      rfl
    simp only [φ,RingHom.comp_apply,ht',U,pmapQ_mk,polyQpow_mk,shear_map]
    rfl
end SpecCut

section PowerInduction
open IsLocalRing MvPowerSeries
universe v
variable {K : Type v} [Field K] [CharZero K] {n : ℕ}
lemma lift_variables {T : Type*} [CommRing T] (j : MvPolynomial (Fin (n+1)) ℤ →+* T)
    {F : Type v} [Field F] (b : T) (r : ℕ) (hr : 1 ≤ r)
    (w : PowerSeries (MvPowerSeries (Fin n) F)) (hw : w ≠ 0) (hwm : w ∈ maximalIdeal _)
    (y : Fin (n+1) → PowerSeries (MvPowerSeries (Fin n) F))
    (φ : T →+* PowerSeries (MvPowerSeries (Fin n) F) ⧸ precI w r)
    (hd : φ b ∣ redP w r w)
    (hc : ∀ i, φ (j (MvPolynomial.X i)) = redP w r (y i))
    (hy : Ideal.span (Set.range y) = maximalIdeal _)
    (h : ∀ (D : Type v) [CommRing D] [IsDomain D] [IsLocalRing D]
      [IsAdicComplete (maximalIdeal D) D] (w : D), w ≠ 0 → w ∈ maximalIdeal D →
      ∀ (ψ : MvPolynomial (Fin (n+1)) ℤ →+* D) (φ : T →+* D ⧸ precI w r),
      (∀ a, φ (j a) = redP w r (ψ a)) → φ b ∣ redP w r w →
      ∃ f : T →+* D, (∀ a, f (j a) = ψ a) ∧
        ∀ x, redP w 1 (f x) = truncP w hr (φ x)) :
    ∃ g : T →+* MvPowerSeries (Fin (n+1)) F,
      Ideal.span (Set.range (fun i => g (j (MvPolynomial.X i)))) = maximalIdeal _ := by
  let D := PowerSeries (MvPowerSeries (Fin n) F)
  have : IsDomain (MvPowerSeries (Fin n) F) := NoZeroDivisors.to_isDomain _
  have : IsDomain D := NoZeroDivisors.to_isDomain _
  have : IsAdicComplete (maximalIdeal D) D := axis_complete
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom D) y
  have hψ (i) : ψ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' _ _ _
  have eq : φ.comp j = (redP w r).comp ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim ((φ.comp j).comp MvPolynomial.C)
        (((redP w r).comp ψ).comp MvPolynomial.C)) a
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,hψ,hc]
  obtain ⟨f,hf,_⟩ := h D w hw hwm ψ φ (DFunLike.congr_fun eq) hd
  let e := (finSuccEquiv F n).symm
  refine ⟨e.toRingHom.comp f,?_⟩
  rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective,← hy, Ideal.map_span,
    ← Set.range_comp]
  congr 2
  funext i
  rw [RingHom.comp_apply,hf,hψ]
  rfl

lemma power_step (ih : PowerSpec K n) : PowerSpec K (n+1) := by
  intro V hv
  let A := MvPowerSeries (Fin (n+1)) K
  let i : MvPolynomial (Fin (n+1)) ℤ →+* A :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom K))
  have hi : Function.Injective i := (MvPolynomial.coe_injective (Fin (n+1)) K).comp
    (MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective)
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  have : CharZero A := charZero_of_injective_ringHom (C_injective (σ:=Fin (n+1)) (R:=K))
  obtain ⟨T,hT,j,hj,⟨b,hb,hL⟩,hfg⟩ := lift_finite_data.{v} i hi V hv
  let t : Fin (n+1) → T := fun a => j (MvPolynomial.X a)
  have ht (a) : (t a : A) = X a := by rw [show (t a : A) = _ from hj _];simp [i]
  obtain ⟨N,hN,h⟩ := hL 1 Nat.one_pos
  obtain ⟨c,g,hg,hb'⟩ := good_shear (b : A) (fun e => hb (Subtype.ext e))
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) K)) (MvPowerSeries (Fin n) K) :=
    mps_complete
  obtain ⟨W,f,hm,h0,hd,hf⟩ := weier_cut (g.comp T.subtype) b hb' N hN
  obtain ⟨F,_,p,hp,hp',w,y,φ,hw,hwm,hb'',hc,hy⟩ :=
    spec_cut ih N b W hm h0 c t f hd fun a => hf _ _ (by
      change g (t a : A) = _
      rw [ht,hg];rfl)
  obtain ⟨u,hu⟩ := lift_variables j b N hN w hw hwm y φ hb'' hc hy h
  exact ⟨T,hT,t,ht,F,inferInstance,p,hp,hp',u,hu⟩

theorem power_spec (K : Type v) [Field K] [CharZero K] (n : ℕ) : PowerSpec K n := by
  induction n with
  | zero => exact power_base K
  | succ n ih => exact power_step ih
end PowerInduction

section RemainingCase
open IsLocalRing
universe v

theorem specialize_charzero (K : Type v) [Field K] [CharZero K] (n : ℕ) :
    Specializes (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) := by
  intro V hV
  obtain ⟨L,hL,z,hz,F,_,p,hp,hp',g,hg⟩ := power_spec K n V hV
  let B := MvPowerSeries (Fin n) F
  have : IsDomain B := NoZeroDivisors.to_isDomain _
  have : CharP B p := charP_of_injective_ringHom
    (MvPowerSeries.C_injective (σ:=Fin n) (R:=F)) p
  exact ⟨L,hL,z,hz,B,inferInstance,inferInstance,inferInstance,inferInstance,p,
    inferInstance,hp',g,power_dim_ge _ _,by rw [hg,(maximalIdeal.isMaximal _).isPrime.radical]⟩

theorem eqzero_lower {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Algebra ℚ A]
    {n m t : ℕ} (y : Fin n → A)
    (hr : (Ideal.span (Set.range y)).radical = maximalIdeal A)
    (hd : (n : WithBot ℕ∞) ≤ ringKrullDim A)
    (ht : 0 < t) (h : HasFiltration y t m) : t^n ≤ m := by
  have : CharZero (ResidueField A) := algebraRat.charZero _
  exact equichar_via_specialization y hr hd (specialize_charzero _ _) ht h

theorem suffice_mixed {R : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {e t : ℕ} (y : Fin e → R) (hd : ringKrullDim R = (e : WithBot ℕ∞))
    (hr : (Ideal.span (Set.range y)).radical = maximalIdeal R)
    (ht : 0 < t)
    (H : ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (maximalIdeal A) A] [IsDomain A] [CharZero A] (u : Fin e → A)
      (p : ℕ), Nat.Prime p → (p : A) ∈ maximalIdeal A → 2 ≤ e → 2 ≤ t →
      (e : WithBot ℕ∞) ≤ ringKrullDim A →
      (Ideal.span (Set.range u)).radical = maximalIdeal A →
      ∀ m : ℕ, HasFiltration u t m → t^e ≤ m) :
    IsLeast {m | HasFiltration y t m} (t^e) := by
  apply suffice_complete_domains y hr hd.ge ht
  intro A _ _ _ _ _ _ u he ht' hd' hr' m h
  apply split_equalCharZero_mixedCharZero A
  · intro hQ
    exact eqzero_lower u hr' hd' ht h
  · intro p hp hm
    obtain ⟨I,hI,hc⟩ := hm.charP_quotient
    have hIp : (p : A) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_natCast]; exact CharP.cast_eq_zero _ _)
    exact H A u p hp (le_maximalIdeal hI hIp) he ht' hd' hr' m h
end RemainingCase
end OMA.S_arxiv_2611_01439
namespace OMA.S_arxiv_2611_01439

section Based
variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

abbrev iq {R : Type*} [CommRing R] (J : Ideal R) := Ideal.Quotient.mk J

/-- A map given on representatives, respecting only the indicated relations. -/
structure ModMap (I : Ideal A) (J : Ideal B) (f : A → B) : Prop where
  one : iq J (f 1) = 1
  add : ∀ a b, iq J (f (a+b)) = iq J (f a) + iq J (f b)
  mul : ∀ a b, iq J (f (a*b)) = iq J (f a) * iq J (f b)
  kill : ∀ a ∈ I, iq J (f a) = 0

def Rep {ι : Type} [Fintype ι] (f : A → B) (e : ι → B) (x : ι → A) :=
  ∑ i, f (x i) * e i

structure Based (I : Ideal A) (J : Ideal B) (f : A → B) : Prop extends ModMap I J f where
  basis : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (e : ι → B),
    (∀ b, ∃ x, iq J b = iq J (Rep f e x)) ∧
    (∀ x, iq J (Rep f e x) = 0 → ∀ i, x i ∈ I)

variable {I : Ideal A} {J : Ideal B} {L : Ideal D} {f : A → B} {g : B → D}

def ModMap.hom (h : ModMap I J f) : A →+* B ⧸ J where
  toFun a := iq J (f a)
  map_one' := h.one
  map_zero' := h.kill 0 (I.zero_mem)
  map_add' := h.add
  map_mul' := h.mul

lemma ModMap.congr (h : ModMap I J f) {a b} (he : iq I a = iq I b) :
    iq J (f a) = iq J (f b) := by
  change h.hom _ = h.hom _
  rw [← sub_eq_zero,← map_sub]
  exact h.kill _ (Ideal.Quotient.eq.mp he)

lemma ModMap.comp (hg : ModMap J L g) (hf : ModMap I J f) : ModMap I L (g ∘ f) := by
  refine ⟨?_,fun a b => ?_,fun a b => ?_,fun a ha => ?_⟩
  · exact (hg.congr (hf.one.trans (map_one (iq J)).symm)).trans hg.one
  · exact (hg.congr ((hf.add a b).trans (map_add (iq J) _ _).symm)).trans (hg.add _ _)
  · exact (hg.congr ((hf.mul a b).trans (map_mul (iq J) _ _).symm)).trans (hg.mul _ _)
  · exact hg.kill _ (Ideal.Quotient.eq_zero_iff_mem.mp (hf.kill a ha))

lemma Based.comp (hg : Based J L g) (hf : Based I J f) : Based I L (g ∘ f) := by
  refine ⟨hg.toModMap.comp hf.toModMap,?_⟩
  obtain ⟨ι,_,_,e,he,he'⟩ := hf.basis
  obtain ⟨κ,_,_,u,hu,hu'⟩ := hg.basis
  let d : κ × ι → D := fun k => g (e k.2)*u k.1
  have H (x : κ × ι → A) : iq L (Rep (g ∘ f) d x) =
      iq L (Rep g u (fun k => Rep f e (fun i => x (k,i)))) := by
    rw [Rep, Fintype.sum_prod_type,Rep,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    change _ = hg.hom (Rep f e _) * _
    simp only [Rep,map_sum,map_mul,Finset.sum_mul,d,Function.comp_apply,mul_assoc]
    rfl
  refine ⟨κ × ι,inferInstance,inferInstance,d,?_,?_⟩
  · intro b
    obtain ⟨y,hy⟩ := hu b
    choose z hz using fun k => he (y k)
    refine ⟨fun k => z k.1 k.2,hy.trans ?_⟩
    rw [H,Rep,Rep,map_sum,map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul,map_mul,hg.congr (hz k)]
  · intro x hx k
    rw [H] at hx
    exact he' _ (Ideal.Quotient.eq_zero_iff_mem.mpr (hu' _ hx k.1)) k.2

lemma Based.surj (h : ModMap I J f) (sur : ∀ y, ∃ x, iq J y = iq J (f x))
    (ker : ∀ x, iq J (f x) = 0 → x ∈ I) : Based I J f := by
  refine ⟨h,Unit,inferInstance,inferInstance,fun _ => 1,?_,?_⟩
  · intro b
    obtain ⟨x,hx⟩ := sur b
    exact ⟨fun _ => x,by simpa [Rep]⟩
  · intro x hx i
    cases i
    exact ker _ (by simpa [Rep] using hx)

end Based

section Relations
variable {A B : Type*} [CommRing A] [CommRing B]
def plusRel (I : Ideal A) (a : A) := I ⊔ Ideal.span {a}
def RegAt (I : Ideal A) (a : A) := ∀ x, a*x ∈ I → x ∈ I
variable {I : Ideal A} {J : Ideal B} {f : A → B} {a : A}
lemma mem_plusRel {x : A} : x ∈ plusRel I a ↔ ∃ z, iq I x = iq I (a*z) := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨z,Ideal.Quotient.eq.mpr (by rw [←e,add_sub_cancel_right];exact hu)⟩
  · rintro ⟨z,hz⟩
    exact Submodule.mem_sup.mpr ⟨_,Ideal.Quotient.eq.mp hz,a*z,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel ..⟩

lemma iq_rel {x y : A} (h : iq I x = iq I y) (a : A) :
    iq (plusRel I a) x = iq (plusRel I a) y :=
  Ideal.Quotient.eq.mpr (Ideal.mem_sup_left (Ideal.Quotient.eq.mp h))

lemma plusRel_eq {x y : A} (h : iq I x = iq I y) : plusRel I x = plusRel I y := by
  ext z
  simp only [mem_plusRel,map_mul,h]

lemma ModMap.base {u : A →+* B} (h : ∀ x ∈ I, u x ∈ J) : ModMap I J u :=
  ⟨by simp,by simp,by simp,fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h _ hx)⟩

lemma rep_mul [Fintype ι] (h : ModMap I J f) (e : ι → B) (x : ι → A) (b : A) :
    iq J (Rep f e (fun i => b*x i)) = iq J (f b)*iq J (Rep f e x) := by
  simp only [Rep,map_sum,map_mul,h.mul,Finset.mul_sum,mul_assoc]

lemma rep_sub [Fintype ι] (h : ModMap I J f) (e : ι → B) (x y : ι → A) :
    iq J (Rep f e (fun i => x i-y i)) = iq J (Rep f e x)-iq J (Rep f e y) := by
  have hs (a b : A) : iq J (f (a-b)) = iq J (f a) - iq J (f b) := map_sub h.hom a b
  simp only [Rep,map_sum,map_mul,hs,Finset.sum_sub_distrib,sub_mul]

lemma Based.reg (h : Based I J f) (ha : RegAt I a) : RegAt J (f a) := by
  obtain ⟨ι,_,_,e,he,hi⟩ := h.basis
  intro b hb
  obtain ⟨x,hx⟩ := he b
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul] at hb
  have hz : ∀ i, x i ∈ I :=
    fun i => ha _ (hi (fun i => a*x i) (by rw [rep_mul h.toModMap,←hx];exact hb) i)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [hx,Rep,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul,h.kill _ (hz i),zero_mul]

lemma Based.adjoin (h : Based I J f) (a : A) : Based (plusRel I a) (plusRel J (f a)) f := by
  let π := Ideal.Quotient.factor (show J ≤ plusRel J (f a) from le_sup_left)
  have ht (x : B) : π (iq J x) = iq (plusRel J (f a)) x := rfl
  refine ⟨⟨(congrArg π h.one).trans (map_one π),fun x y =>
    (congrArg π (h.add x y)).trans (map_add π _ _),fun x y =>
    (congrArg π (h.mul x y)).trans (map_mul π _ _),?_⟩,?_⟩
  · intro x hx
    obtain ⟨z,hz⟩ := mem_plusRel.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_plusRel.mpr
      ⟨f z,(h.congr hz).trans ((h.mul _ _).trans (map_mul (iq J) _ _).symm)⟩)
  obtain ⟨ι,_,_,e,he,hi⟩ := h.basis
  refine ⟨ι,inferInstance,inferInstance,e,fun b =>
    ⟨_,iq_rel (he b).choose_spec _⟩,?_⟩
  intro x hx i
  obtain ⟨b,hb⟩ := mem_plusRel.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨y,hy⟩ := he b
  have hi' := hi (fun i => x i - a*y i) (by
    rw [rep_sub h.toModMap e x (fun i => a*y i),rep_mul h.toModMap,←hy,hb,map_mul,sub_self])
  exact mem_plusRel.mpr ⟨y i, Ideal.Quotient.eq.mpr (hi' i)⟩
end Relations

section PolyBasis
open Polynomial
variable {A : Type*} [CommRing A] {I : Ideal A}
lemma reg_C {a : A} (ha : RegAt I a) : RegAt (I.map C) (C a) := by
  intro f hf
  rw [Ideal.mem_map_C_iff] at hf ⊢
  exact fun i => ha _ (by simpa only [coeff_C_mul] using hf i)

lemma mapC_zero {x : A[X]} : x ∈ I.map C ↔ x.map (iq I) = 0 := by
  rw [Ideal.mem_map_C_iff,Polynomial.ext_iff]
  simp only [coeff_map,Polynomial.coeff_zero,iq,Ideal.Quotient.eq_zero_iff_mem]

lemma reg_monic (I : Ideal A) {P : A[X]} (h : P.Monic) : RegAt (I.map C) P := by
  intro x hx
  rw [mapC_zero,Polynomial.map_mul,mul_comm] at hx
  rw [mapC_zero]
  exact (mem_nonZeroDivisors_iff.mp (h.map (iq I)).mem_nonZeroDivisors).2 (x.map (iq I)) hx

lemma based_monic (I : Ideal A) {P : A[X]} (h : P.Monic) (hn : 0 < P.natDegree) :
    Based I (plusRel (I.map C) P) C := by
  have : Nontrivial A := by
    by_contra! hs
    rw [Subsingleton.elim P 0,natDegree_zero] at hn
    omega
  let n := P.natDegree
  let e (i : Fin n) := (X : A[X]) ^ (i : ℕ)
  have hdeg : P.degree = ↑n := degree_eq_natDegree h.ne_zero
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨ModMap.base (fun x hx => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)),
    Fin n,inferInstance,inferInstance,e,?_,?_⟩
  · intro b
    let r := b %ₘ P
    have hr : r.natDegree < n := by
      by_cases hz : r = 0
      · rw [hz,natDegree_zero];exact hn
      · have hr' : r.degree < P.degree := degree_modByMonic_lt b h
        rw [degree_eq_natDegree hz,hdeg] at hr'
        exact_mod_cast hr'
    refine ⟨fun i => r.coeff i,?_⟩
    have he : Rep C e (fun i => r.coeff i) = r := by
      unfold Rep
      rw [Fin.sum_univ_eq_sum_range (fun i => C (r.coeff i)*X^i) n]
      simpa only [C_mul_X_pow_eq_monomial] using (r.as_sum_range' n hr).symm
    rw [he,Ideal.Quotient.eq]
    apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton,show r = _ from modByMonic_eq_sub_mul_div b P,sub_sub_cancel]
    exact dvd_mul_right _ _
  · intro x hx i
    let r := Rep C e x
    obtain ⟨w,hw⟩ := mem_plusRel.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    have hd : P.map (iq I) ∣ r.map (iq I) := by
      have he := mapC_zero.mp (Ideal.Quotient.eq.mp hw)
      rw [Polynomial.map_sub,Polynomial.map_mul,sub_eq_zero] at he
      exact ⟨_,he⟩
    rcases subsingleton_or_nontrivial (A ⧸ I) with hs|hs
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
    have hlt : (r.map (iq I)).degree < (P.map (iq I)).degree := by
      rw [h.degree_map,hdeg]
      apply lt_of_le_of_lt degree_map_le
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      simp only [r,Rep,e,finsetSum_coeff,coeff_C_mul_X_pow]
      exact Finset.sum_eq_zero fun k _ => if_neg (ne_of_gt (k.isLt.trans_le hj))
    have hz := ((modByMonic_eq_self_iff (h.map _)).mpr hlt).symm.trans
      ((modByMonic_eq_zero_iff_dvd (h.map _)).mpr hd)
    have he := Ideal.mem_map_C_iff.mp (mapC_zero.mpr hz) (i : ℕ)
    simpa [r,Rep,e,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using he
end PolyBasis

section ExchangeRegular
variable {A : Type*} [CommRing A] {I : Ideal A} {a b : A}

lemma RegAt.cancel (ha : RegAt I a) (x y : A)
    (h : iq I (a*x) = iq I (a*y)) : iq I x = iq I y :=
  Ideal.Quotient.eq.mpr (ha _ (by rw [mul_sub];exact Ideal.Quotient.eq.mp h))

lemma RegAt.exchange (ha : RegAt I a) (hb : RegAt (plusRel I a) b) :
    RegAt (plusRel I b) a := by
  intro x hx
  obtain ⟨y,hy⟩ := mem_plusRel.mp hx
  obtain ⟨z,hz⟩ := mem_plusRel.mp (hb y (mem_plusRel.mpr ⟨x,hy.symm⟩))
  refine mem_plusRel.mpr ⟨z,ha.cancel _ _ ?_⟩
  rw [hy,mul_left_comm a b,map_mul,map_mul,hz]

lemma RegAt.thicken (ha : RegAt I a) (hb : RegAt (plusRel I a) b) (n : ℕ) :
    RegAt (plusRel I (a^n)) b := by
  induction n with
  | zero =>
    intro x _
    exact mem_plusRel.mpr ⟨x,by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy⟩ := mem_plusRel.mp hx
    rw [pow_succ',mul_assoc] at hy
    obtain ⟨z,hz⟩ := mem_plusRel.mp (hb x (mem_plusRel.mpr ⟨_,hy⟩))
    have hz' : iq I (b*z) = iq I (a^n*y) := by
      apply ha.cancel
      rw [mul_left_comm,←hy,map_mul,map_mul _ b x,hz]
    obtain ⟨w,hw⟩ := mem_plusRel.mp (ih z (mem_plusRel.mpr ⟨y,hz'⟩))
    exact mem_plusRel.mpr ⟨w,by rw [hz,pow_succ',mul_assoc,map_mul,map_mul,hw]⟩

inductive RegularOver (t : A) : Ideal A → Prop
  | start : RegularOver t ⊥
  | add {I : Ideal A} (a : A) : RegularOver t I → RegAt (plusRel I t) a →
      RegularOver t (plusRel I a)

lemma RegularOver.reg (h : RegularOver a I) (ha : RegAt ⊥ a) : RegAt I a := by
  induction h with
  | start => exact ha
  | add _ _ he ih => exact ih.exchange he

lemma RegularOver.pow (h : RegularOver a I) (ha : RegAt ⊥ a) (n : ℕ) :
    RegularOver (a^n) I := by
  induction h with
  | start => exact .start
  | add b h he ih => exact .add b ih ((h.reg ha).thicken he n)

lemma plusRel_map (I : Ideal A) (a : A) {B : Type*} [CommRing B] (f : A →+* B) :
    (plusRel I a).map f = plusRel (I.map f) (f a) := by
  rw [plusRel,plusRel,Ideal.map_sup,Ideal.map_span,Set.image_singleton]

lemma RegularOver.poly (h : RegularOver a I) :
    RegularOver (Polynomial.C a) (I.map Polynomial.C) := by
  induction h with
  | start => rw [Ideal.map_bot];exact .start
  | add b h he ih =>
    rw [plusRel_map]
    exact .add _ ih (by rw [←plusRel_map];exact reg_C he)
end ExchangeRegular

section Raise
variable {A B : Type*} [CommRing A] [CommRing B]
    {J : Ideal B} {f : A →+* B} {a : A}
lemma rep_add {ι : Type} [Fintype ι] (e : ι → B) (x y : ι → A) :
    Rep f e (fun i => x i+y i) = Rep f e x + Rep f e y := by
  simp only [Rep,map_add,add_mul,Finset.sum_add_distrib]

lemma rep_smul {ι : Type} [Fintype ι] (e : ι → B) (x : ι → A) (a : A) :
    Rep f e (fun i => a*x i) = f a * Rep f e x := by
  simp only [Rep,map_mul,mul_assoc,Finset.mul_sum]

lemma eq_plusRel {x y b : B} : iq (plusRel J b) x = iq (plusRel J b) y ↔
    ∃ t, iq J x = iq J (y+b*t) := by
  rw [Ideal.Quotient.eq,mem_plusRel]
  simp only [map_sub,map_add,sub_eq_iff_eq_add',map_mul]

lemma Based.raise (h : Based (Ideal.span {a}) (plusRel J (f a)) f) (reg : RegAt J (f a))
    (n : ℕ) : Based (Ideal.span {a^n}) (plusRel J (f a^n)) f := by
  refine ⟨ModMap.base ?_,?_⟩
  · intro x hx
    apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton,←map_pow]
    exact map_dvd f (Ideal.mem_span_singleton.mp hx)
  obtain ⟨ι,_,_,e,he,hi⟩ := h.basis
  refine ⟨ι,inferInstance,inferInstance,e,?_,?_⟩
  · induction n with
    | zero =>
      intro b
      refine ⟨0,?_⟩
      rw [eq_plusRel,pow_zero]
      exact ⟨b - Rep f e 0,by rw [one_mul,add_sub_cancel]⟩
    | succ n ih =>
      intro b
      obtain ⟨x,hx⟩ := he b
      obtain ⟨t,ht⟩ := eq_plusRel.mp hx
      obtain ⟨y,hy⟩ := ih t
      obtain ⟨u,hu⟩ := eq_plusRel.mp hy
      refine ⟨fun i => x i + a*y i,eq_plusRel.mpr ⟨u,?_⟩⟩
      rw [ht,rep_add,rep_smul,pow_succ']
      simp only [map_add,map_mul,hu]
      ring
  · induction n with
    | zero =>
      intro x _ i
      simp
    | succ n ih =>
      intro x hx i
      obtain ⟨t,ht⟩ := mem_plusRel.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      rw [pow_succ',mul_assoc] at ht
      have hd (j) : a ∣ x j := Ideal.mem_span_singleton.mp
        (hi x (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_plusRel.mpr ⟨_,ht⟩)) j)
      choose y hy using hd
      rw [show x = fun j => a*y j from funext hy,rep_smul] at ht
      have hy' := ih y (Ideal.Quotient.eq_zero_iff_mem.mpr
        (mem_plusRel.mpr ⟨t,reg.cancel _ _ ht⟩)) i
      rw [Ideal.mem_span_singleton,hy,pow_succ']
      exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp hy')
end Raise

section FrobAmbient
open Polynomial
variable {A : Type*} [CommRing A] {p : ℕ}

def Matched (p : ℕ) (σ : A →+* A) (x y : A) : Prop := (p : A) ∣ σ x - y^p

structure FrobFrame (p : ℕ) (π : A) (σ : A →+* A) : Prop where
  prime : Nat.Prime p
  root : π^p = (p:A)
  reg : ∀ x y, π*x=π*y → x=y
  pre : ∀ x, ∃ y, Matched p σ x y
  post : ∀ y, ∃ x, Matched p σ x y
  detect : ∀ x, (p:A) ∣ σ x → (p:A) ∣ x
  inj : ∀ y, (p:A) ∣ y^p → π ∣ y

noncomputable def frobPolyMap (p : ℕ) (σ : A →+* A) : A[X] →+* A[X] :=
  (expand A p).toRingHom.comp (mapRingHom σ)
@[simp] lemma frobPolyMap_C (σ : A →+* A) (a : A) :
    frobPolyMap p σ (C a) = C (σ a) := by
  change expand A p ((C a).map σ) = _
  rw [map_C,expand_C]

lemma matched_poly_iff (hp : Nat.Prime p) (σ : A →+* A) (x y : A[X]) :
    Matched p (frobPolyMap p σ) x y ↔ ∀ i, Matched p σ (x.coeff i) (y.coeff i) := by
  let I := Ideal.span {(p:A)}
  let f := Ideal.Quotient.mk I
  have zero (a : A) : (p:A) ∣ a ↔ f a = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have zeroP (a : A[X]) : (p:A[X]) ∣ a ↔ a.map f = 0 := by
    rw [←map_natCast (C : A →+* A[X]),C_dvd_iff_dvd_coeff]
    simp only [zero,Polynomial.ext_iff,coeff_map,Polynomial.coeff_zero]
  simp only [Matched,zero,zeroP,map_sub,sub_eq_zero,map_pow,Polynomial.map_sub,Polynomial.map_pow]
  rcases subsingleton_or_nontrivial (A ⧸ I) with h|h
  · exact iff_of_true (Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    ((map_natCast f p).symm.trans ((zero _).mp dvd_rfl))
  have : ExpChar (A ⧸ I) p := ExpChar.prime hp
  change (expand A p (x.map σ)).map f = _ ↔ _
  rw [map_expand,← Polynomial.map_frobenius_expand,Polynomial.map_expand,
    (expand_injective hp.pos).eq_iff,Polynomial.ext_iff]
  simp only [coeff_map,frobenius_def]

variable {π : A} {σ : A →+* A}
lemma FrobFrame.poly (h : FrobFrame p π σ) :
    FrobFrame p (C π) (frobPolyMap p σ) := by
  have hr : ∀ x y : A, Matched p σ x y → Matched p (frobPolyMap p σ) (C x) (C y) := by
    intro x y he
    rw [Matched,frobPolyMap_C,←map_pow,←map_sub,←map_natCast (C : A →+* A[X])]
    exact map_dvd C he
  have add {x y u v : A[X]} (h1 : Matched p (frobPolyMap p σ) x y)
      (h2 : Matched p (frobPolyMap p σ) u v) : Matched p (frobPolyMap p σ) (x+u) (y+v) := by
    rw [matched_poly_iff h.prime] at *
    intro i
    rw [coeff_add,coeff_add,Matched,←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
    let I := Ideal.span {(p:A)}
    let f := Ideal.Quotient.mk I
    change f _ = 0
    rcases subsingleton_or_nontrivial (A ⧸ I) with h'|h'
    · exact Subsingleton.elim _ _
    have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero h.prime).mpr (by
      rw [←map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    have : Fact (Nat.Prime p) := ⟨h.prime⟩
    have aux {a b} (he : Matched p σ a b) : f (σ a) = (f b)^p := by
      rw [←map_pow,Ideal.Quotient.eq,Ideal.mem_span_singleton]
      exact he
    rw [map_sub,map_add,map_add,map_pow,map_add,add_pow_char (p:=p),aux (h1 i),aux (h2 i),sub_self]
  have step {x y : A[X]} (he : Matched p (frobPolyMap p σ) x y) :
      Matched p (frobPolyMap p σ) (x*X) (y*X) := by
    have hx : frobPolyMap p σ X = X^p := by
      change expand A p (X.map σ) = _
      rw [map_X,expand_X]
    rw [Matched,map_mul,hx,mul_pow,←sub_mul]
    exact dvd_mul_of_dvd_left he _
  refine ⟨h.prime,by rw [←map_pow,h.root,map_natCast],?_,?_,?_,?_,?_⟩
  · intro x y e
    ext i
    exact h.reg _ _ (by simpa only [coeff_C_mul] using congrArg (fun P : A[X] => P.coeff i) e)
  · intro x
    induction x using Polynomial.induction_on with
    | C a => obtain ⟨b,hb⟩ := h.pre a; exact ⟨_,hr _ _ hb⟩
    | add a b ha hb => exact ⟨_,add ha.choose_spec hb.choose_spec⟩
    | monomial n a ih => rw [pow_succ,←mul_assoc];exact ⟨_,step ih.choose_spec⟩
  · intro y
    induction y using Polynomial.induction_on with
    | C a => obtain ⟨b,hb⟩ := h.post a; exact ⟨_,hr _ _ hb⟩
    | add a b ha hb => exact ⟨_,add ha.choose_spec hb.choose_spec⟩
    | monomial n a ih => rw [pow_succ,←mul_assoc];exact ⟨_,step ih.choose_spec⟩
  · intro x hx
    rw [← map_natCast (C : A →+* A[X]),C_dvd_iff_dvd_coeff] at hx ⊢
    intro i
    apply h.detect
    specialize hx (i*p)
    change (p : A) ∣ (expand A p (x.map σ)).coeff (i*p) at hx
    rwa [coeff_expand_mul h.prime.pos,coeff_map] at hx
  · intro y hy
    have h0 : Matched p (frobPolyMap p σ) 0 y := by simpa [Matched] using hy
    rw [matched_poly_iff h.prime] at h0
    rw [C_dvd_iff_dvd_coeff]
    intro i
    exact h.inj _ (by simpa [Matched] using h0 i)
end FrobAmbient

section FrobBasis
variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} {π : A} {σ : A →+* A}

lemma matched_iff {x y : A} : Matched p σ x y ↔
    iq (Ideal.span {(p:A)}) (σ x) = (iq (Ideal.span {(p:A)}) y)^p := by
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton, Matched]

lemma iq_add_pow (hp : Nat.Prime p) (x y : A ⧸ Ideal.span {(p:A)}) :
    (x+y)^p = x^p+y^p := by
  rcases subsingleton_or_nontrivial (A ⧸ Ideal.span {(p:A)}) with h|h
  · exact Subsingleton.elim _ _
  have : CharP (A ⧸ Ideal.span {(p:A)}) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by rw [← map_natCast (iq (Ideal.span {(p:A)}))]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact add_pow_char x y p

namespace FrobFrame
variable (H : FrobFrame p π σ)
noncomputable def rt (a : A) : A := (H.pre a).choose

lemma rt_spec (a : A) : Matched p σ a (H.rt a) := (H.pre _).choose_spec
include H
lemma unique_rt {x a : A} (he : Matched p σ x a) :
    iq (Ideal.span {π}) (H.rt x) = iq (Ideal.span {π}) a := by
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  apply H.inj
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem,map_pow,map_sub]
  have h1 := (matched_iff.mp (H.rt_spec x)).symm.trans (matched_iff.mp he)
  let u := iq (Ideal.span {(p:A)})
  have h2 := iq_add_pow H.prime (u (H.rt x) - u a) (u a)
  rw [sub_add_cancel,h1] at h2
  exact add_right_cancel (h2.symm.trans (zero_add _).symm)

lemma rt_based : Based (Ideal.span {(p:A)}) (Ideal.span {π}) H.rt := by
  have hk (x : A) : iq (Ideal.span {π}) (H.rt x) = 0 ↔ x ∈ Ideal.span {(p:A)} := by
    rw [Ideal.mem_span_singleton,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    have h := H.rt_spec x
    rw [Matched] at h
    constructor
    · intro hu
      apply H.detect
      have hu' := pow_dvd_pow_of_dvd hu p
      rw [H.root] at hu'
      exact (dvd_sub_left hu').mp h
    · intro hu
      apply H.inj
      have hu' := map_dvd σ hu
      rw [map_natCast] at hu'
      exact (dvd_sub_right hu').mp h
  refine Based.surj ⟨?_,fun a b => ?_,fun a b => ?_,fun a ha => (hk a).mpr ha⟩ ?_
    (fun a => (hk a).mp)
  · rw [←map_one (iq (Ideal.span {π}))]
    exact H.unique_rt (by simp [Matched])
  · rw [←map_add]
    apply H.unique_rt
    rw [matched_iff,map_add,map_add,map_add,iq_add_pow H.prime,
      matched_iff.mp (H.rt_spec a),matched_iff.mp (H.rt_spec b)]
  · rw [←map_mul]
    apply H.unique_rt
    rw [matched_iff,map_mul,map_mul,map_mul,mul_pow,
      matched_iff.mp (H.rt_spec a),matched_iff.mp (H.rt_spec b)]
  · intro y
    obtain ⟨x,hx⟩ := H.post y
    exact ⟨x,(H.unique_rt hx).symm⟩

lemma rt_pow (x : A) : iq (Ideal.span {π}) (H.rt (x^p)) = iq (Ideal.span {π}) (σ x) :=
  H.unique_rt (by simp [Matched])
end FrobFrame
end FrobBasis

section RelationStep
open Polynomial
variable {A : Type*} [CommRing A] {I : Ideal A}
lemma plusRel_swap (I : Ideal A) (a b : A) : plusRel (plusRel I a) b =
    plusRel (plusRel I b) a := sup_right_comm ..

lemma reg_congr {a b : A} (he : iq I a = iq I b) (h : RegAt I b) : RegAt I a := by
  intro x hx
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul,he,←map_mul,Ideal.Quotient.eq_zero_iff_mem] at hx
  exact h _ hx

noncomputable def relStage (p : ℕ) (I : Ideal A) (u g c : A) :=
  plusRel (plusRel (I.map C) (C g - C u*X)) (X^p-C c)

lemma stage_before {u : A} (g : A) :
    iq (plusRel (I.map C) (C u)) (C g - C u*X) = iq (plusRel (I.map C) (C u)) (C g) := by
  rw [Ideal.Quotient.eq,sub_right_comm,sub_self,zero_sub,Ideal.neg_mem_iff]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right ..))

lemma stage_mod {u : A} (g : A) :
    plusRel (plusRel (I.map C) (C g - C u*X)) (C u) =
      (plusRel (plusRel I u) g).map C := by
  rw [plusRel_swap, plusRel_eq (stage_before g),plusRel_map,plusRel_map]

lemma stage_reg {u g : A} (c : A) {p : ℕ} (hp : 0 < p)
    (hi : RegularOver u I) (hg : RegAt (plusRel I u) g) :
    RegularOver (C u) (relStage p I u g c) := by
  apply RegularOver.add
  · apply RegularOver.add _ hi.poly
    apply reg_congr (stage_before g)
    rw [← plusRel_map]
    exact reg_C hg
  · rw [stage_mod]
    exact reg_monic _ (monic_X_pow_sub_C c hp.ne')

lemma stage_based [Nontrivial A] (u g c : A) {p : ℕ} (hp : 0 < p) :
    Based (plusRel (plusRel I u) g) (plusRel (relStage p I u g c) (C u)) C := by
  rw [relStage,plusRel_swap _ (X^p-C c) (C u),stage_mod]
  apply based_monic _ (monic_X_pow_sub_C c hp.ne')
  rwa [natDegree_X_pow_sub_C]

lemma stage_contains {u g c : A} {p : ℕ} :
    C (g^p-u^p*c) ∈ relStage p I u g c := by
  let J := relStage p I u g c
  have hg : iq J (C g) = iq J (C u*X) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hc : iq J (X^p) = iq J (C c) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  change _ ∈ J
  rw [←Ideal.Quotient.eq_zero_iff_mem]
  change iq J _ = 0
  simp only [map_sub,map_mul,map_pow] at hc hg ⊢
  rw [hg,mul_pow,hc,sub_self]
end RelationStep

section RelationInduction
open Polynomial
universe u
variable {P : Type u} [CommRing P] [Nontrivial P] {I : Ideal P}
   {p : ℕ} {π : P} {σ : P →+* P}
lemma rel_successor (H : FrobFrame p π σ) (hI : RegularOver (p:P) I) :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : Nontrivial Q)
      (i : P →+* Q) (τ : Q →+* Q) (J : Ideal Q),
      FrobFrame p (i π) τ ∧ (∀ t, τ (i t) = i (σ t)) ∧
      RegularOver (i π) J ∧ (∀ t ∈ I, i (σ t) ∈ J) ∧
      Based (plusRel I (p:P)) (plusRel J (i π)) (fun x => i (H.rt x)) := by
  induction hI with
  | start =>
    refine ⟨P,inferInstance,inferInstance,RingHom.id _,σ,⊥,H,fun _ => rfl,.start,?_,?_⟩
    · simp
    · simpa [plusRel] using H.rt_based
  | @add I f hI hf ih =>
    obtain ⟨Q,_,_,i,τ,J,H',hτ,hJ,hi,hb⟩ := ih
    let g := i (H.rt f)
    have he : ∃ c : Q, i (σ f) = g^p-(i π)^p*c := by
      obtain ⟨c,hc⟩ := H.rt_spec f
      refine ⟨-i c,?_⟩
      rw [← map_pow i π p,H.root,sub_eq_iff_eq_add.mp hc,map_add,map_mul]
      unfold g
      simp only [map_pow,mul_neg,sub_neg_eq_add,add_comm]
    obtain ⟨c,hc⟩ := he
    let K := relStage p J (i π) g c
    let j := (C : Q →+* Q[X]).comp i
    refine ⟨Q[X],inferInstance,inferInstance,j,frobPolyMap p τ,K,H'.poly,?_,
      stage_reg c H.prime.pos hJ (hb.reg hf),?_,?_⟩
    · intro t
      simp only [j,RingHom.comp_apply,frobPolyMap_C,hτ]
    · intro t ht
      obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp ht
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [←hxy,map_add,map_add,map_mul,map_mul]
      apply Ideal.add_mem
      · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem C (hi x hx)))
      · apply Ideal.mul_mem_right
        change C (i (σ f)) ∈ K
        rw [hc]
        exact stage_contains
    · rw [plusRel_swap I f]
      exact (stage_based (i π) g c H.prime.pos).comp (hb.adjoin f)
end RelationInduction

section Compat
variable {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} {f g : A → B}

lemma Based.replace (h : Based I J f) (he : ∀ a, iq J (f a) = iq J (g a)) :
    Based I J g := by
  refine ⟨⟨(he 1).symm.trans h.one,?_,?_,?_⟩,?_⟩
  · intro x y; rw [←he,←he,←he,h.add]
  · intro x y; rw [←he,←he,←he,h.mul]
  · intro x hx;rw [←he];exact h.kill _ hx
  obtain ⟨ι,_,_,e,hs,hi⟩ := h.basis
  have eq (x : ι → A) : iq J (Rep f e x) = iq J (Rep g e x) := by
    simp only [Rep,map_sum,map_mul,he]
  exact ⟨ι,inferInstance,inferInstance,e,fun b =>
    ⟨_,(hs b).choose_spec.trans (eq _)⟩,fun x hx => hi _ ((eq x).trans hx)⟩

lemma FrobFrame.isreg {p : ℕ} {π : A} {σ : A →+* A} (h : FrobFrame p π σ) :
    RegAt ⊥ π := fun x hx => h.reg x 0 ((show π*x=0 from hx).trans (mul_zero π).symm)

lemma FrobFrame.reg_nat {p : ℕ} {π : A} {σ : A →+* A} (h : FrobFrame p π σ) :
    RegAt ⊥ (p:A) := by
  rw [←h.root]
  suffices ∀ n : ℕ, RegAt ⊥ (π^n) from this _
  intro n
  induction n with
  | zero => intro x hx;simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ',mul_assoc] at hx
    exact ih _ (h.isreg _ hx)
end Compat

section Stage
universe v
variable {A : Type v} [CommRing A] {p : ℕ} {π : A}

lemma base_raise_pow (H : FrobFrame p π (RingHom.id A)) :
    Based (Ideal.span {π}) (Ideal.span {(p:A)}) (fun x : A => x^p) := by
  have hk (x : A) : iq (Ideal.span {(p:A)}) (x^p) = 0 ↔ x ∈ Ideal.span {π} := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    exact ⟨H.inj x,fun hx => H.root ▸ pow_dvd_pow_of_dvd hx p⟩
  refine Based.surj ⟨by simp,?_,?_,fun a ha => (hk a).mpr ha⟩ ?_ fun a => (hk a).mp
  · intro a b
    rw [map_pow,map_add,iq_add_pow H.prime,map_pow,map_pow]
  · intro a b
    rw [mul_pow,map_mul]
  · intro a
    exact ⟨H.rt a,Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (H.rt_spec a))⟩

structure RootStage (A : Type v) [CommRing A] (p : ℕ) (π : A) where
  P : Type v
  [ring : CommRing P]
  [ne : Nontrivial P]
  i : A →+* P
  σ : P →+* P
  I : Ideal P
  H : FrobFrame p (i π) σ
  fix : ∀ x, σ (i x) = i x
  reg : RegularOver (p:P) I
  free : Based (Ideal.span {(p:A)}) (plusRel I (p:P)) i

instance stageRing (s : RootStage A p π) : CommRing s.P := s.ring
instance stageNontrivial (s : RootStage A p π) : Nontrivial s.P := s.ne
namespace RootStage
variable (s : RootStage A p π)
abbrev R := s.P ⧸ s.I
abbrev fromA := (iq s.I).comp s.i
lemma p_reg : RegAt s.I (p:s.P) := s.reg.reg s.H.reg_nat

set_option maxHeartbeats 650000 in
lemma next_exists (H : FrobFrame p π (RingHom.id A)) :
    ∃ (t : RootStage A p π) (u : s.P →+* t.P),
      (∀ x ∈ s.I, u x ∈ t.I) ∧ (∀ a, u (s.i a) = t.i a) ∧
      (∀ x, ∃ y, u x - y^p ∈ plusRel t.I (p:t.P)) ∧
      (∀ x, x^p ∈ plusRel s.I (p:s.P) → u x ∈ plusRel t.I (t.i π)) := by
  obtain ⟨Q,_,_,i,τ,J,H',hτ,hJ,hi,hb⟩ := rel_successor s.H s.reg
  let j := i.comp s.i
  have hm : Based (Ideal.span {π}) (plusRel J (i (s.i π))) j := by
    apply (hb.comp (s.free.comp (base_raise_pow H))).replace
    intro a
    change iq _ (i (s.H.rt (s.i (a^p)))) = iq _ (i (s.i a))
    rw [map_pow]
    have h := s.H.rt_pow (s.i a)
    rw [s.fix] at h
    exact (ModMap.base (u:=i) (I:=Ideal.span {s.i π}) (J:=plusRel J (i (s.i π)))
      (fun a ha => Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
        (map_dvd _ (Ideal.mem_span_singleton.mp ha))))).congr h
  have ht : RegularOver (p:Q) J := by
    rw [← H'.root]
    exact hJ.pow H'.isreg _
  have he : Based (Ideal.span {(p:A)}) (plusRel J (p:Q)) j := by
    have h := Based.raise (a:=π) (f:=j) (J:=J) hm (hJ.reg H'.isreg) p
    rwa [H.root,show j π ^ p = (p:Q) from H'.root] at h
  let t : RootStage A p π := ⟨Q,j,τ,J,H',fun a => (hτ _).trans
    (congrArg i (s.fix a)),ht,he⟩
  refine ⟨t,i.comp s.σ,hi,fun a => congrArg i (s.fix a),?_,?_⟩
  · intro x
    refine ⟨i (s.H.rt x),Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ?_)⟩
    change (p:Q) ∣ i (s.σ x) - i (s.H.rt x)^p
    rw [←map_pow,←map_sub,← map_natCast i]
    exact map_dvd _ (s.H.rt_spec x)
  · intro x hx
    have h0 := hb.kill _ hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    refine Eq.trans ?_ h0
    exact (ModMap.base (u:=i) (I:=Ideal.span {s.i π}) (J:=plusRel J (i (s.i π)))
      (fun a ha => Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
        (map_dvd _ (Ideal.mem_span_singleton.mp ha))))).congr (s.H.rt_pow x).symm
end RootStage
end Stage

section QuotStage
universe v
variable {A : Type v} [CommRing A] {p : ℕ} {π : A}

lemma plusRel_dvd {B : Type*} [CommRing B] {J : Ideal B} {u x : B} :
    x ∈ plusRel J u ↔ iq J u ∣ iq J x := by
  rw [mem_plusRel]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,ht.trans (map_mul (iq J) _ _)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨a,ht.trans (map_mul (iq J) _ _).symm⟩

lemma based_quot {B : Type*} [CommRing B] {I : Ideal A} {J : Ideal B} {u : B}
    {f : A →+* B} (h : Based I (plusRel J u) f) :
    Based I (Ideal.span {iq J u}) ((iq J).comp f) := by
  let K := Ideal.span {iq J u}
  have hz (x : B) : iq K (iq J x) = 0 ↔ x ∈ plusRel J u := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,plusRel_dvd]
  refine ⟨ModMap.base fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ((hz _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (h.kill _ hx))),?_⟩
  obtain ⟨ι,_,_,e,he,hi⟩ := h.basis
  have hr (x : ι → A) : Rep ((iq J).comp f) (iq J ∘ e) x = iq J (Rep f e x) := by
    simp only [Rep,map_sum,map_mul,RingHom.comp_apply,Function.comp_apply]
  refine ⟨ι,inferInstance,inferInstance,iq J ∘ e,?_,?_⟩
  · intro b
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨x,hx⟩ := he y
    refine ⟨x,?_⟩
    rw [hr,Ideal.Quotient.eq,←map_sub,Ideal.mem_span_singleton,←plusRel_dvd]
    exact Ideal.Quotient.eq.mp hx
  · intro x hx
    rw [hr] at hx
    exact hi x (Ideal.Quotient.eq_zero_iff_mem.mpr ((hz _).mp hx))

def BaseFree (p : ℕ) {B : Type v} [CommRing B] (j : A →+* B) : Prop :=
  (∀ x : B, (p:B)*x = 0 → x=0) ∧
    ∀ k : ℕ, Based (Ideal.span {(p:A)^k}) (Ideal.span {(p:B)^k}) j

def GoodArrow (p : ℕ) (π : A) {B C : Type v} [CommRing B] [CommRing C]
    (j : A →+* B) (k : A →+* C) (u : B →+* C) : Prop :=
  (∀ a, u (j a) = k a) ∧
  (∀ x, ∃ y, (p:C) ∣ u x - y^p) ∧
  (∀ x, (p:B) ∣ x^p → k π ∣ u x)

namespace RootStage
variable (s : RootStage A p π)
lemma free_quot : BaseFree p s.fromA := by
  constructor
  · intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [←map_natCast (iq s.I) p,←map_mul,Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (s.p_reg _ hx)
  · intro k
    have h := s.free
    rw [←map_natCast s.i p] at h
    have he := based_quot (h.raise (by rw [map_natCast];exact s.p_reg) k)
    rw [map_pow,map_natCast,map_natCast] at he
    exact he

lemma arrow (H : FrobFrame p π (RingHom.id A)) :
    ∃ (t : RootStage A p π) (v : s.R →+* t.R), GoodArrow p π s.fromA t.fromA v := by
  obtain ⟨t,u,hu,hf,hs,hi⟩ := s.next_exists H
  let v := Ideal.quotientMap t.I u (show s.I ≤ t.I.comap u from fun a ha => hu a ha)
  refine ⟨t,v,fun a => congrArg (iq t.I) (hf a),?_,?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,hb⟩ := hs a
    rw [plusRel_dvd,map_natCast,map_sub,map_pow] at hb
    exact ⟨_,hb⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact plusRel_dvd.mp (hi a (by rw [plusRel_dvd,map_natCast,map_pow];exact hx))
end RootStage
end QuotStage

section SeqLim
universe u
variable (R : ℕ → Type u) [∀ n, CommRing (R n)]
    (t : ∀ n, R n →+* R (n+1))

def seqMap (n m : ℕ) (h : n ≤ m) : R n →+* R m :=
  Nat.leRec (motive:=fun k _ => R n →+* R k) (RingHom.id _) (fun {k} _ u => (t k).comp u) h

lemma seqMap_refl (n : ℕ) : seqMap R t n n le_rfl = RingHom.id _ :=
  Nat.leRec_self ..

lemma seqMap_succ (i j : ℕ) (h : i ≤ j) :
    seqMap R t i (j+1) (Nat.le_succ_of_le h) = (t j).comp (seqMap R t i j h) :=
  Nat.leRec_succ _ _ h

lemma seqMap_one (i : ℕ) : seqMap R t i (i+1) (Nat.le_succ i) = t i := by
  rw [seqMap_succ R t i i le_rfl,seqMap_refl,RingHom.comp_id]

def IsSeqLim {B : Type u} [CommRing B] (u : ∀ n, R n →+* B) : Prop :=
  (∀ i j h x, u j (seqMap R t i j h x) = u i x) ∧
  (∀ b, ∃ i x, b = u i x) ∧
  (∀ i x, u i x = 0 → ∃ j h, seqMap R t i j h x = 0)

lemma seq_limit_exists :
    ∃ (B : Type u) (_ : CommRing B) (u : ∀ n, R n →+* B), IsSeqLim R t u := by
  let f := seqMap R t
  have : DirectedSystem R (fun i j h => f i j h) := by
    constructor
    · intro i x
      simp [f,seqMap_refl]
    · intro k j i hij hjk x
      unfold f
      induction k, hjk using Nat.le_induction with
      | base => rw [seqMap_refl];rfl
      | succ k h ih =>
        rw [seqMap_succ R t j k h,seqMap_succ R t i k (hij.trans h),RingHom.comp_apply,
          RingHom.comp_apply,ih]
  let B := DirectLimit R f
  let u := DirectLimit.Ring.of R f
  refine ⟨B,inferInstance,u,fun i j h x => DirectLimit.Ring.of_f (f:=f) h x,?_,?_⟩
  · intro b
    obtain ⟨i,x,h⟩ := DirectLimit.exists_eq_mk f b
    exact ⟨i,x,h⟩
  · intro i x h
    exact (DirectLimit.exists_eq_zero (G:=R) (f:=f) ⟨i,x⟩).mp h

variable {R t} {B : Type u} [CommRing B] {u : ∀ n, R n →+* B}
lemma IsSeqLim.succ (h : IsSeqLim R t u) (n) (x) : u (n+1) (t n x) = u n x := by
  rw [←seqMap_one R t n]
  exact h.1 _ _ _ _

lemma IsSeqLim.pair (h : IsSeqLim R t u) (x y : B) :
    ∃ n a b, x = u n a ∧ y = u n b := by
  obtain ⟨i,a,rfl⟩ := h.2.1 x
  obtain ⟨j,b,rfl⟩ := h.2.1 y
  exact ⟨max i j,_,_,(h.1 i _ (le_max_left _ _) a).symm,(h.1 j _ (le_max_right _ _) b).symm⟩
end SeqLim

section FrobLim
universe v
variable {A B : Type v} [CommRing A] [CommRing B] {p : ℕ} {π : A}

def SeqFree (p : ℕ) (j : A →+* B) : Prop :=
  ∃ (R : ℕ → Type v) (_ : ∀ n, CommRing (R n)) (t : ∀ n, R n →+* R (n+1))
    (u : ∀ n, R n →+* B) (i : ∀ n, A →+* R n),
    IsSeqLim R t u ∧ (∀ n a, t n (i n a) = i (n+1) a) ∧ (∀ n a, u n (i n a) = j a) ∧
    ∀ n, BaseFree p (i n)

variable {R : ℕ → Type v} [∀ n, CommRing (R n)] {t : ∀ n, R n →+* R (n+1)}
    {u : ∀ n, R n →+* B} {i : ∀ n, A →+* R n}

lemma IsSeqLim.p_reg (h : IsSeqLim R t u) (hr : ∀ n, BaseFree p (i n))
    {z : B} (hz : (p:B)*z=0) : z = 0 := by
  obtain ⟨n,x,rfl⟩ := h.2.1 z
  obtain ⟨m,e,he⟩ := h.2.2 n ((p:R n)*x) (by rw [map_mul,map_natCast,hz])
  rw [map_mul,map_natCast] at he
  rw [←h.1 n m e,(hr m).1 _ he,map_zero]

lemma IsSeqLim.frob (h : IsSeqLim R t u) (hr : ∀ n, BaseFree p (i n))
    (ha : ∀ n, GoodArrow p π (i n) (i (n+1)) (t n))
    (hπ : π^p=(p:A)) (hp : Nat.Prime p) :
    FrobFrame p (u 0 (i 0 π)) (RingHom.id B) := by
  have h0 (n : ℕ) (a) : u n (i n a) = u 0 (i 0 a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← (ha n).1,h.succ,ih]
  have he : (u 0 (i 0 π))^p=(p:B) := by rw [←map_pow,←map_pow,hπ,map_natCast,map_natCast]
  refine ⟨hp,he,?_,?_,fun y => ⟨y^p,by simp [Matched]⟩,fun _ h => h,?_⟩
  · intro x y e
    apply sub_eq_zero.mp
    apply h.p_reg hr
    rw [←he,←Nat.sub_add_cancel hp.one_le,pow_succ,mul_assoc,mul_sub,e,sub_self,mul_zero]
  · intro z
    obtain ⟨n,x,rfl⟩ := h.2.1 z
    obtain ⟨y,hy⟩ := (ha n).2.1 x
    refine ⟨u (n+1) y,?_⟩
    have H := map_dvd (u (n+1)) hy
    rw [map_sub,h.succ,map_natCast,map_pow] at H
    exact H
  · intro z hz
    obtain ⟨d,hd⟩ := hz
    obtain ⟨n,x,y,rfl,rfl⟩ := h.pair z d
    obtain ⟨m,e,he⟩ := h.2.2 n (x^p-(p:R n)*y) (by
      rw [map_sub,map_pow,map_mul,map_natCast,hd,sub_self])
    rw [map_sub,map_pow,map_mul,map_natCast,sub_eq_zero] at he
    have H := map_dvd (u (m+1)) ((ha m).2.2 _ ⟨_,he⟩)
    rwa [h.succ,h.1,h0] at H

lemma seq_frob_exists (R : ℕ → Type v) [∀ n, CommRing (R n)]
    (i : ∀ n, A →+* R n) (t : ∀ n, R n →+* R (n+1))
    (hr : ∀ n, BaseFree p (i n)) (ha : ∀ n, GoodArrow p π (i n) (i (n+1)) (t n))
    (H : FrobFrame p π (RingHom.id A)) :
    ∃ (B : Type v) (_ : CommRing B) (j : A →+* B) (g : R 0 →+* B),
      j = g.comp (i 0) ∧ FrobFrame p (j π) (RingHom.id B) ∧ SeqFree p j := by
  obtain ⟨B,_,u,h⟩ := seq_limit_exists R t
  refine ⟨B,inferInstance,(u 0).comp (i 0),u 0,rfl,h.frob hr ha H.root H.prime,
    R,inferInstance,t,u,i,h,fun n => (ha n).1,?_,hr⟩
  intro n a
  induction n with
  | zero => rfl
  | succ n ih => rw [← (ha n).1,h.succ,ih]
end FrobLim

section RootAdjoin
open Polynomial
universe v
variable {A : Type v} [CommRing A] {p : ℕ} {π : A}

lemma stage_tower (a : RootStage A p π) (H : FrobFrame p π (RingHom.id A)) :
    ∃ (B : Type v) (_ : CommRing B) (j : A →+* B) (g : a.R →+* B),
      j = g.comp a.fromA ∧ FrobFrame p (j π) (RingHom.id B) ∧ SeqFree p j := by
  choose s t ht using fun b : RootStage A p π => b.arrow H
  let S : ℕ → RootStage A p π := fun n => Nat.recOn n a (fun _ b => s b)
  let R : ℕ → Type v := fun n => (S n).R
  let u : ∀ n, R n →+* R (n+1) := fun n => t (S n)
  exact seq_frob_exists R (fun n => (S n).fromA) u (fun n => (S n).free_quot)
    (fun n => ht (S n)) H

theorem adjoin_monic_frob (H : FrobFrame p π (RingHom.id A))
    (P : A[X]) (hm : P.Monic) (hn : 0 < P.natDegree) :
    ∃ (B : Type v) (_ : CommRing B) (j : A →+* B) (x : B),
      P.eval₂ j x = 0 ∧ FrobFrame p (j π) (RingHom.id B) ∧ SeqFree p j := by
  have hmap : Ideal.span {C (p:A)} = (Ideal.span {(p:A)}).map C := by rw [Ideal.map_span,Set.image_singleton]
  have hp : RegularOver (p:A[X]) (Ideal.span {P}) := by
    rw [← bot_sup_eq (Ideal.span {P})]
    apply RegularOver.add P .start
    rw [plusRel,bot_sup_eq,←map_natCast (C : A →+* A[X]),
      hmap]
    exact reg_monic _ hm
  have hb : Based (Ideal.span {(p:A)}) (plusRel (Ideal.span {P}) (p:A[X])) C := by
    rw [plusRel,sup_comm,←map_natCast (C : A →+* A[X]),hmap]
    exact based_monic _ hm hn
  have : Nontrivial A := by
    by_contra! hs
    rw [Subsingleton.elim P 0,natDegree_zero] at hn
    omega
  let a : RootStage A p π :=
    ⟨A[X],C,_,Ideal.span {P},H.poly,fun x => frobPolyMap_C _ _,hp,hb⟩
  obtain ⟨B,_,j,g,hj,hf,hs⟩ := stage_tower a H
  let G : A[X] →+* B := g.comp (iq a.I)
  refine ⟨B,inferInstance,j,G X,?_,hf,hs⟩
  have eq : eval₂RingHom j (G X) = G := by
    apply Polynomial.ringHom_ext
    · intro x
      rw [coe_eval₂RingHom,eval₂_C,hj]
      rfl
    · rw [coe_eval₂RingHom,eval₂_X]
  change eval₂RingHom j (G X) P = 0
  rw [eq,show G P = g (iq a.I P) from rfl,
    Ideal.Quotient.eq_zero_iff_mem.mpr (show P ∈ a.I from Ideal.mem_span_singleton_self _),
    map_zero]
end RootAdjoin

section Pure
variable {A B : Type*} [CommRing A] [CommRing B] {j : A →+* B}
lemma Based.pure {I : Ideal A} {J : Ideal B} (h : Based I J j) {K : Ideal A}
    (hIK : I ≤ K) {a : A} (ha : j a ∈ K.map j) : a ∈ K := by
  classical
  obtain ⟨ι,_,hne,e,he,hi⟩ := h.basis
  have hp (y : B) (hy : y ∈ K.map j) :
      ∀ b : B, ∃ x : ι → A, (∀ i, x i ∈ K) ∧ iq J (y*b) = iq J (Rep j e x) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      intro b
      obtain ⟨x,hx⟩ := he b
      exact ⟨fun i => a*x i,fun i => K.mul_mem_right _ ha,
        by rw [map_mul,hx,rep_smul,map_mul]⟩
    | zero =>
      intro b
      exact ⟨0,fun _ => K.zero_mem,by simp [Rep]⟩
    | add y z _ _ h1 h2 =>
      intro b
      obtain ⟨x,hx,he⟩ := h1 b
      obtain ⟨w,hw,hw'⟩ := h2 b
      exact ⟨fun i => x i+w i,fun i => K.add_mem (hx i) (hw i),
        by rw [add_mul,map_add,he,hw',rep_add,map_add]⟩
    | smul r y _ h =>
      intro b
      rw [smul_eq_mul,mul_assoc,mul_left_comm r]
      exact h (r*b)
  obtain ⟨k⟩ := hne
  obtain ⟨x,hx,hy⟩ := hp _ ha (e k)
  let v := fun i => if i=k then a else 0
  have hv : Rep j e v = j a * e k := by simp [Rep,v,apply_ite j,ite_mul]
  have hh := hi (fun i => v i-x i) (by
    rw [rep_sub h.toModMap e v x,hv,hy,sub_self]) k
  have := K.add_mem (hIK hh) (hx k)
  simpa [v] using this
end Pure

section SeqPure
universe v
variable {A B : Type v} [CommRing A] [CommRing B] {j : A →+* B} {p : ℕ}

lemma SeqFree.pure (hj : SeqFree p j) {I : Ideal A} {k : ℕ} (hp : (p:A)^k ∈ I)
    {a : A} (ha : j a ∈ I.map j) : a ∈ I := by
  obtain ⟨R,_,t,u,i,h,h1,h2,h3⟩ := hj
  have step (m n : ℕ) (le : m ≤ n) (x) : seqMap R t m n le (i m x) = i n x := by
    induction n, le using Nat.le_induction with
    | base => rw [seqMap_refl];rfl
    | succ n h ih => rw [seqMap_succ R t m n h,RingHom.comp_apply,ih,h1]
  have mem {m n : ℕ} (le : m ≤ n) {y} (hy : y ∈ I.map (i m)) :
      seqMap R t m n le y ∈ I.map (i n) := by
    have hm := Ideal.mem_map_of_mem (seqMap R t m n le) hy
    rwa [Ideal.map_map,show (seqMap R t m n le).comp (i m) = i n from
      RingHom.ext (step m n le)] at hm
  have hl (z : B) (hz : z ∈ I.map j) : ∃ n y, y ∈ I.map (i n) ∧ u n y = z := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,hb,rfl⟩ := hx
      exact ⟨0,i 0 b,Ideal.mem_map_of_mem _ hb,h2 _ _⟩
    | zero => exact ⟨0,0,Ideal.zero_mem _,map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨m,x,hx,rfl⟩ := hx
      obtain ⟨n,y,hy,rfl⟩ := hy
      exact ⟨max m n,_,Ideal.add_mem _ (mem (le_max_left _ _) hx) (mem (le_max_right _ _) hy),
        by rw [map_add,h.1,h.1]⟩
    | smul r z _ hz =>
      obtain ⟨m,x,hx,rfl⟩ := hz
      obtain ⟨n,y,rfl⟩ := h.2.1 r
      exact ⟨max m n,_,Ideal.mul_mem_left _ (seqMap R t n _ (le_max_right _ _) y)
          (mem (le_max_left _ _) hx),by rw [smul_eq_mul,map_mul,h.1,h.1]⟩
  obtain ⟨n,y,hy,he⟩ := hl _ ha
  obtain ⟨m,le,eq⟩ := h.2.2 n (i n a-y) (by rw [map_sub,h2,he,sub_self])
  rw [map_sub,step,sub_eq_zero] at eq
  exact ((h3 m).2 k).pure (by rw [Ideal.span_singleton_le_iff_mem]; exact hp) (by rw [eq];exact mem le hy)
end SeqPure

section NearCover
universe v
variable {A : Type v} [CommRing A]
def NearCover (A : Type v) [CommRing A] (p : ℕ) (π : A) : Prop :=
  ∀ y z : A, ∃ (B : Type v) (_ : CommRing B) (f : A →+* B) (r s : B),
    r^p=f y ∧ s^p=f z ∧
    (∀ x : B, (p:B) ∣ x^p → f π ∣ x) ∧
    (∀ x w : B, (p:B)*x=p*w → x=w) ∧
    ∀ (I : Ideal A) (k : ℕ), (p:A)^k ∈ I → ∀ a, f a ∈ I.map f → a ∈ I
end NearCover

section MakeCover
open Polynomial
universe v
variable {A : Type v} [CommRing A] {p : ℕ} {π : A}

lemma adjoin_root_power {q : ℕ} (hq : 0 < q) (H : FrobFrame p π (RingHom.id A)) (y : A) :
    ∃ (B : Type v) (_ : CommRing B) (j : A →+* B) (r : B),
      r^q = j y ∧ FrobFrame p (j π) (RingHom.id B) ∧ SeqFree p j := by
  rcases subsingleton_or_nontrivial A with ht|ht
  · let R := fun (_ : ℕ) => A
    let t : ∀ n, R n →+* R (n+1) := fun _ => RingHom.id _
    let i : ∀ n, A →+* R n := fun _ => RingHom.id _
    refine ⟨A,inferInstance,RingHom.id _,y,Subsingleton.elim ..,H,R,inferInstance,t,i,i,
      ⟨fun _ _ _ _ => Subsingleton.elim ..,fun b => ⟨0,b,rfl⟩,
       fun n _ _ => ⟨n,le_rfl,Subsingleton.elim ..⟩⟩,fun _ _ => rfl,fun _ _ => rfl,
       fun _ => ⟨fun _ _ => Subsingleton.elim ..,fun k => ?_⟩⟩
    exact Based.surj (ModMap.base (by exact fun a ha => ha)) (fun b => ⟨b,rfl⟩)
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨B,_,j,r,he,hf,hs⟩ := adjoin_monic_frob H (X^q - C y)
    (monic_X_pow_sub_C y hq.ne') (by rw [natDegree_X_pow_sub_C]; exact hq)
  exact ⟨B,inferInstance,j,r,by simpa [sub_eq_zero] using he,hf,hs⟩

theorem near_cover (H : FrobFrame p π (RingHom.id A)) : NearCover A p π := by
  intro y z
  obtain ⟨B,_,f,r,hr,hB,hf⟩ := adjoin_root_power H.prime.pos H y
  obtain ⟨D,_,g,s,hs,hD,hg⟩ := adjoin_root_power H.prime.pos hB (f z)
  refine ⟨D,inferInstance,g.comp f,g r,s,by rw [←map_pow,hr];rfl,hs,hD.inj,?_,?_⟩
  · intro x w he
    exact sub_eq_zero.mp (show x-w ∈ (⊥ : Ideal D) from hD.reg_nat _
      (by rw [mul_sub,he,sub_self];exact Ideal.zero_mem _))
  · intro I k hk a ha
    rw [←Ideal.map_map] at ha
    apply hf.pure hk
    exact hg.pure (I:=I.map f) (k:=k) (by rw [←map_natCast f,←map_pow]; exact Ideal.mem_map_of_mem _ hk) ha
end MakeCover

section Vertical
variable {A : Type*} [CommRing A] {p : ℕ}

lemma cancel_root_pow {π : A} (hπ : π^p = (p : A))
    (reg : ∀ u v : A, (p : A)*u=p*v → u=v)
    (fr : ∀ z : A, (p : A) ∣ z^p → π ∣ z)
    (n : ℕ) {x : A} (hx : (p : A)^n ∣ x^p) : π^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,rfl⟩ := fr x ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans hx)
    obtain ⟨z,hz⟩ := hx
    rw [mul_pow,hπ,pow_succ',mul_assoc] at hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (x:=y) ⟨z,reg _ _ hz⟩)

lemma cancel_frob_pow {π : A} (hπ : π^p = (p : A))
    (reg : ∀ u v : A, (p : A)*u=p*v → u=v)
    (fr : ∀ z : A, (p : A) ∣ z^p → π ∣ z)
    (n k : ℕ) {x : A} (hx : ((p : A)^k)^(p^n) ∣ x^(p^n)) : (p : A)^k ∣ x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ,pow_mul,pow_mul,← pow_mul,← pow_mul,mul_comm _ p] at hx
    have H := cancel_root_pow hπ reg fr _ hx
    rw [mul_left_comm k p,pow_mul,hπ,pow_mul] at H
    exact ih H

lemma small_vertical (hp : Nat.Prime p) {π : A} (hπ : π^p = (p : A))
    (reg : ∀ u v : A, (p : A)*u=p*v → u=v)
    (fr : ∀ z : A, (p : A) ∣ z^p → π ∣ z)
    {a h v : A} {k m : ℕ} (ha : a*a=(p:A)^k*h*a)
    (hv : v^(p^m) = (p:A)) : (p:A)^k ∣ v*a := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt k hp.one_lt
  let q := p^n
  let s := p^(m+n)
  have hq : v^s=(p:A)^q := by rw [show s = p^m*q from pow_add ..,pow_mul,hv]
  have hpow (i : ℕ) : a^(i+1)=((p:A)^k*h)^i*a := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,ih,mul_assoc,ha,←mul_assoc,←pow_succ]
  apply cancel_frob_pow hπ reg fr (m+n)
  change ((p:A)^k)^s ∣ (v*a)^s
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 from pow_ne_zero _ hp.ne_zero)
  rw [mul_pow,hq,hi,hpow,mul_pow,pow_succ',←mul_assoc,←mul_assoc]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (mul_dvd_mul (pow_dvd_pow _ hn.le) dvd_rfl) _) _
end Vertical
lemma sum_roots {B : Type*} [CommRing B] {p : ℕ} (hp : Nat.Prime p)
    (x y z : B) (h : x^p = y^p + z^p) : (p : B) ∣ (x - (y+z))^p := by
  let I : Ideal B := Ideal.span {(p : B)}
  let f := Ideal.Quotient.mk I
  have h0 : (p : B ⧸ I) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = 0
  rcases subsingleton_or_nontrivial (B ⧸ I) with h'|h'
  · exact Subsingleton.elim _ _
  have : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr h0
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [map_pow,map_sub,map_add,sub_pow_char (p:=p),add_pow_char (p:=p),
    ←map_pow,←map_pow,←map_pow,h,map_add,sub_self]

section Saturate
variable {A : Type*} [CommRing A]

lemma remove_factor {w h : A} (hw : ∀ y, w ∣ h*y → w ∣ y)
    (hc : ∀ u v, w*u = w*v → u = v) (n : ℕ) (y : A) (hd : w^n ∣ h*y) : w^n ∣ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := hd
    rw [pow_succ',mul_assoc] at hz
    obtain ⟨u,rfl⟩ := hw _ ⟨_,hz⟩
    rw [mul_left_comm] at hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u ⟨z,hc _ _ hz⟩)

end Saturate

section ApproxDenom
universe u
variable {A : Type u} [CommRing A]
noncomputable def clearsAt (h a v : A) (n : ℕ) : Ideal A :=
  (Ideal.span {v^n} ⊔ Ideal.span {h} : Ideal A).colon {a}

variable {h a b v x π : A} {n m p : ℕ}
lemma clearsAt_iff : x ∈ clearsAt h a v n ↔ ∃ y, v^n ∣ a*x-h*y := by
  rw [clearsAt,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm x]
  change a*x ∈ plusRel (Ideal.span {v^n}) h ↔ _
  rw [mem_plusRel]
  simp only [Ideal.Quotient.eq,Ideal.mem_span_singleton]

lemma clearsAt_down (h' : m ≤ n) : clearsAt h a v n ≤ clearsAt h a v m := by
  intro x hx
  obtain ⟨y,hy⟩ := clearsAt_iff.mp hx
  exact clearsAt_iff.mpr ⟨y,(pow_dvd_pow v h').trans hy⟩

lemma clearsAt_cancel (hh : ∀ y, v ∣ h*y → v ∣ y)
    (hc : ∀ x z, v*x=v*z → x=z) (hx : v*x ∈ clearsAt h a v (n+1)) :
    x ∈ clearsAt h a v n := by
  obtain ⟨y,z,hz⟩ := clearsAt_iff.mp hx
  rw [mul_left_comm,pow_succ',mul_assoc] at hz
  obtain ⟨y',rfl⟩ := hh y ⟨a*x-v^n*z,by rw [mul_sub,←hz,sub_sub_cancel]⟩
  rw [mul_left_comm h,←mul_sub] at hz
  exact clearsAt_iff.mpr ⟨y',z,hc _ _ hz⟩

lemma clearsAt_cancel_pow (hh : ∀ y, v ∣ h*y → v ∣ y)
    (hc : ∀ x z, v*x=v*z → x=z) (hx : v^m*x ∈ clearsAt h a v (n+m)) :
    x ∈ clearsAt h a v n := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_assoc] at hx
    exact ih (clearsAt_cancel hh hc hx)

lemma clearsAt_near (hp : Nat.Prime p) (hr : NearCover A p π) (hπ : π^p=(p:A))
    (hv : v ∣ π) (hm : v^m=(p:A))
    (hab : a*b=0) (hs : a+b=v^p*h)
    (hh : ∀ y, v ∣ h*y → v ∣ y) (hc : ∀ x z, v*x=v*z → x=z)
    (hx : x^p ∈ clearsAt h a v (m*n)) :
    ∃ t, v*x-π*t ∈ clearsAt h a v n := by
  obtain ⟨y,hy⟩ := clearsAt_iff.mp hx
  let z := (v*x)^p-y
  have hz : v^(m*n) ∣ b*x^p-h*z := by
    rw [show b*x^p-h*z = -(a*x^p-h*y) by
      dsimp [z];rw [mul_pow];linear_combination x^p * hs]
    exact dvd_neg.mpr hy
  have hyb : (p:A)^n ∣ b*y := by
    rw [← hm,←pow_mul]
    apply remove_factor hh hc
    have H := dvd_mul_of_dvd_right hy b
    rw [mul_sub,←mul_assoc,mul_comm b a,hab,zero_mul,zero_sub,mul_left_comm b] at H
    exact dvd_neg.mp H
  have hza : (p:A)^n ∣ a*z := by
    rw [← hm,←pow_mul]
    apply remove_factor hh hc
    have H := dvd_mul_of_dvd_right hz a
    rw [mul_sub,←mul_assoc,hab,zero_mul,zero_sub,mul_left_comm a] at H
    exact dvd_neg.mp H
  obtain ⟨B,_,f,r,s,hr',hs',hdiv,reg,back⟩ := hr y z
  obtain ⟨t,ht⟩ := hdiv _ (sum_roots hp (f (v*x)) r s
    (by rw [hr',hs',←map_add,show y+z=(v*x)^p by dsimp [z];ring,map_pow]))
  let K := Ideal.span {v^n} ⊔ Ideal.span {h}
  let J := K ⊔ Ideal.span {a*π}
  have lift (w q : A) (d : B) (hd : d^p=f q) (hu : (p:A)^n ∣ w*q) :
      f w*d ∈ J.map f := by
    have H : (f π)^n ∣ f w*d := by
      apply cancel_root_pow (by rw [←map_pow,hπ,map_natCast]) reg hdiv
      rw [mul_pow,hd,←map_pow,←map_mul,←map_natCast f,←map_pow]
      apply map_dvd
      rw [show w^p=w^(p-1)*w by rw [←pow_succ,Nat.sub_add_cancel hp.one_le],mul_assoc]
      exact dvd_mul_of_dvd_right hu _
    have hK : f (v^n) ∈ J.map f := Ideal.mem_map_of_mem _
      (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    exact Ideal.mem_of_dvd _ (by rw [map_pow];exact (pow_dvd_pow_of_dvd (map_dvd f hv) n).trans H) hK
  have H : a*(v*x) ∈ J := by
    have hj : (p:A)^n ∈ J := Ideal.mem_sup_left (Ideal.mem_sup_left
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd (hv.trans
        (hπ ▸ dvd_pow_self π hp.ne_zero)) n)))
    apply back _ _ hj
    have h1 : f h ∈ J.map f := Ideal.mem_map_of_mem _
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have h2 : f (a*π) ∈ J.map f := Ideal.mem_map_of_mem _
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    rw [map_mul,sub_eq_iff_eq_add.mp ht,mul_add,←mul_assoc,←map_mul,mul_add]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ h2) (Ideal.add_mem _ ?_ (lift a z s hs' hza))
    apply (Ideal.add_mem_iff_left _ (lift b y r hr' hyb)).mp
    rw [←add_mul,←map_add,hs,map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h1)
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp H
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hw
  refine ⟨q,?_⟩
  rw [clearsAt,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,mul_sub,←mul_assoc a π,
    ←he,add_sub_cancel_right]
  exact hu
end ApproxDenom

section ApproxRoot
universe u
variable {A : Type u} [CommRing A] {h a b v π : A} {m p : ℕ}

lemma clearsAt_rise {n : ℕ} {x : A} (hx : x ∈ clearsAt h a v n) :
    v*x ∈ clearsAt h a v (n+1) := by
  obtain ⟨y,hy⟩ := clearsAt_iff.mp hx
  exact clearsAt_iff.mpr ⟨v*y,by rw [pow_succ',mul_left_comm a,mul_left_comm h,← mul_sub]; exact mul_dvd_mul_left v hy⟩

lemma clearsAt_root (hp : Nat.Prime p) (hr : NearCover A p π) (hπ : π^p=(p:A))
    (hv : v^2 ∣ π) (hm : v^m=(p:A)) (hm' : 0 < m)
    (hab : a*b=0) (hs : a+b=v^p*h)
    (hh : ∀ y, v ∣ h*y → v ∣ y) (hc : ∀ x z, v*x=v*z → x=z)
    (n : ℕ) :
    ∃ N : ℕ, ∀ x : A, x^p ∈ clearsAt h a v N → x ∈ clearsAt h a v n := by
  induction n with
  | zero =>
    exact ⟨0,fun x _ => clearsAt_iff.mpr ⟨0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    let d := M+p+n+1
    have hm1 : d ≤ m*d := Nat.le_mul_of_pos_left d hm'
    refine ⟨m*d,?_⟩
    intro x hx
    have hv1 := (dvd_pow_self v (by decide : (2:ℕ) ≠ 0)).trans hv
    obtain ⟨t,ht⟩ := clearsAt_near hp hr hπ hv1 hm hab hs hh hc hx
    obtain ⟨s,hvs⟩ := hv
    rw [hvs,pow_two,mul_assoc,mul_assoc,←mul_sub] at ht
    have hy : x-v*(s*t) ∈ clearsAt h a v (M+p+n) := clearsAt_cancel hh hc ht
    have hpow : (v*(s*t))^p ∈ clearsAt h a v (M+p) := by
      let J := clearsAt h a v (M+p)
      have he : iq J x = iq J (v*(s*t)) :=
        Ideal.Quotient.eq.mpr (clearsAt_down (Nat.le_add_right _ n) hy)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change iq J _ = 0
      rw [map_pow,←he,←map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (clearsAt_down
        ((show M+p ≤ d by dsimp [d];omega).trans hm1) hx)
    rw [mul_pow] at hpow
    have hrise := clearsAt_rise (hM _ (clearsAt_cancel_pow hh hc hpow))
    exact ((clearsAt h a v (n+1)).sub_mem_iff_left hrise).mp
      (clearsAt_down (by have := hp.pos; omega) hy)

theorem clearsAt_root_iter (hp : Nat.Prime p) (hr : NearCover A p π) (hπ : π^p=(p:A))
    (hv : v^2 ∣ π) (hm : v^m=(p:A)) (hm' : 0 < m)
    (hab : a*b=0) (hs : a+b=v^p*h)
    (hh : ∀ y, v ∣ h*y → v ∣ y) (hc : ∀ x z, v*x=v*z → x=z)
    (r n : ℕ) :
    ∃ N : ℕ, ∀ x : A, x^(p^r) ∈ clearsAt h a v N → x ∈ clearsAt h a v n := by
  induction r with
  | zero => exact ⟨n,fun _ hx => by simpa using hx⟩
  | succ r ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := clearsAt_root hp hr hπ hv hm hm' hab hs hh hc M
    exact ⟨N,fun x hx => hM _ (hN _ (by rwa [←pow_mul,←pow_succ]))⟩
end ApproxRoot

section BasicCoord
open TensorProduct
variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {a : A} {ι : Type} [Fintype ι] {e : ι → B}

def ModBasis (a : A) (e : ι → B) : Prop :=
  (∀ b, ∃ x, algebraMap A B a ∣ b - Rep (algebraMap A B) e x) ∧
  (∀ x, algebraMap A B a ∣ Rep (algebraMap A B) e x → ∀ i, a ∣ x i)

lemma Based.modBasis (h : Based (Ideal.span {a}) (Ideal.span {algebraMap A B a})
    (algebraMap A B)) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (e : ι → B),
      ModBasis a e := by
  obtain ⟨ι,ft,ne,e,he,hi⟩ := h.basis
  simp only [Ideal.Quotient.eq,Ideal.mem_span_singleton] at he
  simp only [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hi
  exact ⟨ι,ft,ne,e,he,hi⟩

lemma ModBasis.coords [DecidableEq ι] (h : ModBasis a e) (j : ι) :
    ∃ f : B →ₗ[A] A ⧸ Ideal.span {a}, ∀ i, f (e i) = if i = j then 1 else 0 := by
  choose c hc using h.1
  let I := Ideal.span {a}
  have uniq (b) (x : ι → A) (hx : algebraMap A B a ∣ b - Rep (algebraMap A B) e x) :
      iq I (c b j) = iq I (x j) := by
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
    apply h.2 (fun i => c b i - x i) _ j
    have eq := dvd_sub hx (hc b)
    rwa [sub_sub_sub_cancel_left,show Rep (algebraMap A B) e (c b) - Rep (algebraMap A B) e x =
      Rep (algebraMap A B) e (fun i => c b i - x i) by
        simp only [Rep,map_sub,sub_mul,Finset.sum_sub_distrib]] at eq
  let f : B →ₗ[A] A ⧸ I := {
    toFun b := iq I (c b j)
    map_add' b b' := by
      rw [←map_add]
      apply uniq _ (fun i => c b i + c b' i)
      rw [rep_add,add_sub_add_comm]
      exact dvd_add (hc b) (hc b')
    map_smul' r b := by
      change iq I (c (r • b) j) = r • iq I (c b j)
      change _ = iq I r * iq I (c b j)
      rw [←map_mul]
      apply uniq _ (fun i => r*c b i)
      rw [rep_smul,Algebra.smul_def,←mul_sub]
      exact dvd_mul_of_dvd_right (hc b) _ }
  refine ⟨f,fun i => ?_⟩
  have hu := uniq (e i) (fun k => if i=k then 1 else 0) (by simp [Rep,ite_mul])
  simpa [f,apply_ite (iq I)] using hu

def MDiv (a : A) (x : M) : Prop := ∃ y, x = a • y

lemma one_tmul_div (x : M) :
    ((1 : A ⧸ Ideal.span {a}) ⊗ₜ[A] x) = 0 ↔ MDiv a x := by
  rw [← (quotTensorEquivQuotSMul M (Ideal.span {a})).map_eq_zero_iff,
    quotTensorEquivQuotSMul_mk_one_tmul,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    refine Submodule.smul_induction_on (p:=MDiv a) h ?_ ?_
    · intro r hr x _
      obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨s • x,mul_smul ..⟩
    · intro x y hx hy
      obtain ⟨z,rfl⟩ := hx
      obtain ⟨w,rfl⟩ := hy
      exact ⟨z+w,(smul_add ..).symm⟩
  · rintro ⟨y,rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top

lemma ModBasis.expand (h : ModBasis a e) (z : B ⊗[A] M) :
    ∃ (x : ι → M) (y : B ⊗[A] M), z = (∑ i, e i ⊗ₜ[A] x i) + a • y := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,0,by simp⟩
  | add x y hx hy =>
    obtain ⟨s,z,rfl⟩ := hx
    obtain ⟨t,w,rfl⟩ := hy
    exact ⟨s+t,z+w,by simp only [Pi.add_apply,tmul_add,Finset.sum_add_distrib,smul_add];abel⟩
  | tmul b m =>
    obtain ⟨x,y,hy⟩ := h.1 b
    rw [sub_eq_iff_eq_add'] at hy
    refine ⟨fun i => x i • m,y ⊗ₜ[A] m,?_⟩
    rw [hy,add_tmul,Rep,sum_tmul]
    simp only [← Algebra.smul_def,smul_tmul,tmul_smul]
end BasicCoord
section BasicFlat
open TensorProduct
variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {a : A} {ι : Type} [Fintype ι] {e : ι → B}

lemma ModBasis.get (h : ModBasis a e) (j : ι) (x : ι → M)
    (hx : MDiv a (∑ i, e i ⊗ₜ[A] x i)) : MDiv a (x j) := by
  classical
  obtain ⟨y,hy⟩ := hx
  obtain ⟨f,hf⟩ := h.coords j
  apply (one_tmul_div _).mp
  have z : a • (f.rTensor M y) = 0 := by
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy2 => rw [map_add,smul_add,hx,hy2,add_zero]
    | tmul b m =>
      have ha : a • f b = 0 := by
        change iq (Ideal.span {a}) a * f b = 0
        rw [show iq (Ideal.span {a}) a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self a),zero_mul]
      rw [LinearMap.rTensor_tmul,smul_tmul',ha,zero_tmul]
  rw [←map_smul,←hy,map_sum,Finset.sum_eq_single j] at z
  · simpa [hf] using z
  · intro i _ hne
    simp [hf,hne]
  · simp

lemma ModBasis.flat (h : ModBasis a e) (f : M →ₗ[A] N)
    (hf : ∀ x, MDiv a (f x) → MDiv a x) (z : B ⊗[A] M)
    (hz : MDiv a (f.lTensor B z)) : MDiv a z := by
  obtain ⟨x,y,rfl⟩ := h.expand z
  obtain ⟨b,hb⟩ := hz
  rw [map_add,map_smul,←eq_sub_iff_add_eq,←smul_sub,map_sum] at hb
  simp only [LinearMap.lTensor_tmul] at hb
  have hx (i) := hf (x i) (h.get i (fun k => f (x k)) ⟨_,hb⟩)
  unfold MDiv at hx
  choose u hu using hx
  refine ⟨(∑ i, e i ⊗ₜ[A] u i) + y,?_⟩
  simp only [hu,tmul_smul,smul_add,Finset.smul_sum]

lemma ModBasis.pure [Nonempty ι] (h : ModBasis a e) (x : M)
    (hx : MDiv a ((1:B) ⊗ₜ[A] x)) : MDiv a x := by
  classical
  let j := Classical.arbitrary ι
  obtain ⟨y,hy⟩ := hx
  apply h.get j (fun i => if i=j then x else 0) (by
    refine ⟨(Algebra.lmul A B (e j)).rTensor M y,?_⟩
    rw [←map_smul,←hy,LinearMap.rTensor_tmul,Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [hne]
    · simp) |>.elim fun y hy => ⟨y,by simpa using hy⟩

lemma ModBasis.reg_of_surj {F : Type*} [AddCommGroup F] [Module A F] [Module.Flat A F]
    (f : F →ₗ[A] M) (hs : Function.Surjective f) (h : ModBasis a e) (hb : IsSMulRegular B a)
    (hm : IsSMulRegular M a) : IsSMulRegular (B ⊗[A] M) a := by
  have hsat (x : LinearMap.ker f) (hx : MDiv a ((LinearMap.ker f).subtype x)) : MDiv a x := by
    obtain ⟨y,hy⟩ := hx
    have hz : f y = 0 := by
      apply hm
      change a • f y = a • (0:M)
      rw [smul_zero,←map_smul,←hy]
      exact x.property
    exact ⟨⟨y,hz⟩,Subtype.ext hy⟩
  have he := lTensor_exact (R:=A) (M:=↥(LinearMap.ker f)) (N:=F) (P:=M) (f:=(LinearMap.ker f).subtype) (g:=f) B (LinearMap.exact_subtype_ker_map f) hs
  intro x y hxy
  obtain ⟨z,hz⟩ := LinearMap.lTensor_surjective B hs (x-y)
  obtain ⟨k,hk⟩ := (he (a • z)).mp (by rw [map_smul,hz,smul_sub,sub_eq_zero];exact hxy)
  obtain ⟨w,rfl⟩ := h.flat _ hsat k ⟨z,hk⟩
  rw [map_smul] at hk
  have hw := (hb.rTensor F) hk
  exact sub_eq_zero.mp (hz.symm.trans ((he z).mpr ⟨w,hw⟩))
lemma ModBasis.reg (h : ModBasis a e) (hb : IsSMulRegular B a)
    (hm : IsSMulRegular M a) : IsSMulRegular (B ⊗[A] M) a := by
  exact h.reg_of_surj (Finsupp.linearCombination A id)
    (Finsupp.linearCombination_surjective A Function.surjective_id) hb hm
end BasicFlat

section LinearLimit
open TensorProduct Module.DirectLimit
universe v
variable {A B : Type v} [CommRing A] [AddCommGroup B] [Module A B]
variable {R : ℕ → Type v} [∀ n, AddCommGroup (R n)] [∀ n, Module A (R n)]
    {t : ∀ i j, i ≤ j → R i →ₗ[A] R j} {u : ∀ n, R n →ₗ[A] B}

structure LinLimit (t : ∀ i j, i ≤ j → R i →ₗ[A] R j) (u : ∀ n, R n →ₗ[A] B) : Prop where
  directed : DirectedSystem R (fun i j h => t i j h)
  comp : ∀ i j h x, u j (t i j h x) = u i x
  onto : ∀ b, ∃ i x, u i x = b
  kill : ∀ i x, u i x = 0 → ∃ j h, t i j h x = 0

lemma LinLimit.equiv (h : LinLimit t u) :
    ∃ π : B →ₗ[A] Module.DirectLimit R t, ∀ n x, π (u n x) = of A ℕ R t n x := by
  let g := Module.DirectLimit.lift A ℕ R t u h.comp
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨n,x,rfl⟩ := exists_of z
      simp only [g,lift_of] at hz
      obtain ⟨j,le,e⟩ := h.kill n x hz
      rw [← of_f (f:=t) (hij:=le),e,map_zero]
    · intro z
      obtain ⟨n,x,rfl⟩ := h.onto z
      exact ⟨of A ℕ R t n x,lift_of _ _ _⟩
  let e := LinearEquiv.ofBijective g hg
  refine ⟨e.symm.toLinearMap,fun n x => ?_⟩
  rw [←lift_of (f:=t) u h.comp (i:=n) x]
  exact e.symm_apply_apply _

lemma LinLimit.tensor (h : LinLimit t u) (M : Type v) [AddCommGroup M] [Module A M] :
    LinLimit (A:=A) (B:=B ⊗[A] M) (R:=fun n => R n ⊗[A] M) (fun i j h => (t i j h).rTensor M)
      (fun n => (u n).rTensor M) := by
  have := h.directed
  let f : ∀ i j, i ≤ j → (R i ⊗[A] M) →ₗ[A] (R j ⊗[A] M) :=
    fun i j h => (t i j h).rTensor M
  have hd : DirectedSystem (fun i => R i ⊗[A] M) (fun i j h => f i j h) := by
    constructor
    · intro i x
      change (t i i le_rfl).rTensor M x = x
      rw [show t i i le_rfl = LinearMap.id from LinearMap.ext (fun x => h.directed.map_self x)]
      simp
    · intro k j i a b x
      change (t j k b).rTensor M ((t i j a).rTensor M x) = (t i k _).rTensor M x
      rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,
        show (t j k b).comp (t i j a) = t i k (a.trans b) from
          LinearMap.ext (h.directed.map_map a b)]
  have cp (i j) (e : i ≤ j) (x : R i ⊗[A] M) :
      (u j).rTensor M (f i j e x) = (u i).rTensor M x := by
    rw [show f i j e = (t i j e).rTensor M from rfl,←LinearMap.comp_apply,
      ← LinearMap.rTensor_comp,show (u j).comp (t i j e) = u i from LinearMap.ext (h.comp _ _ _)]
  refine ⟨hd,cp,?_,?_⟩
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,0,map_zero _⟩
    | tmul b m =>
      obtain ⟨n,x,rfl⟩ := h.onto b
      exact ⟨n,x ⊗ₜ[A] m,rfl⟩
    | add x y hx hy =>
      obtain ⟨i,x,rfl⟩ := hx
      obtain ⟨j,y,rfl⟩ := hy
      exact ⟨max i j,f _ _ (le_max_left _ _) x + f _ _ (le_max_right _ _) y,
        by rw [map_add,cp,cp]⟩
  · intro i z hz
    obtain ⟨π,hπ⟩ := h.equiv
    let q := (TensorProduct.toDirectLimit t M).comp (π.rTensor M)
    have eq (x : R i ⊗[A] M) : q ((u i).rTensor M x) =
        of A ℕ (fun n => R n ⊗[A] M) f i x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x m => simp only [q,LinearMap.comp_apply,LinearMap.rTensor_tmul,hπ,toDirectLimit_tmul_of];rfl
      | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    have he := eq z
    rw [hz,map_zero] at he
    obtain ⟨j,le,hj⟩ := exists_eq_of_of_eq (he.symm.trans
      (map_zero (of A ℕ (fun n => R n ⊗[A] M) f i)).symm)
    exact ⟨j,le,hj.trans (map_zero _)⟩
end LinearLimit

section LinDiv
universe v
variable {A B : Type v} [CommRing A] [AddCommGroup B] [Module A B]
variable {R : ℕ → Type v} [∀ n, AddCommGroup (R n)] [∀ n, Module A (R n)]
    {t : ∀ i j, i ≤ j → R i →ₗ[A] R j} {u : ∀ n, R n →ₗ[A] B} {a : A}

lemma LinLimit.div (h : LinLimit t u) (i) (x : R i) (hx : MDiv a (u i x)) :
    ∃ j le, MDiv a (t i j le x) := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨k,y,rfl⟩ := h.onto y
  obtain ⟨j,le,hj⟩ := h.kill (max i k)
    (t i _ (le_max_left i k) x - a • t k _ (le_max_right i k) y)
    (by rw [map_sub,map_smul,h.comp,h.comp,hy,sub_self])
  rw [map_sub,map_smul,sub_eq_zero] at hj
  exact ⟨j,(le_max_left _ _).trans le,_,(h.directed.map_map _ _ x).symm.trans hj⟩

lemma LinLimit.reg (h : LinLimit t u) (hr : ∀ n, IsSMulRegular (R n) a) :
    IsSMulRegular B a := by
  intro x y hxy
  change a • x = a • y at hxy
  obtain ⟨i,z,hz⟩ := h.onto (x-y)
  obtain ⟨j,le,hj⟩ := h.kill i (a • z) (by rw [map_smul,hz,smul_sub,hxy,sub_self])
  rw [map_smul] at hj
  have ht := hr j (hj.trans (smul_zero a).symm)
  rw [←sub_eq_zero,←hz,←h.comp _ _ le,ht,map_zero]
end LinDiv

section SeqLin
universe v
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {p : ℕ}

lemma SeqFree.lin (hj : SeqFree p (algebraMap A B)) :
    ∃ (R : ℕ → Type v) (_ : ∀ n, CommRing (R n)) (_ : ∀ n, Algebra A (R n))
      (f : ∀ i j, i ≤ j → R i →ₐ[A] R j) (g : ∀ i, R i →ₐ[A] B),
      LinLimit (A:=A) (B:=B) (R:=R) (fun i j h => (f i j h).toLinearMap)
        (fun i => (g i).toLinearMap) ∧ ∀ i, BaseFree p (algebraMap A (R i)) := by
  obtain ⟨R,_,t,u,i,h,h1,h2,h3⟩ := hj
  letI : ∀ n, Algebra A (R n) := fun n => (i n).toAlgebra
  have step (m n : ℕ) (le : m ≤ n) (x) : seqMap R t m n le (i m x) = i n x := by
    induction n, le using Nat.le_induction with
    | base => rw [seqMap_refl];rfl
    | succ n h ih => rw [seqMap_succ R t m n h,RingHom.comp_apply,ih,h1]
  let f (m n : ℕ) (le : m ≤ n) : R m →ₐ[A] R n :=
    { seqMap R t m n le with commutes' := step m n le }
  let g (n : ℕ) : R n →ₐ[A] B := { u n with commutes' := h2 n }
  refine ⟨R,inferInstance,inferInstance,f,g,⟨?_,h.1,?_,h.2.2⟩,h3⟩
  · change DirectedSystem R (fun i j h x => seqMap R t i j h x)
    constructor
    · intro i x
      simp [seqMap_refl]
    · intro k j i hij hjk x
      induction k, hjk using Nat.le_induction with
      | base => rw [seqMap_refl];rfl
      | succ k h ih =>
        rw [seqMap_succ R t j k h,seqMap_succ R t i k (hij.trans h),RingHom.comp_apply,
          RingHom.comp_apply,ih]
  · intro b
    obtain ⟨n,x,he⟩ := h.2.1 b
    exact ⟨n,x,he.symm⟩
end SeqLin
section SeqFlat
open TensorProduct
universe v
variable {A B M N : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {p : ℕ}

lemma BaseFree.mb (hb : BaseFree p (algebraMap A B)) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (e : ι → B),
      ModBasis ((p:A)^n) e := by
  apply Based.modBasis
  rw [map_pow,map_natCast]
  exact hb.2 n

lemma BaseFree.mb1 (hb : BaseFree p (algebraMap A B)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (e : ι → B),
      ModBasis (p:A) e := by simpa using hb.mb 1

lemma SeqFree.treg (hj : SeqFree p (algebraMap A B)) (hm : IsSMulRegular M (p:A)) :
    IsSMulRegular (B ⊗[A] M) (p:A) := by
  obtain ⟨R,_,_,f,g,h,hf⟩ := hj.lin
  apply (h.tensor M).reg
  intro i
  obtain ⟨ι,_,_,e,he⟩ := (hf i).mb1
  apply he.reg _ hm
  intro x y hxy
  change (p:A) • x = (p:A) • y at hxy
  simp only [Algebra.smul_def,map_natCast] at hxy
  exact sub_eq_zero.mp ((hf i).1 _ (by rw [mul_sub,hxy,sub_self]))

lemma SeqFree.tpure (hj : SeqFree p (algebraMap A B)) (n : ℕ) (x : M)
    (hx : MDiv ((p:A)^n) ((1:B) ⊗ₜ[A] x)) : MDiv ((p:A)^n) x := by
  obtain ⟨R,_,_,f,g,h,hf⟩ := hj.lin
  obtain ⟨j,le,hj⟩ := (h.tensor M).div 0 ((1:R 0) ⊗ₜ[A] x)
    (a:=(p:A)^n) (by simpa using hx)
  obtain ⟨ι,_,_,e,he⟩ := (hf j).mb n
  apply he.pure
  simpa using hj

lemma SeqFree.tflat (hj : SeqFree p (algebraMap A B)) (n : ℕ) (l : M →ₗ[A] N)
    (hl : ∀ x, MDiv ((p:A)^n) (l x) → MDiv ((p:A)^n) x) (z : B ⊗[A] M)
    (hz : MDiv ((p:A)^n) (l.lTensor B z)) : MDiv ((p:A)^n) z := by
  obtain ⟨R,_,_,f,g,h,hf⟩ := hj.lin
  obtain ⟨i,x,rfl⟩ := (h.tensor M).onto z
  have eq {S T : Type v} [AddCommGroup S] [AddCommGroup T] [Module A S] [Module A T]
      (u : S →ₗ[A] T) (y : S ⊗[A] M) :
      l.lTensor T (u.rTensor M y) = u.rTensor N (l.lTensor S y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul => rfl
  rw [eq] at hz
  obtain ⟨j,le,hj⟩ := (h.tensor N).div i _ hz
  rw [←eq] at hj
  obtain ⟨ι,_,_,e,he⟩ := (hf j).mb n
  obtain ⟨y,hy⟩ := he.flat l hl _ hj
  exact ⟨(g j).toLinearMap.rTensor M y,by rw [←(h.tensor M).comp i j le x,hy,map_smul]⟩
end SeqFlat
section TensorHom
open TensorProduct
variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C]

lemma tensor_hom (f : B →+* D) (g : C →+* D)
    (h : ∀ a : A, f (algebraMap A B a) = g (algebraMap A C a)) :
    ∃ l : (B ⊗[A] C) →+* D, ∀ b c, l (b ⊗ₜ[A] c) = f b * g c := by
  letI : Algebra A D := (f.comp (algebraMap A B)).toAlgebra
  let F : B →ₐ[A] D := { f with commutes' := fun _ => rfl }
  let G : C →ₐ[A] D := { g with commutes' := fun a => (h a).symm }
  exact ⟨(Algebra.TensorProduct.productMap F G).toRingHom,fun _ _ => rfl⟩

variable {p : ℕ} {π : A}
lemma iq_map_congr (f : A →+* D) {J : Ideal D} (h : f π ∈ J) {x y : A}
    (e : iq (Ideal.span {π}) x = iq (Ideal.span {π}) y) : iq J (f x) = iq J (f y) := by
  rw [Ideal.Quotient.eq,←map_sub]
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  rw [hu,map_mul]
  exact Ideal.mul_mem_right _ _ h

noncomputable def FrobFrame.rtMap (H : FrobFrame p π (RingHom.id A))
    (f : A →+* D) {J : Ideal D} (h : f π ∈ J) : A →+* D ⧸ J :=
  let h' : ModMap (Ideal.span {π}) J f := ModMap.base (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ h)
  (h'.comp H.rt_based.toModMap).hom

lemma FrobFrame.rt_natural (H : FrobFrame p π (RingHom.id A)) (f : A →+* D)
    (G : FrobFrame p (f π) (RingHom.id D)) (a : A) :
    iq (Ideal.span {f π}) (G.rt (f a)) = iq (Ideal.span {f π}) (f (H.rt a)) := by
  apply G.unique_rt
  have e := map_dvd f (H.rt_spec a)
  simpa only [Matched,map_natCast,map_sub,map_pow,RingHom.id_apply] using e

lemma FrobFrame.tensor_inv (H : FrobFrame p π (RingHom.id A))
    (G : FrobFrame p (algebraMap A B π) (RingHom.id B))
    (F : FrobFrame p (algebraMap A C π) (RingHom.id C)) :
    let J := Ideal.span {algebraMap A (B ⊗[A] C) π}
    ∃ l : (B ⊗[A] C) →+* (B ⊗[A] C) ⧸ J, ∀ z, l (z^p) = iq J z := by
  intro J
  let f : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let g : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  have hf : f.toRingHom (algebraMap A B π) ∈ J := by
    change f _ ∈ J
    rw [f.commutes]
    exact Ideal.mem_span_singleton_self _
  have hg : g.toRingHom (algebraMap A C π) ∈ J := by
    change g _ ∈ J
    rw [g.commutes]
    exact Ideal.mem_span_singleton_self _
  have cmp (a : A) : G.rtMap f.toRingHom hf (algebraMap A B a) =
      F.rtMap g.toRingHom hg (algebraMap A C a) := by
    refine (iq_map_congr _ hf (H.rt_natural _ G _)).trans
      (Eq.trans ?_ (iq_map_congr _ hg (H.rt_natural _ F _)).symm)
    change iq J (f _) = iq J (g _)
    rw [f.commutes,g.commutes]
  obtain ⟨l,hl⟩ := tensor_hom _ _ cmp
  have van : l (p:B ⊗[A] C) = 0 := by
    rw [map_natCast,←map_natCast (iq J),Ideal.Quotient.eq_zero_iff_mem]
    have hπ : algebraMap A (B ⊗[A] C) π ∈ J := Ideal.mem_span_singleton_self _
    have u := J.pow_mem_of_mem hπ p H.prime.pos
    rwa [←map_pow,H.root,map_natCast] at u
  have lad (x y : B ⊗[A] C) : l ((x+y)^p) = l (x^p)+l (y^p) := by
    have hh := iq_add_pow H.prime (iq (Ideal.span {(p:B ⊗[A] C)}) x) (iq _ y)
    rw [←map_add,←map_pow,←map_pow,←map_pow,←map_add] at hh
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh)
    rw [←map_add,←sub_eq_zero,←map_sub,hr,map_mul,van,zero_mul]
  refine ⟨l,?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp [zero_pow H.prime.pos.ne']
  | add x y hx hy => rw [lad,hx,hy,map_add]
  | tmul b c =>
    rw [Algebra.TensorProduct.tmul_pow,hl]
    refine (congrArg₂ (·*·) (iq_map_congr _ hf (G.rt_pow b))
      (iq_map_congr _ hg (F.rt_pow c))).trans ?_
    change iq J (b ⊗ₜ[A] (1:C)) * iq J ((1:B) ⊗ₜ[A] c) = _
    rw [←map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
end TensorHom

section TensorFrob
open TensorProduct
universe v
variable {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {p : ℕ} {π : A}

lemma mul_cancel_of_root {u : A} {n : ℕ} (hu : u^n = (p:A)) (hn : 0 < n)
    (hr : ∀ x y : A, (p:A)*x=p*y → x=y) (x y : A) (he : u*x=u*y) : x=y := by
  cases n with
  | zero => omega
  | succ n => apply hr;rw [←hu,pow_succ,mul_assoc,he,←mul_assoc]

lemma FrobFrame.pcancel (H : FrobFrame p π (RingHom.id A)) :
    ∀ x y : A, (p:A)*x=p*y → x=y := by
  rw [←H.root]
  suffices ∀ n : ℕ, ∀ x y : A, π^n*x=π^n*y → x=y from this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x y h
    rw [pow_succ',mul_assoc,mul_assoc] at h
    exact ih _ _ (H.reg _ _ h)

lemma FrobFrame.tensor_pre
    (G : FrobFrame p (algebraMap A B π) (RingHom.id B))
    (F : FrobFrame p (algebraMap A C π) (RingHom.id C)) (x : B ⊗[A] C) :
    ∃ y, Matched p (RingHom.id (B ⊗[A] C)) x y := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp [Matched,zero_pow G.prime.pos.ne']⟩
  | add x y hx hy =>
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨b+c,by rw [matched_iff,map_add,map_add,map_add,iq_add_pow G.prime,matched_iff.mp hb,matched_iff.mp hc]⟩
  | tmul b c =>
    obtain ⟨x,hx⟩ := G.pre b
    obtain ⟨y,hy⟩ := F.pre c
    let f : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
    let g : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
    have h1 : Matched p (RingHom.id _) (f b) (f x) := by
      simpa only [Matched,map_sub,map_pow,map_natCast,RingHom.id_apply] using map_dvd f hx
    have h2 : Matched p (RingHom.id _) (g c) (g y) := by
      simpa only [Matched,map_sub,map_pow,map_natCast,RingHom.id_apply] using map_dvd g hy
    refine ⟨f x*g y,?_⟩
    have he : b ⊗ₜ[A] c = f b * g c := by simp [f,g,Algebra.TensorProduct.tmul_mul_tmul]
    rw [he,matched_iff,map_mul,map_mul,map_mul,mul_pow,matched_iff.mp h1,matched_iff.mp h2]

lemma FrobFrame.tensor (H : FrobFrame p π (RingHom.id A))
    (G : FrobFrame p (algebraMap A B π) (RingHom.id B))
    (F : FrobFrame p (algebraMap A C π) (RingHom.id C))
    (hs : SeqFree p (algebraMap A B)) :
    FrobFrame p (algebraMap A (B ⊗[A] C) π) (RingHom.id _) := by
  have he : (algebraMap A (B ⊗[A] C) π)^p = (p:B ⊗[A] C) := by rw [←map_pow,H.root,map_natCast]
  refine ⟨H.prime,he,mul_cancel_of_root he H.prime.pos ?_,tensor_pre G F,
    fun y => ⟨y^p,by simp [Matched]⟩,fun _ h => h,?_⟩
  · have hc : IsSMulRegular C (p:A) := by
      intro x y h
      change (p:A) • x = (p:A) • y at h
      rw [Algebra.smul_def,Algebra.smul_def,map_natCast] at h
      exact F.pcancel _ _ h
    intro x y h
    apply hs.treg hc
    change (p:A) • x = (p:A) • y
    rwa [Algebra.smul_def,Algebra.smul_def,map_natCast]
  · intro y hy
    obtain ⟨l,hl⟩ := H.tensor_inv G F
    rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
    change iq _ _ = 0
    obtain ⟨z,hz⟩ := hy
    rw [←hl,hz,map_mul,map_natCast,←map_natCast (iq (Ideal.span {algebraMap A (B ⊗[A] C) π})),
      ←he,map_pow,show iq _ (algebraMap A (B ⊗[A] C) π) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),zero_pow H.prime.ne_zero,zero_mul]
end TensorFrob

section TensorNonzero
open TensorProduct
universe v
variable {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {p : ℕ} {π : A}

lemma mdiv_nat {x : C} : MDiv (p:A) x ↔ (p:C) ∣ x := by
  simp only [MDiv,Algebra.smul_def,map_natCast,dvd_def]

lemma SeqFree.tnonzero (hs : SeqFree p (algebraMap A B)) (h : C)
    (hh : ∀ x, (p:C) ∣ h*x → (p:C) ∣ x) :
    ∀ z, (p:B ⊗[A] C) ∣ Algebra.TensorProduct.includeRight h*z → (p:B ⊗[A] C) ∣ z := by
  let l : C →ₗ[A] C := Algebra.lmul A C h
  have hl (x) : MDiv ((p:A)^1) (l x) → MDiv ((p:A)^1) x := by
    rw [pow_one,mdiv_nat,mdiv_nat]
    exact hh _
  have eq (z : B ⊗[A] C) : l.lTensor B z = Algebra.TensorProduct.includeRight h*z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,hx,hy,mul_add]
    | tmul b c => rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul,one_mul];rfl
  intro z hz
  have ht := hs.tflat 1 l hl z
  rw [pow_one,mdiv_nat,mdiv_nat,eq] at ht
  exact ht hz

lemma nonzero_shrink {v h : A} {m : ℕ} (hm : v^m = (p:A)) (hm' : 0 < m)
    (hc : ∀ x y, (p:A)*x=p*y → x=y) (hh : ∀ y, (p:A) ∣ h*y → (p:A) ∣ y) :
    ∀ y, v ∣ h*y → v ∣ y := by
  cases m with
  | zero => omega
  | succ n =>
    intro y hy
    have hc' : ∀ x y, v^n*x=v^n*y → x=y := by
      intro x y he
      apply hc
      rw [←hm,pow_succ',mul_assoc,mul_assoc,he]
    obtain ⟨z,hz⟩ := hh (v^n*y) (by rw [mul_left_comm,←hm,pow_succ]; exact mul_dvd_mul_left _ hy)
    rw [←hm,pow_succ,mul_assoc] at hz
    exact ⟨z,hc' _ _ hz⟩
end TensorNonzero

section TensorDescent
open TensorProduct
universe v
variable {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {p : ℕ}

lemma tensor_kill (K : Submodule A C) (I : Ideal C) (hi : I.restrictScalars A ≤ K)
    {z : B ⊗[A] C} (hz : z ∈ I.map (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C)) :
    K.mkQ.lTensor B z = 0 := by
  have hm (c : C) (hc : c ∈ I) (x : B ⊗[A] C) :
      K.mkQ.lTensor B (x * Algebra.TensorProduct.includeRight c) = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul,map_add,hx,hy,add_zero]
    | tmul b d =>
      have he : K.mkQ (d*c) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr (hi (I.mul_mem_left _ hc))
      rw [Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,LinearMap.lTensor_tmul,he,tmul_zero]
  suffices ∀ x : B ⊗[A] C, K.mkQ.lTensor B (x*z)=0 by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,hc,rfl⟩ := hy
    exact hm c hc
  | zero => simp
  | add x y _ _ hx hy => intro b;rw [mul_add,map_add,hx,hy,add_zero]
  | smul x y _ hy => intro b;rw [smul_eq_mul,←mul_assoc,hy]

lemma SeqFree.desc (hs : SeqFree p (algebraMap A B)) (I : Ideal C) {n : ℕ}
    (hp : (p:C)^n ∈ I) (α β : C) (r : B)
    (he : (1:B) ⊗ₜ[A] α - r ⊗ₜ[A] β ∈
      I.map (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C)) :
    ∃ a : A, α - a • β ∈ I := by
  let K := I.restrictScalars A ⊔ Submodule.span A {β}
  have hz := tensor_kill K I le_sup_left he
  have hb : K.mkQ β = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton β)))
  rw [map_sub,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,hb,tmul_zero,sub_zero] at hz
  obtain ⟨y,hy⟩ := hs.tpure n (K.mkQ α) ⟨0,by rw [hz,smul_zero]⟩
  obtain ⟨c,rfl⟩ := K.mkQ_surjective y
  rw [←map_smul,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at hy
  have hα : α ∈ K := by
    have h : (p:A)^n • c ∈ K := Submodule.mem_sup_left (show (p:A)^n • c ∈ I by
      rw [Algebra.smul_def,map_pow,map_natCast]
      exact Ideal.mul_mem_right _ _ hp)
    exact (K.sub_mem_iff_left h).mp hy
  obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp hα
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  exact ⟨a,by rw [←he,add_sub_cancel_right];exact hs⟩
end TensorDescent

section ClrDesc
open TensorProduct
universe v
variable {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {p : ℕ} {π v h w z : A}

lemma SeqFree.clear_desc (hs : SeqFree p (algebraMap A B))
    (a : C) {x : B} (hx : algebraMap A B w ∣ algebraMap A B z - x) (n : ℕ)
    (he : ∃ y : B ⊗[A] C, (p:B ⊗[A] C)^n ∣ x ⊗ₜ[A] a - algebraMap A (B ⊗[A] C) h*y) :
    ∃ c, w ∣ z-c ∧ ∃ y, (p:C)^n ∣ a*algebraMap A C c - algebraMap A C h*y := by
  let I := plusRel (Ideal.span {(p:C)^n}) (algebraMap A C h)
  let g : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  have hp : (p:C)^n ∈ I := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hm : x ⊗ₜ[A] a ∈ I.map g := by
    obtain ⟨y,r,hr⟩ := he
    rw [sub_eq_iff_eq_add] at hr
    have u := Ideal.mem_map_of_mem g hp
    have t := Ideal.mem_map_of_mem g (show algebraMap A C h ∈ I from
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    rw [map_pow,map_natCast] at u
    rw [g.commutes] at t
    rw [hr]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ u) (Ideal.mul_mem_right _ _ t)
  obtain ⟨r,hr⟩ := hx
  have heq (b : B) (u : A) :
      b ⊗ₜ[A] (a * algebraMap A C u) = (algebraMap A B u*b) ⊗ₜ[A] a := by
    rw [mul_comm a,←Algebra.smul_def,←Algebra.smul_def,smul_tmul]
  obtain ⟨d,hd⟩ := hs.desc I hp (a*algebraMap A C z) (a*algebraMap A C w) r
    (by rw [heq,heq,mul_one,←hr,←sub_tmul,sub_sub_cancel]; exact hm)
  refine ⟨z-w*d,by rw [sub_sub_cancel];exact dvd_mul_right _ _,?_⟩
  rw [Algebra.smul_def,show algebraMap A C d * (a * algebraMap A C w) =
    a * algebraMap A C (w*d) by rw [map_mul];ring,←mul_sub,←map_sub] at hd
  simpa only [Ideal.Quotient.eq,Ideal.mem_span_singleton] using mem_plusRel.mp hd
end ClrDesc

section FrobDiv
variable {A : Type*} [CommRing A] {π : A} {p : ℕ}
lemma FrobFrame.root_div (H : FrobFrame p π (RingHom.id A))
    {r : ℕ} {w x : A} (hw : w^(p^r) = (p:A)) (hx : (p:A) ∣ x^(p^r)) : w ∣ x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero r H.prime.ne_zero)
  have he : (p:A)^1 ∣ x*w^n := by
    apply cancel_frob_pow H.root H.pcancel H.inj r
    rw [pow_one,mul_pow,pow_right_comm w n,hw,hn,pow_succ']
    rw [hn] at hx
    exact mul_dvd_mul hx dvd_rfl
  rw [pow_one,←hw,hn,pow_succ] at he
  obtain ⟨a,ha⟩ := he
  refine ⟨a,?_⟩
  apply H.pcancel
  rw [←hw,hn,pow_succ',mul_assoc,mul_assoc,←mul_assoc (w^n),←ha,mul_comm _ x]

lemma iq_add_qpow (hp : Nat.Prime p) (r : ℕ) (x y : A ⧸ Ideal.span {(p:A)}) :
    (x+y)^(p^r) = x^(p^r)+y^(p^r) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [pow_succ,pow_mul,ih,iq_add_pow hp]

lemma FrobFrame.rt_q (H : FrobFrame p π (RingHom.id A)) (h : A) (r : ℕ) :
    ∃ x, (p:A) ∣ h - x^(p^r) := by
  induction r with
  | zero => exact ⟨h,by simp⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := H.pre x
    refine ⟨y,?_⟩
    rw [← Ideal.mem_span_singleton,←Ideal.Quotient.eq,pow_succ',pow_mul,map_pow,map_pow]
    have he := matched_iff.mp hy
    rw [RingHom.id_apply] at he
    rw [←he,←map_pow,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    exact hx

lemma FrobFrame.diff_div (H : FrobFrame p π (RingHom.id A))
    {r : ℕ} {w x y : A} (hw : w^(p^r) = (p:A)) (hx : (p:A) ∣ x^(p^r)-y^(p^r)) : w ∣ x-y := by
  apply H.root_div hw
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq,map_pow,map_pow] at hx
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem,map_pow,map_sub]
  let u := iq (Ideal.span {(p:A)})
  have he := iq_add_qpow H.prime r (u x - u y) (u y)
  rw [sub_add_cancel,hx] at he
  exact add_right_cancel (he.symm.trans (zero_add _).symm)
end FrobDiv
section ScalarCover
open TensorProduct
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {p m : ℕ} {π v h w z : A} {a b : C}

lemma tensor_root_clears (H : FrobFrame p π (RingHom.id A))
    (F : FrobFrame p (algebraMap A C π) (RingHom.id C))
    (G : FrobFrame p (algebraMap A B π) (RingHom.id B))
    (hf : SeqFree p (algebraMap A B))
    (hv : v^2 ∣ π) (hm : v^m = (p:A)) (hm' : 0 < m)
    (hab : a*b=0) (hs : a+b=algebraMap A C (v^p*h))
    (hh : ∀ y, (p:C) ∣ algebraMap A C h*y → (p:C) ∣ y)
    {r : ℕ} {x : B} (hx : x^(p^r) = algebraMap A B h) (n : ℕ) :
    ∃ y : B ⊗[A] C, (p:B ⊗[A] C)^n ∣ x ⊗ₜ[A] a - algebraMap A (B ⊗[A] C) h*y := by
  let T := B ⊗[A] C
  let i := algebraMap A (B ⊗[A] C)
  let f : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let g : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  have ht := H.tensor G F hf
  have hm1 : (i v)^m = (p:B ⊗[A] C) := by rw [←map_pow,hm,map_natCast]
  have hv1 : (i v)^2 ∣ i π := by rw [←map_pow]; exact map_dvd _ hv
  have hs1 : g a + g b = (i v)^p*i h := by rw [←map_add,hs,g.commutes,map_mul,map_pow]
  have hh1 : ∀ y, (p:B ⊗[A] C) ∣ i h*y → (p:B ⊗[A] C) ∣ y := by
    have he := hf.tnonzero (algebraMap A C h) hh
    rw [AlgHom.commutes] at he
    exact he
  obtain ⟨N,hN⟩ := clearsAt_root_iter H.prime (near_cover ht) ht.root hv1 hm1 hm'
    (show g a*g b=0 by rw [←map_mul,hab,map_zero]) hs1
    (nonzero_shrink hm1 hm' ht.pcancel hh1) (mul_cancel_of_root hm1 hm' ht.pcancel)
    r (m*n)
  have hx1 : (f x)^(p^r) = i h := by rw [←map_pow,hx,f.commutes]
  obtain ⟨y,hy⟩ := clearsAt_iff.mp (hN (f x) (by
    rw [hx1]
    exact clearsAt_iff.mpr ⟨g a,by rw [mul_comm,sub_self];exact dvd_zero _⟩))
  have hprod : g a * f x = x ⊗ₜ[A] a := by simp [f,g,Algebra.TensorProduct.tmul_mul_tmul]
  rw [pow_mul,hm1,hprod] at hy
  exact ⟨y,hy⟩

theorem clear_by_scalar (H : FrobFrame p π (RingHom.id A))
    (F : FrobFrame p (algebraMap A C π) (RingHom.id C))
    (hv : v^2 ∣ π) (hm : v^m = (p:A)) (hm' : 0 < m)
    (hab : a*b=0) (hs : a+b=algebraMap A C (v^p*h))
    (hh : ∀ y, (p:C) ∣ algebraMap A C h*y → (p:C) ∣ y)
    {r : ℕ} (hw : w^(p^r) = (p:A)) (n : ℕ) :
    ∃ c : A, (p:A) ∣ h-c^(p^r) ∧ ∃ y, (p:C)^n ∣ a*algebraMap A C c - algebraMap A C h*y := by
  obtain ⟨z,hz⟩ := H.rt_q h r
  obtain ⟨B,_,j,x,hx,G,hj⟩ := adjoin_root_power (pow_pos H.prime.pos r) H h
  letI : Algebra A B := j.toAlgebra
  have hd : j w ∣ j z - x := by
    apply G.diff_div (r:=r) (by rw [←map_pow,hw,map_natCast])
    rw [hx,dvd_sub_comm,←map_pow,←map_sub,←map_natCast j]
    exact map_dvd _ hz
  have hf : SeqFree p (algebraMap A B) := hj
  obtain ⟨c,hc,he⟩ := hf.clear_desc a (w:=w) (z:=z) hd n
    (tensor_root_clears H F G hf hv hm hm' hab hs hh hx n)
  refine ⟨c,?_,he⟩
  obtain ⟨d,hd⟩ := hc
  rw [sub_eq_iff_eq_add] at hd
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq,map_pow,hd,map_add,iq_add_qpow H.prime,
    ←map_pow,mul_pow,hw,map_mul,show iq (Ideal.span {(p:A)}) (p:A) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
    zero_mul,zero_add,←map_pow,Ideal.Quotient.eq,Ideal.mem_span_singleton] at hz
  exact hz
end ScalarCover
end OMA.S_arxiv_2611_01439
namespace OMA.S_arxiv_2611_01439

section Weights
open Module
variable (A : Type*) [CommRing A] {D M : Type*} [CommRing D] [Algebra A D]
  [AddCommGroup M] [Module D M] [Module A M] [IsScalarTower A D M]

noncomputable def qsize (J : Submodule D M) := length A (M ⧸ J)

lemma qsize_anti {J K : Submodule D M} (h : J ≤ K) : qsize A K ≤ qsize A J :=
  length_le_of_surjective ((Submodule.factor h).restrictScalars A) (Submodule.factor_surjective h)

lemma qsize_split {J K : Submodule D M} (h : J ≤ K) :
    qsize A J = length A (LinearMap.ker (Submodule.factor h)) + qsize A K := by
  let g := Submodule.factor h
  exact length_eq_add_of_exact (g.ker.subtype.restrictScalars A) (g.restrictScalars A)
    (Submodule.subtype_injective _) (Submodule.factor_surjective h)
    (LinearMap.exact_subtype_ker_map g)

lemma qsize_ker (J : Submodule D M) (f : M →ₗ[D] M) :
    length A (LinearMap.range (J.mkQ.comp f)) = qsize A (J.comap f) := by
  let u := J.mkQ.comp f
  have e : LinearMap.ker u = J.comap f := by
    ext; simp [u]
  rw [←e]
  exact (u.quotKerEquivRange.restrictScalars A).length_eq.symm

lemma qsize_step (J : Submodule D M) (f : M →ₗ[D] M) :
    qsize A J = qsize A (J.comap f) + qsize A (J ⊔ f.range) := by
  have h : J ≤ J ⊔ f.range := le_sup_left
  have ex : Function.Exact (J.mkQ.comp f) (Submodule.factor h) := by
    intro q
    obtain ⟨x,rfl⟩ := J.mkQ_surjective q
    rw [Submodule.factor_mk,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨y,hy,z,⟨c,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨c,by rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
        show f c - (y+f c) = -y by abel];exact J.neg_mem hy⟩
    · rintro ⟨c,hc⟩
      rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at hc
      exact Submodule.mem_sup.mpr ⟨_,J.neg_mem hc,_,⟨c,rfl⟩,by abel⟩
  rw [qsize_split A h,LinearMap.exact_iff.mp ex,qsize_ker]

lemma qsize_comap_step (J : Submodule D M) (f g : M →ₗ[D] M) :
    qsize A (J.comap g) ≤ qsize A (J.comap f) + qsize A ((J ⊔ f.range).comap g) := by
  let K := J ⊔ f.range
  have h : J.comap g ≤ K.comap g := Submodule.comap_mono le_sup_left
  rw [qsize_split A h,←qsize_ker A J f]
  apply add_le_add_left
  let i := Submodule.mapQ (J.comap g) J g le_rfl
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := (J.comap g).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero J).mp hx)
  let L := LinearMap.ker (Submodule.factor h)
  have hm (x : M ⧸ J.comap g) (hx : x ∈ L) : i x ∈ LinearMap.range (J.mkQ.comp f) := by
    obtain ⟨x,rfl⟩ := (J.comap g).mkQ_surjective x
    change Submodule.factor h ((J.comap g).mkQ x) = 0 at hx
    rw [Submodule.factor_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_comap] at hx
    obtain ⟨y,hy,z,⟨c,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
    refine ⟨c,?_⟩
    change Submodule.Quotient.mk (p:=J) (f c) = Submodule.Quotient.mk (g x)
    rw [Submodule.Quotient.eq,←he,show f c - (y+f c) = -y by abel]
    exact J.neg_mem hy
  let u := i.restrict hm
  exact length_le_of_injective (u.restrictScalars A)
    (fun x y e => Subtype.ext (hi (Subtype.mk.inj e)))
end Weights
section Wts
open Module
variable {D M : Type*} [CommRing D] [AddCommGroup M] [Module D M]
  (U : Module.End D M)

abbrev timesM (J : Ideal D) (M : Type*) [AddCommGroup M] [Module D M] : Submodule D M :=
  J • (⊤ : Submodule D M)

lemma timesM_mono {J K : Ideal D} (h : J ≤ K) : timesM J M ≤ timesM K M :=
  Submodule.smul_mono_left h
lemma timesM_stable (J : Ideal D) {x : M} (hx : x ∈ timesM J M) :
    U x ∈ timesM J M := Submodule.smul_top_le_comap_smul_top J U hx

lemma timesM_add (J : Ideal D) (a : D) :
    timesM (J ⊔ Ideal.span {a}) M =
      timesM J M ⊔ LinearMap.range (LinearMap.lsmul D M a) := by
  rw [timesM,Submodule.sup_smul,Submodule.ideal_span_singleton_smul]
  congr 1
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists,LinearMap.mem_range]

lemma timesM_add_mem {J : Ideal D} {a : D} {x : M} :
    x ∈ timesM (J ⊔ Ideal.span {a}) M ↔ ∃ y, x - a • y ∈ timesM J M := by
  rw [timesM_add]
  constructor
  · intro hx
    obtain ⟨u,hu,z,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨y,by rw [LinearMap.lsmul_apply,add_sub_cancel_right];exact hu⟩
  · rintro ⟨y,hy⟩
    exact Submodule.mem_sup.mpr ⟨_,hy,a • y,⟨y,rfl⟩,sub_add_cancel ..⟩

variable (A : Type*) [CommRing A] [Algebra A D] [Module A M] [IsScalarTower A D M]

noncomputable def wt (s : ℕ) (J : Ideal D) := qsize A ((timesM J M).comap (U^s))

lemma wt_anti {s t : ℕ} (hst : s ≤ t) {J K : Ideal D} (h : J ≤ K) :
    wt U A t K ≤ wt U A s J := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hst
  apply qsize_anti
  intro x hx
  change (U^(s+n)) x ∈ timesM K M
  rw [add_comm,pow_add,Module.End.mul_apply]
  exact timesM_mono h (timesM_stable (U^n) J hx)

lemma wt_top (s : ℕ) : wt U A s ⊤ = 0 := by
  simp [wt,qsize,timesM,Submodule.top_smul]

lemma wt_upper (s t : ℕ) (J K : Ideal D) (a : D) (h : ∀ x ∈ K, x*a ∈ J) :
    wt U A (s+t) J ≤ wt U A s K + wt U A t (J ⊔ Ideal.span {a}) := by
  let N := (timesM J M).comap (U^s)
  let f := LinearMap.lsmul D M a
  rw [wt,pow_add]
  refine (qsize_comap_step A N f (U^t)).trans (add_le_add ?_ ?_)
  · apply qsize_anti
    intro x hx
    change (U^s) (a • x) ∈ timesM J M
    rw [map_smul]
    have hk : timesM K M ≤ (timesM J M).comap f := by
      apply Submodule.smul_le.mpr
      intro r hr y _
      change a • r • y ∈ timesM J M
      rw [←mul_smul,mul_comm]
      exact Submodule.smul_mem_smul (h r hr) Submodule.mem_top
    exact hk hx
  · apply qsize_anti
    apply Submodule.comap_mono
    rw [timesM_add]
    exact sup_le_sup (Submodule.smul_top_le_comap_smul_top _ _) le_rfl

lemma wt_lower (s b : ℕ) (J K : Ideal D) (a : D)
    (h : ∀ x : M, a • x ∈ timesM J M → (U^b) x ∈ timesM K M) :
    wt U A (b+s) K + wt U A s (J ⊔ Ideal.span {a}) ≤ wt U A s J := by
  let N := (timesM J M).comap (U^s)
  let f := LinearMap.lsmul D M a
  refine le_of_le_of_eq (add_le_add ?_ ?_) (qsize_step A N f).symm
  · apply qsize_anti
    intro x hx
    change (U^(b+s)) x ∈ timesM K M
    rw [pow_add,Module.End.mul_apply]
    apply h
    rw [←map_smul]
    exact hx
  · apply qsize_anti
    rw [timesM_add]
    apply sup_le
    · exact Submodule.comap_mono le_sup_left
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup_right (show (U^s) (a • x) ∈ f.range from
        ⟨(U^s) x,(map_smul _ _ _).symm⟩)
end Wts

section ArrayWeights
variable {D M : Type*} [CommRing D] [AddCommGroup M] [Module D M]
    {d m t b : ℕ} (x : Fin d → D) (U : Module.End D M)

def patch (e : Fin d → ℕ) : Ideal D := Ideal.span (Set.range fun i => x i ^ e i)
def away (e : Fin d → ℕ) (i : Fin d) : Ideal D :=
  Ideal.span ((fun j => x j ^ e j) '' {j | j ≠ i})

lemma patch_eq (e) (i) : patch x e = away x e i ⊔ Ideal.span {x i ^ e i} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_mono (Set.image_subset_range ..))
    ((Ideal.span_singleton_le_iff_mem (patch x e)).mpr (Ideal.subset_span (Set.mem_range_self _))))
  rintro _ ⟨j,rfl⟩
  by_cases h : j = i
  · exact Submodule.mem_sup_right (by subst j;exact Ideal.mem_span_singleton_self _)
  exact Submodule.mem_sup_left (Ideal.subset_span ⟨j,h,rfl⟩)

lemma away_eq {e f : Fin d → ℕ} {i : Fin d} (h : ∀ j, j ≠ i → e j = f j) :
    away x e i = away x f i := by
  unfold away
  rw [Set.EqOn.image_eq (show Set.EqOn (fun j => x j ^ e j) (fun j => x j ^ f j) {j | j ≠ i}
    from fun j hj => by dsimp;rw [h j hj])]

def ColonBound (b t : ℕ) : Prop := ∀ (i : Fin d) (e : Fin d → ℕ),
  (∀ j, 0 < e j ∧ e j ≤ t) → ∀ z : M,
    x i • z ∈ timesM (away x e i) M →
    (U^b) z ∈ timesM (away x e i ⊔ Ideal.span {x i ^ t}) M

variable (A : Type*) [CommRing A] [Algebra A D] [Module A M] [IsScalarTower A D M]

theorem wt_filtration (h : HasFiltration x t m) (s : ℕ) :
    wt U A (s*m) (Ideal.span (Set.range fun i => x i ^ t)) ≤
      m * wt U A s (Ideal.span (Set.range x)) := by
  obtain ⟨J,h0,hl,hj⟩ := h
  let I := Ideal.span (Set.range x)
  have bound (i : Fin (m+1)) :
      wt U A (s*(m-i.val)) (J i) ≤ ↑(m-i.val : ℕ) * wt U A s I := by
    induction i using Fin.reverseInduction with
    | last => simp [hl,wt_top]
    | cast i ih =>
      obtain ⟨a,ha,hk⟩ := hj i
      have hI : I ≤ (J i.castSucc).colon {a} := by
        apply Ideal.span_le.mpr
        rintro _ ⟨k,rfl⟩
        apply Submodule.mem_colon_singleton.mpr
        rw [smul_eq_mul]
        exact hk k
      rw [ha] at ih
      have eq : m-i.castSucc.val = 1 + (m-i.succ.val) := by simp;omega
      rw [eq,mul_add,mul_one,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (wt_upper U A s _ (J i.castSucc) I a (by
        intro y hy
        exact Submodule.mem_colon_singleton.mp (hI hy))).trans (add_le_add le_rfl ih)
  simpa [h0,I] using bound 0

lemma wt_one_power (J : Ideal D) (a : D) (s t b : ℕ)
    (h : ∀ z : M, a • z ∈ timesM J M → (U^b) z ∈ timesM (J ⊔ Ideal.span {a^t}) M) :
    (t:ℕ∞) * wt U A (t*b+s) (J ⊔ Ideal.span {a}) ≤ wt U A s (J ⊔ Ideal.span {a^t}) := by
  have step (n : ℕ) (hn : n < t) (s : ℕ) :
      wt U A (b+s) (J ⊔ Ideal.span {a^n}) + wt U A s (J ⊔ Ideal.span {a}) ≤
      wt U A s (J ⊔ Ideal.span {a^(n+1)}) := by
    have he : (J ⊔ Ideal.span {a^(n+1)}) ⊔ Ideal.span {a} = J ⊔ Ideal.span {a} := by
      rw [sup_assoc,sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr
        (dvd_pow_self a (Nat.succ_ne_zero n)))]
    conv_lhs => rhs;rw [←he]
    apply wt_lower
    intro y hy
    obtain ⟨z,hz⟩ := timesM_add_mem.mp hy
    rw [pow_succ',mul_smul,←smul_sub] at hz
    have hh := timesM_mono (M:=M) (sup_le_sup_left
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow a hn.le)) J) (h _ hz)
    rw [map_sub,map_smul] at hh
    exact ((timesM _ M).sub_mem_iff_left
      (Submodule.smul_mem_smul (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
        Submodule.mem_top)).mp hh
  suffices ∀ n : ℕ, n ≤ t → ∀ s, (n:ℕ∞) * wt U A (n*b+s) (J ⊔ Ideal.span {a}) ≤
      wt U A s (J ⊔ Ideal.span {a^n}) from this _ le_rfl s
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn s
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul,add_assoc]
    exact (add_le_add (ih (by omega) (b+s)) (wt_anti U A (by omega) le_rfl)).trans (step n hn s)
end ArrayWeights

section WtAll
variable {A D M : Type*} [CommRing A] [CommRing D] [Algebra A D] [AddCommGroup M]
  [Module D M] [Module A M] [IsScalarTower A D M]
  {d b t : ℕ} {x : Fin d → D} {U : Module.End D M}

theorem ColonBound.wt_bound (A : Type*) [CommRing A] [Algebra A D] [Module A M] [IsScalarTower A D M]
    (h : ColonBound x U b t) (ht : 0 < t) (s : ℕ) :
    (t:ℕ∞)^d * wt U A (d*(t*b)+s) (Ideal.span (Set.range x)) ≤
    wt U A s (Ideal.span (Set.range fun i => x i ^ t)) := by
  classical
  let e (S : Finset (Fin d)) := fun j => if j ∈ S then t else 1
  have aux (S : Finset (Fin d)) (s : ℕ) :
      (t:ℕ∞)^S.card * wt U A (S.card*(t*b)+s) (Ideal.span (Set.range x)) ≤
      wt U A s (patch x (e S)) := by
    induction S using Finset.induction_on generalizing s with
    | empty => simp [patch,e]
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc,Nat.succ_mul,add_assoc]
      refine (mul_le_mul_right (ih (t*b+s)) (t:ℕ∞)).trans ?_
      rw [patch_eq _ _ i,patch_eq _ (e (insert i S)) i,
        away_eq x (e:=e (insert i S)) (f:=e S) (i:=i) (by
          intro j hj
          simp [e,hj]),show e S i = 1 by simp [e,hi],pow_one,
        show e (insert i S) i = t by simp [e]]
      exact wt_one_power U A _ _ s t b (h i (e S) (by
        intro j
        dsimp [e]
        split <;> omega))
  simpa [e,patch] using aux Finset.univ s
end WtAll

section IterateWt
variable {A D M : Type*} [CommRing A] [CommRing D] [Algebra A D] [AddCommGroup M]
  [Module D M] [Module A M] [IsScalarTower A D M]
  {d b t m : ℕ} {x : Fin d → D} {U : Module.End D M}

def windex (s b m : ℕ) : ℕ → ℕ
  | 0 => s
  | n+1 => b + windex s b m n * m

lemma wt_iter (A : Type*) [CommRing A] [Algebra A D] [Module A M] [IsScalarTower A D M]
    (hc : ColonBound x U b t) (ht : 0 < t) (hf : HasFiltration x t m) (s n : ℕ) :
    ((t^d : ℕ):ℕ∞)^n * wt U A (windex s (d*(t*b)) m n) (Ideal.span (Set.range x)) ≤
      (m:ℕ∞)^n * wt U A s (Ideal.span (Set.range x)) := by
  induction n with
  | zero => simp [windex]
  | succ n ih =>
    let i := windex s (d*(t*b)) m n
    have h := (hc.wt_bound A ht (i*m)).trans (wt_filtration x U A hf i)
    rw [←Nat.cast_pow] at h
    rw [pow_succ,pow_succ' (m:ℕ∞),mul_assoc,mul_assoc (m:ℕ∞)]
    refine (mul_le_mul_right h (((t^d:ℕ):ℕ∞)^n)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right ih _

lemma pow_beats (m q K : ℕ) (h : m < q) : ∃ n : ℕ, m^n*K < q^n := by
  by_cases hz : m = 0
  · exact ⟨1,by simp [hz];omega⟩
  have hm : 0 < (m:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hg : 1 < (q:ℚ)/m := (one_lt_div hm).mpr (by exact_mod_cast h)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (K:ℚ) hg
  rw [div_pow,lt_div_iff₀ (pow_pos hm n),mul_comm] at hn
  exact ⟨n,by exact_mod_cast hn⟩

lemma wt_numeric {q m k l n : ℕ} {a b u v : ℕ∞}
    (h1 : (q:ℕ∞)^n * b ≤ (m:ℕ∞)^n * a)
    (h2 : a ≤ k * u) (h3 : v ≤ l * b) (h4 : u ≤ 2*v)
    (hv : 0 < v) (hf : u ≠ ⊤) (hle : v ≤ u)
    (hlt : m^n*(k*2*l) < q^n) : False := by
  have he : (q:ℕ∞)^n * v ≤ (m^n*(k*2*l) : ℕ) * v := by
    calc
      _ ≤ (q:ℕ∞)^n * (l*b) := mul_le_mul_right h3 _
      _ = l * ((q:ℕ∞)^n * b) := mul_left_comm ..
      _ ≤ l * ((m:ℕ∞)^n * (k*(2*v))) := mul_le_mul_right
        (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h4 _)) _)) _
      _ = _ := by push_cast;ring
  have hvf := ne_top_of_le_ne_top hf hle
  lift v to ℕ using hvf
  have hh : q^n*v ≤ m^n*(k*2*l)*v := by exact_mod_cast he
  have hp : 0 < v := by exact_mod_cast hv
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hlt hp)) hh
end IterateWt

section Wcriterion
open IsLocalRing
universe v
variable {D : Type v} [CommRing D] {d f t m : ℕ}
def Balanced (A : Type v) [CommRing A] [Algebra A D] {M : Type v} [AddCommGroup M]
    [Module D M] [Module A M] [IsScalarTower A D M] (U : Module.End D M)
    (J : Ideal D) (s : ℕ) : Prop :=
  0 < wt U A s J ∧ wt U A 1 J ≠ ⊤ ∧ wt U A 1 J ≤ 2 * wt U A s J

def HasModels (A : Type v) [CommRing A] [Algebra A D] (x : Fin d → D) (J : Ideal D) (t : ℕ) :=
  ∃ b : ℕ, ∀ s : ℕ, ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module D M)
    (_ : Module A M) (_ : IsScalarTower A D M) (U : Module.End D M),
    ColonBound x U b t ∧ Balanced A U J (s+1)

theorem models_lower [IsNoetherianRing D] {A : Type v} [CommRing A] [Algebra A D]
    (x : Fin d → D) (y : Fin f → D)
    (he : (Ideal.span (Set.range x)).radical = (Ideal.span (Set.range y)).radical)
    (hm : HasModels A x (Ideal.span (Set.range y)) t) (ht : 0 < t)
    (hf : HasFiltration x t m) : t^d ≤ m := by
  let I := Ideal.span (Set.range x)
  let J := Ideal.span (Set.range y)
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (show J ≤ I.radical by rw [show I.radical = J.radical from he];exact Ideal.le_radical)
    J.fg_of_isNoetherianRing
  obtain ⟨l,hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (show I ≤ J.radical by rw [←show I.radical = J.radical from he];exact Ideal.le_radical)
    I.fg_of_isNoetherianRing
  have hk' : Ideal.span (Set.range fun i => y i ^ (k+1)) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hk (Ideal.pow_le_pow_right k.le_succ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _))
  have hl' : Ideal.span (Set.range fun i => x i ^ (l+1)) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hl (Ideal.pow_le_pow_right l.le_succ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _))
  by_contra! hlt
  let K := (k+1)^f
  let L := (l+1)^d
  obtain ⟨n,hn⟩ := pow_beats _ _ (K*2*L) hlt
  obtain ⟨b,hm⟩ := hm
  let r := windex K (d*(t*b)) m n
  obtain ⟨M,_,_,_,_,U,hc,hp,hfin,hbal⟩ := hm (r*L)
  have h1 := wt_iter A hc ht hf K n
  have h2 : wt U A K I ≤ K * wt U A 1 J :=
    (wt_anti U A (show 1*K ≤ K by simp) hk').trans
      (wt_filtration y U A (filtration_upper y k.succ_pos) 1)
  have h3 : wt U A (r*L+1) J ≤ L * wt U A r I :=
    (wt_anti U A (Nat.le_succ (r*L)) hl').trans
      (wt_filtration x U A (filtration_upper x l.succ_pos) r)
  exact wt_numeric h1 h2 h3 hbal hp hfin (wt_anti U A (by omega) le_rfl) hn
end Wcriterion
section Bridge
open IsLocalRing
variable {D : Type*} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
  {I J : Ideal D} {a b : D}

lemma prime_away (he : (I ⊔ Ideal.span {a}).radical = maximalIdeal D)
    (P : Ideal D) [P.IsPrime] (hP : I ≤ P) (hne : P ≠ maximalIdeal D) :
    P ∈ I.minimalPrimes := by
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker f = I := Ideal.mk_ker
  have hm := le_maximalIdeal (show P ≠ ⊤ from Ideal.IsPrime.ne_top inferInstance)
  have hinj {K L : Ideal D} (hK : I ≤ K) (hL : I ≤ L) (h : K.map f ≤ L.map f) : K ≤ L := by
    have h' := Ideal.map_le_iff_le_comap.mp h
    rwa [Ideal.comap_map_of_surjective' f hf,hk,sup_eq_left.mpr hL] at h'
  have hmel : ((I ⊔ Ideal.span {a}).map f).radical = (maximalIdeal D).map f := by
    rw [←Ideal.map_radical_of_surjective hf (by rw [hk]; exact le_sup_left),he]
  rw [Ideal.map_sup,show I.map f = ⊥ from Ideal.map_quotient_self I,
    bot_sup_eq,Ideal.map_span,Set.image_singleton] at hmel
  have : (Ideal.map f (maximalIdeal D)).IsPrime :=
    Ideal.map_isPrime_of_surjective hf (hk.le.trans (hP.trans hm))
  have : (Ideal.map f P).IsPrime := Ideal.map_isPrime_of_surjective hf (hk.le.trans hP)
  have hmin : (maximalIdeal D).map f ∈ (Ideal.span {f a}).minimalPrimes := by
    exact ⟨⟨inferInstance,hmel ▸ Ideal.le_radical⟩,fun L hL _ =>
      hmel ▸ (Ideal.radical_mono hL.2).trans hL.1.radical.le⟩
  have hb := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f a}) _ hmin
  have hlt : P.map f < (maximalIdeal D).map f :=
    lt_of_le_not_ge (Ideal.map_mono hm)
      (fun h => hne (le_antisymm hm (hinj (hP.trans hm) hP h)))
  refine ⟨⟨inferInstance,hP⟩,?_⟩
  intro Q hQ hQP
  have : Q.IsPrime := hQ.1
  have : (Ideal.map f Q).IsPrime := Ideal.map_isPrime_of_surjective hf (hk.le.trans hQ.2)
  apply hinj hP hQ.2
  by_contra hn
  have hu := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hv := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge (Ideal.map_mono (f:=f) hQP) hn)
  exact (show ¬ (1:ℕ∞)+1 ≤ 1 by norm_num)
    ((add_le_add_left ((show (1:ℕ∞) ≤ (Q.map f).height + 1 from le_add_self).trans hv) 1).trans (hu.trans hb))

lemma away_parameters (he : (I ⊔ Ideal.span {a}).radical = maximalIdeal D)
    (hb : b ∈ maximalIdeal D)
    (ha : ∀ P ∈ I.minimalPrimes, P ≠ maximalIdeal D → b ∉ P) :
    (I ⊔ Ideal.span {b}).radical = maximalIdeal D := by
  apply le_antisymm
  · have h : I ≤ maximalIdeal D := le_sup_left.trans (Ideal.le_radical.trans he.le)
    exact (Ideal.radical_mono (sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr hb))).trans
      (maximalIdeal.isMaximal D).isPrime.radical.le
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨hP,hP'⟩
  by_contra hn
  have ne : P ≠ maximalIdeal D := fun eq => hn eq.ge
  exact ha P (prime_away he P (le_sup_left.trans hP) ne) ne
    (hP (Submodule.mem_sup_right (Ideal.mem_span_singleton_self b)))

lemma joint_choice (hi : (I ⊔ Ideal.span {a}).radical = maximalIdeal D)
    (hj : (J ⊔ Ideal.span {b}).radical = maximalIdeal D) :
    ∃ c : D, (I ⊔ Ideal.span {c}).radical = maximalIdeal D ∧
      (J ⊔ Ideal.span {c}).radical = maximalIdeal D := by
  let S := (I.minimalPrimes ∪ J.minimalPrimes) \ {maximalIdeal D}
  have hs : S.Finite := ((Ideal.finite_minimalPrimes_of_isNoetherianRing D I).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing D J)).sdiff
  have hp (P : Ideal D) (hP : P ∈ S) : P.IsPrime :=
    hP.1.elim (fun h => h.1.1) (fun h => h.1.1)
  have ha : ¬ ((maximalIdeal D : Ideal D) : Set D) ⊆ ⋃ P ∈ S, (P : Set D) := by
    rw [Ideal.subset_union_prime_finite (f:=fun i => i) hs ⊥ ⊥ (fun i hi _ _ => hp i hi)]
    rintro ⟨P,hP,hle⟩
    exact hP.2 (show P = maximalIdeal D from le_antisymm (le_maximalIdeal (hp P hP).ne_top) hle)
  obtain ⟨c,hc,h⟩ := Set.not_subset.mp ha
  exact ⟨c,away_parameters hi hc (fun P hP ne h' =>
    h (Set.mem_biUnion (show P ∈ S from ⟨Or.inl hP,ne⟩) h')),
    away_parameters hj hc (fun P hP ne h' =>
    h (Set.mem_biUnion (show P ∈ S from ⟨Or.inr hP,ne⟩) h'))⟩
end Bridge

section ParamConnect
open IsLocalRing
variable {D : Type*} [CommRing D] [IsLocalRing D] {d : ℕ}
abbrev Params (x : Fin d → D) := (Ideal.span (Set.range x)).radical = maximalIdeal D

lemma diag_span (x y : Fin d → D) (i : Fin d) (h : ∀ j, j ≠ i → y j = x j) :
    Ideal.span (Set.range y) = away x (fun _ => 1) i ⊔ Ideal.span {y i} := by
  have he : away x (fun _ => 1) i = away y (fun _ => 1) i := by
    unfold away
    congr 1
    exact Set.EqOn.image_eq (fun j hj => by dsimp;rw [h j hj])
  rw [he]
  simpa only [patch,pow_one,away] using patch_eq y (fun _ => 1) i

theorem param_connect [IsNoetherianRing D] (P : (Fin d → D) → Prop)
    (h : ∀ x y, Params x → Params y → ∀ i, (∀ j, j ≠ i → y j = x j) → P x → P y)
    (x y : Fin d → D) (hx : Params x) (hy : Params y) (p : P x) : P y := by
  classical
  suffices ∀ S : Finset (Fin d), ∀ u v, Params u → Params v →
      (∀ j, j ∉ S → u j = v j) → P u → P v from this Finset.univ x y hx hy (by simp) p
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u v _ _ he hu
    rwa [←show u=v from funext (fun j => he j (by simp))]
  | @insert i S hi ih =>
    intro u v hu hv he hp
    have hu' := hu
    have hv' := hv
    unfold Params at hu' hv'
    rw [diag_span u u i (fun _ _ => rfl)] at hu'
    rw [diag_span v v i (fun _ _ => rfl)] at hv'
    obtain ⟨c,huc,hvc⟩ := joint_choice hu' hv'
    let f (z : Fin d → D) := Function.update z i c
    have neq (z) (j) (hn : j ≠ i) : f z j = z j := Function.update_of_ne hn _ _
    have h1 : Params (f u) := by
      rw [Params,diag_span u (f u) i (neq u),show f u i=c by simp [f]]
      exact huc
    have h2 : Params (f v) := by
      rw [Params,diag_span v (f v) i (neq v),show f v i=c by simp [f]]
      exact hvc
    refine h _ _ h2 hv i (fun j hj => (neq v j hj).symm)
      (ih _ _ h1 h2 ?_ (h _ _ hu h1 i (neq u) hp))
    intro j hj
    by_cases ji : j=i
    · simp [ji,f]
    rw [neq _ _ ji,neq _ _ ji,he j (by simp [ji,hj])]
end ParamConnect

section ApproxRegular
open IsLocalRing
variable {D : Type*} [CommRing D] {a u v w : D} {Z J : Ideal D}
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module D (M n)]
    (U : ∀ n, Module.End D (M n))

def ApproxReg (J : Ideal D) (a : D) : Prop :=
  ∀ k L : ℕ, 0 < k → 0 < L → ∃ b N : ℕ, ∀ n ≥ N, ∀ z : M n,
    a^k • z ∈ timesM J (M n) →
    ((U n)^b) z ∈ timesM (J ⊔ Ideal.span {a^L}) (M n)

variable {U}

lemma pow_patch_le {I K : Ideal D} {a : D} (ha : a ∈ K.radical) (hi : I ≤ K) :
    ∃ r : ℕ, 0 < r ∧ I ⊔ Ideal.span {a^r} ≤ K := by
  obtain ⟨r,hr⟩ := ha
  exact ⟨r+1,Nat.succ_pos _,sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr
    (by rw [pow_succ];exact Ideal.mul_mem_right _ _ hr))⟩

lemma patch_rad_pow (J : Ideal D) (a : D) {k : ℕ} (hk : 0 < k) :
    (J ⊔ Ideal.span {a^k}).radical = (J ⊔ Ideal.span {a}).radical := by
  apply le_antisymm
  · exact Ideal.radical_mono (sup_le_sup le_rfl
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self a hk.ne')))
  · rw [←Ideal.radical_idem (J ⊔ Ideal.span {a^k})]
    apply Ideal.radical_mono
    exact sup_le (le_sup_left.trans Ideal.le_radical)
      ((Ideal.span_singleton_le_iff_mem _).mpr ⟨k,Submodule.mem_sup_right
        (Ideal.mem_span_singleton_self _)⟩)

lemma ApproxReg.last_var (h : ApproxReg U J v)
    (he : (J ⊔ Ideal.span {v}).radical = (J ⊔ Ideal.span {w}).radical) : ApproxReg U J w := by
  intro k L hk hL
  have hv (r : ℕ) (hr : 0 < r) : v ∈ (J ⊔ Ideal.span {w^r}).radical := by
    rw [patch_rad_pow _ _ hr,←he]
    exact Ideal.le_radical (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨i,hi,hik⟩ := pow_patch_le (hv k hk) le_sup_left
  obtain ⟨j,hj,hjL⟩ := pow_patch_le (hv L hL) le_sup_left
  obtain ⟨b,N,hb⟩ := h i j hi hj
  refine ⟨b,N,fun n hn z hz => timesM_mono hjL (hb n hn z ?_)⟩
  have hm : v^i ∈ J ⊔ Ideal.span {w^k} :=
    hik (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨a,ha,c,hc,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hc
  rw [←he,add_smul,mul_comm (w^k),mul_smul]
  exact (timesM J _).add_mem (Submodule.smul_mem_smul ha Submodule.mem_top)
    ((timesM J _).smul_mem _ hz)

lemma ApproxReg.other_var (hu : ∀ i : ℕ, 0 < i → ApproxReg U (Z ⊔ Ideal.span {v^i}) u)
    (hw : ∀ k : ℕ, 0 < k → ApproxReg U (Z ⊔ Ideal.span {u^k}) w)
    (hv : ∀ L : ℕ, 0 < L → v ∈ ((Z ⊔ Ideal.span {w}) ⊔ Ideal.span {u^L}).radical)
    (hv' : ∀ k i : ℕ, 0 < k → 0 < i → w ∈
      ((Z ⊔ Ideal.span {u^k}) ⊔ Ideal.span {v^i}).radical) :
    ApproxReg U (Z ⊔ Ideal.span {w}) u := by
  intro k L hk hL
  let T := Z ⊔ Ideal.span {w} ⊔ Ideal.span {u^L}
  obtain ⟨i,hi,hiv⟩ := pow_patch_le (hv L hL) (show Z ≤ T from le_sup_left.trans le_sup_left)
  obtain ⟨j,hj,hjw⟩ := pow_patch_le (hv' k i hk hi)
    (show Z ⊔ Ideal.span {u^k} ≤ _ from le_sup_left)
  obtain ⟨b,N,hb⟩ := hw k hk 1 j one_pos hj
  obtain ⟨c,P,hc⟩ := hu i hi k L hk hL
  refine ⟨c+b,max N P,?_⟩
  intro n hn z hz
  obtain ⟨y,hy⟩ := timesM_add_mem.mp hz
  have hwy := timesM_mono hjw (hb n (le_trans (le_max_left ..) hn) y (by
    rw [pow_one,timesM_add_mem]
    exact ⟨z,by rw [←neg_sub];exact (timesM Z _).neg_mem hy⟩))
  rw [sup_right_comm] at hwy
  obtain ⟨r,hr⟩ := timesM_add_mem.mp hwy
  let K := Z ⊔ Ideal.span {v^i}
  have h0 : u^k • (((U n)^b) z - w • r) ∈ timesM K (M n) := by
    have h1 := timesM_mono (show Z ≤ K from le_sup_left) (timesM_stable ((U n)^b) Z hy)
    rw [map_sub,map_smul,map_smul] at h1
    have h2 := (timesM K _).smul_mem w hr
    rw [smul_sub,smul_comm w (u^k)] at h2
    rw [smul_sub]
    simpa only [sub_add_sub_cancel] using (timesM K _).add_mem h1 h2
  have h3 := timesM_mono (show K ⊔ Ideal.span {u^L} ≤ T from sup_le hiv le_sup_right)
    (hc n (le_trans (le_max_right ..) hn) _ h0)
  rw [map_sub,map_smul] at h3
  rw [pow_add,Module.End.mul_apply]
  exact ((timesM T _).sub_mem_iff_left
    (Submodule.smul_mem_smul (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Ideal.mem_span_singleton_self w))) Submodule.mem_top)).mp h3
end ApproxRegular
section PatchPair
open IsLocalRing
variable {D : Type*} [CommRing D] [IsLocalRing D] {d : ℕ}
  {x y : Fin d → D} {e : Fin d → ℕ} {i j : Fin d}
lemma patch_params (hx : Params x) (he : ∀ i, 0 < e i) :
    (patch x e).radical = maximalIdeal D := by
  rw [←hx]
  apply le_antisymm
  · apply Ideal.radical_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Ideal.mem_of_dvd _ (dvd_pow_self _ (he k).ne') (Ideal.subset_span (Set.mem_range_self k))
  · rw [←Ideal.radical_idem (patch x e)]
    apply Ideal.radical_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨e k,Ideal.subset_span (Set.mem_range_self k)⟩

def omitTwo (x : Fin d → D) (e : Fin d → ℕ) (i j : Fin d) : Ideal D :=
  Ideal.span ((fun k => x k ^ e k) '' {k | k ≠ i ∧ k ≠ j})

lemma away_split (x : Fin d → D) (e : Fin d → ℕ) (hne : i ≠ j) :
    away x e i = omitTwo x e i j ⊔ Ideal.span {x j ^ e j} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    by_cases eq : k=j
    · subst k;exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    exact Submodule.mem_sup_left (Ideal.subset_span ⟨k,⟨hk,eq⟩,rfl⟩)
  · exact sup_le (Ideal.span_mono (Set.image_mono (fun _ h => h.1)))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨j,hne.symm,rfl⟩))

lemma pair_params (hx : Params x) (he : ∀ i, 0 < e i) (hne : i ≠ j)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (omitTwo x e i j ⊔ Ideal.span {x j^l} ⊔ Ideal.span {x i^k}).radical = maximalIdeal D := by
  rw [patch_rad_pow _ _ hk,sup_right_comm,patch_rad_pow _ _ hl,sup_right_comm]
  have hp := patch_params hx he
  rw [patch_eq _ _ i,away_split _ _ hne,patch_rad_pow _ _ (he i),sup_right_comm,
    patch_rad_pow _ _ (he j),sup_right_comm] at hp
  exact hp

lemma omit_eq (x : Fin d → D) {a : ℕ} (e : Fin d → ℕ) (i j : Fin d) :
    omitTwo x (Function.update e j a) i j = omitTwo x e i j := by
  unfold omitTwo
  congr 1
  exact Set.EqOn.image_eq (fun k hk => by simp only [Function.update_of_ne hk.2])

lemma omit_comm (x : Fin d → D) (e : Fin d → ℕ) (i j : Fin d) :
    omitTwo x e j i = omitTwo x e i j := by simp only [omitTwo,and_comm]
end PatchPair

section RegFam
open IsLocalRing
variable {D : Type*} [CommRing D] [IsLocalRing D] {d : ℕ}
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module D (M n)]
    {U : ∀ n, Module.End D (M n)} {x y : Fin d → D}

def RegFam (U : ∀ n, Module.End D (M n)) (x : Fin d → D) :=
  ∀ e : Fin d → ℕ, (∀ j, 0 < e j) → ∀ i, ApproxReg U (away x e i) (x i)

lemma RegFam.pair (h : RegFam U x) (e : Fin d → ℕ) (he : ∀ j, 0 < e j)
    {i j : Fin d} (hne : i ≠ j) (r : ℕ) (hr : 0 < r) :
    ApproxReg U (omitTwo x e i j ⊔ Ideal.span {x j^r}) (x i) := by
  have h0 := h (Function.update e j r) (fun k => by
    by_cases hk : k=j
    · simpa [hk]
    rw [Function.update_of_ne hk]
    exact he _) i
  rw [away_split _ _ hne,omit_eq,Function.update_self] at h0
  exact h0

lemma RegFam.change (h : RegFam U x) (hx : Params x) (hy : Params y)
    (j : Fin d) (hxy : ∀ k, k ≠ j → y k = x k) : RegFam U y := by
  intro e he i
  have hp (z : Fin d → D) (hz : Params z) (k : Fin d) :
      (away z e k ⊔ Ideal.span {z k}).radical = maximalIdeal D := by
    have hu := patch_params hz he
    rw [patch_eq _ _ k,patch_rad_pow _ _ (he k)] at hu
    exact hu
  by_cases hij : i=j
  · subst i
    have ha : away y e j = away x e j := by
      unfold away
      congr 1
      exact Set.EqOn.image_eq (fun k hk => by simp only [hxy k hk])
    rw [ha]
    exact (h e he j).last_var ((hp x hx j).trans (by rw [←ha,hp y hy]))
  let Z := omitTwo x e i j
  have hz : omitTwo y e i j = Z := by
    unfold Z omitTwo
    congr 1
    exact Set.EqOn.image_eq (fun k hk => by simp only [hxy k hk.2])
  have hx' (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
      (Z ⊔ Ideal.span {x i^k} ⊔ Ideal.span {x j^l}).radical = maximalIdeal D := by
    rw [sup_right_comm]
    exact pair_params hx he hij hk hl
  have hy' (k : ℕ) (hk : 0 < k) :
      (Z ⊔ Ideal.span {y j ^ e j} ⊔ Ideal.span {x i^k}).radical = maximalIdeal D := by
    rw [←hz,←hxy i hij]
    exact pair_params hy he hij hk (he j)
  rw [away_split _ _ hij,hz,hxy i hij]
  refine ApproxReg.other_var (h.pair e he hij) ?_ ?_ ?_
  · intro k hk
    have hv := h.pair e he (Ne.symm hij) k hk
    rw [omit_comm x e i j] at hv
    apply hv.last_var
    have h1 := hx' k 1 hk one_pos
    have h2 := hy' k hk
    rw [pow_one] at h1
    rw [sup_right_comm] at h2
    exact h1.trans h2.symm
  · intro L hL
    rw [hy' _ hL,←hx]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_range_self _))
  · intro k l hk hl
    rw [hx' _ _ hk hl,←hy]
    exact Ideal.le_radical (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j)) _ (he j))

lemma RegFam.all [IsNoetherianRing D] (h : RegFam U x) (hx : Params x) (hy : Params y) :
    RegFam U y := param_connect (RegFam U) (fun _ _ ha hb i he h => h.change ha hb i he) _ _ hx hy h
end RegFam
section UseFam
open IsLocalRing
universe v
variable {A D : Type v} [CommRing A] [CommRing D] [Algebra A D] [IsLocalRing D] {d : ℕ}
    {M : ℕ → Type v} [∀ n, AddCommGroup (M n)] [∀ n, Module D (M n)]
    {U : ∀ n, Module.End D (M n)} {x y : Fin d → D}

lemma RegFam.uniform (h : RegFam U x) {t : ℕ} (ht : 0 < t) :
    ∃ b N : ℕ, ∀ n ≥ N, ColonBound x (U n) b t := by
  classical
  let T := Fin d × (Fin d → Fin t)
  let e (q : T) := fun j => (q.2 j).val + 1
  choose b N hb using fun q : T => h (e q) (fun _ => Nat.succ_pos _) q.1 1 t one_pos ht
  let u := Finset.univ.sup b
  refine ⟨u,Finset.univ.sup N,?_⟩
  intro n hn i f hf z hz
  let q : T := (i,fun j => ⟨f j-1,by have := hf j;omega⟩)
  have he : e q = f := funext fun j => Nat.sub_add_cancel (hf j).1
  have hh := hb q n ((Finset.le_sup (f:=N) (Finset.mem_univ q)).trans hn) z
  rw [he,pow_one] at hh
  have hle : b q ≤ u := Finset.le_sup (f:=b) (Finset.mem_univ q)
  rw [←Nat.sub_add_cancel hle,pow_add,Module.End.mul_apply]
  exact timesM_stable _ _ (hh hz)

lemma Balanced.less
    {S : Type v} [AddCommGroup S] [Module D S] [Module A S] [IsScalarTower A D S]
    {f : Module.End D S} {J : Ideal D} {s t : ℕ}
    (h : Balanced A f J t) (he : s ≤ t) : Balanced A f J s :=
  ⟨lt_of_lt_of_le h.1 (wt_anti f A he le_rfl), h.2.1,
    h.2.2.trans (mul_le_mul_right (wt_anti f A he le_rfl) 2)⟩

theorem family_lower [IsNoetherianRing D] [∀ n, Module A (M n)] [∀ n, IsScalarTower A D (M n)]
    (U : ∀ n, Module.End D (M n)) (hx : Params x) (hy : Params y)
    (h : RegFam U y) (hs : ∀ n, Balanced A (U n) (Ideal.span (Set.range y)) (n+1))
    {t m : ℕ} (ht : 0 < t) (hf : HasFiltration x t m) : t^d ≤ m := by
  obtain ⟨b,N,hb⟩ := (h.all hy hx).uniform ht
  apply models_lower (A:=A) x y (hx.trans hy.symm) _ ht hf
  exact ⟨b,fun s => ⟨M (N+s),inferInstance,inferInstance,inferInstance,inferInstance,
    U (N+s),hb _ (by omega),(hs (N+s)).less (by omega)⟩⟩
end UseFam
section Eigen
universe v
variable {A D V : Type v} [CommRing A] [CommRing D] [CommRing V] [Algebra A D] [Algebra A V]

def ScaledChar (u : V) (F : D →ₗ[A] V) := F 1 = u ∧ ∀ x y, F x * F y = u * F (x*y)

theorem ScaledChar.module {u : V} {F : D →ₗ[A] V} (h : ScaledChar u F) :
    ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module D M) (_ : Module A M)
      (_ : IsScalarTower A D M) (U : Module.End D M) (i : V →ₗ[A] M) (j : M →ₗ[A] V),
      (∀ x, i (j x) = U x) ∧ ∀ y, j (i y) = u*y := by
  let S : Submodule A (D →ₗ[A] V) := {
    carrier := {g | ∀ x y, F x * g y = u * g (x*y)}
    zero_mem' := by intro x y;simp
    add_mem' := by
      intro f g hf hg x y
      simp only [LinearMap.add_apply,mul_add,hf x y,hg x y]
    smul_mem' := by
      intro r f hf x y
      simp only [LinearMap.smul_apply,mul_smul_comm,hf x y] }
  let act (d : D) (g : S) : S :=
    ⟨g.val.comp (LinearMap.mul A D d),fun x y => by
      change F x * g.val (d*y) = u * g.val (d*(x*y))
      rw [mul_left_comm d x]
      exact g.property _ _⟩
  letI : SMul D S := ⟨act⟩
  have ev (r : D) (g : S) (x : D) : (r • g).val x = g.val (r*x) := rfl
  letI : Module D S := {
    one_smul := by intro g;ext x;rw [ev,one_mul]
    mul_smul := by intro a b g;ext x;rw [ev,ev,ev,mul_assoc,mul_left_comm]
    smul_zero := by intro a;ext x;rw [ev];rfl
    smul_add := by intro a g f;ext x;change (a • (g+f)).val x = (a • g).val x + (a • f).val x;rw [ev,ev,ev];rfl
    add_smul := by intro a b g;ext x;change ((a+b) • g).val x = (a • g).val x + (b • g).val x;rw [ev,ev,ev,add_mul,map_add]
    zero_smul := by intro g;ext x;rw [ev,zero_mul,map_zero];rfl }
  have tower : IsScalarTower A D S := ⟨fun a d g => by
    ext x
    change ((a • d) • g).val x = a • ((d • g).val x)
    rw [ev,ev,smul_mul_assoc,map_smul]⟩
  let i : V →ₗ[A] S := {
    toFun y := ⟨y • F,fun a b => by
      change F a * (y * F b) = u * (y * F (a*b))
      rw [mul_left_comm,h.2,mul_left_comm u]⟩
    map_add' := by intro x y;exact Subtype.ext (add_smul x y F)
    map_smul' := by intro a y;exact Subtype.ext (smul_assoc a y F) }
  let j : S →ₗ[A] V := {
    toFun x := x.val 1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have eq (g : S) (a : D) : (i (j g)).val a = u * g.val a := by
    change g.val 1 * F a = _
    rw [mul_comm,g.property a 1,mul_one]
  let U : Module.End D S := {
    toFun g := i (j g)
    map_add' := by intros;simp only [map_add]
    map_smul' := by
      intro d g
      change i (j (d • g)) = d • i (j g)
      ext x
      rw [eq,ev,ev,eq] }
  refine ⟨S,inferInstance,inferInstance,inferInstance,tower,U,i,j,fun _ => rfl,fun y => ?_⟩
  change y * F 1 = _
  rw [h.1,mul_comm]
end Eigen
section Wtransfer
open Module
universe v
variable {A D E V M : Type v} [CommRing A] [CommRing D] [Algebra A D]
  [AddCommGroup E] [Module A E] [AddCommGroup V] [Module A V]
  [AddCommGroup M] [Module D M] [Module A M] [IsScalarTower A D M]

lemma timesM_base (I : Ideal A) (z : M) :
    z ∈ timesM (I.map (algebraMap A D)) M ↔ z ∈ timesM I M := by
  change z ∈ (timesM (I.map (algebraMap A D)) M).restrictScalars A ↔ _
  rw [timesM,Ideal.smul_restrictScalars]
  rfl

lemma wt_base (I : Ideal A) (U : Module.End D M) (s : ℕ) :
    wt U A s (I.map (algebraMap A D)) = wt (U.restrictScalars A) A s I := by
  have h : (((timesM (I.map (algebraMap A D)) M).comap (U^s)).restrictScalars A) =
      (timesM I M).comap ((U.restrictScalars A)^s) := by
    ext x
    have he : (U.restrictScalars A ^ s) x = (U^s) x := by
      induction s generalizing x with
      | zero => rfl
      | succ s ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih];rfl
    rw [Submodule.restrictScalars_mem,Submodule.mem_comap,Submodule.mem_comap,he]
    exact timesM_base I _
  unfold wt
  rw [←h]
  rfl

lemma qsize_pull (J : Submodule A E) (K : Submodule A V) (f : E →ₗ[A] V)
    (h : ∀ x, f x ∈ K → x ∈ J) : qsize A J ≤ qsize A K := by
  apply (qsize_anti A (show K.comap f ≤ J from fun x => h x)).trans
  let u := K.mkQ.comp f
  have he : u.ker = K.comap f := by ext;simp [u]
  rw [←he,qsize,(u.quotKerEquivRange).length_eq]
  exact length_le_of_injective u.range.subtype (Submodule.subtype_injective _)

lemma wt_cross (I : Ideal A) (U : Module.End D M) (W : Module.End A V)
    (i : V →ₗ[A] M) (j : M →ₗ[A] V)
    (h1 : ∀ x, i (j x) = U x) (h2 : ∀ y, j (i y) = W y) (s : ℕ) :
    wt U A 1 (I.map (algebraMap A D)) ≤ wt W A 0 I ∧
    wt W A (s+1) I ≤ wt U A s (I.map (algebraMap A D)) := by
  rw [wt_base,wt_base]
  have eq (n : ℕ) (y) : (W^(n+1)) y = j (((U.restrictScalars A)^n) (i y)) := by
    induction n with
    | zero => simpa using (h2 y).symm
    | succ n ih =>
      rw [pow_succ' W (n+1),Module.End.mul_apply,ih,pow_succ' (U.restrictScalars A),Module.End.mul_apply,
        ←h2, h1]
      rfl
  constructor
  · apply qsize_pull _ _ j
    intro x hx
    rw [Submodule.mem_comap,pow_zero,Module.End.one_apply] at hx
    rw [Submodule.mem_comap,pow_one,LinearMap.restrictScalars_apply,←h1]
    exact Submodule.smul_top_le_comap_smul_top I i hx
  · apply qsize_pull _ _ i
    intro x hx
    rw [Submodule.mem_comap,eq]
    exact Submodule.smul_top_le_comap_smul_top I j hx

lemma scaled_balance (I : Ideal A) (U : Module.End D M) (W : Module.End A V)
    (i : V →ₗ[A] M) (j : M →ₗ[A] V)
    (h1 : ∀ x, i (j x) = U x) (h2 : ∀ y, j (i y) = W y) (s : ℕ)
    (hp : 0 < wt W A 0 I) (hf : wt W A 0 I ≠ ⊤)
    (he : wt W A 0 I ≤ 2 * wt W A (s+1) I) :
    Balanced A U (I.map (algebraMap A D)) s := by
  obtain ⟨h,h'⟩ := wt_cross I U W i j h1 h2 s
  have h2 := he.trans (mul_le_mul_right h' 2)
  refine ⟨?_,ne_top_of_le_ne_top hf h,h.trans h2⟩
  by_contra! hn
  exact hp.not_ge (h2.trans (by simp [nonpos_iff_eq_zero.mp hn]))
end Wtransfer

section ScLower
universe v
variable {A D : Type v} [CommRing A] [CommRing D] [Algebra A D] {d : ℕ}

lemma away_map (f : A →+* D) (x : Fin d → A) (e : Fin d → ℕ) (i : Fin d) :
    (away x e i).map f = away (f ∘ x) e i := by
  rw [away,Ideal.map_span,Set.image_image]
  simp [away]

lemma regfam_map {M V : ℕ → Type v} [∀ n, AddCommGroup (M n)] [∀ n, Module D (M n)]
    [∀ n, Module A (M n)] [∀ n, IsScalarTower A D (M n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module A (V n)]
    (U : ∀ n, Module.End D (M n)) (i : ∀ n, V n →ₗ[A] M n) (j : ∀ n, M n →ₗ[A] V n)
    (h1 : ∀ n x, i n (j n x) = U n x)
    {y : Fin d → A} (hy : RegFam (M:=V) (fun n => (1:Module.End A (V n))) y) :
    RegFam U (algebraMap A D ∘ y) := by
  intro e he l k L hk hL
  obtain ⟨b,N,hb⟩ := hy e he l k L hk hL
  refine ⟨1,N,?_⟩
  intro n hn z hz
  rw [←away_map,Function.comp_apply,←map_pow,algebraMap_smul,timesM_base] at hz
  have ht := hb n hn (j n z) (by
    rw [←map_smul]
    exact Submodule.smul_top_le_comap_smul_top _ (j n) hz)
  rw [one_pow,Module.End.one_apply] at ht
  rw [pow_one,←h1,←away_map,Function.comp_apply,←map_pow,
    ←Set.image_singleton,←Ideal.map_span,←Ideal.map_sup,timesM_base]
  exact Submodule.smul_top_le_comap_smul_top _ (i n) ht

noncomputable def actionEnd {V : Type v} [CommRing V] [Algebra A V] (u : V) :
    Module.End A V := Algebra.lmul A V u

theorem scaled_lower [IsLocalRing D] [IsNoetherianRing D] (y : Fin d → A)
    (hy : Params (algebraMap A D ∘ y))
    (V : ℕ → Type v) [∀ n, CommRing (V n)] [∀ n, Algebra A (V n)]
    (u : ∀ n, V n) (F : ∀ n, D →ₗ[A] V n) (hf : ∀ n, ScaledChar (u n) (F n))
    (hr : RegFam (M:=V) (fun n => (1:Module.End A (V n))) y)
    (hw : ∀ n, let W := actionEnd (A:=A) (u n); let I := Ideal.span (Set.range y)
               0 < wt W A 0 I ∧ wt W A 0 I ≠ ⊤ ∧ wt W A 0 I ≤ 2 * wt W A (n+1+1) I)
    {x : Fin d → D} (hx : Params x) {t m : ℕ} (ht : 0 < t)
    (h : HasFiltration x t m) : t^d ≤ m := by
  choose M ag md ma tower U i j he using fun n => (hf n).module
  have h1 := fun n => (he n).1
  refine family_lower (A:=A) U hx hy (regfam_map U i j h1 hr) ?_ ht h
  intro n
  rw [Set.range_comp,←Ideal.map_span]
  exact scaled_balance _ _ (actionEnd (A:=A) (u n)) (i n) (j n) (h1 n) (he n).2 _
    (hw n).1 (hw n).2.1 (hw n).2.2
end ScLower

section Cost
variable (A : Type*) [CommRing A] {S : Type*} [CommRing S] [Algebra A S]

lemma rel_power_mod (J : Ideal S) (b : S) {q : ℕ}
    (h : ∀ z, b*z ∈ J → z ∈ J ⊔ Ideal.span {b^q}) (t : ℕ) (ht : t ≤ q) :
    relLen A (J ⊔ Ideal.span {b^t}) = t * relLen A (J ⊔ Ideal.span {b}) := by
  induction t with
  | zero =>
    rw [pow_zero,Ideal.span_singleton_one,sup_top_eq,Nat.cast_zero,zero_mul]
    exact Module.length_eq_zero
  | succ t ih =>
    obtain ⟨K,hk,hl⟩ := rel_step A (J ⊔ Ideal.span {b^(t+1)}) b
    have eq : K = J ⊔ Ideal.span {b^t} := by
      apply le_antisymm
      · intro z hz
        obtain ⟨w,hw,u,hu,e⟩ := Submodule.mem_sup.mp ((hk z).mp hz)
        obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hu
        have h' : z - b^t * v ∈ J ⊔ Ideal.span {b^q} := by
          apply h
          rw [mul_sub,←mul_assoc,←pow_succ',←e,add_sub_cancel_right]
          exact hw
        have hl : J ⊔ Ideal.span {b^q} ≤ J ⊔ Ideal.span {b^t} := sup_le_sup le_rfl
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega)))
        exact ((J ⊔ Ideal.span {b^t} : Ideal S).sub_mem_iff_left
          (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))).mp (hl h')
      · apply sup_le
        · exact fun z hz => (hk z).mpr (Submodule.mem_sup_left (J.mul_mem_left _ hz))
        · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
          rw [hk,←pow_succ']
          exact Submodule.mem_sup_right (Ideal.subset_span (by simp))
    have le : Ideal.span {b^(t+1)} ≤ Ideal.span {b} :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_span_singleton.mpr
        (dvd_pow_self _ (Nat.succ_ne_zero _)))
    rw [hl,eq,ih (by omega),sup_assoc,sup_eq_right.mpr le,Nat.cast_succ,add_mul,one_mul]

noncomputable def cost (I : Ideal S) (a : S) := relLen A (I ⊔ Ideal.span {a})

lemma cost_root (I J : Ideal S) {a b : S} {q : ℕ} (hq : 0 < q)
    (he : I = J ⊔ Ideal.span {a}) (h : ∀ z, a*z ∈ J → z ∈ I)
    (hb : a - b^q ∈ J) : (q:ℕ∞) * cost A I b = relLen A I := by
  have he' : I = J ⊔ Ideal.span {b^q} := by
    rw [he]
    apply le_antisymm
    · apply sup_le le_sup_left
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact Submodule.mem_sup.mpr ⟨_,hb,_,Ideal.mem_span_singleton_self _,sub_add_cancel ..⟩
    · apply sup_le le_sup_left
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact Submodule.mem_sup.mpr ⟨_,J.neg_mem hb,_,Ideal.mem_span_singleton_self _,by abel⟩
  have hr (z) (hz : b*z ∈ J) : z ∈ J ⊔ Ideal.span {b^q} := by
    rw [←he']
    apply h
    have hz' : b^q*z ∈ J := by
      obtain ⟨d,hd⟩ := dvd_pow_self b hq.ne'
      rw [hd,mul_comm b,mul_assoc]
      exact J.mul_mem_left d hz
    exact (J.sub_mem_iff_left hz').mp (by rw [←sub_mul];exact Ideal.mul_mem_right _ _ hb)
  rw [cost,he',sup_assoc,sup_eq_right.mpr
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self b hq.ne'))]
  exact (rel_power_mod A J b hr _ le_rfl).symm

lemma cost_mul (I : Ideal S) (a b : S) :
    cost A I (a*b) ≤ cost A I b + cost A I a := by
  obtain ⟨K,hk,hl⟩ := rel_step A (I ⊔ Ideal.span {a*b}) a
  have hb : I ⊔ Ideal.span {b} ≤ K := by
    apply sup_le
    · exact fun z hz => (hk z).mpr (Submodule.mem_sup_left (I.mul_mem_left _ hz))
    · rw [Ideal.span_singleton_le_iff_mem,hk]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  rw [cost,hl,sup_assoc,sup_eq_right.mpr
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right a b))]
  exact add_le_add (rel_anti A hb) le_rfl

lemma cost_pow (I : Ideal S) (a : S) (s : ℕ) :
    cost A I (a^s) ≤ s * cost A I a := by
  induction s with
  | zero =>
    rw [pow_zero,cost,Ideal.span_singleton_one,sup_top_eq,Nat.cast_zero,zero_mul,relLen]
    exact Module.length_eq_zero.le
  | succ s ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    exact (cost_mul A I a _).trans (add_le_add ih le_rfl)
end Cost

section Cbound
universe v
variable {A S : Type v} [CommRing A] [CommRing S] [Algebra A S]

lemma cost_split (I : Ideal A) (u : S) (s : ℕ) :
    let W := actionEnd (A:=A) u
    relLen A (I.map (algebraMap A S)) = wt W A s I + cost A (I.map (algebraMap A S)) (u^s) := by
  intro W
  obtain ⟨K,hk,he⟩ := rel_step A (I.map (algebraMap A S)) (u^s)
  have eq (z) : (W^s) z = u^s*z := by
    clear hk he
    induction s with
    | zero => simp
    | succ t ih =>
      rw [pow_succ' W,Module.End.mul_apply,ih,pow_succ',mul_assoc]
      rfl
  have heq : (timesM I S).comap (W^s) = K.restrictScalars A := by
    ext z
    rw [Submodule.mem_comap,eq,timesM,Ideal.smul_top_eq_map,Submodule.restrictScalars_mem,
      Submodule.restrictScalars_mem,hk]
  rw [he,wt,heq]
  rfl

lemma wt_zero_eq (I : Ideal A) (W : Module.End A S) :
    wt W A 0 I = relLen A (I.map (algebraMap A S)) := by
  have he : (timesM I S).comap (W^0) = (I.map (algebraMap A S)).restrictScalars A := by
    ext z
    rw [Submodule.mem_comap,pow_zero,Module.End.one_apply,timesM,Ideal.smul_top_eq_map]
  rw [wt,he]
  rfl

lemma enat_two_cost {x y z w L : ℕ∞} {q s : ℕ} (hs : 0 < s) (hq : 4*s ≤ q)
    (hf : L ≠ ⊤) (he : L = w+z)
    (hx : (q:ℕ∞)*x=L) (hy : (q:ℕ∞)*y=L)
    (hz : z ≤ (s:ℕ∞)*(x+y)) : L ≤ 2*w := by
  have h : (2:ℕ∞)*z ≤ L := by
    have hb : (2:ℕ∞)*(2*z) ≤ 2*L := by
      calc
        _ ≤ 2*(2*((s:ℕ∞)*(x+y))) := by gcongr
        _ = ((4*s:ℕ):ℕ∞)*(x+y) := by push_cast;ring
        _ ≤ (q:ℕ∞)*(x+y) := by gcongr
        _ = 2*L := by rw [mul_add,hx,hy,two_mul]
    rw [two_mul (2*z),two_mul L] at hb
    exact le_of_not_gt fun h => (not_lt_of_ge hb) (by
      have h' := ENat.add_lt_add h h
      exact h')
  have hzf : z ≠ ⊤ := ne_top_of_le_ne_top hf (he ▸ le_add_self)
  have hwf : w ≠ ⊤ := ne_top_of_le_ne_top hf (he ▸ le_self_add)
  lift L to ℕ using hf
  lift w to ℕ using hwf
  lift z to ℕ using hzf
  norm_cast at he h ⊢
  omega

lemma cost_balance (I : Ideal A) (x y : S) {s q : ℕ} (hs : 0 < s) (hq : 4*s ≤ q)
    (hf : relLen A (I.map (algebraMap A S)) ≠ ⊤)
    (hx : (q:ℕ∞) * cost A (I.map (algebraMap A S)) x = relLen A (I.map (algebraMap A S)))
    (hy : (q:ℕ∞) * cost A (I.map (algebraMap A S)) y = relLen A (I.map (algebraMap A S))) :
    wt (actionEnd (A:=A) (x*y)) A 0 I ≤ 2 * wt (actionEnd (A:=A) (x*y)) A s I := by
  rw [wt_zero_eq]
  exact enat_two_cost hs hq hf (cost_split I (x*y) s) hy hx
    ((cost_pow _ _ _ s).trans (mul_le_mul_right (cost_mul A _ _ _) _))
end Cbound
section PositiveRel
open IsLocalRing
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [IsLocalRing A] [IsNoetherianRing A] [Nontrivial S] [Module.Finite A S]

lemma rel_base_bounds (I : Ideal A) (hi : I.radical = maximalIdeal A) :
    0 < relLen A (I.map (algebraMap A S)) ∧ relLen A (I.map (algebraMap A S)) ≠ ⊤ := by
  have hj : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal A).ne_top (by simp [←hi,h])
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hj
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (A ⧸ I) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal,
      ←map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := I)), ← hi,
      Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]),Ideal.map_quotient_self]
    exact IsNoetherianRing.isNilpotent_nilradical _
  have hn : I.map (algebraMap A S) ≠ ⊤ := by
    intro e
    have hle : I ≤ (Module.annihilator A S).jacobson := by
      refine (le_maximalIdeal hj).trans ?_
      rw [←jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact Ideal.jacobson_mono bot_le
    apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator hle
    rw [Ideal.smul_top_eq_map,e]
    rfl
  let J := I.map (algebraMap A S)
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hn
  letI : Algebra (A ⧸ I) (S ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp le_rfl)
  have : IsScalarTower A (A ⧸ I) (S ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A (S ⧸ J) := Module.Finite.trans S _
  have : Module.Finite (A ⧸ I) (S ⧸ J) := Module.Finite.of_restrictScalars_finite A _ _
  change 0 < Module.length A (S ⧸ J) ∧ Module.length A (S ⧸ J) ≠ ⊤
  rw [Module.length_eq_of_surjective (R := A ⧸ I) (S := A) (M := S ⧸ J)
    Ideal.Quotient.mk_surjective]
  exact ⟨Module.length_pos,Module.length_ne_top⟩
end PositiveRel

section TwoCost
open IsLocalRing
universe v
variable {A : Type v} [CommRing A] [IsLocalRing A] {d : ℕ} {y : Fin d → A}
  {V : ℕ → Type v} [∀ n, CommRing (V n)] [∀ n, Algebra A (V n)]

lemma RegFam.cost_at (h : RegFam (M:=V) (fun n => (1:Module.End A (V n))) y) (i : Fin d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (b : V n) (q : ℕ), 0 < q →
      algebraMap A (V n) (y i) - b^q ∈ (away y (fun _ => 1) i).map (algebraMap A (V n)) →
      (q:ℕ∞) * cost A ((Ideal.span (Set.range y)).map (algebraMap A (V n))) b =
        relLen A ((Ideal.span (Set.range y)).map (algebraMap A (V n))) := by
  let J := away y (fun _ => 1) i
  obtain ⟨r,N,hr⟩ := h (fun _ => 1) (fun _ => one_pos) i 1 1 one_pos one_pos
  refine ⟨N,?_⟩
  intro n hn b q hq hb
  have eq : Ideal.span (Set.range y) = J ⊔ Ideal.span {y i} :=
    diag_span y y i (fun _ _ => rfl)
  refine cost_root A _ _ hq (by rw [eq,Ideal.map_sup,Ideal.map_span,
    Set.image_singleton]) ?_ hb
  intro z hz
  have hh := hr n hn z
  simp only [pow_one,one_pow,Module.End.one_apply] at hh
  simp only [timesM,Ideal.smul_top_eq_map,Submodule.restrictScalars_mem] at hh
  rw [Algebra.smul_def] at hh
  rw [eq]
  exact hh hz

lemma shift_reg (h : RegFam (M:=V) (fun n => (1:Module.End A (V n))) y) (m : ℕ) :
    RegFam (M:=fun n => V (m+n)) (fun n => (1:Module.End A (V (m+n)))) y := by
  intro e he i k L hk hL
  obtain ⟨b,N,hb⟩ := h e he i k L hk hL
  exact ⟨b,N,fun n hn => hb (m+n) (by omega)⟩

variable {D : Type v} [CommRing D] [Algebra A D] [IsLocalRing D] [IsNoetherianRing D]

theorem two_roots_lower [IsNoetherianRing A] [∀ n, Nontrivial (V n)] [∀ n, Module.Finite A (V n)]
    (hy : Params y) (hd : Params (algebraMap A D ∘ y)) (i j : Fin d) (hne : i ≠ j)
    (hr : RegFam (M:=V) (fun n => (1:Module.End A (V n))) y)
    (hV : ∀ n : ℕ, ∃ (q : ℕ) (a b : V n) (F : D →ₗ[A] V n),
      4*(n+2) ≤ q ∧ a^q=algebraMap A (V n) (y i) ∧
      algebraMap A (V n) (y j) - b^q ∈ Ideal.span {algebraMap A (V n) (y i)} ∧
      ScaledChar (a*b) F)
    {x : Fin d → D} (hx : Params x) {t m : ℕ} (ht : 0 < t) (hf : HasFiltration x t m) :
    t^d ≤ m := by
  choose q a b F he using hV
  obtain ⟨k,hk⟩ := hr.cost_at i
  obtain ⟨l,hl⟩ := hr.cost_at j
  let N := k+l
  refine scaled_lower y hd (fun n => V (N+n)) (fun n => a (N+n)*b (N+n)) (fun n => F (N+n))
    (fun n => (he _).2.2.2) (shift_reg hr N) ?_ hx ht hf
  intro n
  let r := N+n
  have hq : 4*(n+1+1) ≤ q r := le_trans (by unfold r;omega) (he r).1
  have hq' : 0 < q r := by omega
  have h1 := hk r (by unfold r N;omega) (a r) _ hq' (by rw [(he r).2.1,sub_self];exact Ideal.zero_mem _)
  have h2 := hl r (by unfold r N;omega) (b r) _ hq' (by
    apply le_trans (show Ideal.span {algebraMap A (V r) (y i)} ≤ _ from ?_) le_rfl (he r).2.2.1
    rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.mem_map_of_mem
    exact Ideal.subset_span ⟨i,hne,by simp⟩)
  obtain ⟨hp,hfin⟩ := rel_base_bounds (S:=V r) _ hy
  exact ⟨by rw [wt_zero_eq];exact hp,by rw [wt_zero_eq];exact hfin,
    cost_balance _ _ _ (by omega) hq hfin h1 h2⟩
end TwoCost

section Baux
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {I : Ideal A}
    {j : A →+* S}

lemma Based.full (h : Based I ⊥ j) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (e : ι → S),
      (∀ b, ∃ x, b = Rep j e x) ∧
      (∀ x, Rep j e x = 0 → ∀ i, x i ∈ I) := by
  obtain ⟨ι,ft,ne,e,he,hi⟩ := h.basis
  simp only [Ideal.Quotient.eq,Ideal.mem_bot,sub_eq_zero] at he
  simp only [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_bot] at hi
  exact ⟨ι,ft,ne,e,he,hi⟩

lemma Based.fin (h : Based I ⊥ (algebraMap A S)) : Module.Finite A S := by
  obtain ⟨ι,_,_,e,he,_⟩ := h.full
  have top : Submodule.span A (Set.range e) = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨x,rfl⟩ := he b
    apply Submodule.sum_mem
    intro i _
    rw [←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  exact ⟨⟨(Set.finite_range e).toFinset,by simpa using top⟩⟩

lemma Based.nontriv (h : Based I ⊥ j) (hi : I ≠ ⊤) : Nontrivial S := by
  by_contra! hn
  have h1 : j 1 ∈ I.map j := by rw [Subsingleton.elim (j 1) 0]; exact Ideal.zero_mem _
  exact hi (top_unique (fun z _ => by simpa using I.mul_mem_left z (h.pure le_rfl h1)))

lemma Based.mod_reg (h : Based I ⊥ j) (K L : Ideal A) (a : A)
    (hr : ∀ x, a*x ∈ K ⊔ I → x ∈ L)
    (z : S) (hz : j a*z ∈ K.map j) : z ∈ L.map j := by
  obtain ⟨ι,_,_,e,he,hi⟩ := h.full
  have hp (y : S) (hy : y ∈ K.map j) :
      ∀ b : S, ∃ x : ι → A, (∀ i, x i ∈ K) ∧ y*b = Rep j e x := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      intro b
      obtain ⟨x,hx⟩ := he b
      exact ⟨fun i => a*x i,fun i => K.mul_mem_right _ ha,by rw [hx,rep_smul]⟩
    | zero => exact fun _ => ⟨0,fun _ => K.zero_mem,by simp [Rep]⟩
    | add y z _ _ h1 h2 =>
      intro b
      obtain ⟨x,hx,he⟩ := h1 b
      obtain ⟨w,hw,hw'⟩ := h2 b
      exact ⟨fun i => x i+w i,fun i => K.add_mem (hx i) (hw i),by rw [add_mul,he,hw',rep_add]⟩
    | smul r y _ h =>
      intro b
      rw [smul_eq_mul,mul_assoc,mul_left_comm r]
      exact h (r*b)
  obtain ⟨x,hx⟩ := he z
  obtain ⟨y,hy,hyy⟩ := hp _ hz 1
  have ht := hi (fun i => a*x i-y i) (by
    rw [show Rep j e (fun i => a*x i - y i) = Rep j e (fun i => a*x i) - Rep j e y by
      simp only [Rep,map_sub,sub_mul,Finset.sum_sub_distrib],rep_smul,←hx,←hyy,mul_one,sub_self])
  rw [hx]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_right
  apply Ideal.mem_map_of_mem
  exact hr _ (Submodule.mem_sup.mpr ⟨_,hy i,_,ht i,by abel⟩)
end Baux

section BoxReg
universe v
variable {A : Type v} [CommRing A] {d : ℕ}

def StrongBox (y : Fin d → A) : Prop :=
  ∀ e : Fin d → ℕ, (∀ i, 0 < e i) → ∀ (i : Fin d) (z : A),
    y i*z ∈ away y e i → z ∈ away y e i

lemma StrongBox.pow {y : Fin d → A} (h : StrongBox y)
    (e : Fin d → ℕ) (he : ∀ i, 0 < e i) (i : Fin d) (k : ℕ) (z : A)
    (hz : y i^k*z ∈ away y e i) : z ∈ away y e i := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hz
    exact ih (h e he i _ hz)

lemma StrongBox.truncate {y : Fin d → A} (h : StrongBox y)
    (e : Fin d → ℕ) (he : ∀ i, 0 < e i) (i j : Fin d)
    (k L N : ℕ) (hn : k+L+e j ≤ N) (z : A)
    (hz : y i^k*z ∈ away y e i ⊔ Ideal.span {y j^N}) :
    z ∈ away y e i ⊔ Ideal.span {y i^L} := by
  by_cases eq : j=i
  · subst j
    obtain ⟨a,ha,b,hb,heq⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ N by omega)
    have hu : z-y i^n*r ∈ away y e i := h.pow e he i k _ (by
      rw [mul_sub,←mul_assoc,←pow_add,←heq,add_sub_cancel_right];exact ha)
    exact Submodule.mem_sup.mpr ⟨_,hu,_,Ideal.mem_span_singleton.mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : L ≤ n)) _),sub_add_cancel ..⟩
  · have hle : Ideal.span {y j^N} ≤ away y e i := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (show e j ≤ N by omega))
        (Ideal.subset_span ⟨j,eq,rfl⟩)
    rw [sup_eq_left.mpr hle] at hz
    exact Submodule.mem_sup_left (h.pow _ he _ k _ hz)

lemma StrongBox.family {y : Fin d → A} (h : StrongBox y)
    (j : Fin d) (V : ℕ → Type v) [∀ n, CommRing (V n)] [∀ n, Algebra A (V n)]
    (hb : ∀ n, ∃ N : ℕ, n ≤ N ∧
      Based (Ideal.span {y j^N}) ⊥ (algebraMap A (V n))) :
    RegFam (M:=V) (fun n => (1:Module.End A (V n))) y := by
  intro e he i k L hk hL
  refine ⟨0,k+L+e j,?_⟩
  intro n hn z hz
  obtain ⟨N,hN,hf⟩ := hb n
  simp only [timesM,Ideal.smul_top_eq_map,Submodule.restrictScalars_mem,pow_zero,Module.End.one_apply] at hz ⊢
  rw [Algebra.smul_def] at hz
  exact hf.mod_reg _ _ _ (h.truncate _ he i j k L N (hn.trans hN)) z hz
end BoxReg
section ParamBuild
open IsLocalRing
variable {A D : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing D] [IsLocalRing D] {d : ℕ}

lemma span_cons_one (a : A) (y : Fin d → A) :
    Ideal.span (Set.range (Fin.cons a y : Fin (d+1) → A)) =
      Ideal.span {a} ⊔ Ideal.span (Set.range y) := by
  rw [Fin.range_cons,←Set.singleton_union,Ideal.span_union]

lemma params_height {x : Fin d → A} (h : (Ideal.span (Set.range x)).radical = maximalIdeal A) :
    (maximalIdeal A).height ≤ d := by
  have hm : maximalIdeal A ∈ (Ideal.span (Set.range x)).minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal _).isPrime,Ideal.le_radical.trans h.le⟩,fun P hP _ => ?_⟩
    exact h.ge.trans ((Ideal.radical_mono hP.2).trans hP.1.radical.le)
  have he := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range x) hm
  refine he.trans (Nat.cast_le.mpr ?_)
  simpa [Set.ncard_univ] using Set.ncard_image_le (f:=x) (s:=Set.univ) (Set.finite_univ)

lemma map_params {x y : Fin d → A} (f : A →+* D)
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal A)
    (hy : (Ideal.span (Set.range y)).radical = maximalIdeal A)
    (hf : (Ideal.span (Set.range (f ∘ x))).radical = maximalIdeal D) :
    (Ideal.span (Set.range (f ∘ y))).radical = maximalIdeal D := by
  rw [Set.range_comp,←Ideal.map_span] at hf ⊢
  have h (I : Ideal A) : (I.map f).radical = (I.radical.map f).radical :=
    le_antisymm (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
      ((Ideal.radical_mono (Ideal.map_radical_le f)).trans (by rw [Ideal.radical_idem]))
  rwa [h,hy,←hx,←h]

lemma extend_params (n k : ℕ) (I : Ideal A) (hi : I ≤ maximalIdeal A)
    (hd : (maximalIdeal A).height ≤ ((k+n:ℕ):ℕ∞))
    (hh : ∀ P : Ideal A, P.IsPrime → P ≠ maximalIdeal A → I ≤ P → (k:ℕ∞) ≤ P.height) :
    ∃ y : Fin n → A, (I ⊔ Ideal.span (Set.range y)).radical = maximalIdeal A := by
  induction n generalizing I k with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    rw [Set.range_eq_empty,Ideal.span_empty,sup_bot_eq]
    apply le_antisymm ((Ideal.radical_mono hi).trans (maximalIdeal.isMaximal A).isPrime.radical.le)
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨hp,hP⟩
    by_contra hn
    have hne : P ≠ maximalIdeal A := fun e => hn e.ge
    have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge
      (le_maximalIdeal hP.ne_top) hn)
    rw [Nat.add_zero] at hd
    have hu := (add_le_add_left (hh P hP hne hp) 1).trans (hlt.trans hd)
    exact (show ¬ (k:ℕ∞)+1 ≤ k by exact_mod_cast Nat.not_succ_le_self k) hu
  | succ n ih =>
    let S := I.minimalPrimes \ {maximalIdeal A}
    have hs : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).sdiff
    have ha : ¬ ((maximalIdeal A : Ideal A) : Set A) ⊆ ⋃ P ∈ S, (P : Set A) := by
      rw [Ideal.subset_union_prime_finite (f:=fun P => P) hs ⊥ ⊥ (fun i hi _ _ => hi.1.1.1)]
      rintro ⟨P,hP,hle⟩
      exact hP.2 (show P = maximalIdeal A from le_antisymm (le_maximalIdeal hP.1.1.1.ne_top) hle)
    obtain ⟨a,ha,hav⟩ := Set.not_subset.mp ha
    have hstep (P : Ideal A) (hP : P.IsPrime) (hne : P ≠ maximalIdeal A)
        (hp : I ⊔ Ideal.span {a} ≤ P) : ((k+1:ℕ):ℕ∞) ≤ P.height := by
      obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hp)
      have ne : Q ≠ maximalIdeal A := fun e =>
        hne (le_antisymm (le_maximalIdeal hP.ne_top) (e ▸ hqp))
      have : Q.IsPrime := hQ.1.1
      have hlt : Q < P := lt_of_le_of_ne hqp (fun e => hav
        (Set.mem_biUnion (show Q ∈ S from ⟨hQ,ne⟩)
          (e.symm ▸ hp (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))))
      rw [Nat.cast_succ]
      exact (add_le_add_left (hh Q this ne hQ.1.2) _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    obtain ⟨y,hy⟩ := ih (k+1) _ (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr ha))
      (by rwa [show k+1+n=k+n.succ by omega]) hstep
    exact ⟨Fin.cons a y,by rw [span_cons_one,←sup_assoc];exact hy⟩
end ParamBuild

section Params12
open IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    {d : ℕ} {a h : A}

lemma one_params (hd : (maximalIdeal A).height ≤ ((d+1:ℕ):ℕ∞))
    (ha : a ∈ maximalIdeal A) (hne : a ≠ 0) :
    ∃ y : Fin d → A,
      (Ideal.span (Set.range (Fin.cons a y : Fin (d+1) → A))).radical = maximalIdeal A := by
  have h1 (P : Ideal A) (hp : P.IsPrime) (_ : P ≠ maximalIdeal A)
      (hi : Ideal.span {a} ≤ P) : ((1:ℕ):ℕ∞) ≤ P.height := by
    have hlt : (⊥:Ideal A) < P := lt_of_le_not_ge bot_le
      (fun he => hne (he (hi (Ideal.mem_span_singleton_self _))))
    rw [Nat.cast_one]
    exact le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  obtain ⟨y,hy⟩ := extend_params d 1 _ ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    (by rwa [Nat.add_comm]) h1
  exact ⟨y,by rw [span_cons_one];exact hy⟩

lemma two_params (hd : (maximalIdeal A).height ≤ ((d+2:ℕ):ℕ∞))
    (ha : a ∈ maximalIdeal A) (hne : a ≠ 0) (hp : (Ideal.span {a}).IsPrime)
    (hh : h ∈ maximalIdeal A) (hnd : ¬a ∣ h) :
    ∃ (y : Fin (d+2) → A) (i j : Fin (d+2)), i ≠ j ∧ y i=a ∧ y j=h ∧
      (Ideal.span (Set.range y)).radical = maximalIdeal A := by
  have h2 (P : Ideal A) (hP : P.IsPrime) (_ : P ≠ maximalIdeal A)
      (hi : Ideal.span {a} ⊔ Ideal.span {h} ≤ P) : ((2:ℕ):ℕ∞) ≤ P.height := by
    have hlt : (⊥:Ideal A) < Ideal.span {a} := lt_of_le_not_ge bot_le
      (fun he => hne (he (Ideal.mem_span_singleton_self _)))
    have hl : Ideal.span {a} < P := lt_of_le_not_ge (le_sup_left.trans hi)
      (fun he => hnd (Ideal.mem_span_singleton.mp
        (he (hi (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))))))
    have ho : (1:ℕ∞) ≤ (Ideal.span {a}).height :=
      le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    rw [show ((2:ℕ):ℕ∞)=1+1 by norm_num]
    exact (add_le_add_left ho 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hl)
  obtain ⟨z,hz⟩ := extend_params d 2 _ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    ((Ideal.span_singleton_le_iff_mem _).mpr hh)) (by rwa [Nat.add_comm]) h2
  refine ⟨Fin.cons a (Fin.cons h z),0,Fin.succ 0,by simp,by simp,by simp,?_⟩
  rw [span_cons_one,span_cons_one,←sup_assoc]
  exact hz
end Params12

section Samples
open IsLocalRing
universe v
variable {A D : Type v} [CommRing A] [CommRing D] [Algebra A D]

def FreeSamples (D : Type v) [CommRing D] [Algebra A D] (p h : A) : Prop :=
  ∀ n : ℕ, ∃ (V : Type v) (_ : CommRing V) (_ : Algebra A V) (N q : ℕ)
    (a b : V) (F : D →ₗ[A] V), n < N ∧ 4*(n+2) ≤ q ∧
    Based (Ideal.span {p^N}) ⊥ (algebraMap A V) ∧
    a^q = algebraMap A V p ∧ algebraMap A V p ∣ algebraMap A V h - b^q ∧ ScaledChar (a*b) F

theorem samples_lower [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsLocalRing D] [IsNoetherianRing D] {d : ℕ}
    (z : Fin (d+2) → A) (k : Fin (d+2)) (hz : Params z)
    (hd : Params (algebraMap A D ∘ z)) (hs : StrongBox z)
    (hp : z k ≠ 0) (hpr : (Ideal.span {z k}).IsPrime)
    {h : A} (hh : h ∈ maximalIdeal A) (hnd : ¬ z k ∣ h) (hF : FreeSamples D (z k) h)
    {x : Fin (d+2) → D} (hx : Params x) {t m : ℕ} (ht : 0 < t) (hf : HasFiltration x t m) :
    t^(d+2) ≤ m := by
  have hm : z k ∈ maximalIdeal A := by
    rw [←hz]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_range_self _))
  obtain ⟨y,i,j,ne,yi,yj,hy⟩ := two_params (params_height hz) hm hp hpr hh hnd
  have hdy := map_params (algebraMap A D) hz hy hd
  choose V cr alg N q a b F he using hF
  have hB (n : ℕ) := (he n).2.2.1
  have : ∀ n, Module.Finite A (V n) := fun n => (hB n).fin
  have : ∀ n, Nontrivial (V n) := by
    intro n
    apply (hB n).nontriv
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_of_mem _ hm _ (by have := (he n).1;omega)))
  have hr := hs.family k V (fun n => ⟨N n,(he n).1.le,hB n⟩)
  apply two_roots_lower (V:=V) hy hdy i j ne (hr.all hz hy) _ hx ht hf
  intro n
  rw [yi,yj]
  exact ⟨q n,a n,b n,F n,(he n).2.1,(he n).2.2.2.1,
    Ideal.mem_span_singleton.mpr (he n).2.2.2.2.1,(he n).2.2.2.2.2⟩
end Samples

section Eventual
open Filter
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {S : ℕ → Type*} [∀ n, CommRing (S n)] [∀ n, Algebra A (S n)]

structure ApproxHom (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (S : ℕ → Type*) [∀ n, CommRing (S n)] [∀ n, Algebra A (S n)] where
  f : ∀ n, B → S n
  add : ∀ x y, ∀ᶠ n in atTop, f n (x+y) = f n x + f n y
  mul : ∀ x y, ∀ᶠ n in atTop, f n (x*y) = f n x * f n y
  base : ∀ a : A, ∀ᶠ n in atTop, f n (algebraMap A B a) = algebraMap A (S n) a

variable (g : ApproxHom A B S)

lemma ApproxHom.zero : ∀ᶠ n in atTop, g.f n 0 = 0 := by simpa using g.base 0
lemma ApproxHom.one : ∀ᶠ n in atTop, g.f n 1 = 1 := by simpa using g.base 1
lemma ApproxHom.sub (x y : B) : ∀ᶠ n in atTop, g.f n (x-y) = g.f n x - g.f n y := by
  filter_upwards [g.add (x-y) y] with n hn
  rw [sub_add_cancel] at hn
  exact eq_sub_iff_add_eq.mpr hn.symm
lemma ApproxHom.smul (a : A) (x : B) :
    ∀ᶠ n in atTop, g.f n (a • x) = a • g.f n x := by
  filter_upwards [g.base a,g.mul (algebraMap A B a) x] with n h1 h2
  rw [Algebra.smul_def,Algebra.smul_def,h2,h1]
lemma ApproxHom.pow (x : B) (k : ℕ) : ∀ᶠ n in atTop, g.f n (x^k) = g.f n x ^ k := by
  induction k with
  | zero => simpa using g.one
  | succ k ih =>
    filter_upwards [ih,g.mul (x^k) x] with n hn he
    rw [pow_succ,pow_succ,he,hn]

lemma ApproxHom.linear {D : Type*} [AddCommGroup D] [Module A D] [IsNoetherianRing A]
    [Module.Finite A D] (F : D →ₗ[A] B) :
    ∃ G : ∀ n, D →ₗ[A] S n, ∀ x, ∀ᶠ n in atTop, G n x = g.f n (F x) := by
  obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' A D
  let L (n : ℕ) : (Fin k → A) →ₗ[A] S n :=
    (Pi.basisFun A (Fin k)).constr A fun i => g.f n (F (f (Pi.basisFun A (Fin k) i)))
  have hL (x) : ∀ᶠ n in atTop, L n x = g.f n (F (f x)) := by
    have h : x ∈ Submodule.span A (Set.range (Pi.basisFun A (Fin k))) := by
      rw [Module.Basis.span_eq]
      exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      simp [L]
    | zero => simpa using g.zero.mono (fun _ h => h.symm)
    | add x y _ _ hx hy =>
      filter_upwards [hx,hy,g.add (F (f x)) (F (f y))] with n h1 h2 h3
      rw [map_add,map_add,map_add,h1,h2,h3]
    | smul a x _ hx =>
      filter_upwards [g.smul a (F (f x)),hx] with n hn hh
      rw [map_smul,map_smul,map_smul,hh,hn]
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian (LinearMap.ker f)
  have hlk : ∀ᶠ n in atTop, LinearMap.ker f ≤ LinearMap.ker (L n) := by
    have hT' : ∀ᶠ n in atTop, ∀ x ∈ T, L n x = g.f n (F (f x)) :=
      (eventually_all_finset T).mpr fun x _ => hL x
    filter_upwards [hT',g.zero] with n hn hz
    rw [←hT]
    apply Submodule.span_le.mpr
    intro x hx
    have hfx : f x = 0 := LinearMap.mem_ker.mp (hT ▸ Submodule.subset_span hx)
    change L n x = 0
    rw [hn x hx,hfx,map_zero,hz]
  classical
  have factor (n : ℕ) (e : LinearMap.ker f ≤ LinearMap.ker (L n)) :
      ∃ l : D →ₗ[A] S n, ∀ x, l (f x) = L n x := by
    let u := f.quotKerEquivOfSurjective hf
    refine ⟨((LinearMap.ker f).liftQ (L n) e).comp u.symm.toLinearMap,fun x => ?_⟩
    change (LinearMap.ker f).liftQ (L n) e (u.symm (u (Submodule.Quotient.mk x))) = _
    rw [u.symm_apply_apply];rfl
  let G (n : ℕ) := if e : LinearMap.ker f ≤ LinearMap.ker (L n) then (factor n e).choose else 0
  refine ⟨G,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hf y
  filter_upwards [hlk,hL x] with n hn hh
  exact (by simp only [G,dif_pos hn];exact ((factor n hn).choose_spec x).trans hh)
end Eventual

section SpecialSample
open Filter
universe v
variable {A B D : Type v} [CommRing A] [CommRing B] [CommRing D] [Algebra A D] [Algebra A B]
    {S : ℕ → Type v} [∀ n, CommRing (S n)] [∀ n, Algebra A (S n)]

def HasSample (D : Type v) [CommRing D] [Algebra A D] (p h : A) (q : ℕ)
    (B : Type v) [CommRing B] [Algebra A B] : Prop :=
  ∃ (a b : B) (F : D →ₗ[A] B), a^q=algebraMap A B p ∧
    algebraMap A B p ∣ algebraMap A B h - b^q ∧ ScaledChar (a*b) F

lemma verify_mult {T : Finset D} (ht : Submodule.span A (T : Set D) = ⊤)
    (G : D →ₗ[A] B) (a : B) (h : ∀ x ∈ T, ∀ y ∈ T, G x*G y = a*G (x*y)) :
    ∀ x y, G x*G y = a*G (x*y) := by
  have ext (x : D) (hh : ∀ y ∈ T, G x*G y = a*G (x*y)) (y : D) :
      G x*G y = a*G (x*y) := by
    have hy : y ∈ Submodule.span A (T : Set D) := ht.symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact hh y hy
    | zero => simp
    | add y z _ _ hy hz => rw [map_add,mul_add,hy,hz,mul_add,map_add,mul_add]
    | smul r y _ hy => rw [map_smul,mul_smul_comm,hy,mul_smul_comm r x,map_smul,mul_smul_comm]
  intro x y
  rw [mul_comm (G x),mul_comm x]
  apply ext
  intro z hz
  rw [mul_comm (G y),mul_comm y]
  exact ext z (h z hz) y

lemma ApproxHom.sample [Module.Finite A D] [IsNoetherianRing A] (g : ApproxHom A B S)
    {p h : A} {q : ℕ} (hs : HasSample D p h q B) :
    ∀ᶠ n in atTop, HasSample D p h q (S n) := by
  obtain ⟨a,b,F,ha,⟨c,hc⟩,h1,h2⟩ := hs
  obtain ⟨G,hG⟩ := g.linear F
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R:=A) (M:=D)
  have hm : ∀ᶠ n in atTop, ∀ x y, G n x*G n y = (g.f n a * g.f n b)*G n (x*y) := by
    refine Eventually.mono ?_ (fun n => verify_mult hT (G n) (g.f n a*g.f n b))
    apply (eventually_all_finset T).mpr
    intro x _
    apply (eventually_all_finset T).mpr
    intro y _
    filter_upwards [hG x,hG y,hG (x*y),g.mul (F x) (F y),g.mul a b,g.mul (a*b) (F (x*y))]
      with n hx hy hxy hm1 hm2 hm3
    rw [hx,hy,hxy,←hm1,h2,hm3,hm2]
  filter_upwards [hm,hG 1,g.mul a b,g.pow a q,g.pow b q,g.base p,g.base h,
    g.sub (algebraMap A B h) (b^q),g.mul (algebraMap A B p) c] with n hn hg hab hpa hpb hp hh hs ht
  refine ⟨g.f n a,g.f n b,G n,by rw [←hpa,ha,hp],⟨g.f n c,?_⟩,by rw [hg,h1,hab],hn⟩
  rw [←hh,←hpb,←hs,hc,ht,hp]
end SpecialSample
section QuotApprox
open Filter
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {S : ℕ → Type*} [∀ n, CommRing (S n)] [∀ n, Algebra A (S n)]

abbrev PQuot (p k : ℕ) (B : Type*) [CommRing B] := B ⧸ Ideal.span {(p:B)^k}
abbrev qmk (p k : ℕ) (B : Type*) [CommRing B] := Ideal.Quotient.mk (Ideal.span {(p:B)^k})

lemma ApproxHom.modulo (g : ApproxHom A B S) (p k : ℕ) :
    Nonempty (ApproxHom A (PQuot p k B) (fun n => PQuot p k (S n))) := by
  choose r hr using (Ideal.Quotient.mk_surjective (I:=Ideal.span {(p:B)^k}))
  have hc (x y : B) (he : qmk p k B x = qmk p k B y) :
      ∀ᶠ n in atTop, qmk p k (S n) (g.f n x) = qmk p k (S n) (g.f n y) := by
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    have hp : ∀ᶠ n in atTop, g.f n (p:B) = (p:S n) := by simpa using g.base p
    filter_upwards [g.sub x y,g.mul ((p:B)^k) b,g.pow (p:B) k,hp] with n hs hm hw hn
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,←hs,hb,hm,hw,hn]
    exact dvd_mul_right _ _
  refine ⟨⟨fun n x => qmk p k (S n) (g.f n (r x)),?_,?_,?_⟩⟩
  · intro x y
    filter_upwards [hc (r (x+y)) (r x+r y) (by simp [qmk,hr]),g.add (r x) (r y)] with n he hg
    rw [he,hg,map_add]
  · intro x y
    filter_upwards [hc (r (x*y)) (r x*r y) (by simp [qmk,hr]),g.mul (r x) (r y)] with n he hg
    rw [he,hg,map_mul]
  · intro a
    filter_upwards [hc (r (algebraMap A (PQuot p k B) a)) (algebraMap A B a)
      (by rw [show qmk p k B (r _) = _ from hr _];rfl),g.base a] with n he hg
    rw [he,hg]; rfl
end QuotApprox

section LimitApprox
open Filter
universe v
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    {R : ℕ → Type v} [∀ n, CommRing (R n)] [∀ n, Algebra A (R n)]
    {f : ∀ i j, i ≤ j → R i →ₐ[A] R j} {u : ∀ i, R i →ₐ[A] B}

lemma approximate_limit
    (h : LinLimit (A:=A) (B:=B) (R:=R) (fun i j h => (f i j h).toLinearMap)
        (fun i => (u i).toLinearMap)) : Nonempty (ApproxHom A B R) := by
  classical
  choose m r hr using h.onto
  let g (n : ℕ) (x : B) := if e : m x ≤ n then f _ _ e (r x) else 0
  have step (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) (x) :
      f b c h2 (f a b h1 x) = f a c (h1.trans h2) x := h.directed.map_map _ _ x
  have he (i : ℕ) (x : R i) :
      ∀ᶠ n in atTop, ∀ e : i ≤ n, g n (u i x) = f i n e x := by
    let k := m (u i x)
    let l := max i k
    obtain ⟨j,hj,hh⟩ := h.kill l
      (f k l (le_max_right ..) (r (u i x)) - f i l (le_max_left ..) x) (by
        rw [map_sub]
        exact sub_eq_zero.mpr (((h.comp _ _ _ _).trans (hr (u i x))).trans (h.comp _ _ _ _).symm))
    change f l j hj _ = 0 at hh
    rw [map_sub,sub_eq_zero] at hh
    filter_upwards [eventually_ge_atTop j] with n hn
    intro e
    have h' := congrArg (f j n hn) hh
    rw [step,step,step,step] at h'
    exact (dif_pos (show m (u i x) ≤ n from (le_max_right i k).trans (hj.trans hn))).trans h'
  have pair (x y : B) : ∃ i a b, x = u i a ∧ y = u i b := by
    obtain ⟨j,a,hj⟩ := h.onto x
    obtain ⟨k,b,hk⟩ := h.onto y
    exact ⟨max j k,_,_,((h.comp j _ (le_max_left _ _) a).trans hj).symm,
      ((h.comp k _ (le_max_right _ _) b).trans hk).symm⟩
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := pair x y
    filter_upwards [eventually_ge_atTop i,he i a,he i b,he i (a+b)] with n hn ha hb hc
    rw [←map_add,hc hn,ha hn,hb hn,map_add]
  · intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := pair x y
    filter_upwards [eventually_ge_atTop i,he i a,he i b,he i (a*b)] with n hn ha hb hc
    rw [←map_mul,hc hn,ha hn,hb hn,map_mul]
  · intro a
    filter_upwards [he 0 (algebraMap A (R 0) a)] with n hn
    simpa using hn (Nat.zero_le n)
end LimitApprox

section SeqDesc
open Filter
universe v
variable {A B D W : Type v} [CommRing A] [CommRing B] [CommRing D] [CommRing W]
    [Algebra A B] [Algebra A D] [Algebra A W] [Algebra B W] [IsScalarTower A B W]
    {p k q : ℕ} {h : A}

lemma based_mk (J : Ideal W) : Based J ⊥ (iq J) := by
  refine Based.surj (ModMap.base ?_) ?_ ?_
  · intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x,rfl⟩
  · intro x hx
    simpa only [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_bot,iq] using hx

lemma SeqFree.sample [IsNoetherianRing A] [Module.Finite A D] (hu : SeqFree p (algebraMap B W))
    (hs : HasSample D (p:A) h q (PQuot p k W)) :
    ∃ (T : Type v) (_ : CommRing T) (_ : Algebra A T) (_ : Algebra B T)
      (_ : IsScalarTower A B T),
      Based (Ideal.span {(p:B)^k}) ⊥ (algebraMap B T) ∧ HasSample D (p:A) h q T := by
  obtain ⟨R,_,_,f,u,hl,hb⟩ := hu.lin
  letI : ∀ n, Algebra A (R n) := fun n =>
    ((algebraMap B (R n)).comp (algebraMap A B)).toAlgebra
  have : ∀ n, IsScalarTower A B (R n) := fun _ => IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨g⟩ := approximate_limit (f:=f) (u:=u) hl
  have he (a : A) : ∀ᶠ n in atTop, g.f n (algebraMap A W a) = algebraMap A (R n) a := by
    rw [IsScalarTower.algebraMap_apply A B W]
    exact g.base _
  let g' : ApproxHom A W R := ⟨g.f,g.add,g.mul,he⟩
  obtain ⟨j⟩ := g'.modulo p k
  obtain ⟨n,hn⟩ := (j.sample hs).exists
  refine ⟨PQuot p k (R n),inferInstance,inferInstance,inferInstance,inferInstance,?_,hn⟩
  exact (based_mk _).comp ((hb n).2 k)
end SeqDesc

section SubSample
universe v
variable {A B D : Type v} [CommRing A] [CommRing B] [CommRing D] [Algebra A D] [Algebra A B]
  {p h : A} {q : ℕ}
lemma HasSample.finite [Module.Finite A D] (hs : HasSample D p h q B) :
    ∃ s : Set B, s.Finite ∧ ∀ V : Subalgebra A B, s ⊆ V → HasSample D p h q V := by
  obtain ⟨a,b,F,ha,⟨c,hc⟩,h1,h2⟩ := hs
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R:=A) (M:=D)
  refine ⟨insert a (insert b (insert c (F '' ↑T))),
    (((T.finite_toSet.image _).insert c).insert b).insert a,?_⟩
  intro V hV
  have hm (x : D) : F x ∈ V := by
    have hx : x ∈ Submodule.span A (T : Set D) := hT.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact hV (Or.inr (Or.inr (Or.inr ⟨x,hx,rfl⟩)))
    | zero => rw [map_zero];exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add];exact V.add_mem hx hy
    | smul r x _ hx => rw [map_smul];exact V.smul_mem hx r
  let G := F.codRestrict V.toSubmodule hm
  refine ⟨⟨a,hV (Or.inl rfl)⟩,⟨b,hV (Or.inr (Or.inl rfl))⟩,G,?_,
    ⟨⟨c,hV (Or.inr (Or.inr (Or.inl rfl)))⟩,?_⟩,?_,?_⟩
  · apply Subtype.ext
    simpa using ha
  · apply Subtype.ext
    simpa using hc
  · exact Subtype.ext h1
  · exact fun x y => Subtype.ext (h2 x y)
end SubSample

section RepAlg
universe v
variable {A R T : Type v} [CommRing A] [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
    {ι : Type} [Fintype ι]

lemma rep_algebra (f : R →+* T)
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A T a)
    (e : ι → T) (h1 : ∃ x, (1:T) = Rep f e x)
    (hm : ∀ i j, ∃ x, e i*e j = Rep f e x) :
    ∃ V : Subalgebra A T, ∀ y, y ∈ V ↔ ∃ x, y = Rep f e x := by
  let S : AddSubmonoid T := {
    carrier := {y | ∃ x, y = Rep f e x}
    zero_mem' := ⟨0,by simp [Rep]⟩
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨fun i => x i+y i,(rep_add e x y).symm⟩ }
  have mul (r : R) (y : T) (hy : y ∈ S) : f r*y ∈ S := by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨fun i => r*x i,(rep_smul e x r).symm⟩
  have hmul {x y} (hx : x ∈ S) (hy : y ∈ S) : x*y ∈ S := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [Rep,Finset.sum_mul]
    apply S.sum_mem
    intro i _
    rw [mul_assoc]
    apply mul
    rw [Rep,Finset.mul_sum]
    apply S.sum_mem
    intro j _
    rw [mul_left_comm]
    exact mul _ _ (hm i j)
  let V : Subalgebra A T := {
    S with
    one_mem' := h1
    mul_mem' := hmul
    algebraMap_mem' := fun a => by change algebraMap A T a ∈ S;simpa only [hf,mul_one] using mul (algebraMap A R a) 1 h1 }
  exact ⟨V,fun _ => Iff.rfl⟩

lemma rep_alg_based (f : R →+* T) (hf : ∀ a, f (algebraMap A R a) = algebraMap A T a)
    [Nonempty ι] (e : ι → T) (V : Subalgebra A T)
    (hv : ∀ y, y ∈ V ↔ ∃ x, y = Rep f e x)
    (I : Ideal R) (hi : ∀ a ∈ I, f a = 0) (h : ∀ x, Rep f e x = 0 → ∀ i, x i ∈ I) :
    ∃ g : R →+* V, (∀ a, g (algebraMap A R a) = algebraMap A V a) ∧ Based I ⊥ g := by
  classical
  have he (i : ι) : e i ∈ V := (hv _).mpr ⟨fun j => if j=i then 1 else 0,by simp [Rep,ite_mul]⟩
  have hfv (r : R) : f r ∈ V := by
    obtain ⟨x,hx⟩ := (hv 1).mp V.one_mem
    exact (hv _).mpr ⟨fun i => r*x i,by rw [rep_smul,←hx,mul_one]⟩
  let g : R →+* V := f.codRestrict V.toSubring hfv
  let d (i : ι) : V := ⟨e i,he i⟩
  have hr (x) : V.val (Rep g d x) = Rep f e x := by simp only [Rep,map_sum,map_mul];rfl
  refine ⟨g,fun a => Subtype.ext (hf a),ModMap.base ?_,ι,inferInstance,inferInstance,d,?_,?_⟩
  · intro a ha
    exact Subtype.ext (hi a ha)
  · intro y
    obtain ⟨x,hx⟩ := (hv _).mp y.property
    exact ⟨x,congrArg _ (Subtype.ext (hx.trans (hr x).symm))⟩
  · intro x hx
    simp only [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_bot] at hx
    exact h x (by rw [←hr,hx,map_zero])
end RepAlg

section LocallyFree
universe v
variable {A B T : Type v} [CommRing A] [CommRing B] [CommRing T]
  [Algebra A B] [Algebra A T] [Algebra B T] [IsScalarTower A B T] {p k : ℕ}

def FinitePieces (A B : Type v) [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Set B), s.Finite →
    ∃ (R : Type v) (_ : CommRing R) (_ : Algebra A R) (f : R →ₐ[A] B),
      s ⊆ Set.range f ∧ Based (Ideal.span {(p:A)^k}) (Ideal.span {(p:R)^k}) (algebraMap A R) ∧
      ∀ a : R, (p:B)^k ∣ f a → (p:R)^k ∣ a

lemma FinitePieces.subalgebra (hf : FinitePieces A B p)
    (hb : Based (Ideal.span {(p:B)^k}) ⊥ (algebraMap B T))
    (s : Set T) (hs : s.Finite) :
    ∃ V : Subalgebra A T, s ⊆ V ∧ Based (Ideal.span {(p:A)^k}) ⊥ (algebraMap A V) := by
  classical
  obtain ⟨ι,_,_,e,he,hi⟩ := hb.full
  choose c hc using he
  let U := insert 1 (s ∪ Set.range (fun i : ι × ι => e i.1*e i.2))
  have hu : U.Finite := (hs.union (Set.finite_range _)).insert _
  let S := Set.image2 c U (Set.univ : Set ι)
  obtain ⟨R,_,_,f,hf',hr,hd⟩ := hf k S (hu.image2 c Set.finite_univ)
  let g := (algebraMap B T).comp f.toRingHom
  have eq (x : ι → R) :
      Rep g e x = Rep (algebraMap B T) e (fun i => f (x i)) := rfl
  have hrep (a) (ha : a ∈ U) : ∃ x, a = Rep g e x := by
    have hh (i) : ∃ r, f r = c a i := hf' (Set.mem_image2_of_mem ha (Set.mem_univ i))
    choose x hx using hh
    exact ⟨x,by simp only [eq,hx];exact hc _⟩
  have hc' (a) : g (algebraMap A R a) = algebraMap A T a := by
    change algebraMap B T (f _) = _
    rw [f.commutes,← IsScalarTower.algebraMap_apply]
  obtain ⟨V,hV⟩ := rep_algebra g hc' e (hrep 1 (Or.inl rfl))
    (fun i j => hrep _ (Or.inr (Or.inr ⟨(i,j),rfl⟩)))
  have hker (a) (ha : a ∈ Ideal.span {(p:R)^k}) : g a = 0 := by
    have hh := map_dvd f (Ideal.mem_span_singleton.mp ha)
    rw [map_pow,map_natCast] at hh
    have hh' := hb.kill (f a) (Ideal.mem_span_singleton.mpr hh)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh'
  have hzero (x) (hx : Rep g e x = 0) (i) : x i ∈ Ideal.span {(p:R)^k} := by
    rw [eq] at hx
    exact Ideal.mem_span_singleton.mpr (hd _ (Ideal.mem_span_singleton.mp (hi _ hx i)))
  obtain ⟨l,hl,hl'⟩ := rep_alg_based g hc' e V hV _ hker hzero
  refine ⟨V,fun a ha => (hV a).mpr (hrep _ (Or.inr (Or.inl ha))),?_⟩
  have heq : l ∘ algebraMap A R = ⇑(algebraMap A V) := funext hl
  rw [←heq]
  exact hl'.comp hr
end LocallyFree

section DescSamples
universe v
variable {A B D W : Type v} [CommRing A] [CommRing B] [CommRing D] [CommRing W]
    [Algebra A B] [Algebra A D] [Algebra A W] [Algebra B W] [IsScalarTower A B W]
    [IsNoetherianRing A] [Module.Finite A D] {p k q : ℕ} {h : A}

theorem FinitePieces.descend (hb : FinitePieces A B p) (hu : SeqFree p (algebraMap B W))
    (hs : HasSample D (p:A) h q (PQuot p k W)) :
    ∃ (V : Type v) (_ : CommRing V) (_ : Algebra A V),
      Based (Ideal.span {(p:A)^k}) ⊥ (algebraMap A V) ∧ HasSample D (p:A) h q V := by
  obtain ⟨T,_,_,_,_,hT,ht⟩ := hu.sample hs
  obtain ⟨s,hs,hf⟩ := ht.finite
  obtain ⟨V,hV,he⟩ := hb.subalgebra hT s hs
  exact ⟨V,inferInstance,inferInstance,he,hf V hV⟩
end DescSamples

section Unscale
universe v
variable {A D W : Type v} [CommRing A] [CommRing D] [CommRing W]
    [Algebra A D] [Algebra A W] {p k n : ℕ} {h : W}

lemma remove_pk (hc : ∀ x y : W, (p:W)*x=p*y → x=y) (k n : ℕ) {z : W}
    (hz : (p:W)^(n+k) ∣ (p:W)^k*z) : (p:W)^n ∣ z := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    obtain ⟨y,hy⟩ := hz
    rw [pow_succ',mul_assoc,←add_assoc,pow_succ',mul_assoc] at hy
    exact ih ⟨_,hc _ _ hy⟩

lemma ScaledChar.divide (hc : ∀ x y : W, (p:W)*x=p*y → x=y)
    (hh : ∀ y, (p:W) ∣ h*y → (p:W) ∣ y)
    {G : D →ₗ[A] W} (hg : ScaledChar ((p:W)^k*h) G) (u : W)
    (hd : ∀ x : D, ∃ y, (p:W)^(n+k+k) ∣ u*G x - (p:W)^k*h*y) :
    ∃ F : D →ₗ[A] PQuot p n W, ScaledChar (qmk p n W u) F := by
  let g := (p:W)^k*h
  let c := qmk p (n+k+k) W
  let b := qmk p n W
  have r1 (m : ℕ) (z : W) (hz : (p:W)^(m+k) ∣ g*z) : (p:W)^m ∣ z := by
    dsimp only [g] at hz
    rw [mul_assoc] at hz
    exact remove_factor hh hc _ _ (remove_pk hc k _ hz)
  have cancel (x y : W) (he : c g*c x = c g*c y) : b x = b y := by
    rw [←map_mul,←map_mul,Ideal.Quotient.eq,Ideal.mem_span_singleton,←mul_sub] at he
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (Nat.le_add_right n k)).trans (r1 _ _ he)
  choose f hf using hd
  have he (x) : c g*c (f x) = c u*c (G x) := by
    rw [←map_mul,←map_mul,eq_comm,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    exact hf _
  let F : D →ₗ[A] PQuot p n W := {
    toFun x := b (f x)
    map_add' x y := by
      rw [←map_add]
      apply cancel
      rw [he,map_add,map_add c,map_add c,mul_add (c g),he,he,mul_add]
    map_smul' r x := by
      change b (f (r • x)) = r • b (f x)
      rw [Algebra.smul_def r (b _)]
      change _ = b (algebraMap A W r) * b (f x)
      rw [←map_mul]
      apply cancel
      rw [he,map_smul,Algebra.smul_def,map_mul c (algebraMap A W r),map_mul c (algebraMap A W r),mul_left_comm (c g),he,mul_left_comm (c u)] }
  refine ⟨F,?_,?_⟩
  · exact cancel _ _ (by rw [he,hg.1,mul_comm])
  · intro x y
    change b (f x) * b (f y) = b u * b (f (x*y))
    rw [←map_mul,←map_mul,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    apply r1
    apply r1
    rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
    change c _ = 0
    have ex := hg.2 x y
    change G x*G y = g*G (x*y) at ex
    have em : c (G x) * c (G y) = c g * c (G (x*y)) := by rw [←map_mul,ex,map_mul]
    simp only [map_mul,map_sub]
    linear_combination c g*c (f y) * he x + c u*c (G x) * he y + (c u)^2 * em -
      c g*c u * he (x*y)
end Unscale
section Fractions
universe v
variable {B W L : Type v} [CommRing B] [CommRing W] [CommRing L]
  [Algebra B W] [Algebra W L] {p : ℕ} {π : B}

structure SmallRoots (p : ℕ) (π : B) where
  v : ℕ → B
  root : ∀ r, (v r)^(p^(r+2)) = (p:B)
  near : ∀ r, (v r)^2 ∣ π

variable (τ : SmallRoots p π) (h : B) (g : W)

abbrev SmallRoots.vp (r : ℕ) := (τ.v r)^p
lemma SmallRoots.vp_spec (r) : (τ.vp r)^(p^(r+1))=(p:B) := by
  rw [SmallRoots.vp,←pow_mul,←pow_succ',τ.root]

def ClearsBy (s : ℕ) (a : W) : Prop :=
  ∀ r n : ℕ, ∃ c : B, (p:B) ∣ h^s - c^(p^(r+1)) ∧
    ∃ y, (p:W)^n ∣ algebraMap B W (τ.vp r*c)*a - g*y

def FracGood (x : L) : Prop :=
  ∃ (d : ℕ) (a : W) (s : ℕ), x*(algebraMap W L g)^d = algebraMap W L a ∧ ClearsBy τ h (g^d) s a

variable {τ h g} {s t : ℕ} {a b : W}

lemma mul_residue {r s t : ℕ} {x y : B}
    (hx : (p:B) ∣ h^s - x^r) (hy : (p:B) ∣ h^t - y^r) :
    (p:B) ∣ h^(s+t) - (x*y)^r := by
  rw [pow_add,mul_pow]
  convert dvd_add (dvd_mul_of_dvd_left hx (h^t)) (dvd_mul_of_dvd_right hy (x^r)) using 1
  ring

lemma ClearsBy.mul (ha : ClearsBy τ h g s a) (b : W) :
    ClearsBy τ h g s (a*b) := by
  intro r n
  obtain ⟨c,hc,y,hy⟩ := ha r n
  exact ⟨c,hc,y*b,by rw [←mul_assoc,←mul_assoc g,←sub_mul];exact dvd_mul_of_dvd_left hy _⟩

lemma ClearsBy.scale (ha : ClearsBy τ h g s a) (b : W) :
    ClearsBy τ h (g*b) s (a*b) := by
  intro r n
  obtain ⟨c,hc,y,hy⟩ := ha r n
  refine ⟨c,hc,y,?_⟩
  rw [←mul_assoc,mul_right_comm g,←sub_mul]
  exact dvd_mul_of_dvd_left hy _

lemma ClearsBy.add (ha : ClearsBy τ h g s a) (hb : ClearsBy τ h g t b) :
    ClearsBy τ h g (s+t) (a+b) := by
  intro r n
  obtain ⟨c,hc,y,hy⟩ := ha r n
  obtain ⟨d,hd,z,hz⟩ := hb r n
  let f := algebraMap B W
  refine ⟨c*d,mul_residue hc hd,y*f d+z*f c,?_⟩
  convert dvd_add (dvd_mul_of_dvd_left hy (f d)) (dvd_mul_of_dvd_left hz (f c)) using 1
  simp only [f,map_mul]
  ring

lemma FracGood.zero (τ : SmallRoots p π) (h : B) (g : W) : FracGood τ h g (0:L) := by
  refine ⟨0,0,0,by simp,fun r n => ⟨1,by simp,0,by simp⟩⟩

lemma FracGood.mul_base {x : L} (hx : FracGood τ h g x) (b : W) :
    FracGood τ h g (x*algebraMap W L b) := by
  obtain ⟨d,a,s,he,ha⟩ := hx
  exact ⟨d,a*b,s,by rw [mul_right_comm,he,map_mul],ha.mul b⟩

lemma FracGood.add {x y : L} (hx : FracGood τ h g x) (hy : FracGood τ h g y) :
    FracGood τ h g (x+y) := by
  obtain ⟨d,a,s,he,ha⟩ := hx
  obtain ⟨l,b,t,hf,hb⟩ := hy
  refine ⟨d+l,a*g^l+b*g^d,s+t,?_,?_⟩
  · rw [add_mul,pow_add,←mul_assoc,he,mul_comm ((algebraMap W L g)^d),
      ←mul_assoc y,hf,map_add,map_mul,map_mul,map_pow,map_pow]
  · rw [pow_add]
    apply (ha.scale (g^l)).add
    rw [mul_comm (g^d)]
    exact hb.scale _

lemma FracGood.sum {ι : Type*} (S : Finset ι) (x : ι → L)
    (hx : ∀ i ∈ S, FracGood τ h g (x i)) : FracGood τ h g (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact FracGood.zero ..
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (by simp)).add (ih (fun j hj => hx j (by simp [hj])))
end Fractions
section Reps
universe v
variable {B W L : Type v} [CommRing B] [CommRing W] [CommRing L]
    [Algebra B W] [Algebra W L] {p k : ℕ} {π h : B} {τ : SmallRoots p π}

lemma cancel_denom (hc : ∀ x y : W, (p:W)*x=p*y → x=y) {h : W}
    (hh : ∀ y, (p:W) ∣ h*y → (p:W) ∣ y)
    (k m n : ℕ) (x : W) (hx : (p:W)^(n+k*m) ∣ ((p:W)^k*h)^m*x) : (p:W)^n ∣ x := by
  rw [mul_pow,←pow_mul,mul_assoc] at hx
  have hz := remove_pk hc _ _ hx
  clear hx
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ',mul_assoc] at hz
    exact ih (remove_factor hh hc _ _ hz)

lemma FracGood.clear {g : W} [IsLocalization.Away g L]
    (hc : ∀ x y : W, (p:W)*x=p*y → x=y)
    (hh : ∀ y, (p:W) ∣ algebraMap B W h*y → (p:W) ∣ y)
    (hg : g = (p:W)^k*algebraMap B W h)
    {x : L} (hx : FracGood τ h g x) {a : W} (ha : x*algebraMap W L g = algebraMap W L a) :
    ∃ s, ClearsBy τ h g s a := by
  obtain ⟨d,b,s,he,hb⟩ := hx
  have eq : algebraMap W L (a*g^d) = algebraMap W L (b*g) := by
    rw [map_mul,map_mul,←ha,←he,map_pow,mul_right_comm]
  obtain ⟨r,hr⟩ := IsLocalization.Away.exists_of_eq g eq
  refine ⟨s,?_⟩
  intro j n
  obtain ⟨c,hc',y,hy⟩ := hb j (n+k*(r+d))
  refine ⟨c,hc',y,cancel_denom hc hh k (r+d) n _ ?_⟩
  rw [←hg]
  have hp : g^(r+d)*a = g^r*(b*g) := by rw [←hr,pow_add];ring
  rw [mul_sub,mul_left_comm (g^(r+d)),hp]
  convert dvd_mul_of_dvd_right hy (g^r*g) using 1
  rw [pow_add]
  ring

lemma idemp_repr {g : W} [IsLocalization.Away g L] {e : L} (he : e*e=e) :
    ∃ (d : ℕ) (a : W), e*(algebraMap W L g)^d = algebraMap W L a ∧ a*a=g^d*a := by
  obtain ⟨d,a,ha⟩ := IsLocalization.Away.surj g e
  have eq : algebraMap W L (a*a) = algebraMap W L (g^d*a) := by
    rw [map_mul,map_mul,map_pow,←ha]
    linear_combination ((algebraMap W L g)^d)^2 * he
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq g eq
  refine ⟨d+n,g^n*a,?_,?_⟩
  · rw [pow_add,←mul_assoc,ha,map_mul,map_pow,mul_comm]
  · rw [pow_add]
    linear_combination g^n * hn
end Reps

section FracIdem
universe v
variable {B W L : Type v} [CommRing B] [CommRing W] [CommRing L]
    [Algebra B W] [Algebra W L] {p k : ℕ} {π h : B}

lemma scalar_regular_power {a : W} (hh : ∀ y, (p:W) ∣ a*y → (p:W) ∣ y)
    (d : ℕ) (y : W) (hy : (p:W) ∣ a^d*y) : (p:W) ∣ y := by
  induction d with
  | zero => simpa using hy
  | succ d ih =>
    rw [pow_succ',mul_assoc] at hy
    exact ih (hh _ hy)

lemma pcancel_iter (hc : ∀ x y : W, (p:W)*x=p*y → x=y)
    (n : ℕ) (x y : W) (h : (p:W)^n*x=(p:W)^n*y) : x=y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc] at h
    exact ih (hc _ _ h)

lemma clears_idem (H : FrobFrame p π (RingHom.id B))
    (F : FrobFrame p (algebraMap B W π) (RingHom.id W))
    (τ : SmallRoots p π)
    (hh : ∀ y, (p:W) ∣ algebraMap B W h*y → (p:W) ∣ y)
    (k d : ℕ) {a : W} (ha : a*a=(p:W)^k*algebraMap B W (h^d)*a) :
    ClearsBy τ h ((p:W)^k*algebraMap B W (h^d)) d a := by
  intro r n
  let u := algebraMap B W (τ.vp r)
  have hu : u^(p^(r+1))=(p:W) := by dsimp only [u];rw [←map_pow,τ.vp_spec,map_natCast]
  obtain ⟨x,hx⟩ := small_vertical F.prime F.root F.pcancel F.inj ha hu
  let e := algebraMap B W ((τ.v r)^p * h^d)
  have hi : x*x = e*x := by
    apply pcancel_iter F.pcancel (k+k)
    rw [pow_add,mul_mul_mul_comm _ _ x x,mul_mul_mul_comm _ _ e x,←hx]
    rw [show e = u*algebraMap B W (h^d) from map_mul _ _ _]
    linear_combination u^2 * ha
  have hz : x*(e-x) = 0 := by rw [mul_sub,hi,mul_comm x,sub_self]
  obtain ⟨c,hc,y,hy⟩ := clear_by_scalar H F (τ.near r) (τ.root r)
    (pow_pos H.prime.pos _) hz (show x+(e-x) = algebraMap B W ((τ.v r)^p*h^d) from
      add_sub_cancel ..) (by rw [map_pow];exact scalar_regular_power hh d) (τ.vp_spec r) n
  refine ⟨c,hc,y,?_⟩
  rw [map_mul,mul_right_comm _ _ a,hx,mul_assoc,mul_assoc,←mul_sub]
  exact dvd_mul_of_dvd_right hy _

theorem idempotent_good (H : FrobFrame p π (RingHom.id B))
    (F : FrobFrame p (algebraMap B W π) (RingHom.id W))
    (τ : SmallRoots p π)
    (hh : ∀ y, (p:W) ∣ algebraMap B W h*y → (p:W) ∣ y)
    {g : W} [IsLocalization.Away g L] (hg : g=(p:W)^k*algebraMap B W h)
    {e : L} (he : e*e=e) : FracGood τ h g e := by
  obtain ⟨d,a,ha,hb⟩ := idemp_repr (g:=g) he
  refine ⟨d,a,d,ha,?_⟩
  rw [hg,mul_pow,←pow_mul,←map_pow] at hb ⊢
  exact clears_idem H F τ hh _ _ hb
end FracIdem

section FracSplit
open Polynomial
universe v
variable {B W L : Type v} [CommRing B] [CommRing W] [CommRing L]
    [Algebra B W] [Algebra W L] {p : ℕ} {π h : B} {g : W} {τ : SmallRoots p π}

lemma split_good (hi : ∀ z : L, z*z=z → FracGood τ h g z)
    {ι : Type} (S : Finset ι) (r : ι → W) (x : L)
    (f : L[X]) (hf : f = ∏ i ∈ S, (X-C (algebraMap W L (r i))))
    (he : f.eval x = 0) (hu : IsUnit (f.derivative.eval x)) : FracGood τ h g x := by
  classical
  let z i := x - algebraMap W L (r i)
  let y i := ∏ j ∈ S.erase i, z j
  have hd : IsUnit (∑ i ∈ S, y i) := by
    rw [hf,derivative_prod_finset,eval_finsetSum] at hu
    simpa only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C] using hu
  obtain ⟨u,hu⟩ := hd.exists_left_inv
  let e i := u * y i
  have he1 : ∑ i ∈ S, e i = 1 := by rw [show (∑ i ∈ S, e i) = _ from (Finset.mul_sum ..).symm,hu]
  have hprod : ∏ i ∈ S, z i = 0 := by
    simpa only [hf,eval_prod,eval_sub,eval_X,eval_C] using he
  have hez (i) (hi : i ∈ S) : e i * z i = 0 := by
    rw [show e i=u*y i from rfl,mul_assoc,mul_comm (y i),show z i*y i = 0 from
      (Finset.mul_prod_erase S z hi).trans hprod,mul_zero]
  have orth (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : j ≠ i) : e i*e j=0 := by
    have hv : z i ∣ y j := Finset.dvd_prod_of_mem z (Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩)
    obtain ⟨t,ht⟩ := dvd_mul_of_dvd_right hv u
    rw [show e j=z i*t from ht,←mul_assoc,hez i hi,zero_mul]
  have eid (i) (h : i ∈ S) : e i*e i=e i := by
    have hx := Finset.sum_eq_single_of_mem i h (f:=fun j => e i*e j) (orth i h)
    rw [←Finset.mul_sum,he1,mul_one] at hx
    exact hx.symm
  have eq : x = ∑ i ∈ S, e i * algebraMap W L (r i) := by
    conv_lhs => rw [←one_mul x,←he1,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i h
    exact sub_eq_zero.mp (by rw [←mul_sub];exact hez i h)
  rw [eq]
  exact FracGood.sum _ _ (fun i h => (hi _ (eid i h)).mul_base _)
end FracSplit
section HorizontalTransfer
universe v
variable {A B : Type v} [CommRing A] [CommRing B] {j : A →+* B} {p : ℕ}

lemma SeqFree.horizontal (hj : SeqFree p j) {a : A}
    (ha : ∀ y, (p:A) ∣ a*y → (p:A) ∣ y) : ∀ z, (p:B) ∣ j a*z → (p:B) ∣ z := by
  obtain ⟨R,_,t,u,i,h,h1,h2,h3⟩ := hj
  have step (m n : ℕ) (le : m ≤ n) (x) : seqMap R t m n le (i m x) = i n x := by
    induction n, le using Nat.le_induction with
    | base => rw [seqMap_refl];rfl
    | succ n h ih => rw [seqMap_succ R t m n h,RingHom.comp_apply,ih,h1]
  intro z hz
  obtain ⟨y,hy⟩ := hz
  obtain ⟨m,b,c,rfl,rfl⟩ := h.pair z y
  obtain ⟨n,le,he⟩ := h.2.2 m ((i m a)*b-(p:R m)*c)
    (by rw [map_sub,map_mul,map_mul,h2,map_natCast,hy,sub_self])
  rw [map_sub,map_mul,map_mul,step,map_natCast,sub_eq_zero] at he
  have hf := (h3 n).2 1
  rw [pow_one,pow_one] at hf
  have hm : RegAt (Ideal.span {(p:A)}) a := by
    intro w
    rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    exact ha w
  have hd := hf.reg hm _ (Ideal.mem_span_singleton.mpr ⟨_,he⟩)
  have ht := map_dvd (u n) (Ideal.mem_span_singleton.mp hd)
  rwa [map_natCast,h.1] at ht
end HorizontalTransfer
section RootExt
open Polynomial
universe v
variable {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
  {p : ℕ} {π : A} {f : A →+* B} {g : B →+* C}

structure CoverMap (p : ℕ) (π : A) (f : A →+* B) : Prop where
  frame : FrobFrame p (f π) (RingHom.id B)
  reg : ∀ a : A, (∀ y, (p:A) ∣ a*y → (p:A) ∣ y) → ∀ y, (p:B) ∣ f a*y → (p:B) ∣ y
  back : ∀ (I : Ideal A) (k : ℕ), (p:A)^k ∈ I → ∀ a, f a ∈ I.map f → a ∈ I

lemma CoverMap.comp (hg : CoverMap p (f π) g) (hf : CoverMap p π f) :
    CoverMap p π (g.comp f) := by
  refine ⟨hg.frame,fun a ha => hg.reg _ (hf.reg a ha),?_⟩
  intro I k hk a ha
  rw [←Ideal.map_map] at ha
  apply hf.back I k hk
  exact hg.back _ k (by rw [←map_natCast f,←map_pow]; exact Ideal.mem_map_of_mem _ hk) _ ha

lemma CoverMap.id (H : FrobFrame p π (RingHom.id A)) : CoverMap p π (RingHom.id A) :=
  ⟨H,fun _ h => h,fun _ _ _ _ h => by simpa using h⟩

lemma SeqFree.cover (h : SeqFree p f) (H : FrobFrame p (f π) (RingHom.id B)) :
    CoverMap p π f := ⟨H,fun _ ha => h.horizontal ha,fun _ _ hk _ ha => h.pure hk ha⟩

theorem split_by_cover (H : FrobFrame p π (RingHom.id A)) (P : A[X]) (hm : P.Monic) :
    ∃ (T : Type v) (_ : CommRing T) (f : A →+* T) (n : ℕ) (r : Fin n → T),
      CoverMap p π f ∧ P.map f = ∏ i, (X - Polynomial.C (r i)) := by
  suffices ∀ d : ℕ, ∀ (R : Type v) [CommRing R] (w : R), FrobFrame p w (RingHom.id R) →
      ∀ Q : R[X], Q.Monic → Q.natDegree ≤ d →
        ∃ (T : Type v) (_ : CommRing T) (f : R →+* T) (n : ℕ) (r : Fin n → T),
          CoverMap p w f ∧ Q.map f = ∏ i, (X - Polynomial.C (r i))
    from this _ A π H P hm le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ w hw Q hq hd
    by_cases hz : Q.natDegree = 0
    · exact ⟨R,inferInstance,RingHom.id R,0,Fin.elim0,CoverMap.id hw,
        by rw [hq.natDegree_eq_zero.mp hz];simp⟩
    obtain ⟨S,_,f,a,ha,hf,hs⟩ := adjoin_monic_frob hw Q hq (Nat.pos_of_ne_zero hz)
    rcases subsingleton_or_nontrivial S with hh|hh
    · exact ⟨S,inferInstance,f,0,Fin.elim0,hs.cover hf,Subsingleton.elim ..⟩
    let U := Q.map f /ₘ (X - Polynomial.C a)
    have he : (X - Polynomial.C a)*U=Q.map f :=
      mul_divByMonic_eq_iff_isRoot.mpr (by rw [IsRoot.def,←eval₂_eq_eval_map];exact ha)
    have hm := (monic_X_sub_C a).of_mul_monic_left (show ((X-Polynomial.C a)*U).Monic by
      rw [he];exact hq.map f)
    have hlt : U.natDegree < d := by
      rw [show U=Q.map f /ₘ (X - Polynomial.C a) from rfl,
        natDegree_divByMonic _ (monic_X_sub_C a),natDegree_X_sub_C]
      have := natDegree_map_le (p:=Q) (f:=f)
      omega
    obtain ⟨T,_,g,n,r,hg,hr⟩ := ih U.natDegree hlt S (f w) hf U hm le_rfl
    refine ⟨T,inferInstance,g.comp f,n+1,Fin.cons (g a) r,hg.comp (hs.cover hf),?_⟩
    rw [←Polynomial.map_map,←he,Polynomial.map_mul,hr,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,Fin.prod_univ_succ]
    simp
end RootExt
section ScaleMap
open Polynomial
universe v
variable {A D W L : Type v} [CommRing A] [CommRing D] [CommRing W] [CommRing L]
    [Algebra A D] [Algebra A W] {g : W} {F : D →ₗ[A] W}

lemma ScaledChar.hom (hF : ScaledChar g F) (f : W →+* L)
    (hu : IsUnit (f g)) :
    ∃ l : D →+* L, (∀ a, l (algebraMap A D a) = f (algebraMap A W a)) ∧
      ∀ x, l x * f g = f (F x) := by
  obtain ⟨u,hu'⟩ := hu.exists_left_inv
  let l : D →+* L := {
    toFun x := u*f (F x)
    map_zero' := by simp
    map_one' := by rw [hF.1,hu']
    map_add' x y := by rw [map_add,map_add,mul_add]
    map_mul' x y := by
      rw [mul_mul_mul_comm u _ u,←map_mul f (F x) (F y),hF.2 x y,map_mul f g,←mul_assoc, mul_assoc u u,hu',mul_one] }
  refine ⟨l,?_,fun x => ?_⟩
  · intro a
    change u*f (F _) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hF.1,Algebra.smul_def,map_mul,
      mul_left_comm,hu',mul_one]
  · change u*f (F x)*f g = _
    rw [mul_right_comm,hu',one_mul]

lemma local_eval (f : D →+* L) (j : A →+* L) (hf : ∀ a, f (algebraMap A D a) = j a)
    (P : A[X]) (x : D) : (P.map j).eval (f x) = f (aeval x P) := by
  rw [←eval₂_eq_eval_map,aeval_def,Polynomial.hom_eval₂,show f.comp (algebraMap A D) = j from RingHom.ext hf]
end ScaleMap

section Contract
universe v
variable {B W T : Type v} [CommRing B] [CommRing W] [CommRing T]
    [Algebra B W] [Algebra B T] {p : ℕ} {π h : B} {τ : SmallRoots p π}
    {f : W →+* T}

lemma CoverMap.contract (hf : CoverMap p (algebraMap B W π) f)
    (hB : ∀ b, f (algebraMap B W b) = algebraMap B T b) {g a : W} {s : ℕ}
    (he : ClearsBy τ h (f g) s (f a)) : ClearsBy τ h g s a := by
  intro r n
  obtain ⟨c,hc,y,z,hz⟩ := he r n
  let J := plusRel (Ideal.span {(p:W)^n}) g
  have hp : (p:W)^n ∈ J := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hm : algebraMap B W (τ.vp r*c)*a ∈ J := by
    apply hf.back J n hp
    rw [map_mul,hB,sub_eq_iff_eq_add.mp hz]
    have hu := Ideal.mem_map_of_mem f hp
    rw [map_pow,map_natCast] at hu
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu)
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (show g ∈ J from
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
  exact ⟨c,hc,by simpa only [Ideal.Quotient.eq,Ideal.mem_span_singleton] using mem_plusRel.mp hm⟩
end Contract
section GenClear
open Polynomial
universe v
variable {A D B W T : Type v} [CommRing A] [CommRing D] [CommRing B] [CommRing W] [CommRing T]
    [Algebra A D] [Algebra A W] [Algebra B W] [Algebra B T]
    {p k : ℕ} {π h : B} {g : A} {F : D →ₗ[A] W}

def SimpleAt (g : A) (x : D) : Prop :=
  ∃ P : A[X], P.Monic ∧ aeval x P=0 ∧ aeval x P.derivative ∣ algebraMap A D g

lemma split_generator (H : FrobFrame p π (RingHom.id B))
    (τ : SmallRoots p π) (hF : ScaledChar (algebraMap A W g) F)
    (f : W →+* T) (hT : FrobFrame p (algebraMap B T π) (RingHom.id T))
    (hh : ∀ y, (p:T) ∣ algebraMap B T h*y → (p:T) ∣ y)
    (hg : f (algebraMap A W g) = (p:T)^k * algebraMap B T h)
    (x : D) (P : A[X]) (he : aeval x P=0)
    (hd : aeval x P.derivative ∣ algebraMap A D g)
    {n : ℕ} (r : Fin n → T) (hr : (P.map (algebraMap A W)).map f =
      ∏ i, (X - C (r i))) :
    ∃ s, ClearsBy τ h (f (algebraMap A W g)) s (f (F x)) := by
  let z := f (algebraMap A W g)
  let L := Localization.Away z
  let j := algebraMap T L
  have hu : IsUnit (j z) := IsLocalization.Away.algebraMap_isUnit z
  obtain ⟨l,hl,hl'⟩ := hF.hom (j.comp f) hu
  let a := (j.comp f).comp (algebraMap A W)
  have he' : (P.map a).eval (l x)=0 := by rw [local_eval _ _ hl,he,map_zero]
  have hu' : IsUnit ((P.map a).derivative.eval (l x)) := by
    rw [derivative_map,local_eval _ _ hl]
    have hh' := map_dvd l hd
    rw [hl] at hh'
    exact isUnit_of_dvd_unit hh' hu
  have hr' : P.map a = ∏ i, (X-C (j (r i))) := by
    rw [show a=j.comp (f.comp (algebraMap A W)) by rfl,←Polynomial.map_map,
      ←Polynomial.map_map,hr,Polynomial.map_prod]
    simp
  have hz := split_good (τ:=τ) (g:=z) (fun _ h => idempotent_good H hT τ hh hg h)
    Finset.univ r (l x) (P.map a) hr' he' hu'
  exact hz.clear hT.pcancel hh hg (hl' x)

theorem clear_generator (H : FrobFrame p π (RingHom.id B))
    (τ : SmallRoots p π) (hF : ScaledChar (algebraMap A W g) F)
    (hW : FrobFrame p (algebraMap B W π) (RingHom.id W))
    (hh : ∀ y, (p:W) ∣ algebraMap B W h*y → (p:W) ∣ y)
    (hg : algebraMap A W g = (p:W)^k * algebraMap B W h)
    (x : D) (hs : SimpleAt g x) : ∃ s, ClearsBy τ h (algebraMap A W g) s (F x) := by
  obtain ⟨P,hm,he,hd⟩ := hs
  obtain ⟨T,_,f,n,r,hf,hr⟩ := split_by_cover hW _ (hm.map (algebraMap A W))
  letI : Algebra B T := (f.comp (algebraMap B W)).toAlgebra
  have hg' : f (algebraMap A W g) = (p:T)^k * algebraMap B T h := by
    rw [hg,map_mul,map_pow,map_natCast];rfl
  obtain ⟨s,hc⟩ := split_generator H τ hF f hf.frame (hf.reg _ hh) hg' x P he hd r hr
  exact ⟨s,hf.contract (fun _ => rfl) hc⟩
end GenClear

section Simultaneous
universe v
variable {A D B W : Type v} [CommRing A] [CommRing D] [CommRing B] [CommRing W]
    [Algebra A D] [Algebra A W] [Algebra B W]
    {p : ℕ} {π h : B} {g : W} {F : D →ₗ[A] W} {τ : SmallRoots p π}

lemma clear_finset (T : Finset D) (hs : ∀ x ∈ T, ∃ s, ClearsBy τ h g s (F x)) :
    ∃ s : ℕ, ∀ r n : ℕ, ∃ c : B, (p:B) ∣ h^s-c^(p^(r+1)) ∧
      ∀ x ∈ T, algebraMap B W (τ.vp r*c)*F x ∈ plusRel (Ideal.span {(p:W)^n}) g := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => ⟨1,by simp,by simp⟩⟩
  | @insert a T ha ih =>
    obtain ⟨t,ht⟩ := hs a (by simp)
    obtain ⟨s,hS⟩ := ih (fun x hx => hs x (by simp [hx]))
    refine ⟨s+t,?_⟩
    intro r n
    obtain ⟨c,hc,hT⟩ := hS r n
    obtain ⟨d,hd,y,hy⟩ := ht r n
    let I := plusRel (Ideal.span {(p:W)^n}) g
    have hu : algebraMap B W (τ.vp r*d)*F a ∈ I :=
      mem_plusRel.mpr ⟨y,by rw [Ideal.Quotient.eq,Ideal.mem_span_singleton];exact hy⟩
    refine ⟨c*d,mul_residue hc hd,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rw [mul_left_comm,map_mul,mul_assoc]
      exact I.mul_mem_left _ hu
    · rw [←mul_assoc,map_mul,mul_right_comm]
      exact Ideal.mul_mem_right _ _ (hT _ hx)

lemma clear_span (H : FrobFrame p π (RingHom.id B))
    (T : Finset D) (ht : Submodule.span A (T : Set D)=⊤)
    (hs : ∀ x ∈ T, ∃ s, ClearsBy τ h g s (F x)) :
    ∃ s : ℕ, 0 < s ∧ ∀ r n : ℕ, ∃ c : B, (p:B) ∣ h^s-c^(p^(r+1)) ∧
      ∀ x, ∃ y, (p:W)^n ∣ algebraMap B W (τ.vp r*c)*F x - g*y := by
  obtain ⟨s,hS⟩ := clear_finset T hs
  refine ⟨s+1,s.succ_pos,?_⟩
  intro r n
  obtain ⟨c,hc,hT⟩ := hS r n
  obtain ⟨d,hd⟩ := H.rt_q h (r+1)
  refine ⟨c*d,mul_residue hc (show (p:B) ∣ h^1-d^(p^(r+1)) by simpa using hd),?_⟩
  let I := plusRel (Ideal.span {(p:W)^n}) g
  intro x
  have hx : x ∈ Submodule.span A (T : Set D) := ht.symm ▸ Submodule.mem_top
  suffices h : algebraMap B W (τ.vp r*(c*d))*F x ∈ I by
    simpa only [Ideal.Quotient.eq,Ideal.mem_span_singleton] using mem_plusRel.mp h
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rw [←mul_assoc,map_mul,mul_right_comm]
    exact Ideal.mul_mem_right _ _ (hT _ hx)
  | zero => rw [map_zero,mul_zero];exact I.zero_mem
  | add x y _ _ hx hy => rw [map_add,mul_add];exact I.add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul,Algebra.smul_def,mul_left_comm]
    exact I.mul_mem_left _ hx
end Simultaneous
section ProduceSample
universe v
variable {A B D W : Type v} [CommRing A] [CommRing B] [CommRing D] [CommRing W]
    [Algebra A D] [Algebra A B] [Algebra A W] [Algebra B W] [IsScalarTower A B W]
    {p k : ℕ} {π : B} {g h : A} {F : D →ₗ[A] W}

lemma make_sample (H : FrobFrame p (algebraMap B W π) (RingHom.id W))
    (τ : SmallRoots p π) (hF : ScaledChar (algebraMap A W g) F)
    (hh : ∀ y, (p:W) ∣ algebraMap A W h*y → (p:W) ∣ y)
    (hg : g=(p:A)^k*h)
    {s r n : ℕ} {c : B} (hc : (p:B) ∣ (algebraMap A B h)^s-c^(p^(r+1)))
    (hd : ∀ x, ∃ y, (p:W)^(n+k+k) ∣
      algebraMap B W (τ.vp r*c)*F x - algebraMap A W g*y) :
    HasSample D (p:A) (h^s) (p^(r+1)) (PQuot p n W) := by
  have hge : algebraMap A W g = (p:W)^k * algebraMap A W h := by rw [hg,map_mul,map_pow,map_natCast]
  rw [hge] at hF hd
  obtain ⟨G,hG⟩ := ScaledChar.divide H.pcancel hh hF _ hd
  let j := (qmk p n W).comp (algebraMap B W)
  refine ⟨j (τ.vp r),j c,G,?_,?_,?_⟩
  · rw [←map_pow,τ.vp_spec,map_natCast,map_natCast]
  · have h' := map_dvd j hc
    rw [map_natCast,map_sub,map_pow,map_pow] at h'
    rw [map_natCast,map_pow]
    have he : j (algebraMap A B h) = algebraMap A (PQuot p n W) h := by
      rw [RingHom.comp_apply,←IsScalarTower.algebraMap_apply]
      rfl
    rwa [he] at h'
  · rw [←map_mul]
    exact hG

theorem produce_samples [IsNoetherianRing A] [Module.Finite A D]
    (H : FrobFrame p π (RingHom.id B)) (τ : SmallRoots p π)
    (hb : FinitePieces A B p)
    (hW : FrobFrame p (algebraMap B W π) (RingHom.id W))
    (hu : SeqFree p (algebraMap B W))
    (hh : ∀ y, (p:B) ∣ algebraMap A B h*y → (p:B) ∣ y)
    (hF : ScaledChar (algebraMap A W g) F) (hg : g = (p:A)^k*h)
    (T : Finset D) (ht : Submodule.span A (T : Set D)=⊤)
    (hs : ∀ x ∈ T, SimpleAt g x) :
    ∃ s : ℕ, 0 < s ∧ FreeSamples D (p:A) (h^s) := by
  have hw := hu.horizontal hh
  have hg' : algebraMap A W g = (p:W)^k*algebraMap B W (algebraMap A B h) := by
    rw [hg,map_mul,map_pow,map_natCast,←IsScalarTower.algebraMap_apply]
  have he (x) (hx : x ∈ T) := clear_generator H τ hF hW hw hg' x (hs x hx)
  obtain ⟨s,hpos,hm⟩ := clear_span H _ ht he
  refine ⟨s,hpos,?_⟩
  intro n
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4*(n+2)) H.prime.one_lt
  obtain ⟨c,hc,hd⟩ := hm r (n+1+k+k)
  rw [←IsScalarTower.algebraMap_apply] at hw
  have ha := make_sample (n:=n+1) hW τ hF hw hg hc hd
  obtain ⟨V,_,_,hv,a,b,G,hG⟩ := hb.descend hu ha
  exact ⟨V,inferInstance,inferInstance,n+1,p^(r+1),a,b,G,n.lt_succ_self,
    hr.le.trans (Nat.pow_le_pow_right H.prime.pos (Nat.le_succ _)),hv,hG⟩
end ProduceSample

section FieldPrim

open scoped nonZeroDivisors
open Polynomial
variable {A D : Type*} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D]

lemma finite_frac_loc (A D : Type*) [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D] :
    IsLocalization (Algebra.algebraMapSubmonoid D A⁰) (FractionRing D) := by
  let L := FractionRing D
  let f := algebraMap D L
  have hf := IsFractionRing.injective D L
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,a,ha,rfl⟩
    apply IsUnit.mk0
    exact (map_ne_zero_iff _ hf).mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A D)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  · intro x
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj D⁰ x
    obtain ⟨c,d,hd,hc⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul A (1:D)
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    rw [Algebra.smul_def,mul_one] at hc
    refine ⟨⟨a*c,algebraMap A D d,d,mem_nonZeroDivisors_iff_ne_zero.mpr hd,rfl⟩,?_⟩
    change x * f (algebraMap A D d) = f (a*c)
    change x * f b = f a at he
    rw [hc,map_mul,←mul_assoc,he,map_mul]
  · intro x y he
    exact ⟨1,by rw [hf he]⟩

lemma primitive_dense (A D : Type*) [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D] [CharZero A] :
    ∃ θ : D, ∀ x : D, ∃ a : A, a ≠ 0 ∧ a • x ∈ Algebra.adjoin A ({θ} : Set D) := by
  let K := FractionRing A
  let L := FractionRing D
  letI : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : IsLocalization (Algebra.algebraMapSubmonoid D A⁰) L := finite_frac_loc A D
  have : FiniteDimensional K L := Module.Finite.of_isLocalization A D A⁰
  let f := algebraMap D L
  have hf := IsFractionRing.injective D L
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨θ,b⟩,hb⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid D A⁰) z
  obtain ⟨a,ha,ha'⟩ := b.property
  change z*f b = f θ at hb
  have hn : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  let T := IntermediateField.adjoin K ({f θ} : Set L)
  have he : T = ⊤ := by
    apply top_unique
    rw [←hz,IntermediateField.adjoin_simple_le_iff]
    have ht : f θ ∈ T := IntermediateField.mem_adjoin_simple_self K _
    rw [←hb,←ha',show f (algebraMap A D a) = algebraMap K L (algebraMap A K a) from
      IsScalarTower.algebraMap_apply A D L a |>.symm.trans (IsScalarTower.algebraMap_apply A K L a)] at ht
    simpa [hn] using T.div_mem ht (T.algebraMap_mem (algebraMap A K a))
  refine ⟨θ,?_⟩
  intro x
  have hm : f x ∈ Algebra.adjoin K ({f θ} : Set L) := by
    rw [←IntermediateField.adjoin_toSubalgebra,show IntermediateField.adjoin K {f θ}=⊤ from he]
    simp
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨P,hP⟩ := hm
  obtain ⟨c,hc,heq⟩ := IsLocalization.integerNormalization_spec A⁰ P
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp hc,?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization A⁰ P, hf ?_⟩
  let Q := IsLocalization.integerNormalization A⁰ P
  have hi : (aeval (f θ) (Q.map (algebraMap A K))) = f (aeval θ Q) := by
    rw [aeval_def,eval₂_map,aeval_def,hom_eval₂,←IsScalarTower.algebraMap_eq,
      show f.comp (algebraMap A D) = algebraMap A L from (IsScalarTower.algebraMap_eq A D L).symm]
  change f (aeval θ Q) = f (c • x)
  change aeval (f θ) P = f x at hP
  change Q.map (algebraMap A K) = c • P at heq
  rw [←hi,heq, AlgHom.map_smul_of_tower, hP,Algebra.smul_def,Algebra.smul_def,map_mul]
  rw [show f (algebraMap A D c) = algebraMap A L c from (IsScalarTower.algebraMap_apply A D L c).symm]
end FieldPrim

section SimpleGen
universe v
open Polynomial
variable {A D : Type v} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D]
    [CharZero A] [IsIntegrallyClosed A]

lemma gen_simple (A : Type v) [CommRing A] [IsDomain A] [CharZero A] [IsIntegrallyClosed A]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D] (x : D) :
    ∃ a : A, a ≠ 0 ∧ SimpleAt a x := by
  have hi : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  have hd : aeval x (minpoly A x).derivative ≠ 0 := by
    intro he
    have hv := minpoly.isIntegrallyClosed_dvd hi he
    have hz := eq_zero_of_dvd_of_degree_lt hv (degree_derivative_lt (minpoly.monic hi).ne_zero)
    exact (minpoly.natDegree_pos hi).ne' (derivative_eq_zero.mp hz)
  obtain ⟨b,a,ha,hb⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul A (1:D) hd
  rw [Algebra.smul_def,mul_one] at hb
  exact ⟨a,ha,_,minpoly.monic hi,minpoly.aeval A x,b,hb⟩

lemma gen_data (θ : D) (hθ : ∀ x : D, ∃ a : A, a ≠ 0 ∧ a • x ∈ Algebra.adjoin A ({θ} : Set D))
    (T : Finset D) (ht : Submodule.span A (T : Set D)=⊤) :
    ∃ a : A, a ≠ 0 ∧ ∀ g : A, a ∣ g →
      (∀ x ∈ T, SimpleAt g x) ∧ ∀ x : D, ∃ P : A[X], aeval θ P = g • x := by
  classical
  choose b hb hb' using hθ
  choose c hc hc' using gen_simple A (D:=D)
  refine ⟨∏ x ∈ T, b x*c x,Finset.prod_ne_zero_iff.mpr (fun x _ ↦ mul_ne_zero (hb x) (hc x)),?_⟩
  intro g hg
  have h (x) (hx : x ∈ T) : b x*c x ∣ g := dvd_trans (Finset.dvd_prod_of_mem (fun y ↦ b y * c y) hx) hg
  constructor
  · intro x hx
    obtain ⟨P,hm,hz,hv⟩ := hc' x
    exact ⟨P,hm,hz,hv.trans (map_dvd _ (dvd_trans (dvd_mul_left _ _) (h x hx)))⟩
  · let S := Algebra.adjoin A ({θ} : Set D)
    have hx : ∀ x : D, g • x ∈ S := by
      intro x
      have hm : x ∈ Submodule.span A (T : Set D) := ht.symm ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v,hv⟩ := dvd_trans (dvd_mul_right _ _) (h y hy)
        rw [hv,mul_comm,mul_smul]
        exact S.smul_mem (hb' y) _
      | zero => rw [smul_zero]; exact S.zero_mem
      | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      | smul a b _ ha => rw [smul_comm]; exact S.smul_mem ha _
    intro x
    have he := hx x
    unfold S at he
    rw [Algebra.adjoin_singleton_eq_range_aeval] at he
    exact he
end SimpleGen

section ScaledEvaluation
universe v
open Polynomial
variable {A D W : Type v} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D]
    [IsIntegrallyClosed A] [CommRing W] [Algebra A W]
lemma eval_scaled {θ : D} {g : A}
    (h : ∀ x : D, ∃ P : A[X], aeval θ P = g • x)
    (z : W) (hz : aeval z (minpoly A θ) = 0) :
    ∃ F : D →ₗ[A] W, ScaledChar (algebraMap A W g) F := by
  choose P hP using h
  have eqv (Q R : A[X]) (he : aeval θ Q = aeval θ R) : aeval z Q = aeval z R := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    have hd := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R:=A) θ)
      (show aeval θ (Q-R) = 0 by rw [map_sub,he,sub_self])
    exact zero_dvd_iff.mp (hz ▸ map_dvd (aeval z) hd)
  let F : D →ₗ[A] W :=
    { toFun := fun x => aeval z (P x)
      map_add' := by
        intro x y
        rw [←map_add]
        apply eqv
        rw [hP,map_add,hP,hP,smul_add]
      map_smul' := by
        intro a x
        change aeval z (P (a • x)) = a • aeval z (P x)
        rw [←map_smul]
        apply eqv
        rw [map_smul,hP,hP,smul_comm] }
  refine ⟨F,?_,?_⟩
  · change aeval z (P 1) = _
    rw [←aeval_C]
    apply eqv
    rw [hP,aeval_C,Algebra.smul_def,mul_one]
  · intro x y
    change aeval z (P x) * aeval z (P y) = _ * aeval z (P (x*y))
    rw [←aeval_C,←map_mul,←map_mul]
    apply eqv
    rw [map_mul,map_mul,aeval_C,hP,hP,hP,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def]
    ring
end ScaledEvaluation

section FirstSamples
open Polynomial IsLocalRing
universe v
variable {A D B : Type v} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D]
    [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] {p : ℕ} {π : B}

lemma FinitePieces.horizontal (hb : FinitePieces A B p) (hp : Prime (p:A))
    {h : A} (hn : ¬ (p:A) ∣ h) :
    ∀ y, (p:B) ∣ algebraMap A B h*y → (p:B) ∣ y := by
  intro y hy
  obtain ⟨R,_,_,f,hs,ha,hd⟩ := hb 1 {y} (Set.finite_singleton _)
  obtain ⟨x,rfl⟩ := hs (Set.mem_singleton y)
  simp only [pow_one] at ha hd
  have hr : RegAt (Ideal.span {(p:A)}) h := by
    intro z hz
    exact Ideal.mem_span_singleton.mpr
      ((hp.dvd_or_dvd (Ideal.mem_span_singleton.mp hz)).resolve_left hn)
  have hz := ha.reg hr x (Ideal.mem_span_singleton.mpr (hd _ (by
    rw [map_mul,f.commutes]; exact hy)))
  simpa only [map_natCast] using map_dvd f (Ideal.mem_span_singleton.mp hz)

theorem first_samples (D : Type v) [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D] [IsLocalRing A]
    [Nontrivial B] (H : FrobFrame p π (RingHom.id B)) (τ : SmallRoots p π)
    (hb : FinitePieces A B p) (hp : Prime (p:A))
    {w : A} (hw : w ∈ maximalIdeal A) (hwd : ¬ (p:A) ∣ w) :
    ∃ h : A, h ∈ maximalIdeal A ∧ ¬ (p:A) ∣ h ∧ FreeSamples D (p:A) h := by
  obtain ⟨θ,hθ⟩ := primitive_dense A D
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R:=A) (M:=D)
  obtain ⟨a,ha,hdata⟩ := gen_data θ hθ T hT
  obtain ⟨b,hb',hbd⟩ := (FiniteMultiplicity.of_prime_left hp ha).exists_eq_pow_mul_and_not_dvd
  let k := multiplicity (p:A) a
  let h := b*w
  let g := a*w
  have hg : g = (p:A)^k*h := by dsimp [g,k,h];rw [←mul_assoc,←hb']
  have hn : ¬ (p:A) ∣ h := fun h0 => (hp.dvd_or_dvd h0).elim hbd hwd
  obtain ⟨ht,hg'⟩ := hdata g (dvd_mul_right _ _)
  have hi : IsIntegral A θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  obtain ⟨W,_,j,z,hz,hW,hu⟩ := adjoin_monic_frob H _ (hm.map (algebraMap A B))
    (by rw [hm.natDegree_map];exact minpoly.natDegree_pos hi)
  letI : Algebra B W := j.toAlgebra
  letI : Algebra A W := (j.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [eval₂_map] at hz
  obtain ⟨F,hF⟩ := eval_scaled hg' z hz
  obtain ⟨s,hs,hF'⟩ := produce_samples H τ hb (W:=W) hW hu (hb.horizontal hp hn) hF hg T hT ht
  exact ⟨h^s,Ideal.pow_mem_of_mem _ (Ideal.mul_mem_left _ b hw) _ hs,
    fun he => hn (hp.dvd_of_dvd_pow he),hF'⟩
end FirstSamples

section FinishBase
open IsLocalRing
universe v
variable {A D B : Type v} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [Module.IsTorsionFree A D] [Module.Finite A D]
    [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [IsLocalRing A] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing B] [Algebra A B] [Nontrivial B] {p : ℕ} {π : B}
theorem normalized_lower (H : FrobFrame p π (RingHom.id B)) (τ : SmallRoots p π)
    (hb : FinitePieces A B p) (hp : Prime (p:A))
    {d : ℕ} (z : Fin (d+2) → A) (k : Fin (d+2)) (hk : z k = p) (hz : Params z)
    (hd : Params (algebraMap A D ∘ z)) (hs : StrongBox z)
    {x : Fin (d+2) → D} (hx : Params x) {t m : ℕ} (ht : 0 < t) (hf : HasFiltration x t m) :
    t^(d+2) ≤ m := by
  obtain ⟨i,hi⟩ := exists_ne k
  have hm : Ideal.span (Set.range z) ≤ maximalIdeal A := hz ▸ Ideal.le_radical
  have hn : ¬ (p:A) ∣ z i := by
    intro h
    let e : Fin (d+2) → ℕ := fun _ => 1
    have he : away z e i ≤ Ideal.span (Set.range z) := Ideal.span_mono (by
      rintro _ ⟨j,_,rfl⟩
      exact ⟨j,by simp [e]⟩)
    have hv : z i * 1 ∈ away z e i := by
      rw [mul_one]
      exact Ideal.mem_of_dvd _ h (Ideal.subset_span ⟨k,hi.symm,by simp [e,hk]⟩)
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hm (he (hs e (fun _ => Nat.one_pos) i _ hv))))
  obtain ⟨h,hm',hnd,hs'⟩ := first_samples D H τ hb hp
    (hm (Ideal.subset_span (Set.mem_range_self i))) hn
  rw [←hk] at hp hnd hs'
  exact samples_lower z k hz hd hs hp.ne_zero ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    hm' hnd hs' hx ht hf
end FinishBase

section FullFreeRules
variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] {f : A →+* B} {g : B →+* D}

abbrev FullFree (f : A →+* B) := Based ⊥ ⊥ f
lemma ff_mk (f : A →+* B) {ι : Type} [Fintype ι] [Nonempty ι] (e : ι → B)
    (he : ∀ y, ∃ x, y = Rep f e x) (hi : ∀ x, Rep f e x = 0 → ∀ i, x i = 0) : FullFree f := by
  refine ⟨ModMap.base (by simp),ι,inferInstance,inferInstance,e,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := he y
    exact ⟨x,rfl⟩
  · simpa only [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_bot] using hi

lemma ff_equiv (hf : Function.Bijective f) : FullFree f := by
  apply Based.surj (ModMap.base (by simp))
  · intro y
    obtain ⟨x,rfl⟩ := hf.2 y
    exact ⟨x,rfl⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem, (map_eq_zero_iff _ hf.1)]

lemma ff_comp (hg : FullFree g) (hf : FullFree f) : FullFree (g.comp f) := hg.comp hf

lemma ff_mod (hf : FullFree f) (a : A) :
    Based (Ideal.span {a}) (Ideal.span {f a}) f := by
  simpa [plusRel] using hf.adjoin a

lemma ff_contract (hf : FullFree f) (a x : A) (h : f a ∣ f x) : a ∣ x := by
  apply Ideal.mem_span_singleton.mp
  apply hf.pure bot_le
  rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  exact h

lemma ff_reg (hf : FullFree f) (a : A) (ha : ∀ x, a*x=0 → x=0) :
    ∀ y, f a * y = 0 → y = 0 := hf.reg ha

lemma ff_quot {I : Ideal A} {J : Ideal B} (h : Based I J f)
    (j : A ⧸ I →+* B ⧸ J) (hj : ∀ a, j (iq I a) = iq J (f a)) :
    FullFree j := by
  obtain ⟨ι,_,ne,e,he,hi⟩ := h.basis
  have eq (x : ι → A) :
      Rep j (iq J ∘ e) (fun i => iq I (x i)) = iq J (Rep f e x) := by
    simp only [Rep,map_sum,map_mul,hj,Function.comp_apply]
  apply ff_mk j (iq J ∘ e)
  · intro y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x,hx⟩ := he b
    exact ⟨fun k => iq I (x k),hx.trans (eq x).symm⟩
  · intro x hx i
    choose t ht using fun k => Ideal.Quotient.mk_surjective (x k)
    have hxt : x = fun k => iq I (t k) := (funext ht).symm
    rw [hxt,eq] at hx
    rw [hxt]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hi _ hx i)

lemma ff_target {J : Ideal B} (h : Based ⊥ J f) : FullFree ((iq J).comp f) := by
  obtain ⟨ι,_,ne,e,he,hi⟩ := h.basis
  have eq (x : ι → A) : Rep ((iq J).comp f) (iq J ∘ e) x = iq J (Rep f e x) := by
    simp only [Rep,map_sum,map_mul,RingHom.comp_apply,Function.comp_apply]
  apply ff_mk _ (iq J ∘ e)
  · intro y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x,hx⟩ := he b
    exact ⟨x,hx.trans (eq x).symm⟩
  · intro x hx i
    rw [eq] at hx
    exact hi _ hx i
end FullFreeRules

section FFPoly
open Polynomial
variable {A : Type*} [CommRing A] {f : A →+* A} {p : ℕ}

lemma ff_poly_map (hf : FullFree f) : FullFree (Polynomial.mapRingHom f) := by
  obtain ⟨ι,_,_,e,he,hi⟩ := hf.full
  have ap (x : A[X]) : mapRingHom f x = x.map f := rfl
  apply ff_mk _ (C ∘ e)
  · intro y
    induction y using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨_,(rep_add _ x y).symm⟩
    | monomial n a =>
      obtain ⟨x,rfl⟩ := he a
      refine ⟨fun i => C (x i)*X^n,?_⟩
      rw [←C_mul_X_pow_eq_monomial]
      simp only [Rep,map_sum,map_mul,Finset.sum_mul,ap,
        Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,Function.comp_apply]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro x hx i
    ext n
    rw [Polynomial.coeff_zero]
    have hv : Rep f e (fun j => (x j).coeff n) = 0 := by
      simpa only [Rep,finsetSum_coeff,coeff_mul_C,ap,coeff_map,
        Function.comp_apply,Polynomial.coeff_zero] using congrArg (fun P : A[X] => P.coeff n) hx
    exact hi _ hv i

lemma ff_expand_poly (hp : 0 < p) : FullFree (Polynomial.expand A p).toRingHom := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  let e := fun i : Fin p => (X : A[X])^(i:ℕ)
  apply ff_mk _ e
  · intro y
    induction y using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨_,(rep_add _ x y).symm⟩
    | monomial n a =>
      let i : Fin p := ⟨n%p,Nat.mod_lt n hp⟩
      refine ⟨fun j => if j=i then C a*X^(n/p) else 0,?_⟩
      unfold Rep
      rw [Finset.sum_eq_single i]
      · simp only [if_true,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_mul,expand_C,
          map_pow,expand_X,e,←pow_mul,mul_assoc,←pow_add]
        rw [show p * (n/p) + i.val = n from (Nat.div_add_mod n p),C_mul_X_pow_eq_monomial]
      · intro j _ hj
        simp [hj]
      · simp
  · intro x hx i
    ext n
    have he := congrArg (fun P : A[X] => P.coeff (n*p+i.val)) hx
    simp only [Rep,finsetSum_coeff,Polynomial.coeff_zero] at he
    rw [Finset.sum_eq_single i] at he
    · change ((expand A p (x i))*X^(i:ℕ)).coeff _ = 0 at he
      rwa [coeff_mul_X_pow,coeff_expand_mul hp,←Polynomial.coeff_zero (R:=A) n] at he
    · intro j _ hj
      change ((expand A p (x j))*X^(j:ℕ)).coeff _ = 0
      rw [coeff_mul_X_pow',coeff_expand hp]
      split_ifs with h hd
      · obtain ⟨w,hw⟩ := hd
        have eq : n*p+i.val = w*p+j.val := by rw [mul_comm w,←hw,Nat.sub_add_cancel h]
        have hm := congrArg (fun k => k % p) eq
        simp only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] at hm
        exact (hj (Fin.ext hm.symm)).elim
      all_goals rfl
    · simp

lemma ff_frobPolyMap (hf : FullFree f) (hp : Nat.Prime p) :
    FullFree (frobPolyMap p f) := ff_comp (ff_expand_poly hp.pos) (ff_poly_map hf)
end FFPoly

section PrimeTower
open Polynomial
variable {A : Type*} [CommRing A] {p : ℕ} {f : A →+* A}
namespace PrimeTower
noncomputable section
def rel (A : Type*) [CommRing A] (p n : ℕ) : A[X] := X^(p^(n+1)) - (p:A[X])
abbrev J (A : Type*) [CommRing A] (p n : ℕ) := Ideal.span {rel A p n}
abbrev R (A : Type*) [CommRing A] (p n : ℕ) := A[X] ⧸ J A p n
abbrev q (A : Type*) [CommRing A] (p n : ℕ) := iq (J A p n)

lemma start [Nontrivial A] (hp : Nat.Prime p) (n : ℕ) : FullFree ((q A p n).comp C) := by
  apply ff_target
  have he : rel A p n = X^(p^(n+1)) - C (p:A) := by rw [rel,map_natCast]
  have hm : (rel A p n).Monic := he.symm ▸ monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero)
  have hn : 0 < (rel A p n).natDegree := by rw [he,natDegree_X_pow_sub_C]; exact pow_pos hp.pos _
  simpa only [plusRel,Ideal.map_bot,bot_sup_eq] using based_monic ⊥ hm hn

lemma root (n : ℕ) : (q A p n X)^(p^(n+1)) = (p:R A p n) := by
  rw [←map_pow,←map_natCast (q A p n),Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma phi_X : frobPolyMap p f X = X^p := by
  change expand A p (X.map f) = _
  rw [map_X,expand_X]

lemma rel_map (n : ℕ) : frobPolyMap p f (rel A p n) = rel A p (n+1) := by
  rw [rel,map_sub,map_pow,phi_X,←pow_mul,←pow_succ',map_natCast,rel]

def move (a b : A) (f : A →+* A) (he : f a = b) :
    A ⧸ Ideal.span {a} →+* A ⧸ Ideal.span {b} :=
  Ideal.Quotient.lift _ ((iq (Ideal.span {b})).comp f) (by
    intro x hx
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,←he]
    exact map_dvd f (Ideal.mem_span_singleton.mp hx))

def step (p : ℕ) (f : A →+* A) (n : ℕ) : R A p n →+* R A p (n+1) :=
  move _ _ (frobPolyMap p f) (rel_map n)

lemma step_apply (n : ℕ) (x : A[X]) :
    step p f n (q A p n x) = q A p (n+1) (frobPolyMap p f x) := rfl

lemma step_ff (hp : Nat.Prime p) (hf : FullFree f) (n : ℕ) :
    FullFree (step p f n) := by
  have hb := ff_mod (ff_frobPolyMap hf hp) (rel A p n)
  rw [rel_map] at hb
  exact ff_quot hb _ (step_apply _)

lemma step_F (hp : Nat.Prime p) (hm : ∀ x : A, Matched p f x x)
    (n : ℕ) (y : R A p n) : ∃ z, (p:R A p (n+1)) ∣ step p f n y - z^p := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : Matched p (frobPolyMap p f) x x := (matched_poly_iff hp _ _ _).mpr (fun _ => hm _)
  refine ⟨q A p (n+1) x,?_⟩
  have he := map_dvd (q A p (n+1)) h
  rwa [map_natCast,map_sub,map_pow] at he
end
end PrimeTower
end PrimeTower

section PrimeDetect
open Polynomial
variable {A : Type*} [CommRing A] {p : ℕ} {f : A →+* A}
namespace PrimeTower

lemma detect (hp : Nat.Prime p) (hf : FullFree f) (hm : ∀ x : A, Matched p f x x)
    (n : ℕ) (y : R A p n) (hy : (p:R A p n) ∣ y^p) :
    (q A p n X)^(p^n) ∣ y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  let u := q A p n
  let F := frobPolyMap p f
  have h : (p:A[X]) ∣ F x - x^p := (matched_poly_iff hp _ _ _).mpr (fun _ => hm _)
  have hd := map_dvd u h
  rw [map_natCast,map_sub,map_pow] at hd
  obtain ⟨z,hz⟩ := dvd_add hd hy
  rw [sub_add_cancel] at hz
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  let K : Ideal A[X] := Ideal.span {(p:A[X])} ⊔ Ideal.span {X^(p^n)}
  have kp : (p:A[X]) ∈ K := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have kx : (X:A[X])^(p^n) ∈ K := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have lp := Ideal.mem_map_of_mem F kp
  have lx := Ideal.mem_map_of_mem F kx
  dsimp only [F] at lp lx
  rw [map_natCast] at lp
  rw [map_pow,phi_X,←pow_mul,←pow_succ'] at lx
  have hle : J A p n ≤ K.map F :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.sub_mem _ lx lp)
  have hmem : F x - (p:A[X])*w ∈ J A p n := by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    change u _ = _
    rw [map_sub,map_mul,map_natCast,hz,sub_self]
  have hx : x ∈ K := by
    apply (ff_frobPolyMap hf hp).pure bot_le
    exact (sub_add_cancel _ _ : F x - (p:A[X])*w + (p:A[X])*w = F x) ▸
      Ideal.add_mem _ (hle hmem) (Ideal.mul_mem_right _ _ lp)
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hx
  change u X ^ (p^n) ∣ u x
  rw [←he,map_add]
  apply dvd_add
  · have hq := map_dvd u (Ideal.mem_span_singleton.mp ha)
    rw [map_natCast] at hq
    apply dvd_trans _ hq
    rw [←root n]
    exact pow_dvd_pow _ (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))
  · rw [←map_pow]
    exact map_dvd _ (Ideal.mem_span_singleton.mp hb)
end PrimeTower
end PrimeDetect

section FFLimit
universe v
variable {A B : Type v} [CommRing A] [CommRing B]
    {R : ℕ → Type v} [∀ n, CommRing (R n)] {t : ∀ n, R n →+* R (n+1)}
    {u : ∀ n, R n →+* B}

lemma ff_seqmap (h : ∀ n, FullFree (t n)) (i j : ℕ) (e : i ≤ j) :
    FullFree (seqMap R t i j e) := by
  induction j,e using Nat.le_induction with
  | base => rw [seqMap_refl];exact ff_equiv Function.bijective_id
  | succ j e ih => rw [seqMap_succ R t i j e]; exact ff_comp (h j) ih

lemma IsSeqLim.contract (h : IsSeqLim R t u) (hf : ∀ n, FullFree (t n)) (i : ℕ)
    (a x : R i) (hx : u i a ∣ u i x) : a ∣ x := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨j,y,rfl⟩ := h.2.1 b
  let m := max i j
  have hi : i ≤ m := le_max_left ..
  have hj : j ≤ m := le_max_right ..
  let s := seqMap R t i m hi
  let z := seqMap R t j m hj y
  have he : u m (s x - s a*z) = 0 := by
    unfold s z
    rw [map_sub,map_mul,h.1,h.1,h.1,hb,sub_self]
  obtain ⟨n,e,hn⟩ := h.2.2 m _ he
  rw [map_sub,map_mul,sub_eq_zero] at hn
  exact ff_contract (ff_seqmap hf _ _ hi) _ _ (ff_contract (ff_seqmap hf m n e) _ _ ⟨_,hn⟩)

lemma IsSeqLim.subset_range (h : IsSeqLim R t u) (s : Set B) (hs : s.Finite) :
    ∃ n, s ⊆ Set.range (u n) := by
  have hle (i j : ℕ) (e : i ≤ j) : Set.range (u i) ⊆ Set.range (u j) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,h.1 i j e a⟩
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨i,x,hx⟩ := h.2.1 a
    obtain ⟨j,hj⟩ := ih
    exact ⟨max i j,Set.insert_subset (hle _ _ (le_max_left _ _) ⟨x,hx.symm⟩)
      (hj.trans (hle _ _ (le_max_right _ _)))⟩

lemma IsSeqLim.pieces (h : IsSeqLim R t u) (hf : ∀ n, FullFree (t n)) {i : A →+* R 0}
    (hi : FullFree i) (p : ℕ) : letI := ((u 0).comp i).toAlgebra; FinitePieces A B p := by
  letI := ((u 0).comp i).toAlgebra
  intro k s hs
  obtain ⟨n,hn⟩ := h.subset_range s hs
  let j := (seqMap R t 0 n (Nat.zero_le _)).comp i
  letI := j.toAlgebra
  let f : R n →ₐ[A] B := ⟨u n,fun a => h.1 0 n (Nat.zero_le _) (i a)⟩
  refine ⟨R n,inferInstance,inferInstance,f,hn,?_,?_⟩
  · have h0 := ff_mod (ff_comp (ff_seqmap hf 0 n (Nat.zero_le _)) hi) ((p:A)^k)
    rw [map_pow,map_natCast] at h0
    exact h0
  · intro x hx
    apply h.contract hf n
    rw [map_pow,map_natCast]
    exact hx
end FFLimit

section TowerLimit
universe v
variable {A B : Type v} [CommRing A] [CommRing B]
    {R : ℕ → Type v} [∀ n, CommRing (R n)] {t : ∀ n, R n →+* R (n+1)}
    {u : ∀ n, R n →+* B} {p : ℕ}

lemma IsSeqLim.inj_of_free (h : IsSeqLim R t u) (hf : ∀ n, FullFree (t n)) (n : ℕ) :
    Function.Injective (u n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact zero_dvd_iff.mp (h.contract hf n 0 x (by rw [hx];exact dvd_zero _))

lemma IsSeqLim.frame (h : IsSeqLim R t u) (hp : Nat.Prime p)
    (hf : ∀ n, FullFree (t n)) (hr : ∀ n, ∀ x : R n, (p:R n)*x=0 → x=0)
    (v : ∀ n, R n) (hv : ∀ n, (v n)^(p^(n+1)) = (p:R n))
    (hs : ∀ n, t n (v n) = v (n+1)^p)
    (hF : ∀ n, ∀ y, ∃ z, (p:R (n+1)) ∣ t n y - z^p)
    (hd : ∀ n, ∀ y : R n, (p:R n) ∣ y^p → v n^(p^n) ∣ y) :
    FrobFrame p (u 0 (v 0)) (RingHom.id B) ∧ Nonempty (SmallRoots p (u 0 (v 0))) := by
  let w := fun n => u n (v n)
  have hw (n : ℕ) : w n^(p^n) = w 0 := by
    induction n with
    | zero => rw [pow_zero,pow_one]
    | succ n ih =>
      rw [pow_succ',pow_mul]
      have : w (n+1)^p = w n := by unfold w;rw [←map_pow,←hs,h.succ]
      rw [this,ih]
  have hrw (n : ℕ) : w n^(p^(n+1)) = (p:B) := by
    unfold w
    rw [←map_pow,hv,map_natCast]
  have e : w 0^p = (p:B) := by simpa using hrw 0
  refine ⟨⟨hp,e,?_,?_,fun y => ⟨y^p,by simp [Matched]⟩,fun _ hh => hh,?_⟩,
    ⟨fun n => w (n+1),fun n => hrw (n+1),?_⟩⟩
  · have hr' (x : B) (hx : (p:B)*x=0) : x=0 := by
      obtain ⟨n,a,rfl⟩ := h.2.1 x
      have he : (p:R n)*a=0 := h.inj_of_free hf n (by rw [map_mul,map_natCast,hx,map_zero])
      rw [hr _ _ he,map_zero]
    intro x y hxy
    apply sub_eq_zero.mp
    apply hr'
    change w 0 * x = w 0 * y at hxy
    rw [←e,←Nat.sub_add_cancel hp.one_le,pow_succ,mul_assoc,mul_sub,hxy,sub_self,mul_zero]
  · intro y
    obtain ⟨n,x,rfl⟩ := h.2.1 y
    obtain ⟨z,hz⟩ := hF n x
    have he := map_dvd (u (n+1)) hz
    rw [map_natCast,map_sub,h.succ,map_pow] at he
    exact ⟨_,he⟩
  · intro y hy
    obtain ⟨n,x,rfl⟩ := h.2.1 y
    have he := hd n x (h.contract hf n _ _ (by rw [map_natCast,map_pow];exact hy))
    have hv' := map_dvd (u n) he
    rw [map_pow,show u n (v n)^(p^n) = w 0 from hw n] at hv'
    exact hv'
  · intro n
    change w (n+1)^2 ∣ w 0
    rw [←hw (n+1)]
    exact pow_dvd_pow _ (hp.two_le.trans (Nat.le_self_pow (by omega : n+1≠0) _))
end TowerLimit

section TowerPackage
open Polynomial
universe v
variable {A : Type v} [CommRing A] [IsDomain A] {f : A →+* A} {p : ℕ}
namespace PrimeTower

theorem build (hp : Nat.Prime p) (hn : (p:A) ≠ 0)
    (hf : FullFree f) (hm : ∀ x : A, Matched p f x x) :
    ∃ (B : Type v) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra A B) (π : B),
      FrobFrame p π (RingHom.id B) ∧ Nonempty (SmallRoots p π) ∧ FinitePieces A B p := by
  obtain ⟨B,_,u,h⟩ := seq_limit_exists (R A p) (step p f)
  have hr (n : ℕ) : ∀ y : R A p n, (p:R A p n)*y=0 → y=0 := by
    have he := ff_reg (start (A:=A) hp n) (p:A) (fun _ hh => (mul_eq_zero.mp hh).resolve_left hn)
    rwa [map_natCast] at he
  have hs (n : ℕ) : step p f n (q A p n X) = q A p (n+1) X ^ p := by
    rw [step_apply,phi_X,map_pow]
  have hu := step_ff hp hf
  have ht := h.frame hp hu hr (fun n => q A p n X) root hs (step_F hp hm) (detect hp hf hm)
  have : Nontrivial (R A p 0) := (start hp 0).nontriv bot_ne_top
  exact ⟨B,inferInstance,Function.Injective.nontrivial (h.inj_of_free hu 0),
    ((u 0).comp ((q A p 0).comp C)).toAlgebra,_,ht.1,ht.2,h.pieces hu (start hp 0) p⟩
end PrimeTower
end TowerPackage

section ExpandFree
open MvPowerSeries
variable {σ : Type} [Finite σ] {A : Type*} [CommRing A] {p : ℕ}
noncomputable def exp_digit (i : σ → Fin p) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (i s).val)
lemma exp_digit_apply (i : σ → Fin p) (s : σ) : exp_digit i s = (i s).val := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun s => (i s).val)) s

lemma exp_decomp (hp : p ≠ 0) (n : σ →₀ ℕ) :
    ∃ (m : σ →₀ ℕ) (i : σ → Fin p), n = p • m + exp_digit i := by
  let m : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun s => n s/p)
  have he (s) : m s = n s/p :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun s => n s/p)) s
  refine ⟨m,fun s => ⟨n s%p,Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩,?_⟩
  ext s
  simpa only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,he,exp_digit_apply]
    using (Nat.div_add_mod (n s) p).symm

lemma ff_expand_mv (hp : p ≠ 0) :
    FullFree (expand (σ:=σ) (R:=A) p hp).toRingHom := by
  classical
  letI := Fintype.ofFinite σ
  have : NeZero p := ⟨hp⟩
  let E := (expand (σ:=σ) (R:=A) p hp).toRingHom
  let e := fun i : σ → Fin p => (monomial (exp_digit i) 1 : MvPowerSeries σ A)
  have key (x : (σ → Fin p) → MvPowerSeries σ A) (m : σ →₀ ℕ) (i : σ → Fin p) :
      coeff (p • m + exp_digit i) (Rep E e x) = coeff m (x i) := by
    rw [Rep,map_sum,Finset.sum_eq_single i]
    · change coeff _ (expand p hp (x i) * monomial (exp_digit i) 1) = _
      rw [coeff_add_mul_monomial,coeff_expand_smul,mul_one]
    · intro j _ hj
      change coeff _ (expand p hp (x j) * monomial (exp_digit j) 1) = 0
      rw [coeff_mul_monomial]
      split_ifs with h
      · have hd : ∃ s, ¬p ∣ (p • m + exp_digit i - exp_digit j) s := by
          by_contra! hh
          apply hj
          funext s
          apply Fin.ext
          have hs := h s
          obtain ⟨w,hw⟩ := hh s
          simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.tsub_apply,
            exp_digit_apply] at hs hw
          have eq : p*m s+(i s).val = p*w+(j s).val := by rw [←hw,Nat.sub_add_cancel hs]
          have he := congrArg (fun k => k % p) eq
          simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,
            Nat.mod_eq_of_lt (i s).isLt,Nat.mod_eq_of_lt (j s).isLt] at he
          exact he.symm
        obtain ⟨s,hs⟩ := hd
        rw [coeff_expand_of_not_dvd p hp _ hs,zero_mul]
      · rfl
    · simp
  apply ff_mk E e
  · intro y
    let x : (σ → Fin p) → MvPowerSeries σ A := fun i m => coeff (p • m + exp_digit i) y
    refine ⟨x,?_⟩
    ext n
    obtain ⟨m,i,rfl⟩ := exp_decomp hp n
    rw [key]
    rfl
  · intro x hx i
    ext m
    rw [←key x m i,hx,map_zero,map_zero]
end ExpandFree

section MVRing
open MvPowerSeries
variable {σ A k : Type*} [CommRing A] [Field k] {p : ℕ}
lemma mv_ker (e : A →+* k) (he : ∀ a : A, (p:A) ∣ a ↔ e a = 0)
    (x : MvPowerSeries σ A) : (p:MvPowerSeries σ A) ∣ x ↔ map e x = 0 := by
  constructor
  · intro hx
    have hd := map_dvd (map (σ:=σ) e) hx
    have hz : map (σ:=σ) e p = 0 := by
      rw [←map_natCast (C : A →+* MvPowerSeries σ A),map_C,(he _).mp dvd_rfl,map_zero]
    rw [hz] at hd
    exact zero_dvd_iff.mp hd
  · intro hx
    have hd (n : σ →₀ ℕ) : (p:A) ∣ coeff n x := by
      rw [he,←coeff_map,hx,map_zero]
    choose b hb using hd
    let y : MvPowerSeries σ A := fun n => b n
    refine ⟨y,?_⟩
    ext n
    rw [←map_natCast (C : A →+* MvPowerSeries σ A),coeff_C_mul]
    exact hb n

lemma mv_prime (e : A →+* k) (he : ∀ a : A, (p:A) ∣ a ↔ e a = 0)
    (hn : (p:A) ≠ 0) : Prime (p:MvPowerSeries σ A) := by
  have h0 : (p:MvPowerSeries σ A) ≠ 0 := by
    rw [←map_natCast (C : A →+* MvPowerSeries σ A)]
    exact (map_ne_zero_iff _ C_injective).mpr hn
  rw [←Ideal.span_singleton_prime h0]
  have eq : Ideal.span {(p:MvPowerSeries σ A)} = RingHom.ker (map (σ:=σ) e) := by
    ext
    rw [Ideal.mem_span_singleton,mv_ker e he,RingHom.mem_ker]
  rw [eq]
  letI := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  exact RingHom.ker_isPrime _

lemma mv_F (hp : Nat.Prime p) [CharP k p] (e : A →+* k) (he : ∀ a : A, (p:A) ∣ a ↔ e a = 0)
    (f : A ≃+* A) (hf : ∀ x, e (f x) = (e x)^p)
    (x : MvPowerSeries σ A) :
    Matched p ((map f.toRingHom).comp (expand p hp.ne_zero).toRingHom) x x := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : ExpChar k p := ExpChar.prime hp
  have hc : e.comp f.toRingHom = (frobenius k p).comp e := RingHom.ext hf
  rw [Matched,mv_ker e he,map_sub,sub_eq_zero,map_pow]
  change map e (map f.toRingHom (expand p hp.ne_zero x)) = _
  rw [←RingHom.comp_apply,←map_comp,hc,map_comp,RingHom.comp_apply,map_expand,
    map_frobenius_expand]

lemma ff_mv_equiv (f : A ≃+* A) : FullFree (map (σ:=σ) f.toRingHom) := by
  apply ff_equiv
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨map f.symm.toRingHom,?_,?_⟩
  · intro x;ext n;simp
  · intro x;ext n;simp
end MVRing

section MVCut
open MvPowerSeries IsLocalRing
variable {σ A : Type*} [Finite σ] [CommRing A]
noncomputable def mvCut (c : A) (e : σ → ℕ) (S : Set σ) : Ideal (MvPowerSeries σ A) :=
  Ideal.span {C c} ⊔ Ideal.span ((fun i => X i ^ e i) '' S)

lemma mvCut_iff (c : A) (e : σ → ℕ) (S : Set σ) (x : MvPowerSeries σ A) :
    x ∈ mvCut c e S ↔ ∀ n : σ →₀ ℕ, (∀ i ∈ S, n i < e i) → c ∣ coeff n x := by
  classical
  have hs := Set.toFinite S
  induction S,hs using Set.Finite.induction_on generalizing x with
  | empty =>
    simp only [mvCut,Set.image_empty,Ideal.span_empty,sup_bot_eq,Ideal.mem_span_singleton,
      Set.mem_empty_iff_false,false_implies,implies_true,true_implies]
    constructor
    · rintro ⟨y,rfl⟩ n
      rw [coeff_C_mul];exact dvd_mul_right _ _
    · intro h
      choose b hb using h
      let z : MvPowerSeries σ A := fun n => b n
      refine ⟨z,?_⟩
      ext n
      rw [coeff_C_mul]
      exact hb n
  | @insert i S _ _ ih =>
    have eq : mvCut c e (insert i S) =
        Ideal.span {(X i : MvPowerSeries σ A)^e i} ⊔ mvCut c e S := by
      rw [mvCut,Set.image_insert_eq,Ideal.span_insert,mvCut,sup_left_comm]
    rw [eq]
    constructor
    · intro h n hn
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
      rw [map_add,X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp ha) n (hn _ (Set.mem_insert _ _)),
        zero_add]
      exact (ih b).mp hb n (fun j hj => hn j (Set.mem_insert_of_mem _ hj))
    · intro h
      let y : MvPowerSeries σ A := fun n => if n i < e i then coeff n x else 0
      have hy (n) : coeff n y = if n i < e i then coeff n x else 0 := rfl
      refine Submodule.mem_sup.mpr ⟨x-y,Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr ?_),
        y,(ih y).mpr ?_,sub_add_cancel ..⟩
      · intro n hn;rw [map_sub,hy,if_pos hn,sub_self]
      · intro n hn
        rw [hy]
        split_ifs with hi
        · apply h
          rintro j (rfl|hj)
          · exact hi
          · exact hn _ hj
        · exact dvd_zero _

lemma mv_axes_max [IsLocalRing A] {a : A} (ha : Ideal.span {a} = maximalIdeal A) :
    Ideal.span {C a} ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ A)) =
      maximalIdeal (MvPowerSeries σ A) := by
  have he : mvCut a (fun _ : σ => 1) Set.univ = Ideal.span {C a} ⊔
      Ideal.span (Set.range (X : σ → MvPowerSeries σ A)) := by simp [mvCut]
  rw [←he]
  ext x
  rw [mvCut_iff]
  have h0 : x ∈ maximalIdeal _ ↔ a ∣ coeff 0 x := by
    rw [coeff_zero_eq_constantCoeff_apply,←Ideal.mem_span_singleton,ha]
    exact not_congr isUnit_iff_constantCoeff
  rw [h0]
  constructor
  · intro h;exact h 0 (by simp)
  · intro h n hn
    have hz : n=0 := by ext i;exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hn i trivial))
    rwa [hz]
end MVCut

section MVBox
open MvPowerSeries
variable {d : ℕ} {A : Type*} [CommRing A]
noncomputable abbrev baseAxes (a : A) (d : ℕ) : Fin (d+1) → MvPowerSeries (Fin d) A :=
  Fin.cons (C a) X
lemma mv_away_zero (a : A) (e : Fin (d+1) → ℕ) :
    away (baseAxes a d) e 0 = mvCut 0 (fun i : Fin d => e i.succ) Set.univ := by
  rw [away,mvCut,map_zero,Ideal.span_singleton_eq_bot.mpr rfl,bot_sup_eq]
  congr 1
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => exact ⟨j,trivial,by simp [baseAxes]⟩
  · rintro ⟨j,_,rfl⟩
    exact ⟨j.succ,Fin.succ_ne_zero j,by simp [baseAxes]⟩
lemma mv_away_succ (a : A) (e : Fin (d+1) → ℕ) (i : Fin d) :
    away (baseAxes a d) e i.succ = mvCut (a^e 0) (fun j : Fin d => e j.succ) {j | j≠i} := by
  rw [away,mvCut,map_pow,←Ideal.span_union]
  congr 1
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    cases j using Fin.cases with
    | zero => left;simp [baseAxes]
    | succ j =>
      exact Or.inr ⟨j,fun he => hj (congrArg Fin.succ he),by simp [baseAxes]⟩
  · rintro (h|⟨j,hj,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨0,(Fin.succ_ne_zero _).symm,by simp [baseAxes]⟩
    · exact ⟨j.succ,fun he => hj (Fin.succ_injective _ he),by simp [baseAxes]⟩

lemma base_strong [IsDomain A] {a : A} (ha : a ≠ 0) : StrongBox (baseAxes a d) := by
  intro e _ i z hz
  cases i using Fin.cases with
  | zero =>
    rw [mv_away_zero,mvCut_iff] at hz ⊢
    intro n hn
    have hd := hz n hn
    rw [baseAxes,Fin.cons_zero,coeff_C_mul,zero_dvd_iff] at hd
    exact zero_dvd_iff.mpr ((mul_eq_zero.mp hd).resolve_left ha)
  | succ i =>
    rw [mv_away_succ,mvCut_iff] at hz ⊢
    intro n hn
    have hd := hz (Finsupp.single i 1+n) (by
      intro j hj
      simpa [Finsupp.single_eq_of_ne (show j ≠ i from hj)] using hn j hj)
    rw [baseAxes,Fin.cons_succ,X,coeff_add_monomial_mul,one_mul] at hd
    exact hd
end MVBox

section AlmostNormal
open scoped nonZeroDivisors
variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {f : A →+* B}

def AlmostOver (f : A →+* B) (z : B) : Prop :=
  ∃ c : A, c ≠ 0 ∧ ∀ n : ℕ, ∃ x : A, f x = f c*z^n

lemma almost_iff (z : B) : AlmostOver f z ↔ (letI := f.toAlgebra;IsAlmostIntegral A z) := by
  letI := f.toAlgebra
  simp only [AlmostOver,IsAlmostIntegral,mem_nonZeroDivisors_iff_ne_zero,Algebra.smul_def]
  rfl

lemma AlmostOver.minus {z : B} (hz : AlmostOver f z) (x : A) : AlmostOver f (z-f x) := by
  letI := f.toAlgebra
  apply (almost_iff _).mpr
  exact (completeIntegralClosure A B).sub_mem ((almost_iff _).mp hz)
    ((completeIntegralClosure A B).algebraMap_mem x)

lemma normal_from_almost [IsNoetherianRing B] [IsIntegrallyClosed B]
    (hi : Function.Injective f) (h : ∀ z : B, AlmostOver f z → ∃ a, f a=z) :
    IsIntegrallyClosed A := by
  let L := FractionRing B
  let j := algebraMap B L
  have hj := IsFractionRing.injective B L
  let g := j.comp f
  have hg : Function.Injective g := hj.comp hi
  let F := IsFractionRing.lift hg (K:=FractionRing A)
  have he (a : A) : F (algebraMap A (FractionRing A) a) = j (f a) :=
    IsFractionRing.lift_algebraMap hg a
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro z hz
  obtain ⟨c,hc,hu⟩ := hz.isAlmostIntegral
  have hc' : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hx (n : ℕ) : ∃ x : A, j (f x) = j (f c)*(F z)^n := by
    obtain ⟨x,ht⟩ := hu n
    rw [Algebra.smul_def] at ht
    exact ⟨x,by rw [←he,ht,map_mul,map_pow,he]⟩
  have hal : IsAlmostIntegral B (F z) := by
    refine ⟨f c,mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff f hi).mpr hc'),?_⟩
    intro n
    obtain ⟨x,ht⟩ := hx n
    rw [Algebra.smul_def]
    exact ⟨_,ht⟩
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff L).mp ‹IsIntegrallyClosed B› hal.isIntegral
  obtain ⟨a,ha⟩ := h y ⟨c,hc',fun n => by
    obtain ⟨x,ht⟩ := hx n
    exact ⟨x,hj (by rw [map_mul,map_pow,hy];exact ht)⟩⟩
  exact ⟨a,F.injective (by rw [he,ha];exact hy)⟩
end AlmostNormal

section PSNormal
open PowerSeries
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] {f : A →+* K}

lemma shift_image (y : K⟦X⟧) (n : ℕ) (b : A⟦X⟧) (h : map f b = X^n*y) :
    ∃ a : A⟦X⟧, map f a = y := by
  refine ⟨mk (fun i => coeff (i+n) b),?_⟩
  ext i
  rw [coeff_map,coeff_mk,←coeff_map,h,mul_comm,coeff_mul_X_pow]

lemma almost_const {z : K⟦X⟧} (hz : AlmostOver (map f) z) :
    AlmostOver f (constantCoeff z) := by
  obtain ⟨b,hb,hu⟩ := hz
  have h0 : constantCoeff b.divXPowOrder ≠ 0 := by
    rw [←coeff_zero_eq_constantCoeff,coeff_divXPowOrder,zero_add]
    exact coeff_order hb
  refine ⟨_,h0,?_⟩
  intro n
  obtain ⟨a,ha⟩ := hu n
  have he : map f a = X^b.order.toNat*(map f b.divXPowOrder*z^n) := by
    rw [ha,←mul_assoc,←map_X f,←map_pow,←map_mul,X_pow_order_mul_divXPowOrder]
  obtain ⟨c,hc⟩ := shift_image _ _ _ he
  have eq (x : A⟦X⟧) : constantCoeff (map f x) = f (constantCoeff x) := by
    rw [←coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
  exact ⟨constantCoeff c,by rw [←eq,hc,map_mul,eq,map_pow]⟩

lemma almost_shift {z : K⟦X⟧} (hz : AlmostOver (map f) z)
    {a : A} (ha : f a = constantCoeff z) :
    AlmostOver (map f) (mk (fun i => coeff (i+1) z)) := by
  obtain ⟨b,hb,hu⟩ := hz.minus (C a)
  refine ⟨b,hb,?_⟩
  intro n
  obtain ⟨x,hx⟩ := hu n
  rw [map_C,ha,show z-C (constantCoeff z) = X * mk (fun i => coeff (i+1) z) from
    sub_eq_iff_eq_add.mpr (eq_X_mul_shift_add_const z),mul_pow,mul_left_comm] at hx
  exact shift_image _ _ _ hx

lemma ps_normal (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] : IsIntegrallyClosed A⟦X⟧ := by
  let K := FractionRing A
  let f := algebraMap A K
  apply normal_from_almost (map_injective f (IsFractionRing.injective A K))
  have he (z : K⟦X⟧) (hz : AlmostOver (map f) z) : ∃ x : A, f x = constantCoeff z := by
    have hi : IsAlmostIntegral A (constantCoeff z) := by
      obtain ⟨b,hb,hu⟩ := almost_const hz
      exact ⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr hb,fun n => by rw [Algebra.smul_def];exact hu n⟩
    exact (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed A› hi.isIntegral
  have hn (n : ℕ) (z : K⟦X⟧) (hz : AlmostOver (map f) z) : ∃ x : A, f x = coeff n z := by
    induction n generalizing z with
    | zero => rw [coeff_zero_eq_constantCoeff];exact he z hz
    | succ n ih =>
      obtain ⟨a,ha⟩ := he z hz
      simpa only [coeff_mk] using ih _ (almost_shift hz ha)
  intro z hz
  choose x hx using fun n => hn n z hz
  exact ⟨mk x,by ext n;rw [coeff_map,coeff_mk,hx]⟩

lemma mv_normal (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (n : ℕ) : IsIntegrallyClosed (MvPowerSeries (Fin n) A) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPowerSeries.isEmptyEquiv (Fin 0) A).symm.toRingEquiv
  | succ n ih =>
    let B := MvPowerSeries (Fin n) A
    have : IsDomain B := NoZeroDivisors.to_isDomain _
    have : IsIntegrallyClosed B⟦X⟧ := ps_normal B
    let E := (MvPowerSeries.renameEquiv A (finSuccEquiv n)).trans
      (MvPowerSeries.optionEquivLeft (Fin n) A)
    exact IsIntegrallyClosed.of_equiv E.symm.toRingEquiv
end PSNormal

section SubComplete
open IsLocalRing
variable {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B]

lemma complete_subideal (J : Ideal B) (le : J ≤ maximalIdeal B) : IsAdicComplete J B := by
  have : IsHausdorff J B := IsHausdorff.of_le_jacobson J B
    (le.trans (maximalIdeal_le_jacobson _))
  have : IsPrecomplete J B := by
    constructor
    intro f h
    have hm : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD ((maximalIdeal B) ^ m • ⊤ : Ideal B)] := by
      intro m n hmn
      exact SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono le m)) (h hmn)
    obtain ⟨L,u⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal B) B) hm
    refine ⟨L,fun n => ?_⟩
    rw [←Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,SModEq.sub_mem]
    let g := Ideal.Quotient.mk (J ^ n)
    have : IsHausdorff (maximalIdeal B) (B ⧸ J ^ n) := IsHausdorff.of_le_jacobson _ _
      (maximalIdeal_le_jacobson _)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsHausdorff.haus' (I:=maximalIdeal B)
    intro k
    have e := h (Nat.le_add_right n k)
    have eh := u (n+k)
    rw [←Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,SModEq.sub_mem] at e eh
    have heq : g (f n-L) = g (f (n+k)-L) := by
      rw [map_sub,map_sub,show g (f n) = g (f (n+k)) from Ideal.Quotient.eq.mpr e]
    rw [heq,SModEq.zero]
    have hh := Ideal.pow_le_pow_right (I:=maximalIdeal B) (Nat.le_add_left k n) eh
    simpa only [Algebra.smul_def,mul_one] using! Submodule.smul_mem_smul hh (Submodule.mem_top (R:=B) (x:=(1:B ⧸ J ^ n)))
  exact IsAdicComplete.mk
end SubComplete
section PsOpen
open IsLocalRing AdicCompletion
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B]
lemma ps_hom_sub {d : ℕ} (s : A →+* B) (y : Fin d → B)
    (hy : Ideal.span (Set.range y) ≤ maximalIdeal B) :
    ∃ g : MvPowerSeries (Fin d) A →+* B,
      (∀ i, g (MvPowerSeries.X i) = y i) ∧ (∀ a, g (MvPowerSeries.C a) = s a) := by
  let J := Ideal.span (Set.range y)
  have : IsAdicComplete J B := complete_subideal _ hy
  let X := MvPolynomial.idealOfVars (Fin d) A
  let P := MvPolynomial (Fin d) A
  let f : P →+* B := MvPolynomial.eval₂Hom s y
  have he : X.map f = J := by
    have u : f ∘ MvPolynomial.X = y := funext (MvPolynomial.eval₂Hom_X' s y)
    rw [show X = Ideal.span (Set.range MvPolynomial.X) from rfl,Ideal.map_span,←Set.range_comp,u]
  obtain ⟨F,hF⟩ := completed_hom f X J he
  let E := MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) A
  let G := (ofAlgEquiv J).symm.toAlgHom.toRingHom.comp (F.comp E.toAlgHom.toRingHom)
  have hG (p : MvPolynomial (Fin d) A) : G p = f p := by
    change (ofAlgEquiv J).symm (F (MvPowerSeries.toAdicCompletion _ _ p)) = _
    rw [MvPowerSeries.toAdicCompletion_coe]
    change (ofAlgEquiv J).symm ((F.comp (algebraMap P _)) p) = _
    rw [hF,RingHom.comp_apply,AdicCompletion.algebraMap_apply,Algebra.algebraMap_self_apply,
      ofAlgEquiv_symm_of]
  refine ⟨G,fun i => ?_,fun a => ?_⟩
  · rw [← MvPolynomial.coe_X,hG];exact MvPolynomial.eval₂Hom_X' s y i
  · rw [← MvPolynomial.coe_C,hG];exact MvPolynomial.eval₂Hom_C s y a
end PsOpen

section FinSub
open IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] {p : ℕ}
lemma ps_quot_finite (s : A →+* B) (hs : Function.Surjective ((residue B).comp s))
    [IsPrecomplete (Ideal.span {(p:A)}) A] (J : Ideal B)
    (hj : (Ideal.span {(p:B)} ⊔ J).radical = maximalIdeal B) :
    ((Ideal.Quotient.mk J).comp s).Finite := by
  have le : J ≤ maximalIdeal B :=
    le_sup_right.trans (Ideal.le_radical.trans hj.le)
  have : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top le
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr this
  let q := Ideal.Quotient.mk J
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalRing (B ⧸ J) := IsLocalRing.of_surjective' q hq
  apply finite_of_primary _ (Ideal.span {(p:A)})
  · rw [←map_maximalIdeal_of_surjective q hq,←hj,Ideal.map_radical_of_surjective hq
        (by rw [Ideal.mk_ker];exact le_sup_right),Ideal.map_sup,Ideal.map_quotient_self,
        sup_bot_eq,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.map_span,
        Set.image_singleton,map_natCast]
  · intro x
    obtain ⟨b,rfl⟩ := residue_surjective x
    obtain ⟨y,rfl⟩ := hq b
    obtain ⟨a,ha⟩ := hs (residue B y)
    refine ⟨a,?_⟩
    change residue (B ⧸ J) (q (s a)) = _
    apply Ideal.Quotient.eq.mpr
    rw [←map_sub,←map_maximalIdeal_of_surjective q hq]
    exact Ideal.mem_map_of_mem q (Ideal.Quotient.eq.mp ha)

lemma ps_mixed_finite {d : ℕ} (s : A →+* B) (hs : Function.Surjective ((residue B).comp s))
    [IsPrecomplete (Ideal.span {(p:A)}) A] (y : Fin d → B)
    (hy : (Ideal.span {(p:B)} ⊔ Ideal.span (Set.range y)).radical = maximalIdeal B) :
    ∃ g : MvPowerSeries (Fin d) A →+* B, g.Finite ∧
      (∀ i, g (MvPowerSeries.X i) = y i) := by
  have le : Ideal.span (Set.range y) ≤ maximalIdeal B :=
    le_sup_right.trans (Ideal.le_radical.trans hy.le)
  obtain ⟨g,hg,hc⟩ := ps_hom_sub s y le
  refine ⟨g,?_,hg⟩
  let P := MvPowerSeries (Fin d) A
  let V : Ideal P := Ideal.span (Set.range MvPowerSeries.X)
  letI := g.toAlgebra
  let J := V.map g
  have he : J = Ideal.span (Set.range y) := by
    unfold J
    rw [show V = Ideal.span (Set.range MvPowerSeries.X) from rfl,
      Ideal.map_span,←Set.range_comp,show g ∘ MvPowerSeries.X = y from funext hg]
  have hq : ((Ideal.Quotient.mk J).comp g).Finite := by
    apply RingHom.Finite.of_comp_finite (f:=MvPowerSeries.C)
    rw [RingHom.comp_assoc,show g.comp MvPowerSeries.C = s from RingHom.ext hc]
    exact ps_quot_finite s hs J (p:=p) (by rwa [he])
  have ht : Module.Finite P (B ⧸ J) := (RingHom.finite_algebraMap).mp hq
  have : IsHausdorff V B := IsHausdorff.map_algebraMap_iff.mp
    (IsHausdorff.of_le_jacobson J B (he.le.trans (le.trans (maximalIdeal_le_jacobson _))))
  have : Module.Finite P (B ⧸ J.restrictScalars P) := ht
  exact finite_lift V B (J.restrictScalars P) (Ideal.smul_top_eq_map V).symm
end FinSub

section CohenGhost
open IsLocalRing AdicCompletion
open WittVector
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsLocalRing A]

lemma ghost_small (hm : (p:A) ∈ maximalIdeal A) (n : ℕ) (x : WittVector p A)
    (hx : WittVector.map (residue A) x = 0) : ghostComponent n x ∈ maximalIdeal A ^ (n+1) := by
  rw [WittVector.map_eq_zero_iff] at hx
  rw [ghostComponent_apply,aeval_wittPolynomial]
  apply Ideal.sum_mem
  intro i hi
  have le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hh : x.coeff i ∈ maximalIdeal A := Ideal.Quotient.eq_zero_iff_mem.mp (hx i)
  have hn : n+1 ≤ i + p^(n-i) := by
    have ht : n-i < p^(n-i) := Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt
    omega
  apply Ideal.pow_le_pow_right hn
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hm _) (Ideal.pow_mem_pow hh _)

lemma ghost_stage (hm : (p:A) ∈ maximalIdeal A) (n : ℕ) :
    ∃ g : WittVector p (ResidueField A) →+* A ⧸ maximalIdeal A ^ n,
      ∀ x : WittVector p A, g (WittVector.map (residue A) x) =
        Ideal.Quotient.mk _ (ghostComponent n x) := by
  let f := WittVector.map (p:=p) (residue A)
  let j := (Ideal.Quotient.mk (maximalIdeal A ^ n)).comp (ghostComponent (p:=p) n)
  have hs : Function.Surjective f := WittVector.map_surjective _ residue_surjective
  have hk : RingHom.ker f ≤ RingHom.ker j := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_le_pow_right (Nat.le_succ n) (ghost_small hm n x hx))
  exact ⟨RingHom.liftOfSurjective f hs ⟨j,hk⟩,fun _ => RingHom.liftOfSurjective_comp_apply ..⟩
end CohenGhost

section WittLift
open IsLocalRing AdicCompletion WittVector
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharP (ResidueField A) p] [PerfectRing (ResidueField A) p]

lemma witt_lift (hm : (p:A) ∈ maximalIdeal A) :
    ∃ s : WittVector p (ResidueField A) →+* A, Function.Surjective ((residue A).comp s) := by
  let k := ResidueField A
  let I := maximalIdeal A
  let F := WittVector.frobeniusEquiv p k
  let w := WittVector.map (p:=p) (residue A)
  let r : ℕ → WittVector p k →+* WittVector p k :=
    Nat.rec (RingHom.id _) (fun _ v => F.symm.toRingHom.comp v)
  have hr (n) (x) : F (r (n+1) x) = r n x := F.apply_symm_apply _
  choose g hg using ghost_stage hm
  let u (n) := (g n).comp (r n)
  have hw (x : WittVector p A) : w (WittVector.frobenius x) = F (w x) :=
    (WittVector.frobenius_isPoly p).map _ x
  have sur : Function.Surjective w := WittVector.map_surjective _ residue_surjective
  have hu (n) (x) : Ideal.Quotient.factorPow I (Nat.le_succ n) (u (n+1) x) = u n x := by
    obtain ⟨y,hy⟩ := sur (r (n+1) x)
    have h0 : WittVector.map (residue A) (WittVector.frobenius y) = r n x :=
      (hw y).trans ((congrArg F hy).trans (hr n x))
    change Ideal.Quotient.factorPow I _ (g _ _) = g _ _
    rw [←h0,hg,ghostComponent_frobenius,←hy]
    exact congrArg (Ideal.Quotient.factorPow I _) (hg (n+1) y)
  have hc : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow I h).comp (u n) = u m := by
    intro m n h
    apply RingHom.ext
    intro x
    induction n,h using Nat.le_induction with
    | base =>
      rw [RingHom.comp_apply]
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u m x)
      rw [←ha];rfl
    | succ n h ih =>
      rw [←ih,RingHom.comp_apply]
      conv_rhs => rw [RingHom.comp_apply,←hu n]
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u (n+1) x)
      rw [←ha]
      rfl
  let v := AdicCompletion.liftRingHom I u hc
  let s := (ofAlgEquiv I).symm.toRingEquiv.toRingHom.comp v
  have hs (x) : of I A (s x) = v x := (ofAlgEquiv I).apply_symm_apply _
  have hres (x) : residue A (s x) = WittVector.constantCoeff x := by
    have he : Ideal.Quotient.mk (I^1) (s x) = u 1 x := by
      have h := congrArg (evalₐ I 1) (hs x)
      rw [evalₐ_of] at h
      exact h.trans (evalₐ_liftRingHom ..)
    obtain ⟨y,hy⟩ := sur (r 1 x)
    have h0 : WittVector.map (residue A) (WittVector.frobenius y) = x :=
      (hw y).trans ((congrArg F hy).trans (hr 0 x))
    change _ = g 1 (r 1 x) at he
    rw [←hy] at he
    have hm' := Ideal.Quotient.eq.mp (he.trans (hg 1 y))
    rw [pow_one,←ghostComponent_frobenius] at hm'
    conv_rhs => rw [←h0]
    have hgh (z : WittVector p A) : ghostComponent 0 z = z.coeff 0 := by
      simp [ghostComponent_apply,aeval_wittPolynomial]
    rw [hgh] at hm'
    exact Ideal.Quotient.eq.mpr hm'
  refine ⟨s,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := WittVector.constantCoeff_surjective p a
  exact ⟨x,hres _⟩
end WittLift

section MixedBase
open IsLocalRing MvPowerSeries
universe v
variable {p : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]

lemma witt_mx : Ideal.span {(p:WittVector p k)} = maximalIdeal _ :=
  ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)).symm

lemma witt_tower [CharZero (WittVector p k)] (d : ℕ) :
    let A := MvPowerSeries (Fin d) (WittVector p k)
    Prime (p:A) ∧ ∃ (B : Type v) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra A B) (π : B),
      FrobFrame p π (RingHom.id B) ∧ Nonempty (SmallRoots p π) ∧ FinitePieces A B p := by
  let R := WittVector p k
  let A := MvPowerSeries (Fin d) R
  let e : R →+* k := WittVector.constantCoeff
  have he (a : R) : (p:R) ∣ a ↔ e a=0 := by
    rw [←Ideal.mem_span_singleton,←WittVector.ker_constantCoeff,RingHom.mem_ker]
  have hp : Nat.Prime p := Fact.out
  have hpr : Prime (p:A) := mv_prime e he (Nat.cast_ne_zero.mpr hp.ne_zero)
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  let F := WittVector.frobeniusEquiv p k
  have hf (x : R) : e (F x) = e x^p := WittVector.coeff_frobenius_charP p x 0
  exact ⟨hpr,PrimeTower.build hp hpr.ne_zero
    (ff_comp (ff_mv_equiv F) (ff_expand_mv hp.ne_zero)) (mv_F hp e he F hf)⟩
end MixedBase

section WittLower
open IsLocalRing
universe v
variable {p : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
    {D : Type v} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] [CharZero D]

theorem mixed_coeff_lower {n t m : ℕ} (s : WittVector p k →+* D)
    (hs : Function.Surjective ((residue D).comp s)) (hp : (p:D) ∈ maximalIdeal D)
    (hd : ((n+2:ℕ):WithBot ℕ∞) ≤ ringKrullDim D) (x : Fin (n+2) → D) (hx : Params x)
    (ht : 0 < t) (hf : HasFiltration x t m) : t^(n+2) ≤ m := by
  let R := WittVector p k
  have : CharZero R := s.charZero
  have hn : (p:D) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  obtain ⟨y,hy⟩ := one_params (params_height hx) hp hn
  rw [span_cons_one] at hy
  obtain ⟨g,hg,hgy⟩ := ps_mixed_finite s hs y hy
  let A := MvPowerSeries (Fin (n+1)) R
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  have : CharZero A := g.charZero
  have : IsIntegrallyClosed A := mv_normal R _
  let z := baseAxes (p:R) (n+1)
  have hz : Params z := by
    rw [Params,show z = (Fin.cons (MvPowerSeries.C (p:R)) MvPowerSeries.X : Fin (n+2) → A) from rfl,
      span_cons_one,mv_axes_max witt_mx,(maximalIdeal.isMaximal _).isPrime.radical]
  have ha : ringKrullDim A ≤ ((n+2:ℕ):WithBot ℕ∞) := by
    rw [←maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr (params_height hz)
  have hi := integral_inj_aux g hg hd ha
  letI : Algebra A D := g.toAlgebra
  have : Module.Finite A D := hg
  have : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : Module.IsTorsionFree A D := FaithfulSMul.to_isTorsionFree _ _
  have hz0 : z 0 = (p:A) := map_natCast (MvPowerSeries.C : R →+* A) p
  have he : algebraMap A D ∘ z = (Fin.cons (p:D) y : Fin (n+2) → D) := by
    funext i
    change g (z i) = _
    cases i using Fin.cases with
    | zero => exact (congrArg g hz0).trans (map_natCast g p)
    | succ i => simp only [z,baseAxes,Fin.cons_succ,hgy]
  have hdz : Params (algebraMap A D ∘ z) := by rw [he,Params,span_cons_one];exact hy
  obtain ⟨hpr,B,_,_,_,π,H,⟨τ⟩,hb⟩ := witt_tower (k:=k) (p:=p) (n+1)
  exact normalized_lower H τ hb hpr z 0 hz0 hz hdz
    (base_strong (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)) hx ht hf
end WittLower

section MaximalLift
open IsLocalRing
variable {A B E : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [Nontrivial B]
    [Algebra A B] [Algebra.IsIntegral A B] [CommRing E] [Nontrivial E]
    [Algebra A E] [Algebra.IsIntegral A E]

lemma proper_fiber (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [Nontrivial B]
    [Algebra A B] [Algebra.IsIntegral A B] : (maximalIdeal A).map (algebraMap A B) ≠ ⊤ := by
  obtain ⟨Q,hQ⟩ := Ideal.exists_maximal B
  have h := eq_maximalIdeal (Ideal.IsMaximal.under A Q)
  exact ne_top_of_le_ne_top hQ.ne_top (Ideal.map_le_iff_le_comap.mpr h.ge)

lemma local_fiber (h : ((maximalIdeal A).map (algebraMap A B)).IsMaximal) : IsLocalRing B := by
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨_,h,?_⟩
  intro Q hQ
  have he := eq_maximalIdeal (Ideal.IsMaximal.under A Q)
  exact (h.eq_of_le hQ.ne_top (Ideal.map_le_iff_le_comap.mpr he.ge)).symm

lemma largest_lift (A E : Type*) [CommRing A] [IsLocalRing A] [CommRing E] [Nontrivial E]
    [Algebra A E] [Algebra.IsIntegral A E] :
    ∃ S : Subalgebra A E, ((maximalIdeal A).map (algebraMap A S)).IsMaximal ∧
      ∀ T : Subalgebra A E, S ≤ T → ((maximalIdeal A).map (algebraMap A T)).IsMaximal → T ≤ S := by
  let G := {S : Subalgebra A E | ((maximalIdeal A).map (algebraMap A S)).IsMaximal}
  have h0 : ⊥ ∈ G := by
    let S : Subalgebra A E := ⊥
    have hs : Function.Surjective (algebraMap A S) := by
      rintro ⟨x,hx⟩
      obtain ⟨a,ha⟩ := Algebra.mem_bot.mp hx
      exact ⟨a,Subtype.ext ha⟩
    exact (Ideal.map_eq_top_or_isMaximal_of_surjective _ hs
      (maximalIdeal.isMaximal A)).resolve_left (proper_fiber A S)
  suffices ∃ S, ⊥ ≤ S ∧ Maximal (fun x => x ∈ G) S by
    obtain ⟨S,_,hg,hm⟩ := this
    exact ⟨S,hg,fun T h hT => hm hT h⟩
  apply zorn_le_nonempty₀ G _ ⊥ h0
  intro c hc hd S hS
  have : Nonempty c := ⟨⟨S,hS⟩⟩
  let t : c → Subalgebra A E := fun i => i.val
  have ht : Directed (· ≤ ·) t := by
    intro i j
    obtain ⟨k,hk,h1,h2⟩ := hd.directedOn i.val i.property j.val j.property
    exact ⟨⟨k,hk⟩,h1,h2⟩
  let U := iSup t
  have : Algebra.IsIntegral A U := U.isIntegral_iff.mpr (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨U,?_,fun V hV => le_iSup t ⟨V,hV⟩⟩
  apply Ideal.isMaximal_iff.mpr
  refine ⟨(Ideal.ne_top_iff_one _).mp (proper_fiber A U),?_⟩
  intro Q x hQ hx hqx
  by_contra hne
  have hm : x.val ∈ (↑(iSup t) : Set E) := x.property
  rw [Subalgebra.coe_iSup_of_directed ht,Set.mem_iUnion] at hm
  obtain ⟨i,hi⟩ := hm
  let j := (Subalgebra.inclusion (le_iSup t i)).toRingHom
  let P := Q.comap j
  have hn : P ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr (fun h => hne (by
    change j 1 ∈ Q at h; rwa [map_one] at h))
  have he : j.comp (algebraMap A (t i)) = algebraMap A U := rfl
  have hh : ((maximalIdeal A).map (algebraMap A (t i))).IsMaximal := hc i.property
  have eq := hh.eq_of_le hn (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_map,he];exact hQ))
  have hi' : (⟨x.val,hi⟩ : t i) ∈ P := hqx
  rw [←eq] at hi'
  have hf := Ideal.mem_map_of_mem j hi'
  rw [Ideal.map_map,he] at hf
  exact hx hf
end MaximalLift

section RootFiber
open IsLocalRing Polynomial
variable {B E : Type*} [CommRing B] [IsLocalRing B] [CommRing E] [Algebra B E] {p : ℕ}
lemma root_fiber (hp : Nat.Prime p) {a : B}
    (hn : ∀ x : ResidueField B, x ^ p ≠ residue B a)
    (y : E) (hy : y^p = algebraMap B E a) :
    let T := Algebra.adjoin B ({y} : Set E)
    let J := (maximalIdeal B).map (algebraMap B T)
    J ≠ ⊤ → J.IsMaximal := by
  let T := Algebra.adjoin B ({y} : Set E)
  let J := (maximalIdeal B).map (algebraMap B T)
  change J ≠ ⊤ → J.IsMaximal
  intro hJ
  have : Nontrivial (T ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let q := Ideal.Quotient.mk J
  let z : T := ⟨y,Algebra.self_mem_adjoin_singleton B y⟩
  have hz : z^p = algebraMap B T a := Subtype.ext hy
  let j : ResidueField B →+* T ⧸ J := Ideal.Quotient.lift (maximalIdeal B)
    (q.comp (algebraMap B T)) (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ hx))
  let e := Polynomial.eval₂RingHom j (q z)
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hb := b.property
    change b.val ∈ Algebra.adjoin B ({y} : Set E) at hb
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨P,hP⟩ := hb
    have he : aeval z P = b := by
      apply Subtype.ext
      change T.val (aeval z P) = _
      rw [←Polynomial.aeval_algHom_apply]
      exact hP
    refine ⟨P.map (residue B),?_⟩
    change eval₂ j (q z) _ = q b
    rw [eval₂_map,←he,aeval_def,hom_eval₂]
    rfl
  have hm : (Ideal.span {X^p - C (residue B a)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (X_pow_sub_C_irreducible_of_prime hp hn)
  have he : Ideal.span {X^p - C (residue B a)} ≤ RingHom.ker e := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    change eval₂ j (q z) _ = _
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,←map_pow,hz,sub_eq_zero]
    rfl
  have hk : (RingHom.ker e).IsMaximal := (hm.eq_of_le (RingHom.ker_ne_top e) he) ▸ hm
  have hb : (⊥ : Ideal (T ⧸ J)).IsMaximal := by
    have h := Ideal.map_eq_top_or_isMaximal_of_surjective e hs hk
    rw [RingHom.ker_eq_comap_bot,Ideal.map_comap_of_surjective e hs] at h
    exact h.resolve_left bot_ne_top
  have hi := Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective
    (K:=(⊥:Ideal (T ⧸ J)))
  rw [←RingHom.ker_eq_comap_bot,Ideal.mk_ker] at hi
  exact hi
end RootFiber

section PerfectExtend
open IsLocalRing
universe v
variable {A E : Type v} [CommRing A] [IsLocalRing A] [CommRing E] [Nontrivial E]
    [Algebra A E] [Algebra.IsIntegral A E] {p : ℕ}
lemma pf_maximal (hp : Nat.Prime p) (hE : ∀ x : E, ∃ y, y^p=x)
    (S : Subalgebra A E) [IsLocalRing S] (he : (maximalIdeal A).map (algebraMap A S) = maximalIdeal S)
    (hm : ∀ T : Subalgebra A E, S ≤ T → ((maximalIdeal A).map (algebraMap A T)).IsMaximal → T ≤ S)
    (x : S) : ∃ z : S, z^p-x ∈ maximalIdeal S := by
  obtain ⟨y,hy⟩ := hE x
  by_contra! hn
  have hno : ∀ b : ResidueField S, b^p ≠ residue S x := by
    intro b
    obtain ⟨a,rfl⟩ := residue_surjective b
    rw [←map_pow]
    exact fun e => hn a (Ideal.Quotient.eq.mp e)
  let T := Algebra.adjoin S ({y} : Set E)
  let U := T.restrictScalars A
  have hu : S ≤ U := fun a ha => T.algebraMap_mem (⟨a,ha⟩ : S)
  have : Algebra.IsIntegral A U := U.isIntegral_iff.mpr (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hj : (maximalIdeal A).map (algebraMap A U) =
      (maximalIdeal S).map (algebraMap S T) := by
    rw [←he,Ideal.map_map]
    rfl
  have hJ : ((maximalIdeal A).map (algebraMap A U)).IsMaximal := by
    rw [hj]
    apply root_fiber hp hno y hy
    rw [←hj]
    exact proper_fiber A U
  have hs : y ∈ S := hm U hu hJ (Algebra.self_mem_adjoin_singleton S y)
  apply hn ⟨y,hs⟩
  rw [show (⟨y,hs⟩ : S)^p = x from Subtype.ext hy,sub_self]
  exact Ideal.zero_mem _

lemma pf_extension (A : Type v) [CommRing A] [IsDomain A] [IsLocalRing A]
    (hp : Nat.Prime p) :
    ∃ (B : Type v) (_ : CommRing B) (_ : IsDomain B) (_ : IsLocalRing B)
      (_ : Algebra A B) (_ : Algebra.IsIntegral A B),
      Function.Injective (algebraMap A B) ∧
      (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ∧
      ∀ x : B, ∃ y : B, y^p-x ∈ maximalIdeal B := by
  let K := FractionRing A
  let L := AlgebraicClosure K
  let E := integralClosure A L
  have hi : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hE (x : E) : ∃ y : E, y^p=x := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x:L) hp.pos
    have hi' : IsIntegral A y := IsIntegral.of_pow hp.pos (hy.symm ▸
      (show IsIntegral A (x:L) from x.property))
    exact ⟨⟨y,hi'⟩,Subtype.ext hy⟩
  obtain ⟨S,hs,hm⟩ := largest_lift A E
  have : Algebra.IsIntegral A S := S.isIntegral_iff.mpr (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : IsLocalRing S := local_fiber hs
  have he := eq_maximalIdeal hs
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_,he,
    pf_maximal hp hE S he hm⟩
  intro a b hab
  exact hi (congrArg (fun x : S => (x.val.val : L)) hab)
end PerfectExtend

section WittNoeth
open IsLocalRing AdicCompletion
variable {D R : Type*} [CommRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
    [CommRing R] [IsNoetherianRing R]

lemma coeff_complete_noeth (s : R →+* D) (hs : Function.Surjective ((residue D).comp s))
    (hfg : (maximalIdeal D).FG) : IsNoetherianRing D := by
  obtain ⟨t,ht⟩ := hfg
  let A := MvPolynomial t R
  let f : A →+* D := MvPolynomial.eval₂Hom s (fun i : t => i.val)
  let I := MvPolynomial.idealOfVars t R
  have he : I.map f = maximalIdeal D := by
    rw [show I = Ideal.span (Set.range MvPolynomial.X) from rfl,Ideal.map_span,←Set.range_comp]
    have h : f ∘ MvPolynomial.X = fun i : t => i.val :=
      funext (MvPolynomial.eval₂Hom_X' _ _)
    rw [h,Subtype.range_coe_subtype]
    exact ht
  obtain ⟨g,hg⟩ := completed_hom f I _ he
  let C := AdicCompletion I A
  let V := I.map (algebraMap A C)
  have : IsAdicComplete V C := isAdicComplete_self _ (MvPolynomial.idealOfVars_fg _ _)
  let j := (ofAlgEquiv (maximalIdeal D)).symm.toAlgHom.toRingHom.comp g
  have hj : j.comp (algebraMap A C) = f := by
    rw [RingHom.comp_assoc,hg]
    apply RingHom.ext
    intro x
    exact (ofAlgEquiv _).symm_apply_apply _
  have hv : V.map j = maximalIdeal D := by unfold V;rw [Ideal.map_map,hj,he]
  have : IsHausdorff (V.map j) D := by rw [hv];infer_instance
  have hu : Function.Surjective j := by
    apply surjective_of_mk_map_comp_surjective (I:=V)
    rw [hv]
    intro x
    obtain ⟨a,ha⟩ := hs x
    refine ⟨algebraMap A C (MvPolynomial.C a),?_⟩
    change residue D ((j.comp (algebraMap A C)) (MvPolynomial.C a)) = x
    rw [hj]
    unfold f
    rw [MvPolynomial.eval₂Hom_C]
    exact ha
  let E := MvPowerSeries.toAdicCompletionAlgEquiv t R
  exact isNoetherianRing_of_surjective _ _ (j.comp E.toAlgHom.toRingHom) (hu.comp E.surjective)
end WittNoeth

section PerfectComplete
open IsLocalRing AdicCompletion
variable {B : Type*} [CommRing B] [IsLocalRing B] {p : ℕ} [Fact p.Prime]

lemma completed_perfect (hfg : (maximalIdeal B).FG)
    (hr : ∀ x : B, ∃ y : B, y^p-x ∈ maximalIdeal B) :
    let C := AdicCompletion (maximalIdeal B) B
    letI := isLocalRing_of_fg hfg
    ∀ a : ResidueField C, ∃ b, b^p = a := by
  let C := AdicCompletion (maximalIdeal B) B
  letI := isLocalRing_of_fg hfg
  letI := algebraMap_isLocalHom_of_fg hfg
  let g := ResidueField.map (algebraMap B C)
  have hs : Function.Surjective g := (residueField_map_bijective_of_fg hfg).2
  change ∀ a : ResidueField C, ∃ b, b^p = a
  intro a
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨z,rfl⟩ := residue_surjective x
  obtain ⟨w,hw⟩ := hr z
  exact ⟨g (residue B w),by rw [←map_pow,←map_pow];exact congrArg g (Ideal.Quotient.eq.mpr hw)⟩

lemma completed_witt (hfg : (maximalIdeal B).FG)
    (hp : (p:B) ∈ maximalIdeal B)
    (hr : ∀ x : B, ∃ y : B, y^p-x ∈ maximalIdeal B) :
    let C := AdicCompletion (maximalIdeal B) B
    letI := isLocalRing_of_fg hfg
    letI : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
      rw [←map_natCast (residue C)]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [maximalIdeal_eq_map_of_fg hfg,←map_natCast (algebraMap B C)]
      exact Ideal.mem_map_of_mem _ hp)
    ∃ (_ : PerfectRing (ResidueField C) p) (s : WittVector p (ResidueField C) →+* C),
      Function.Surjective ((residue C).comp s) ∧ IsNoetherianRing C := by
  let C := AdicCompletion (maximalIdeal B) B
  letI := isLocalRing_of_fg hfg
  have : IsAdicComplete (maximalIdeal C) C := isAdicComplete_of_fg hfg
  have hm : (p:C) ∈ maximalIdeal C := by
    rw [maximalIdeal_eq_map_of_fg hfg,←map_natCast (algebraMap B C)]
    exact Ideal.mem_map_of_mem _ hp
  have : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [←map_natCast (residue C)];exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have ht : Function.Surjective (frobenius (ResidueField C) p) := completed_perfect hfg hr
  letI := PerfectRing.ofSurjective _ _ ht
  obtain ⟨s,hs⟩ := witt_lift hm
  exact ⟨inferInstance,s,hs,coeff_complete_noeth s hs (by
    rw [maximalIdeal_eq_map_of_fg hfg];exact hfg.map _)⟩
end PerfectComplete

section NakDescent
open IsLocalRing AdicCompletion

lemma completed_contract {B : Type*} [CommRing B] [IsLocalRing B]
    (hfg : (maximalIdeal B).FG) (J : Ideal B) (n : ℕ) :
    let C := AdicCompletion (maximalIdeal B) B
    let f := algebraMap B C
    (maximalIdeal B ^ n).map f ≤ J.map f → maximalIdeal B ^ n ≤ J := by
  let I := maximalIdeal B
  let C := AdicCompletion I B
  let f := algebraMap B C
  change (I ^ n).map f ≤ J.map f → I^n ≤ J
  intro he
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=I) (Ideal.FG.pow hfg)
    (maximalIdeal_le_jacobson _)
  let g := (evalₐ I (n+1)).toRingHom
  let q := Ideal.Quotient.mk (I^(n+1))
  have eq : g.comp f = q := by
    ext1 x
    exact evalₐ_of I (n+1) x
  have hh := Ideal.map_mono (f:=g) he
  rw [Ideal.map_map,Ideal.map_map,eq,Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,Ideal.mk_ker,pow_succ'] at hh
  rw [Ideal.smul_eq_mul]
  exact hh

lemma integral_radical {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.IsIntegral A B] (hi : Function.Injective (algebraMap A B))
    {I J : Ideal A} (h : I.map (algebraMap A B) ≤ J.map (algebraMap A B)) : I ≤ J.radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨hp,hP⟩
  obtain ⟨Q,_,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=B) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi] <;> exact bot_le)
  apply (Ideal.map_le_iff_le_comap.mp (h.trans
    (show J.map (algebraMap A B) ≤ Q from Ideal.map_le_iff_le_comap.mpr (hp.trans hq.ge)))).trans hq.le

end NakDescent
section DescendBasis
open IsLocalRing
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
lemma descend_params {R : Type*} [CommRing R] [IsLocalRing R] (f : R →+* A)
    (hf : (maximalIdeal R).map f = maximalIdeal A) (n k : ℕ) (I : Ideal A) (hi : I ≤ maximalIdeal A)
    (hd : (maximalIdeal A).height ≤ ((k+n:ℕ):ℕ∞))
    (hh : ∀ P : Ideal A, P.IsPrime → P ≠ maximalIdeal A → I ≤ P → (k:ℕ∞) ≤ P.height) :
    ∃ y : Fin n → R, (I ⊔ Ideal.span (Set.range (f ∘ y))).radical = maximalIdeal A := by
  induction n generalizing I k with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    rw [Set.range_eq_empty,Ideal.span_empty,sup_bot_eq]
    apply le_antisymm ((Ideal.radical_mono hi).trans (maximalIdeal.isMaximal A).isPrime.radical.le)
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨hp,hP⟩
    by_contra hn
    have hne : P ≠ maximalIdeal A := fun e => hn e.ge
    have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge
      (le_maximalIdeal hP.ne_top) hn)
    rw [Nat.add_zero] at hd
    have hu := (add_le_add_left (hh P hP hne hp) 1).trans (hlt.trans hd)
    exact (show ¬ (k:ℕ∞)+1 ≤ k by exact_mod_cast Nat.not_succ_le_self k) hu
  | succ n ih =>
    let S := I.minimalPrimes \ {maximalIdeal A}
    have hs : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).sdiff
    have ha : ¬ ((maximalIdeal R : Ideal R) : Set R) ⊆ ⋃ P ∈ S, (P.comap f : Set R) := by
      rw [Ideal.subset_union_prime_finite (f:=fun P => P.comap f) hs ⊥ ⊥ (fun i hi _ _ => hi.1.1.1.comap f)]
      rintro ⟨P,hP,hle⟩
      have hle := Ideal.map_le_iff_le_comap.mpr hle
      rw [hf] at hle
      exact hP.2 (show P = maximalIdeal A from le_antisymm (le_maximalIdeal hP.1.1.1.ne_top) hle)
    obtain ⟨a,ha,hav⟩ := Set.not_subset.mp ha
    have hstep (P : Ideal A) (hP : P.IsPrime) (hne : P ≠ maximalIdeal A)
        (hp : I ⊔ Ideal.span {f a} ≤ P) : ((k+1:ℕ):ℕ∞) ≤ P.height := by
      obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hp)
      have ne : Q ≠ maximalIdeal A := fun e =>
        hne (le_antisymm (le_maximalIdeal hP.ne_top) (e ▸ hqp))
      have : Q.IsPrime := hQ.1.1
      have hlt : Q < P := lt_of_le_of_ne hqp (fun e => hav
        (Set.mem_biUnion (show Q ∈ S from ⟨hQ,ne⟩)
          (show f a ∈ Q from e.symm ▸ hp (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))))
      rw [Nat.cast_succ]
      exact (add_le_add_left (hh Q this ne hQ.1.2) _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    have ha' : f a ∈ maximalIdeal A := hf ▸ Ideal.mem_map_of_mem f ha
    obtain ⟨y,hy⟩ := ih (k+1) _ (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr ha'))
      (by rwa [show k+1+n=k+n.succ by omega]) hstep
    have he : f ∘ (Fin.cons a y : Fin (n+1) → R) = (Fin.cons (f a) (f ∘ y) : Fin (n+1) → A) := by
      funext i
      cases i using Fin.cases <;> simp
    exact ⟨Fin.cons a y,by rw [he,span_cons_one,←sup_assoc];exact hy⟩
end DescendBasis

section TransferDimension
open IsLocalRing
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C] [IsNoetherianRing A] [IsNoetherianRing C]
    [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]

lemma dim_image (f : A →+* C) (hm : (maximalIdeal A).map f = maximalIdeal C)
    (hr : ∀ J : Ideal A, (J.map f).radical = maximalIdeal C → maximalIdeal A ≤ J.radical)
    {d : ℕ} (hd : ((d+1:ℕ):WithBot ℕ∞) ≤ ringKrullDim A) :
    ((d+1:ℕ):WithBot ℕ∞) ≤ ringKrullDim C := by
  rw [←maximalIdeal_height_eq_ringKrullDim] at hd ⊢
  by_contra! h
  have hlt : (maximalIdeal C).height < (↑(d+1:ℕ):ℕ∞) := WithBot.coe_lt_coe.mp h
  rw [Nat.cast_succ,ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at hlt
  obtain ⟨y,hy⟩ := descend_params f hm d 0 ⊥ bot_le (by simpa using hlt)
    (by intros;simp)
  rw [bot_sup_eq,Set.range_comp,←Ideal.map_span] at hy
  let J := Ideal.span (Set.range y)
  have hj : J ≠ ⊤ := by
    intro ht
    change (J.map f).radical = _ at hy
    rw [ht,Ideal.map_top,Ideal.radical_top] at hy
    exact (maximalIdeal.isMaximal C).ne_top hy.symm
  have he : J.radical = maximalIdeal A :=
    le_antisymm ((Ideal.radical_mono (le_maximalIdeal hj)).trans
      (maximalIdeal.isMaximal A).isPrime.radical.le) (hr J hy)
  have he' : ((d+1:ℕ):ℕ∞) ≤ d := (WithBot.coe_le_coe.mp hd).trans (params_height he)
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp he')

lemma lift_rad (hi : Function.Injective (algebraMap A B))
    (he : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (j : B →+* C) (hj : (maximalIdeal B).map j = maximalIdeal C)
    (hc : ∀ (J : Ideal B) (n : ℕ), (maximalIdeal B ^ n).map j ≤ J.map j →
      maximalIdeal B ^ n ≤ J) (J : Ideal A)
    (hr : (J.map (j.comp (algebraMap A B))).radical = maximalIdeal C) :
    maximalIdeal A ≤ J.radical := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr.ge (maximalIdeal C).fg_of_isNoetherianRing
  rw [←hj,←Ideal.map_pow,←Ideal.map_map] at hn
  have h := hc _ _ hn
  rw [←he,←Ideal.map_pow] at h
  have hs := Ideal.radical_mono (integral_radical hi h)
  rw [Ideal.radical_idem] at hs
  exact (show maximalIdeal A ≤ (maximalIdeal A ^ n).radical from
    fun x hx => ⟨n,Ideal.pow_mem_pow hx _⟩).trans hs
end TransferDimension

section LastMixed
open IsLocalRing
universe v
variable {p : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
    {D : Type v} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D]

theorem after_lift {n t m : ℕ} (s : WittVector p k →+* D)
    (hs : Function.Surjective ((residue D).comp s)) (hp : (p:D) ∈ maximalIdeal D)
    (hd : ((n+2:ℕ):WithBot ℕ∞) ≤ ringKrullDim D) (x : Fin (n+2) → D) (hx : Params x)
    (ht : 0 < t) (hf : HasFiltration x t m) : t^(n+2) ≤ m := by
  obtain ⟨c,hc⟩ := Order.le_krullDim_iff.mp hd
  let P := (c 0).asIdeal
  let f := Ideal.Quotient.mk P
  have hq : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalRing (D ⧸ P) := IsLocalRing.of_surjective' f hq
  have : IsAdicComplete (maximalIdeal (D ⧸ P)) (D ⧸ P) := complete_quot P
  have hr := rad_image x hx f hq
  have hdim := bottom_dim c c.strictMono
  conv_lhs at hdim => rw [hc]
  have hh := filtration_map x f hf
  rcases CharP.char_is_prime_or_zero (D ⧸ P) (ringChar (D ⧸ P)) with hP|hZ
  · exact (nonzero_case _ hr hdim ⟨_,hP.pos,ringChar.Nat.cast_ringChar⟩ ht).2 hh
  have : CharP (D ⧸ P) 0 := by rw [←hZ];infer_instance
  have : CharZero (D ⧸ P) := CharP.charP_to_charZero (D ⧸ P)
  have hsur : Function.Surjective ((residue (D ⧸ P)).comp (f.comp s)) := by
    intro z
    obtain ⟨a,rfl⟩ := residue_surjective z
    obtain ⟨b,rfl⟩ := hq a
    obtain ⟨v,hv⟩ := hs (residue D b)
    refine ⟨v,?_⟩
    change residue (D ⧸ P) (f (s v)) = _
    apply Ideal.Quotient.eq.mpr
    rw [←map_sub,←map_maximalIdeal_of_surjective f hq]
    exact Ideal.mem_map_of_mem f (Ideal.Quotient.eq.mp hv)
  have hm : (p:D ⧸ P) ∈ maximalIdeal (D ⧸ P) := by
    rw [←map_natCast f,←map_maximalIdeal_of_surjective f hq]
    exact Ideal.mem_map_of_mem f hp
  exact mixed_coeff_lower (f.comp s) hsur hm hdim _ hr ht hh
end LastMixed

section FinalPass
open IsLocalRing AdicCompletion
universe v
variable {p : ℕ} [Fact p.Prime]
    {A B : Type v} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra A B] [Algebra.IsIntegral A B]

theorem via_extension (hi : Function.Injective (algebraMap A B))
    (he : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hr : ∀ x : B, ∃ y : B, y^p-x ∈ maximalIdeal B)
    {n t m : ℕ} (hp : (p:A) ∈ maximalIdeal A)
    (hd : ((n+2:ℕ):WithBot ℕ∞) ≤ ringKrullDim A) (x : Fin (n+2) → A) (hx : Params x)
    (ht : 0 < t) (hf : HasFiltration x t m) : t^(n+2) ≤ m := by
  have hfg : (maximalIdeal B).FG := by rw [←he];exact (maximalIdeal A).fg_of_isNoetherianRing.map _
  let C := AdicCompletion (maximalIdeal B) B
  letI := isLocalRing_of_fg hfg
  have : IsAdicComplete (maximalIdeal C) C := isAdicComplete_of_fg hfg
  let j := algebraMap B C
  let f := j.comp (algebraMap A B)
  have hj : (maximalIdeal B).map j = maximalIdeal C := (maximalIdeal_eq_map_of_fg hfg).symm
  have hm : (maximalIdeal A).map f = maximalIdeal C := by
    unfold f;rw [←Ideal.map_map,he,hj]
  have hp' : (p:B) ∈ maximalIdeal B := by
    rw [←he,←map_natCast (algebraMap A B)]
    exact Ideal.mem_map_of_mem _ hp
  have hp'' : (p:C) ∈ maximalIdeal C := by rw [←hj,←map_natCast j];exact Ideal.mem_map_of_mem _ hp'
  have : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [←map_natCast (residue C)];exact Ideal.Quotient.eq_zero_iff_mem.mpr hp'')
  obtain ⟨_,s,hs,hN⟩ := completed_witt hfg hp' hr
  have hd' := dim_image f hm (lift_rad hi he j hj (completed_contract hfg)) hd
  have hx' : Params (f ∘ x) := by
    rw [Params,Set.range_comp,←Ideal.map_span]
    have hl : Ideal.map f (Ideal.span (Set.range x)) ≤ maximalIdeal C := by
      rw [←hm];exact Ideal.map_mono (Ideal.le_radical.trans hx.le)
    apply le_antisymm ((Ideal.radical_mono hl).trans (maximalIdeal.isMaximal C).isPrime.radical.le)
    rw [←hm]
    exact (Ideal.map_mono (f:=f) hx.ge).trans (Ideal.map_radical_le f)
  exact after_lift s hs hp'' hd' _ hx' ht (filtration_map x f hf)
end FinalPass

theorem qseq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} (x : Fin d → R) (hd : ringKrullDim R = (d : WithBot ℕ∞))
    (hr : (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R)
    (t : ℕ) (ht : 0 < t) : IsLeast {m : ℕ | HasFiltration x t m} (t ^ d) := by
  apply suffice_mixed x hd hr ht
  intro A _ _ _ _ _ _ y p hp hm he _ hdim hy m hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨B,_,_,_,_,_,hi,hb,hu⟩ := pf_extension A hp
  exact via_extension hi hb hu hm hdim y hy ht hf
end OMA.S_arxiv_2611_01439

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01439.main := by
  intro R _ _ _ d x hd hr t ht
  exact OMA.S_arxiv_2611_01439.qseq x hd hr t ht
