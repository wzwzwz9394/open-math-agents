import OMAStatements.S_mo_104842

namespace OMA.S_mo_104842

open SkewMonoidAlgebra Multiplicative

variable {K : Type} [Field K] [MulSemiringAction Z K]

lemma single_mem {S : Set ℤ} {n : ℤ} (hn : n ∈ S) (a : K) :
    (single (ofAdd n) a : Laurent K) ∈ supp K S := fun _ hm =>
  Finsupp.single_eq_of_ne fun h => hm (ofAdd.injective h ▸ hn)

lemma supp_induction {S : Set ℤ} {p : Laurent K → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ n ∈ S, ∀ a : K, p (single (ofAdd n) a))
    {x : Laurent K} (hx : x ∈ supp K S) : p x := by
  rw [← sum_single x, sum_def']
  exact Finset.sum_induction _ p hadd h0 fun g hg =>
    hs _ (not_imp_comm.1 (hx _) (mem_support_iff.1 hg)) _

lemma mul_mem {S T U : Set ℤ} {x y : Laurent K} (hx : x ∈ supp K S) (hy : y ∈ supp K T)
    (h : ∀ i ∈ S, ∀ j ∈ T, i + j ∈ U := by intro i hi j hj; simp at *; omega) :
    x * y ∈ supp K U := by
  refine supp_induction (p := fun x => x * y ∈ supp K U) (by simp)
    (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb) (fun i hi a => ?_) hx
  refine supp_induction (p := fun y => single (ofAdd i) a * y ∈ supp K U) (by simp)
    (fun c d hc hd => by rw [mul_add]; exact add_mem hc hd) (fun j hj b => ?_) hy
  rw [single_mul_single, ← ofAdd_add]
  exact single_mem (h i hi j hj) _

lemma tau_mem {S : Set ℤ} {n : ℤ} (hn : n ∈ S) : tau K n ∈ supp K S := single_mem hn 1

lemma supp_mono {S T : Set ℤ} {x : Laurent K} (hx : x ∈ supp K S)
    (h : S ⊆ T := by intro i hi; simp at *; omega) : x ∈ supp K T :=
  fun n hn => hx n fun hS => hn (h hS)

lemma supp_split {S T : Set ℤ} : supp K (S ∪ T) ≤ supp K S ⊔ supp K T := fun x hx =>
  supp_induction (p := (· ∈ supp K S ⊔ supp K T)) (zero_mem _) (fun _ _ => add_mem)
    (fun n hn a => Or.elim hn (fun h => Submodule.mem_sup_left (single_mem h a))
      fun h => Submodule.mem_sup_right (single_mem h a)) hx

lemma bdd {S : Set ℤ} {x : Laurent K} (hx : x ∈ supp K S) :
    ∃ n : ℕ, x ∈ supp K (Set.Icc (-n) n) :=
  supp_induction (p := fun x => ∃ n : ℕ, x ∈ supp K (Set.Icc (-n) n)) ⟨0, zero_mem _⟩
    (fun _ _ ⟨n, ha⟩ ⟨m, hb⟩ => ⟨max n m, add_mem (supp_mono ha) (supp_mono hb)⟩)
    (fun n _ a => ⟨n.natAbs, single_mem (by exact ⟨by omega, by omega⟩) a⟩) hx

noncomputable def coeffs (F : Finset ℤ) : Laurent K →ₗ[K] (F → K) where
  toFun x n := x.coeff (ofAdd ↑n)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma coeffs_surj (F : Finset ℤ) (v : F → K) :
    ∃ x ∈ supp K F, coeffs F x = v := by
  classical
  refine ⟨∑ n : F, single (ofAdd ↑n) (v n), Submodule.sum_mem _ fun n _ => single_mem n.2 _, ?_⟩
  ext m
  simp [coeffs, Finsupp.single_apply]

lemma H0_eq (n : ℤ) : H0 K n = supp K (Finset.Icc 0 n) := by
  ext x
  refine ⟨fun h i hi => ?_, fun h => ⟨supp_mono h, supp_mono h⟩⟩
  by_cases h0 : 0 ≤ i
  exacts [h.2 i (by simp at *; omega), h.1 i h0]

lemma rank_H0 (n : ℤ) :
    Module.finrank K (H0 K n) = (n + 1).toNat ∧ Module.Finite K (H0 K n) := by
  rw [H0_eq]
  let e := LinearEquiv.ofBijective ((coeffs (Finset.Icc 0 n)).comp (supp K (Finset.Icc 0 n)).subtype)
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ h => by
      ext g
      by_cases hg : toAdd g ∈ Finset.Icc 0 n
      exacts [congrFun h ⟨_, hg⟩, (hx _ hg).trans (hy _ hg).symm],
    fun v => let ⟨x, hx, h⟩ := coeffs_surj _ v; ⟨⟨x, hx⟩, h⟩⟩
  exact ⟨by rw [e.finrank_eq]; simp, .equiv e.symm⟩

lemma rank_H1 (n : ℤ) :
    Module.finrank K (H1 K n) = (-n - 1).toNat ∧ Module.Finite K (H1 K n) := by
  have heq : M0 K ⊔ Minf K n = LinearMap.ker (coeffs (K := K) (Finset.Ioo n 0)) := by
    refine le_antisymm (sup_le ?_ ?_) fun x h => supp_split fun i hi =>
      congrFun h ⟨i, by simp at *; omega⟩ <;>
    exact fun x hx => funext fun ⟨m, hm⟩ => hx m (by simp at *; omega)
  unfold H1
  rw [heq]
  let e := (coeffs (K := K) (Finset.Ioo n 0)).quotKerEquivOfSurjective fun v =>
    (coeffs_surj _ v).imp fun _ h => h.2
  exact ⟨by rw [e.finrank_eq]; simp, .equiv e.symm⟩

lemma shift {S T : Set ℤ} (n : ℤ) (h : ∀ i, i ∈ S ↔ i + n ∈ T) (x : Laurent K) :
    x ∈ supp K T ↔ ∃ y ∈ supp K S, x = y * tau K n := by
  refine ⟨fun hx => ⟨_, mul_mem (T := {-n}) hx (tau_mem rfl) ?_, by simp [mul_assoc, tau]⟩, ?_⟩
  · rintro i hi j rfl
    rw [h]; simpa using hi
  · rintro ⟨y, hy, rfl⟩
    exact mul_mem (T := {n}) hy (tau_mem rfl) (by rintro i hi j rfl; exact (h i).1 hi)

lemma const_mul_tau (b : K) (n : ℤ) :
    const b * tau K n = single (ofAdd n) b := by
  simp [const, tau]

end OMA.S_mo_104842

open OMA.S_mo_104842 in
theorem OMA.solution : type_of% @OMA.S_mo_104842.main := by
  intro K _ _
  refine ⟨⟨fun a => by simp [const, tau], fun m n => by simp [tau], rfl, fun n => shift n fun i => by simp, ?_, ?_⟩,
    ⟨rank_H0, rank_H1, fun n => by rw [(rank_H0 n).1, (rank_H1 n).1]; omega⟩,
    ⟨fun m n x hx y hy => by rw [H0_eq] at *; exact mul_mem hx hy, ?_, fun n hn x => ?_⟩,
    fun x => ⟨fun hx => let ⟨n, h⟩ := bdd hx; ⟨n, hx, supp_mono h⟩, fun ⟨n, hx⟩ => hx.1⟩,
    fun x => ⟨fun hx => let ⟨n, h⟩ := bdd hx; ⟨n, _, ⟨mul_mem (T := {(n : ℤ)}) h (tau_mem rfl),
      mul_mem (T := {(n : ℤ)}) hx (tau_mem rfl)⟩, by simp [mul_assoc, tau]⟩,
      fun ⟨n, y, hy, e⟩ => e ▸ mul_mem (T := {-(n : ℤ)}) hy.2 (tau_mem rfl)⟩⟩
  iterate 2 exact ⟨tau_mem (n := 0) (by simp), fun x hx y hy => mul_mem hx hy⟩
  · refine fun x => ⟨fun hx => ?_, ?_⟩
    · rw [H0_eq] at hx
      refine supp_induction (p := fun x => ∃ a b : K, x = const a + const b * tau K 1)
        ⟨0, 0, by simp [const]⟩ ?_ ?_ (supp_mono (T := {0} ∪ {1}) hx)
      · rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [const, SkewMonoidAlgebra.single_add, add_mul]; abel⟩
      · rintro n (rfl | rfl) a
        exacts [⟨a, 0, by simp [const]⟩, ⟨0, a, by simp [const, tau]⟩]
    · rintro ⟨a, b, rfl⟩
      rw [H0_eq, const_mul_tau]
      exact add_mem (single_mem (n := 0) (by simp) a) (single_mem (by simp) b)
  · rw [H0_eq, H0_eq]
    refine ⟨fun hx => ?_, fun ⟨f, hf, g, hg, e⟩ =>
      e ▸ add_mem (supp_mono hf) (mul_mem (T := {1}) hg (tau_mem rfl))⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1
      (supp_split (supp_mono (T := ↑(Finset.Icc 0 n) ∪ ↑(Finset.Icc 1 (n + 1))) hx))
    obtain ⟨g, hg, rfl⟩ := (shift (S := ↑(Finset.Icc 0 n)) 1 (fun i => by simp) z).1 hz
    exact ⟨y, hy, g, hg, rfl⟩
