import OMAStatements.S_mo_333725
open Set Filter Function Topology OMA.S_mo_333725
namespace SCT
abbrev C := ℕ → EReal
abbrev rat (q : ℚ) : EReal := ((q : ℝ) : EReal)
structure Data where
  e : (ℚ ×ₗ ℚ) ≃o ℚ
  f : ℚ → ℚ
  rich : ∀ a b, a < b → ∀ d, ∃ r ∈ Ioo a b, f r = d
lemma exists_data : Nonempty Data := by
  have : Countable (ℚ ×ₗ ℚ) := inferInstanceAs (Countable (ℚ × ℚ))
  let e := (Order.iso_of_countable_dense (ℚ ×ₗ ℚ) ℚ).some
  classical
  let J := {p : ℚ × ℚ // p.1 < p.2} × ℚ
  have : Nonempty J := ⟨⟨⟨(0,1), by norm_num⟩,0⟩⟩
  let h := (exists_surjective_nat J).choose
  have hh : Surjective h := (exists_surjective_nat J).choose_spec
  have he (i : ℕ) (s : Finset ℚ) : ∃ x ∈ Ioo (h i).1.val.1 (h i).1.val.2, x ∉ s := ((Set.Ioo_infinite (h i).1.property).sdiff s.finite_toSet).nonempty
  let G : ℕ → Finset ℚ := Nat.rec ∅ fun i s => insert (he i s).choose s
  let g := fun i => (he i (G i)).choose
  have hG (i) : G (i+1) = insert (g i) (G i) := rfl
  have hm : Monotone G := monotone_nat_of_le_succ fun i => by rw [hG]; exact Finset.subset_insert _ _
  have hd {i j : ℕ} (hij : i < j) : g i ≠ g j := by
    intro eq
    apply (he j (G j)).choose_spec.2
    change g j ∈ G j
    rw [← eq]
    apply hm (Nat.succ_le_of_lt hij)
    simp [hG]
  have hi : Injective g := by
    intro i j h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (hd h' h).elim
    · exact h'
    · exact (hd h' h.symm).elim
  refine ⟨e,fun r => (h (invFun g r)).2, ?_⟩
  intro a b hab d
  obtain ⟨i, hi'⟩ := hh (⟨(a,b),hab⟩,d)
  refine ⟨g i, ?_, ?_⟩
  · have hh' : g i ∈ Ioo (h i).1.val.1 (h i).1.val.2 := (he i (G i)).choose_spec.1
    simpa only [hi'] using hh'
  · simp [leftInverse_invFun hi i, hi']
namespace Data
variable (D : Data)
def lab (z : ℚ) := (ofLex (D.e.symm z)).1
def num (q s : ℚ) := D.e (toLex (q,s))
lemma num_lab (q s : ℚ) : D.lab (D.num q s) = q := by simp [lab,num]
lemma sep {u v : ℚ} (h : D.lab u < D.lab v) : u < v := D.e.symm.lt_iff_lt.mp (Prod.Lex.left _ _ h)
lemma sect (q : ℚ) {s t : ℚ} (h : s < t) : D.num q s < D.num q t := D.e.lt_iff_lt.mpr (Prod.Lex.right _ h)
abbrev par (z : ℚ) := D.f (D.lab z)
def layer {A : Type*} (p : ℚ → A) [TopologicalSpace A] := closure (range (fun z : ℚ => (p (D.par z), (z : ℝ))))
lemma layer_conn {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] (p : ℚ → A) (hc : IsPreconnected (closure (range p))) : IsPreconnected (D.layer p) := by
  let L := D.layer p
  have hL : IsClosed L := isClosed_closure
  have hproj : Prod.snd '' L = univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq]
    apply closure_minimal _ (isClosedMap_snd_of_compactSpace _ hL)
    rintro _ ⟨z, rfl⟩
    exact ⟨_, subset_closure ⟨z,rfl⟩,rfl⟩
  have fiber (t : ℝ) : IsPreconnected {a : A | (a,t) ∈ L} := by
    by_cases h : ∃ (ε : ℝ) (q : ℚ), 0 < ε ∧ ∀ z : ℚ, (z : ℝ) ∈ Ioo (t-ε) (t+ε) → D.lab z = q
    · obtain ⟨ε,q,hε,h⟩ := h
      apply Set.Subsingleton.isPreconnected
      have key {a : A} (ha : (a,t) ∈ L) : a = p (D.f q) := by
        by_contra hn
        let U := ({p (D.f q)} : Set A)ᶜ ×ˢ Ioo (t-ε) (t+ε)
        have ho : IsOpen U := isClosed_singleton.isOpen_compl.prod isOpen_Ioo
        obtain ⟨_, ⟨hn', hball⟩, z, rfl⟩ := mem_closure_iff.mp ha U ho ⟨hn, by constructor <;> linarith⟩
        exact hn' (congrArg (fun r => p (D.f r)) (h z hball))
      exact fun a ha b hb => (key ha).trans (key hb).symm
    · have he (ε : ℝ) (hε : 0 < ε) (d : ℚ) : ∃ z : ℚ, (z : ℝ) ∈ Ioo (t-ε) (t+ε) ∧ D.f (D.lab z) = d := by
        obtain ⟨v,hv₁,hv₂⟩ := exists_rat_btwn (show t-ε < t+ε by linarith)
        obtain ⟨w,hw,hne⟩ : ∃ w : ℚ, (w : ℝ) ∈ Ioo (t-ε) (t+ε) ∧ D.lab w ≠ D.lab v := by
          by_contra! hn
          exact h ⟨ε,_,hε,hn⟩
        have gen {a b : ℚ} (ha : t-ε < a) (hb : (b : ℝ) < t+ε) (hab : D.lab a < D.lab b) : ∃ z : ℚ, (z : ℝ) ∈ Ioo (t-ε) (t+ε) ∧ D.f (D.lab z) = d := by
          obtain ⟨r,hr,hf⟩ := D.rich _ _ hab d
          refine ⟨D.num r 0, ⟨ha.trans ?_, lt_trans ?_ hb⟩, by simpa [num_lab]⟩
          · exact_mod_cast D.sep (show D.lab a < D.lab (D.num r 0) by simpa [num_lab] using hr.1)
          · exact_mod_cast D.sep (show D.lab (D.num r 0) < D.lab b by simpa [num_lab] using hr.2)
        rcases lt_or_gt_of_ne hne with h'|h'
        · exact gen hw.1 hv₂ h'
        · exact gen hv₁ hw.2 h'
      have eq : {a : A | (a,t) ∈ L} = closure (range p) := by
        apply Subset.antisymm
        · intro a ha
          exact closure_minimal (t := Prod.fst ⁻¹' closure (range p)) (by rintro _ ⟨z,rfl⟩; exact subset_closure (mem_range_self _)) (isClosed_closure.preimage continuous_fst) ha
        · apply closure_minimal _ (hL.preimage (continuous_id.prodMk continuous_const))
          rintro _ ⟨d,rfl⟩
          have hh : t ∈ closure {s : ℝ | ∃ z : ℚ, s = z ∧ D.f (D.lab z) = d} := by
            apply Metric.mem_closure_iff.mpr
            intro ε hε
            obtain ⟨z,hz,hz'⟩ := he ε hε d
            exact ⟨z, ⟨z,rfl,hz'⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1,hz.2]⟩
          apply (closure_minimal (t := (fun s : ℝ => (p d,s)) ⁻¹' L) _ (hL.preimage (continuous_const.prodMk continuous_id))) hh
          rintro _ ⟨z,rfl,hz⟩
          exact subset_closure ⟨z,by simp [hz]⟩
      rwa [eq]
  rw [isPreconnected_closed_iff]
  intro U V hU hV cover hu hv
  let P := Prod.snd '' (L ∩ U)
  let Q := Prod.snd '' (L ∩ V)
  have pc := isClosedMap_snd_of_compactSpace _ (hL.inter hU)
  have qc := isClosedMap_snd_of_compactSpace _ (hL.inter hV)
  have cov : (univ : Set ℝ) ⊆ P ∪ Q := by
    rw [← hproj]; rintro _ ⟨a,ha,rfl⟩
    rcases cover ha with h|h
    · exact Or.inl ⟨a,⟨ha,h⟩,rfl⟩
    · exact Or.inr ⟨a,⟨ha,h⟩,rfl⟩
  obtain ⟨t,_,⟨⟨a,s⟩,ha,rfl⟩,⟨⟨b,t⟩,hb,ht⟩⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := ℝ)) P Q pc qc cov (by simpa [P,L] using hu.image Prod.snd) (by simpa [Q,L] using hv.image Prod.snd)
  change t = s at ht
  subst t
  let g := fun x : A => (x,s)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  obtain ⟨w,hw,huw,hvw⟩ := isPreconnected_closed_iff.mp (fiber s) (g ⁻¹' U) (g ⁻¹' V) (hU.preimage hg) (hV.preimage hg) (fun x hx => cover hx) ⟨a,ha⟩ ⟨b,hb⟩
  exact ⟨(w,s),hw,huw,hvw⟩

lemma bot_par (d : ℚ) : (⊥ : EReal) ∈ closure (rat '' {z | D.par z = d}) := by
  rw [mem_closure_iff_nhds_basis nhds_bot_basis]
  intro t ht
  obtain ⟨v,hv,hvt⟩ := EReal.exists_rat_btwn_of_lt ht
  obtain ⟨r,hr,he⟩ := D.rich (D.lab v-1) (D.lab v) (sub_one_lt _) d
  have h₁ : rat (D.num r 0) < rat v := by exact_mod_cast D.sep (show D.lab (D.num r 0) < _ by simpa [num_lab] using hr.2)
  exact ⟨rat (D.num r 0),⟨_,by simpa [par,num_lab] using he,rfl⟩,h₁.trans hvt⟩
def obs (n : ℕ) (z : ℚ) : C := fun j => if j < n then some (some ((D.par^[n-1-j] z) : ℝ)) else none
lemma obs_apply (n z j) : D.obs n z j = if j < n then rat (D.par^[n-1-j] z) else ⊥ := rfl
def stage (n : ℕ) := closure (range (D.obs n))
def world := closure (⋃ n, D.stage n)
def put (n : ℕ) (x : C) (a : EReal) : C := fun j => if j = n then a else x j
lemma put_cont (n : ℕ) : Continuous (fun p : C × EReal => put n p.1 p.2) := by
  apply continuous_pi; intro i
  by_cases hi : i = n <;> simp only [put,hi,if_true,if_false]
  · exact continuous_snd
  · exact (continuous_apply _).comp continuous_fst
lemma step (n : ℕ) (z : ℚ) : D.obs (n+1) z = put n (D.obs n (D.par z)) (rat z) := by
  funext j
  by_cases h : j = n
  · subst j; simp [obs_apply,put]
  · by_cases h' : j < n
    · have h'' : n-j = (n-1-j)+1 := by omega
      simp [obs_apply,put,h,h',show j < n+1 by omega,h'',Function.iterate_succ_apply]
    · simp [obs_apply,put,h,h',show ¬ j < n+1 by omega]
lemma stage_mono : Monotone D.stage := by
  apply monotone_nat_of_le_succ
  intro n
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨d,rfl⟩
  let g := put n (D.obs n d)
  have hg : Continuous g := (put_cont n).comp (continuous_const.prodMk continuous_id)
  have hbot : g ⊥ = D.obs n d := by funext j; by_cases h : j = n <;> simp_all [g,put,obs_apply]
  rw [← hbot]
  apply closure_minimal (t := g ⁻¹' D.stage (n+1)) _ (isClosed_closure.preimage hg) (D.bot_par d)
  rintro _ ⟨z,hz,rfl⟩
  exact subset_closure ⟨z,by rw [step,hz]⟩
lemma worlds (n : ℕ) : D.stage n ⊆ D.world := (subset_iUnion D.stage n).trans subset_closure
lemma world_mark (n : ℕ) (z : ℚ) : D.obs n z ∈ D.world := D.worlds n (subset_closure (mem_range_self _))
lemma sconn (n : ℕ) : IsPreconnected (D.stage n) := by
  induction n with
  | zero =>
    have he : D.obs 0 = fun _ => fun _ => ⊥ := by funext z j; simp [obs_apply]
    simpa [stage,he] using (isPreconnected_singleton (x := (fun _ : ℕ => (⊥ : EReal))))
  | succ n ih =>
    let g : C × ℝ → C := fun a => put n a.1 (a.2 : EReal)
    have hg : Continuous g := (put_cont n).comp (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    have hr : g '' range (fun z : ℚ => (D.obs n (D.par z), (z : ℝ))) = range (D.obs (n+1)) := by ext x; simp [← range_comp,comp_def,g,step]
    have h₁ := (D.layer_conn _ ih).image g hg.continuousOn
    have h₂ : closure (g '' D.layer (D.obs n)) = D.stage (n+1) := by
      apply Subset.antisymm
      · apply closure_minimal _ isClosed_closure
        rintro _ ⟨a,ha,rfl⟩
        exact closure_minimal (t := g ⁻¹' D.stage (n+1)) (fun a ha => subset_closure (hr ▸ mem_image_of_mem g ha)) (isClosed_closure.preimage hg) ha
      · apply closure_mono
        rw [← hr]; exact image_mono subset_closure
    exact h₂ ▸ h₁.closure
lemma wconn : IsConnected D.world := by
  refine ⟨⟨_,D.world_mark 0 0⟩,(IsPreconnected.iUnion_of_chain D.sconn ?_).closure⟩
  intro n
  have h : D.obs n 0 ∈ D.stage n := subset_closure (mem_range_self _)
  exact ⟨_,h,D.stage_mono (Nat.le_succ _) h⟩
lemma winf : Infinite D.world := by
  let f (z : ℚ) : D.world := ⟨D.obs 1 z,D.world_mark _ _⟩
  apply Infinite.of_injective f
  intro a b h
  have he := congrArg (fun x : D.world => x.val 0) h
  simpa [f,obs_apply] using he

def gap (q : ℚ) : Set EReal := ⋃ s : ℚ, ⋃ t : ℚ, Ioo (rat (D.num q s)) (rat (D.num q t))
lemma gap_open (q) : IsOpen (D.gap q) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
lemma gap_rat (z : ℚ) : rat z ∈ D.gap (D.lab z) := by
  let s := (ofLex (D.e.symm z)).2
  have hz : D.num (D.lab z) s = z := D.e.apply_symm_apply z
  refine mem_iUnion.mpr ⟨s-1,mem_iUnion.mpr ⟨s+1,⟨?_,?_⟩⟩⟩
  · exact_mod_cast (D.sect (D.lab z) (sub_one_lt s)).trans_eq hz
  · exact_mod_cast hz ▸ D.sect (D.lab z) (lt_add_one s)
lemma gap_ord {q r} (h : q < r) {x y} (hx : x ∈ D.gap q) (hy : y ∈ D.gap r) : x < y := by
  simp only [gap,mem_iUnion,mem_Ioo] at hx hy
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  refine hb.trans (lt_trans ?_ hc)
  exact_mod_cast D.sep (show D.lab (D.num q b) < D.lab (D.num r c) by simpa [num_lab])
lemma gap_id {q z} (h : rat z ∈ D.gap q) : D.lab z = q := by
  rcases lt_trichotomy (D.lab z) q with hl|he|hr
  · exact (lt_irrefl _ (D.gap_ord hl (D.gap_rat z) h)).elim
  · exact he
  · exact (lt_irrefl _ (D.gap_ord hr h (D.gap_rat z))).elim
lemma pin {x : C} (hx : x ∈ D.world) {m j : ℕ} {q} (h : x m ∈ D.gap q) (hj : j < m) : x j = D.obs m (D.f q) j := by
  let T := {w : C | w m ∉ D.gap q ∨ w j = D.obs m (D.f q) j}
  have hT : IsClosed T := ((D.gap_open q).preimage (continuous_apply (A := fun _ : ℕ => EReal) m)).isClosed_compl.union (isClosed_eq (continuous_apply j) continuous_const)
  suffices x ∈ T from this.resolve_left (not_not_intro h)
  apply closure_minimal _ hT hx
  apply iUnion_subset; intro n
  apply closure_minimal _ hT
  rintro _ ⟨z,rfl⟩
  apply or_iff_not_imp_left.mpr
  intro hn
  have hg : D.obs n z m ∈ D.gap q := Classical.not_not.mp hn
  have hm : m < n := by
    by_contra hm
    simp [obs_apply,hm,gap] at hg
  have hid := D.gap_id (by simpa [obs_apply,hm] using hg : rat (D.par^[n-1-m] z) ∈ D.gap q)
  have he : n-1-j = (m-1-j) + 1 + (n-1-m) := by omega
  simp only [obs_apply,if_pos (hj.trans hm),if_pos hj,he,Function.iterate_add_apply,Function.iterate_one,par,hid]

def good : Set D.world := ⋂ m : ℕ, {x | ∃ q, x.val m ∈ D.gap q}
lemma good_props : Dense D.good ∧ IsGδ D.good := by
  let S (m : ℕ) : Set D.world := {x | ∃ q, x.val m ∈ D.gap q}
  have ho (m : ℕ) : IsOpen (S m) := by
    have e : S m = (fun x : D.world => x.val m) ⁻¹' ⋃ q, D.gap q := by ext x; simp [S]
    rw [e]
    exact (isOpen_iUnion D.gap_open).preimage ((continuous_apply m (A := fun _ : ℕ => EReal)).comp continuous_subtype_val)
  have dense (m : ℕ) : Dense (S m) := by
    intro x
    rw [closure_subtype]
    change x.val ∈ closure (Subtype.val '' S m)
    apply closure_minimal _ isClosed_closure x.property
    apply iUnion_subset; intro n
    apply (D.stage_mono (le_max_left n (m+1))).trans
    apply closure_mono
    rintro _ ⟨z,rfl⟩
    refine ⟨⟨_,D.world_mark _ z⟩,?_,rfl⟩
    have h' : m < max n (m+1) := by omega
    exact ⟨_,by simpa only [obs_apply,if_pos h'] using D.gap_rat (D.par^[max n (m+1)-1-m] z)⟩
  have : CompactSpace D.world := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  exact ⟨dense_iInter_of_isOpen ho dense,IsGδ.iInter fun n => (ho n).isGδ⟩
lemma gx {x : D.world} (hx : x ∈ D.good) (m : ℕ) : ∃ q, x.val m ∈ D.gap q := mem_iInter.mp hx m
lemma pairall {K : Set D.world} (hK : IsClosed K) (hc : IsPreconnected K) {x y : D.world} (hx : x ∈ K) (hy : y ∈ K) (hX : x ∈ D.good) (hY : y ∈ D.good) (hne : x ≠ y) : K = univ := by
  apply Set.eq_univ_of_univ_subset
  rw [← D.good_props.1.closure_eq]
  apply closure_minimal _ hK
  intro w hw
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by by_contra! h; exact hne (Subtype.ext (funext h))
  have build (n : ℕ) : ∃ k ∈ K, ∀ j ≤ n, (k : C) j = w.val j := by
    let m := max n i + 1
    have ni : i < m := by dsimp [m]; omega
    have nn : n < m := by dsimp [m]; omega
    obtain ⟨a,ha⟩ := D.gx hX m
    obtain ⟨b,hb⟩ := D.gx hY m
    obtain ⟨c,he⟩ := D.gx hw m
    have hn : a ≠ b := by rintro rfl; exact hi ((D.pin x.property ha ni).trans (D.pin y.property hb ni).symm)
    have gen {a b : ℚ} {u v : D.world} (hu : u ∈ K) (hv : v ∈ K) (ha : u.val m ∈ D.gap a) (hb : v.val m ∈ D.gap b) (hab : a < b) : ∃ k ∈ K, ∀ j ≤ n, (k : C) j = w.val j := by
      obtain ⟨r,hr,hh⟩ := D.rich _ _ hab (D.f c)
      have hz : rat (D.num r 0) ∈ D.gap r := by simpa [num_lab] using D.gap_rat (D.num r 0)
      have ev := (continuous_apply m (A := fun _ : ℕ => EReal)).comp (continuous_subtype_val (p := (· ∈ D.world)))
      obtain ⟨k,hk,heq⟩ := hc.intermediate_value hu hv ev.continuousOn ⟨(D.gap_ord hr.1 ha hz).le,(D.gap_ord hr.2 hz hb).le⟩
      change k.val m = rat (D.num r 0) at heq
      have hk' : k.val m ∈ D.gap r := heq.symm ▸ hz
      exact ⟨k,hk,fun j hj => (D.pin k.property hk' (hj.trans_lt nn)).trans (hh.symm ▸ (D.pin w.property he (hj.trans_lt nn)).symm)⟩
    rcases lt_or_gt_of_ne hn with h|h
    · exact gen hx hy ha hb h
    · exact gen hy hx hb ha h
  choose k hk he using build
  have ht : Tendsto k atTop (𝓝 w) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (he n j hn).symm
  exact hK.mem_of_tendsto ht (Eventually.of_forall hk)
end Data

lemma gPol {W : Type*} [TopologicalSpace W] [PolishSpace W] {T : Set W} (ht : IsGδ T) : PolishSpace T := by
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp ht
  have hi (n) : PolishSpace (U n) := (hU n).polishSpace
  let T := ⋂ n, U n
  let f : T → W × (∀ n, U n) := fun x => (x.val,fun n => ⟨x.val,mem_iInter.mp x.property n⟩)
  have hg : Continuous (fun x : T => (f x).2) := continuous_pi fun n => continuous_subtype_val.subtype_mk _
  have he : IsEmbedding f := IsEmbedding.of_comp (continuous_subtype_val.prodMk hg) continuous_fst IsEmbedding.subtypeVal
  apply IsClosedEmbedding.polishSpace (f := f) ⟨he,?_⟩
  have eq : range f = ⋂ n, {p : W × (∀ n, U n) | p.1 = (p.2 n).val} := by
    ext ⟨w,z⟩
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨x,h⟩ n
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun p : W × (∀ n, U n) => (p.2 n).val) h
      exact h₁.symm.trans h₂
    · intro h
      refine ⟨⟨w,mem_iInter.mpr (fun n => h n ▸ (z n).property)⟩,Prod.ext rfl (funext (fun n => Subtype.ext (h n)))⟩
  rw [eq]
  exact isClosed_iInter fun n => isClosed_eq continuous_fst (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))

lemma finish {Y : Type} [TopologicalSpace Y] [Infinite Y] [T2Space Y]
    {X : Set Y} (hd : Dense X)
    (h : ∀ K : Set Y, IsSubcontinuum K → K ≠ univ → (K ∩ X).Subsingleton) :
    Indecomposable Y ∧ ¬ (∃ p : Y, ∃ x ∈ X, ∃ y ∈ X,
      x ≠ y ∧ x ∈ composant p ∧ y ∈ composant p) := by
  have hi : Indecomposable Y := by
    intro A B hA hB he
    by_contra! hn
    have hf : X.Finite := ((h A hA hn.1).finite.union (h B hB hn.2).finite).subset (by
      intro x hx
      have hu : x ∈ A ∪ B := he ▸ mem_univ x
      exact hu.elim (fun ha => Or.inl ⟨ha,hx⟩) (fun hb => Or.inr ⟨hb,hx⟩))
    have hX : X = univ := hf.isClosed.closure_eq.symm.trans hd.closure_eq
    exact Set.infinite_univ (hX ▸ hf)
  refine ⟨hi, ?_⟩
  rintro ⟨p,x,hx,y,hy,hxy,hxp,hyp⟩
  obtain ⟨A,⟨hA,hAn,hAp⟩,hxA⟩ := mem_sUnion.mp hxp
  obtain ⟨B,⟨hB,hBn,hBp⟩,hyB⟩ := mem_sUnion.mp hyp
  have hu : IsSubcontinuum (A ∪ B) := ⟨hA.1.union hB.1, hA.2.union ⟨p,hAp,hBp⟩ hB.2⟩
  have hp : A ∪ B ≠ univ := fun e => (hi A B hA hB e).elim hAn hBn
  exact hxy (h _ hu hp ⟨Or.inl hxA,hx⟩ ⟨Or.inr hyB,hy⟩)
end SCT

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333725.main) := by
  intro H
  obtain ⟨D⟩ := SCT.exists_data
  have : CompactSpace D.world := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have : ConnectedSpace D.world := isConnected_iff_connectedSpace.mp D.wconn
  have : Infinite D.world := D.winf
  have : PolishSpace D.world := by
    let _ : MetricSpace D.world := TopologicalSpace.metrizableSpaceMetric D.world
    infer_instance
  have hp : PolishSpace D.good := SCT.gPol D.good_props.2
  have hsub (K : Set D.world) (hk : IsSubcontinuum K) (hn : K ≠ univ) : (K ∩ D.good).Subsingleton := by
    intro x hx y hy
    by_contra hne
    exact hn (D.pairall hk.1.isClosed hk.2.isPreconnected hx.1 hy.1 hx.2 hy.2 hne)
  have h := SCT.finish D.good_props.1 hsub
  exact h.2 (H D.world h.1 D.good D.good_props.1 hp)
