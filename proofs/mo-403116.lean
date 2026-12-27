import OMAStatements.S_mo_403116

/-!
# A finite group with a gap in mod-two cohomology

Source: https://mathoverflow.net/questions/403116
Credit: @Cameron-Lyons

The construction adapts Sections 3 and 4 of Bernhard Boehmler and René
Marczinzik, Initial vanishing of integral cohomology of finite groups,
https://hexagonmath.org/pdf/2612.01679v1. We need to preserve a nonzero
lower group. We work at two, killing a single order-two class at a time
by dimension shifting, starting from the tetrahedral group.

The file uses inhomogeneous cochains for arbitrary abelian coefficient
groups. CGap.mathlib relates this presentation to Mathlib's cohomology
for the coefficients in the question. The two extension estimates
Ext.edge and Ext.corner use coinduced modules and exact sequences.
The finite-field calculation uses the degree bound on cross effects
of cohomology, proved here by successively removing product factors.
All the cohomological input, including the Cech argument, is proved
below. The construction produces finite groups by induction on the
cardinality of the cohomology group being cleared.
-/

/-! ## 1. Cochains, functoriality, the connecting map and acyclic coinduced modules -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

structure Mod (G : Type) [Group G] where
  V : Type
  [ag : AddCommGroup V]
  act : G → V →+ V
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)

instance : CoeSort (Mod G) Type := ⟨Mod.V⟩
instance (A : Mod G) : AddCommGroup A := A.ag

variable {A B C : Mod G}

def triv (G V : Type) [Group G] [AddCommGroup V] : Mod G where
  V := V
  act _ := AddMonoidHom.id V
  one _ := rfl
  mul _ _ _ := rfl

def res (p : D →* G) (A : Mod G) : Mod D where
  V := A
  act x := A.act (p x)
  one x := by rw [map_one, A.one]
  mul x y z := by rw [map_mul, A.mul]

def repZ (A : Mod G) : Rep ℤ G :=
  Rep.of (X := A.V) {
    toFun := fun g => (A.act g).toIntLinearMap
    map_one' := by ext x; exact A.one x
    map_mul' := by intros g h; ext x; exact A.mul g h x }

abbrev Co (A : Mod G) (n : ℕ) := (Fin n → G) → A

def d (A : Mod G) (n : ℕ) : Co A n →+ Co A (n+1) :=
  (inhomogeneousCochains.d (repZ A) n).hom.toAddMonoidHom

lemma dd (A : Mod G) (n : ℕ) (u : Co A n) : d A (n+1) (d A n u) = 0 := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (groupCohomology.inhomogeneousCochains.d_comp_d n (repZ A))) u

def Z (A : Mod G) (n : ℕ) := (d A n).ker
def Bd (A : Mod G) : (n : ℕ) → AddSubgroup (Co A n)
  | 0 => ⊥
  | n+1 => (d A n).range
def BZ (A : Mod G) (n : ℕ) := (Bd A n).comap (Z A n).subtype
def H (A : Mod G) (n : ℕ) := Z A n ⧸ BZ A n
instance (A : Mod G) (n : ℕ) : AddCommGroup (H A n) :=
  inferInstanceAs (AddCommGroup (Z A n ⧸ BZ A n))

def cl (A : Mod G) (n : ℕ) : Z A n →+ H A n :=
  QuotientAddGroup.mk' (BZ A n)

variable {n : ℕ}
lemma cl_surj (A : Mod G) (n : ℕ) : Surjective (cl A n) := QuotientAddGroup.mk'_surjective _
lemma cl_zero {z : Z A n} : cl A n z = 0 ↔ z.1 ∈ Bd A n := QuotientAddGroup.eq_zero_iff _
lemma cl_eq {x y : Z A n} : cl A n x = cl A n y ↔ x.1 - y.1 ∈ Bd A n := by
  rw [← sub_eq_zero, ← map_sub, cl_zero]; rfl

structure Arr (p : D →* G) (A : Mod G) (B : Mod D) where
  f : A →+ B
  eqv : ∀ g x, f (A.act (p g) x) = B.act g (f x)

abbrev Hom (A B : Mod G) := Arr (MonoidHom.id G) A B

def ident (A : Mod G) : Hom A A :=
  ⟨AddMonoidHom.id _, fun _ _ => rfl⟩
def restrict (p : D →* G) (A : Mod G) : Arr p A (res p A) :=
  ⟨AddMonoidHom.id _, fun _ _ => rfl⟩

variable {p : D →* G} {q : E →* D} {U : Mod D} {V : Mod E}

def Arr.cmp (k : Arr q U V) (f : Arr p A U) : Arr (p.comp q) A V :=
  ⟨k.f.comp f.f, fun g x => (congrArg k.f (f.eqv (q g) x)).trans (k.eqv g (f.f x))⟩

def cMap (f : Arr p A U) (n : ℕ) : Co A n →+ Co U n where
  toFun u x := f.f (u (p ∘ x))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma d_apply (A : Mod G) (n : ℕ) (u : Co A n) (x : Fin (n+1) → G) :
    d A n u x = A.act (x 0) (u fun i => x i.succ) +
      ∑ i : Fin (n+1), ((-1 : ℤ)^(i.val+1)) • u (Fin.contractNth i (· * ·) x) := rfl

lemma cMap_d (f : Arr p A U) (u : Co A n) :
    cMap f (n+1) (d A n u) = d U n (cMap f n u) := by
  funext x
  simp only [cMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, d_apply, map_add,
    map_sum, map_zsmul, Fin.comp_contractNth (· * ·) (· * ·) (map_mul p)]
  exact congrArg (· + _) (f.eqv (x 0) _)

def zMap (f : Arr p A U) (n : ℕ) : Z A n →+ Z U n :=
  ((cMap f n).comp (Z A n).subtype).codRestrict (Z U n) fun u => by
    change d U n (cMap f n u.1) = 0
    rw [← cMap_d, show d A n u.1 = 0 from u.2, map_zero]

lemma cMap_bd (f : Arr p A U) (u : Co A n) (h : u ∈ Bd A n) : cMap f n u ∈ Bd U n := by
  cases n with
  | zero => rw [show u = 0 from h, map_zero]; exact zero_mem _
  | succ n =>
    obtain ⟨v, rfl⟩ := (show ∃ v, d A n v = u from h)
    exact ⟨cMap f n v, (cMap_d f v).symm⟩

def hMap (f : Arr p A U) (n : ℕ) : H A n →+ H U n :=
  QuotientAddGroup.lift (BZ A n) ((cl U n).comp (zMap f n)) fun u hu =>
    cl_zero.mpr (cMap_bd f u.1 hu)

lemma hMap_cl (f : Arr p A U) (z : Z A n) :
    hMap f n (cl A n z) = cl U n (zMap f n z) := rfl

lemma hMap_cmp (k : Arr q U V) (f : Arr p A U) (x : H A n) :
    hMap k n (hMap f n x) = hMap (k.cmp f) n x := by
  obtain ⟨u,rfl⟩ := cl_surj _ _ x
  rfl

lemma hMap_congr {p' : D →* G} {f : Arr p A U} {g : Arr p' A U}
    (hp : ∀ x, p x = p' x) (hf : ∀ x, f.f x = g.f x) (x : H A n) :
    hMap f n x = hMap g n x := by
  obtain rfl : p = p' := MonoidHom.ext hp
  obtain ⟨u, rfl⟩ := cl_surj _ _ x
  apply congrArg (cl U n)
  exact Subtype.ext (funext fun _ => hf _)

lemma hMap_id (f : Hom A A) (hf : ∀ x, f.f x = x) (x : H A n) :
    hMap f n x = x := by
  obtain ⟨u, rfl⟩ := cl_surj _ _ x
  exact congrArg (cl A n) (Subtype.ext (funext fun _ => hf _))

lemma hMap_zero (f : Arr p A U) (hf : ∀ x, f.f x = 0) (x : H A n) :
    hMap f n x = 0 := by
  obtain ⟨u,rfl⟩ := cl_surj _ _ x
  rw [hMap_cl, show zMap f n u = 0 from Subtype.ext (funext fun _ => hf _), map_zero]

lemma cMap_inj {f : Hom A B} (hf : Injective f.f) (n : ℕ) : Injective (cMap f n) :=
  fun _ _ h => funext fun x => hf (congrFun h x)

lemma cMap_surj {f : Hom A B} (hf : Surjective f.f) (n : ℕ) : Surjective (cMap f n) := by
  intro u
  choose w hw using fun x => hf (u x)
  exact ⟨w, funext hw⟩

lemma bd_surj {f : Hom A B} (hf : Surjective f.f) {u : Co B n} (hu : u ∈ Bd B n) :
    ∃ v ∈ Bd A n, cMap f n v = u := by
  cases n with
  | zero => exact ⟨0,zero_mem _,(map_zero _).trans (show u = 0 from hu).symm⟩
  | succ n =>
    obtain ⟨b,rfl⟩ := (show ∃ b, d B n b = u from hu)
    obtain ⟨a,rfl⟩ := cMap_surj hf n b
    exact ⟨d A n a,⟨a,rfl⟩,cMap_d f a⟩

lemma isZ (x : Z A n) : d A n x.1 = 0 := x.2
lemma bd_z {u : Co A n} (hu : u ∈ Bd A n) : d A n u = 0 := by
  cases n with
  | zero => rw [show u = 0 from hu,map_zero]
  | succ n =>
    obtain ⟨b,rfl⟩ := (show ∃ b, d A n b = u from hu)
    exact dd _ _ _

structure SES (i : Hom A B) (j : Hom B C) : Prop where
  inj : Injective i.f
  ex : Exact i.f j.f
  sur : Surjective j.f

namespace SES
variable {i : Hom A B} {j : Hom B C} (s : SES i j)
include s

lemma coex (n : ℕ) : Exact (cMap i n) (cMap j n) := by
  intro v
  constructor
  · intro h
    choose u hu using fun x => (s.ex (v x)).mp (congrFun h x)
    exact ⟨u,funext hu⟩
  · rintro ⟨u,rfl⟩
    exact funext fun x => s.ex.apply_apply_eq_zero (u x)

lemma exact_mid (n : ℕ) : Exact (hMap i n) (hMap j n) := by
  intro x
  constructor
  · obtain ⟨v,rfl⟩ := cl_surj _ _ x
    rw [hMap_cl, cl_zero]
    intro h
    obtain ⟨w, hw, he⟩ := bd_surj s.sur h
    have h0 : cMap j n (v.1 - w) = 0 := by rw [map_sub, he]; exact sub_self _
    obtain ⟨u,hu⟩ := (s.coex n _).mp h0
    have uz : d A n u = 0 := by
      apply cMap_inj s.inj
      rw [cMap_d,hu,map_sub,isZ,bd_z hw,sub_zero,map_zero]
    refine ⟨cl A n ⟨u,uz⟩,?_⟩
    rw [hMap_cl,cl_eq]
    change cMap i n u - v.1 ∈ _
    rw [hu, sub_right_comm, sub_self,zero_sub]
    exact neg_mem hw
  · rintro ⟨a,rfl⟩
    rw [hMap_cmp]
    exact hMap_zero _ (fun v => s.ex.apply_apply_eq_zero v) _

lemma lift_d (z : Z C n) (v : Co B n) (hv : cMap j n v = z.1) :
    ∃ w : Z A (n+1), cMap i (n+1) w.1 = d B n v := by
  have hy : cMap j (n+1) (d B n v) = 0 := by rw [cMap_d,hv,isZ]
  obtain ⟨u,hu⟩ := (s.coex (n+1) _).mp hy
  have uz : d A (n+1) u = 0 := by
    apply cMap_inj s.inj
    rw [cMap_d,hu,dd,map_zero]
  exact ⟨⟨u,uz⟩,hu⟩

lemma exists_pair (x : H C n) :
    ∃ (z : Z C n) (v : Co B n) (w : Z A (n+1)),
    cl C n z = x ∧ cMap j n v = z.1 ∧ cMap i (n+1) w.1 = d B n v := by
  obtain ⟨z,rfl⟩ := cl_surj _ _ x
  obtain ⟨v,hv⟩ := cMap_surj s.sur n z.1
  obtain ⟨w,hw⟩ := s.lift_d z v hv
  exact ⟨z,v,w,rfl,hv,hw⟩

lemma unique (v : Co B n) (w : Z A (n+1)) (hv : cMap j n v ∈ Bd C n)
    (hw : cMap i (n+1) w.1 = d B n v) : cl A _ w = 0 := by
  obtain ⟨b,hb,he⟩ := bd_surj s.sur hv
  have h : cMap j n (v-b) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨a,ha⟩ := (s.coex n _).mp h
  apply cl_zero.mpr
  refine ⟨a,cMap_inj s.inj _ ?_⟩
  rw [cMap_d,ha,map_sub,bd_z hb,sub_zero,hw]

def val (x : H C n) : H A (n+1) :=
  cl A _ (s.exists_pair x).choose_spec.choose_spec.choose

lemma val_rep (x : H C n) :
    ∃ (z : Z C n) (v : Co B n) (w : Z A (n+1)),
    cl C n z = x ∧ cMap j n v = z.1 ∧ cMap i (n+1) w.1 = d B n v ∧ cl A _ w = s.val x := by
  have h := (s.exists_pair x).choose_spec.choose_spec.choose_spec
  exact ⟨_,_,_,h.1,h.2.1,h.2.2,rfl⟩

lemma val_eq (z : Z C n) (v : Co B n) (w : Z A (n+1)) (hv : cMap j n v = z.1)
    (hw : cMap i (n+1) w.1 = d B n v) : s.val (cl C _ z) = cl A _ w := by
  obtain ⟨z',v',w',hz',hv',hw',he⟩ := s.val_rep (cl C n z)
  rw [← he, ← sub_eq_zero, ← map_sub]
  apply s.unique (v'-v)
  · rw [map_sub,hv',hv]
    exact cl_eq.mp hz'
  · change cMap i _ (w'.1 - w.1) = _
    rw [map_sub,hw',hw,map_sub]

def conn (s : SES i j) (n : ℕ) : H C n →+ H A (n+1) where
  toFun := s.val
  map_zero' := by
    simpa only [map_zero] using s.val_eq (n:=n) 0 0 0 (map_zero _) (by
      change cMap i _ 0 = _;rw [map_zero,map_zero])
  map_add' x y := by
    obtain ⟨z,v,w,rfl,hv,hw,he⟩ := s.val_rep x
    obtain ⟨z',v',w',rfl,hv',hw',he'⟩ := s.val_rep y
    rw [← map_add,← he,← he',← map_add]
    exact s.val_eq _ (v+v') _ (by rw [map_add,hv,hv'];rfl) (by
      change cMap i _ (w.1 + w'.1) = _
      rw [map_add,hw,hw',map_add])

lemma conn_eq (z : Z C n) (v : Co B n) (w : Z A (n+1)) (hv : cMap j n v = z.1)
    (hw : cMap i (n+1) w.1 = d B n v) : s.conn n (cl C _ z) = cl A _ w :=
  s.val_eq _ v _ hv hw

lemma ex_conn (n : ℕ) : Exact (hMap j n) (s.conn n) := by
  intro x
  constructor
  · obtain ⟨z,v,w,hz,hv,hw,he⟩ := s.val_rep x
    intro h
    obtain ⟨b,hb⟩ := (show ∃ b, d A n b = w.1 from
      cl_zero.mp (he.trans (show s.val x = 0 from h)))
    have hvz : d B n (v - cMap i n b) = 0 := by
      rw [map_sub,← cMap_d,hb,hw,sub_self]
    refine ⟨cl B n ⟨_,hvz⟩,?_⟩
    rw [hMap_cl,← hz]
    apply congrArg (cl C _)
    apply Subtype.ext
    change cMap j n (v - cMap i n b) = _
    rw [map_sub,(s.coex n).apply_apply_eq_zero,sub_zero,hv]
  · rintro ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := cl_surj _ _ y
    rw [hMap_cl, s.conn_eq _ v.1 0 rfl (by change cMap i _ 0 = _; rw [map_zero,isZ]),map_zero]

lemma conn_ex (n : ℕ) : Exact (s.conn n) (hMap i (n+1)) := by
  intro x
  constructor
  · obtain ⟨w,rfl⟩ := cl_surj _ _ x
    rw [hMap_cl,cl_zero]
    intro h
    obtain ⟨v,hv⟩ := (show ∃ v, d B n v = cMap i _ w.1 from h)
    have hz : d C n (cMap j n v) = 0 := by
      rw [← cMap_d,hv,(s.coex _).apply_apply_eq_zero]
    exact ⟨cl C n ⟨_,hz⟩, s.conn_eq _ v _ rfl hv.symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,v,w,rfl,hv,hw,_⟩ := s.val_rep y
    rw [s.conn_eq _ v _ hv hw,hMap_cl,cl_zero]
    exact ⟨v,hw.symm⟩

lemma inj0 : Injective (hMap i 0) := by
  intro x y
  obtain ⟨v,rfl⟩ := cl_surj _ _ x
  obtain ⟨w,rfl⟩ := cl_surj _ _ y
  rw [hMap_cl,hMap_cl,cl_eq]
  intro h
  exact congrArg (cl A 0) (Subtype.ext (cMap_inj s.inj _ (sub_eq_zero.mp h)))

lemma natural {A' B' C' : Mod D} {i' : Hom A' B'} {j' : Hom B' C'}
    (s' : SES i' j') (a : Arr p A A') (b : Arr p B B') (c : Arr p C C')
    (hi : ∀ u, b.f (i.f u) = i'.f (a.f u)) (hj : ∀ v, c.f (j.f v) = j'.f (b.f v))
    (x : H C n) : s'.conn n (hMap c n x) = hMap a (n+1) (s.conn n x) := by
  obtain ⟨z,v,w,rfl,hv,hw,_⟩ := s.val_rep x
  rw [s.conn_eq z v w hv hw,hMap_cl,hMap_cl]
  apply s'.conn_eq _ (cMap b n v)
  · change cMap j' n (cMap b n v) = cMap c n z.1
    rw [← hv]
    exact funext fun _ => (hj _).symm
  · change cMap i' _ (cMap a _ w.1) = _
    rw [← cMap_d,← hw]
    exact funext fun _ => (hi _).symm

end SES

def pre {n : ℕ} (g : G) (x : Fin n → G) : Fin (n+1) → G := Fin.cons g x
def tl {n : ℕ} (x : Fin (n+1) → G) (i : Fin n) := x i.succ

lemma contract0 (g : G) (x : Fin (n+1) → G) :
    Fin.contractNth 0 (· * ·) (pre g x) = pre (g * x 0) (tl x) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; rfl
  | succ j => rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]; rfl

lemma contract_succ (g : G) (x : Fin (n+1) → G) (j : Fin (n+1)) :
    Fin.contractNth j.succ (· * ·) (pre g x) =
    pre g (Fin.contractNth j (· * ·) x) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)];rfl
  | succ k =>
    simp only [Fin.contractNth, Fin.val_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq]
    rfl

lemma d_pre (A : Mod G) (g : G) (x : Fin (n+1) → G) (u : Co A (n+1)) :
    d A _ u (pre g x) = A.act g (u x) - u (pre (g * x 0) (tl x)) -
      ∑ i : Fin (n+1), ((-1 : ℤ)^(i.val+1)) • u (pre g (Fin.contractNth i (· * ·) x)) := by
  rw [d_apply, Fin.sum_univ_succ,contract0]
  simp only [contract_succ, Fin.val_zero,zero_add,pow_one,neg_smul,one_smul,
    Fin.val_succ, pow_succ _ (_+1),mul_neg,mul_one,Finset.sum_neg_distrib]
  simp only [sub_eq_add_neg,add_assoc]
  rfl

lemma z_pre (u : Z A (n+1)) (g : G) (x : Fin (n+1) → G) :
    A.act g (u.1 x) = u.1 (pre (g * x 0) (tl x)) +
      ∑ i : Fin (n+1), ((-1 : ℤ)^(i.val+1)) • u.1 (pre g (Fin.contractNth i (· * ·) x)) := by
  have h := congrFun (isZ u) (pre g x)
  rw [d_pre,Pi.zero_apply,sub_sub,sub_eq_zero] at h
  exact h

def coind (G V : Type) [Group G] [AddCommGroup V] : Mod G where
  V := G → V
  act g := {
    toFun := fun u x => u (x*g)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  one u := funext fun x => congrArg u (mul_one x)
  mul g h u := funext fun x => congrArg u (mul_assoc x g h).symm

def S0 (A : Mod G) (n : ℕ) : Prop := Subsingleton (H A n)

lemma s0_iff (A : Mod G) (n : ℕ) : S0 A n ↔ ∀ z : Z A n, z.1 ∈ Bd A n := by
  constructor
  · intro h z; exact cl_zero.mp (@Subsingleton.elim _ h _ _)
  · intro h
    constructor
    intro x y
    obtain ⟨u,rfl⟩ := cl_surj _ _ x
    obtain ⟨v,rfl⟩ := cl_surj _ _ y
    exact (cl_zero.mpr (h u)).trans (cl_zero.mpr (h v)).symm

def ev {G M : Type} [Group G] [AddCommGroup M] (t : G) : coind G M →+ M :=
  ⟨⟨fun u => u t, rfl⟩, fun _ _ => rfl⟩
lemma coind_s0 (G M : Type) [Group G] [AddCommGroup M] (n : ℕ) :
    S0 (coind G M) (n+1) := by
  rw [s0_iff]
  intro u
  refine ⟨fun y t => u.1 (pre t y) 1, ?_⟩
  funext x t
  have h := congrArg (ev (M:=M) 1) (z_pre u t x)
  refine (congrArg (ev (M:=M) t) (d_apply (coind G M) n (fun y t => u.1 (pre t y) 1) x)).trans ?_
  simp only [map_add,map_sum,map_zsmul] at h ⊢
  change u.1 x (1*t) = _ at h
  rw [one_mul] at h
  exact h.symm

abbrev F := ZMod 2

lemma d_triv (n : ℕ) (u : (Fin n → G) → F) :
    inhomogeneousCochains.d (Rep.trivial F G F) n u = d (triv G F) n u := by
  funext x
  change (u fun i => x i.succ) + (∑ i : Fin (n+1),
    ((-1 : F) ^ (i.val+1)) • u (Fin.contractNth i (· * ·) x)) =
    (u fun i => x i.succ) + (∑ i : Fin (n+1),
    ((-1 : ℤ) ^ (i.val+1)) • u (Fin.contractNth i (· * ·) x))
  apply congrArg ((u fun i => x i.succ) + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul F,Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma mathlib (G : Type) [Group G] (n : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial F G F) (n+1)) ↔ S0 (triv G F) (n+1) := by
  let V := Rep.trivial F G F
  let K := groupCohomology.inhomogeneousCochains V
  change Subsingleton (K.homology (n+1)) ↔ _
  rw [← ModuleCat.isZero_iff_subsingleton,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    K.exactAt_iff' n (n+1) (n+1+1) (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl),CategoryTheory.ShortComplex.moduleCat_exact_iff,
    s0_iff]
  change (∀ u : Co (triv G F) (n+1), K.d (n+1) (n+1+1) u = 0 →
    ∃ v : Co (triv G F) n, K.d n (n+1) v = u) ↔ _
  have e (m : ℕ) (u : Co (triv G F) m) : K.d m (m+1) u = d (triv G F) m u := by
    have eq : K.d m (m+1) = inhomogeneousCochains.d V m :=
      groupCohomology.inhomogeneousCochains.d_def V m
    exact (CategoryTheory.ConcreteCategory.congr_hom eq u).trans (d_triv m u)
  constructor
  · intro h u
    obtain ⟨v,hv⟩ := h u.1 ((e _ u.1).trans (isZ u))
    exact ⟨v,(e _ v).symm.trans hv⟩
  · intro h u hu
    obtain ⟨v,hv⟩ := (show ∃ v, d (triv G F) n v = u from
      h ⟨u,(e _ u).symm.trans hu⟩)
    exact ⟨v,(e _ v).trans hv⟩

lemma S0.zero (h : S0 A n) (x : H A n) : x = 0 := @Subsingleton.elim _ h _ _

lemma s_of_all (h : ∀ x : H A n, x = 0) : S0 A n :=
  ⟨fun x y => (h x).trans (h y).symm⟩

section
variable {K R S : Type} [AddCommGroup K] [AddCommGroup R] [AddCommGroup S]

lemma inj_ex {f : K →+ R} {g : R →+ S} (h : Exact f g)
    (z : ∀ x, f x = 0) : Injective g := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (h y).mp hy
  exact z _

lemma sur_ex {f : K →+ R} {g : R →+ S} (h : Exact f g)
    (z : ∀ x, g x = 0) : Surjective f := fun y => (h y).mp (z y)

end

namespace SES
variable {i : Hom A B} {j : Hom B C} (s : SES i j)
include s
lemma conn_sur (hb : S0 B (n+1)) : Surjective (s.conn n) :=
  sur_ex (s.conn_ex _) (fun _ => hb.zero _)
lemma conn_inj (hb : S0 B n) : Injective (s.conn n) :=
  inj_ex (s.ex_conn _) (fun x => by rw [hb.zero x,map_zero])

lemma mid (ha : S0 A n) (hc : S0 C n) : S0 B n :=
  s_of_all fun x => by
    obtain ⟨v,rfl⟩ := (s.exact_mid n x).mp (hc.zero _)
    rw [ha.zero v,map_zero]

lemma right (hb : S0 B n) (ha : S0 A (n+1)) : S0 C n :=
  s_of_all fun x => by
    apply s.conn_inj hb; rw [map_zero]; exact ha.zero _

lemma left (hb : S0 B (n+1)) (hc : S0 C n) : S0 A (n+1) :=
  s_of_all fun x => by
    obtain ⟨z,rfl⟩ := s.conn_sur hb x
    rw [hc.zero z,map_zero]

lemma left0 (hb : S0 B 0) : S0 A 0 :=
  s_of_all fun x => s.inj0 ((hb.zero (hMap i 0 x)).trans (map_zero _).symm)
end SES

def Arr.rev {f : Hom A B} (h : Bijective f.f) : Hom B A := by
  let e := AddEquiv.ofBijective f.f h
  refine ⟨e.symm.toAddMonoidHom,fun g y => ?_⟩
  apply e.injective
  change e (e.symm (B.act g y)) = f.f (A.act g (e.symm y))
  rw [e.apply_symm_apply, show f.f (A.act g (e.symm y)) = B.act g (e (e.symm y))
    from f.eqv _ _, e.apply_symm_apply]

lemma isoH {f : Hom A B} (h : Bijective f.f) (n : ℕ) : Bijective (hMap f n) := by
  let e := AddEquiv.ofBijective f.f h
  refine ⟨LeftInverse.injective (g:=hMap (Arr.rev h) n) ?_,
    RightInverse.surjective (g:=hMap (Arr.rev h) n) ?_⟩
  · intro x
    rw [hMap_cmp]
    exact hMap_id _ (fun a => e.symm_apply_apply a) _
  · intro x
    rw [hMap_cmp]
    exact hMap_id _ (fun a => e.apply_symm_apply a) _

lemma isoS {f : Hom A B} (h : Bijective f.f) (n : ℕ) : S0 A n ↔ S0 B n := by
  constructor
  · intro ha; apply s_of_all; intro x
    obtain ⟨y,rfl⟩ := (isoH h n).2 x
    rw [ha.zero y,map_zero]
  · intro hb; apply s_of_all; intro x
    apply (isoH h n).1;rw [map_zero]; exact hb.zero _

def fix (A : Mod G) (a : A) := ∀ g, A.act g a = a

lemma z0_fix (u : Z A 0) : fix A (u.1 (fun _ => 1)) := by
  intro g
  have h := congrFun (isZ u) (fun _ => g)
  rw [d_apply,Fin.sum_univ_one] at h
  have hu (t : Fin 0 → G) : u.1 t = u.1 (fun _ => 1) :=
    congrArg u.1 (Subsingleton.elim _ _)
  rw [hu,hu (Fin.contractNth _ _ _),Fin.val_zero,zero_add,pow_one,
      neg_smul,one_smul,← sub_eq_add_neg,Pi.zero_apply,sub_eq_zero] at h
  exact h

def z0 {a : A} (ha : fix A a) : Z A 0 :=
  ⟨fun _ => a, by
    change d A 0 (fun _ => a) = 0
    funext x
    rw [d_apply,Fin.sum_univ_one,ha,Pi.zero_apply,Fin.val_zero,zero_add,pow_one,neg_smul,
      one_smul,add_neg_cancel]⟩

def h0 {a : A} (ha : fix A a) := cl A 0 (z0 ha)

lemma h0_sur (x : H A 0) : ∃ (a : A) (ha : fix A a), h0 ha = x := by
  obtain ⟨u,rfl⟩ := cl_surj _ _ x
  refine ⟨_,z0_fix u,congrArg _ (Subtype.ext ?_)⟩
  exact funext fun t => congrArg u.1 (Subsingleton.elim _ t)

lemma h0_zero {a : A} (ha : fix A a) : h0 ha = 0 ↔ a = 0 := by
  rw [h0,cl_zero]
  exact ⟨fun h => congrFun (show (z0 ha).1 = 0 from h) (fun _ => 1),
    fun h => funext fun _ => h⟩

lemma h0_eq {a b : A} (ha : fix A a) (hb : fix A b) : h0 ha = h0 hb ↔ a = b := by
  rw [h0,h0,cl_eq]
  exact ⟨fun h => congrFun (show (z0 ha).1 = (z0 hb).1 from sub_eq_zero.mp h) (fun _ => 1),
    fun h => sub_eq_zero.mpr (funext fun _ => h)⟩

lemma Arr.fx (f : Arr p A U) {a : A} (ha : fix A a) : fix U (f.f a) :=
  fun g => (f.eqv g a).symm.trans (congrArg _ (ha _))

lemma hMap_h0 (f : Arr p A U) {a : A} (ha : fix A a) :
    hMap f 0 (h0 ha) = h0 (f.fx ha) := rfl

lemma s0_0 (A : Mod G) : S0 A 0 ↔ ∀ a : A, fix A a → a = 0 := by
  constructor
  · exact fun h a ha => (h0_zero ha).mp (h.zero _)
  · intro h; apply s_of_all; intro x
    obtain ⟨a,ha,rfl⟩ := h0_sur x
    exact (h0_zero ha).mpr (h a ha)

def quot (i : Hom A B) : Mod G where
  V := B ⧸ i.f.range
  act g := QuotientAddGroup.map _ _ (B.act g) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.act g x,i.eqv g x⟩)
  one t := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective i.f.range t
    exact congrArg (QuotientAddGroup.mk' i.f.range) (B.one x)
  mul g h t := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective i.f.range t
    exact congrArg (QuotientAddGroup.mk' i.f.range) (B.mul g h x)

def sur (i : Hom A B) : Hom B (quot i) :=
  ⟨QuotientAddGroup.mk' i.f.range, fun _ _ => rfl⟩

lemma sesQ {i : Hom A B} (hi : Injective i.f) : SES i (sur i) :=
  ⟨hi,fun y => QuotientAddGroup.eq_zero_iff y,QuotientAddGroup.mk'_surjective _⟩

def co (A : Mod G) : Hom A (coind G A.V) :=
  ⟨⟨⟨fun v g => A.act g v, funext fun _ => map_zero _⟩,
    fun _ _ => funext fun _ => map_add _ _ _⟩,
    fun g v => funext fun x => (A.mul x g v).symm⟩
lemma co_inj (A : Mod G) : Injective (co A).f := by
  intro x y h
  exact (A.one x).symm.trans ((congrFun h 1).trans (A.one y))

def shift (A : Mod G) := quot (co A)
abbrev reduceC (A : Mod G) : Hom (coind G A.V) (shift A) := sur (co A)
lemma sesCo (A : Mod G) : SES (co A) (reduceC A) := sesQ (co_inj A)

lemma hMap_mono {i : Hom A B} (hi : Injective i.f) : Injective (hMap i 0) :=
  (sesQ hi).inj0

def Hom.r (p : D →* G) (i : Hom A B) : Hom (res p A) (res p B) :=
  ⟨i.f, fun x => i.eqv (p x)⟩

lemma SES.r {i : Hom A B} {j : Hom B C} (s : SES i j) (p : D →* G) :
    SES (Hom.r p i) (Hom.r p j) := ⟨s.inj,s.ex,s.sur⟩

lemma hMap_comm {U' : Mod D} {p' : D →* G} (a : Arr p A U) (b : Arr p' B U')
    (i : Hom A B) (j : Hom U U') (he : ∀ x, p x = p' x)
    (hf : ∀ x, j.f (a.f x) = b.f (i.f x)) (x : H A n) :
    hMap j n (hMap a n x) = hMap b n (hMap i n x) := by
  rw [hMap_cmp,hMap_cmp]
  exact hMap_congr he hf _

lemma hMap_split {q : G →* D} (f : Arr p A U) (g : Arr q U A)
    (le : ∀ x, p (q x) = x) (lf : ∀ y, g.f (f.f y) = y) (x : H A n) :
    hMap g n (hMap f n x) = x := by
  rw [hMap_cmp]
  exact (hMap_congr (g:=ident A) le lf x).trans (hMap_id _ (fun _ => rfl) _)

lemma restr_coind (p : D →* G) (M : Type) [AddCommGroup M]
    (b : G → G) (r : G → D) (hr : ∀ x, b x * p (r x) = x)
    (hb : ∀ x y, b (x*p y) = b x) (hi : Injective p) (n : ℕ) :
    S0 (res p (coind G M)) (n+1) := by
  have hmul (t : G) (y : D) : r (t*p y) = r t * y := by
    apply hi;rw [map_mul]
    apply mul_left_cancel (a:=b t)
    rw [← mul_assoc,hr,← hb t y,hr]
  rw [s0_iff]
  intro u
  let V := res p (coind G M)
  let e (t : G) : V →+ M := ev t
  let w : Co V n := fun y t => u.1 (pre (r t) y) (b t)
  refine ⟨w,?_⟩
  funext x t
  have h := congrArg (e (b t)) (z_pre u (r t) x)
  refine (congrArg (e t) (d_apply V n w x)).trans ?_
  simp only [map_add,map_sum,map_zsmul] at h ⊢
  change u.1 x (b t * p (r t)) = _ at h
  rw [hr] at h
  change u.1 (pre (r (t * p (x 0))) (tl x)) (b (t * p (x 0))) + _ = _
  rw [hmul,hb]
  exact h.symm

end CGap
end

/-! ## 2. Inflation across a group extension and the single possible obstruction -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {i : D →* E} {p : E →* G} {A B : Mod G} {M N : Mod E} {n : ℕ}

structure Ext (i : D →* E) (p : E →* G) : Prop where
  inj : Injective i
  surj : Surjective p
  exact1 : ∀ x : E, p x = 1 ↔ ∃ y, i y = x

def Fixed (i : D →* E) (f : Arr p A M) : Prop :=
  Injective f.f ∧ ∀ x : M, (∀ y, M.act (i y) x = x) → ∃ a, f.f a = x

def Via (i : D →* E) (e : E) (t : D →* D) := ∀ x, e * i (t x) = i x * e

def conjC (M : Mod E) {e : E} {t : D →* D} (h : Via i e t) :
    Arr t (res i M) (res i M) :=
  ⟨M.act e,fun x z => by
    change M.act e (M.act (i (t x)) z) = M.act (i x) (M.act e z)
    exact (M.mul e (i (t x)) z).symm.trans ((congrArg (fun a => M.act a z) (h x)).trans (M.mul _ _ _))⟩

structure Models (i : D →* E) (p : E →* G) (M : Mod E) (n : ℕ) (A : Mod G) where
  e : A ≃+ H (res i M) n
  comp : ∀ (x : E) (t : D →* D) (h : Via i x t) (v : A),
    e (A.act (p x) v) = hMap (conjC M h) n (e v)

namespace Ext
variable (s : Ext i p)
include s

lemma pi1 (y : D) : p (i y) = 1 := (s.exact1 _).mpr ⟨y,rfl⟩

def lift (s : Ext i p) (x : G) : E := (s.surj x).choose
lemma lift_eq (x : G) : p (s.lift x) = x := (s.surj x).choose_spec

lemma exists_coord (x : E) : ∃ y, s.lift (p x) * i y = x := by
  obtain ⟨y,hy⟩ := (s.exact1 ((s.lift (p x))⁻¹ * x)).mp (by
    rw [map_mul,map_inv,s.lift_eq, inv_mul_cancel])
  exact ⟨y,by rw [hy,mul_inv_cancel_left]⟩

lemma coindK (W : Type) [AddCommGroup W] (n : ℕ) : S0 (res i (coind E W)) (n+1) :=
  restr_coind i W (s.lift ∘ p) (fun x => (s.exists_coord x).choose)
    (fun x => (s.exists_coord x).choose_spec)
    (fun x y => by simp only [comp_apply,map_mul,s.pi1,mul_one]) s.inj n

lemma via (e : E) : ∃ t, Via i e t := by
  choose f hf using fun x => (s.exact1 (e⁻¹ * i x * e)).mp (by
    rw [map_mul,map_mul,map_inv,s.pi1,mul_one,inv_mul_cancel])
  refine ⟨⟨⟨f,s.inj ?_⟩,fun x y => s.inj ?_⟩,?_⟩
  · rw [hf,map_one,mul_one,inv_mul_cancel]
  · change i (f (x*y)) = i (f x * f y)
    rw [map_mul,hf,hf,hf,map_mul];group
  · intro x
    change e * i (f x) = _
    rw [hf,← mul_assoc,mul_inv_cancel_left]

lemma act_eq {x y : E} (eq : p x = p y) {m : M} (h : ∀ z, M.act (i z) m = m) :
    M.act x m = M.act y m := by
  obtain ⟨t,ht⟩ := (s.exact1 (y⁻¹*x)).mp (by rw [map_mul,map_inv,eq,inv_mul_cancel])
  exact calc
    M.act x m = M.act (y * i t) m := by rw [ht,mul_inv_cancel_left]
    _ = M.act y m := by rw [M.mul,h]

def invs (i : D →* E) (M : Mod E) : AddSubgroup M where
  carrier := {m | ∀ y, M.act (i y) m = m}
  zero_mem' := fun _ => map_zero _
  add_mem' := by intro a b ha hb y; rw [map_add,ha y,hb y]
  neg_mem' := by intro a ha y; rw [map_neg,ha y]

lemma stable (M : Mod E) (e : E) (m : invs i M) : M.act e m.1 ∈ invs i M := by
  obtain ⟨t,h⟩ := s.via e
  intro x
  rw [← M.mul, ← h x,M.mul,m.2 (t x)]

def K (s : Ext i p) (M : Mod E) : Mod G where
  V := invs i M
  act g := ((M.act (s.lift g)).comp (invs i M).subtype).codRestrict _ (s.stable _ _)
  one m := Subtype.ext ((s.act_eq (x:=s.lift 1) (y:=1) (M:=M)
    ((s.lift_eq _).trans (map_one p).symm) m.2).trans (M.one m.1))
  mul g h m := Subtype.ext ((s.act_eq (x:=s.lift (g*h)) (y:=s.lift g*s.lift h) (M:=M)
    (by rw [s.lift_eq,map_mul,s.lift_eq,s.lift_eq]) m.2).trans (M.mul _ _ _))

def inc (s : Ext i p) (M : Mod E) : Arr p (s.K M) M :=
  ⟨(invs i M).subtype,fun e m => s.act_eq (M:=M) (s.lift_eq (p e)) m.2⟩

lemma incFixed (M : Mod E) : Fixed i (s.inc M) :=
  ⟨Subtype.val_injective,fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩

variable {f : Arr p A M}
lemma ker_fx (f : Arr p A M) (a : A) (x : D) : M.act (i x) (f.f a) = f.f a := by
  rw [← f.eqv,s.pi1,A.one]

lemma fixed0 (hf : Fixed i f) : Bijective (hMap f 0) := by
  constructor
  · intro x y eq
    obtain ⟨a,ha,rfl⟩ := h0_sur x
    obtain ⟨b,hb,rfl⟩ := h0_sur y
    rw [hMap_h0,hMap_h0,h0_eq] at eq
    exact (h0_eq ha hb).mpr (hf.1 eq)
  · intro x
    obtain ⟨b,hb,rfl⟩ := h0_sur x
    obtain ⟨a,rfl⟩ := hf.2 b (fun _ => hb _)
    have ha : fix A a := by
      intro g
      obtain ⟨y,rfl⟩ := s.surj g
      exact hf.1 ((f.eqv y a).trans (hb y))
    exact ⟨h0 ha,rfl⟩

def eta (f : Arr p A M) : Hom A (coind G M.V) :=
  ⟨⟨⟨fun a g => f.f (A.act g a),funext fun g => by rw [map_zero,map_zero];rfl⟩,
    fun a b => funext fun g => ((f.f.comp (A.act g)).map_add a b)⟩,
    fun g a => funext fun x => congrArg f.f (A.mul x g a).symm⟩

omit s in
lemma eta_inj (hf : Fixed i f) : Injective (eta f).f := by
  intro a b h
  have eq : f.f (A.act 1 a) = f.f (A.act 1 b) := congrFun h 1
  rwa [A.one,A.one,hf.1.eq_iff] at eq

def pull (p : E →* G) (W : Type) [AddCommGroup W] :
    Arr p (coind G W) (coind E W) :=
  ⟨⟨⟨fun u x => u (p x),rfl⟩,fun _ _ => rfl⟩,fun g u => funext fun x =>
    congrArg u (map_mul p x g).symm⟩

lemma pullFixed (W : Type) [AddCommGroup W] : Fixed i (pull p W) := by
  constructor
  · intro a b h
    funext g
    obtain ⟨y,rfl⟩ := s.surj g
    exact congrFun h y
  · intro x hx
    refine ⟨fun g => x (s.lift g),funext fun g => ?_⟩
    obtain ⟨y,hy⟩ := s.exists_coord g
    exact (congrFun (hx y) (s.lift (p g))).symm.trans (congrArg x hy)

omit s in
lemma square (f : Arr p A M) (a : A) :
    (pull p M.V).f ((eta f).f a) = (co M).f (f.f a) :=
  funext fun x => f.eqv x a

def pass (f : Arr p A M) : Arr p (quot (eta f)) (shift M) where
  f := QuotientAddGroup.lift _ ((reduceC M).f.comp (pull p M.V).f) (by
    rintro _ ⟨a,rfl⟩
    exact ((sesCo M).ex _).mpr ⟨f.f a,(square f a).symm⟩)
  eqv x z := by
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (eta f).f.range z
    exact (congrArg (reduceC M).f ((pull p M.V).eqv x v)).trans
      ((reduceC M).eqv x _)

def unpack (s : Ext i p) (f : Arr p A M) : Hom A (s.K M) :=
  ⟨f.f.codRestrict _ (s.ker_fx f),fun g a => Subtype.ext (by
    have h := f.eqv (s.lift g) a
    rw [s.lift_eq] at h
    exact h)⟩

abbrev u (s : Ext i p) (f : Arr p A M) := s.unpack (pass f)

lemma inj_u (hf : Fixed i f) : Injective (s.u f).f := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨v,rfl⟩ := (sesQ (eta_inj hf)).sur z
  have eq : (reduceC M).f ((pull p M.V).f v) = 0 := congrArg (s.inc (shift M)).f hz
  obtain ⟨w,hw⟩ := ((sesCo M).ex _).mp eq
  obtain ⟨a,rfl⟩ := hf.2 w (fun x => co_inj M (calc
    _ = _ := (co M).eqv (i x) w
    _ = _ := by rw [hw,s.ker_fx]))
  exact ((sesQ (eta_inj hf)).ex _).mpr ⟨a,(s.pullFixed M.V).1 ((square _ _).trans hw)⟩

omit s in
lemma shift_natural (M : Mod E) {x : E} {t : D →* D} (h : Via i x t)
    (a : H (res i (shift M)) n) :
    ((sesCo M).r i).conn n (hMap (conjC (shift M) h) n a) =
      hMap (conjC M h) (n+1) (((sesCo M).r i).conn n a) :=
  ((sesCo M).r i).natural ((sesCo M).r i) (conjC M h) (conjC (coind E M.V) h)
    (conjC (shift M) h) (fun y => ((co M).eqv x y).symm)
    (fun y => ((reduceC M).eqv x y).symm) a

def down (s : Ext i p) (r : Models i p M (n+2) A) :
    Models i p (shift M) (n+1) A := by
  let b := AddEquiv.ofBijective (((sesCo M).r i).conn (n+1))
    ⟨((sesCo M).r i).conn_inj (s.coindK _ _),((sesCo M).r i).conn_sur (s.coindK _ _)⟩
  refine ⟨r.e.trans b.symm,fun x t h a => b.injective ?_⟩
  rw [AddEquiv.trans_apply,b.apply_symm_apply,r.comp x t h,AddEquiv.trans_apply]
  exact ((congrArg (hMap (conjC M h) _) (b.apply_symm_apply (r.e a))).symm.trans
    (shift_natural M h (b.symm (r.e a))).symm)

def kMap (s : Ext i p) (M : Mod E) : s.K M →+ H (res i M) 0 where
  toFun x := h0 (A:=res i M) (a:=x.1) x.2
  map_zero' := (h0_zero _).mpr rfl
  map_add' x y := (cl _ _).map_add (z0 (A:=res i M) (a:=x.1) x.2)
    (z0 (A:=res i M) (a:=y.1) y.2)

lemma kMap_bij (M : Mod E) : Bijective (s.kMap M) := by
  constructor
  · intro x y h
    exact Subtype.ext ((h0_eq (A:=res i M) (a:=x.1) (b:=y.1) x.2 y.2).mp h)
  · intro x
    obtain ⟨a,ha,rfl⟩ := h0_sur x
    exact ⟨⟨a,ha⟩,rfl⟩

lemma kMap_eq (M : Mod E) {x : E} {t : D →* D} (h : Via i x t) (a : s.K M) :
    s.kMap M ((s.K M).act (p x) a) = hMap (conjC M h) 0 (s.kMap M a) :=
  (h0_eq (A:=res i M) (a:=((s.K M).act (p x) a).1) (b:=M.act x a.1) _
    ((conjC M h).fx (a:=a.1) a.2)).mpr ((s.inc M).eqv x a)

def v (s : Ext i p) (r : Models i p M 1 B) : Hom (s.K (shift M)) B where
  f := r.e.symm.toAddMonoidHom.comp ((((sesCo M).r i).conn 0).comp (s.kMap _))
  eqv g a := by
    obtain ⟨x,rfl⟩ := s.surj g
    obtain ⟨t,h⟩ := s.via x
    apply r.e.injective
    change r.e (r.e.symm (((sesCo M).r i).conn 0
      (s.kMap _ ((s.K _).act (p x) a)))) = r.e (B.act (p x) (r.e.symm _))
    rw [r.e.apply_symm_apply,r.comp x t h,r.e.apply_symm_apply,s.kMap_eq _ h,shift_natural]
    rfl

lemma pass_comm (f : Arr p A M) (x : coind G M.V) :
    (s.inc (shift M)).f ((s.u f).f ((sur (eta f)).f x)) =
      (reduceC M).f ((pull p M.V).f x) := rfl

lemma row (hf : Fixed i f) (r : Models i p M 1 B) : SES (s.u f) (s.v r) := by
  refine ⟨s.inj_u hf,fun y => ?_,
    r.e.symm.surjective.comp ((((sesCo M).r i).conn_sur (s.coindK _ _)).comp
      (s.kMap_bij _).2)⟩
  change r.e.symm (((sesCo M).r i).conn 0 (s.kMap _ y)) = 0 ↔ _
  rw [map_eq_zero_iff _ r.e.symm.injective,((sesCo M).r i).ex_conn]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha,rfl⟩ := h0_sur z
    obtain ⟨w,rfl⟩ := (s.pullFixed M.V).2 a ha
    exact ⟨(sur (eta f)).f w,(s.kMap_bij _).1 hz⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := (sesQ (eta_inj hf)).sur z
    exact ⟨h0 (A:=res i (coind E M.V)) (a:=(pull p M.V).f w)
      (s.ker_fx (pull p M.V) w),rfl⟩

def Clean (i : D →* E) (p : E →* G) (M : Mod E) (n : ℕ) : Prop :=
  ∀ a b, a + (b+1) = n → ∃ B : Mod G, Nonempty (Models i p M (b+1) B) ∧ S0 B a

lemma upper (hf : Fixed i f) (x : H (quot (eta f)) n) :
    (sesCo M).conn n (hMap (s.inc (shift M)) n (hMap (s.u f) n x)) =
      hMap f (n+1) ((sesQ (eta_inj hf)).conn n x) := by
  rw [hMap_cmp]
  exact (sesQ (eta_inj hf)).natural (sesCo M) f (pull p M.V) (pass f) (square f)
    (fun _ => rfl) x

lemma edge1 (hf : Fixed i f) : Injective (hMap f 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (sesQ (eta_inj hf)).conn_sur (coind_s0 _ _ _) x
  rw [← s.upper hf] at hx
  obtain ⟨z,hz⟩ := ((sesCo M).ex_conn 0 _).mp hx
  obtain ⟨w,rfl⟩ := (s.fixed0 (s.pullFixed M.V)).2 z
  have hy : hMap (sur (eta f)) 0 w = y := by
    apply hMap_mono (s.inj_u hf)
    apply (s.fixed0 (s.incFixed _)).1
    rw [← hz,hMap_cmp,hMap_cmp,hMap_cmp]
    rfl
  exact ((sesQ (eta_inj hf)).ex_conn 0 y).mpr ⟨w,hy⟩

lemma edge_sur (hf : Fixed i f) (hv : Surjective (hMap (s.u f) n))
    (hi : Surjective (hMap (s.inc (shift M)) n)) : Surjective (hMap f (n+1)) := by
  intro x
  obtain ⟨y,rfl⟩ := (sesCo M).conn_sur (coind_s0 _ _ _) x
  obtain ⟨z,rfl⟩ := hi y
  obtain ⟨w,rfl⟩ := hv z
  exact ⟨_,(s.upper hf w).symm⟩

lemma edge_inj (hf : Fixed i f) (hv : Injective (hMap (s.u f) (n+1)))
    (hi : Injective (hMap (s.inc (shift M)) (n+1))) : Injective (hMap f (n+2)) := by
  intro x y eq
  obtain ⟨z,rfl⟩ := (sesQ (eta_inj hf)).conn_sur (coind_s0 _ _ _) x
  obtain ⟨w,rfl⟩ := (sesQ (eta_inj hf)).conn_sur (coind_s0 _ _ _) y
  rw [← s.upper hf,← s.upper hf] at eq
  exact congrArg _ (hv (hi ((sesCo M).conn_inj (coind_s0 _ _ _) eq)))

lemma edge (hf : Fixed i f) (h : Clean i p M n) :
    Surjective (hMap f n) ∧ Injective (hMap f (n+1)) := by
  induction n generalizing M A with
  | zero => exact ⟨(s.fixed0 hf).2,s.edge1 hf⟩
  | succ n ih =>
    obtain ⟨B,⟨r⟩,hb⟩ := h n 0 rfl
    have hs := s.row hf r
    have ht : Clean i p (shift M) n := by
      intro a b e
      obtain ⟨C,⟨k⟩,hc⟩ := h a (b+1) (by omega)
      exact ⟨C,⟨s.down k⟩,hc⟩
    obtain ⟨hu,hv⟩ := ih (s.incFixed _) ht
    exact ⟨s.edge_sur hf (sur_ex (hs.exact_mid _) (fun _ => hb.zero _)) hu,
      s.edge_inj hf (inj_ex (hs.conn_ex _) (fun x => by rw [hb.zero x,map_zero])) hv⟩

lemma iso (hf : Fixed i f) (h : ∀ j, j < n → S0 (res i M) (j+1)) :
    Bijective (hMap f n) := by
  have h' : ∀ k, k ≤ n → Clean i p M k := by
    intro k hk a b he
    let : Subsingleton (H (res i M) (b+1)) := h b (by omega)
    let V := triv G (H (res i M) (b+1))
    let : Subsingleton V.V := (h b (by omega))
    exact ⟨V,⟨⟨AddEquiv.refl _,fun _ _ _ _ => Subsingleton.elim _ _⟩⟩,
      (s0_iff V _).mpr fun z => by
        have hz : z.1 = 0 := funext fun _ => Subsingleton.elim _ _
        rw [hz];exact zero_mem _⟩
  cases n with
  | zero => exact s.fixed0 hf
  | succ n => exact ⟨(s.edge hf (h' n (by omega))).2,(s.edge hf (h' _ le_rfl)).1⟩

lemma whole (hf : Fixed i f) (h : Clean i p M n) (ha : S0 A n) : S0 M n := by
  apply s_of_all
  intro x
  obtain ⟨y,rfl⟩ := (s.edge hf h).1 x
  rw [ha.zero y,map_zero]

lemma corner (hf : Fixed i f) (r : Models i p M 1 B)
    (small : ∀ a b : H B n, a ≠ 0 → b ≠ 0 → a = b)
    (h : ∀ a b, a + (b+1) = n → ∃ C : Mod G, Nonempty (Models i p M (b+2) C) ∧ S0 C a)
    (bad : ¬ Injective (hMap f (n+2))) : Surjective (hMap f (n+1)) := by
  have hs := s.row hf r
  have ht : Clean i p (shift M) n := by
    intro a b e
    obtain ⟨C,⟨k⟩,hc⟩ := h a b e
    exact ⟨C,⟨s.down k⟩,hc⟩
  obtain ⟨hu,hv⟩ := s.edge (s.incFixed _) ht
  refine s.edge_sur hf (sur_ex (hs.exact_mid n) (fun y => ?_)) hu
  by_contra hy
  apply bad
  refine s.edge_inj hf (inj_ex (hs.conn_ex n) ?_) hv
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero]
  · rw [small _ _ hx hy]
    exact (hs.ex_conn n _).mpr ⟨y,rfl⟩

end Ext

lemma zeroes (A : Mod G) (ht : ∀ x : A, x = 0) (n : ℕ) : S0 A n := by
  apply (s0_iff A _).mpr
  intro z
  rw [show z.1 = 0 from funext fun _ => ht _]
  exact zero_mem _

lemma by_bij {f : Arr p A M} (b : Bijective (hMap f n)) : S0 A n ↔ S0 M n := by
  constructor
  · intro h
    apply s_of_all
    intro y
    obtain ⟨x,rfl⟩ := b.2 y
    rw [h.zero x,map_zero]
  · intro h
    exact s_of_all fun x => b.1 ((h.zero _).trans (map_zero _).symm)

lemma Ext.remove (s : Ext i p) (h : ∀ a b, a + b = n →
    (b = 0 → S0 (s.K M) a) ∧ (0 < b → ∃ B : Mod G, Nonempty (Models i p M b B) ∧ S0 B a)) :
    S0 M n :=
  s.whole (s.incFixed M) (fun a b he => (h a (b+1) he).2 (by omega)) ((h n 0 rfl).1 rfl)

lemma Ext.kill (s : Ext i p) (h : ∀ j, j ≤ n → S0 (res i M) j) : S0 M n := by
  apply (by_bij (s.iso (s.incFixed M) (fun j hj => h _ hj))).mp
  apply zeroes
  intro x
  exact (s.kMap_bij M).1 (((h 0 (Nat.zero_le _)).zero _).trans (map_zero _).symm)
end CGap
end

/-! ## 3. Actions on cohomology, averaging and two-primary coefficients -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B C : Mod G} {p : D →* G} {U : Mod D} {n : ℕ}

lemma inner {g : G} {t : G →* G} (f : Arr t A A) (he : ∀ y, g*t y = y*g)
    (hf : ∀ y, f.f y = A.act g y) (x : H A n) : hMap f n x = x := by
  induction n generalizing A with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := h0_sur x
    rw [hMap_h0,h0_eq,hf,ha]
  | succ n ih =>
    obtain ⟨y,rfl⟩ := (sesCo A).conn_sur (coind_s0 _ _ _) x
    have h : Via (MonoidHom.id G) g t := he
    let F : Arr t (shift A) (shift A) := conjC (shift A) h
    rw [← (sesCo A).natural (sesCo A) f
      (show Arr t (coind G A.V) (coind G A.V) from conjC (coind G A.V) h) F
      (fun z => by rw [hf];exact ((co A).eqv g z).symm)
      (fun z => ((reduceC A).eqv g z).symm) y]
    rw [ih F (fun _ => rfl)]

namespace Ext
variable {i : D →* E} {q : E →* G} {M : Mod E} (s : Ext i q)
include s
omit s in
lemma seqVia {e f : E} {u v : D →* D} (a : Via i e u) (b : Via i f v) :
    Via i (e*f) (v.comp u) := by
  intro x
  rw [MonoidHom.comp_apply,mul_assoc,b,← mul_assoc,a,mul_assoc]

omit s in
lemma conj_seq (M : Mod E) {e f : E} {u v : D →* D} (a : Via i e u) (b : Via i f v)
    (z : H (res i M) n) : hMap (conjC M a) n (hMap (conjC M b) n z) =
      hMap (conjC M (seqVia a b)) n z := by
  rw [hMap_cmp]
  exact hMap_congr (f:=(conjC M a).cmp (conjC M b)) (g:=conjC M (seqVia a b))
    (fun _ => rfl) (fun x => (M.mul e f x).symm) z

lemma same {e : E} {u v : D →* D} (a : Via i e u) (b : Via i e v) : u = v :=
  MonoidHom.ext fun x => s.inj (mul_left_cancel ((a x).trans (b x).symm))

lemma conj_same (M : Mod E) {e f : E} {u v : D →* D} (a : Via i e u) (b : Via i f v)
    (eq : q e = q f) (z : H (res i M) n) :
    hMap (conjC M a) n z = hMap (conjC M b) n z := by
  obtain ⟨y,hy⟩ := (s.exact1 (f⁻¹*e)).mp (by rw [map_mul,map_inv,eq,inv_mul_cancel])
  have hx : e = f * i y := by rw [hy,mul_inv_cancel_left]
  obtain ⟨w,h⟩ := s.via (i y)
  have hi : hMap (conjC M h) n z = z := by
    refine inner (g:=y) _ (fun x => s.inj ?_) (fun _ => rfl) z
    rw [map_mul,map_mul,h]
  subst e
  have eq' := s.same a (seqVia b h)
  subst u
  exact (conj_seq M b h z).symm.trans (congrArg _ hi)

lemma auxVia (g : G) : Via i (s.lift g) (s.via (s.lift g)).choose := (s.via (s.lift g)).choose_spec

def layer (s : Ext i q) (M : Mod E) (n : ℕ) : Mod G where
  V := H (res i M) n
  act g := hMap (conjC M (s.auxVia g)) n
  one z := (s.conj_same M (s.auxVia 1)
    (show Via i 1 (MonoidHom.id D) from fun x => by simp)
    ((s.lift_eq _).trans (map_one q).symm) z).trans
      (hMap_id (conjC M (show Via i 1 (MonoidHom.id D) from fun x => by simp))
        (fun x => M.one x) z)
  mul g h z := (s.conj_same M (s.auxVia (g*h)) (seqVia (s.auxVia g) (s.auxVia h))
    (by rw [map_mul,s.lift_eq,s.lift_eq,s.lift_eq]) z).trans
    (conj_seq M (s.auxVia g) (s.auxVia h) z).symm

def model (s : Ext i q) (M : Mod E) (n : ℕ) :
    Models i q M n (s.layer M n) :=
  ⟨AddEquiv.refl _,fun y _ h x => s.conj_same M (s.auxVia (q y)) h (s.lift_eq _) x⟩

lemma top (M : Mod E) (l : ∀ j, j < n → S0 (res i M) j)
    (h : ∀ z : H (res i M) n,
      (∀ x t (b : Via i x t), hMap (conjC M b) n z = z) → z = 0) : S0 M n := by
  have ho : ∀ j, S0 (res i M) j → ∀ a, S0 (s.layer M j) a :=
    fun _ hj _ => zeroes _ hj.zero _
  have ht : S0 (s.layer M n) 0 := by
    rw [s0_0]
    intro z hz
    exact h z fun x t b => ((s.model M n).comp x t b z).symm.trans
      (congrArg (s.model M n).e (hz _))
  cases n with
  | zero =>
    have hi := s.fixed0 (s.incFixed M)
    refine (by_bij hi).mp ?_
    rw [s0_0]
    intro x hx
    apply (s.kMap_bij _).1
    rw [map_zero]
    exact h _ fun y t b => (s.kMap_eq M b x).symm.trans (congrArg _ (hx _))
  | succ n =>
    refine s.whole (s.incFixed _) (fun a b hab => ⟨_,⟨s.model M (b+1)⟩,?_⟩) ?_
    · by_cases h0 : a = 0
      · subst a
        rw [zero_add] at hab
        rw [hab];exact ht
      · exact ho _ (l _ (by omega)) _
    · exact zeroes _ (fun x => (s.kMap_bij _).1
        (((l 0 (by omega)).zero _).trans (map_zero _).symm)) _

omit s in
lemma infFixed (i : D →* E) (q : E →* G) (A : Mod G) : Fixed i (restrict q A) :=
  ⟨injective_id,fun x _ => ⟨x,rfl⟩⟩
end Ext

lemma prodL (G D : Type) [Group G] [Group D] :
    Ext (MonoidHom.inl G D) (MonoidHom.snd G D) :=
  ⟨fun _ _ e => congrArg Prod.fst e,fun x => ⟨(1,x),rfl⟩,fun x =>
    ⟨fun h => ⟨x.1,Prod.ext rfl h.symm⟩,by rintro ⟨y,rfl⟩;rfl⟩⟩
lemma prodR (G D : Type) [Group G] [Group D] :
    Ext (MonoidHom.inr G D) (MonoidHom.fst G D) :=
  ⟨fun _ _ e => congrArg Prod.snd e,fun x => ⟨(x,1),rfl⟩,fun x =>
    ⟨fun h => ⟨x.2,Prod.ext h.symm rfl⟩,by rintro ⟨y,rfl⟩;rfl⟩⟩

def pullT (p : D →* G) (W : Type) [AddCommGroup W] : Arr p (triv G W) (triv D W) :=
  ⟨AddMonoidHom.id _,fun _ _ => rfl⟩

lemma res_triv {W : Type} [AddCommGroup W] (p : D →* G) (B : Mod G)
    (e : B.V ≃+ W) (h : ∀ g x, B.act (p g) x = x) (n : ℕ) :
    S0 (res p B) n ↔ S0 (triv D W) n :=
  isoS (f:=⟨e.toAddMonoidHom,fun g x => congrArg e (h g x)⟩) e.bijective n

lemma hMap_nsmul (f : Hom A A) (m : ℕ) (hf : ∀ x, f.f x = m • x) (x : H A n) :
    hMap f n x = m • x := by
  obtain ⟨z,rfl⟩ := cl_surj _ _ x
  rw [hMap_cl,← map_nsmul]
  exact congrArg (cl A n) (Subtype.ext (funext fun _ => hf _))

def trace [Fintype G] (A : Mod G) : Hom (coind G A.V) A where
  f := {
    toFun := fun x => ∑ g : G, A.act g⁻¹ (x g)
    map_zero' := Finset.sum_eq_zero fun _ _ => map_zero _
    map_add' := fun x y => by
      change (∑ g : G, A.act g⁻¹ (x g + y g)) = _
      simp only [map_add,Finset.sum_add_distrib] }
  eqv y x := by
    change (∑ g : G, A.act g⁻¹ (x (g*y))) = A.act y (∑ g : G, A.act g⁻¹ (x g))
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun g => by
      simp only [Equiv.coe_mulRight,← A.mul,mul_inv_rev,mul_inv_cancel_left])

lemma annih [Finite G] (x : H A (n+1)) : Nat.card G • x = 0 := by
  let := Fintype.ofFinite G
  have ht (a : A) : ((trace A).cmp (co A)).f a = Nat.card G • a := by
    change (∑ g : G, A.act g⁻¹ (A.act g a)) = _
    simp only [← A.mul,inv_mul_cancel,A.one,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]
  rw [← hMap_nsmul ((trace A).cmp (co A)) _ ht,← hMap_cmp,
    (coind_s0 G A.V n).zero (hMap (co A) _ x),map_zero]

section
variable {R S : Type} [AddCommGroup R] [AddCommGroup S]
def PT (R : Type) [AddCommGroup R] : Prop := ∀ x : R, ∃ k : ℕ, (2 ^ k : ℕ) • x = 0

lemma odd_cancel {m : ℕ} (hm : Odd m) (h : PT R) {x : R} (hx : m • x = 0) : x = 0 := by
  obtain ⟨k,hk⟩ := h x
  obtain ⟨a,b,hb⟩ := ((Nat.coprime_two_left.mpr hm).pow_left k).isCoprime
  have hz := congrArg (fun d : ℤ => d • x) hb
  simp only [add_smul,mul_smul,natCast_zsmul,hk,hx,smul_zero,add_zero,one_smul] at hz
  exact hz.symm

lemma pt_sub (f : R →+ S) (hf : Injective f) (h : PT S) : PT R := by
  intro x
  obtain ⟨k,hk⟩ := h (f x)
  exact ⟨k,hf (by rw [map_nsmul,hk,map_zero])⟩

lemma pt_img (f : R →+ S) (hf : Surjective f) (h : PT R) : PT S := by
  intro x
  obtain ⟨y,rfl⟩ := hf x
  obtain ⟨k,hk⟩ := h y
  exact ⟨k,by rw [← map_nsmul,hk,map_zero]⟩

lemma pt_pi {ι : Type} [Finite ι] (h : PT R) : PT (ι → R) := by
  classical
  let := Fintype.ofFinite ι
  intro x
  choose k hk using fun i => h (x i)
  refine ⟨Finset.univ.sup k,funext fun i => ?_⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f:=k) (Finset.mem_univ i))
  change (2 ^ Finset.univ.sup k : ℕ) • x i = 0
  rw [hd,pow_add,mul_comm,mul_smul,hk,smul_zero]
end

lemma pt_H [Finite G] (h : PT A.V) (n : ℕ) : PT (H A n) :=
  pt_img (cl A n) (cl_surj _ _) (pt_sub (Z A n).subtype Subtype.val_injective (pt_pi h))

lemma odd_s0 [Finite G] (ho : Odd (Nat.card G)) (h : PT A.V) (n : ℕ) : S0 A (n+1) :=
  s_of_all fun x => odd_cancel ho (pt_H h _) (annih x)

lemma Ext.odd [Finite G] [Finite D] {i : D →* E} {q : E →* G} (s : Ext i q) (M : Mod E)
    (ho : Odd (Nat.card G)) (hm : PT M.V) (n : ℕ)
    (h : ∀ z : H (res i M) (n+1),
      (∀ x t (b : Via i x t), hMap (conjC M b) (n+1) z = z) → z = 0) :
    S0 M (n+1) := by
  refine s.whole (s.incFixed M) (fun a b e => ⟨_,⟨s.model M (b+1)⟩,?_⟩)
    (odd_s0 ho (pt_sub (s.inc M).f (s.incFixed M).1 hm) n)
  cases a with
  | zero =>
    rw [zero_add] at e
    rw [e,s0_0]
    intro z hz
    exact h z fun x t b => ((s.model M _).comp x t b z).symm.trans
      (congrArg (s.model M _).e (hz _))
  | succ a => exact odd_s0 ho (pt_H (A:=res i M) hm _) _

def Clear (G : Type) [Group G] (m : ℕ) : Prop :=
  ∀ W : Type, ∀ [AddCommGroup W], PT W → ∀ a, a < m → S0 (triv G W) (a+1)

lemma Ext.simple {i : D →* E} {q : E →* G} (s : Ext i q) {m : ℕ}
    (h : Clear D m) (ha : PT A.V) (hn : n ≤ m) :
    Bijective (hMap (restrict q A) n) := by
  apply s.iso (Ext.infFixed i q A)
  intro a hlt
  exact (res_triv i (res q A) (AddEquiv.refl A.V)
    (fun g x => by change A.act (q (i g)) x = x;rw [s.pi1];exact A.one x) _).mpr
    (h _ ha a (by omega))

lemma Ext.clear {i : D →* E} {q : E →* G} (s : Ext i q) {m : ℕ}
    (h : Clear D m) (k : Clear G m) : Clear E m := by
  intro W _ hw a ha
  exact (by_bij (s.simple (A:=triv G W) h hw ha)).mp (k _ hw _ ha)

lemma clear1 (G : Type) [Group G] [Subsingleton G] (m : ℕ) : Clear G m := by
  intro W _ h a _
  exact odd_s0 (by rw [Nat.card_unique];decide) h a

lemma fixed_pt {A : Type} [AddCommGroup A] (h : PT A) {x : A} (hx : x ≠ 0) :
    ∃ y : A, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  obtain ⟨k,hk⟩ := h x
  induction k generalizing x with
  | zero => simp at hk;contradiction
  | succ k ih =>
    by_cases e : (2 : ℕ) • x = 0
    · exact ⟨x,hx,e⟩
    · exact ih e (by rw [← mul_smul,← pow_succ,hk])
end CGap
end

/-! ## 4. Alternating projection onto the part supported on all product factors -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B : Mod G} {n : ℕ} {ι : Type} [DecidableEq ι]

def sameA (A : Mod G) (t : G →* G) (h : ∀ g z, A.act (t g) z = A.act g z) :
    Arr t A A := ⟨AddMonoidHom.id _,h⟩

structure Coordinate (t : G →* G) (k : G →* D) (i : D →* G) : Prop where
  ki : ∀ x, k (i x) = x
  ti : ∀ x, t (i x) = 1
  kt : ∀ x, k (t x) = 1
  split : ∀ x, t x * i (k x) = x

namespace Coordinate
variable {t : G →* G} {k : G →* D} {i : D →* G} (c : Coordinate t k i)
include c
lemma idem (x : G) : t (t x) = t x := by
  have h := c.split (t x)
  rwa [c.kt,map_one,mul_one] at h

lemma ext : Ext i t.rangeRestrict := by
  refine ⟨fun a b h => by simpa only [c.ki] using congrArg k h,t.rangeRestrict_surjective,
    fun x => ⟨fun h => ⟨k x,?_⟩,?_⟩⟩
  · have e : t x = 1 := congrArg Subtype.val h
    simpa only [e,one_mul] using c.split x
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (c.ti y)

def rel (k : G →* D) (A : Mod G) : Mod G where
  V := D → A.V
  act g := {
    toFun := fun f x => A.act g (f (x*k g))
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  one f := funext fun x => by simp only [map_one,mul_one,A.one];rfl
  mul a b f := funext fun x => by
    change A.act (a*b) (f (x*k (a*b))) = A.act a (A.act b (f (x*k a*k b)))
    rw [map_mul,mul_assoc,A.mul]

def unitC (k : G →* D) (A : Mod G) : Hom A (rel k A) :=
  ⟨⟨⟨fun a _ => a,rfl⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

omit c in
lemma unit_inj (k : G →* D) (A : Mod G) : Injective (unitC k A).f :=
  fun _ _ h => congrFun h 1

variable (ht : ∀ g z, A.act (t g) z = A.act g z)
include ht
lemma kerAct (x : D) (z : A) : A.act (i x) z = z := by
  rw [← ht,c.ti,A.one]

lemma rel_zero (n : ℕ) : S0 (res i (rel k A)) (n+1) := by
  let f : Hom (res i (rel k A)) (coind D A.V) :=
    ⟨AddMonoidHom.id _,fun x a => funext fun y => by
      change A.act (i x) (a (y*k (i x))) = a (y*x)
      rw [c.kerAct ht,c.ki]⟩
  exact (isoS (f:=f) (show Bijective id from bijective_id) _).mpr (coind_s0 _ _ _)

def embed (_c : Coordinate t k i) (ht : ∀ g z, A.act (t g) z = A.act g z) :
    Arr t.rangeRestrict (res t.range.subtype A) (rel k A) :=
  ⟨(unitC k A).f,fun x a => funext fun _ => ht x a⟩

lemma embed_fixed : Fixed i (c.embed ht) := by
  refine ⟨unit_inj _ _,fun x h => ⟨x 1,funext fun y => ?_⟩⟩
  have e : A.act (i y) (x (1*k (i y))) = x 1 := congrFun (h y) 1
  rw [c.kerAct ht,c.ki,one_mul] at e
  exact e.symm

def erase (c : Coordinate t k i) (ht : ∀ g z, A.act (t g) z = A.act g z) :
    Arr t (rel k A) (rel k A) :=
  ⟨⟨⟨fun x _ => x 1,rfl⟩,fun _ _ => rfl⟩,fun x a => funext fun y => by
    change A.act (t x) (a (1*k (t x))) = A.act x (a 1)
    rw [c.kt,one_mul,ht]⟩

lemma rel_eq (x : H (rel k A) n) : hMap (c.erase ht) n x = x := by
  obtain ⟨y,rfl⟩ := (c.ext.iso (c.embed_fixed ht) (fun j _ => c.rel_zero ht j)).2 x
  rw [hMap_cmp]
  exact hMap_congr (f:=(c.erase ht).cmp (c.embed ht)) (g:=c.embed ht)
    (fun x => Subtype.ext (c.idem x)) (fun _ => rfl) _

lemma into_zero {x : H A n} (hx : hMap (sameA A t ht) n x = 0) :
    hMap (unitC k A) n x = 0 := by
  rw [← c.rel_eq ht (hMap (unitC k A) n x),hMap_cmp]
  have h : (c.erase ht).cmp (unitC k A) = (unitC k A).cmp (sameA A t ht) := rfl
  rw [h,← hMap_cmp,hx,map_zero]
end Coordinate

lemma same_quot (f : Hom A B) {t : G →* G} (h : ∀ g z, B.act (t g) z = B.act g z)
    (g : G) (x : quot f) : (quot f).act (t g) x = (quot f).act g x := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective f.f.range x
  exact congrArg (sur f).f (h g a)

lemma project {R S : Type} [AddCommGroup R] [AddCommGroup S] (v : R →+ S)
    (a : ι → R →+ R) (s : Finset ι)
    (comm : ∀ i ∈ s, ∀ j ∈ s, ∀ x, a i (a j x) = a j (a i x))
    (idem : ∀ i ∈ s, ∀ x, a i (a i x) = a i x)
    (x : S) (lift : ∃ y, v y = x) (zero : ∀ i ∈ s, ∀ y, v y = x → v (a i y) = 0) :
    ∃ y, v y = x ∧ ∀ i ∈ s, a i y = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := lift
    exact ⟨y,hy,by simp⟩
  | @insert i s hi ih =>
    have ins : ∀ j ∈ s, j ∈ insert i s := fun _ h => Finset.mem_insert_of_mem h
    have here := Finset.mem_insert_self i s
    obtain ⟨y,hy,hs⟩ := ih (fun j hj k hk => comm j (ins j hj) k (ins k hk))
      (fun j hj => idem j (ins j hj)) (fun j hj => zero j (ins j hj))
    refine ⟨y - a i y,by rw [map_sub,hy,zero i here y hy,sub_zero],fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [map_sub,idem _ here,sub_self]
    · rw [map_sub,comm _ (ins _ hj) _ here,hs _ hj,map_zero,sub_zero]

open Coordinate
lemma cross (t : ι → G →* G) (k : ι → G →* D) (i : ι → D →* G)
    (c : ∀ j, Coordinate (t j) (k j) (i j)) (sep : ∀ j l, j ≠ l → ∀ x, k j (t l x) = k j x)
    (comm : ∀ j l x, t j (t l x) = t l (t j x)) (s : Finset ι) (lt : n < s.card)
    (ht : ∀ j ∈ s, ∀ g z, A.act (t j g) z = A.act g z)
    (x : H A n) (hx : ∀ j (h : j ∈ s), hMap (sameA A (t j) (ht j h)) n x = 0) :
    x = 0 := by
  classical
  induction n generalizing s A with
  | zero =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp lt
    obtain ⟨a,ha,rfl⟩ := h0_sur x
    exact hx j hj
  | succ n ih =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    let f := unitC (k j) A
    have se := sesQ (unit_inj (k j) A)
    have ex : ∃ y, se.conn n y = x :=
      (se.conn_ex n _).mp ((c j).into_zero (ht j hj) (hx j hj))
    let r := s.erase j
    have hb (l) (hl : l ∈ r) (g : G) (z : rel (k j) A) :
        (rel (k j) A).act (t l g) z = (rel (k j) A).act g z := by
      funext y
      change A.act (t l g) (z (y*k j (t l g))) = A.act g (z (y*k j g))
      rw [sep j l (Finset.mem_erase.mp hl).1.symm,ht _ (Finset.mem_erase.mp hl).2]
    have hq (l) (hl : l ∈ r) := same_quot f (hb l hl)
    let b (l : ι) (hl : l ∈ r) := sameA (quot f) (t l) (hq l hl)
    let d (l : ι) := if h : l ∈ r then hMap (b l h) n else 0
    have db (l : ι) (hl : l ∈ r) : d l = hMap (b l hl) n := dif_pos hl
    have hc (l) (hl : l ∈ r) (m) (hm : m ∈ r) (y) : d l (d m y) = d m (d l y) := by
      rw [db l hl,db m hm,hMap_cmp,hMap_cmp]
      exact hMap_congr (f:=(b l hl).cmp (b m hm)) (g:=(b m hm).cmp (b l hl))
        (comm m l) (fun _ => rfl) _
    have hd (l) (hl : l ∈ r) (y) : d l (d l y) = d l y := by
      rw [db l hl,hMap_cmp]
      exact hMap_congr (f:=(b l hl).cmp (b l hl)) (g:=b l hl) (c l).idem (fun _ => rfl) _
    have he (l) (hl : l ∈ r) (y) (hy : se.conn n y = x) : se.conn n (d l y) = 0 := by
      have lm := (Finset.mem_erase.mp hl).2
      rw [db l hl,se.natural se (sameA A (t l) (ht l lm)) (sameA _ (t l) (hb l hl))
        (b l hl) (fun _ => rfl) (fun _ => rfl),hy,hx l lm]
    obtain ⟨y,rfl,hy⟩ := project (se.conn n) d r hc hd x ex he
    have lt' : n < r.card := by
      unfold r
      rw [Finset.card_erase_of_mem hj]
      omega
    have hz := ih r lt' hq y (fun l hl => by rw [← show d l = hMap (sameA _ _ (hq l hl)) n from db _ hl];exact hy l hl)
    rw [hz,map_zero]

section
variable (G D : Type) [Group G] [Group D]
def drop (s : Finset ι) : ((ι → G) × D) →* ((ι → G) × D) where
  toFun x := (fun i => if i ∈ s then 1 else x.1 i,x.2)
  map_one' := Prod.ext (funext fun _ => by simp) rfl
  map_mul' x y := Prod.ext (funext fun i => by
    simp only [Prod.fst_mul,Pi.mul_apply];split <;> simp) rfl

def insertAt (j : ι) : G →* ((ι → G) × D) where
  toFun x := (Pi.mulSingle j x,1)
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mulSingle_mul,Prod.mk_mul_mk,one_mul]

def readAt (j : ι) : ((ι → G) × D) →* G :=
  ⟨⟨fun x => x.1 j,rfl⟩,fun _ _ => rfl⟩

lemma axis (j : ι) : Coordinate (drop G D {j}) (readAt G D j) (insertAt G D j) := by
  constructor
  · intro x;change (Pi.mulSingle j x : ι → G) j = _;simp
  · intro x
    refine Prod.ext ?_ rfl
    funext l
    by_cases h : l = j <;> simp [drop,insertAt,Pi.mulSingle_apply,h]
  · intro x
    change (if j ∈ ({j} : Finset ι) then (1 : G) else x.1 j) = 1
    simp
  · intro x
    apply Prod.ext
    · funext l
      change (if l ∈ ({j} : Finset ι) then (1 : G) else x.1 l) * (Pi.mulSingle j (x.1 j) : ι → G) l = _
      by_cases h : l = j <;> simp [h]
    · exact mul_one _

lemma drop_comp (s u : Finset ι) (x : (ι → G) × D) :
    drop G D s (drop G D u x) = drop G D (s ∪ u) x := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j ∈ s <;> simp [drop,h]
end

def pullH (p : D →* G) {R : Type} [AddCommGroup R] (n : ℕ) :=
  hMap (pullT p R) n

variable {R : Type} [AddCommGroup R]

lemma pull_comp (p : D →* G) (q : E →* D) (x : H (triv G R) n) :
    pullH q n (pullH p n x) = pullH (p.comp q) n x := hMap_cmp (pullT q R) (pullT p R) x

lemma pull_id (x : H (triv G R) n) : pullH (MonoidHom.id G) n x = x :=
  hMap_id (pullT _ R) (fun _ => rfl) _

lemma pull_congr {p q : D →* G} (h : ∀ x, p x = q x) (x : H (triv G R) n) :
    pullH p n x = pullH q n x := by rw [MonoidHom.ext h]

def alt (s : Finset ι) {W : Type} [AddCommGroup W] (f : Finset ι → W) : W :=
  ∑ t ∈ s.powerset, (-1 : ℤ)^t.card • f t

lemma alt_pair {W : Type} [AddCommGroup W] {s : Finset ι} {j : ι}
    (hj : j ∈ s) (f : Finset ι → W) (h : ∀ t, f (insert j t) = f t) : alt s f = 0 := by
  unfold alt
  rw [← Finset.insert_erase hj,Finset.sum_powerset_insert (Finset.notMem_erase j s),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have hn : j ∉ t := fun h => (Finset.notMem_erase j s) ((Finset.mem_powerset.mp ht) h)
  rw [Finset.card_insert_of_notMem hn,h,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]

omit [DecidableEq ι] in
lemma alt_map {W V : Type} [AddCommGroup W] [AddCommGroup V]
    (a : W →+ V) (s : Finset ι) (f : Finset ι → W) :
    a (alt s f) = alt s (fun t => a (f t)) := by simp only [alt,map_sum,map_zsmul]

lemma alternating (x : H (triv ((ι → G) × D) R) n) (s : Finset ι) (hn : n < s.card) :
    alt s (fun t => pullH (drop G D t) n x) = 0 := by
  apply cross (fun j => drop G D {j}) (readAt G D) (insertAt G D) (axis G D) _ _ s hn
    (fun _ _ _ _ => rfl)
  · intro j hj
    change pullH (drop G D {j}) n (alt s _) = 0
    rw [alt_map]
    apply alt_pair hj
    intro t
    rw [pull_comp,pull_comp]
    apply pull_congr
    intro y
    simp only [MonoidHom.comp_apply,drop_comp]
    have h : insert j t ∪ ({j} : Finset ι) = t ∪ {j} := by
      ext z
      simp
    rw [h]
  · intro j l h x
    change (if j ∈ ({l} : Finset ι) then (1 : G) else x.1 j) = x.1 j
    simp [h]
  · intro j l x
    rw [drop_comp,drop_comp,Finset.union_comm]

lemma alt_last {W : Type} [AddCommGroup W] {s : Finset ι} (hs : s.Nonempty)
    (f : Finset ι → W) (h : alt s f = 0) (x : W)
    (hx : ∀ t, t ⊂ s → f t = x) : f s = x := by
  obtain ⟨i,hi⟩ := hs
  have hc := alt_pair hi (fun _ => x) (fun _ => rfl)
  have e : alt s f - alt s (fun _ => x) = (-1 : ℤ)^s.card • (f s - x) := by
    unfold alt
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr (by exact le_rfl)),smul_sub]
    intro t ht he
    rw [hx t (lt_of_le_of_ne (Finset.mem_powerset.mp ht) he),sub_self]
  rw [h,hc,sub_zero] at e
  have a := congrArg (fun w : W => (-1 : ℤ)^s.card • w) e
  simp only [smul_zero,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at a
  exact sub_eq_zero.mp a.symm
end CGap
end

/-! ## 5. The field with 128 elements and the auxiliary affine group -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {V W R Y : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup R] [AddCommGroup Y]
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev K7 := GaloisField 2 7
abbrev mu (a : V →+ W) : Multiplicative V →* Multiplicative W :=
  AddMonoidHom.toMultiplicative a
abbrev Coh (V R : Type) [AddCommGroup V] [AddCommGroup R] (n : ℕ) :=
  H (triv (Multiplicative V) R) n
abbrev dual (a : V →+ W) {R : Type} [AddCommGroup R] (n : ℕ) :
    Coh W R n →+ Coh V R n := pullH (mu a) n
lemma dual_comp (a : V →+ W) (b : Y →+ V) (x : Coh W R n) :
    dual b n (dual a n x) = dual (a.comp b) n x := pull_comp _ _ x

lemma dual_id (a : V →+ V) (h : ∀ x, a x = x) (x : Coh V R n) : dual a n x = x :=
  (pull_congr (p:=mu a) (q:=MonoidHom.id _) (fun v => congrArg Multiplicative.ofAdd
    (h v.toAdd)) x).trans (pull_id x)

lemma pull_const {p : D →* G} (hp : ∀ x, p x = 1) (x : H (triv G R) (n+1)) :
    pullH p (n+1) x = 0 := by
  let u : D →* Unit := 1
  let v : Unit →* G := 1
  have hz : S0 (triv Unit R) (n+1) := by
    let f : Hom (triv Unit R) (coind Unit R) :=
      ⟨⟨⟨fun x _ => x,rfl⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    exact (isoS (f:=f) ⟨fun _ _ h => congrFun h 1,fun a =>
      ⟨a 1,funext fun t => congrArg a (Subsingleton.elim _ t)⟩⟩ _).mpr (coind_s0 _ _ _)
  rw [pull_congr (p:=p) (q:=v.comp u) hp,← pull_comp,hz.zero (pullH v _ x),map_zero]

lemma dual_zero (a : V →+ W) (h : ∀ x, a x = 0) (x : Coh W R (n+1)) :
    dual a (n+1) x = 0 :=
  pull_const (p:=mu a) (fun v => congrArg Multiplicative.ofAdd (h v.toAdd)) _

def collect (ι V : Type) [Fintype ι] [AddCommGroup V] :
    ((ι → Multiplicative V) × Multiplicative V) →* Multiplicative V where
  toFun x := Multiplicative.ofAdd ((∑ i, (x.1 i).toAdd) + x.2.toAdd)
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (∑ i, ((x.1 i).toAdd + (y.1 i).toAdd)) + (x.2.toAdd + y.2.toAdd) =
      ((∑ i, (x.1 i).toAdd) + x.2.toAdd) + ((∑ i, (y.1 i).toAdd) + y.2.toAdd)
    rw [Finset.sum_add_distrib];abel

def bundle (a : ι → V →+ V) (b : V →+ V) :
    Multiplicative V →* ((ι → Multiplicative V) × Multiplicative V) :=
  ⟨⟨fun x => (fun i => mu (a i) x,mu b x),Prod.ext (funext fun _ => map_one _) (map_one _)⟩,
    fun _ _ => Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)⟩

def Aff (a : K7 → V →+ V) :=
  ∀ x y v, a (x+y) v + a 0 v = a x v + a y v

lemma sum_rule (a : K7 → V →+ V) (ha : Aff a) (b : ι → K7) (t : Finset ι)
    (u : Multiplicative V) :
    collect ι V (drop (Multiplicative V) (Multiplicative V) t
      (bundle (fun i => a (b i) - a 0) (a 0) u)) =
      mu (a (∑ i ∈ Finset.univ \ t, b i)) u := by
  let g : K7 →+ V := ⟨⟨fun x => a x u.toAdd - a 0 u.toAdd,sub_self _⟩,fun x y => by
    dsimp
    have h := ha x y u.toAdd
    rw [eq_sub_iff_add_eq.mpr h]
    abel⟩
  apply Multiplicative.toAdd.injective
  change (∑ i, (if i ∈ t then 1 else mu (a (b i) - a 0) u).toAdd) + a 0 u.toAdd = _
  have e (i : ι) : (if i ∈ t then 1 else mu (a (b i) - a 0) u).toAdd =
      if i ∈ Finset.univ \ t then g (b i) else 0 := by
    by_cases h : i ∈ t <;> simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,h] <;>
      simp
    rfl
  simp only [e,Finset.sum_ite_mem,Finset.univ_inter,← map_sum]
  exact sub_add_cancel _ _

lemma poly (R : Type) [AddCommGroup R] (a : K7 → V →+ V) (ha : Aff a) (hn : n ≤ 6) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (v : Finset d → K7),
      (Finset.univ : Finset d).Nonempty ∧ v Finset.univ = 0 ∧ (∀ s, s ⊂ Finset.univ → v s ≠ 0) ∧
      ∀ x : Coh V R n, alt Finset.univ (fun s => dual (a (v s)) n x) = 0 := by
  let b := Module.finBasis F K7
  let D := Fin (Module.finrank F K7)
  let v := fun s : Finset D => ∑ i ∈ Finset.univ \ s, b i
  refine ⟨D,inferInstance,inferInstance,v,?_,by simp [v],?_,?_⟩
  · apply Finset.card_pos.mp
    rw [Finset.card_univ,Fintype.card_fin,GaloisField.finrank _ (by decide : 7 ≠ 0)]
    decide
  · intro s hs e
    obtain ⟨j,hj,hs⟩ := Finset.ssubset_iff_exists_subset_erase.mp hs
    have hj' : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨hj,fun h =>
      (Finset.notMem_erase j _) (hs h)⟩
    exact one_ne_zero ((linearIndependent_iff'.mp b.linearIndependent)
      _ (fun _ => 1) (by simpa only [one_smul] using e) j hj')
  · intro x
    have lt : n < (Finset.univ : Finset D).card := by
      rw [Finset.card_univ,Fintype.card_fin,GaloisField.finrank _ (by decide : 7 ≠ 0)]
      omega
    have h := congrArg (pullH (bundle (fun i => a (b i) - a 0) (a 0)) (R:=R) n)
      (alternating (pullH (collect D V) n x) _ lt)
    rw [map_zero,alt_map] at h
    refine (congrArg (alt (Finset.univ : Finset D)) (funext fun s => ?_)).trans h
    rw [pull_comp,pull_comp]
    exact pull_congr (p:=mu (a (v s))) (q:=_) (fun u => (sum_rule a ha b s u).symm) x

lemma poly_fixed (a : K7 → V →+ V) (ha : Aff a) (hn : n ≤ 6) (x : Coh V R n)
    (h : ∀ t, t ≠ 0 → dual (a t) n x = x) : dual (a 0) n x = x := by
  obtain ⟨d,ft,de,v,hs,hv,hne,e⟩ := poly R a ha hn
  have z := alt_last hs _ (e x) x (fun s he => h _ (hne s he))
  rwa [hv] at z

omit [Fintype ι] [DecidableEq ι] in
lemma hMap_alt {A : Mod G} (s : Finset ι) (f : Finset ι → Hom A A)
    (h : ∀ x, alt s (fun t => (f t).f x) = 0) (x : H A n) :
    alt s (fun t => hMap (f t) n x) = 0 := by
  obtain ⟨z,rfl⟩ := cl_surj _ _ x
  have e : alt s (fun t => zMap (f t) n z) = 0 := by
    apply Subtype.ext
    funext y
    let a : Z A n →+ A := (Pi.evalAddMonoidHom _ y).comp (Z A n).subtype
    change a (alt _ _) = 0
    rw [alt_map]
    exact h (z.1 y)
  have hz := congrArg (cl A n) e
  rw [alt_map,map_zero] at hz
  exact hz

structure J7 where
  l : K7
  s : K7ˣ

namespace J7
lemma ext {x y : J7} (hl : x.l = y.l) (hs : x.s = y.s) : x = y := by
  cases x; cases y; congr

instance : Group J7 where
  one := ⟨0,1⟩
  mul x y := ⟨x.l * y.s.val + y.l, x.s * y.s⟩
  inv x := ⟨-x.l * (x.s⁻¹).val, x.s⁻¹⟩
  one_mul x := ext (by change (0 : K7) * x.s.val + x.l = _;simp) (one_mul _)
  mul_one x := ext (by change x.l * (1 : K7) + 0 = _;simp) (mul_one _)
  mul_assoc x y z := ext (by
    change (x.l * y.s.val + y.l) * z.s.val + z.l =
      x.l * (y.s.val*z.s.val) + (y.l*z.s.val + z.l)
    ring) (mul_assoc _ _ _)
  inv_mul_cancel x := ext (by
    change (-x.l * (x.s⁻¹).val) * x.s.val + x.l = 0
    rw [mul_assoc,Units.inv_mul,mul_one,neg_add_cancel]) (inv_mul_cancel _)

instance : Finite J7 := Finite.of_injective (fun x : J7 => (x.l,x.s))
  (fun _ _ e => ext (congrArg Prod.fst e) (congrArg Prod.snd e))

def inj : Multiplicative K7 →* J7 :=
  ⟨⟨fun x => ⟨x.toAdd,1⟩,rfl⟩,fun x y =>
    ext (show x.toAdd + y.toAdd = x.toAdd * 1 + y.toAdd by rw [mul_one]) (mul_one _).symm⟩

def proj : J7 →* K7ˣ := ⟨⟨J7.s,rfl⟩,fun _ _ => rfl⟩

lemma seq : Ext inj proj :=
  ⟨fun _ _ e => Multiplicative.toAdd.injective (congrArg J7.l e),
    fun t => ⟨⟨0,t⟩,rfl⟩,fun x => ⟨fun h => ⟨Multiplicative.ofAdd x.l,ext rfl h.symm⟩,
    by rintro ⟨y,rfl⟩;rfl⟩⟩

lemma odd : Odd (Nat.card K7ˣ) := by
  rw [Nat.card_units,GaloisField.card 2 7 (by decide)]
  decide
def scale (t : K7) : K7 →+ K7 := AddMonoidHom.mulRight t

lemma via (t : K7ˣ) : Via inj ⟨0,t⟩ (mu (scale t.val)) := by
  intro x
  apply ext
  · change (0 : K7) * 1 + x.toAdd * t.val = x.toAdd * t.val + 0
    simp
  · exact (mul_one t).trans (one_mul t).symm

lemma clear : Clear J7 6 := by
  intro R _ h n hn
  apply seq.odd _ odd h n
  intro x hx
  have e : dual (scale 0) (n+1) (R:=R) x = x := by
    apply poly_fixed scale _ hn
    · intro t ht
      exact hx _ _ (via (Units.mk0 t ht))
    · intro u v a
      change a*(u+v)+a*0 = a*u+a*v
      ring
  exact e.symm.trans (dual_zero (scale 0) (fun _ => mul_zero _) _)
end J7
end CGap
end

/-! ## 6. Vanishing for a reduced contravariant functor in the presence of shears -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B C : Mod G} {n : ℕ} {V W : Type} [AddCommGroup V] [AddCommGroup W]

structure Reduced (A B : Mod G) where
  f : (A →+ A) → B →+ B
  zero : ∀ x, f 0 x = 0
  cmp : ∀ a b x, f a (f b x) = f (b.comp a) x
  act : ∀ g x, f (A.act g) x = B.act g⁻¹ x
  pol : ∀ a, Aff a → ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (v : Finset d → K7),
    (Finset.univ : Finset d).Nonempty ∧ v Finset.univ = 0 ∧
    (∀ s, s ⊂ Finset.univ → v s ≠ 0) ∧ ∀ x, alt Finset.univ (fun s => f (a (v s)) x) = 0

namespace Reduced

def r (p : D →* G) (q : Reduced A B) : Reduced (res p A) (res p B) where
  f := q.f
  zero := q.zero
  cmp := q.cmp
  act g x := by
    change q.f (A.act (p g)) x = B.act (p g⁻¹) x
    rw [map_inv];exact q.act _ x
  pol := q.pol

def map (q : Reduced A B) (a : Hom A A) : Hom B B where
  f := q.f a.f
  eqv g x := by
    change q.f a.f (B.act g x) = B.act g (q.f a.f x)
    have e (x : B) : B.act g x = q.f (A.act g⁻¹) x := by rw [q.act,inv_inv]
    rw [e,e,q.cmp,q.cmp,show (A.act g⁻¹).comp a.f = a.f.comp (A.act g⁻¹) from
      AddMonoidHom.ext (fun x => (a.eqv g⁻¹ x).symm)]

lemma poly (q : Reduced A B) (a : K7 → Hom A A) (ha : Aff (fun x => (a x).f))
    (x : H B n) (hx : ∀ t, t ≠ 0 → hMap (q.map (a t)) n x = x) :
    hMap (q.map (a 0)) n x = x := by
  obtain ⟨d,ft,de,v,hs,hv,hne,e⟩ := q.pol _ ha
  have he := hMap_alt Finset.univ (fun s => q.map (a (v s))) e x
  have z := alt_last hs _ he x (fun s h => hx _ (hne s h))
  rwa [hv] at z

lemma comp (q : Reduced A B) (a b c : Hom A A) (he : ∀ y, b.f (a.f y) = c.f y)
    (x : H B n) : hMap (q.map a) n (hMap (q.map b) n x) = hMap (q.map c) n x := by
  rw [hMap_cmp]
  apply hMap_congr (fun _ => rfl) _ x
  intro z
  change q.f a.f (q.f b.f z) = q.f c.f z
  rw [q.cmp,show b.f.comp a.f = c.f from AddMonoidHom.ext he]
end Reduced

structure Shear (A : Mod (G × J7)) where
  l : K7 → A →+ A
  a : A →+ A
  e : J7
  aff : Aff l
  comm : ∀ t g x, l t (A.act (g,1) x) = A.act (g,1) (l t x)
  eqv : ∀ g x, a (A.act (g,1) x) = A.act (g,1) (a x)
  unit : ∀ t, t ≠ 0 → ∃ k, l t = A.act (1,k)
  nul : ∀ x, l 0 (a x) = 0
  recov : ∀ x, l 0 (A.act (1,e) (a x)) = l 0 x

inductive Rich : {G : Type} → [Group G] → Mod G → ℕ → Prop
  | start {G : Type} [Group G] (A : Mod G) : Rich A 0
  | step {G : Type} [Group G] {A : Mod (G × J7)} {n : ℕ} (prev : Rich (res (MonoidHom.inl G J7) A) n)
      (hs : Shear A) : Rich A (n+1)

lemma Shear.map {A B : Mod (G × J7)} (s : Shear A) (f : (A →+ A) →+ (B →+ B))
    (comp : ∀ a b, f (a.comp b) = (f a).comp (f b))
    (act : ∀ g, f (A.act g) = B.act g) : Nonempty (Shear B) := by
  refine ⟨⟨fun t => f (s.l t),f s.a,s.e,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x y z
    have e : s.l (x+y) + s.l 0 = s.l x + s.l y := AddMonoidHom.ext (s.aff x y)
    exact DFunLike.congr_fun (show f (s.l (x+y)) + f (s.l 0) = _ by
      rw [← map_add,e,map_add]) z
  · intro t g x
    rw [← act]
    exact DFunLike.congr_fun (show (f (s.l t)).comp (f (A.act (g,1))) = _ from
      (comp _ _).symm.trans ((congrArg f (AddMonoidHom.ext (s.comm t g))).trans (comp _ _))) x
  · intro g x
    rw [← act]
    exact DFunLike.congr_fun (show (f s.a).comp (f (A.act (g,1))) = _ from
      (comp _ _).symm.trans ((congrArg f (AddMonoidHom.ext (s.eqv g))).trans (comp _ _))) x
  · intro t ht
    obtain ⟨k,hk⟩ := s.unit t ht
    exact ⟨k,by rw [hk,act]⟩
  · intro x
    change ((f (s.l 0)).comp (f s.a)) x = 0
    rw [← comp,show (s.l 0).comp s.a = 0 from AddMonoidHom.ext s.nul,map_zero];rfl
  · intro x
    rw [← act]
    change ((f (s.l 0)).comp ((f (A.act (1,s.e))).comp (f s.a))) x = _
    rw [← comp,← comp,show (s.l 0).comp ((A.act (1,s.e)).comp s.a) = s.l 0 from
      AddMonoidHom.ext s.recov]

lemma Rich.map (h : Rich A n) (f : (A →+ A) →+ (B →+ B))
    (comp : ∀ a b, f (a.comp b) = (f a).comp (f b))
    (act : ∀ g, f (A.act g) = B.act g) : Rich B n := by
  induction h with
  | start => exact .start _
  | step prev s ih =>
    obtain ⟨k⟩ := s.map f comp act
    exact .step (ih f comp (fun g => act (g,1))) k

section
variable {X Y : Mod (G × J7)}

def Shear.line (s : Shear X) (t : K7) :
    Hom (res (MonoidHom.inl G J7) X) (res (MonoidHom.inl G J7) X) :=
  ⟨s.l t,s.comm t⟩
def Shear.zeroMap (s : Shear X) :
    Hom (res (MonoidHom.inl G J7) X) (res (MonoidHom.inl G J7) X) :=
  ⟨s.a,s.eqv⟩
def rightAct (X : Mod (G × J7)) (t : J7) :
    Hom (res (MonoidHom.inl G J7) X) (res (MonoidHom.inl G J7) X) :=
  ⟨X.act (1,t),fun g x => by
    change X.act (1,t) (X.act (g,1) x) = X.act (g,1) (X.act (1,t) x)
    exact (X.mul (1,t) (g,1) x).symm.trans ((congrArg (fun a => X.act a x)
      (show (1,t)*(g,1) = (g,1)*(1,t) by simp)).trans (X.mul _ _ _))⟩

lemma Shear.vanish (s : Shear X) (q : Reduced X Y)
    (z : H (res (MonoidHom.inl G J7) Y) n)
    (hz : ∀ x t (b : Via (MonoidHom.inl G J7) x t), hMap (conjC Y b) n z = z) :
    z = 0 := by
  let r := q.r (MonoidHom.inl G J7)
  have eq (f : Hom (res (MonoidHom.inl G J7) X) (res (MonoidHom.inl G J7) X))
      (k : J7) (hf : f.f = X.act (1,k)) : hMap (r.map f) n z = z := by
    have b : Via (MonoidHom.inl G J7) ((1,k)⁻¹) (MonoidHom.id G) := by
      intro x; simp
    refine (hMap_congr (f:=r.map f) (g:=conjC Y b) (fun _ => rfl) (fun x => ?_) z).trans (hz _ _ b)
    exact (congrArg (fun a => q.f a x) hf).trans (q.act _ x)
  have fixed : hMap (r.map (s.line 0)) n z = z := by
    refine r.poly s.line s.aff z ?_
    intro t ht
    obtain ⟨k,hk⟩ := s.unit t ht
    exact eq _ k hk
  have hk : hMap (r.map (rightAct X s.e)) n z = z := eq _ _ rfl
  let u : Hom (res (MonoidHom.inl G J7) X) (res (MonoidHom.inl G J7) X) :=
    ⟨0,fun _ _ => (map_zero _).symm⟩
  have zero : hMap (r.map s.zeroMap) n z = 0 := by
    calc
      _ = hMap (r.map s.zeroMap) n (hMap (r.map (s.line 0)) n z) := congrArg _ fixed.symm
      _ = hMap (r.map u) n z := r.comp s.zeroMap (s.line 0) u s.nul z
      _ = 0 := hMap_zero _ q.zero _
  have h := r.comp ((rightAct X s.e).cmp s.zeroMap) (s.line 0) (s.line 0) s.recov z
  rw [fixed,← r.comp s.zeroMap (rightAct X s.e) _ (fun _ => rfl),hk,zero] at h
  exact h.symm
end

lemma Rich.vanish (h : Rich A n) (q : Reduced A B) {m : ℕ} (hm : m < n) : S0 B m := by
  induction h generalizing m with
  | start => omega
  | step prev s ih =>
    apply (prodL _ _).top _ _ (s.vanish q)
    intro j hj
    exact ih (q.r _) (by omega)

def der (A : Mod G) (R : Type) [AddCommGroup R] (j : ℕ) : Mod G where
  V := Coh A.V R j
  act g := dual (A.act g⁻¹) j
  one x := by rw [inv_one]; exact dual_id _ A.one _
  mul g h x := by
    rw [dual_comp,mul_inv_rev,show A.act (h⁻¹ * g⁻¹) = (A.act h⁻¹).comp (A.act g⁻¹)
      from AddMonoidHom.ext (A.mul _ _)]

def derMap (R : Type) [AddCommGroup R] (j : ℕ) (a : Hom A B) :
    Hom (der B R j) (der A R j) where
  f := dual a.f j
  eqv g x := by
    change dual a.f j (R:=R) (dual (B.act g⁻¹) j x) =
      dual (A.act g⁻¹) j (R:=R) (dual a.f j x)
    exact (dual_comp _ _ (R:=R) (n:=j) x).trans
      ((congrArg (fun k => dual k j (R:=R) x)
        (show (B.act g⁻¹).comp a.f = a.f.comp (A.act g⁻¹) from
          AddMonoidHom.ext fun v => (a.eqv g⁻¹ v).symm)).trans (dual_comp _ _ _).symm)

def reducedDer (A : Mod G) (R : Type) [AddCommGroup R] {j : ℕ} (hj : j+1 ≤ 6) :
    Reduced A (der A R (j+1)) where
  f a := dual a (j+1)
  zero := dual_zero _ (fun _ => rfl)
  cmp a b := dual_comp b a
  act g x := by
    change dual (A.act g) _ (R:=R) x = dual (A.act g⁻¹⁻¹) _ (R:=R) x
    rw [inv_inv]
  pol _ h := poly _ _ h hj

def derRes (p : D →* G) (A : Mod G) (R : Type) [AddCommGroup R] (n : ℕ) :
    Hom (der (res p A) R n) (res p (der A R n)) where
  f := AddMonoidHom.id _
  eqv g x := by
    change dual (A.act (p g⁻¹)) _ (R:=R) x = dual (A.act (p g)⁻¹) _ (R:=R) x
    rw [map_inv]

lemma derRes_s (p : D →* G) (A : Mod G) (R : Type) [AddCommGroup R] (j n : ℕ) :
    S0 (der (res p A) R j) n ↔ S0 (res p (der A R j)) n :=
  isoS (f:=derRes p A R j) bijective_id n

lemma derRes_b (p : D →* G) (A : Mod G) (R : Type) [AddCommGroup R] (j n : ℕ) :
    Bijective (hMap (derRes p A R j) n) :=
  isoH (f:=derRes p A R j) bijective_id n

def pair (A B : Mod G) : Mod G where
  V := A.V × B.V
  act g := (A.act g).prodMap (B.act g)
  one x := Prod.ext (A.one x.1) (B.one x.2)
  mul g h x := Prod.ext (A.mul g h x.1) (B.mul g h x.2)

def inS (A B : Mod G) : Hom B (pair A B) :=
  ⟨AddMonoidHom.inr _ _,fun g _ => Prod.ext (map_zero (A.act g)).symm rfl⟩
def outS (A B : Mod G) : Hom (pair A B) B :=
  ⟨AddMonoidHom.snd _ _,fun _ _ => rfl⟩

def ker (a : Hom A B) : Mod G where
  V := a.f.ker
  act g := ((A.act g).comp a.f.ker.subtype).codRestrict _ (fun y => by
    change a.f (A.act g y.1) = 0
    exact (a.eqv g _).trans ((congrArg (B.act g) y.2).trans (map_zero _)))
  one x := Subtype.ext (A.one _)
  mul g h x := Subtype.ext (A.mul _ _ _)

def kin (a : Hom A B) : Hom (ker a) A := ⟨a.f.ker.subtype,fun _ _ => rfl⟩
lemma sesK {a : Hom A B} (ha : Surjective a.f) : SES (kin a) a :=
  ⟨Subtype.val_injective,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.2⟩,ha⟩

abbrev cut (R : Type) [AddCommGroup R] (j : ℕ) (A B : Mod G) :=
  derMap R j (inS A B)
lemma sesCut (R : Type) [AddCommGroup R] (j : ℕ) (A B : Mod G) :
    SES (kin (cut R j A B)) (cut R j A B) := by
  apply sesK
  intro x
  refine ⟨(derMap R j (outS A B)).f x,?_⟩
  exact (dual_comp (outS A B).f (inS A B).f (R:=R) (n:=j) x).trans
    (dual_id _ (fun _ => rfl) _)

def crossMap (A B : Mod G) (f : A →+ A) : pair A B →+ pair A B :=
  f.prodMap (AddMonoidHom.id B.V)

def cutEnd (R : Type) [AddCommGroup R] (j : ℕ) (A B : Mod G) (f : A →+ A) :
    ker (cut R j A B) →+ ker (cut R j A B) :=
  ((dual (crossMap A B f) j (R:=R)).comp (kin (cut R j A B)).f).codRestrict _ fun x => by
    change dual (inS A B).f j (R:=R) (dual (crossMap A B f) j x.1) = 0
    have he : (crossMap A B f).comp (inS A B).f = (inS A B).f :=
      AddMonoidHom.ext fun _ => Prod.ext (map_zero f) rfl
    exact (dual_comp _ _ (n:=j) (R:=R) x.1).trans
      ((congrArg (fun a => dual a j (R:=R) x.1) he).trans x.2)

def reducedCut (p : D →* G) (A B : Mod G) (R : Type) [AddCommGroup R] (j : ℕ)
    (hb : ∀ g x, B.act (p g) x = x) (hj : j ≤ 6) :
    Reduced (res p A) (res p (ker (cut R j A B))) where
  f := cutEnd R j A B
  zero x := by
    apply Subtype.ext
    have eq : crossMap A B 0 = (inS A B).f.comp (outS A B).f := rfl
    have h : dual (inS A B).f j (R:=R) x.1 = 0 := x.2
    change dual (crossMap A B 0) j (R:=R) x.1 = 0
    rw [eq]
    exact (dual_comp (inS A B).f (outS A B).f (n:=j) (R:=R) x.1).symm.trans
      ((congrArg (dual (outS A B).f j (R:=R)) h).trans (map_zero _))
  cmp a b x := Subtype.ext (dual_comp (crossMap A B b) (crossMap A B a)
    (n:=j) (R:=R) x.1)
  act g x := by
    apply Subtype.ext
    have e : crossMap A B (A.act (p g)) = (pair A B).act (p g⁻¹)⁻¹ := by
      rw [map_inv,inv_inv]
      exact AddMonoidHom.ext (fun y => Prod.ext rfl (hb g y.2).symm)
    exact congrArg (fun a => dual a j (R:=R) x.1) e
  pol a ha := by
    have h : Aff (fun t => crossMap A B (a t)) := by
      intro x y z
      exact Prod.ext (ha x y z.1) rfl
    obtain ⟨d,ft,de,v,hs,hv,hne,he⟩ := poly R _ h hj
    refine ⟨d,ft,de,v,hs,hv,hne,fun x => ?_⟩
    apply Subtype.ext
    let k : res p (ker (cut R j A B)) →+ der (pair A B) R j := (kin (cut R j A B)).f
    change k (alt _ _) = 0
    rw [alt_map]
    exact he x.1

lemma der_pair (p : D →* G) {q : G →* E} (s : Ext p q)
    (ha : Rich (res p A) 6) (hb : ∀ g x, B.act (p g) x = x)
    (R : Type) [AddCommGroup R] {j : ℕ} (hj : j ≤ 6) (hn : n < 6)
    (h : S0 (der B R j) n) : S0 (der (pair A B) R j) n :=
  (sesCut R j A B).mid (s.kill fun _ hm =>
    ha.vanish (reducedCut p A B R j hb hj) (lt_of_le_of_lt hm hn)) h

lemma der_kill (p : D →* G) {q : G →* E} (s : Ext p q)
    (ha : Rich (res p A) 6) (R : Type) [AddCommGroup R] {j : ℕ}
    (hj : j+1 ≤ 6) (hn : n < 6) : S0 (der A R (j+1)) n :=
  s.kill fun _ hm => (derRes_s p A R _ _).mp
    (ha.vanish (reducedDer _ _ hj) (lt_of_le_of_lt hm hn))
end CGap
end

/-! ## 7. Building modules with successive independent shears -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B : Mod G} {n : ℕ} {V W : Type} [AddCommGroup V] [AddCommGroup W]

def Two (V : Type) [AddCommGroup V] : Prop := ∀ x : V, (2 : ℕ) • x = 0

lemma twoF : Two F := by unfold Two; decide

lemma Two.pt (h : Two V) : PT V := fun x => ⟨1,by rw [pow_one,h x]⟩
lemma Two.img (h : Two V) (f : V →+ W) (s : Surjective f) : Two W := by
  intro y
  obtain ⟨x,rfl⟩ := s y
  rw [← map_nsmul,h x,map_zero]

lemma Two.pi (h : Two V) (ι : Type) : Two (ι → V) :=
  fun _ => funext fun _ => h _

lemma Two.split (h : Two V) (k : Two W) (f : V →+ W) (s : Surjective f) :
    ∃ g : W →+ V, ∀ x, f (g x) = x := by
  let : Module F V := AddCommGroup.zmodModule h
  let : Module F W := AddCommGroup.zmodModule k
  obtain ⟨g,hg⟩ := (f.toZModLinearMap 2).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr s)
  exact ⟨g.toAddMonoidHom,fun x => DFunLike.congr_fun hg x⟩

abbrev UV (V : Type) [AddCommGroup V] := V × (K7 →+ V)

def uact (f : V →+ V) (t : J7) : UV V →+ UV V where
  toFun x := (f (x.1 + x.2 t.l),f.comp (x.2.comp (J7.scale t.s.val)))
  map_zero' := Prod.ext (by simp) (AddMonoidHom.ext fun _ => map_zero f)
  map_add' x y := by
    refine Prod.ext ?_ (AddMonoidHom.ext fun u => map_add f (x.2 (u*t.s.val)) (y.2 (u*t.s.val)))
    simp only [Prod.fst_add,Prod.snd_add,AddMonoidHom.add_apply,map_add]
    abel

lemma uact_plain (f : V →+ V) (x : UV V) :
    uact f 1 x = (f x.1,f.comp x.2) := by
  refine Prod.ext ?_ (AddMonoidHom.ext fun u => ?_)
  · change f (x.1 + x.2 0) = _
    rw [map_zero,add_zero]
  · change f (x.2 (u * 1)) = f (x.2 u)
    rw [mul_one]

lemma uact_mul (f g : V →+ V) (t s : J7) (x : UV V) :
    uact (f.comp g) (t*s) x = uact f t (uact g s x) := by
  refine Prod.ext ?_ (AddMonoidHom.ext fun u => ?_)
  · change f (g (x.1 + x.2 (t.l * s.s.val + s.l))) =
      f (g (x.1 + x.2 s.l) + g (x.2 (t.l*s.s.val)))
    rw [← map_add,map_add x.2,add_comm (x.2 (t.l*s.s.val)) (x.2 _),add_assoc]
  · change f (g (x.2 (u*(t.s.val*s.s.val)))) = f (g (x.2 (u*t.s.val*s.s.val)))
    rw [mul_assoc]

def up (A : Mod G) : Mod (G × J7) where
  V := UV A.V
  act g := uact (A.act g.1) g.2
  one x := by
    change uact (A.act 1) 1 x = x
    rw [uact_plain]
    exact Prod.ext (A.one _) (AddMonoidHom.ext fun _ => A.one _)
  mul g h x := by
    change uact (A.act (g.1*h.1)) (g.2*h.2) x = _
    rw [show A.act (g.1*h.1) = (A.act g.1).comp (A.act h.1) from
      AddMonoidHom.ext (A.mul _ _)]
    exact uact_mul _ _ _ _ _

lemma up_two (h : Two A.V) : Two (up A).V :=
  fun x => Prod.ext (h x.1) (AddMonoidHom.ext fun u => h (x.2 u))

lemma up_fin [Finite A.V] : Finite (up A).V := by
  have : Finite (K7 →+ A.V) := Finite.of_injective
    (fun f : K7 →+ A.V => (f : K7 → A.V)) DFunLike.coe_injective
  exact (inferInstance : Finite (UV A.V))

def changeU (V : Type) [AddCommGroup V] : (V →+ V) →+ (UV V →+ UV V) where
  toFun f := uact f 1
  map_zero' := AddMonoidHom.ext (fun _ => Prod.ext rfl (AddMonoidHom.ext fun _ => rfl))
  map_add' _ _ := AddMonoidHom.ext (fun _ => Prod.ext rfl (AddMonoidHom.ext fun _ => rfl))

lemma changeU_comp (a b : V →+ V) :
    changeU V (a.comp b) = (changeU V a).comp (changeU V b) :=
  AddMonoidHom.ext fun x => (congrArg (fun k => uact (a.comp b) k x)
    (one_mul (1 : J7)).symm).trans (uact_mul _ _ _ _ _)

def lines (V : Type) [AddCommGroup V] (t : K7) : UV V →+ UV V where
  toFun x := (x.1,x.2.comp (J7.scale t))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lines_aff (V : Type) [AddCommGroup V] : Aff (lines V) := by
  intro t s x
  refine Prod.ext rfl (AddMonoidHom.ext fun y => ?_)
  change x.2 (y*(t+s)) + x.2 (y*0) = x.2 (y*t) + x.2 (y*s)
  rw [mul_add,map_add,mul_zero,map_zero,add_zero]

lemma lines_zero (x : UV V) : lines V 0 x = (x.1,0) := by
  refine Prod.ext rfl (AddMonoidHom.ext fun y => ?_)
  change x.2 (y*0) = 0
  rw [mul_zero,map_zero]

lemma axisK : ∃ (c : K7 →+ F) (w : K7), c w = 1 := by
  let b := Module.finBasis F K7
  let k : Fin (Module.finrank F K7) :=
    ⟨0,by rw [GaloisField.finrank _ (by decide : 7 ≠ 0)]; decide⟩
  exact ⟨(b.coord k).toAddMonoidHom,b k,by change b.coord k (b k) = 1;simp⟩

def side [Module F V] (c : K7 →+ F) : UV V →+ UV V where
  toFun x := (0,⟨⟨fun t => c t • x.1,by rw [map_zero,zero_smul]⟩,
    fun a b => by dsimp;rw [map_add,add_smul]⟩)
  map_zero' := Prod.ext rfl (AddMonoidHom.ext fun _ => smul_zero _)
  map_add' x y := Prod.ext (zero_add _).symm (AddMonoidHom.ext fun _ => smul_add _ _ _)

lemma up_shear (h : Two A.V) : Nonempty (Shear (up A)) := by
  let : Module F A.V := AddCommGroup.zmodModule h
  obtain ⟨c,w,hw⟩ := axisK
  refine ⟨⟨lines A.V,side c,⟨w,1⟩,lines_aff _,?_,?_,?_,?_,?_⟩⟩
  · intro t g x
    change lines A.V t (uact (A.act g) 1 x) = uact (A.act g) 1 (lines A.V t x)
    erw [uact_plain,uact_plain]
    rfl
  · intro g x
    change side c (uact (A.act g) 1 x) = uact (A.act g) 1 (side c x)
    erw [uact_plain,uact_plain]
    exact Prod.ext (map_zero (A.act g)).symm (AddMonoidHom.ext fun u =>
      ((A.act g).toZModLinearMap 2 |>.map_smul (c u) x.1).symm)
  · intro t ht
    refine ⟨⟨0,Units.mk0 t ht⟩,AddMonoidHom.ext fun x => ?_⟩
    refine Prod.ext ?_ (AddMonoidHom.ext fun u => (A.one _).symm)
    change x.1 = A.act 1 (x.1 + x.2 0)
    rw [A.one,map_zero,add_zero]
  · intro x
    erw [lines_zero];rfl
  · intro x
    erw [lines_zero,lines_zero]
    change (A.act 1 (0 + c w • x.1), (0 : K7 →+ A.V)) = (x.1,0)
    rw [hw,one_smul,zero_add,A.one]

def reassoc (G D E : Type) [Group G] [Group D] [Group E] :
    (G × (D × E)) →* ((G × D) × E) :=
  ⟨⟨fun x => ((x.1,x.2.1),x.2.2),rfl⟩,fun _ _ => rfl⟩

def inUp (M : Mod (G × D)) (a : Arr (MonoidHom.fst G D) A M) :
    Arr (MonoidHom.fst G (D × J7)) A (res (reassoc G D J7) (up M)) where
  f := (AddMonoidHom.inl _ _).comp a.f
  eqv g x := by
    change (a.f (A.act g.1 x),0) = uact (M.act (g.1,g.2.1)) g.2.2 (a.f x,0)
    refine Prod.ext ?_ (AddMonoidHom.ext (fun _ => (map_zero (M.act _)).symm))
    change a.f (A.act g.1 x) = M.act (g.1,g.2.1) (a.f x + 0)
    rw [add_zero]
    exact a.eqv (g.1,g.2.1) x

lemma makeUp (A : Mod G) [Finite A.V] (ha : Two A.V) (n : ℕ) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (M : Mod (G × D)) (_ : Finite M.V)
      (a : Arr (MonoidHom.fst G D) A M), Clear D 6 ∧ Two M.V ∧
        Injective a.f ∧ Rich (res (MonoidHom.inr G D) M) n := by
  induction n with
  | zero =>
    exact ⟨Unit,inferInstance,inferInstance,res (MonoidHom.fst G Unit) A,
      inferInstanceAs (Finite A.V),restrict _ A,clear1 _ _,ha,injective_id,.start _⟩
  | succ n ih =>
    obtain ⟨D,gd,fd,M,fm,a,cl,hm,inj,r⟩ := ih
    let B := res (MonoidHom.inr G D) M
    have hr : Rich (res (MonoidHom.inl D J7) (up B)) n :=
      r.map (changeU M.V) changeU_comp (fun _ => rfl)
    obtain ⟨s⟩ := up_shear (A:=B) hm
    refine ⟨D × J7,inferInstance,inferInstance,res (reassoc G D J7) (up M),
      up_fin (A:=M),inUp M a,(prodL D J7).clear cl J7.clear,up_two (A:=M) hm,
      fun _ _ h => inj (congrArg Prod.fst h),?_⟩
    exact Rich.step hr s

def copies (A : Mod G) (ι : Type) : Mod G where
  V := ι → A.V
  act g := {
    toFun := fun x j => A.act g (x j)
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  one _ := funext fun _ => A.one _
  mul g h _ := funext fun _ => A.mul g h _

def copyEnd (V : Type) [AddCommGroup V] (ι : Type) :
    (V →+ V) →+ ((ι → V) →+ (ι → V)) where
  toFun a := ⟨⟨fun x i => a (x i),funext fun _ => map_zero _⟩,
    fun _ _ => funext fun _ => map_add _ _ _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma Rich.copies (h : Rich A n) (ι : Type) : Rich (CGap.copies A ι) n :=
  h.map (copyEnd _ _) (fun _ _ => rfl) (fun _ => rfl)
lemma Rich.copies_r {p : D →* G} (h : Rich (res p A) n) (ι : Type) :
    Rich (res p (CGap.copies A ι)) n := h.copies ι

def allMap (f : Hom A B) (ι : Type) : Hom (copies A ι) (copies B ι) where
  f := ⟨⟨fun x i => f.f (x i),funext fun _ => map_zero _⟩,fun _ _ => funext fun _ => map_add _ _ _⟩
  eqv g x := funext fun i => f.eqv g (x i)

lemma SES.all {C : Mod G} {a : Hom A B} {b : Hom B C} (s : SES a b) (ι : Type) :
    SES (allMap a ι) (allMap b ι) := by
  refine ⟨fun _ _ h => funext fun i => s.inj (congrFun h i),fun x => ?_,fun y => ?_⟩
  · constructor
    · intro h
      choose f hf using (fun i => (s.ex (x i)).mp (congrFun h i))
      exact ⟨f,funext hf⟩
    · rintro ⟨z,rfl⟩
      exact funext fun i => (s.ex _).mpr ⟨z i,rfl⟩
  · choose f hf using fun i => s.sur (y i)
    exact ⟨f,funext hf⟩
end CGap
end

/-! ## 8. Descent along a quotient using tuples in a common fibre -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B C : Mod G} {n : ℕ} {V W R : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup R]
variable {a : Hom A B} {b : Hom B C}

lemma onto_kernel {a : Hom A B} {b : Hom B C} (e : Exact a.f b.f) :
    ∃ c : Hom A (ker b), Surjective c.f ∧ ∀ x, (kin b).f (c.f x) = a.f x := by
  let c : Hom A (ker b) := ⟨a.f.codRestrict _ (fun x => (e _).mpr ⟨x,rfl⟩),
    fun g x => Subtype.ext (a.eqv g x)⟩
  refine ⟨c,fun y => ?_,fun _ => rfl⟩
  obtain ⟨x,hx⟩ := (e y.1).mp y.2
  exact ⟨x,Subtype.ext hx⟩

lemma descend (Q : ℕ → Mod G) (u : ∀ t, Hom (Q t) (Q (t+1)))
    (ex : ∀ t, Exact (u t).f (u (t+1)).f) (n : ℕ) (r : ℕ)
    (h : ∀ t v, t+v = n → S0 (Q (r+t)) v) : S0 (ker (u r)) n := by
  obtain ⟨k,s,hk⟩ := onto_kernel (a:=u r) (b:=u (r+1)) (ex r)
  have se : SES (kin (u r)) k := by
    refine ⟨Subtype.val_injective,fun y => ?_,s⟩
    constructor
    · intro e
      exact ⟨⟨y,show (u r).f y = 0 by rw [← hk,e,map_zero]⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (hk x.1 |>.trans x.2)
  cases n with
  | zero => exact se.left0 (h 0 0 rfl)
  | succ n =>
    apply se.left (h 0 _ (zero_add _))
    refine descend Q u ex n (r+1) ?_
    intro t v e
    rw [show r+1+t = r+(t+1) by omega]
    exact h _ _ (by omega)

lemma resolution (Q : ℕ → Mod G) (u : ∀ t, Hom (Q t) (Q (t+1)))
    (ex : ∀ t, Exact (u t).f (u (t+1)).f) (i : Injective (u 0).f)
    (h : ∀ t v, t+v = n → S0 (Q (t+1)) v) : S0 (Q 0) n := by
  obtain ⟨k,s,hk⟩ := onto_kernel (a:=u 0) (b:=u 1) (ex 0)
  apply (isoS (f:=k) ⟨fun x y e => i (by rw [← hk,← hk,e]),s⟩ n).mpr
  exact descend Q u ex n 1 fun t v e => by rw [add_comm];exact h _ _ e

namespace Grid
def sub (b : Hom B C) (t : ℕ) : AddSubgroup (C.V × (Fin t → B.V)) where
  carrier := {x | ∀ i, b.f (x.2 i) = x.1}
  zero_mem' := fun _ => map_zero _
  add_mem' {x y} hx hy i := (map_add _ (x.2 i) (y.2 i)).trans (congrArg₂ (· + ·) (hx i) (hy i))
  neg_mem' {x} hx i := (map_neg _ (x.2 i)).trans (congrArg Neg.neg (hx i))

def obj (b : Hom B C) (t : ℕ) : Mod G where
  V := sub b t
  act g := (((pair C (copies B (Fin t))).act g).comp (sub b t).subtype).codRestrict _
    (fun x i => (b.eqv g (x.1.2 i)).trans (congrArg (C.act g) (x.2 i)))
  one x := Subtype.ext ((pair C (copies B (Fin t))).one x.1)
  mul g h x := Subtype.ext ((pair C (copies B (Fin t))).mul g h x.1)

def face (b : Hom B C) {t : ℕ} (j : Fin (t+1)) : Hom (obj b (t+1)) (obj b t) where
  f := ⟨⟨fun x => ⟨(x.1.1,fun i => x.1.2 (j.succAbove i)),fun i => x.2 (j.succAbove i)⟩,rfl⟩,fun _ _ => rfl⟩
  eqv _ _ := rfl

def pin (b : Hom B C) (p : C →+ B) (hp : ∀ x, b.f (p x) = x) (t : ℕ) :
    obj b t →+ obj b (t+1) where
  toFun x := ⟨(x.1.1,Fin.cons (p x.1.1) x.1.2),by
    intro i
    cases i using Fin.cases with
    | zero => exact hp _
    | succ i => exact x.2 i⟩
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun i => by
    cases i using Fin.cases with
    | zero => exact map_zero p
    | succ i => rfl))
  map_add' x y := Subtype.ext (Prod.ext rfl (funext fun i => by
    cases i using Fin.cases with
    | zero => exact map_add p _ _
    | succ i => rfl))

lemma pin_id (p : C →+ B) (hp : ∀ x, b.f (p x) = x) (t : ℕ) (x : obj b t) :
    (face b 0).f (pin b p hp t x) = x :=
  Subtype.ext (Prod.ext rfl (funext fun i => Fin.cons_succ (α:=fun _ => B.V) (p x.1.1) x.1.2 i))

lemma pin_s (p : C →+ B) (hp : ∀ x, b.f (p x) = x) {t : ℕ} (j : Fin (t+1)) :
    (face b j.succ).f.comp (pin b p hp (t+1)) = (pin b p hp t).comp (face b j).f := by
  apply AddMonoidHom.ext
  intro x
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  change Fin.cons (α:=fun _ => B.V) (p x.1.1) x.1.2 (j.succ.succAbove i) =
    Fin.cons (α:=fun _ => B.V) (p x.1.1) (fun k => x.1.2 (j.succAbove k)) i
  cases i using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero];rfl
  | succ i => rw [Fin.succ_succAbove_succ,Fin.cons_succ,Fin.cons_succ]

lemma faces (b : Hom B C) {t : ℕ} (i : Fin (t+2)) (j : Fin (t+1)) :
    (face b (j.predAbove i)).f.comp (face b (i.succAbove j)).f =
      (face b j).f.comp (face b i).f := by
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext (Prod.ext rfl (funext fun k =>
    congrArg x.1.2 (Fin.succAbove_succAbove_succAbove_predAbove i j k)))

def diff (b : Hom B C) (R : Type) [AddCommGroup R] (j t : ℕ) :
    Coh (obj b t).V R j →+ Coh (obj b (t+1)).V R j :=
  ∑ i : Fin (t+1), (-1 : ℤ)^i.val • (dual (face b i).f j (R:=R))

lemma diff_eq {j t : ℕ} (x : Coh (obj b t).V R j) :
    diff b R j t x = ∑ i : Fin (t+1), (-1 : ℤ)^i.val • dual (face b i).f j (R:=R) x := by
  rw [diff,AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun _ _ => AddMonoidHom.zsmul_apply _ _ _

def arrow (b : Hom B C) (R : Type) [AddCommGroup R] (j t : ℕ) :
    Hom (der (obj b t) R j) (der (obj b (t+1)) R j) where
  f := diff b R j t
  eqv g x := by
    let F (i : Fin (t+1)) := derMap R j (face b i)
    change (∑ i : Fin (t+1), (-1 : ℤ)^i.val • (F i).f) ((der _ _ _).act g x) =
      (der _ _ _).act g ((∑ i : Fin (t+1), (-1 : ℤ)^i.val • (F i).f) x)
    rw [AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [AddMonoidHom.zsmul_apply,AddMonoidHom.zsmul_apply,map_zsmul]
    exact congrArg _ ((F i).eqv g x)

lemma dd {j t : ℕ} (x : Coh (obj b t).V R j) :
    diff b R j (t+1) (diff b R j t x) = 0 := by
  let f (k : Fin (t+2) × Fin (t+1)) := (-1 : ℤ)^(k.1.val+k.2.val) •
    dual ((face b k.2).f.comp (face b k.1).f) j (R:=R) x
  have e : ∑ k, f k = 0 := by
    apply Finset.sum_involution (fun k _ => (k.1.succAbove k.2,k.2.predAbove k.1))
    · rintro ⟨k,l⟩ _
      simp only [f,Fin.neg_one_pow_succAbove_add_predAbove,faces,neg_smul,add_neg_cancel]
    · exact fun k _ _ h => Fin.succAbove_ne _ _ (congrArg Prod.fst h)
    · exact fun k _ => Prod.ext (Fin.succAbove_succAbove_predAbove k.1 k.2)
        (Fin.predAbove_predAbove_succAbove k.1 k.2)
    · exact fun _ _ => Finset.mem_univ _
  rw [Fintype.sum_prod_type] at e
  rw [diff_eq,diff_eq]
  simp only [map_sum,map_zsmul,Finset.smul_sum,dual_comp,← mul_smul,← pow_add]
  exact e

lemma contraction {j t : ℕ} (p : C →+ B) (hp : ∀ x, b.f (p x) = x)
    (x : Coh (obj b (t+1)).V R j) :
    dual (pin b p hp (t+1)) j (diff b R j (t+1) x) =
      x - diff b R j t (dual (pin b p hp t) j x) := by
  rw [diff_eq,Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,one_smul,dual_comp,
    dual_id _ (pin_id p hp (t+1)),sub_eq_add_neg,diff_eq,map_sum,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,dual_comp,dual_comp,pin_s,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]

lemma ex {j t : ℕ} (p : C →+ B) (hp : ∀ x, b.f (p x) = x) :
    Exact (diff b R j t) (diff b R j (t+1)) := by
  intro x
  constructor
  · intro hx
    have e := contraction p hp x
    rw [hx,map_zero,eq_comm,sub_eq_zero] at e
    exact ⟨_,e.symm⟩
  · rintro ⟨y,rfl⟩
    exact dd _

lemma inj (R : Type) [AddCommGroup R] (j : ℕ) (p : C →+ B) (hp : ∀ x, b.f (p x) = x) :
    Injective (diff b R j 0) := by
  have h (x : Coh (obj b 0).V R j) : dual (pin b p hp 0) j (diff b R j 0 x) = x := by
    rw [diff_eq,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,dual_comp]
    exact dual_id _ (pin_id p hp _) _
  exact Function.LeftInverse.injective h

end Grid
lemma der_iso (R : Type) [AddCommGroup R] (j : ℕ) {a : Hom A B} (h : Bijective a.f) :
    Bijective (derMap R j a).f := by
  let e := AddEquiv.ofBijective a.f h
  have le (x : Coh B.V R j) : dual e.symm.toAddMonoidHom j (dual a.f j x) = x :=
    (dual_comp _ _ _).trans (dual_id _ (fun _ => e.apply_symm_apply _) _)
  have re (x : Coh A.V R j) : dual a.f j (dual e.symm.toAddMonoidHom j x) = x :=
    (dual_comp _ _ _).trans (dual_id _ (fun _ => e.symm_apply_apply _) _)
  exact ⟨Function.LeftInverse.injective le,fun x => ⟨_,re x⟩⟩

lemma der_isoS (R : Type) [AddCommGroup R] (j n : ℕ) {a : Hom A B} (h : Bijective a.f) :
    S0 (der B R j) n ↔ S0 (der A R j) n :=
  isoS (f:=derMap R j a) (der_iso _ _ (a:=a) h) _

namespace Grid
def init (b : Hom B C) : Hom (obj b 0) C where
  f := (AddMonoidHom.fst _ _).comp (sub b 0).subtype
  eqv _ _ := rfl
lemma init_bij (b : Hom B C) : Bijective (init b).f :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext h (funext fun i => Fin.elim0 i)),
   fun x => ⟨⟨(x,0),fun i => Fin.elim0 i⟩,rfl⟩⟩

def make (a : Hom A B) {t : ℕ} (v : pair B (copies A (Fin t))) (i : Fin (t+1)) : B :=
  Fin.cases v.1 (fun j => v.1 + a.f (v.2 j)) i

def present (s : SES a b) (t : ℕ) : Hom (pair B (copies A (Fin t))) (obj b (t+1)) where
  f := {
    toFun v := ⟨(b.f v.1,make a v),by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change b.f (v.1 + a.f (v.2 j)) = b.f v.1
        rw [map_add,(s.ex _).mpr ⟨v.2 j,rfl⟩,add_zero]⟩
    map_zero' := Subtype.ext (Prod.ext (map_zero b.f) (funext fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (congrArg ((0:B) + ·) (map_zero a.f)).trans (zero_add _)))
    map_add' x y := Subtype.ext (Prod.ext (map_add b.f _ _) (funext fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change x.1 + y.1 + a.f (x.2 j + y.2 j) = x.1 + a.f (x.2 j) + (y.1 + a.f (y.2 j))
        rw [map_add];abel)) }
  eqv g x := Subtype.ext (Prod.ext (b.eqv g _) (funext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change B.act g x.1 + a.f (A.act g (x.2 j)) = B.act g (x.1 + a.f (x.2 j))
      rw [map_add];exact congrArg _ (a.eqv g _)))

lemma present_bij (s : SES a b) (t : ℕ) : Bijective (present s t).f := by
  constructor
  · intro x y e
    have h : make a x = make a y := congrArg (fun v => v.1.2) e
    have h0 : x.1 = y.1 := congrFun h 0
    refine Prod.ext h0 (funext fun j => s.inj ?_)
    have eq : x.1 + a.f (x.2 j) = y.1 + a.f (y.2 j) := congrFun h j.succ
    rw [h0] at eq
    exact add_left_cancel eq
  · intro x
    have hx (j : Fin t) := (s.ex (x.1.2 j.succ - x.1.2 0)).mp
      (by rw [map_sub,x.2,x.2,sub_self])
    choose y hy using hx
    refine ⟨(x.1.2 0,y),Subtype.ext (Prod.ext (x.2 0) (funext fun i => ?_))⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change x.1.2 0 + a.f (y j) = x.1.2 j.succ
      rw [hy,add_sub_cancel]

lemma cech (s : SES a b) (hb : Two B.V) (hc : Two C.V) (R : Type) [AddCommGroup R] (j : ℕ)
    (h : ∀ t v, t + v = n → S0 (der (pair B (copies A (Fin t))) R j) v) :
    S0 (der C R j) n := by
  obtain ⟨p,hp⟩ := hb.split hc _ s.sur
  apply (der_isoS _ _ _ (a:=init b) (init_bij b)).mpr
  exact resolution (fun t => der (obj b t) R j) (arrow b R j) (fun _ => ex p hp)
    (inj R j p hp) (fun t v e => (der_isoS _ _ _ (a:=present s t)
      (present_bij _ _)).mpr (h t v e))
end Grid
end CGap
end

/-! ## 9. The first cohomology row and dual exactness -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B C : Mod G} {n : ℕ} {V W R : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup R]
variable {a : Hom A B} {b : Hom B C}

def oneAt (g : G) : Fin 1 → G := fun _ => g

omit [Group G] in
lemma at_one (x : Fin 1 → G) : oneAt (x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

lemma d1_eq (A : Mod G) (u : Co A 1) (g h : G) :
    d A 1 u (pre g (oneAt h)) = A.act g (u (oneAt h)) - u (oneAt (g*h)) + u (oneAt g) := by
  rw [d_pre,Fin.sum_univ_one,Fin.val_zero,pow_one,neg_smul,one_smul,sub_neg_eq_add]
  have hp (k : G) (x : Fin 0 → G) : pre k x = oneAt k := (at_one (pre k x)).symm
  rw [hp,hp]
  rfl

omit [Group G] in
lemma eta_pre (x : Fin (n+1) → G) : pre (x 0) (tl x) = x := by
  funext i;cases i using Fin.cases <;> rfl

lemma d1 (A : Mod G) (u : Co A 1) (x : Fin 2 → G) :
    d A 1 u x = A.act (x 0) (u (oneAt (x 1))) - u (oneAt (x 0 * x 1)) + u (oneAt (x 0)) := by
  have he : pre (x 0) (oneAt (x 1)) = x :=
    (congrArg (pre (x 0)) (at_one (tl x))).trans (eta_pre x)
  exact (congrArg (d A 1 u) he.symm).trans (d1_eq _ _ _ _)

lemma d0_zero (u : Co (triv G R) 0) : d (triv G R) 0 u = 0 := by
  funext x
  rw [d_apply,Fin.sum_univ_one,Fin.val_zero,pow_one,neg_smul,one_smul]
  have e (v w : Fin 0 → G) : u v = u w := congrArg u (Subsingleton.elim _ _)
  rw [← sub_eq_add_neg,Pi.zero_apply]
  exact sub_eq_zero.mpr (e _ _)

lemma bd1 (u : Co (triv G R) 1) (hu : u ∈ Bd (triv G R) 1) : u = 0 := by
  obtain ⟨v,rfl⟩ := (show ∃ v, d (triv G R) 0 v = u from hu)
  exact d0_zero v

def val1 (G R : Type) [Group G] [AddCommGroup R] :
    H (triv G R) 1 →+ (G → R) :=
  QuotientAddGroup.lift _ (show Z (triv G R) 1 →+ (G → R) from
    ⟨⟨fun z g => z.1 (oneAt g),rfl⟩,fun _ _ => rfl⟩) fun z h =>
      funext fun g => congrFun (bd1 z.1 h) (oneAt g)

lemma val1_inj (G R : Type) [Group G] [AddCommGroup R] : Injective (val1 G R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := cl_surj _ _ x
  apply cl_zero.mpr
  have h : z.1 = 0 := funext fun a =>
    (congrArg z.1 (at_one a)).symm.trans (congrFun hx (a 0))
  rw [h];exact zero_mem _

lemma val_mul (x : H (triv G R) 1) (g h : G) :
    val1 G R x (g*h) = val1 G R x g + val1 G R x h := by
  obtain ⟨z,rfl⟩ := cl_surj _ _ x
  have e := congrFun (isZ z) (pre g (oneAt h))
  rw [d1_eq] at e
  change z.1 (oneAt h) - z.1 (oneAt (g*h)) + z.1 (oneAt g) = 0 at e
  change z.1 (oneAt (g*h)) = z.1 (oneAt g) + z.1 (oneAt h)
  rw [← add_sub_right_comm,add_comm (z.1 (oneAt h)),sub_eq_zero] at e
  exact e.symm

lemma val_one (x : H (triv G R) 1) : val1 G R x 1 = 0 := by
  have e := val_mul x 1 1
  rw [one_mul] at e
  exact add_left_cancel (by rw [add_zero];exact e : val1 G R x 1 + 0 = _).symm

lemma val_pull (p : D →* G) (x : H (triv G R) 1) (g : D) :
    val1 D R (pullH p 1 x) g = val1 G R x (p g) := by
  obtain ⟨z,rfl⟩ := cl_surj _ _ x
  rfl

def vadd (x : Coh V R 1) : V →+ R :=
  ⟨⟨fun v => val1 _ R x (Multiplicative.ofAdd v),val_one x⟩,
    fun v w => val_mul x (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)⟩

lemma vadd_inj : Injective (vadd (V:=V) (R:=R)) := by
  intro x y h
  exact val1_inj _ _ (funext fun g => DFunLike.congr_fun h g.toAdd)

lemma vadd_dual (f : V →+ W) (x : Coh W R 1) (z : V) :
    vadd (dual f 1 x) z = vadd x (f z) := val_pull _ x (Multiplicative.ofAdd z)

lemma SES.retr (s : SES a b) (p : C →+ B) (hp : ∀ y, b.f (p y) = y) :
    ∃ r : B →+ A, ∀ x, r (a.f x) = x := by
  have h (x : B) := (s.ex (x - p (b.f x))).mp (by rw [map_sub,hp,sub_self])
  choose f hf using h
  let r : B →+ A := {
    toFun := f
    map_zero' := s.inj (by rw [hf,map_zero,map_zero,map_zero,sub_zero])
    map_add' := fun x y => s.inj (by
      rw [hf,map_add,map_add a.f,hf,hf,map_add];abel) }
  exact ⟨r,fun x => s.inj (by
    change a.f (f (a.f x)) = a.f x
    rw [hf,(s.ex _).mpr ⟨x,rfl⟩,map_zero,sub_zero])⟩

lemma SES.dual_ex (s : SES a b) (hb : Two B.V) (hc : Two C.V)
    (R : Type) [AddCommGroup R] : SES (derMap R 1 b) (derMap R 1 a) := by
  obtain ⟨p,hp⟩ := hb.split hc _ s.sur
  obtain ⟨r,hr⟩ := s.retr p hp
  have inj (x : Coh C.V R 1) : dual p 1 (dual b.f 1 x) = x :=
    (dual_comp _ _ _).trans (dual_id _ hp _)
  have sur (x : Coh A.V R 1) : dual a.f 1 (dual r 1 x) = x :=
    (dual_comp _ _ _).trans (dual_id _ hr _)
  refine ⟨Function.LeftInverse.injective inj,fun x => ?_,fun x => ⟨_,sur x⟩⟩
  change dual a.f 1 (R:=R) x = 0 ↔ ∃ y : Coh C.V R 1, dual b.f 1 y = x
  constructor
  · intro hx
    refine ⟨dual p 1 x,vadd_inj (AddMonoidHom.ext fun z => ?_)⟩
    obtain ⟨y,hy⟩ := (s.ex (z - p (b.f z))).mp (by rw [map_sub,hp,sub_self])
    have hz : vadd x (a.f y) = 0 :=
      (vadd_dual a.f x y).symm.trans (by rw [hx];exact congrFun (map_zero (val1 _ _)) _)
    rw [hy,map_sub,sub_eq_zero] at hz
    erw [vadd_dual,vadd_dual]
    exact hz.symm
  · rintro ⟨y,rfl⟩
    exact (dual_comp b.f a.f (R:=R) (n:=1) y).trans (dual_zero (b.f.comp a.f)
      (fun x => (s.ex _).mpr ⟨x,rfl⟩) _)

def Tiny (V : Type) [AddCommGroup V] : Prop :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → x = y

lemma Tiny.sub (h : Tiny V) (f : W →+ V) (hf : Injective f) : Tiny W :=
  fun x y hx hy => hf (h (f x) (f y) (fun h => hx (hf (h.trans (map_zero _).symm)))
    (fun h => hy (hf (h.trans (map_zero _).symm))))

lemma Tiny.img (h : Tiny V) (f : V →+ W) (hf : Surjective f) : Tiny W := by
  intro x y hx hy
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,rfl⟩ := hf y
  exact congrArg f (h a b (fun he => hx (by rw [he,map_zero]))
    (fun he => hy (by rw [he,map_zero])))

lemma char_zero {p : V →+ W} (hp : Injective p) (h : S0 (triv G W) 1) :
    S0 (triv G V) 1 := by
  let f : Hom (triv G V) (triv G W) := ⟨p,fun _ _ => rfl⟩
  apply s_of_all
  intro x
  have he := h.zero (hMap f 1 x)
  apply val1_inj G V
  funext g
  apply hp
  rw [map_zero,Pi.zero_apply,map_zero]
  have e : p (val1 G V x g) = val1 G W (hMap f 1 x) g := by
    obtain ⟨z,rfl⟩ := cl_surj _ _ x
    rfl
  rw [e,he,map_zero,Pi.zero_apply]

lemma tiny_h0 (h : Tiny A.V) : Tiny (H A 0) := by
  intro x y hx hy
  obtain ⟨a,ha,rfl⟩ := h0_sur x
  obtain ⟨b,hb,rfl⟩ := h0_sur y
  exact (h0_eq _ _).mpr (h _ _ (fun e => hx ((h0_zero _).mpr e)) (fun e => hy ((h0_zero _).mpr e)))

def evalF (R : Type) [AddCommGroup R] : Coh F R 1 →+ R :=
  (Pi.evalAddMonoidHom _ (Multiplicative.ofAdd 1)).comp (val1 _ R)

lemma bit (x : F) : x = 0 ∨ x = 1 := by revert x;decide

lemma evalF_inj (R : Type) [AddCommGroup R] : Injective (evalF R) := by
  intro x y h
  apply vadd_inj
  apply AddMonoidHom.ext
  intro z
  rcases bit z with rfl|rfl
  · rw [map_zero,map_zero]
  · exact h

lemma evalF_two (x : Coh F R 1) : (2 : ℕ) • evalF R x = 0 := by
  change (2 : ℕ) • vadd x 1 = 0
  rw [← map_nsmul,twoF 1,map_zero]

lemma base_h1 (h : S0 (triv G R) 1) : S0 (der (triv G F) R 1) 1 := by
  let a : Hom (der (triv G F) R 1) (triv G (Coh F R 1)) :=
    ⟨AddMonoidHom.id _,fun g x => dual_id (AddMonoidHom.id F) (fun _ => rfl) (R:=R) (n:=1) x⟩
  exact (isoS (f:=a) bijective_id _).mpr (char_zero (p:=evalF R) (evalF_inj _) h)

lemma tinyC (h : ∀ x y : R, (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
    x ≠ 0 → y ≠ 0 → x = y) : Tiny (Coh F R 1) :=
  fun x y hx hy => evalF_inj R (h _ _ (evalF_two x) (evalF_two y)
    (fun e => hx (evalF_inj R (e.trans (map_zero _).symm)))
    (fun e => hy (evalF_inj R (e.trans (map_zero _).symm))))
end CGap
end

/-! ## 10. The two-primary subgroup of the rational circle and the cyclic base case -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B : Mod G} {n : ℕ} {V W R : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup R]

abbrev CircleQ := AddCircle (1 : ℚ)
def primary : AddSubgroup CircleQ where
  carrier := {x | ∃ k : ℕ, (2^k : ℕ) • x = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [smul_add,pow_add,mul_smul _ _ y,hb,mul_comm,mul_smul,ha,smul_zero,smul_zero,add_zero]
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨a,by rw [smul_neg,ha,neg_zero]⟩

abbrev T := ↥primary
lemma pt : PT T := by
  intro x
  obtain ⟨a,ha⟩ := x.2
  exact ⟨a,Subtype.ext ha⟩

lemma halve (x : T) : ∃ y : T, (2 : ℕ) • y = x := by
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples (1 : ℚ)) x.1
  let y : CircleQ := ↑(z / 2)
  have hy : (2 : ℕ) • y = x.1 := by
    unfold y
    rw [← AddCircle.coe_nsmul,show (2 : ℕ) • (z/2) = z by rw [two_nsmul];ring]
    exact hz
  obtain ⟨k,hk⟩ := x.2
  exact ⟨⟨y,⟨k+1,by rw [pow_succ,mul_smul,hy,hk]⟩⟩,Subtype.ext hy⟩

lemma div_pow (n : ℕ) (x : T) : ∃ y : T, (2 ^ n : ℕ) • y = x := by
  induction n with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨y,rfl⟩ := ih
    obtain ⟨z,hz⟩ := halve y
    exact ⟨z,by rw [pow_succ,mul_smul,hz]⟩

def halfQ : CircleQ := ↑((1 : ℚ)/2)
lemma two_halfQ : (2 : ℕ) • halfQ = 0 := by
  unfold halfQ
  rw [← AddCircle.coe_nsmul,show (2 : ℕ) • ((1:ℚ)/2) = 1 by rw [two_nsmul];norm_num]
  exact AddCircle.coe_period _

def halfT : T := ⟨halfQ,1,by rw [pow_one];exact two_halfQ⟩

lemma half_ne : halfT ≠ 0 := by
  intro eq
  have he : halfQ = 0 := congrArg Subtype.val eq
  have h : addOrderOf halfQ = 2 := by
    have : Fact (0 < (1:ℚ)) := ⟨by decide⟩
    simpa only [halfQ,Nat.cast_ofNat] using
      AddCircle.addOrderOf_period_div (p:=(1:ℚ)) (by decide : 0 < 2)
  rw [he,addOrderOf_zero] at h
  contradiction

lemma two_half : (2 : ℕ) • halfT = 0 := Subtype.ext two_halfQ

lemma one_half {x : T} (hx : (2 : ℕ) • x = 0) (h : x ≠ 0) : x = halfT := by
  have : Fact (0 < (1:ℚ)) := ⟨by decide⟩
  have e : (2 : ℕ) • x.1 = 0 := congrArg Subtype.val hx
  obtain ⟨k,hk,he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp e
  interval_cases k
  · exact False.elim (h (Subtype.ext (by simpa using he.symm)))
  · exact Subtype.ext (by simpa only [halfT,halfQ,Nat.cast_one,Nat.cast_ofNat,mul_one] using he.symm)

def small : F →+ T where
  toFun a := if a = 0 then 0 else halfT
  map_zero' := if_pos rfl
  map_add' a b := by
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
      simp [show (1 : F) + 1 = 0 by decide,show halfT + halfT = 0 by simpa [two_nsmul] using two_half]

lemma small_inj : Injective small := by
  rw [injective_iff_map_eq_zero]
  intro x h
  rcases bit x with rfl|rfl
  · rfl
  · change (if (1:F) = 0 then 0 else halfT) = 0 at h
    exact (half_ne ((if_neg one_ne_zero).symm.trans h)).elim

def multN (A : Mod G) (m : ℕ) : Hom A A :=
  ⟨m • AddMonoidHom.id _,fun g x => (map_nsmul (A.act g) m x).symm⟩

def smallG (G : Type) [Group G] : Hom (triv G F) (triv G T) :=
  ⟨small,fun _ _ => rfl⟩
lemma coeff (G : Type) [Group G] : SES (smallG G) (multN (triv G T) 2) := by
  refine ⟨small_inj,fun x => ?_,halve⟩
  change (2 : ℕ) • (show T from x) = 0 ↔ ∃ y, small y = x
  constructor
  · intro hx
    by_cases h : x = 0
    · exact ⟨0,(map_zero _).trans h.symm⟩
    exact ⟨1,(show small 1 = halfT by simp [small]).trans (one_half hx h).symm⟩
  · rintro ⟨y,rfl⟩
    exact (map_nsmul small 2 y).symm.trans ((congrArg small (twoF y)).trans (map_zero _))

lemma tiny_T : Tiny (Coh F T 1) :=
  tinyC fun _ _ ha hb hx hy => (one_half ha hx).trans (one_half hb hy).symm

lemma lift_small {x : H (triv G T) n} (hx : (2 : ℕ) • x = 0) :
    ∃ y : H (triv G F) n, hMap (smallG G) n y = x := by
  apply ((coeff G).exact_mid n x).mp
  exact (hMap_nsmul _ 2 (fun _ => rfl) _).trans hx

lemma small_zero (h : S0 (triv G T) n) (k : S0 (triv G T) (n+1)) :
    S0 (triv G F) (n+1) := (coeff G).left k h

lemma char_small (h : S0 (triv G T) 1) : S0 (triv G F) 1 :=
  char_zero small_inj h

lemma finiteH [Finite G] [Finite A.V] (n : ℕ) : Finite (H A n) := by
  have : Finite (Co A n) := inferInstance
  have : Finite (Z A n) := Finite.of_injective (Z A n).subtype Subtype.val_injective
  exact Finite.of_surjective _ (cl_surj A n)

lemma killed [Finite G] (n : ℕ) :
    ∃ k : ℕ, ∀ x : H (triv G T) (n+1), (2^k : ℕ) • x = 0 := by
  obtain ⟨k,m,hm,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α:=G)).ne'
  refine ⟨k,fun x => odd_cancel hm (pt_H (A:=triv G T) pt _) ?_⟩
  rw [← mul_smul,mul_comm,← e]
  exact annih x

lemma finT [Finite G] (n : ℕ) : Finite (H (triv G T) (n+1)) := by
  obtain ⟨k,hk⟩ := killed (G:=G) n
  let a := multN (triv G T) (2^k)
  have s : SES (kin a) a := sesK (a:=a) (div_pow k)
  have hm : Surjective (hMap (kin a) (n+1)) :=
    sur_ex (s.exact_mid _) (fun x => (hMap_nsmul a (2^k) (fun _ => rfl) x).trans (hk x))
  have hf := AddCircle.finite_torsion (1 : ℚ) (show 0 < (2^k : ℕ) from by positivity)
  have : Finite {x : CircleQ | (2^k : ℕ) • x = 0} := hf.to_subtype
  let f : (ker a).V → {x : CircleQ | (2^k : ℕ) • x = 0} :=
    fun x => ⟨x.1.1,congrArg (fun y : T => y.1) x.2⟩
  have : Finite (ker a).V := Finite.of_injective f fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : {x : CircleQ | (2^k : ℕ) • x = 0} => z.1) e))
  have := finiteH (A:=ker a) (n+1)
  exact Finite.of_surjective _ hm

def xy (g h : G) : Fin 2 → G := pre g (oneAt h)

omit [Group G] in
lemma at_two (v : Fin 2 → G) : xy (v 0) (v 1) = v :=
  (congrArg (pre (v 0)) (at_one (tl v))).trans (eta_pre v)

lemma d2_eq (A : Mod G) (u : Co A 2) (g h k : G) :
    d A 2 u (pre g (xy h k)) = A.act g (u (xy h k)) - u (xy (g*h) k) +
      u (xy g (h*k)) - u (xy g h) := by
  rw [d_pre,Fin.sum_univ_two]
  have e : Fin.contractNth 0 (· * ·) (xy h k) = oneAt (h*k) :=
    (contract0 h (oneAt k)).trans (at_one _).symm
  have f : Fin.contractNth 1 (· * ·) (xy h k) = oneAt h :=
    (contract_succ h (oneAt k) 0).trans (at_one _).symm
  rw [e,f,Fin.val_zero,pow_one,neg_smul,one_smul,show ((1 : Fin 2).val + 1) = 2 from rfl,
    neg_one_sq,one_smul,← sub_sub,sub_neg_eq_add]
  rfl

def zval (z : Z A 2) (g h : G) := z.1 (xy g h)

lemma cocycle (z : Z A 2) (g h k : G) :
    A.act g (zval z h k) + zval z g (h*k) = zval z (g*h) k + zval z g h := by
  have e := congrFun (isZ z) (pre g (xy h k))
  rw [d2_eq,Pi.zero_apply,sub_eq_zero,← add_sub_right_comm,sub_eq_iff_eq_add'] at e
  exact e

lemma z_l (z : Z A 2) (g : G) : zval z 1 g = zval z 1 1 := by
  have h := cocycle z 1 1 g
  rw [one_mul,one_mul,A.one] at h
  exact add_left_cancel h
lemma z_r (z : Z A 2) (g : G) : zval z g 1 = A.act g (zval z 1 1) := by
  have h := cocycle z g 1 1
  rw [one_mul,mul_one] at h
  exact (add_right_cancel h).symm

lemma zbuild (A : Mod G) (f : G → G → A) (h : ∀ x y z, A.act x (f y z) + f x (y*z) =
    f (x*y) z + f x y) : (fun v : Fin 2 → G => f (v 0) (v 1)) ∈ Z A 2 := by
  change d A 2 _ = 0
  funext v
  let u : Co A 2 := fun v => f (v 0) (v 1)
  have e : pre (v 0) (xy (v 1) (v 2)) = v :=
    (congrArg (pre (v 0)) (at_two (tl v))).trans (eta_pre v)
  refine (congrArg (d A 2 u) e.symm).trans ?_
  rw [d2_eq,Pi.zero_apply,sub_eq_zero,← add_sub_right_comm,sub_eq_iff_eq_add']
  exact h _ _ _

lemma second_zero : S0 (triv (Multiplicative F) T) 2 := by
  let A := triv (Multiplicative F) T
  apply (s0_iff A 2).mpr
  intro z
  let g : Multiplicative F := Multiplicative.ofAdd 1
  let b : T := zval z 1 1
  obtain ⟨c,hc⟩ := halve ((show T from zval z g g) + b)
  have hgg : g*g = 1 := congrArg Multiplicative.ofAdd (show (1:F)+1=0 by decide)
  have bits (x : Multiplicative F) : x = 1 ∨ x = g :=
    (bit x.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)
  let v (x : Multiplicative F) : T := if x = 1 then b else c
  have hv (x y : Multiplicative F) : v y - v (x*y) + v x = zval z x y := by
    have e0 : v 1 = b := if_pos rfl
    have e1 : v g = c := if_neg (show g ≠ 1 from fun h => one_ne_zero (congrArg Multiplicative.toAdd h))
    rcases bits x with rfl|rfl
    · rw [one_mul,sub_self,zero_add,e0,z_l]
    rcases bits y with rfl|rfl
    · rw [mul_one,sub_add_cancel,e0,z_r];rfl
    · rw [hgg,e1,e0,← add_sub_right_comm,← two_nsmul,hc,add_sub_cancel_right]
  refine ⟨fun x => v (x 0),?_⟩
  funext x
  erw [d1]
  exact (hv (x 0) (x 1)).trans (congrArg z.1 (at_two x))
end CGap
end

/-! ## 11. Realizing a two-cocycle by a finite group extension -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A B : Mod G} {n : ℕ} {V W R : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup R]

structure Total (z : Z A 2) where
  x : A
  g : G

namespace Total
variable {z : Z A 2}
lemma ext {a b : Total z} (hx : a.x = b.x) (hg : a.g = b.g) : a = b := by
  cases a;cases b;congr

instance [Finite A.V] [Finite G] : Finite (Total z) :=
  Finite.of_injective (fun a => (a.x,a.g)) fun _ _ h =>
    ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Group (Total z) where
  one := ⟨-zval z 1 1,1⟩
  mul a b := ⟨a.x + A.act a.g b.x + zval z a.g b.g,a.g * b.g⟩
  inv a := ⟨-zval z 1 1 - A.act a.g⁻¹ a.x - zval z a.g⁻¹ a.g,a.g⁻¹⟩
  one_mul a := ext (by
    change -zval z 1 1 + A.act 1 a.x + zval z 1 a.g = a.x
    rw [A.one,z_l z a.g];abel) (one_mul _)
  mul_one a := ext (by
    change a.x + A.act a.g (-zval z 1 1) + zval z a.g 1 = a.x
    rw [map_neg,z_r z a.g];abel) (mul_one _)
  mul_assoc a b c := ext (by
    change a.x + A.act a.g b.x + zval z a.g b.g + A.act (a.g*b.g) c.x +
        zval z (a.g*b.g) c.g =
      a.x + A.act a.g (b.x + A.act b.g c.x + zval z b.g c.g) + zval z a.g (b.g*c.g)
    rw [A.mul,map_add,map_add,add_assoc a.x _ (zval z a.g (b.g*c.g)),
      add_assoc _ (A.act a.g (zval z b.g c.g)) _,cocycle]
    abel) (mul_assoc _ _ _)
  inv_mul_cancel a := ext (by
    change -zval z 1 1 - A.act a.g⁻¹ a.x - zval z a.g⁻¹ a.g + A.act a.g⁻¹ a.x +
      zval z a.g⁻¹ a.g = -zval z 1 1
    abel) (inv_mul_cancel _)

def inc (z : Z A 2) : Multiplicative A.V →* Total z where
  toFun v := ⟨v.toAdd - zval z 1 1,1⟩
  map_one' := ext (zero_sub _) rfl
  map_mul' a b := ext (by
    change a.toAdd + b.toAdd - zval z 1 1 =
      a.toAdd - zval z 1 1 + A.act 1 (b.toAdd - zval z 1 1) + zval z 1 1
    rw [A.one];abel) (one_mul _).symm

def proj (z : Z A 2) : Total z →* G := ⟨⟨Total.g,rfl⟩,fun _ _ => rfl⟩

lemma seq (z : Z A 2) : Ext (inc z) (proj z) := by
  refine ⟨fun a b h => Multiplicative.toAdd.injective (sub_left_inj.mp (congrArg Total.x h)),
    fun g => ⟨⟨0,g⟩,rfl⟩,fun a => ⟨fun ha => ?_,?_⟩⟩
  · exact ⟨Multiplicative.ofAdd (a.x + zval z 1 1),ext (add_sub_cancel_right _ _) ha.symm⟩
  · rintro ⟨a,rfl⟩;rfl

lemma via (u : Total z) : Via (inc z) u (mu (A.act u.g⁻¹)) := by
  intro x
  apply ext
  · change u.x + A.act u.g (A.act u.g⁻¹ x.toAdd - zval z 1 1) + zval z u.g 1 =
      x.toAdd - zval z 1 1 + A.act 1 u.x + zval z 1 u.g
    rw [map_sub,← A.mul,mul_inv_cancel,A.one,z_l z u.g,z_r z u.g,A.one];abel
  · exact (mul_one _).trans (one_mul _).symm

def model (z : Z A 2) (R : Type) [AddCommGroup R] (n : ℕ) :
    Models (inc z) (proj z) (triv (Total z) R) n (der A R n) where
  e := AddEquiv.refl _
  comp u t h x := by
    obtain rfl := (seq z).same h (via u)
    rfl

lemma killed (z : Z A 2) :
    hMap (restrict (proj z) A) 2 (cl A 2 z) = 0 := by
  rw [hMap_cl,cl_zero]
  let v : Co (res (proj z) A) 1 := fun t => -(t 0).x
  refine ⟨v,?_⟩
  funext t
  rw [d1]
  let a := t 0
  let b := t 1
  have e : (proj z) ∘ t = xy a.g b.g := (at_two ((proj z) ∘ t)).symm
  change A.act a.g (-b.x) - -(a.x + A.act a.g b.x + zval z a.g b.g) + -a.x = z.1 ((proj z) ∘ t)
  rw [e,map_neg]
  unfold zval
  abel
end Total

lemma zero_copy {ι : Type} [IsEmpty ι] (j n : ℕ) : S0 (der (copies A ι) T (j+1)) n := by
  apply zeroes
  intro x
  let V := (copies A ι).V
  have hs : Subsingleton V := inferInstanceAs (Subsingleton (ι → A.V))
  have e : ∀ a : V, AddMonoidHom.id V a = 0 := fun _ => Subsingleton.elim _ _
  exact (dual_id (AddMonoidHom.id V) (fun _ => rfl) (R:=T) (n:=j+1) x).symm.trans
    (dual_zero _ e _)

def evCopy (A : Mod G) {ι : Type} (i : ι) : Hom (copies A ι) A :=
  ⟨Pi.evalAddMonoidHom _ i,fun _ _ => rfl⟩

lemma copy_one {ι : Type} [Subsingleton ι] (i : ι) (j n : ℕ) :
    S0 (der A T j) n ↔ S0 (der (copies A ι) T j) n :=
  der_isoS _ _ _ (a:=evCopy A i) ⟨fun x y h => funext fun k => by
    obtain rfl : k = i := Subsingleton.elim _ _
    exact h,fun x => ⟨fun _ => x,rfl⟩⟩

structure Ready (A : Mod G) (r : ℕ) : Prop where
  low : ∀ i, i < r → S0 (der A T 1) i
  min : Tiny (H (der A T 1) r)
  next : S0 (der A T 1) (r+1)
  high : ∀ (ι : Type) [Finite ι] (j i : ℕ), j+2 ≤ 6 → i < r →
    S0 (der (copies A ι) T (j+2)) i
  last : S0 (der A T 2) r

lemma start_ready (G : Type) [Group G] (h : S0 (triv G T) 1) : Ready (triv G F) 0 := by
  refine ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),tiny_h0 (A:=der (triv G F) T 1) tiny_T,
    base_h1 h,fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h),?_⟩
  exact zeroes _ second_zero.zero _

namespace Ready
variable {r : ℕ} (h : Ready A r) (hr : r ≤ 4)
include h hr
lemma rows {a b : ℕ} (e : a + (b+2) ≤ r+2) : S0 (der A T (b+2)) a := by
  by_cases ha : a < r
  · exact (copy_one (A:=A) () _ _).mpr (h.high Unit _ _ (by omega) ha)
  have he : b = 0 := by omega
  have hk : a = r := by omega
  rw [he,hk]
  exact h.last

lemma clean (z : Z A 2) (m : ℕ) (he : m ≤ r+2) (hne : m ≠ r+1) :
    Ext.Clean (Total.inc z) (Total.proj z) (triv (Total z) T) m := by
  intro a b e
  refine ⟨_,⟨Total.model z T (b+1)⟩,?_⟩
  cases b with
  | zero =>
    by_cases hm : a < r
    · exact h.low a hm
    rw [show a = r+1 by omega]
    exact h.next
  | succ b => exact h.rows hr (by omega)
end Ready

def Nice (p : D →* G) (r : ℕ) : Prop :=
  (∀ m, m ≤ r → Bijective (pullH (R:=T) p m)) ∧
  Surjective (pullH (R:=T) p (r+2)) ∧
  (¬ Injective (pullH (R:=T) p (r+2)) → Bijective (pullH (R:=T) p (r+1)))

lemma Ready.nice {r : ℕ} (h : Ready A r) (hr : r ≤ 4) (z : Z A 2) :
    Nice (Total.proj z) r := by
  let s := Total.seq z
  let f := pullT (Total.proj z) T
  have hf : Fixed (Total.inc z) f := ⟨injective_id,fun x _ => ⟨x,rfl⟩⟩
  have he (m : ℕ) (hm : m ≤ r+2) (hne : m ≠ r+1) :=
    s.edge hf (h.clean hr z m hm hne)
  refine ⟨?_,(he _ le_rfl (by omega)).1,fun hn =>
    ⟨(he r (by omega) (by omega)).2,?_⟩⟩
  · intro m hm
    cases m with
    | zero => exact s.fixed0 hf
    | succ m => exact ⟨(he m (by omega) (by omega)).2,(he (m+1) (by omega) (by omega)).1⟩
  · exact s.corner hf (Total.model z T 1) h.min (fun a b e =>
      ⟨_,⟨Total.model z T (b+2)⟩,h.rows hr (by omega)⟩) hn

lemma Nice.compose {r : ℕ} {p : D →* G} {q : E →* D} (hq : Nice q r)
    (h : ∀ m, m ≤ r+2 → Bijective (pullH p m (R:=T))) : Nice (p.comp q) r := by
  have e (m : ℕ) : ⇑(pullH (p.comp q) m (R:=T)) =
      ⇑(pullH q m (R:=T)) ∘ ⇑(pullH p m (R:=T)) :=
    funext fun _ => (pull_comp p q _).symm
  unfold Nice
  simp only [e]
  refine ⟨fun m hm => (hq.1 _ hm).comp (h _ (by omega)),
    hq.2.1.comp (h _ le_rfl).2,fun hi => ?_⟩
  exact (hq.2.2 fun hj => hi (hj.comp (h _ le_rfl).1)).comp (h _ (by omega))
end CGap
end

/-! ## 12. Dimension shifts and removal of one nonzero class -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A : Mod G} {P B : Mod (G × D)} {r n j : ℕ} {ι : Type}
variable {a : Hom (res (MonoidHom.fst G D) A) P} {b : Hom P B}

lemma der_pt (A : Mod G) [Finite A.V] (j : ℕ) : PT (der A T j).V := by
  have : Finite (Multiplicative A.V) := inferInstance
  exact pt_H (A:=triv (Multiplicative A.V) T) pt j

def derInf (D : Type) [Group D] (A : Mod G) (j : ℕ) :=
  (derRes (MonoidHom.fst G D) A T j)
def infDer (D : Type) [Group D] (A : Mod G) (j : ℕ) :
    Arr (MonoidHom.fst G D) (der A T j) (der (res (MonoidHom.fst G D) A) T j) :=
  (Arr.rev (f:=derInf D A j) bijective_id).cmp (restrict (MonoidHom.fst G D) (der A T j))

lemma infDer_bij [Finite A.V] (hd : Clear D 6) (hn : n ≤ 6) (j : ℕ) :
    Bijective (hMap (infDer D A j) n) := by
  have h := (prodR G D).simple (A:=der A T j) hd (der_pt A j) hn
  have hf : Bijective (derInf D A j).f := bijective_id
  have k := isoH (f:=Arr.rev hf) (show Bijective (Arr.rev hf).f from
    (AddEquiv.ofBijective _ hf).symm.bijective) n
  have e : ⇑(hMap (infDer D A j) n) = ⇑(hMap (Arr.rev hf) n) ∘
      ⇑(hMap (restrict (MonoidHom.fst G D) (der A T j)) n) :=
    funext fun x => (hMap_cmp _ _ x).symm
  rw [e]
  exact k.comp h

lemma copy_iso [Finite A.V] (hd : Clear D 6) (hn : n ≤ 6) (j : ℕ) (t : ℕ) :
    S0 (der (copies (res (MonoidHom.fst G D) A) (Fin t)) T j) n ↔
    S0 (der (copies A (Fin t)) T j) n := by
  have : Finite (copies A (Fin t)).V := inferInstanceAs (Finite (Fin t → A.V))
  exact (by_bij (infDer_bij (A:=copies A (Fin t)) hd hn j)).symm

lemma trivial_last (A : Mod G) (D : Type) [Group D] (g : D)
    (x : res (MonoidHom.fst G D) A) :
    (res (MonoidHom.fst G D) A).act (MonoidHom.inr G D g) x = x := A.one _

lemma next_high [Finite A.V] (s : SES a b)
    (ha : Rich (res (MonoidHom.inr G D) P) 6) (hd : Clear D 6)
    (hp : Two P.V) (hb : Two B.V) (hj : j+1 ≤ 6) (hn : n < 6)
    (h : ∀ t v, t+v = n → 0 < t → S0 (der (copies A (Fin t)) T (j+1)) v) :
    S0 (der B T (j+1)) n := by
  apply Grid.cech s hp hb
  intro t v e
  have hv : v < 6 := by omega
  refine der_pair (B:=copies (res (MonoidHom.fst G D) A) (Fin t)) _ (prodR G D) ha (fun g x => funext fun i =>
    trivial_last A D g (x i)) _ hj hv ?_
  apply (copy_iso (A:=A) hd hv.le _ _).mpr
  cases t with
  | zero => exact zero_copy _ _
  | succ t => exact h (t+1) v e (by omega)

def flatten (A : Mod G) (ι κ : Type) :
    Hom (copies (copies A ι) κ) (copies A (κ × ι)) :=
  ⟨⟨⟨fun f p => f p.1 p.2,rfl⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

lemma flat (A : Mod G) (ι κ : Type) : Bijective (flatten A ι κ).f :=
  ⟨fun _ _ e => funext fun k => funext fun i => congrFun e (k,i),
    fun f => ⟨fun k i => f (k,i),rfl⟩⟩

lemma Ready.advance [Finite A.V] (h : Ready A r) (hr : r < 4)
    (s : SES a b) (ha : Rich (res (MonoidHom.inr G D) P) 6)
    (hd : Clear D 6) (hp : Two P.V) (hb : Two B.V) : Ready B (r+1) := by
  have d := s.dual_ex hp hb T
  have vanish (m : ℕ) (hm : m < 6) := der_kill _ (prodR G D) ha T (j:=0) (by decide) hm
  have iso (m : ℕ) (hm : m ≤ 6) := infDer_bij (A:=A) hd hm 1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact d.left0 (vanish _ (by decide))
    | succ i => exact d.left (vanish _ (by omega)) ((by_bij (iso i (by omega))).mp
        (h.low _ (by omega)))
  · exact (h.min.img _ (iso r (by omega)).2).img _ (d.conn_sur (vanish _ (by omega)))
  · exact d.left (vanish _ (by omega)) ((by_bij (iso _ (by omega))).mp h.next)
  · intro ι ft j v hj hv
    have : Finite (copies A ι).V := inferInstanceAs (Finite (ι → A.V))
    apply next_high (A:=copies A ι) (a:=allMap a ι) (b:=allMap b ι) (s.all ι)
      (ha.copies_r ι) hd (hp.pi _) (hb.pi _) hj (by omega)
    intro t u e ht
    exact (der_isoS _ _ _ (a:=flatten A ι (Fin t)) (flat _ _ _)).mp
      (h.high _ _ _ hj (by omega))
  · apply next_high s ha hd hp hb (by decide) (by omega)
    intro t v e ht
    by_cases he : t = 1
    · subst t
      have hv : v = r := by omega
      subst v
      exact (copy_one (0 : Fin 1) _ _).mp h.last
    exact h.high _ 0 _ (by decide) (by omega)

lemma SES.pull_eq {K L M : Mod G} {a : Hom K L} {b : Hom L M}
    (s : SES a b) (p : D →* G) (x : H M n) :
    (s.r p).conn n (hMap (restrict p M) n x) =
      hMap (restrict p K) (n+1) (s.conn n x) :=
  s.natural (s.r p) (restrict p K) (restrict p L) (restrict p M)
    (fun _ => rfl) (fun _ => rfl) _

lemma SES.takeback {K L M : Mod G} {a : Hom K L} {b : Hom L M}
    (s : SES a b) (p : D →* G) (x : H M n) (hx : hMap (restrict p M) n x = 0) :
    hMap (restrict p K) (n+1) (s.conn n x) = 0 := by
  rw [← s.pull_eq,hx,map_zero]

lemma shift_class (s : SES a b) (x : H A (n+1))
    (f : Arr (MonoidHom.fst G D) (coind G A.V) P)
    (e : ∀ y, f.f ((co A).f y) = a.f y) :
    ∃ z : H B n, s.conn n z = hMap (restrict (MonoidHom.fst G D) A) (n+1) x := by
  apply (s.conn_ex n _).mp
  have eq := hMap_comm (restrict (MonoidHom.fst G D) A) f (co A) a
    (fun _ => rfl) (fun y => (e y).symm) x
  rw [eq,(coind_s0 G A.V n).zero (hMap (co A) _ x),map_zero]

def adjoin (f : Arr (MonoidHom.fst G D) (coind G A.V) P) :
    Hom (res (MonoidHom.fst G D) A) P :=
  ⟨f.f.comp (co A).f,fun g y =>
    (congrArg f.f ((co A).eqv g.1 y)).trans (f.eqv g _)⟩

lemma erase_class {G : Type} [Group G] [Finite G] {A : Mod G} [Finite A.V]
    (n r : ℕ) (le : r+n ≤ 4) (ha : Two A.V) (h : Ready A r) (x : H A (n+2)) :
    ∃ (E : Type) (_ : Group E) (_ : Finite E) (p : E →* G),
      Nice p (r+n) ∧ hMap (restrict p A) (n+2) x = 0 := by
  induction n generalizing G r with
  | zero =>
    obtain ⟨z,rfl⟩ := cl_surj _ _ x
    exact ⟨Total z,inferInstance,inferInstance,Total.proj z,h.nice le z,Total.killed z⟩
  | succ n ih =>
    have : Finite (coind G A.V).V := inferInstanceAs (Finite (G → A.V))
    obtain ⟨D,gd,fd,P,fp,f,cl,hp,hf,depth⟩ := makeUp (coind G A.V) (ha.pi _) 6
    let a := adjoin (A:=A) f
    have s := sesQ (i:=a) (hf.comp (co_inj A))
    have hq : Two (quot a).V := hp.img (sur a).f s.sur
    have : Finite (quot a).V := Finite.of_surjective (sur a).f s.sur
    have next := h.advance (by omega) s depth cl hp hq
    obtain ⟨z,hz⟩ := shift_class s x f (fun _ => rfl)
    obtain ⟨E,ge,fe,p,hp',he⟩ := ih (r+1) (by omega) hq next z
    have hkill := s.takeback p z he
    rw [hz,hMap_cmp] at hkill
    let q := MonoidHom.fst G D
    refine ⟨E,ge,fe,q.comp p,?_,hkill⟩
    rw [show r+(n+1) = r+1+n by omega]
    apply hp'.compose
    exact fun m hm => (prodR G D).simple (A:=triv G T) cl pt (n:=m) (by omega)

lemma remove_one [Finite G] (h : S0 (triv G T) 1) (n : ℕ) (hn : n ≤ 4)
    (bad : ¬ S0 (triv G T) (n+2)) :
    ∃ (E : Type) (_ : Group E) (_ : Finite E) (p : E →* G),
      (∀ i, i < n+2 → Bijective (pullH p i (R:=T))) ∧
      Surjective (pullH p (n+2) (R:=T)) ∧ ¬ Injective (pullH p (n+2) (R:=T)) := by
  obtain ⟨x,hx⟩ := not_forall.mp (fun h => bad (s_of_all h))
  obtain ⟨y,hy,hy2⟩ := fixed_pt (pt_H (A:=triv G T) pt (n+2)) hx
  obtain ⟨z,hz⟩ := lift_small hy2
  have : Finite (triv G F).V := inferInstanceAs (Finite F)
  obtain ⟨E,ge,fe,p,nice,hp⟩ := erase_class (A:=triv G F) n 0 (by omega)
    twoF (start_ready _ h) z
  rw [zero_add] at nice
  have hkill : pullH p (n+2) y = 0 := by
    have he := hMap_comm (restrict p (triv G F)) (pullT p T) (smallG G) (smallG E)
      (fun _ => rfl) (fun _ => rfl) z
    rw [hz,hp,map_zero] at he
    exact he.symm
  have ni : ¬ Injective (pullH p (n+2) (R:=T)) :=
    fun hi => hy (hi (hkill.trans (map_zero _).symm))
  refine ⟨E,ge,fe,p,fun i hi => ?_,nice.2.1,ni⟩
  by_cases k : i ≤ n
  · exact nice.1 i k
  rw [show i = n+1 by omega]
  exact nice.2.2 ni
end CGap
end

/-! ## 13. Termination, the tetrahedral seed and passage back to mod-two coefficients -/

noncomputable section

namespace CGap

open Function
variable {G D E J : Type} [Group G] [Group D] [Group E] [Group J]

variable {A : Mod G} {n : ℕ} {V W : Type} [AddCommGroup V] [AddCommGroup W]

def Gap (G : Type) [Group G] (d : ℕ) : Prop :=
  S0 (triv G T) 1 ∧ ¬ S0 (triv G T) 2 ∧ ∀ i, 3 ≤ i → i ≤ d → S0 (triv G T) i

lemma smaller [Finite V] [Finite W] {f : V →+ W} (hs : Surjective f) (hi : ¬ Injective f) :
    Nat.card W < Nat.card V := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective _ hs hi

lemma advance_aux (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) (k : ℕ)
    {G : Type} [Group G] [Finite G] (h : Gap G (n+1))
    (hk : Nat.card (H (triv G T) (n+2)) ≤ k) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D), Gap D (n+2) := by
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    by_cases e : S0 (triv G T) (n+2)
    · refine ⟨G,inferInstance,inferInstance,h.1,h.2.1,fun i hi hj => ?_⟩
      rcases hj.eq_or_lt with rfl|hj
      · exact e
      exact h.2.2 i hi (by omega)
    obtain ⟨E,ge,fe,p,low,sur,ni⟩ := remove_one h.1 n hn' e
    have := finT (G:=G) (n+1)
    have := finT (G:=E) (n+1)
    have lt := smaller (f:=pullH p (n+2) (R:=T)) sur ni
    have he : Gap E (n+1) := by
      exact ⟨(by_bij (low 1 (by omega))).mp h.1,
        fun he => h.2.1 ((by_bij (low 2 (by omega))).mpr he),
        fun i hi hj => (by_bij (low i (by omega))).mp (h.2.2 _ hi hj)⟩
    exact ih _ (lt_of_lt_of_le lt hk) he le_rfl

lemma advance [Finite G] (h : Gap G (n+1)) (hn : 1 ≤ n) (hn' : n ≤ 4) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D), Gap D (n+2) :=
  advance_aux n hn hn' _ h le_rfl

lemma gap_mod [Finite G] (h : Gap G 6) :
    ¬ S0 (triv G F) 2 ∧ S0 (triv G F) 4 ∧ S0 (triv G F) 5 ∧ S0 (triv G F) 6 := by
  have hp : ∀ i, 3 ≤ i → i ≤ 5 → S0 (triv G F) (i+1) :=
    fun i hi hj => small_zero (h.2.2 _ hi (by omega)) (h.2.2 _ (by omega) (by omega))
  refine ⟨?_,hp 3 (by decide) (by decide),hp 4 (by decide) (by decide),hp 5 (by decide) (by decide)⟩
  intro hz
  apply h.2.1
  apply s_of_all
  intro x
  by_contra he
  obtain ⟨y,hy,hk⟩ := fixed_pt (pt_H (A:=triv G T) pt 2) he
  obtain ⟨z,rfl⟩ := lift_small hk
  rw [hz.zero z,map_zero] at hy
  exact hy rfl

namespace Seed
abbrev C3 := Multiplicative (ZMod 3)
abbrev V2 := F × F

def rot (g : C3) (x : V2) : V2 :=
  if g.toAdd = 0 then x else if g.toAdd = 1 then (x.2,x.1+x.2) else (x.1+x.2,x.1)

lemma rot0 : ∀ g, rot g 0 = 0 := by decide
lemma rot_sum : ∀ g x y, rot g (x+y) = rot g x + rot g y := by decide
lemma rot_mul : ∀ g h x, rot (g*h) x = rot g (rot h x) := by decide

def plane : Mod C3 where
  V := V2
  act g := ⟨⟨rot g,rot0 g⟩,rot_sum g⟩
  one _ := rfl
  mul := rot_mul

abbrev zeroZ : Z plane 2 := 0
abbrev Q := Total zeroZ
instance finP : Finite plane.V := inferInstanceAs (Finite V2)
lemma odd3 : Odd (Nat.card C3) := by
  have e : Nat.card C3 = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [e]
  decide

def tau : C3 := Multiplicative.ofAdd 1
lemma rot2 : ∀ x, rot tau (rot tau x) = x + rot tau x := by decide

lemma first : S0 (triv Q T) 1 := by
  apply (Total.seq zeroZ).odd _ odd3 pt 0
  intro z hz
  let x : Coh plane.V T 1 := z
  let g : Q := ⟨0,tau⁻¹⟩
  have he : dual (plane.act (tau⁻¹)⁻¹) 1 x = x := hz _ _ (Total.via g)
  rw [inv_inv] at he
  have hv (w : V2) : vadd x (rot tau w) = vadd x w :=
    (vadd_dual (plane.act tau) x w).symm.trans
      (congrArg (fun a : Coh plane.V T 1 => vadd a w) he)
  refine val1_inj (Multiplicative plane.V) T ?_
  funext y
  erw [map_zero,Pi.zero_apply]
  let w : V2 := y.toAdd
  have e := hv (rot tau w)
  rw [rot2] at e
  change vadd x (y.toAdd + plane.act tau y.toAdd) = vadd x (plane.act tau y.toAdd) at e
  rw [map_add,add_eq_right] at e
  exact e

def form (x y : V2) : F := x.1*y.1 + x.1*y.2 + x.2*y.2
lemma form_inv : ∀ g x y, form (rot g x) (rot g y) = form x y := by decide
lemma form_add1 : ∀ x y z, form (x+y) z = form x z + form y z := by decide
lemma form_add2 : ∀ x y z, form x (y+z) = form x y + form x z := by decide

def bil (x y : Q) : T := small (form x.x (rot x.g y.x))
lemma fst_mul (x y : Q) : (x*y).x = x.x + plane.act x.g y.x := add_zero _
lemma form_eq (a b : C3) (u v w : V2) :
    form v (rot b w) + form u (rot a (v + rot b w)) =
      form (u + rot a v) (rot (a*b) w) + form u (rot a v) := by
  rw [rot_sum,form_add2,form_add1,rot_mul,form_inv]
  abel

lemma bil_eq (x y z : Q) :
    bil y z + bil x (y*z) = bil (x*y) z + bil x y := by
  unfold bil
  rw [← map_add,← map_add]
  apply congrArg small
  rw [fst_mul y z,fst_mul x y]
  exact form_eq x.g y.g x.x y.x z.x

def cycle : Z (triv Q T) 2 :=
  ⟨fun v => bil (v 0) (v 1),zbuild (triv Q T) bil bil_eq⟩

def ex : Q := ⟨(1,0),1⟩
def ey : Q := ⟨(0,1),1⟩
lemma commute : ex*ey = ey*ex := rfl

lemma second : ¬ S0 (triv Q T) 2 := by
  intro h
  obtain ⟨v,hv⟩ := (show ∃ v, d (triv Q T) 1 v = cycle.1 from
    (s0_iff _ _).mp h cycle)
  have hh (x y : Q) : v (oneAt y) - v (oneAt (x*y)) + v (oneAt x) = bil x y :=
    (d1_eq _ v x y).symm.trans (congrFun hv (xy x y))
  have e : bil ex ey = bil ey ex := by rw [← hh,← hh,commute];abel
  have h1 : bil ex ey = halfT := by
    change small 1 = _
    simp [small]
  have h0 : bil ey ex = 0 := map_zero small
  exact half_ne (h1.symm.trans (e.trans h0))
end Seed

theorem gap6 : ∃ (G : Type) (_ : Group G) (_ : Finite G), Gap G 6 := by
  have h : Gap Seed.Q 2 := ⟨Seed.first,Seed.second,by intro i hi hj;omega⟩
  obtain ⟨E,gE,fE,hE⟩ := advance (n:=1) h (by decide) (by decide)
  obtain ⟨D,gD,fD,hD⟩ := advance (n:=2) hE (by decide) (by decide)
  obtain ⟨G,gG,fG,hG⟩ := advance (n:=3) hD (by decide) (by decide)
  exact advance (n:=4) hG (by decide) (by decide)
end CGap
end

theorem OMA.solution : type_of% @OMA.S_mo_403116.main := by
  obtain ⟨G,g,f,h⟩ := CGap.gap6
  obtain ⟨h2,h4,h5,h6⟩ := CGap.gap_mod h
  exact ⟨G,g,f,not_subsingleton_iff_nontrivial.mp (fun e => h2 ((CGap.mathlib G 1).mp e)),
    (CGap.mathlib G 3).mpr h4,(CGap.mathlib G 4).mpr h5,(CGap.mathlib G 5).mpr h6⟩
