import OMAStatements.S_mo_509868
import Mathlib.ModelTheory.Satisfiability

namespace P
noncomputable section
open Classical FirstOrder Language BoundedFormula Fin OMA.S_mo_509868
lemma br {L:Language.{0,0}} {M:Type} [L.Structure M]
 {α β:Type} {k:ℕ} (φ:L.Formula α) (vs:α→β ⊕ Fin k) (v:β→M) (xs:Fin k→M):
 (instFormula φ vs).Realize v xs↔φ.Realize (fun a=>Sum.elim v xs (vs a)):=by
 rw [instFormula,realize_relabel,Formula.Realize]
 exact iff_of_eq (congrArg (BoundedFormula.Realize φ _) (funext fun i=>elim0 i))
lemma iC {L:Language.{0,0}} {M:Type} [L.Structure M] {α:Type}:
 ∀ {m n:ℕ} (g:Fin m→Fin n) (φ:L.BoundedFormula α m) (v:α→M) (xs:Fin n→M),
  (mapBVar g φ).Realize v xs↔φ.Realize v (xs ∘ g)
 | _,_,_,BoundedFormula.falsum,_,_=>Iff.rfl
 | _,_,g,BoundedFormula.equal t₁ t₂,v,xs=>by
  have h : ∀ t:L.Term (α ⊕ Fin _),
   (t.relabel (Sum.map id g)).realize (Sum.elim v xs)=
    t.realize (Sum.elim v (xs ∘ g)):=by
   intro t
   rw [Term.realize_relabel]
   congr 1
   ext (a | j) <;> rfl
  simp only [mapBVar,BoundedFormula.Realize,h]
 | _,_,g,BoundedFormula.rel R ts,v,xs=>by
  have h : ∀ i,
   ((ts i).relabel (Sum.map id g)).realize (Sum.elim v xs)=
    (ts i).realize (Sum.elim v (xs ∘ g)):=by
   intro i
   rw [Term.realize_relabel]
   congr 1
   ext (a | j) <;> rfl
  simp only [mapBVar,BoundedFormula.Realize,h]
 | _,_,g,BoundedFormula.imp f₁ f₂,v,xs=>by
  simp only [mapBVar,BoundedFormula.Realize,iC]
 | _,_,g,BoundedFormula.all f,v,xs=>by
  simp only [mapBVar,BoundedFormula.Realize,iC]
  refine forall_congr' fun x=>iff_of_eq (congrArg (f.Realize v) ?_)
  ext j
  refine lastCases ?_ ?_ j
  · simp [snoc]
  · intro i
    simp [snoc]
lemma iD {L:Language.{0,0}} {M:Type} [L.Structure M] {α:Type} {m:ℕ}:
 ∀ {k:ℕ} (fs:Fin k→L.BoundedFormula α m) (v:α→M) (xs:Fin m→M),
  (conjFin fs).Realize v xs ↔ ∀ r:Fin k,(fs r).Realize v xs
 | 0,_,_,_=>by simp [conjFin]
 | k+1,fs,v,xs=>by
  simp only [conjFin,realize_inf,iD]
  exact ⟨fun h r=>lastCases h.2 h.1 r,fun h=>⟨fun r=>h r.castSucc,h (Fin.last k)⟩⟩
lemma jx {L:Language.{0,0}} {M:Type} [L.Structure M]:
 ∀ {n:ℕ} (φ:L.BoundedFormula Empty n),
  M ⊨ forallN φ ↔ ∀ xs:Fin n→M,φ.Realize default xs
 | 0,φ=>by
  simp only [forallN,Sentence.Realize,Formula.Realize]
  exact ⟨fun h xs=>by rwa [Subsingleton.elim xs default],fun h=>h default⟩
 | n+1,φ=>by
  rw [forallN,jx]
  simp only [realize_all]
  refine ⟨fun h xs => ?_,fun h ys y=>h (snoc ys y)⟩
  simpa using h (Fin.init xs) (xs (Fin.last n))
lemma fk {L:Language.{0,0}} {M:Type} [L.Structure M]
 (dom:L.Formula (Fin 1)):
 ∀ {k:ℕ} (body:L.BoundedFormula Empty k),
  M ⊨ forallDomN dom body↔
   ∀ xs:Fin k→M,(∀ r,dom.Realize (fun _=>xs r))→body.Realize default xs
 | 0,body=>by
  simp only [forallDomN,Sentence.Realize,Formula.Realize]
  exact ⟨fun h xs _=>by rwa [Subsingleton.elim xs default],
   fun h=>h default (fun r=>elim0 r)⟩
 | k+1,body=>by
  rw [forallDomN,fk]
  simp only [realize_all,realize_imp,br]
  constructor
  · intro h xs hxs
    have h1:=h (Fin.init xs) (fun r=>hxs r.castSucc) (xs (Fin.last k))
    have h2:dom.Realize (fun _=>xs (Fin.last k)):=hxs (Fin.last k)
    exact Eq.mp (congrArg (body.Realize default) (snoc_init_self xs))
     (h1 (by simpa [snoc] using h2))
  · intro h ys hys y hy
    apply h (snoc ys y)
    intro r
    refine lastCases ?_ ?_ r
    · simpa [snoc] using hy
    · intro j
      simpa [snoc] using hys j
def du {M:Type} {m k:ℕ} (xs:Fin m→M) (us:Fin k→M) (j:Fin (m+k)):M:=
 if h:j.1 < m then xs ⟨j.1,h⟩
 else us ⟨j.1 - m,Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩
lemma dW {M:Type} {m k:ℕ} (xs:Fin m→M) (us:Fin k→M)
 (j:Fin (m+k)) (h:j.1 < m):du xs us j=xs ⟨j.1,h⟩:=dif_pos h
lemma dO {M:Type} {m k:ℕ} (xs:Fin m→M) (us:Fin k→M)
 (j:Fin (m+k)) (r:Fin k) (hr:j.1=m+r.1):du xs us j=us r:=by
 rw [du,dif_neg (by omega)];exact congrArg us (Fin.ext (show j.1 - m=r.1 by omega))
lemma eE {M:Type} {n:ℕ} (xs:Fin n→M) (y:M) (j:Fin (n+1)) (h:j.1 < n):
 (snoc xs y:Fin (n+1)→M) j=xs ⟨j.1,h⟩:=
 by simp [snoc,h,Fin.castLT]
lemma fX {M:Type} {n:ℕ} (xs:Fin n→M) (y:M) (j:Fin (n+1)) (h:j.1=n):
 (snoc xs y:Fin (n+1)→M) j=y:=by
 rw [show j=Fin.last n from Fin.ext h];simp [snoc]
lemma ii {L:Language.{0,0}} {M:Type} [L.Structure M]
 (dom:L.Formula (Fin 1)) {α:Type} {m:ℕ}:
 ∀ (k:ℕ) (body:L.BoundedFormula α (m+k)) (v:α→M) (xs:Fin m→M),
  (existsDomN dom k body).Realize v xs↔
   ∃ us:Fin k→M,(∀ r,dom.Realize (fun _=>us r))∧
    body.Realize v (du xs us)
 | 0,body,v,xs=>by
  simp only [existsDomN]
  refine ⟨fun h=>⟨elim0,fun r=>elim0 r,?_⟩,fun ⟨_,_,h⟩ => ?_⟩
  · exact Eq.mp (congrArg (body.Realize v) (funext fun j=>(dW xs _ j j.2).symm)) h
  · exact Eq.mp (congrArg (body.Realize v) (funext fun j=>dW xs _ j j.2)) h
 | k+1,body,v,xs=>by
  rw [existsDomN,ii dom k]
  simp only [realize_ex,realize_inf,br]
  have hfn : ∀ (us0:Fin k→M) (u:M),
   snoc (du xs us0) u=du xs (snoc us0 u):=by
   intro us0 u;ext j
   have hj2:j.1 < m+(k+1):=j.2
   by_cases hj:j.1 < m+k
   · rw [eE _ _ j hj]
     by_cases hm:j.1 < m
     · rw [dW _ _ _ hm,dW _ _ _ hm]
     · have hr:j.1 - m < k:=by omega
       have he1:j.1=m+(j.1 - m):=by omega
       rw [dO xs us0 _ ⟨j.1 - m,hr⟩ he1,
        dO xs (snoc us0 u) j ⟨j.1 - m,Nat.lt_succ_of_lt hr⟩ he1,
        eE us0 u _ hr]
   · have he2:j.1=m+k:=by omega
     rw [fX _ _ j he2,
      dO xs (snoc us0 u) j (Fin.last k) he2,snoc_last]
  constructor
  · rintro ⟨us0,hus0,u,hu,hbody⟩
    refine ⟨snoc us0 u,fun r=>lastCases (by simpa [snoc] using hu)
     (fun j=>by simpa [snoc] using hus0 j) r,?_⟩
    rwa [← hfn]
  · rintro ⟨us,hus,hbody⟩
    refine ⟨Fin.init us,fun r=>hus r.castSucc,us (Fin.last k),
     by simpa [snoc] using hus (Fin.last k),?_⟩
    rw [hfn,snoc_init_self];exact hbody
structure cU {L₁ L₂:Language.{0,0}} (I:RelInterpretation L₁ L₂)
 (M:Type) [L₂.Structure M] where
 D:M→Prop
 Q:M→M→Prop
 hD : ∀ x,I.domain.Realize (fun _=>x)↔D x
 hQ : ∀ x y,I.eqv.Realize (Fin.cases x (fun _=>y))↔Q x y
 nonempty : ∃ x,D x
 refl : ∀ x,D x→Q x x
 symm : ∀ x y,D x→D y→Q x y→Q y x
 trans : ∀ x y z,D x→D y→D z→Q x y→Q y z→Q x z
 relCong : ∀ {k} (R:L₁.Relations k) (x y:Fin k→M),
  (∀ r,D (x r))→(∀ r,D (y r))→(∀ r,Q (x r) (y r))→
  (I.onRel R).Realize x→(I.onRel R).Realize y
 fn : ∀ {k},L₁.Functions k→(Fin k→M)→M
 fnDom : ∀ {k} (f:L₁.Functions k) (x:Fin k→M),(∀ r,D (x r))→D (fn f x)
 fnSpec : ∀ {k} (f:L₁.Functions k) (x:Fin k→M) (y:M),
  (∀ r,D (x r))→D y→
  ((I.onFunc f).Realize (lastCases y x)↔Q (fn f x) y)
 fnCong : ∀ {k} (f:L₁.Functions k) (x y:Fin k→M),
  (∀ r,D (x r))→(∀ r,D (y r))→(∀ r,Q (x r) (y r))→
  Q (fn f x) (fn f y)
def cU.setoid {L₁ L₂:Language.{0,0}} {I:RelInterpretation L₁ L₂}
 {M:Type} [L₂.Structure M] (W:cU I M):Setoid {x:M // W.D x} where
 r a b:=W.Q a.1 b.1
 iseqv:=
  { refl:=fun a=>W.refl a.1 a.2
    symm:=fun {a b} h=>W.symm a.1 b.1 a.2 b.2 h
    trans:=fun {a b c} h1 h2=>W.trans a.1 b.1 c.1 a.2 b.2 c.2 h1 h2 }
abbrev cU.Quot {L₁ L₂:Language.{0,0}} {I:RelInterpretation L₁ L₂}
 {M:Type} [L₂.Structure M] (W:cU I M):Type:=
 Quotient W.setoid
instance cU.quotStructure {L₁ L₂:Language.{0,0}}
 {I:RelInterpretation L₁ L₂} {M:Type} [L₂.Structure M]
 (W:cU I M):L₁.Structure W.Quot where
 funMap {_} f qs:=
  let reps:=fun r=>Quotient.out (qs r)
  Quotient.mk W.setoid ⟨W.fn f (fun r=>(reps r).1),W.fnDom f _ (fun r=>(reps r).2)⟩
 RelMap {_} R qs:=
  (I.onRel R).Realize (fun r=>(Quotient.out (qs r)).1)
lemma cU.funMap_mk {L₁ L₂:Language.{0,0}} {I:RelInterpretation L₁ L₂}
 {M:Type} [L₂.Structure M] (W:cU I M) {k:ℕ}
 (f:L₁.Functions k) (xs:Fin k→{x:M // W.D x}):
 Structure.funMap f (fun r=>(Quotient.mk W.setoid (xs r):W.Quot))=
  Quotient.mk W.setoid ⟨W.fn f (fun r=>(xs r).1),W.fnDom f _ (fun r=>(xs r).2)⟩:=by
 apply Quotient.sound
 apply W.fnCong
 · intro r;exact (Quotient.out (s:=W.setoid) (Quotient.mk W.setoid (xs r))).2
 · intro r;exact (xs r).2
 · intro r;exact Quotient.exact (Quotient.out_eq (Quotient.mk W.setoid (xs r)))
lemma cU.relMap_mk {L₁ L₂:Language.{0,0}} {I:RelInterpretation L₁ L₂}
 {M:Type} [L₂.Structure M] (W:cU I M) {k:ℕ}
 (R:L₁.Relations k) (xs:Fin k→{x:M // W.D x}):
 Structure.RelMap R (fun r=>(Quotient.mk W.setoid (xs r):W.Quot))↔
  (I.onRel R).Realize (fun r=>(xs r).1):=by
 constructor
 · intro h
   refine W.relCong R _ _
    (fun r=>(Quotient.out (s:=W.setoid) (Quotient.mk W.setoid (xs r))).2)
    (fun r=>(xs r).2) ?_ h
   intro r
   exact Quotient.exact (Quotient.out_eq (Quotient.mk W.setoid (xs r)))
 · intro h
   refine W.relCong R _ _ (fun r=>(xs r).2)
    (fun r=>(Quotient.out (s:=W.setoid) (Quotient.mk W.setoid (xs r))).2) ?_ h
   intro r
   exact W.symm _ _
    (Quotient.out (s:=W.setoid) (Quotient.mk W.setoid (xs r))).2 (xs r).2
    (Quotient.exact (Quotient.out_eq (Quotient.mk W.setoid (xs r))))
lemma cU.models_conditions {L₁ L₂:Language.{0,0}} {I:RelInterpretation L₁ L₂}
 {M:Type} [L₂.Structure M] (W:cU I M):
 ∀ ψ∈I.conditions,M ⊨ ψ:=by
 intro ψ hψ
 rcases hψ with ((h0 | hrel) | hft) | hfc
 · rcases h0 with rfl | rfl | rfl | rfl
   · rw [Sentence.Realize,Formula.Realize,realize_ex]
     obtain ⟨x,hx⟩:=W.nonempty
     refine ⟨x,(br _ _ _ _).2 ?_⟩
     convert (W.hD x).2 hx using 1;ext _;exact fX _ _ _ rfl
   · rw [fk]
     intro xs hxs
     rw [br]
     have h0:W.D (xs 0):=(W.hD _).1 (hxs 0)
     have hq:=(W.hQ _ _).2 (W.refl _ h0)
     convert hq using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
   · rw [fk]
     intro xs hxs h1
     have h0:W.D (xs 0):=(W.hD _).1 (hxs 0)
     have h1d:W.D (xs 1):=(W.hD _).1 (hxs 1)
     rw [br] at h1 ⊢
     have hq:W.Q (xs 0) (xs 1):=by
      refine (W.hQ _ _).1 ?_
      convert h1 using 1
      ext i;refine Fin.cases rfl (fun _=>rfl) i
     have hqs:=(W.hQ _ _).2 (W.symm _ _ h0 h1d hq)
     convert hqs using 1
     ext i;refine Fin.cases rfl (fun _=>rfl) i
   · rw [fk]
     intro xs hxs h12 h23
     rw [br] at h12 h23 ⊢
     have q12:W.Q (xs 0) (xs 1):=by
      refine (W.hQ _ _).1 ?_;convert h12 using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
     have q23:W.Q (xs 1) (xs 2):=by
      refine (W.hQ _ _).1 ?_;convert h23 using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
     have q02:=(W.hQ _ _).2
      (W.trans _ _ _ ((W.hD _).1 (hxs 0)) ((W.hD _).1 (hxs 1)) ((W.hD _).1 (hxs 2)) q12 q23)
     convert q02 using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
 · rcases hrel with ⟨k,R,rfl⟩
   rw [fk]
   intro xs hxs hconj hrx
   rw [iD] at hconj
   rw [br] at hrx ⊢
   refine W.relCong R (fun r=>xs ⟨r.1,by omega⟩) (fun r=>xs ⟨k+r.1,by omega⟩)
    (fun r=>(W.hD _).1 (hxs _)) (fun r=>(W.hD _).1 (hxs _)) (fun r => ?_) hrx
   have hr:=(br _ _ _ _).1 (hconj r)
   refine (W.hQ _ _).1 ?_;convert hr using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
 · rcases hft with ⟨k,f,rfl⟩
   rw [fk]
   intro xs hxs
   rw [realize_ex]
   have hxd : ∀ r,W.D (xs r):=fun r=>(W.hD _).1 (hxs r)
   refine ⟨W.fn f xs,?_⟩
   simp only [realize_inf,realize_all,realize_imp]
   refine ⟨?_,?_,?_⟩
   · rw [br]
     simpa [snoc] using (W.hD _).2 (W.fnDom f xs hxd)
   · rw [br]
     have hf:=(W.fnSpec f xs (W.fn f xs) hxd (W.fnDom f xs hxd)).2
      (W.refl _ (W.fnDom f xs hxd))
     convert hf using 1
     ext i;refine lastCases (by simp [snoc]) (fun r => ?_) i
     simp only [lastCases_castSucc,Sum.elim_inr]
     exact eE xs (W.fn f xs) ⟨r.1,Nat.lt_succ_of_lt r.2⟩ r.2
   · intro y2 hy2 hfy2
     rw [br] at hy2 hfy2 ⊢
     have hy2d:W.D y2:=(W.hD _).1 (by
      convert hy2 using 1;ext _;exact (fX _ _ _ rfl).symm)
     have hf2:(I.onFunc f).Realize (lastCases y2 xs):=by
      convert hfy2 using 1;ext i
      refine lastCases ?_ (fun r => ?_) i
      · simp only [lastCases_last,Sum.elim_inr];exact (fX _ _ _ rfl).symm
      · simp only [lastCases_castSucc,Sum.elim_inr]
        exact ((eE (snoc xs (W.fn f xs)) y2 ⟨r.1,by omega⟩ (show r.1 < k+1 by omega)).trans (eE xs
          (W.fn f xs) ⟨r.1,Nat.lt_succ_of_lt r.2⟩ r.2)).symm
     have hq:=(W.hQ _ _).2 ((W.fnSpec f xs y2 hxd hy2d).1 hf2)
     convert hq using 1;ext i
     refine Fin.cases ?_ (fun _ => ?_) i
     · simp only [Fin.cases_zero,Sum.elim_inr]
       exact (eE _ _ _ (Nat.lt_succ_self k)).trans (fX _ _ _ rfl)
     · simp only [Fin.cases_succ,Sum.elim_inr];exact fX _ _ _ rfl
 · rcases hfc with ⟨k,f,rfl⟩
   rw [fk]
   intro xs hxs hpair hfx
   rw [realize_inf] at hpair
   rcases hpair with ⟨hconj,huv⟩
   rw [iD] at hconj
   rw [br] at huv hfx ⊢
   let x:Fin k→M:=fun r=>xs ⟨r.1,by omega⟩
   let y:Fin k→M:=fun r=>xs ⟨k+r.1,by omega⟩
   let u:M:=xs ⟨k+k,by omega⟩
   let v:M:=xs ⟨k+k+1,by omega⟩
   have hxd : ∀ r,W.D (x r):=fun r=>(W.hD _).1 (hxs _)
   have hyd : ∀ r,W.D (y r):=fun r=>(W.hD _).1 (hxs _)
   have hud:W.D u:=(W.hD _).1 (hxs _)
   have hvd:W.D v:=(W.hD _).1 (hxs _)
   have hxy : ∀ r,W.Q (x r) (y r):=fun r=>by
    have hr:=(br _ _ _ _).1 (hconj r)
    refine (W.hQ _ _).1 ?_;convert hr using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
   have hquv:W.Q u v:=by
    refine (W.hQ _ _).1 ?_;convert huv using 1;ext i;exact Fin.cases rfl (fun _=>rfl) i
   have hfx':(I.onFunc f).Realize (lastCases u x):=by
    convert hfx using 1;ext i;exact lastCases (by simp [u]) (fun r=>by simp [x]) i
   have hq1:W.Q (W.fn f x) u:=(W.fnSpec f x u hxd hud).1 hfx'
   have hq2:W.Q (W.fn f y) (W.fn f x):=
    W.symm _ _ (W.fnDom f x hxd) (W.fnDom f y hyd) (W.fnCong f x y hxd hyd hxy)
   have hq3:W.Q (W.fn f y) v:=
    W.trans _ _ _ (W.fnDom f y hyd) hud hvd
     (W.trans _ _ _ (W.fnDom f y hyd) (W.fnDom f x hxd) hud hq2 hq1) hquv
   have hfy':=(W.fnSpec f y v hyd hvd).2 hq3
   convert hfy' using 1;ext i;exact lastCases (by simp [v]) (fun r=>by simp [y]) i
lemma cU.realize_translateTerm {L₁ L₂:Language.{0,0}}
 {I:RelInterpretation L₁ L₂} {M:Type} [L₂.Structure M] (W:cU I M)
 {α:Type} {m:ℕ} (v:α→{x:M // W.D x}) (xs:Fin m→{x:M // W.D x})
 (out:{x:M // W.D x}):
 ∀ t:L₁.Term (α ⊕ Fin m),
  (I.translateTerm t).Realize (fun a=>(v a).1) (snoc (fun j=>(xs j).1) out.1)↔
   t.realize (Sum.elim (fun a=>(Quotient.mk W.setoid (v a):W.Quot))
    (fun j=>Quotient.mk W.setoid (xs j)))=Quotient.mk W.setoid out
 | Term.var b=>by
  rw [RelInterpretation.translateTerm,br]
  cases b with
  | inl a=>
   have h:W.Q (v a).1 out.1↔
    Quotient.mk W.setoid (v a)=Quotient.mk W.setoid out:=
    (@Quotient.eq _ W.setoid (v a) out).symm
   refine (iff_of_eq ?_).trans ((W.hQ _ _).trans h)
   congr 1;ext i;exact Fin.cases rfl (fun _=>by simp [snoc]) i
  | inr j=>
   have h:W.Q (xs j).1 out.1↔
    Quotient.mk W.setoid (xs j)=Quotient.mk W.setoid out:=
    (@Quotient.eq _ W.setoid (xs j) out).symm
   refine (iff_of_eq ?_).trans ((W.hQ _ _).trans h)
   congr 1;ext i;exact Fin.cases (by simp [snoc]) (fun _=>by simp [snoc]) i
 | @Term.func _ _ k f ts=>by
  rw [RelInterpretation.translateTerm,ii]
  simp only [realize_inf,iD,br,
   iC,Term.realize_func]
  have harg : ∀ (us:Fin k→M) (r:Fin k),
   (du (snoc (fun j=>(xs j).1) out.1) us ∘
    lastCases ⟨m+1+r.1,Nat.add_lt_add_left r.2 (m+1)⟩
     (fun j:Fin m=>⟨j.1,by omega⟩))=
   snoc (fun j=>(xs j).1) (us r):=by
   intro us r;ext j;refine lastCases ?_ ?_ j
   · simp only [Function.comp_apply,lastCases_last,snoc_last]
     exact dO _ us _ r rfl
   · intro i
     simp only [Function.comp_apply,lastCases_castSucc,snoc_castSucc]
     exact (dW _ us _ (show i.1 < m+1 by omega)).trans (eE _ _ _ i.2)
  have hout : ∀ us:Fin k→M,
   (fun a:Fin (k+1)=>Sum.elim (fun a=>(v a).1)
    (du (snoc (fun j=>(xs j).1) out.1) us)
    (lastCases (Sum.inr ⟨m,by omega⟩)
     (fun r:Fin k=>Sum.inr ⟨m+1+r.1,Nat.add_lt_add_left r.2 (m+1)⟩) a))=
   lastCases out.1 us:=by
   intro us;ext i;refine lastCases ?_ ?_ i
   · simp only [lastCases_last,Sum.elim_inr]
     exact (dW _ us _ (Nat.lt_succ_self m)).trans (fX _ _ _ rfl)
   · intro r
     simp only [lastCases_castSucc,Sum.elim_inr]
     exact dO _ us _ r rfl
  constructor
  · rintro ⟨us,hus,hargs,hfn⟩
    let usD:Fin k→{x:M // W.D x}:=fun r=>⟨us r,(W.hD _).1 (hus r)⟩
    have hts : ∀ r,(ts r).realize (Sum.elim (fun a=>(Quotient.mk W.setoid (v a):W.Quot))
     (fun j=>Quotient.mk W.setoid (xs j)))=Quotient.mk W.setoid (usD r):=fun r=>
     (W.realize_translateTerm v xs (usD r) (ts r)).1 (by rw [← harg us r];exact hargs r)
    have hq:W.Q (W.fn f us) out.1:=
     (W.fnSpec f us out.1 (fun r=>(usD r).2) out.2).1 (by rw [← hout us];exact hfn)
    rw [show (fun r=>(ts r).realize _)=(fun r=>(Quotient.mk W.setoid (usD r):W.Quot))
     from funext hts,W.funMap_mk]
    exact Quotient.sound hq
  · intro heq
    let reps:Fin k→{x:M // W.D x}:=fun r=>
     Quotient.out ((ts r).realize (Sum.elim (fun a=>(Quotient.mk W.setoid (v a):W.Quot))
      (fun j=>Quotient.mk W.setoid (xs j))))
    refine ⟨fun r=>(reps r).1,fun r=>(W.hD _).2 (reps r).2,fun r => ?_,?_⟩
    · rw [harg];exact (W.realize_translateTerm v xs (reps r) (ts r)).2 (Quotient.out_eq _).symm
    · rw [hout]
      rw [show (fun r=>(ts r).realize _)=
       (fun r=>(Quotient.mk W.setoid (reps r):W.Quot))
       from funext (fun r=>(Quotient.out_eq _).symm),W.funMap_mk] at heq
      exact (W.fnSpec f _ out.1 (fun r=>(reps r).2) out.2).2 (Quotient.exact heq)
lemma cU.realize_translateFormula {L₁ L₂:Language.{0,0}}
 {I:RelInterpretation L₁ L₂} {M:Type} [L₂.Structure M] (W:cU I M)
 {α:Type}:
 ∀ {m:ℕ} (φ:L₁.BoundedFormula α m)
  (v:α→{x:M // W.D x}) (xs:Fin m→{x:M // W.D x}),
  (I.translateFormula φ).Realize (fun a=>(v a).1) (fun j=>(xs j).1)↔
   φ.Realize (fun a=>(Quotient.mk W.setoid (v a):W.Quot))
    (fun j=>Quotient.mk W.setoid (xs j))
 | _,BoundedFormula.falsum,_,_=>Iff.rfl
 | m,BoundedFormula.equal t₁ t₂,v,xs=>by
  rw [RelInterpretation.translateFormula,ii]
  simp only [realize_inf,iC,br,
   BoundedFormula.Realize]
  have harg : ∀ (us:Fin 2→M) (b:Fin 2),
   (du (fun j=>(xs j).1) us ∘
    lastCases ⟨m+b.1,Nat.add_lt_add_left b.2 m⟩
     (fun i:Fin m=>⟨i.1,by omega⟩))=
   snoc (fun j=>(xs j).1) (us b):=by
   intro us b;ext j;refine lastCases ?_ ?_ j
   · simp only [Function.comp_apply,lastCases_last,snoc_last]
     exact dO _ us _ b rfl
   · intro i
     simp only [Function.comp_apply,lastCases_castSucc,snoc_castSucc]
     exact dW _ us _ i.2
  have heqv : ∀ us:Fin 2→M,
   (fun a:Fin 2=>Sum.elim (fun a=>(v a).1) (du (fun j=>(xs j).1) us)
    (Fin.cases (Sum.inr ⟨m,by omega⟩) (fun _=>Sum.inr ⟨m+1,by omega⟩) a))=
   Fin.cases (us 0) (fun _=>us 1):=by
   intro us;ext i;refine Fin.cases ?_ (fun _ => ?_) i
   · simp only [Fin.cases_zero,Sum.elim_inr]
     exact dO _ us _ 0 (Nat.add_zero m).symm
   · simp only [Fin.cases_succ,Sum.elim_inr]
     exact dO _ us _ 1 rfl
  constructor
  · rintro ⟨us,hus,⟨he1,he2⟩,hq⟩
    let u0:{x:M // W.D x}:=⟨us 0,(W.hD _).1 (hus 0)⟩
    let u1:{x:M // W.D x}:=⟨us 1,(W.hD _).1 (hus 1)⟩
    have ht1:=(W.realize_translateTerm v xs u0 t₁).1 (by
     convert he1 using 1;exact (harg us 0).symm)
    have ht2:=(W.realize_translateTerm v xs u1 t₂).1 (by
     convert he2 using 1;exact (harg us 1).symm)
    rw [ht1,ht2]
    exact Quotient.sound ((W.hQ _ _).1 (by rw [← heqv us];exact hq))
  · intro heq
    let r0:{x:M // W.D x}:=Quotient.out
     (t₁.realize (Sum.elim (fun a=>(Quotient.mk W.setoid (v a):W.Quot))
      (fun j=>Quotient.mk W.setoid (xs j))))
    let r1:{x:M // W.D x}:=Quotient.out
     (t₂.realize (Sum.elim (fun a=>(Quotient.mk W.setoid (v a):W.Quot))
      (fun j=>Quotient.mk W.setoid (xs j))))
    let us:Fin 2→M := ![r0.1,r1.1]
    refine ⟨us,fun i=>Fin.cases ((W.hD r0.1).2 r0.2)
     (fun j=>Fin.cases ((W.hD r1.1).2 r1.2) (fun t=>elim0 t) j) i,⟨?_,?_⟩,?_⟩
    · convert (W.realize_translateTerm v xs r0 t₁).2 (Quotient.out_eq _).symm using 1
      exact harg us 0
    · convert (W.realize_translateTerm v xs r1 t₂).2 (Quotient.out_eq _).symm using 1
      exact harg us 1
    · rw [heqv us]
      have hmk:Quotient.mk W.setoid r0=Quotient.mk W.setoid r1:=by
       rw [Quotient.out_eq,Quotient.out_eq,heq]
      exact (W.hQ _ _).2 (Quotient.exact hmk)
 | m,@BoundedFormula.rel _ _ _ k R ts,v,xs=>by
  rw [RelInterpretation.translateFormula,ii]
  simp only [realize_inf,iD,iC,br,
   BoundedFormula.Realize]
  have harg : ∀ (us:Fin k→M) (r:Fin k),
   (du (fun j=>(xs j).1) us ∘
    lastCases ⟨m+r.1,Nat.add_lt_add_left r.2 m⟩
     (fun i:Fin m=>⟨i.1,by omega⟩))=
   snoc (fun j=>(xs j).1) (us r):=by
   intro us r;ext j;refine lastCases ?_ ?_ j
   · simp only [Function.comp_apply,lastCases_last,snoc_last]
     exact dO _ us _ r rfl
   · intro i
     simp only [Function.comp_apply,lastCases_castSucc,snoc_castSucc]
     exact dW _ us _ i.2
  have hrelF : ∀ us:Fin k→M,
   (fun r:Fin k=>Sum.elim (fun a=>(v a).1) (du (fun j=>(xs j).1) us)
    (Sum.inr ⟨m+r.1,Nat.add_lt_add_left r.2 m⟩))=us:=by
   intro us;ext r;simp only [Sum.elim_inr];exact dO _ us _ r rfl
  constructor
  · rintro ⟨us,hus,hargs,hrel⟩
    let usD:Fin k→{x:M // W.D x}:=fun r=>⟨us r,(W.hD _).1 (hus r)⟩
    have hts : ∀ r,(ts r).realize _=(Quotient.mk W.setoid (usD r):W.Quot):=fun r=>
     (W.realize_translateTerm v xs (usD r) (ts r)).1 (by rw [← harg us r];exact hargs r)
    rw [show (fun r=>(ts r).realize _)=(fun r=>(Quotient.mk W.setoid (usD r):W.Quot))
     from funext hts,W.relMap_mk]
    change (I.onRel R).Realize us
    rwa [← hrelF us]
  · intro hrel
    let reps:Fin k→{x:M // W.D x}:=fun r=>Quotient.out ((ts r).realize (Sum.elim (fun
      a=>(Quotient.mk W.setoid (v a):W.Quot)) (fun j=>Quotient.mk W.setoid (xs j))))
    refine ⟨fun r=>(reps r).1,fun r=>(W.hD _).2 (reps r).2,fun r => ?_,?_⟩
    · rw [harg];exact (W.realize_translateTerm v xs (reps r) (ts r)).2 (Quotient.out_eq _).symm
    · rw [hrelF]
      rwa [show (fun r=>(ts r).realize _)=(fun r=>(Quotient.mk W.setoid (reps r):W.Quot))
       from funext (fun r=>(Quotient.out_eq _).symm),W.relMap_mk] at hrel
 | _,BoundedFormula.imp φ₁ φ₂,v,xs=>by
  simp only [RelInterpretation.translateFormula,BoundedFormula.Realize,
   W.realize_translateFormula]
 | m,BoundedFormula.all φ,v,xs=>by
  simp only [RelInterpretation.translateFormula,realize_all,
   realize_imp,br]
  constructor
  · intro h q
    refine Quotient.inductionOn q fun x => ?_
    have h1:=h x.1 (by simpa [snoc] using (W.hD x.1).2 x.2)
    have h2:=(W.realize_translateFormula φ v (snoc xs x)).1 (by
     convert h1 using 1;ext j;exact lastCases (by simp [snoc])
      (fun i=>by simp [snoc]) j)
    convert h2 using 1;ext j;exact lastCases (by simp [snoc])
     (fun i=>by simp [snoc]) j
  · intro h x hx
    have hxd:W.D x:=(W.hD x).1 (by simpa [snoc] using hx)
    have h1:=h (Quotient.mk W.setoid ⟨x,hxd⟩)
    have h2:=(W.realize_translateFormula φ v (snoc xs ⟨x,hxd⟩)).2 (by
     convert h1 using 1;ext j;exact lastCases (by simp [snoc])
      (fun i=>by simp [snoc]) j)
    convert h2 using 1;ext j;exact lastCases (by simp [snoc])
     (fun i=>by simp [snoc]) j
lemma cU.models_translateSentence {L₁ L₂:Language.{0,0}}
 {I:RelInterpretation L₁ L₂} {M:Type} [L₂.Structure M] (W:cU I M)
 (σ:L₁.Sentence):
 M ⊨ I.translateFormula σ↔W.Quot ⊨ σ:=by
 have h:=W.realize_translateFormula σ Empty.elim elim0
 simp only [Sentence.Realize,Formula.Realize]
 have e1:(fun a:Empty=>(Empty.elim a:{x:M // W.D x}).1)=default:=
  Subsingleton.elim _ _
 have e2:(fun j:Fin 0=>(elim0 j:{x:M // W.D x}).1)=default:=
  Subsingleton.elim _ _
 have e3:(fun a:Empty=>(Quotient.mk W.setoid (Empty.elim a):W.Quot))=default:=
  Subsingleton.elim _ _
 have e4:(fun j:Fin 0=>(Quotient.mk W.setoid (elim0 j):W.Quot))=default:=
  Subsingleton.elim _ _
 rwa [e1,e2,e3,e4] at h
abbrev k3 (k:ℕ) := ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→Prop
abbrev cZ (k:ℕ) := ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W
def aR (k:ℕ) (P:k3 k):Prop:=
 ∃ φ:setLang.Formula (Fin k),
  ∀ (W:Type) [setLang.Structure W] [W ⊨ zfcTheory] (v:Fin k→W),
   φ.Realize v↔P v
def ab (k:ℕ) (F:cZ k):Prop:=
 aR (k+1) (fun v=>v 0=F (tail v))
def E {W:Type} [setLang.Structure W] (x y:W):Prop:=
 Structure.RelMap (L:=setLang) SetRel.mem ![x,y]
lemma fB {W:Type} [setLang.Structure W] {α:Type} {k:ℕ}
 (t₁ t₂:setLang.Term (α ⊕ Fin k)) (v:α→W) (xs:Fin k→W):
 (memF SetRel.mem t₁ t₂).Realize v xs↔
  E (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)):=by
 simp only [memF,BoundedFormula.Realize,E]
 exact iff_of_eq (congrArg (Structure.RelMap (L:=setLang) SetRel.mem)
  (funext fun r=>Fin.cases rfl (fun s=>Fin.cases rfl (fun t=>elim0 t) s) r))
lemma qz {k:ℕ}:aR k (fun _=>True):=
 ⟨⊤,fun _ _ _ _=>by simp [Formula.Realize]⟩
lemma qA {k:ℕ}:aR k (fun _=>False):=
 ⟨⊥,fun _ _ _ _=>by simp [Formula.Realize]⟩
lemma n7 {k:ℕ} (i j:Fin k):aR k (fun v=>v i=v j):=
 ⟨Term.bdEqual (Term.var (Sum.inl i)) (Term.var (Sum.inl j)),
  fun _ _ _ _=>by simp [Formula.Realize]⟩
lemma nR {k:ℕ} (i j:Fin k):aR k (fun v=>E (v i) (v j)):=
 ⟨memF SetRel.mem (Term.var (Sum.inl i)) (Term.var (Sum.inl j)),
  fun _ _ _ v=>by rw [Formula.Realize,fB];rfl⟩
lemma aR.of_iff {k:ℕ} {P Q:k3 k} (hP:aR k P)
 (h : ∀ (W:Type) [setLang.Structure W] [W ⊨ zfcTheory] (v:Fin k→W),P v↔Q v):
 aR k Q:=by
 rcases hP with ⟨φ,hφ⟩;exact ⟨φ,fun W _ _ v=>(hφ W v).trans (h W v)⟩
lemma aR.not {k:ℕ} {P:k3 k} (hP:aR k P):aR k (fun v => ¬ P v):=by
 rcases hP with ⟨φ,hφ⟩
 exact ⟨∼φ,fun W _ _ v=>by
  rw [Formula.Realize,realize_not];exact not_congr (hφ W v)⟩
lemma aR.imp {k:ℕ} {P Q:k3 k} (hP:aR k P) (hQ:aR k Q):
 aR k (fun v=>P v→Q v):=by
 rcases hP with ⟨φ,hφ⟩;rcases hQ with ⟨ψ,hψ⟩
 exact ⟨φ ⟹ ψ,fun W _ _ v=>imp_congr (hφ W v) (hψ W v)⟩
lemma aR.and {k:ℕ} {P Q:k3 k} (hP:aR k P) (hQ:aR k Q):
 aR k (fun v=>P v∧Q v):=by
 rcases hP with ⟨φ,hφ⟩;rcases hQ with ⟨ψ,hψ⟩
 exact ⟨φ ⊓ ψ,fun W _ _ v=>by
  rw [Formula.Realize,realize_inf];exact and_congr (hφ W v) (hψ W v)⟩
lemma aR.or {k:ℕ} {P Q:k3 k} (hP:aR k P) (hQ:aR k Q):
 aR k (fun v=>P v∨Q v):=by
 rcases hP with ⟨φ,hφ⟩;rcases hQ with ⟨ψ,hψ⟩
 exact ⟨φ ⊔ ψ,fun W _ _ v=>by
  rw [Formula.Realize,realize_sup];exact or_congr (hφ W v) (hψ W v)⟩
lemma aR.iff {k:ℕ} {P Q:k3 k} (hP:aR k P) (hQ:aR k Q):
 aR k (fun v=>P v↔Q v):=by
 rcases hP with ⟨φ,hφ⟩;rcases hQ with ⟨ψ,hψ⟩
 exact ⟨φ ⇔ ψ,fun W _ _ v=>by
  rw [Formula.Realize,realize_iff];exact iff_congr (hφ W v) (hψ W v)⟩
lemma cq {k:ℕ} {P:k3 (k+1)} (hP:aR (k+1) P):
 aR k (fun v => ∀ x,P (Fin.cons x v)):=by
 rcases hP with ⟨φ,hφ⟩
 refine ⟨∀' instFormula φ (Fin.cases (Sum.inr (0:Fin 1)) (fun i=>Sum.inl i)),
  fun W _ _ v => ?_⟩
 rw [Formula.Realize,realize_all]
 refine forall_congr' fun x=>(br _ _ _ _).trans
  ((iff_of_eq (congrArg φ.Realize ?_)).trans (hφ W (Fin.cons x v)))
 ext i;exact Fin.cases (fX _ _ _ rfl) (fun _=>rfl) i
lemma cL {k:ℕ} {P:k3 (k+1)} (hP:aR (k+1) P):
 aR k (fun v => ∃ x,P (Fin.cons x v)):=
 (cq hP.not).not.of_iff fun _ _ _ _=>Classical.not_forall_not
lemma aR.reindex {k m:ℕ} (g:Fin m→Fin k) {P:k3 m} (hP:aR m P):
 aR k (fun v=>P (v ∘ g)):=by
 rcases hP with ⟨φ,hφ⟩
 exact ⟨instFormula φ (fun i=>Sum.inl (g i)),
  fun W _ _ v=>(br _ _ _ _).trans (hφ W (v ∘ g))⟩
lemma aR.wk {k:ℕ} {P:k3 k} (hP:aR k P):
 aR (k+1) (fun u=>P (tail u)):=hP.reindex Fin.succ
lemma ad {k:ℕ} (i:Fin k):ab k (fun v=>v i):=n7 0 i.succ
lemma J {k:ℕ}:ab (k+1) (fun u=>u 0):=ad 0
lemma ab.wk {k:ℕ} {F:cZ k} (hF:ab k F):
 ab (k+1) (fun u=>F (tail u)):=
 (hF.reindex (Fin.cases 0 (fun i=>i.succ.succ))).of_iff fun _ _ _ _=>Iff.rfl
lemma cW {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 aR k (fun v=>F v=G v):=
 (cL (hF.and hG)).of_iff fun _ _ _ v=>
  ⟨fun ⟨_,e1,e2⟩=>e1.symm.trans e2,fun e=>⟨F v,rfl,e⟩⟩
lemma au {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 aR k (fun v=>E (F v) (G v)):=
 (cL (hF.and (cL (hG.wk.and (nR 1 0))))).of_iff fun _ _ _ v=>
  ⟨fun ⟨_,e1,_,e2,hm⟩=>by
    change _=F v at e1;change _=G v at e2;change E _ _ at hm;rwa [← e1,← e2],
   fun hm=>⟨F v,rfl,G v,rfl,hm⟩⟩
lemma bo {k:ℕ} {F:cZ k} {R:k3 (k+1)} (hR:aR (k+1) R)
 (hspec : ∀ (W:Type) [setLang.Structure W] [W ⊨ zfcTheory] (v:Fin k→W) (y:W),
  R (Fin.cons y v)↔y=F v):
 ab k F:=
 hR.of_iff fun W _ _ u=>by simpa only [cons_self_tail] using hspec W (tail u) (u 0)
lemma kb {k:ℕ} {P:k3 k} {F G:cZ k}
 (hP:aR k P) (hF:ab k F) (hG:ab k G):
 ab k (fun v=>if P v then F v else G v):=
 ((hP.wk.and hF).or (hP.wk.not.and hG)).of_iff fun _ _ _ u=>by
  by_cases h:P (tail u) <;> simp [h]
lemma gX {W:Type} [setLang.Structure W] [hW:W ⊨ zfcTheory]
 {σ:setLang.Sentence} (hσ:σ∈zfcTheory):W ⊨ σ:=
 hW.realize_of_mem σ hσ
lemma jr {W:Type} [setLang.Structure W] {k:ℕ} (j:Fin k) (xs:Fin k→W):
 (bvar (L:=setLang) (α:=Empty) j).realize (Sum.elim default xs)=xs j:=rfl
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma bX {x y:W}
 (h : ∀ z:W,E z x↔E z y):x=y:=by
 have hax:=gX (W:=W) (Or.inl (Or.inl (Or.inl rfl)):extensionalityAx∈zfcTheory)
 simp only [extensionalityAx,Sentence.Realize,Formula.Realize,realize_all,
  realize_imp,realize_iff,realize_bdEqual,
  fB,jr] at hax
 exact hax x y fun z=>by simpa [snoc] using h z
end
lemma mN (W:Type) [setLang.Structure W] [W ⊨ zfcTheory]:
 ∃ e:W,∀ z:W,¬ E z e:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inl rfl))):emptySetAx∈zfcTheory)
 simp only [emptySetAx,Sentence.Realize,Formula.Realize,realize_ex,
  realize_all,realize_not,fB,jr] at hax
 obtain ⟨e,he⟩:=hax
 exact ⟨e,fun z=>by simpa [snoc] using he z⟩
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def ay:W:=
 choose (mN W)
lemma aJ (z:W):
 ¬ E z ay:=choose_spec (mN W) z
lemma dS {k:ℕ}:ab k (fun _=>ay):=
 bo (cq (au J J.wk).not) fun _ _ _ _ _=>
  ⟨fun h=>bX fun z=>⟨fun hz=>(h z hz).elim,fun hz=>(aJ z hz).elim⟩,
   fun hy=>hy ▸ aJ⟩
lemma m7 (x y:W):
 ∃ p:W,∀ z:W,E z p↔z=x∨z=y:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))):pairingAx∈zfcTheory)
 simp only [pairingAx,Sentence.Realize,Formula.Realize,realize_all,
  realize_ex,realize_iff,realize_sup,
  realize_bdEqual,fB,jr] at hax
 obtain ⟨p,hp⟩:=hax x y
 exact ⟨p,fun z=>by simpa [snoc] using hp z⟩
def js (x y:W):W:=
 choose (m7 x y)
lemma cv {z x y:W}:
 E z (js x y)↔z=x∨z=y:=choose_spec (m7 x y) z
def j8 (x:W):W:=
 js x x
lemma cA {z x:W}:
 E z (j8 x)↔z=x:=cv.trans (or_self_iff)
lemma pK {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>js (F v) (G v)):=
 bo (cq ((au J J.wk).iff ((cW J hF.wk.wk).or (cW J hG.wk.wk))))
  fun _ _ _ _ _=>⟨fun h=>bX fun z=>(h z).trans cv.symm,
   fun hy=>hy ▸ fun _=>cv⟩
lemma p6 {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>j8 (F v)):=
 pK hF hF
lemma mf (x:W):
 ∃ u:W,∀ z:W,E z u ↔ ∃ y:W,E y x∧E z y:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))):unionAx∈zfcTheory)
 simp only [unionAx,Sentence.Realize,Formula.Realize,realize_all,
  realize_ex,realize_iff,realize_inf,
  fB,jr] at hax
 obtain ⟨u,hu⟩:=hax x
 exact ⟨u,fun z=>by simpa [snoc] using hu z⟩
def d6 (x:W):W:=
 choose (mf x)
lemma bG {z x:W}:
 E z (d6 x) ↔ ∃ y:W,E y x∧E z y:=choose_spec (mf x) z
lemma ku {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>d6 (F v)):=
 bo (cq ((au J J.wk).iff
  (cL ((au J hF.wk.wk.wk).and (au J.wk J)))))
  fun _ _ _ _ _=>⟨fun h=>bX fun z=>(h z).trans ⟨fun ⟨w,hw,hz⟩=>bG.2 ⟨w,hw,hz⟩,fun hz=>bG.1 hz⟩,
   fun hy=>hy ▸ fun _=>bG⟩
lemma ly (x:W):
 ∃ p:W,∀ z:W,E z p ↔ ∀ u:W,E u z→E u x:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))):powersetAx∈zfcTheory)
 simp only [powersetAx,Sentence.Realize,Formula.Realize,realize_all,
  realize_ex,realize_iff,realize_imp,
  fB,jr] at hax
 obtain ⟨p,hp⟩:=hax x
 exact ⟨p,fun z=>by simpa [snoc] using hp z⟩
def bA (x:W):W:=
 choose (ly x)
lemma aZ {z x:W}:
 E z (bA x) ↔ ∀ u:W,E u z→E u x:=choose_spec (ly x) z
lemma gM {k:ℕ} {F:cZ k} (hF:ab k F):
 ab k (fun v=>bA (F v)):=
 bo (cq ((au J J.wk).iff
  (cq ((au J J.wk).imp (au J hF.wk.wk.wk)))))
  fun _ _ _ _ _=>⟨fun h=>bX fun z=>(h z).trans ⟨fun hu=>aZ.2 hu,fun hz=>aZ.1 hz⟩,
   fun hy=>hy ▸ fun _=>aZ⟩
def gJ (x y:W):W:=
 d6 (js x y)
lemma eY {z x y:W}:
 E z (gJ x y)↔E z x∨E z y:=by
 rw [gJ,bG]
 exact ⟨fun ⟨w,hw,hz⟩=>(cv.1 hw).elim (fun h=>Or.inl (h ▸ hz))
  (fun h=>Or.inr (h ▸ hz)),
  fun h=>h.elim (fun hz=>⟨x,cv.2 (Or.inl rfl),hz⟩)
   (fun hz=>⟨y,cv.2 (Or.inr rfl),hz⟩)⟩
lemma pM {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>gJ (F v) (G v)):=ku (pK hF hG)
def dJ (a x:W):W:=
 gJ x (j8 a)
lemma bc {z a x:W}:
 E z (dJ a x)↔E z x∨z=a:=eY.trans (or_congr_right cA)
lemma lP {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>dJ (F v) (G v)):=pM hG (p6 hF)
def am (x:W):W:=
 dJ x x
lemma ap {z x:W}:
 E z (am x)↔E z x∨z=x:=bc
lemma bM {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>am (F v)):=
 lP hF hF
end
lemma nJ {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A:W):
 ∃ B:W,∀ x:W,E x B↔E x A∧P params x:=by
 rcases hP with ⟨φ,hφ⟩
 have hax:=gX (W:=W) (Or.inl (Or.inr ⟨k,φ,rfl⟩):separationAx k φ∈zfcTheory)
 rw [separationAx,jx] at hax
 simp only [realize_all,realize_ex,realize_iff,
  realize_inf,br,fB,jr] at hax
 obtain ⟨B,hB⟩:=hax params A
 refine ⟨B,fun x => ?_⟩
 have hx:=hB x
 let xs:Fin (k+3)→W:=snoc (snoc (snoc params A) B) x
 have ex2:xs ⟨k+2,by omega⟩=x:=fX _ _ _ rfl
 have ex1:xs ⟨k+1,by omega⟩=B:=
  (eE _ _ _ (show k+1 < k+2 by omega)).trans (fX _ _ _ rfl)
 have ex0:xs ⟨k,by omega⟩=A:=
  (eE _ _ _ (show k < k+2 by omega)).trans
   ((eE _ _ _ (show k < k+1 by omega)).trans (fX _ _ _ rfl))
 have eenv:(fun a:Fin (k+1)=>Sum.elim (default:Empty→W) xs
  (Fin.cases (Sum.inr ⟨k+2,by omega⟩) (fun r:Fin k=>Sum.inr ⟨r.1,by omega⟩) a))=
  Fin.cons x params:=by
  ext a;refine Fin.cases ex2 (fun r => ?_) a
  simp only [Fin.cases_succ,Sum.elim_inr,Fin.cons_succ]
  exact (eE _ _ _ (show r.1 < k+2 by omega)).trans
   ((eE _ _ _ (show r.1 < k+1 by omega)).trans (eE _ _ _ r.2))
 change E (xs ⟨k+2,_⟩) (xs ⟨k+1,_⟩)↔E (xs ⟨k+2,_⟩) (xs ⟨k,_⟩)∧_ at hx
 rw [ex2,ex1,ex0,eenv,hφ W (Fin.cons x params)] at hx
 exact hx
def eV {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A:W):W:=
 choose (nJ hP params A)
lemma af {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A x:W):
 E x (eV hP params A)↔E x A∧P params x:=
 choose_spec (nJ hP params A) x
lemma pR {k:ℕ} {A:cZ k}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hA:ab k A)
 (hP:aR (k+1) (fun u=>P (tail u) (u 0))):
 ab k (fun v=>eV hP v (A v)):=by
 have hPlift:aR (k+2) (fun w=>P (tail (tail w)) (w 0)):=
  hP.reindex (Fin.cases 0 (fun i=>i.succ.succ))
 exact bo (cq ((au J J.wk).iff ((au J hA.wk.wk).and hPlift)))
  fun _ _ _ v y=>⟨fun h=>bX fun x=>(h x).trans (af hP v (A v) x).symm,
   fun hy=>hy ▸ fun x=>af hP v (A v) x⟩
lemma gN {k:ℕ}
 {R : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→Prop}
 (hR:aR (k+2) (fun u=>R (tail (tail u)) (u 0) (u 1)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W)
 (huniq : ∀ x y₁ y₂:W,R params x y₁→R params x y₂→y₁=y₂) (A:W):
 ∃ B:W,∀ y:W,E y B ↔ ∃ x:W,E x A∧R params x y:=by
 rcases hR with ⟨φ,hφ⟩
 have hax:=gX (W:=W) (Or.inr ⟨k,φ,rfl⟩:replacementAx k φ∈zfcTheory)
 rw [replacementAx,jx] at hax
 simp only [realize_imp,realize_all,realize_ex,
  realize_iff,realize_inf,realize_bdEqual,
  br,fB,jr] at hax
 have hphi : ∀ x y:W,φ.Realize (Fin.cons x (Fin.cons y params))↔R params x y:=
  fun x y=>by simpa [Fin.tail_cons] using hφ W (Fin.cons x (Fin.cons y params))
 obtain ⟨B,hB⟩:=hax params (fun x y₁ y₂ h1 h2=>by
  let xs:Fin (k+3)→W:=snoc (snoc (snoc params x) y₁) y₂
  have ex:xs ⟨k,by omega⟩=x:=
   (eE _ _ _ (show k < k+2 by omega)).trans
    ((eE _ _ _ (show k < k+1 by omega)).trans (fX _ _ _ rfl))
  have ey1:xs ⟨k+1,by omega⟩=y₁:=
   (eE _ _ _ (show k+1 < k+2 by omega)).trans (fX _ _ _ rfl)
  have ey2:xs ⟨k+2,by omega⟩=y₂:=fX _ _ _ rfl
  have er : ∀ r:Fin k,xs ⟨r.1,by omega⟩=params r:=fun r=>
   (eE _ _ _ (show r.1 < k+2 by omega)).trans
    ((eE _ _ _ (show r.1 < k+1 by omega)).trans (eE _ _ _ r.2))
  have h1':φ.Realize (Fin.cons x (Fin.cons y₁ params)):=by
   convert h1 using 1;ext a
   exact Fin.cases ex.symm (fun b=>Fin.cases ey1.symm (fun r=>(er r).symm) b) a
  have h2':φ.Realize (Fin.cons x (Fin.cons y₂ params)):=by
   convert h2 using 1;ext a
   exact Fin.cases ex.symm (fun b=>Fin.cases ey2.symm (fun r=>(er r).symm) b) a
  change xs ⟨k+1,_⟩=xs ⟨k+2,_⟩
  rw [ey1,ey2]
  exact huniq x y₁ y₂ ((hphi x y₁).1 h1') ((hphi x y₂).1 h2')) A
 refine ⟨B,fun y => ?_⟩
 have hy:=hB y
 let xs:Fin (k+3)→W:=snoc (snoc (snoc params A) B) y
 have ey:xs ⟨k+2,by omega⟩=y:=fX _ _ _ rfl
 have eB:xs ⟨k+1,by omega⟩=B:=
  (eE _ _ _ (show k+1 < k+2 by omega)).trans (fX _ _ _ rfl)
 change E (xs ⟨k+2,_⟩) (xs ⟨k+1,_⟩) ↔ ∃ x,_ at hy
 rw [ey,eB] at hy
 refine hy.trans (exists_congr fun x => ?_)
 let ws:Fin (k+4)→W:=snoc xs x
 have ewx:ws ⟨k+3,by omega⟩=x:=fX _ _ _ rfl
 have ewy:ws ⟨k+2,by omega⟩=y:=(eE _ _ _ (show k+2 < k+3 by omega)).trans ey
 have ewA:ws ⟨k,by omega⟩=A:=
  (eE _ _ _ (show k < k+3 by omega)).trans
   ((eE _ _ _ (show k < k+2 by omega)).trans
    ((eE _ _ _ (show k < k+1 by omega)).trans (fX _ _ _ rfl)))
 refine and_congr (by change E (ws ⟨k+3,_⟩) (ws ⟨k,_⟩)↔E x A;rw [ewx,ewA]) ?_
 refine (iff_of_eq (congrArg φ.Realize ?_)).trans (hphi x y)
 ext a;refine Fin.cases ewx (fun b=>Fin.cases ewy (fun r => ?_) b) a
 simp only [Fin.cases_succ,Sum.elim_inr,Fin.cons_succ]
 exact (eE _ _ _ (show r.1 < k+3 by omega)).trans
  ((eE _ _ _ (show r.1 < k+2 by omega)).trans
   ((eE _ _ _ (show r.1 < k+1 by omega)).trans (eE _ _ _ r.2)))
def gR {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A:W):W:=
 choose (gN (R:=fun p x y=>y=F p x) (hF.reindex (Fin.cases 1 (Fin.cases 0 (fun r=>r.succ.succ))))
   params
  (fun _ _ _ h1 h2=>h1.trans h2.symm) A)
lemma bd {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A y:W):
 E y (gR hF params A) ↔ ∃ x:W,E x A∧y=F params x:=
 choose_spec (gN (R:=fun p x y=>y=F p x) (hF.reindex (Fin.cases 1 (Fin.cases 0 (fun
   r=>r.succ.succ)))) params
  (fun _ _ _ h1 h2=>h1.trans h2.symm) A) y
lemma qE {k:ℕ} {A:cZ k}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hA:ab k A)
 (hF:ab (k+1) (fun u=>F (tail u) (u 0))):
 ab k (fun v=>gR hF v (A v)):=by
 have hFlift:ab (k+3)
  (fun w=>F (tail (tail (tail w))) (w 0)):=
  (hF.reindex (Fin.cases 0 (Fin.cases 1 (fun r=>r.succ.succ.succ.succ)))).of_iff fun _ _ _
    _=>Iff.rfl
 exact bo (cq ((au J J.wk).iff
  (cL ((au J hA.wk.wk.wk).and (cW J.wk hFlift)))))
  fun _ _ _ v B=>⟨fun h=>bX fun y=>(h y).trans (bd hF v (A v) y).symm,
   fun hB=>hB ▸ fun y=>bd hF v (A v) y⟩
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def dT (A B:W):W:=
 eV (k:=1) (P:=fun p x => ¬ E x (p 0)) (au J (ad 0).wk).not (fun _=>B) A
lemma bi {x A B:W}:
 E x (dT A B)↔E x A ∧ ¬ E x B:=af _ _ A x
lemma n8 {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>dT (F v) (G v)):=
 bo (cq ((au J J.wk).iff
  ((au J hF.wk.wk).and (au J hG.wk.wk).not)))
  fun _ _ _ _ _=>⟨fun h=>bX fun x=>(h x).trans bi.symm,
   fun hy=>hy ▸ fun _=>bi⟩
def ql (F:W):W:=
 eV (k:=1) (P:=fun p x => ∀ y,E y (p 0)→E x y)
  (cq ((au J (ad 0).wk.wk).imp (au J.wk J))) (fun _=>F) (d6 F)
lemma qw {x F:W}
 (hne : ∃ a,E a F):E x (ql F) ↔ ∀ y,E y F→E x y:=by
 refine (af _ (fun _=>F) (d6 F) x).trans ?_
 exact ⟨fun ⟨_,h⟩=>h,fun h=>by obtain ⟨a,ha⟩:=hne;exact ⟨bG.2 ⟨a,ha,h a ha⟩,h⟩⟩
lemma eZ (x:W)
 (hne : ∃ y:W,E y x) : ∃ y:W,E y x ∧ ∀ z:W,E z x → ¬ E z y:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))):
   foundationAx∈zfcTheory)
 simp only [foundationAx,Sentence.Realize,Formula.Realize,realize_all,
  realize_imp,realize_ex,realize_inf,
  realize_not,fB,jr] at hax
 obtain ⟨y,hy,hmin⟩:=hax x (let ⟨w,hw⟩:=hne;⟨w,by simpa [snoc] using hw⟩)
 exact ⟨y,by simpa [snoc] using hy,
  fun z hzx hzy=>hmin ⟨z,by simpa [snoc] using hzx,by simpa [snoc] using hzy⟩⟩
lemma b7 (x:W) : ¬ E x x:=by
 intro h
 obtain ⟨y,hy,hmin⟩:=eZ (j8 x) ⟨x,cA.2 rfl⟩
 rw [cA.1 hy] at hmin;exact hmin x (cA.2 rfl) h
lemma ij {x y:W}
 (hxy:E x y) : ¬ E y x:=by
 intro hyx
 obtain ⟨z,hz,hmin⟩:=eZ (js x y) ⟨x,cv.2 (Or.inl rfl)⟩
 rcases cv.1 hz with rfl | rfl
 · exact hmin y (cv.2 (Or.inr rfl)) hyx
 · exact hmin x (cv.2 (Or.inl rfl)) hxy
def aP (x y:W):W:=
 js (j8 x) (js x y)
lemma aD {a b c d:W}
 (h:aP a b=aP c d):a=c∧b=d:=by
 have h1:E (j8 a) (aP c d):=h ▸ cv.2 (Or.inl rfl)
 have ha:a=c:=by
  rcases cv.1 h1 with hs | hp
  · exact cA.1 (hs ▸ cA.2 rfl)
  · exact (cA.1 (hp ▸ cv.2 (Or.inl rfl))).symm
 subst ha
 refine ⟨rfl,?_⟩
 have h2:E (js a b) (aP a d):=h ▸ cv.2 (Or.inr rfl)
 rcases cv.1 h2 with hs | hp
 · have hb:a=b:=(cA.1 (hs ▸ cv.2 (Or.inr rfl))).symm
   subst hb
   have h3:E (js a d) (aP a a):=h.symm ▸ cv.2 (Or.inr rfl)
   rcases cv.1 h3 with hs' | hp'
   · exact (cA.1 (hs' ▸ cv.2 (Or.inr rfl))).symm
   · have hd:E d (js a a):=hp' ▸ cv.2 (Or.inr rfl)
     exact (cA.1 hd).symm
 · rcases cv.1 (hp ▸ cv.2 (Or.inr rfl)) with rfl | hbd
   · have hd:E d (js b b):=hp.symm ▸ cv.2 (Or.inr rfl)
     exact (cA.1 hd).symm
   · exact hbd
lemma b5 {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>aP (F v) (G v)):=pK (p6 hF) (pK hF hG)
lemma nS {a b A B:W}
 (ha:E a A) (hb:E b B):E (aP a b) (bA (bA (gJ A B))):=by
 rw [aZ];intro s hs;rw [aZ];intro z hz
 rcases cv.1 hs with rfl | rfl
 · rw [cA.1 hz];exact eY.2 (Or.inl ha)
 · rcases cv.1 hz with rfl | rfl
   · exact eY.2 (Or.inl ha)
   · exact eY.2 (Or.inr hb)
def jb (p:W):W:=
 if h : ∃ a b:W,p=aP a b then choose h else ay
def jI (p:W):W:=
 if h : ∃ a b:W,p=aP a b then choose (choose_spec h) else ay
lemma gY (a b:W):
 jb (aP a b)=a:=by
 have h : ∃ x y:W,aP a b=aP x y:=⟨a,b,rfl⟩
 rw [jb,dif_pos h];exact (aD (choose_spec (choose_spec h))).1.symm
lemma fR (a b:W):
 jI (aP a b)=b:=by
 have h : ∃ x y:W,aP a b=aP x y:=⟨a,b,rfl⟩
 rw [jI,dif_pos h];exact (aD (choose_spec (choose_spec h))).2.symm
lemma mS {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>jb (F v)):=
 bo
  ((cL (cW hF.wk.wk (b5 J.wk J))).or
   ((cL (cL (cW hF.wk.wk.wk (b5 J.wk J)))).not.and (cW J dS)))
  fun _ _ _ v y=>by
   by_cases h : ∃ a b,F v=aP a b
   · rcases h with ⟨a,b,hab⟩
     have hfv:jb (F v)=a:=by rw [hab,gY]
     rw [hfv]
     exact ⟨fun hor=>hor.elim (fun ⟨_,e⟩=>(aD (hab.symm.trans e)).1.symm)
      (fun ⟨hn,_⟩=>(hn ⟨a,b,hab⟩).elim),fun hy=>Or.inl ⟨b,hy ▸ hab⟩⟩
   · exact ⟨fun hor=>hor.elim (fun ⟨b,hb⟩=>(h ⟨y,b,hb⟩).elim)
      (fun ⟨_,hy⟩=>by rwa [jb,dif_neg h]),
      fun hy=>Or.inr ⟨h,by rwa [jb,dif_neg h] at hy⟩⟩
lemma mT {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>jI (F v)):=
 bo
  ((cL (cW hF.wk.wk (b5 J J.wk))).or
   ((cL (cL (cW hF.wk.wk.wk (b5 J.wk J)))).not.and (cW J dS)))
  fun _ _ _ v y=>by
   by_cases h : ∃ a b,F v=aP a b
   · rcases h with ⟨a,b,hab⟩
     have hfv:jI (F v)=b:=by rw [hab,fR]
     rw [hfv]
     exact ⟨fun hor=>hor.elim (fun ⟨_,e⟩=>(aD (hab.symm.trans e)).2.symm)
      (fun ⟨hn,_⟩=>(hn ⟨a,b,hab⟩).elim),fun hy=>Or.inl ⟨a,hy ▸ hab⟩⟩
   · exact ⟨fun hor=>hor.elim (fun ⟨a,ha⟩=>(h ⟨a,y,ha⟩).elim)
      (fun ⟨_,hy⟩=>by rwa [jI,dif_neg h]),
      fun hy=>Or.inr ⟨h,by rwa [jI,dif_neg h] at hy⟩⟩
lemma nT:
 aR 3 (fun u => ∃ a b,E a (tail u 0)∧E b (tail u 1)∧u 0=aP a b):=
 cL (cL ((au J.wk (ad 0).wk.wk.wk).and
  ((au J (ad 1).wk.wk.wk).and (cW J.wk.wk (b5 J.wk J)))))
def iR (A B:W):W:=
 eV (k:=2) (P:=fun p z => ∃ a b,E a (p 0)∧E b (p 1)∧z=aP a b)
  nT ![A,B] (bA (bA (gJ A B)))
lemma dc {p A B:W}:
 E p (iR A B) ↔ ∃ a b:W,E a A∧E b B∧p=aP a b:=by
 rw [iR,af]
 exact ⟨fun ⟨_,h⟩=>h,fun ⟨a,b,ha,hb,hp⟩=>⟨hp ▸ nS ha hb,a,b,ha,hb,hp⟩⟩
lemma p7 {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>iR (F v) (G v)):=
 bo (cq ((au J J.wk).iff
  (cL (cL ((au J.wk hF.wk.wk.wk.wk).and
   ((au J hG.wk.wk.wk.wk).and (cW J.wk.wk (b5 J.wk J))))))))
  fun _ _ _ _ _=>⟨fun h=>bX fun p=>(h p).trans ⟨fun ⟨a,b,ha,hb,hp⟩=>dc.2 ⟨a,b,ha,hb,hp⟩,fun
    hp=>dc.1 hp⟩,
   fun hy=>hy ▸ fun _=>dc⟩
def iS (f:W):Prop:=
 (∀ p,E p f → ∃ a b,p=aP a b)∧
 (∀ a b₁ b₂,E (aP a b₁) f→E (aP a b₂) f→b₁=b₂)
def eF (f A:W):Prop:=
 iS f ∧ ∀ a,E a A ↔ ∃ b,E (aP a b) f
def bs (f A B:W):Prop:=
 eF f A ∧ ∀ a b,E (aP a b) f→E b B
def aC (f a:W):W:=
 if h : ∃! b:W,E (aP a b) f then choose h else ay
lemma fx {f a b:W}
 (hf:iS f) (h:E (aP a b) f):aC f a=b:=by
 have hu : ∃! y:W,E (aP a y) f:=⟨b,h,fun y hy=>hf.2 a y b hy h⟩
 rw [aC,dif_pos hu];exact hf.2 a _ b (choose_spec hu).1 h
lemma db {f A a:W}
 (hf:eF f A) (ha:E a A):E (aP a (aC f a)) f:=by
 obtain ⟨b,hb⟩:=(hf.2 a).1 ha;rwa [fx hf.1 hb]
lemma bV {f A B a:W}
 (hf:bs f A B) (ha:E a A):E (aC f a) B:=
 hf.2 a _ (db hf.1 ha)
lemma mH {f g A:W}
 (hf:eF f A) (hg:eF g A) (h : ∀ a,E a A→aC f a=aC g a):f=g:=by
 apply bX;intro p;constructor <;> intro hp
 · obtain ⟨a,b,rfl⟩:=hf.1.1 p hp
   have ha:E a A:=(hf.2 a).2 ⟨b,hp⟩
   rw [(fx hf.1 hp).symm.trans (h a ha)];exact db hg ha
 · obtain ⟨a,b,rfl⟩:=hg.1.1 p hp
   have ha:E a A:=(hg.2 a).2 ⟨b,hp⟩
   rw [(fx hg.1 hp).symm.trans (h a ha).symm];exact db hf ha
lemma o7 {k:ℕ} {F:cZ k} (hF:ab k F):
 aR k (fun v=>iS (F v)):=
 (cq ((au J hF.wk).imp (cL (cL (cW J.wk.wk (b5 J.wk J)))))).and
  (cq (cq (cq ((au (b5 J.wk.wk J.wk) hF.wk.wk.wk).imp
   ((au (b5 J.wk.wk J) hF.wk.wk.wk).imp (cW J.wk J))))))
lemma o8 {k:ℕ} {F A:cZ k} (hF:ab k F) (hA:ab k A):
 aR k (fun v=>eF (F v) (A v)):=
 (o7 hF).and
  (cq ((au J hA.wk).iff (cL (au (b5 J.wk J) hF.wk.wk))))
lemma gu {k:ℕ} {F A B:cZ k}
 (hF:ab k F) (hA:ab k A) (hB:ab k B):
 aR k (fun v=>bs (F v) (A v) (B v)):=
 (o8 hF hA).and
  (cq (cq ((au (b5 J.wk J) hF.wk.wk).imp (au J hB.wk.wk))))
lemma cD {k:ℕ} {F A:cZ k} (hF:ab k F) (hA:ab k A):
 ab k (fun v=>aC (F v) (A v)):=by
 have hu : ∀ {m:ℕ} {Fm Am Ym:cZ m},ab m Fm→ab m Am→ab m Ym→
  aR m (fun v=>E (aP (Am v) (Ym v)) (Fm v)∧
   ∀ z,E (aP (Am v) z) (Fm v)→z=Ym v):=fun hf ha hy=>
  (au (b5 ha hy) hf).and (cq ((au (b5 ha.wk J) hf.wk).imp (cW J hy.wk)))
 exact bo
  ((hu hF.wk hA.wk J).or ((cL (hu hF.wk.wk hA.wk.wk J)).not.and (cW J dS)))
  fun _ _ _ v y=>by
   by_cases h : ∃! b,E (aP (A v) b) (F v)
   · have hch:=choose_spec h
     rw [aC,dif_pos h]
     exact ⟨fun hor=>hor.elim (fun hy=>hch.2 y hy.1) (fun ⟨hn,_⟩=>(hn h).elim),
      fun hy=>Or.inl (hy ▸ hch)⟩
   · rw [aC,dif_neg h]
     exact ⟨fun hor=>hor.elim (fun hy=>(h ⟨y,hy⟩).elim) (fun ⟨_,hy⟩=>hy),
      fun hy=>Or.inr ⟨h,hy⟩⟩
end
def gK {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A:W):W:=
 gR (F:=fun p x=>aP x (F p x)) (b5 J hF) params A
lemma gr {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A p:W):
 E p (gK hF params A) ↔ ∃ x,E x A∧p=aP x (F params x):=
 bd (b5 J hF) params A p
lemma dy {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A:W):
 eF (gK hF params A) A:=by
 refine ⟨⟨fun p hp => ?_,fun a b₁ b₂ h1 h2 => ?_⟩,fun a => ?_⟩
 · obtain ⟨x,_,rfl⟩:=(gr hF params A p).1 hp;exact ⟨x,_,rfl⟩
 · obtain ⟨_,_,e₁⟩:=(gr hF params A _).1 h1
   obtain ⟨_,_,e₂⟩:=(gr hF params A _).1 h2
   rcases aD e₁ with ⟨rfl,rfl⟩;rcases aD e₂ with ⟨rfl,rfl⟩;rfl
 · refine ⟨fun ha=>⟨F params a,(gr hF params A _).2 ⟨a,ha,rfl⟩⟩,fun ⟨_,hb⟩ => ?_⟩
   obtain ⟨x,hx,e⟩:=(gr hF params A _).1 hb;rwa [(aD e).1]
lemma bw {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) {A x:W}
 (hx:E x A):aC (gK hF params A) x=F params x:=
 fx (dy hF params A).1 ((gr hF params A _).2 ⟨x,hx,rfl⟩)
lemma qm {k:ℕ} {A:cZ k}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hA:ab k A)
 (hF:ab (k+1) (fun u=>F (tail u) (u 0))):
 ab k (fun v=>gK hF v (A v)):=qE hA (b5 J hF)
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def ax (A B:W):W:=
 eV (k:=2) (P:=fun p f=>bs f (p 0) (p 1))
  (gu J (ad 0).wk (ad 1).wk) ![A,B] (bA (iR A B))
lemma bD {f A B:W}:
 E f (ax A B)↔bs f A B:=by
 rw [ax,af]
 refine ⟨fun ⟨_,hf⟩=>hf,fun hf=>⟨?_,hf⟩⟩
 rw [aZ];intro p hp
 obtain ⟨a,b,rfl⟩:=hf.1.1.1 p hp
 exact dc.2 ⟨a,b,(hf.1.2 a).2 ⟨b,hp⟩,hf.2 a b hp,rfl⟩
lemma gd {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>ax (A v) (B v)):=
 bo (cq ((au J J.wk).iff (gu J hA.wk.wk hB.wk.wk)))
  fun _ _ _ _ _=>⟨fun h=>bX fun f=>(h f).trans bD.symm,
   fun hy=>hy ▸ fun _=>bD⟩
lemma lk (A:W):
 ∃ c:W,iS c∧
  ∀ s:W,E s (bA A)→(∃ x,E x s)→E (aC c s) s:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))):
   choiceAx∈zfcTheory)
 simp only [choiceAx,Sentence.Realize,Formula.Realize,realize_all,
  realize_imp,realize_inf,realize_ex,
  realize_bdEqual,fB,jr] at hax
 let neSub:=eV (k:=0) (P:=fun _ s => ∃ x,E x s)
  (cL (au J J.wk)) default (bA A)
 let fam:=gR (k:=0) (F:=fun _ s=>iR (j8 s) s)
  (p7 (p6 J) J) default neSub
 have hne : ∀ u,E u fam → ∃ y,E y u:=by
  intro u hu
  obtain ⟨s,hs,rfl⟩:=(bd _ default neSub u).1 hu
  obtain ⟨_,x,hx⟩:=(af _ default (bA A) s).1 hs
  exact ⟨aP s x,dc.2 ⟨s,x,cA.2 rfl,hx,rfl⟩⟩
 have hdisj : ∀ u₁ u₂,E u₁ fam→E u₂ fam→(∃ y,E y u₁∧E y u₂)→u₁=u₂:=by
  intro u₁ u₂ h1 h2 ⟨y,hy1,hy2⟩
  obtain ⟨s₁,_,rfl⟩:=(bd _ default neSub u₁).1 h1
  obtain ⟨s₂,_,rfl⟩:=(bd _ default neSub u₂).1 h2
  obtain ⟨a₁,_,ha₁,_,e₁⟩:=dc.1 hy1
  obtain ⟨a₂,_,ha₂,_,e₂⟩:=dc.1 hy2
  rw [cA.1 ha₁] at e₁;rw [cA.1 ha₂] at e₂
  rw [(aD (e₁.symm.trans e₂)).1]
 obtain ⟨C,hC⟩:=hax fam
  ⟨fun u hu=>let ⟨y,hy⟩:=hne u (by simpa [snoc] using hu)
   ⟨y,by simpa [snoc] using hy⟩,
   fun u₁ u₂ h1 h2 ⟨y,hy1,hy2⟩=>by
    simpa [snoc] using hdisj u₁ u₂ (by simpa [snoc] using h1)
     (by simpa [snoc] using h2)
     ⟨y,by simpa [snoc] using hy1,by simpa [snoc] using hy2⟩⟩
 let c:=eV (k:=1) (P:=fun p z=>E z (p 0))
  (au J (ad 0).wk) (fun _=>C) (d6 fam)
 have inU : ∀ s b,E (aP s b) c→
  E s neSub∧E (aP s b) (iR (j8 s) s)∧E (aP s b) C:=by
  intro s b hb
  obtain ⟨hb1,hbC⟩:=(af _ _ _ _).1 hb
  obtain ⟨u,hu,hbu⟩:=bG.1 hb1
  obtain ⟨s',hs',rfl⟩:=(bd _ default neSub u).1 hu
  obtain ⟨a',b',ha',hb',ep⟩:=dc.1 hbu
  rw [cA.1 ha'] at ep
  rcases aD ep with ⟨rfl,rfl⟩
  exact ⟨hs',dc.2 ⟨s,b,cA.2 rfl,hb',rfl⟩,hbC⟩
 have hcfg:iS c:=by
  refine ⟨fun p hp => ?_,fun s b₁ b₂ h1 h2 => ?_⟩
  · obtain ⟨hp1,_⟩:=(af _ _ _ p).1 hp
    obtain ⟨u,hu,hpu⟩:=bG.1 hp1
    obtain ⟨_,_,rfl⟩:=(bd _ default neSub u).1 hu
    obtain ⟨a,b,_,_,rfl⟩:=dc.1 hpu;exact ⟨a,b,rfl⟩
  · obtain ⟨hs,hu1,hc1⟩:=inU s b₁ h1
    obtain ⟨_,hu2,hc2⟩:=inU s b₂ h2
    have hu:E (iR (j8 s) s) fam:=(bd _ default neSub _).2 ⟨s,hs,rfl⟩
    obtain ⟨y,_,huniq⟩:=hC (iR (j8 s) s) (by simpa [snoc] using hu)
    have e1:aP s b₁=y:=by
     simpa [snoc] using huniq (aP s b₁)
      ⟨by simpa [snoc] using hu1,by simpa [snoc] using hc1⟩
    have e2:aP s b₂=y:=by
     simpa [snoc] using huniq (aP s b₂)
      ⟨by simpa [snoc] using hu2,by simpa [snoc] using hc2⟩
    exact (aD (e1.trans e2.symm)).2
 refine ⟨c,hcfg,fun s hs hxs => ?_⟩
 have hu:E (iR (j8 s) s) fam:=
  (bd _ default neSub _).2 ⟨s,(af _ default _ s).2 ⟨hs,hxs⟩,rfl⟩
 obtain ⟨y,⟨hyu,hyC⟩,_⟩:=hC (iR (j8 s) s) (by simpa [snoc] using hu)
 have hyu':E y (iR (j8 s) s):=by simpa [snoc] using hyu
 have hyC':E y C:=by simpa [snoc] using hyC
 obtain ⟨a,b,ha,hb,rfl⟩:=dc.1 hyu'
 cases cA.1 ha
 have hmem:E (aP s b) c:=(af _ _ _ _).2
  ⟨bG.2 ⟨iR (j8 s) s,hu,hyu'⟩,hyC'⟩
 rwa [fx hcfg hmem]
def bN (z:W):Prop:=
 ∀ F:W,((∀ s,E s F → ∀ u,E u s→E u z)∧(∃ s,E s F))→
  ∃ m,E m F ∧ ∀ s,E s F→(∀ u,E u s→E u m)→s=m
lemma kc {k:ℕ} {Z:cZ k} (hZ:ab k Z):
 aR k (fun v=>bN (Z v)):=
 cq (((cq ((au J J.wk).imp
  (cq ((au J J.wk).imp (au J hZ.wk.wk.wk))))).and
  (cL (au J J.wk))).imp
  (cL ((au J J.wk).and (cq ((au J J.wk.wk).imp
   ((cq ((au J J.wk).imp (au J J.wk.wk))).imp
    (cW J J.wk)))))))
lemma fS:
 bN (ay:W):=by
 intro F ⟨hsub,s,hs⟩
 have hse : ∀ t,E t F→t=ay:=fun t ht=>
  bX fun u=>⟨fun hu=>hsub t ht u hu,fun hu=>(aJ u hu).elim⟩
 exact ⟨s,hs,fun t ht _=>(hse t ht).trans (hse s hs).symm⟩
lemma gf {z a:W}
 (hz:bN z):bN (dJ a z):=by
 intro F ⟨hsub,s0,hs0⟩
 by_cases hcase : ∃ s,E s F ∧ ¬ E a s
 · let F0:=eV (k:=1) (P:=fun p s => ¬ E (p 0) s)
    (au (ad 0).wk J).not (fun _=>a) F
   obtain ⟨s1,hs1,hna1⟩:=hcase
   obtain ⟨m,hm,hmin⟩:=hz F0 ⟨fun s hs u hu=>by
    obtain ⟨hsF,hna⟩:=(af _ _ F s).1 hs
    exact (bc.1 (hsub s hsF u hu)).resolve_right fun e=>hna (e ▸ hu),
    s1,(af _ _ F s1).2 ⟨hs1,hna1⟩⟩
   obtain ⟨hmF,hnam⟩:=(af _ _ F m).1 hm
   exact ⟨m,hmF,fun s hsF hsm=>
    hmin s ((af _ _ F s).2 ⟨hsF,fun has=>hnam (hsm a has)⟩) hsm⟩
 · have hcase2 : ∀ s,E s F→E a s:=fun s hs=>Classical.not_not.1 fun hn=>hcase ⟨s,hs,hn⟩
   let F1:=gR (k:=1) (F:=fun p s=>dT s (j8 (p 0)))
    (n8 J (p6 (ad 0).wk)) (fun _=>a) F
   obtain ⟨m1,hm1,hmin⟩:=hz F1 ⟨fun t ht u hu=>by
    obtain ⟨s,hsF,rfl⟩:=(bd _ _ F t).1 ht
    obtain ⟨hus,hne⟩:=bi.1 hu
    exact (bc.1 (hsub s hsF u hus)).resolve_right fun e=>hne (cA.2 e),
    dT s0 (j8 a),(bd _ _ F _).2 ⟨s0,hs0,rfl⟩⟩
   obtain ⟨m,hmF,rfl⟩:=(bd _ _ F m1).1 hm1
   refine ⟨m,hmF,fun s hsF hsm => ?_⟩
   have eqd:=hmin (dT s (j8 a)) ((bd _ _ F _).2 ⟨s,hsF,rfl⟩) fun u hu=>
    bi.2 ⟨hsm u (bi.1 hu).1,(bi.1 hu).2⟩
   apply bX;intro u
   by_cases hua:u=a
   · subst hua;exact ⟨fun _=>hcase2 m hmF,fun _=>hcase2 s hsF⟩
   · exact ⟨fun hu=>(bi.1 (eqd ▸ bi.2 ⟨hu,fun h=>hua (cA.1 h)⟩)).1,
      fun hu=>(bi.1 (eqd.symm ▸ bi.2 ⟨hu,fun h=>hua (cA.1 h)⟩)).1⟩
end
lemma ll {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] {x z:W}
 (hz:bN z) (hsub : ∀ u,E u x→E u z):bN x:=
 fun F ⟨hF,hne⟩=>hz F ⟨fun s hs u hu=>hsub u (hF s hs u hu),hne⟩
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma jJ {x y:W}
 (hx:bN x) (hy:bN y):bN (gJ x y):=by
 by_contra hnot
 let bad:=eV (k:=1) (P:=fun p u => ¬ bN (gJ (p 0) u))
  (kc (pM (ad 0).wk J)).not (fun _=>x) (bA y)
 obtain ⟨m,hm,hmin⟩:=hy bad ⟨fun s hs=>aZ.1 ((af _ _ _ s).1 hs).1,
  y,(af _ _ _ y).2 ⟨aZ.2 fun _ h=>h,hnot⟩⟩
 obtain ⟨hmy,hmbad⟩:=(af _ _ _ m).1 hm
 by_cases hme : ∃ a,E a m
 · obtain ⟨a,ha⟩:=hme
   let m':=dT m (j8 a)
   have hfin:bN (gJ x m'):=by
    by_contra h'
    have heq:=hmin m' ((af _ _ _ m').2
     ⟨aZ.2 fun u hu=>aZ.1 hmy u (bi.1 hu).1,h'⟩)
     (fun u hu=>(bi.1 hu).1)
    exact (bi.1 (heq.symm ▸ ha)).2 (cA.2 rfl)
   have hins:gJ x m=dJ a (gJ x m'):=bX fun u=>by
    rw [eY,bc,eY,bi,cA]
    by_cases hua:u=a
    · subst hua;exact ⟨fun _=>Or.inr rfl,fun _=>Or.inr ha⟩
    · exact ⟨fun h=>Or.inl (h.imp_right fun hm=>⟨hm,hua⟩),
       fun h=>(h.resolve_right hua).imp_right And.left⟩
   exact hmbad (hins ▸ gf hfin)
 · have hxeq:gJ x m=x:=bX fun u=>
    eY.trans ⟨fun h=>h.elim id fun hum=>(hme ⟨u,hum⟩).elim,Or.inl⟩
   exact hmbad (by rw [hxeq];exact hx)
lemma p8 {z:W}
 (hz:bN z) (hne : ∃ a,E a z):
 ∀ F:W,((∀ s,E s F → ∀ u,E u s→E u z)∧(∃ s,E s F))→
  ∃ m,E m F ∧ ∀ s,E s F→(∀ u,E u m→E u s)→s=m:=by
 let _:=hne
 intro F ⟨hsub,s0,hs0⟩
 let G:=gR (k:=1) (F:=fun p s=>dT (p 0) s)
  (n8 (ad 0).wk J) (fun _=>z) F
 obtain ⟨c,hc,hmin⟩:=hz G ⟨fun t ht u hu=>by
  obtain ⟨s,_,rfl⟩:=(bd _ _ F t).1 ht;exact (bi.1 hu).1,
  dT z s0,(bd _ _ F _).2 ⟨s0,hs0,rfl⟩⟩
 obtain ⟨m,hmF,rfl⟩:=(bd _ _ F c).1 hc
 refine ⟨m,hmF,fun s hsF hms => ?_⟩
 have eqc:=hmin (dT z s) ((bd _ _ F _).2 ⟨s,hsF,rfl⟩) fun u hu=>
  bi.2 ⟨(bi.1 hu).1,fun hum=>(bi.1 hu).2 (hms u hum)⟩
 apply bX;intro u
 refine ⟨fun hus => ?_,fun hum=>hms u hum⟩
 by_contra hnm
 exact (bi.1 (eqc.symm ▸ bi.2 ⟨hsub s hsF u hus,hnm⟩)).2 hus
lemma g9 {f A B:W}
 (_:eF f A) (hA:bN A)
 (hB : ∀ y,E y B ↔ ∃ x,E x A∧y=aC f x):bN B:=by
 intro G ⟨hsub,s0,hs0⟩
 let hsepP:aR 3 (fun u=>E (aC (tail u 0) (u 0)) (tail u 1)):=
  au (cD (ad 0).wk J) (ad 1).wk
 have hpre:ab 3 (fun u=>eV (k:=2) (P:=fun p x=>E (aC (p 0) x) (p 1))
  hsepP ![tail u 0,u 0] (tail u 1)):=
  bo (cq ((au J J.wk).iff ((au J (ad 4)).and
   (au (cD (ad 3) J) (ad 2)))))
   fun _ _ _ u _=>⟨fun h=>bX fun x=>
    let hm:=af (k:=2) (P:=fun p z=>E (aC (p 0) z) (p 1)) hsepP
     ![tail u 0,u 0] (tail u 1) x
    ⟨fun hx=>hm.2 ((h x).1 hx),fun hx=>(h x).2 (hm.1 hx)⟩,
    fun hy x=>by
     rw [hy]
     exact af (k:=2) (P:=fun p z=>E (aC (p 0) z) (p 1)) hsepP
      ![tail u 0,u 0] (tail u 1) x⟩
 let preG:=gR (k:=2)
  (F:=fun p s=>eV (k:=2) (P:=fun q x=>E (aC (q 0) x) (q 1))
   hsepP ![p 0,s] (p 1))
  hpre ![f,A] G
 obtain ⟨m0,hm0,hmin⟩:=hA preG ⟨fun t ht x hx=>by
  obtain ⟨s,_,rfl⟩:=(bd hpre ![f,A] G t).1 ht
  exact ((af _ _ A x).1 hx).1,
  _,(bd hpre ![f,A] G _).2 ⟨s0,hs0,rfl⟩⟩
 obtain ⟨m,hmG,rfl⟩:=(bd hpre ![f,A] G m0).1 hm0
 refine ⟨m,hmG,fun s hsG hsm => ?_⟩
 have eqp:=hmin _ ((bd hpre ![f,A] G _).2 ⟨s,hsG,rfl⟩) fun x hx=>by
  obtain ⟨hxA,hfx⟩:=(af hsepP ![f,s] A x).1 hx
  exact (af hsepP ![f,m] A x).2 ⟨hxA,hsm _ hfx⟩
 apply bX;intro y
 refine ⟨fun hys=>hsm y hys,fun hym => ?_⟩
 obtain ⟨x,hxA,rfl⟩:=(hB y).1 (hsub m hmG y hym)
 have hxm:=(af (k:=2) (P:=fun p z=>E (aC (p 0) z) (p 1)) hsepP ![f,m] A x).2 ⟨hxA,hym⟩
 exact ((af hsepP ![f,s] A x).1 (eqp.symm ▸ hxm)).2
def mg (x:W):Prop:=
 ∀ a b,E a b→E b x→E a x
def bU (α:W):Prop:=
 mg α ∧ ∀ a b,E a α→E b α→E a b∨a=b∨E b a
def lz (α:W):Prop:=
 bU α∧E ay α ∧ ∀ β,E β α→E (am β) α
lemma p9 {k:ℕ} {F:cZ k} (hF:ab k F):aR k (fun v=>mg (F v)):=
 cq (cq ((au J.wk J).imp ((au J hF.wk.wk).imp (au J.wk hF.wk.wk))))
lemma kd {k:ℕ} {F:cZ k} (hF:ab k F):aR k (fun v=>bU (F v)):=
 (p9 hF).and (cq (cq ((au J.wk hF.wk.wk).imp ((au J hF.wk.wk).imp
  ((au J.wk J).or ((cW J.wk J).or (au J J.wk)))))))
lemma iT:bU (ay:W):=
 ⟨fun _ _ _ h=>(aJ _ h).elim,fun _ _ h=>(aJ _ h).elim⟩
lemma d8 {α β:W}
 (hα:bU α) (hβ:E β α):bU β:=
 ⟨fun a b hab hbb=>by
  have ha:E a α:=hα.1 a b hab (hα.1 b β hbb hβ)
  rcases hα.2 a β ha hβ with h | rfl | h
  · exact h
  · exact (ij hab hbb).elim
  · obtain ⟨m,hm,hmin⟩:=eZ (dJ β (js a b))
     ⟨β,bc.2 (Or.inr rfl)⟩
    rcases bc.1 hm with h' | rfl
    · rcases cv.1 h' with rfl | rfl
      · exact (hmin β (bc.2 (Or.inr rfl)) h).elim
      · exact (hmin a (bc.2 (Or.inl (cv.2 (Or.inl rfl)))) hab).elim
    · exact (hmin b (bc.2 (Or.inl (cv.2 (Or.inr rfl)))) hbb).elim,
  fun a b ha hb=>hα.2 a b (hα.1 a β ha hβ) (hα.1 b β hb hβ)⟩
lemma cO {α:W}
 (hα:bU α):bU (am α):=
 ⟨fun a b hab hb=>ap.2 <| Or.inl <| (ap.1 hb).elim
  (fun h=>hα.1 a b hab h) (fun e=>e ▸ hab),
  fun a b ha hb=>by
   rcases ap.1 ha with ha' | rfl <;> rcases ap.1 hb with hb' | rfl
   · exact hα.2 a b ha' hb'
   · exact Or.inl ha'
   · exact Or.inr (Or.inr hb')
   · exact Or.inr (Or.inl rfl)⟩
lemma kY {x y:W}
 (h:am x=am y):x=y:=by
 have hx:E x (am y):=h ▸ ap.2 (Or.inr rfl)
 have hy:E y (am x):=h.symm ▸ ap.2 (Or.inr rfl)
 rcases ap.1 hx with hxy | hxy
 · rcases ap.1 hy with hyx | hyx
   · exact (ij hxy hyx).elim
   · exact hyx.symm
 · exact hxy
lemma jK {α β:W}
 (hα:bU α) (hβ:bU β):(∀ x,E x α→E x β)↔E α β∨α=β:=by
 refine ⟨fun hsub => ?_,fun h x hx=>h.elim (fun hab=>hβ.1 x α hx hab) (fun e=>e ▸ hx)⟩
 by_cases heq:α=β
 · exact Or.inr heq
 · have hne : ∃ y,E y (dT β α):=by
    by_contra h
    exact heq (bX fun x=>⟨hsub x,fun hx=>
     Classical.not_not.1 fun hna=>h ⟨x,bi.2 ⟨hx,hna⟩⟩⟩)
   obtain ⟨y,hy,hmin⟩:=eZ (dT β α) hne
   obtain ⟨hyb,hnya⟩:=bi.1 hy
   have hya:y=α:=bX fun z=>
    ⟨fun hzy=>Classical.not_not.1 fun hza=>
     hmin z (bi.2 ⟨hβ.1 z y hzy hyb,hza⟩) hzy,
     fun hza=>by
      rcases hβ.2 z y (hsub z hza) hyb with h | rfl | h
      · exact h
      · exact (hnya hza).elim
      · exact (hnya (hα.1 y z h hza)).elim⟩
   exact Or.inl (hya ▸ hyb)
lemma cg {α β:W}
 (hα:bU α) (hβ:bU β):E α β∨α=β∨E β α:=by
 let γ:=eV (k:=1) (P:=fun p x=>E x (p 0)) (au J (ad 0).wk) (fun _=>β) α
 have hγ:bU γ:=
  ⟨fun a b hab hb=>by
   obtain ⟨hba,hbb⟩:=(af _ _ α b).1 hb
   exact (af _ _ α a).2 ⟨hα.1 a b hab hba,hβ.1 a b hab hbb⟩,
   fun a b ha hb=>hα.2 a b ((af _ _ α a).1 ha).1 ((af _ _ α b).1 hb).1⟩
 have h1:=(jK hγ hα).1 fun x hx=>((af _ _ α x).1 hx).1
 have h2:=(jK hγ hβ).1 fun x hx=>((af _ _ α x).1 hx).2
 rcases h1 with h1 | h1
 · rcases h2 with h2 | h2
   · exact (b7 γ ((af _ _ α γ).2 ⟨h1,h2⟩)).elim
   · exact Or.inr (Or.inr (h2 ▸ h1))
 · exact (h1 ▸ h2).imp_right Or.inl
lemma kN {S:W}
 (hS : ∀ α,E α S→bU α):bU (d6 S):=
 ⟨fun a b hab hb=>by
  obtain ⟨α,hα,hbα⟩:=bG.1 hb
  exact bG.2 ⟨α,hα,(hS α hα).1 a b hab hbα⟩,
  fun a b ha hb=>by
   obtain ⟨α,hα,haα⟩:=bG.1 ha
   obtain ⟨β,hβ,hbβ⟩:=bG.1 hb
   exact cg (d8 (hS α hα) haα) (d8 (hS β hβ) hbβ)⟩
lemma jc {α:W}
 (hα:bU α):α=ay∨E ay α:=by
 rcases cg iT hα with h | h | h
 · exact Or.inr h
 · exact Or.inl h.symm
 · exact (aJ _ h).elim
lemma p3 {α β:W}
 (hα:bU α) (hβ:bU β):E α (am β)↔E α β∨α=β:=by
 let _:=hα;let _:=hβ;exact ap
lemma cN {α β:W}
 (hα:bU α) (hβ:bU β) (h:E α β):E (am α) β∨am α=β:=
 (jK (cO hα) hβ).1 fun x hx=>
  (ap.1 hx).elim (fun hxa=>hβ.1 x α hxa h) (fun e=>e ▸ h)
def gS (I:W):Prop:=
 E ay I ∧ ∀ x,E x I→E (am x) I
lemma m8 {k:ℕ} {F:cZ k} (hF:ab k F):
 aR k (fun v=>gS (F v)):=
 (au dS hF).and (cq ((au J hF.wk).imp (au (bM J) hF.wk)))
end
lemma m9 (W:Type) [setLang.Structure W] [W ⊨ zfcTheory]:
 ∃ I:W,gS I:=by
 have hax:=gX (W:=W)
  (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))):
   infinityAx∈zfcTheory)
 simp only [infinityAx,Sentence.Realize,Formula.Realize,realize_ex,
  realize_inf,realize_all,realize_not,
  realize_imp,realize_iff,realize_sup,
  realize_bdEqual,fB,jr] at hax
 obtain ⟨I,⟨e,heI,he0⟩,hstep⟩:=hax
 have hee:e=ay:=bX fun z=>
  ⟨fun hz=>(he0 z (by simpa [snoc] using hz)).elim,fun hz=>(aJ z hz).elim⟩
 refine ⟨I,hee ▸ (by simpa [snoc] using heI),fun x hx => ?_⟩
 obtain ⟨s,hsI,hs⟩:=hstep x (by simpa [snoc] using hx)
 have hse:s=am x:=bX fun z=>
  have hsz:E z s↔E z x∨z=x:=by simpa [snoc] using hs z
  hsz.trans ap.symm
 exact hse ▸ (by simpa [snoc] using hsI)
lemma mO (W:Type) [setLang.Structure W] [W ⊨ zfcTheory]:
 ∃ om:W,∀ x:W,E x om ↔ ∀ I:W,gS I→E x I:=by
 obtain ⟨I0,hI0⟩:=m9 W
 let hP:aR 1 (fun u => ∀ I,gS I→E (u 0) I):=
  cq ((m8 J).imp (au J.wk J))
 refine ⟨eV (k:=0) (P:=fun _ x => ∀ I,gS I→E x I) hP default I0,fun x => ?_⟩
 refine (af (k:=0) (P:=fun _ z => ∀ I,gS I→E z I) hP default I0 x).trans ?_
 exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨h I0 hI0,h⟩⟩
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def O:W:=
 choose (mO W)
lemma hE {x:W}:
 E x O ↔ ∀ I:W,gS I→E x I:=
 choose_spec (mO W) x
lemma aS {k:ℕ}:ab k (fun _=>O):=
 bo (cq ((au J J.wk).iff
  (cq ((m8 J).imp (au J.wk J)))))
  fun _ _ _ _ _=>⟨fun h=>bX fun x=>(h x).trans hE.symm,
   fun hy=>hy ▸ fun _=>hE⟩
lemma bt:E (ay:W) O:=
 hE.2 fun _ hI=>hI.1
lemma ae {n:W}
 (hn:E n O):E (am n) O:=
 hE.2 fun I hI=>hI.2 n (hE.1 hn I hI)
lemma ot (S:W)
 (h0:E ay S) (hs : ∀ n,E n O→E n S→E (am n) S):
 ∀ n,E n O→E n S:=by
 let I:=eV (k:=1) (P:=fun p x=>E x (p 0)) (au J (ad 0).wk) (fun _=>S) O
 have hI:gS I:=
  ⟨(af _ _ _ _).2 ⟨bt,h0⟩,fun x hx=>by
   obtain ⟨hxo,hxS⟩:=(af _ _ _ _).1 hx
   exact (af _ _ _ _).2 ⟨ae hxo,hs x hxo hxS⟩⟩
 exact fun n hn=>((af _ _ _ _).1 (hE.1 hn I hI)).2
end
lemma bE {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W)
 (h0:P params ay) (hs : ∀ n,E n O→P params n→P params (am n)):
 ∀ n,E n O→P params n:=fun n hn=>
 ((af hP params O n).1 (ot (eV hP params O)
  ((af hP params O _).2 ⟨bt,h0⟩)
  (fun m hmo hm=>(af hP params O _).2
   ⟨ae hmo,hs m hmo ((af hP params O m).1 hm).2⟩) n hn)).2
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma aw {n:W}
 (hn:E n O):bU n:=
 bE (k:=0) (P:=fun _ x=>bU x) (kd J) default
  iT (fun _ _ h=>cO h) n hn
lemma de:bU (O:W):=by
 have htr:mg (O:W):=fun a b hab hbo=>
  (bE (k:=0) (P:=fun _ x => ∀ u,E u x→E u O)
   (cq ((au J J.wk).imp (au J aS))) default
   (fun _ hu=>(aJ _ hu).elim)
   (fun m hmo ih u hu=>(ap.1 hu).elim (ih u) (fun e=>e ▸ hmo)) b hbo) a hab
 exact ⟨htr,fun a b ha hb=>cg (aw ha) (aw hb)⟩
lemma mP:lz (O:W):=
 ⟨de,bt,fun _=>ae⟩
lemma lm {n:W}
 (hn:E n O):n=ay ∨ ∃ m,E m O∧n=am m:=
 bE (k:=0) (P:=fun _ x=>x=ay ∨ ∃ m,E m O∧x=am m)
  ((cW J dS).or (cL ((au J aS).and (cW J.wk (bM J))))) default
  (Or.inl rfl) (fun m hmo _=>Or.inr ⟨m,hmo,rfl⟩) n hn
lemma p4 {n:W}
 (hn:E n O):bN n:=
 bE (k:=0) (P:=fun _ x=>bN x) (kc J) default
  fS (fun _ _ h=>gf h) n hn
lemma pn:
 ¬ bN (O:W):=by
 intro hfin
 let hgeP:aR 2 (fun u=>E (tail u 0) (u 0)∨u 0=tail u 0):=
  (au (ad 0).wk J).or (cW J (ad 0).wk)
 let htailF:ab 1 (fun u=>eV (k:=1) (P:=fun p k=>E (p 0) k∨k=p 0)
  hgeP (fun _=>u 0) O):=
  bo (cq ((au J J.wk).iff ((au J aS).and
   ((au (ad 2) J).or (cW J (ad 2))))))
   fun _ _ _ u _=>⟨fun h=>bX fun k=>
    (h k).trans (af (k:=1) (P:=fun p z=>E (p 0) z∨z=p 0) hgeP (fun _=>u 0) O k).symm,
    fun hy k=>by rw [hy];exact af (k:=1) (P:=fun p z=>E (p 0) z∨z=p 0) hgeP (fun _=>u 0) O k⟩
 let tails:=gR (k:=0) (F:=fun _ n=>eV (k:=1) (P:=fun p k=>E (p 0) k∨k=p 0)
  hgeP (fun _=>n) O) htailF (default:Fin 0→W) O
 obtain ⟨m0,hm0,hmin⟩:=hfin tails ⟨fun t ht u hu=>by
  obtain ⟨n,_,rfl⟩:=(bd htailF default O t).1 ht
  exact ((af hgeP _ O u).1 hu).1,
  _,(bd htailF default O _).2 ⟨ay,bt,rfl⟩⟩
 obtain ⟨n,hno,rfl⟩:=(bd htailF default O m0).1 hm0
 have heq:=hmin _ ((bd htailF default O _).2 ⟨am n,ae hno,rfl⟩)
  fun u hu=>by
   obtain ⟨huo,hge⟩:=(af hgeP (fun _=>am n) O u).1 hu
   refine (af hgeP (fun _=>n) O u).2 ⟨huo,Or.inl ?_⟩
   rcases hge with h | rfl
   · exact (aw huo).1 n (am n) (ap.2 (Or.inr rfl)) h
   · exact ap.2 (Or.inr rfl)
 have hnn:E n (eV (k:=1) (P:=fun p z=>E (p 0) z∨z=p 0) hgeP (fun _=>n) O):=
  (af (k:=1) (P:=fun p z=>E (p 0) z∨z=p 0) hgeP (fun _=>n) O n).2
   ⟨hno,Or.inr rfl⟩
 rw [← heq] at hnn
 rcases ((af (k:=1) (P:=fun p z=>E (p 0) z∨z=p 0) hgeP
  (fun _=>am n) O n).1 hnn).2 with h | h
 · exact ij (ap.2 (Or.inr rfl)) h
 · have hn':n=am n:=h
   have hself:E n (am n):=ap.2 (Or.inr rfl)
   rw [← hn'] at hself;exact b7 n hself
def H:ℕ→W
 | 0=>ay
 | n+1=>am (H n)
lemma bm (n:ℕ) {k:ℕ}:ab k (fun _=>H n):=by
 induction n with
 | zero=>exact dS
 | succ _ ih=>exact bM ih
lemma ac (n:ℕ):
 E (H n:W) O:=by
 induction n with
 | zero=>exact bt
 | succ _ ih=>exact ae ih
lemma cB {a b:ℕ} (h:a < b):
 E (H a:W) (H b):=by
 induction h with
 | refl=>exact ap.2 (Or.inr rfl)
 | @step m _ ih=>exact ap.2 (Or.inl ih)
lemma aK {a b:ℕ}
 (h:(H a:W)=H b):a=b:=by
 rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
 · have hl:E (H a:W) (H b):=cB hlt
   rw [h] at hl;exact (b7 _ hl).elim
 · rfl
 · have hl:E (H b:W) (H a):=cB hgt
   rw [h] at hl;exact (b7 _ hl).elim
lemma bl {x:W}:
 ∀ {n:ℕ},E x (H n) ↔ ∃ j < n,x=H j
 | 0=>⟨fun h=>(aJ x h).elim,fun ⟨_,h,_⟩=>(Nat.not_lt_zero _ h).elim⟩
 | n+1=>ap.trans ⟨fun h=>h.elim
  (fun hx=>let ⟨j,hj,e⟩:=bl.1 hx;⟨j,Nat.lt_succ_of_lt hj,e⟩)
  (fun e=>⟨n,Nat.lt_succ_self n,e⟩),
  fun ⟨j,hj,e⟩=>(Nat.lt_succ_iff_lt_or_eq.1 hj).elim
   (fun h=>Or.inl (bl.2 ⟨j,h,e⟩)) (fun h=>Or.inr (h ▸ e))⟩
def fT (f A:W):W:=
 eV (k:=1) (P:=fun q z => ∃ a b,E a (q 0)∧z=aP a b)
  (cL (cL ((au J.wk (ad 0).wk.wk.wk).and (cW J.wk.wk (b5 J.wk J)))))
  (fun _=>A) f
lemma eQ {p f A:W}:
 E p (fT f A)↔E p f ∧ ∃ a b,E a A∧p=aP a b:=af _ _ f p
lemma pS {k:ℕ} {F A:cZ k} (hF:ab k F) (hA:ab k A):
 ab k (fun v=>fT (F v) (A v)):=
 bo (cq ((au J J.wk).iff ((au J hF.wk.wk).and
  (cL (cL ((au J.wk hA.wk.wk.wk.wk).and (cW J.wk.wk (b5 J.wk J))))))))
  fun _ _ _ _ _=>⟨fun h=>bX fun z=>
   ⟨fun hp=>let q:=(h z).1 hp;eQ.2 ⟨q.1,q.2⟩,
    fun hp=>let q:=eQ.1 hp;(h z).2 ⟨q.1,q.2⟩⟩,
   fun hy z=>by rw [hy];exact eQ⟩
lemma gg {f B A:W}
 (hf:eF f B) (hAB : ∀ a,E a A→E a B):eF (fT f A) A:=by
 refine ⟨⟨fun p hp=>by obtain ⟨_,a,b,_,rfl⟩:=eQ.1 hp;exact ⟨a,b,rfl⟩,
  fun a b₁ b₂ h1 h2=>hf.1.2 a b₁ b₂ (eQ.1 h1).1 (eQ.1 h2).1⟩,fun a=>
  ⟨fun ha=>⟨aC f a,eQ.2 ⟨db hf (hAB a ha),a,aC f a,ha,rfl⟩⟩,
   fun ⟨_,hb⟩=>by
    obtain ⟨_,a',_,ha',ep⟩:=eQ.1 hb;rwa [(aD ep).1]⟩⟩
lemma iU {f B A a:W}
 (hf:eF f B) (hAB : ∀ x,E x A→E x B) (ha:E a A):
 aC (fT f A) a=aC f a:=
 fx (gg hf hAB).1
  (eQ.2 ⟨db hf (hAB a ha),a,aC f a,ha,rfl⟩)
end
def dM {k:ℕ}
 (G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W)
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (f β:W):Prop:=
 bU β∧eF f β ∧ ∀ γ,E γ β→aC f γ=G params γ (fT f γ)
lemma lA {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hG:ab (k+2) (fun u=>G (tail (tail u)) (u 1) (u 0))):
 aR (k+2) (fun u=>dM G (tail (tail u)) (u 1) (u 0)):=by
 have hGlift:ab (k+3)
  (fun w=>G (tail (tail (tail w))) (w 0) (fT (w 2) (w 0))):=
  bo (cL ((pS (ad 3) (ad 1)).and
   ((hG.reindex (Fin.cases (1:Fin (k+5)) (Fin.cases 0
    (Fin.cases 2 (fun r=>r.succ.succ.succ.succ.succ))))).of_iff fun _ _ _ _=>Iff.rfl)))
   fun _ _ _ w y=>⟨fun ⟨r,hr,hy⟩=>by
    have hr':r=fT (w 2) (w 0):=hr
    have hy':y=G (tail (tail (tail w))) (w 0) r:=hy
    rw [hy',hr'],
    fun hy=>⟨fT (w 2) (w 0),rfl,hy⟩⟩
 exact (kd (ad 0)).and ((o8 (ad 1) (ad 0)).and
  (cq ((au J (ad 0).wk).imp (cW (cD (ad 1).wk J) hGlift))))
lemma jo {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] {params:Fin k→W} {f₁ f₂ β₁ β₂:W}
 (h1:dM G params f₁ β₁) (h2:dM G params f₂ β₂):
 ∀ γ,E γ β₁→E γ β₂→aC f₁ γ=aC f₂ γ:=by
 intro γ hγ1 hγ2
 by_contra hne
 let diff:=eV (k:=3) (P:=fun p x=>E x (p 0)∧aC (p 1) x≠aC (p 2) x)
  ((au J (ad 0).wk).and (cW (cD (ad 1).wk J) (cD (ad 2).wk J)).not)
  ![β₂,f₁,f₂] β₁
 obtain ⟨δ,hδ,hmin⟩:=eZ diff ⟨γ,(af _ _ β₁ γ).2 ⟨hγ1,hγ2,hne⟩⟩
 obtain ⟨hδ1,hδ2,hδne⟩:=(af _ _ β₁ δ).1 hδ
 have hsub1 : ∀ x,E x δ→E x β₁:=fun x hx=>h1.1.1 x δ hx hδ1
 have hsub2 : ∀ x,E x δ→E x β₂:=fun x hx=>h2.1.1 x δ hx hδ2
 have hreq:fT f₁ δ=fT f₂ δ:=
  mH (gg h1.2.1 hsub1) (gg h2.2.1 hsub2) fun x hx=>by
   rw [iU h1.2.1 hsub1 hx,iU h2.2.1 hsub2 hx]
   exact Classical.not_not.1 fun h=>
    hmin x ((af _ _ β₁ x).2 ⟨hsub1 x hx,hsub2 x hx,h⟩) hx
 exact hδne ((h1.2.2 δ hδ1).trans (hreq ▸ (h2.2.2 δ hδ2).symm))
lemma kB {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] {params:Fin k→W} {f₁ f₂ β:W}
 (h1:dM G params f₁ β) (h2:dM G params f₂ β):f₁=f₂:=
 mH h1.2.1 h2.2.1 fun γ hγ=>jo h1 h2 γ hγ hγ
lemma f5 {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hG:ab (k+2) (fun u=>G (tail (tail u)) (u 1) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) {α:W}
 (hα:bU α) : ∃ f:W,dM G params f α:=by
 by_contra hnot
 have hatt:=lA hG
 let bad:=eV (k:=k) (P:=fun p β => ¬ ∃ f,dM G p f β)
  (cL (hatt.reindex (Fin.cases 1 (Fin.cases 0 (fun r=>r.succ.succ))))).not params (am α)
 obtain ⟨β,hβ,hmin⟩:=eZ bad
  ⟨α,(af _ params (am α) α).2 ⟨ap.2 (Or.inr rfl),hnot⟩⟩
 obtain ⟨hβα,hβbad⟩:=(af _ params (am α) β).1 hβ
 have hβord:bU β:=d8 (cO hα) hβα
 have hprev : ∀ γ,E γ β → ∃ f,dM G params f γ:=fun γ hγ=>
  Classical.not_not.1 fun hn=>hmin γ ((af _ params (am α) γ).2
   ⟨(cO hα).1 γ β hγ hβα,hn⟩) hγ
 have hprevSucc : ∀ γ,E γ β → ∃ g,dM G params g (am γ):=by
  intro γ hγ
  obtain ⟨f,hf⟩:=hprev γ hγ
  let g:=dJ (aP γ (G params γ f)) f
  have hgfun:eF g (am γ):=by
   refine ⟨⟨fun p hp=>(bc.1 hp).elim (hf.2.1.1.1 p) (fun e=>⟨γ,_,e⟩),
    fun a b₁ b₂ h1 h2 => ?_⟩,fun a => ?_⟩
   · rcases bc.1 h1 with h1f | e1 <;> rcases bc.1 h2 with h2f | e2
     · exact hf.2.1.1.2 a b₁ b₂ h1f h2f
     · rcases aD e2 with ⟨ea,_⟩;subst ea
       exact (b7 a ((hf.2.1.2 a).2 ⟨b₁,h1f⟩)).elim
     · rcases aD e1 with ⟨ea,_⟩;subst ea
       exact (b7 a ((hf.2.1.2 a).2 ⟨b₂,h2f⟩)).elim
     · exact (aD e1).2.trans (aD e2).2.symm
   · refine ⟨fun ha=>(ap.1 ha).elim
      (fun ha'=>let ⟨b,hb⟩:=(hf.2.1.2 a).1 ha';⟨b,bc.2 (Or.inl hb)⟩)
      (fun e=>⟨G params γ f,bc.2 (Or.inr (e ▸ rfl))⟩),
      fun ⟨b,hb⟩=>(bc.1 hb).elim
       (fun hb'=>ap.2 (Or.inl ((hf.2.1.2 a).2 ⟨b,hb'⟩)))
       (fun e=>ap.2 (Or.inr (aD e).1))⟩
  have hres : ∀ δ,E δ (am γ)→fT g δ=fT f δ:=fun δ hδ=>by
   apply bX;intro p
   refine eQ.trans (Iff.trans ?_ eQ.symm)
   refine ⟨fun ⟨hp,a,b,haδ,ep⟩=>⟨(bc.1 hp).resolve_right fun eg => ?_,a,b,haδ,ep⟩,
    fun ⟨hp,h⟩=>⟨bc.2 (Or.inl hp),h⟩⟩
   have haγ:a=γ:=(aD (ep.symm.trans eg)).1
   subst haγ
   rcases ap.1 hδ with hδγ | rfl
   · exact ij haδ hδγ
   · exact b7 _ haδ
  refine ⟨g,cO hf.1,hgfun,fun δ hδ => ?_⟩
  rw [hres δ hδ]
  rcases ap.1 hδ with hδγ | rfl
  · rw [fx hgfun.1 (bc.2 (Or.inl (db hf.2.1 hδγ)))]
    exact hf.2.2 δ hδγ
  · rw [fx hgfun.1 (bc.2 (Or.inr rfl))]
    have hrf:fT f δ=f:=bX fun p=>eQ.trans
     ⟨And.left,fun hp=>by
      obtain ⟨a,b,rfl⟩:=hf.2.1.1.1 p hp
      exact ⟨hp,a,b,(hf.2.1.2 a).2 ⟨b,hp⟩,rfl⟩⟩
    rw [hrf]
 have hR:aR (k+2)
  (fun u=>dM G (tail (tail u)) (u 1) (am (u 0))):=
  (cL ((bM (ad 0)).and (hatt.reindex
   (Fin.cases 0 (Fin.cases 2 (fun r=>r.succ.succ.succ)))))).of_iff fun _ _ _ u=>
   ⟨fun ⟨s,hs,h⟩=>by change s=am (u 0) at hs;exact hs ▸ h,
    fun h=>⟨am (u 0),rfl,h⟩⟩
 obtain ⟨fam,hfam⟩:=gN
  (R:=fun p γ g=>dM G p g (am γ)) hR params
  (fun _ _ _ h1 h2=>kB h1 h2) β
 let F:=d6 fam
 have hFfun:eF F β:=by
  refine ⟨⟨fun p hp => ?_,fun a b₁ b₂ h1 h2 => ?_⟩,fun a => ?_⟩
  · obtain ⟨g,hg,hpg⟩:=bG.1 hp
    obtain ⟨_,_,hgatt⟩:=(hfam g).1 hg
    exact hgatt.2.1.1.1 p hpg
  · obtain ⟨g₁,hg₁,hp₁⟩:=bG.1 h1
    obtain ⟨g₂,hg₂,hp₂⟩:=bG.1 h2
    obtain ⟨γ₁,_,ha₁⟩:=(hfam g₁).1 hg₁
    obtain ⟨γ₂,_,ha₂⟩:=(hfam g₂).1 hg₂
    rw [← fx ha₁.2.1.1 hp₁,← fx ha₂.2.1.1 hp₂]
    exact jo ha₁ ha₂ a ((ha₁.2.1.2 a).2 ⟨b₁,hp₁⟩) ((ha₂.2.1.2 a).2 ⟨b₂,hp₂⟩)
  · refine ⟨fun ha => ?_,fun ⟨b,hb⟩ => ?_⟩
    · obtain ⟨g,hg⟩:=hprevSucc a ha
      have ha':E a (am a):=ap.2 (Or.inr rfl)
      exact ⟨aC g a,bG.2 ⟨g,(hfam g).2 ⟨a,ha,hg⟩,db hg.2.1 ha'⟩⟩
    · obtain ⟨g,hg,hpg⟩:=bG.1 hb
      obtain ⟨γ,hγ,haγ⟩:=(hfam g).1 hg
      exact (ap.1 ((haγ.2.1.2 a).2 ⟨b,hpg⟩)).elim (fun h=>hβord.1 a γ h hγ) (· ▸ hγ)
 refine hβbad ⟨F,hβord,hFfun,fun γ hγ => ?_⟩
 obtain ⟨g,hg⟩:=hprevSucc γ hγ
 have hgF:E g fam:=(hfam g).2 ⟨γ,hγ,hg⟩
 have hγs:E γ (am γ):=ap.2 (Or.inr rfl)
 have happ:aC F γ=aC g γ:=
  fx hFfun.1 (bG.2 ⟨g,hgF,db hg.2.1 hγs⟩)
 have hsubF : ∀ x,E x γ→E x β:=fun x hx=>hβord.1 x γ hx hγ
 have hsubg : ∀ x,E x γ→E x (am γ):=fun x hx=>ap.2 (Or.inl hx)
 have hres:fT F γ=fT g γ:=
  mH (gg hFfun hsubF) (gg hg.2.1 hsubg) fun x hx=>by
   rw [iU hFfun hsubF hx,iU hg.2.1 hsubg hx]
   exact fx hFfun.1 (bG.2 ⟨g,hgF,db hg.2.1 (hsubg x hx)⟩)
 rw [happ,hres,hg.2.2 γ hγs]
def fQ {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hG:ab (k+2) (fun u=>G (tail (tail u)) (u 1) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (α:W):W:=
 if h:bU α then aC (choose (f5 hG params (cO h))) α
 else ay
lemma g6 {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hG:ab (k+2) (fun u=>G (tail (tail u)) (u 1) (u 0))):
 ab (k+1) (fun u=>fQ hG (tail u) (u 0)):=by
 have hatt:=lA hG
 have hpos:aR (k+2) (fun u=>bU (u 1)∧
  ∃ f,dM G (tail (tail u)) f (am (u 1))∧u 0=aC f (u 1)):=
  (kd (ad 1)).and (cL (((cL ((bM (ad 2)).and
   (hatt.reindex (Fin.cases (0:Fin (k+4))
    (Fin.cases 1 (fun r=>r.succ.succ.succ.succ)))))).of_iff
   fun _ _ _ u=>⟨fun ⟨s,hs,h⟩=>by
    have hs':s=am (u 2):=hs;exact hs' ▸ h,
    fun h=>⟨am (u 2),rfl,h⟩⟩).and (cW (ad 1) (cD J (ad 2)))))
 exact bo (hpos.or ((kd (ad 1)).not.and (cW J dS))) fun _ _ _ u y=>by
  by_cases h:bU (u 0)
  · have hf:=choose_spec (f5 hG (tail u) (cO h))
    refine ⟨fun hor=>hor.elim (fun ⟨_,f,hf',hy⟩ => ?_) (fun ⟨hn,_⟩=>(hn h).elim),
     fun hy=>Or.inl ⟨h,_,hf,by rwa [fQ,dif_pos h] at hy⟩⟩
    rw [fQ,dif_pos h]
    exact (hy:y=aC f (u 0)).trans (congrArg (fun g=>aC g (u 0)) (kB hf' hf))
  · rw [fQ,dif_neg h]
    exact ⟨fun hor=>hor.elim (fun ⟨h',_⟩=>(h h').elim) And.right,
     fun hy=>Or.inr ⟨h,hy⟩⟩
lemma k4 {k:ℕ}
 {G : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hG:ab (k+2) (fun u=>G (tail (tail u)) (u 1) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) {α:W}
 (hα:bU α):
 fQ hG params α=G params α (gK (g6 hG) params α):=by
 have hf:=choose_spec (f5 hG params (cO hα))
 have ho:fQ hG params α=aC (choose (f5 hG params (cO hα))) α:=
  dif_pos hα
 rw [ho,hf.2.2 α (ap.2 (Or.inr rfl))]
 congr 1
 have hsub : ∀ γ,E γ α→E γ (am α):=fun _ h=>ap.2 (Or.inl h)
 refine mH (gg hf.2.1 hsub) (dy (g6 hG) params α) fun γ hγ => ?_
 rw [iU hf.2.1 hsub hγ,bw (g6 hG) params hγ,
  fQ,dif_pos (d8 hα hγ)]
 have hg:=choose_spec
  (f5 hG params (cO (d8 hα hγ)))
 exact jo hf hg γ (ap.2 (Or.inl hγ)) (ap.2 (Or.inr rfl))
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def oI (n:W):W:=
 d6 n
lemma pp {α:W} (hα:bU α):
 oI (am α)=α:=
 bX fun x=>bG.trans
  ⟨fun ⟨y,hy,hxy⟩=>(ap.1 hy).elim (fun hya=>hα.1 x y hxy hya) (· ▸ hxy),
   fun hxa=>⟨α,ap.2 (Or.inr rfl),hxa⟩⟩
end
def d9 {k:ℕ}
 {B:cZ k} (hB:ab k B)
 {S : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hS:ab (k+2) (fun u=>S (tail (tail u)) (u 1) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (n:W):W:=
 fQ (k:=k)
  (G:=fun p α f=>if α=ay then B p else S p (oI α) (aC f (oI α)))
  (kb (cW (ad 1) dS) hB.wk.wk
   (bo (cL ((ku (ad 2)).and (cL ((cD (ad 2) (ad 0)).and
    ((hS.reindex (Fin.cases (2:Fin (k+5)) (Fin.cases 0
     (Fin.cases 1 (fun r=>r.succ.succ.succ.succ.succ))))).of_iff fun _ _ _ _=>Iff.rfl)))))
    fun _ _ _ u y=>⟨fun ⟨pr,hpr,av,hav,hy⟩=>by
     have e1:pr=oI (u 1):=hpr
     have e2:av=aC (u 0) pr:=hav
     have e3:y=S (tail (tail u)) pr av:=hy
     rw [e3,e2,e1],
     fun hy=>⟨oI (u 1),rfl,aC (u 0) (oI (u 1)),rfl,hy⟩⟩))
  params n
lemma jF {k:ℕ} {B:cZ k} (hB:ab k B)
 {S : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hS:ab (k+2) (fun u=>S (tail (tail u)) (u 1) (u 0))):
 ab (k+1) (fun u=>d9 hB hS (tail u) (u 0)):=g6 _
lemma eG {k:ℕ} {B:cZ k} (hB:ab k B)
 {S : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hS:ab (k+2) (fun u=>S (tail (tail u)) (u 1) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W):
 d9 hB hS params ay=B params:=by
 rw [d9,k4 _ params iT,if_pos rfl]
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma eH (x:W):
 am x≠ay:=fun h=>aJ x (h ▸ ap.2 (Or.inr rfl))
end
lemma dz {k:ℕ} {B:cZ k} (hB:ab k B)
 {S : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W→W}
 (hS:ab (k+2) (fun u=>S (tail (tail u)) (u 1) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) {n:W}
 (hn:E n O):
 d9 hB hS params (am n)=S params n (d9 hB hS params n):=by
 have hord:=aw hn
 rw [d9,k4 _ params (cO hord),if_neg (eH n),
  pp hord,bw _ params (ap.2 (Or.inr rfl))];rfl
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def dE (m n:W):W:=
 d9 (k:=1) (B:=fun p=>p 0) (ad 0)
  (S:=fun _ _ r=>am r) (bM (ad 0)) (fun _=>m) n
lemma kC {k:ℕ} {F G:cZ k} (hF:ab k F) (hG:ab k G):
 ab k (fun v=>dE (F v) (G v)):=by
 have h0:ab 2 (fun u=>dE (u 1) (u 0)):=jF (k:=1) (B:=fun p=>p 0) (ad 0) (S:=fun _ _ r=>am r) (bM
   (ad 0))
 exact bo (cL (hF.wk.and (cL (hG.wk.wk.and
  ((h0.reindex (Fin.cases 2 (Fin.cases 0 (fun _=>1)))).of_iff fun _ _ _ _=>Iff.rfl)))))
  fun _ _ _ v y=>⟨fun ⟨a,ha,b,hb,hy⟩=>by
   change a=F v at ha;change b=G v at hb;change y=dE a b at hy;rw [hy,ha,hb],
   fun hy=>⟨F v,rfl,G v,rfl,hy⟩⟩
lemma eR (m:W):
 dE m ay=m:=eG _ _ _
lemma gh (m:W) {n:W}
 (hn:E n O):dE m (am n)=am (dE m n):=dz _ _ _ hn
lemma dA {m n:W}
 (hm:E m O) (hn:E n O):E (dE m n) O:=
 bE (k:=1) (P:=fun p x=>E (dE (p 0) x) O)
  (au (kC (ad 0).wk J) aS) (fun _=>m)
  (by rwa [eR]) (fun k hko ih=>by rw [gh m hko];exact ae ih) n hn
lemma ke (a b:ℕ):
 dE (H a:W) (H b)=H (a+b):=by
 induction b with
 | zero=>exact eR _
 | succ b ih=>rw [H,gh _ (ac b),ih];rfl
lemma kv {m n:W}
 (hm:E m O) (hn:E n O):E m (dE m n)∨m=dE m n:=
 bE (k:=1) (P:=fun p x=>E (p 0) (dE (p 0) x)∨p 0=dE (p 0) x)
  ((au (ad 0).wk (kC (ad 0).wk J)).or (cW (ad 0).wk (kC (ad 0).wk J)))
  (fun _=>m) (Or.inr (eR m).symm)
  (fun k hko ih=>Or.inl (by
   rw [gh m hko];exact ap.2 (ih.imp_right id))) n hn |> fun h=>by
  let _:=hm;exact h
lemma cE {m a b:W}
 (hm:E m O) (ha:E a O) (hb:E b O) (hab:E a b):
 E (dE m a) (dE m b):=by
 let _:=hm;let _:=ha
 refine (bE (k:=2) (P:=fun p x=>E (p 1) x→E (dE (p 0) (p 1)) (dE (p 0) x))
  ((au (ad 1).wk J).imp (au (kC (ad 0).wk (ad 1).wk) (kC (ad 0).wk J)))
  ![m,a] (fun h=>(aJ _ h).elim)
  (fun k hko ih h=>by
   change E (dE m a) (dE m (am k));rw [gh m hko,ap]
   exact (ap.1 h).elim (fun h'=>Or.inl (ih h')) (fun e=>Or.inr (e ▸ rfl))) b hb) hab
lemma dF {a b n:W}
 (ha:E a O) (hb:E b O) (hn:E n O) (hab:E a b):
 E (dE a n) (dE b n):=
 bE (k:=2) (P:=fun p x=>E (dE (p 0) x) (dE (p 1) x))
  (au (kC (ad 0).wk J) (kC (ad 1).wk J)) ![a,b]
  (by rwa [eR,eR])
  (fun k hko ih=>by
   change E (dE a (am k)) (dE b (am k));rw [gh a hko,gh b hko]
   rcases cN (aw (dA ha hko))
    (aw (dA hb hko)) ih with h | e
   · exact ap.2 (Or.inl h)
   · exact e ▸ ap.2 (Or.inr rfl)) n hn
def bh (n:W):W:=
 dE n n
lemma dK {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>bh (F v)):=
 kC hF hF
lemma jL:
 bh (ay:W)=ay:=eR ay
lemma pT {m n:W}
 (hm:E m O) (hn:E n O):dE (am m) n=am (dE m n):=by
 let _:=hm
 exact bE (k:=1) (P:=fun p x=>dE (am (p 0)) x=am (dE (p 0) x))
  (cW (kC (bM (ad 0).wk) J) (bM (kC (ad 0).wk J))) (fun _=>m)
  (by rw [eR,eR])
  (fun k hko ih=>by rw [gh _ hko,gh _ hko,ih]) n hn
lemma nc {n:W} (hn:E n O):
 bh (am n)=am (am (bh n)):=by
 rw [bh,gh _ hn,pT hn hn];rfl
lemma bR {n:W}
 (hn:E n O):E (bh n) O:=dA hn hn
def dj (x:W):Prop:=
 ∃ k,E k O∧x=bh k
def ba (x:W):Prop:=
 ∃ k,E k O∧x=am (bh k)
lemma nd {k:ℕ} {F:cZ k} (hF:ab k F):aR k (fun v=>dj (F v)):=
 cL ((au J aS).and (cW hF.wk (dK J)))
lemma pq {k:ℕ} {F:cZ k} (hF:ab k F):aR k (fun v=>ba (F v)):=
 cL ((au J aS).and (cW hF.wk (bM (dK J))))
lemma cF {x:W}
 (h:dj x):E x O:=by rcases h with ⟨k,hk,rfl⟩;exact bR hk
lemma ah {x:W}
 (h:ba x):E x O:=by
 rcases h with ⟨k,hk,rfl⟩;exact ae (bR hk)
lemma jd {x:W}
 (he:dj x) (ho:ba x):False:=by
 have h : ∀ n,E n O → ¬ (dj n∧ba n):=
  bE (k:=0) (P:=fun _ n => ¬ (dj n∧ba n))
   ((nd J).and (pq J)).not default
   (fun h0=>by
    have h0':dj (ay:W)∧ba (ay:W):=h0
    rcases h0' with ⟨_,k,_,hk⟩;exact eH (bh k) hk.symm)
   (fun m _ ih hpair=>by
    have hp':dj (am m)∧ba (am m):=hpair
    rcases hp' with ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    rcases lm ha with rfl | ⟨a',ha',rfl⟩
    · exact eH m (ea.trans jL)
    · rw [nc ha'] at ea
      exact ih ⟨⟨b,hb,kY eb⟩,⟨a',ha',kY ea⟩⟩)
 exact h x (cF he) ⟨he,ho⟩
lemma ak (k:ℕ):
 dj (H (2 * k):W):=
 ⟨H k,ac k,by rw [bh,ke,Nat.two_mul]⟩
lemma pt (k:ℕ):
 ba (H (2 * k+1):W):=
 ⟨H k,ac k,by rw [bh,ke,Nat.two_mul];rfl⟩
lemma p5 {n:W}
 (hn:E n O):E n (am (bh n)):=
 ap.2 (kv hn hn)
def fC (n:W):W:=
 d9 (k:=0) (B:=fun _=>H 1) (bm 1)
  (S:=fun _ _ r=>bh r) (dK (ad 0)) default n
lemma oJ {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>fC (F v)):=by
 have h0:ab 1 (fun u=>fC (u 0)):=jF (k:=0) (B:=fun _=>H 1) (bm 1) (S:=fun _ _ r=>bh r) (dK (ad 0))
 exact bo (cL (hF.wk.and
  ((h0.reindex (Fin.cases 1 (fun _=>0))).of_iff fun _ _ _ _=>Iff.rfl)))
  fun _ _ _ v y=>⟨fun ⟨a,ha,hy⟩=>by change a=F v at ha;change y=fC a at hy;rw [hy,ha],
   fun hy=>⟨F v,rfl,hy⟩⟩
lemma mU:
 fC (ay:W)=H 1:=eG _ _ _
lemma k5 {n:W} (hn:E n O):
 fC (am n)=bh (fC n):=dz _ _ _ hn
lemma dw {n:W}
 (hn:E n O):E (fC n) O:=
 bE (k:=0) (P:=fun _ x=>E (fC x) O) (au (oJ J) aS) default
  (by rw [mU];exact ac 1)
  (fun k hko ih=>by rw [k5 hko];exact bR ih) n hn
lemma nu {n:W} (hn:E n O):
 E ay (fC n):=
 bE (k:=0) (P:=fun _ x=>E ay (fC x)) (au dS (oJ J)) default
  (by rw [mU];exact cB Nat.one_pos)
  (fun k hko ih=>by
   rw [k5 hko,bh]
   rcases kv (dw hko) (dw hko) with h | e
   · exact (aw (bR (dw hko))).1 _ _ ih h
   · rwa [← e]) n hn
lemma qa {n:W} (hn:E n O):
 E n (fC n):=
 bE (k:=0) (P:=fun _ x=>E x (fC x)) (au J (oJ J)) default
  (nu bt)
  (fun k hko ih=>by
   rw [k5 hko,bh]
   have hp:=dw hko
   have h1:E (am k) (am (fC k)):=by
    rcases cN (aw hko) (aw hp) ih with h | e
    · exact ap.2 (Or.inl h)
    · exact e ▸ ap.2 (Or.inr rfl)
   have h2:E (fC k) (dE (fC k) (fC k)):=by
    simpa only [eR] using cE hp bt hp (nu hko)
   rcases cN (aw hp) (aw (dA hp hp)) h2
    with h3 | e3
   · exact (aw (dA hp hp)).1 _ _ h1 h3
   · rwa [← e3]) n hn
lemma o9 (k:ℕ):
 fC (H k:W)=H (2 ^ k):=by
 induction k with
 | zero=>exact mU
 | succ k ih=>
  rw [H,k5 (ac k),ih,bh,ke,Nat.pow_succ,
   Nat.mul_two]
def aT (s n:W):W:=
 d9 (k:=1) (B:=fun _=>ay) dS
  (S:=fun p k r=>if E k (p 0) then dE r (fC k) else r)
  (kb (au (ad 1) (ad 2)) (kC (ad 0) (oJ (ad 1))) (ad 0))
  (fun _=>s) n
lemma e9 {k:ℕ} {S N:cZ k} (hS:ab k S) (hN:ab k N):
 ab k (fun v=>aT (S v) (N v)):=by
 have h0:ab 2 (fun u=>aT (u 1) (u 0)):=jF (k:=1) (B:=fun _=>ay) dS (S:=fun p k r=>if E k (p 0)
   then dE r (fC k) else r) (kb (au (ad 1) (ad 2)) (kC (ad 0) (oJ (ad 1))) (ad 0))
 exact bo (cL (hS.wk.and (cL (hN.wk.wk.and
  ((h0.reindex (Fin.cases 2 (Fin.cases 0 (fun _=>1)))).of_iff fun _ _ _ _=>Iff.rfl)))))
  fun _ _ _ v y=>⟨fun ⟨a,ha,b,hb,hy⟩=>by
   have ea:a=S v:=ha;have eb:b=N v:=hb;have ey:y=aT a b:=hy
   rw [ey,ea,eb],
   fun hy=>⟨S v,rfl,N v,rfl,hy⟩⟩
lemma jB (s:W):
 aT s ay=ay:=eG _ _ _
lemma eI (s:W) {n:W}
 (hn:E n O):
 aT s (am n)=
  if E n s then dE (aT s n) (fC n) else aT s n:=
 dz _ _ _ hn
lemma bO (s:W) {n:W}
 (hn:E n O):E (aT s n) O:=
 bE (k:=1) (P:=fun p x=>E (aT (p 0) x) O)
  (au (e9 (ad 0).wk J) aS) (fun _=>s)
  (by rw [jB];exact bt)
  (fun k hko ih=>by
   rw [eI s hko]
   split_ifs
   · exact dA ih (dw hko)
   · exact ih) n hn
lemma lB (s:W) {n:W}
 (hn:E n O):E (aT s n) (fC n):=
 bE (k:=1) (P:=fun p x=>E (aT (p 0) x) (fC x))
  (au (e9 (ad 0).wk J) (oJ J)) (fun _=>s)
  (by rw [jB];exact nu bt)
  (fun k hko ih=>by
   rw [eI s hko,k5 hko,bh]
   have hp:=dw hko
   have hs:=bO s hko
   have hlt:=dF hs hp hp ih
   split_ifs
   · exact hlt
   · rcases kv hs hp with h | e
     · exact (aw (dA hp hp)).1 _ _ h hlt
     · rwa [e]) n hn
lemma kD {s a b:W}
 (ha:E a O) (hb:E b O) (hle:E a b∨a=b)
 (hbound : ∀ k,E k s→E k a):aT s b=aT s a:=by
 let _:=ha
 refine (bE (k:=2)
  (P:=fun p x=>(E (p 1) x∨p 1=x)→aT (p 0) x=aT (p 0) (p 1))
  (((au (ad 1).wk J).or (cW (ad 1).wk J)).imp
   (cW (e9 (ad 0).wk J) (e9 (ad 0).wk (ad 1).wk)))
  ![s,a] (fun h=>h.elim (fun h'=>(aJ _ h').elim) (fun e=>e ▸ rfl))
  (fun k hko ih h=>h.elim
   (fun hlt=>by
    have hk : ¬ E k s:=fun hks=>
     (ap.1 hlt).elim (fun hak=>ij (hbound k hks) hak)
      (fun e=>b7 k (e ▸ hbound k hks))
    have i2:aT s k=aT s a:=ih (ap.1 hlt)
    exact (eI s hko).trans ((if_neg hk).trans i2))
   (fun e=>e ▸ rfl)) b hb) hle
lemma f6 {s:W}
 (hsub : ∀ k,E k s→E k O) (hfin:bN s):
 ∃ b,E b O ∧ ∀ k,E k s→E k b:=by
 by_contra hnot
 let bad:=eV (k:=0) (P:=fun _ u => ¬ ∃ b,E b O ∧ ∀ k,E k u→E k b)
  (cL ((au J aS).and
   (cq ((au J J.wk.wk).imp (au J J.wk))))).not
  default (bA s)
 obtain ⟨m,hm,hmin⟩:=hfin bad ⟨fun t ht=>aZ.1 ((af _ _ _ t).1 ht).1,
  s,(af _ _ _ s).2 ⟨aZ.2 fun _ h=>h,hnot⟩⟩
 obtain ⟨hms,hmbad⟩:=(af _ _ _ m).1 hm
 by_cases hme : ∃ a,E a m
 · obtain ⟨a,ha⟩:=hme
   let m':=dT m (j8 a)
   have hgood : ∃ b,E b O ∧ ∀ k,E k m'→E k b:=Classical.not_not.1 fun hn=>by
    have heq:=hmin m' ((af _ _ _ m').2
     ⟨aZ.2 fun u hu=>aZ.1 hms u (bi.1 hu).1,hn⟩)
     (fun u hu=>(bi.1 hu).1)
    exact (bi.1 (heq.symm ▸ ha)).2 (cA.2 rfl)
   obtain ⟨b,hbo,hb⟩:=hgood
   have hao:E a O:=hsub a (aZ.1 hms a ha)
   rcases de.2 b (am a) hbo (ae hao) with hlt | heq | hgt
   · exact hmbad ⟨am a,ae hao,fun k hk=>by
      by_cases hka:k=a
      · exact hka ▸ ap.2 (Or.inr rfl)
      · exact (aw (ae hao)).1 _ _
         (hb k (bi.2 ⟨hk,fun h=>hka (cA.1 h)⟩)) hlt⟩
   · exact hmbad ⟨b,hbo,fun k hk=>by
      by_cases hka:k=a
      · rw [heq,hka];exact ap.2 (Or.inr rfl)
      · exact hb k (bi.2 ⟨hk,fun h=>hka (cA.1 h)⟩)⟩
   · exact hmbad ⟨b,hbo,fun k hk=>by
      by_cases hka:k=a
      · subst hka;exact (aw hbo).1 _ _ (ap.2 (Or.inr rfl)) hgt
      · exact hb k (bi.2 ⟨hk,fun h=>hka (cA.1 h)⟩)⟩
 · exact hmbad ⟨ay,bt,fun k hk=>(hme ⟨k,hk⟩).elim⟩
def fD (s:W):W:=
 if h : ∃ b,E b O ∧ ∀ k,E k s→E k b then aT s (choose h)
 else ay
lemma iV {s b:W}
 (hbo:E b O) (hb : ∀ k,E k s→E k b):fD s=aT s b:=by
 have hex : ∃ b',E b' O ∧ ∀ k,E k s→E k b':=⟨b,hbo,hb⟩
 obtain ⟨hco,hc⟩:=choose_spec hex
 rw [fD,dif_pos hex]
 rcases de.2 b (choose hex) hbo hco with h | h | h
 · exact kD hbo hco (Or.inl h) hb
 · rw [h]
 · exact (kD hco hbo (Or.inl h) hc).symm
lemma qb {k:ℕ} {S:cZ k} (hS:ab k S):
 ab k (fun v=>fD (S v)):=by
 have hbd : ∀ {m:ℕ} {Sm Bm:cZ m},ab m Sm→ab m Bm→
  aR m (fun v=>E (Bm v) O ∧ ∀ x,E x (Sm v)→E x (Bm v)):=fun hs hb=>
  (au hb aS).and (cq ((au J hs.wk).imp (au J hb.wk)))
 exact bo
  ((cL ((hbd hS.wk.wk J).and (cW J.wk (e9 hS.wk.wk J)))).or
   ((cL (hbd hS.wk.wk J)).not.and (cW J dS)))
  fun _ _ _ v y=>by
   by_cases h : ∃ b,E b O ∧ ∀ x,E x (S v)→E x b
   · rcases h with ⟨b,hbo,hb⟩
     exact ⟨fun hor=>hor.elim (fun ⟨b',⟨hbo',hb'⟩,hy⟩=>
      hy.trans (iV hbo' hb').symm) (fun ⟨hn,_⟩=>(hn ⟨b,hbo,hb⟩).elim),
      fun hy=>Or.inl ⟨b,⟨hbo,hb⟩,hy.trans (iV hbo hb)⟩⟩
   · rw [fD,dif_neg h]
     exact ⟨fun hor=>hor.elim (fun ⟨b,hb,_⟩=>(h ⟨b,hb⟩).elim) And.right,
      fun hy=>Or.inr ⟨h,hy⟩⟩
lemma mV {s:W}
 (hsub : ∀ k,E k s→E k O) (hfin:bN s):E (fD s) O:=by
 obtain ⟨b,hbo,hb⟩:=f6 hsub hfin
 rw [iV hbo hb];exact bO s hbo
lemma pa {s m:W}
 (hsub : ∀ k,E k s→E k O) (hfin:bN s) (hm:E m s):
 E m (fD s):=by
 obtain ⟨b,hbo,hb⟩:=f6 hsub hfin
 rw [iV hbo hb]
 have hmo:=hsub m hm
 have h1:E m (fC m):=qa hmo
 have hle:E (fC m) (aT s (am m))∨fC m=aT s (am m):=by
  rw [eI s hmo,if_pos hm]
  have hsm:=bO s hmo
  have hpm:=dw hmo
  by_cases h0:aT s m=ay
  · rw [h0]
    have hz : ∀ x,E x O→dE ay x=x:=
     bE (k:=0) (P:=fun _ x=>dE ay x=x)
      (cW (kC dS J) J) (default:Fin 0→W) (eR ay)
      (fun k hko ih=>by
       have ih':dE ay k=k:=ih
       change dE ay (am k)=am k
       rw [gh ay hko,ih'])
    exact Or.inr (hz (fC m) hpm).symm
  · have hpos:E ay (aT s m):=
     (jc (aw hsm)).resolve_left h0
    have hz : ∀ x,E x O→dE ay x=x:=
     bE (k:=0) (P:=fun _ x=>dE ay x=x)
      (cW (kC dS J) J) (default:Fin 0→W) (eR ay)
      (fun k hko ih=>by
       have ih':dE ay k=k:=ih
       change dE ay (am k)=am k
       rw [gh ay hko,ih'])
    exact Or.inl (by
     have hlt2:=dF bt hsm hpm hpos
     have hze:dE ay (fC m)=fC m:=hz (fC m) hpm
     rwa [hze] at hlt2)
 have hmono : ∀ n,E n O→(E (am m) n∨am m=n)→
  E (aT s (am m)) (aT s n)∨
   aT s (am m)=aT s n:=
  bE (k:=2)
   (P:=fun p x=>(E (am (p 1)) x∨am (p 1)=x)→
    E (aT (p 0) (am (p 1))) (aT (p 0) x)∨
     aT (p 0) (am (p 1))=aT (p 0) x)
   (((au (bM (ad 1).wk) J).or (cW (bM (ad 1).wk) J)).imp
    ((au (e9 (ad 0).wk (bM (ad 1).wk)) (e9 (ad 0).wk J)).or
     (cW (e9 (ad 0).wk (bM (ad 1).wk)) (e9 (ad 0).wk J))))
   ![s,m] (fun h=>h.elim (fun h'=>(aJ _ h').elim)
    (fun e=>(eH _ e).elim))
   (fun k hko ih h=>h.elim (fun hlt=>by
    have prev:=ih (ap.1 hlt)
    change E (aT s (am m)) (aT s (am k))∨aT s (am m)=aT s (am k);rw [eI s hko];split_ifs
    · rcases kv (bO s hko) (dw hko) with h2 | e2
      · exact Or.inl (prev.elim
         (fun h1=>(aw (dA (bO s hko)
          (dw hko))).1 _ _ h1 h2) (fun e1=>e1 ▸ h2))
      · rwa [← e2]
    · exact prev) (fun e=>Or.inr (e ▸ rfl)))
 have h2:=hmono b hbo (cN (aw hmo) (aw hbo) (hb m hm))
 have h1':E m (aT s (am m)):=hle.elim
  (fun h=>(aw (bO s (ae hmo))).1 _ _ h1 h)
  (fun e=>e ▸ h1)
 exact h2.elim (fun h=>(aw (bO s hbo)).1 _ _ h1' h) (· ▸ h1')
lemma ln {s₁ s₂:W}:
 ∀ {n:W},E n O→aT s₁ n=aT s₂ n→
  ∀ k,E k n→(E k s₁↔E k s₂):=fun {n} hn=>
 bE (k:=2)
  (P:=fun p x=>aT (p 0) x=aT (p 1) x→
   ∀ k,E k x→(E k (p 0)↔E k (p 1)))
  ((cW (e9 (ad 0).wk J) (e9 (ad 1).wk J)).imp
   (cq ((au J J.wk).imp
    ((au J (ad 0).wk.wk).iff (au J (ad 1).wk.wk)))))
  ![s₁,s₂] (fun _ k hk=>(aJ k hk).elim)
  (fun m hmo ih heq=>by
   change aT s₁ (am m)=aT s₂ (am m) at heq;rw [eI s₁ hmo,eI s₂ hmo] at heq
   have hiff:E m s₁↔E m s₂:=by
    have absurd_lt : ∀ a b:W,E a s₁ → ¬ E b s₂→a=m→b=m→
     dE (aT s₁ m) (fC m)=aT s₂ m→False:=by
     intro _ _ _ _ _ _ e
     have hlt:=lB s₂ hmo
     have hpm:=dw hmo
     have hsm:=bO s₁ hmo
     have hge:E (fC m) (dE (aT s₁ m) (fC m))∨
      fC m=dE (aT s₁ m) (fC m):=by
      have hz:dE ay (fC m)=fC m:=
       bE (k:=0) (P:=fun _ x=>dE ay x=x)
        (cW (kC dS J) J) (default:Fin 0→W) (eR ay)
        (fun k hko i2=>by
         have i2':dE ay k=k:=i2
         change dE ay (am k)=am k
         rw [gh ay hko,i2']) (fC m) hpm
      rcases jc (aw hsm) with h0 | hpos
      · exact Or.inr (by rw [h0,hz])
      · exact Or.inl (by
         have hlt0:=dF bt hsm hpm hpos
         rwa [hz] at hlt0)
     rw [e] at hge
     exact hge.elim (fun h=>ij hlt h) (fun h=>b7 _ (h ▸ hlt))
    by_cases h1:E m s₁ <;> by_cases h2:E m s₂
    · exact ⟨fun _=>h2,fun _=>h1⟩
    · rw [if_pos h1,if_neg h2] at heq
      exact (absurd_lt m m h1 h2 rfl rfl heq).elim
    · rw [if_neg h1,if_pos h2] at heq
      have hlt:=lB s₁ hmo
      have hpm:=dw hmo
      have hsm:=bO s₂ hmo
      have hz:dE ay (fC m)=fC m:=
       bE (k:=0) (P:=fun _ x=>dE ay x=x)
        (cW (kC dS J) J) default (eR _)
        (fun k hko i2=>by rw [gh _ hko,i2]) _ hpm
      rcases jc (aw hsm) with h0 | hpos
      · rw [h0,hz] at heq;exact (b7 _ (heq ▸ hlt)).elim
      · have hge:=dF bt hsm hpm hpos
        rw [hz,← heq] at hge;exact (ij hlt hge).elim
    · exact ⟨fun h=>(h1 h).elim,fun h=>(h2 h).elim⟩
   have hsame:aT s₁ m=aT s₂ m:=by
    by_cases h1:E m s₁
    · have h2:=hiff.1 h1
      rw [if_pos h1,if_pos h2] at heq
      rcases de.2 (aT s₁ m) (aT s₂ m)
       (bO s₁ hmo) (bO s₂ hmo) with h | h | h
      · exact (b7 _ (heq ▸ dF (bO s₁ hmo)
         (bO s₂ hmo) (dw hmo) h)).elim
      · exact h
      · exact (b7 _ (heq.symm ▸ dF (bO s₂ hmo)
         (bO s₁ hmo) (dw hmo) h)).elim
    · have h2 : ¬ E m s₂:=fun h=>h1 (hiff.2 h)
      rwa [if_neg h1,if_neg h2] at heq
   intro k hk
   exact (ap.1 hk).elim (ih hsame k) (fun e=>e ▸ hiff)) n hn
lemma oR {s₁ s₂:W}
 (hs₁ : ∀ k,E k s₁→E k O) (hf₁:bN s₁)
 (hs₂ : ∀ k,E k s₂→E k O) (hf₂:bN s₂)
 (heq:fD s₁=fD s₂):s₁=s₂:=by
 obtain ⟨b₁,hb₁o,hb₁⟩:=f6 hs₁ hf₁
 obtain ⟨b₂,hb₂o,hb₂⟩:=f6 hs₂ hf₂
 let b:=gJ b₁ b₂
 have hbo:E b O∧(∀ k,E k s₁→E k b)∧(∀ k,E k s₂→E k b):=by
  rcases de.2 b₁ b₂ hb₁o hb₂o with h | h | h
  · have eb:b=b₂:=bX fun x=>eY.trans
     ⟨fun hx=>hx.elim (fun h1=>(aw hb₂o).1 _ _ h1 h) id,Or.inr⟩
    exact ⟨eb ▸ hb₂o,fun k hk=>eb ▸ (aw hb₂o).1 _ _ (hb₁ k hk) h,
     fun k hk=>eb ▸ hb₂ k hk⟩
  · have eb:b=b₁:=bX fun x=>eY.trans
     ⟨fun hx=>hx.elim id (h ▸ id),Or.inl⟩
    exact ⟨eb ▸ hb₁o,fun k hk=>eb ▸ hb₁ k hk,fun k hk=>eb ▸ h ▸ hb₂ k hk⟩
  · have eb:b=b₁:=bX fun x=>eY.trans
     ⟨fun hx=>hx.elim id (fun h2=>(aw hb₁o).1 _ _ h2 h),Or.inl⟩
    exact ⟨eb ▸ hb₁o,fun k hk=>eb ▸ hb₁ k hk,
     fun k hk=>eb ▸ (aw hb₁o).1 _ _ (hb₂ k hk) h⟩
 rw [iV hbo.1 hbo.2.1,iV hbo.1 hbo.2.2] at heq
 exact bX fun k=>
  ⟨fun hk=>(ln hbo.1 heq k (hbo.2.1 k hk)).1 hk,
   fun hk=>(ln hbo.1 heq k (hbo.2.2 k hk)).2 hk⟩
def nf (α f:W):W:=
 d6 (gR (k:=1) (F:=fun p β=>bA (aC (p 0) β))
  (gM (cD (ad 0).wk J)) (fun _=>f) α)
lemma pu:ab 2 (fun u=>nf (u 1) (u 0)):=
 ku (bo (cq ((au J J.wk).iff
  (cL ((au J (ad 4)).and (cW J.wk (gM (cD (ad 3) J)))))))
  fun _ _ _ u _=>
   let hm:=fun y=>bd (k:=1) (F:=fun p β=>bA (aC (p 0) β))
    (gM (cD (ad 0).wk J)) (fun _=>u 0) (u 1) y
   ⟨fun h=>bX fun y=>
    ⟨fun hy=>(hm y).2 ((h y).1 hy),fun hy=>(h y).2 ((hm y).1 hy)⟩,
    fun hy y=>by rw [hy];exact hm y⟩)
def bb (α:W):W:=
 fQ (k:=0) (G:=fun _ α f=>nf α f) pu default α
lemma k6 {k:ℕ} {A:cZ k} (hA:ab k A):ab k (fun v=>bb (A v)):=by
 have h0:ab 1 (fun u=>bb (u 0)):=g6 (k:=0) (G:=fun _ α f=>nf α f) pu
 exact bo (cL (hA.wk.and
  ((h0.reindex (Fin.cases 1 (fun _=>0))).of_iff fun _ _ _ _=>Iff.rfl)))
  fun _ _ _ v y=>⟨fun ⟨a,ha,hy⟩=>by change a=A v at ha;change y=bb a at hy;rw [hy,ha],
   fun hy=>⟨A v,rfl,hy⟩⟩
lemma fm {α x:W} (hα:bU α):
 E x (bb α) ↔ ∃ β,E β α ∧ ∀ u,E u x→E u (bb β):=by
 rw [bb,k4 pu default hα,nf,bG]
 refine ⟨fun ⟨p,hp,hxp⟩ => ?_,fun ⟨β,hβ,hsub⟩ => ?_⟩
 · obtain ⟨β,hβ,rfl⟩:=(bd _ _ α p).1 hp
   rw [bw _ default hβ,aZ] at hxp
   exact ⟨β,hβ,hxp⟩
 · refine ⟨bA (bb β),(bd _ _ α _).2 ⟨β,hβ,?_⟩,aZ.2 hsub⟩
   rw [bw _ default hβ];rfl
lemma pb:
 bb (ay:W)=ay:=
 bX fun x=>⟨fun hx=>let ⟨_,h,_⟩:=(fm iT).1 hx
  (aJ _ h).elim,fun hx=>(aJ x hx).elim⟩
lemma fq {α β x:W}
 (hβ:bU β) (hαβ:E α β) (hx:E x (bb α)):E x (bb β):=by
 obtain ⟨γ,hγ,hsub⟩:=(fm (d8 hβ hαβ)).1 hx
 exact (fm hβ).2 ⟨γ,hβ.1 γ α hγ hαβ,hsub⟩
lemma fg {α x:W}
 (hα:bU α):E x (bb (am α)) ↔ ∀ u,E u x→E u (bb α):=
 (fm (cO hα)).trans
  ⟨fun ⟨_,hβ,hsub⟩ u hu=>(ap.1 hβ).elim
   (fun h=>fq hα h (hsub u hu)) (fun e=>e ▸ hsub u hu),
   fun hsub=>⟨α,ap.2 (Or.inr rfl),hsub⟩⟩
lemma je {α x:W}
 (hα:lz α):E x (bb α) ↔ ∃ β,E β α∧E x (bb β):=
 (fm hα.1).trans
  ⟨fun ⟨β,hβ,hsub⟩=>⟨am β,hα.2.2 β hβ,
   (fg (d8 hα.1 hβ)).2 hsub⟩,
   fun ⟨δ,hδ,hx⟩=>⟨δ,hδ,fun u hu=>by
    obtain ⟨γ,hγ,hs⟩:=(fm (d8 hα.1 hδ)).1 hx
    exact fq (d8 hα.1 hδ) hγ (hs u hu)⟩⟩
lemma jM {α:W} (hα:bU α):
 mg (bb α):=fun a b hab hb=>by
 obtain ⟨β,hβ,hsub⟩:=(fm hα).1 hb
 exact fq hα hβ (hsub a hab)
def qF (x:W):W:=
 d6 (gR (k:=1)
  (F:=fun p n=>d9 (k:=1) (B:=fun q=>q 0) (ad 0)
   (S:=fun _ _ r=>d6 r) (ku (ad 0)) p n)
  (jF (ad 0) (ku (ad 0))) (fun _=>x) O)
lemma qn {u x:W} (hu:E u x):
 E u (qF x):=
 bG.2 ⟨x,(bd _ (fun _=>x) O x).2
  ⟨ay,bt,(eG (k:=1) (B:=fun q=>q 0) (ad 0)
   (S:=fun _ _ r=>d6 r) (ku (ad 0)) (fun _=>x)).symm⟩,hu⟩
lemma pc (x:W):mg (qF x):=by
 intro a b hab hb
 obtain ⟨t,ht,hbt⟩:=bG.1 hb
 obtain ⟨n,hno,rfl⟩:=(bd _ _ O t).1 ht
 exact bG.2 ⟨_,(bd _ _ O _).2 ⟨am n,ae hno,rfl⟩,
  (dz _ _ _ hno).symm ▸ bG.2 ⟨b,hbt,hab⟩⟩
lemma ou (x:W):
 ∃ α,bU α∧E x (bb (am α)):=by
 have hall : ∀ y,E y (dJ x (qF x)) → ∃ α,bU α∧E y (bb α):=by
  intro y hy
  by_contra hnot
  let bad:=eV (k:=0) (P:=fun _ z => ¬ ∃ α,bU α∧E z (bb α))
   (cL ((kd J).and (au J.wk (k6 J)))).not
   default (dJ x (qF x))
  obtain ⟨m,hm,hmin⟩:=eZ bad ⟨y,(af _ _ _ y).2 ⟨hy,hnot⟩⟩
  obtain ⟨hmt,hmbad⟩:=(af _ _ _ m).1 hm
  have hprev : ∀ u,E u m → ∃! α,bU α∧E u (bb α)∧
   ∀ β,E β α → ¬ E u (bb β):=by
   intro u hu
   have hut:E u (dJ x (qF x)):=bc.2 <| Or.inl <|
    (bc.1 hmt).elim (fun h=>pc x u m hu h) (fun e=>qn (e ▸ hu))
   obtain ⟨α0,hα0,hu0⟩:=Classical.not_not.1 fun hn=>
    hmin u ((af _ _ _ u).2 ⟨hut,hn⟩) hu
   let S:=eV (k:=1) (P:=fun p β=>E (p 0) (bb β))
    (au (ad 0).wk (k6 J)) (fun _=>u) (am α0)
   obtain ⟨μ,hμ,hμmin⟩:=eZ S
    ⟨α0,(af _ _ _ α0).2 ⟨ap.2 (Or.inr rfl),hu0⟩⟩
   obtain ⟨hμα,huμ⟩:=(af _ _ _ μ).1 hμ
   have hμo:=d8 (cO hα0) hμα
   refine ⟨μ,⟨hμo,huμ,fun β hβ h'=>hμmin β ((af _ _ _ β).2
    ⟨(cO hα0).1 β μ hβ hμα,h'⟩) hβ⟩,fun ν ⟨hνo,huν,hνmin⟩ => ?_⟩
   rcases cg hνo hμo with h | h | h
   · exact (hμmin ν ((af _ _ _ ν).2 ⟨(cO hα0).1 ν μ h hμα,huν⟩) h).elim
   · exact h
   · exact (hνmin μ h huμ).elim
  obtain ⟨ords,hords⟩:=gN (k:=0)
   (R:=fun _ u α=>bU α∧E u (bb α) ∧ ∀ β,E β α → ¬ E u (bb β))
   ((kd (ad 1)).and ((au (ad 0) (k6 (ad 1))).and
    (cq ((au J (ad 2)).imp (au (ad 1) (k6 J)).not))))
   default (fun _ _ _ h1 h2=>(cg h1.1 h2.1).elim
    (fun h=>(h2.2.2 _ h h1.2.1).elim)
    (fun h=>h.elim id fun h'=>(h1.2.2 _ h' h2.2.1).elim)) m
  have hso:bU (d6 ords):=kN fun α hα=>by
   obtain ⟨_,_,h,_⟩:=(hords α).1 hα;exact h
  refine hmbad ⟨am (d6 ords),cO hso,(fg hso).2 fun u hu => ?_⟩
  obtain ⟨α,hα,_⟩:=hprev u hu
  have hαm:E α ords:=(hords α).2 ⟨u,hu,hα⟩
  have hsub : ∀ z,E z α→E z (d6 ords):=fun z hz=>bG.2 ⟨α,hαm,hz⟩
  exact ((jK hα.1 hso).1 hsub).elim (fun h=>fq hso h hα.2.1)
   (fun e=>e ▸ hα.2.1)
 obtain ⟨α,hα,hx⟩:=hall x (bc.2 (Or.inr rfl))
 exact ⟨α,hα,fq (cO hα) (ap.2 (Or.inr rfl)) hx⟩
lemma n9 {P:W→Prop} {α β:W}
 (hα:bU α∧P α ∧ ∀ γ,E γ α → ¬ P γ)
 (hβ:bU β∧P β ∧ ∀ γ,E γ β → ¬ P γ):α=β:=by
 rcases cg hα.1 hβ.1 with h | h | h
 · exact (hβ.2.2 α h hα.2.1).elim
 · exact h
 · exact (hα.2.2 β h hβ.2.1).elim
lemma k7 (x:W):
 ∃ α,bU α∧E x (bb (am α)) ∧ ∀ β,E β α → ¬ E x (bb (am β)):=by
 obtain ⟨α0,hα0,hx0⟩:=ou x
 let S:=eV (k:=1) (P:=fun p β=>E (p 0) (bb (am β)))
  (au (ad 0).wk (k6 (bM J))) (fun _=>x) (am α0)
 obtain ⟨α,hα,hmin⟩:=eZ S
  ⟨α0,(af _ _ _ α0).2 ⟨ap.2 (Or.inr rfl),hx0⟩⟩
 obtain ⟨hαs,hxα⟩:=(af _ _ _ α).1 hα
 exact ⟨α,d8 (cO hα0) hαs,hxα,
  fun β hβ h=>hmin β ((af _ _ _ β).2 ⟨(cO hα0).1 β α hβ hαs,h⟩) hβ⟩
def dU (x:W):W:=
 choose (k7 x)
lemma eA (x:W):
 bU (dU x)∧E x (bb (am (dU x)))∧
  ∀ β,E β (dU x) → ¬ E x (bb (am β)):=
 choose_spec (k7 x)
lemma k8 {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>dU (F v)):=
 bo ((kd J).and ((au hF.wk (k6 (bM J))).and
  (cq ((au J J.wk).imp (au hF.wk.wk (k6 (bM J))).not))))
  fun _ _ _ v _=>⟨fun hy=>n9 (P:=fun α=>E (F v) (bb (am α))) hy (eA (F v)),
   fun hy=>hy ▸ eA (F v)⟩
lemma jN {x α:W} (hα:bU α):
 E (dU x) α↔E x (bb α):=by
 refine ⟨fun h => ?_,fun h => ?_⟩
 · rcases cN (eA x).1 hα h with hs | es
   · exact fq hα hs (eA x).2.1
   · exact es ▸ (eA x).2.1
 · obtain ⟨β,hβ,hsub⟩:=(fm hα).1 h
   have hxb:E x (bb (am β)):=(fg (d8 hα hβ)).2 hsub
   rcases cg (eA x).1 (d8 hα hβ) with hlt | heq | hgt
   · exact hα.1 _ β hlt hβ
   · exact heq ▸ hβ
   · exact ((eA x).2.2 β hgt hxb).elim
lemma l3 {u x:W}
 (hu:E u x):E (dU u) (dU x):=
 (jN (eA x).1).2 (((fg (eA x).1).1 (eA x).2.1) u hu)
def jC:W:=
 bb O
lemma qG {k:ℕ}:ab k (fun _=>jC):=k6 aS
lemma kf {x:W}:
 E x jC↔E (dU x) O:=(jN de).symm
lemma jf {u x:W}
 (hu:E u x) (hx:E x jC):E u jC:=jM de u x hu hx
lemma lQ {n:W}
 (hn:E n O):bN (bb n):=
 bE (k:=0) (P:=fun _ n=>bN (bb n)) (kc (k6 J))
  (default:Fin 0→W)
  (by rw [pb];exact fS)
  (fun k hko ih=>by
   have hpow : ∀ z:W,bN z→bN (bA z):=by
    intro z hz;by_contra hnot
    let bad:=eV (k:=0) (P:=fun _ u => ¬ bN (bA u))
     (kc (gM J)).not default (bA z)
    obtain ⟨m,hm,hmin⟩:=hz bad
     ⟨fun t ht=>aZ.1 ((af _ _ _ t).1 ht).1,
      z,(af _ _ _ z).2 ⟨aZ.2 fun _ h=>h,hnot⟩⟩
    obtain ⟨hmz,hmbad⟩:=(af _ _ _ m).1 hm
    by_cases hme : ∃ a,E a m
    · obtain ⟨a,ha⟩:=hme
      let m':=dT m (j8 a)
      have hpm':bN (bA m'):=Classical.not_not.1 fun hn=>by
       have heq:=hmin m' ((af _ _ _ m').2
        ⟨aZ.2 fun u hu=>aZ.1 hmz u (bi.1 hu).1,hn⟩)
        (fun u hu=>(bi.1 hu).1)
       exact (bi.1 (heq.symm ▸ ha)).2 (cA.2 rfl)
      let img:=gR (k:=1) (F:=fun p s=>dJ (p 0) s)
       (lP (ad 0).wk J) (fun _=>a) (bA m')
      let hinsF:ab 2 (fun u=>dJ (tail u 0) (u 0)):=
       lP (ad 0).wk J
      have himg:bN img:=g9
       (dy (k:=1) (F:=fun p s=>dJ (p 0) s) hinsF (fun _=>a) (bA m'))
       hpm' fun y=>(bd (k:=1) (F:=fun p s=>dJ (p 0) s) hinsF (fun _=>a)
        (bA m') y).trans (exists_congr fun s=>and_congr_right fun hs=>by
         rw [bw (k:=1) (F:=fun p s=>dJ (p 0) s) hinsF (fun _=>a) hs])
      have hsub : ∀ s,E s (bA m)→E s (gJ (bA m') img):=fun s hs=>by
       rw [eY]
       by_cases has:E a s
       · refine Or.inr ((bd _ _ _ s).2 ⟨dT s (j8 a),aZ.2 fun u hu=>
          bi.2 ⟨aZ.1 hs u (bi.1 hu).1,(bi.1 hu).2⟩,
          bX fun u=>⟨fun hu=>bc.2 (by
           by_cases hua:u=a
           · exact Or.inr hua
           · exact Or.inl (bi.2 ⟨hu,fun h=>hua (cA.1 h)⟩)),
           fun hu=>(bc.1 hu).elim
            (fun h=>(bi.1 h).1) (fun e=>e ▸ has)⟩⟩)
       · exact Or.inl (aZ.2 fun u hu=>bi.2
          ⟨aZ.1 hs u hu,fun h=>has ((cA.1 h) ▸ hu)⟩)
      exact hmbad (ll (jJ hpm' himg) hsub)
    · have heq:bA m=j8 ay:=bX fun s=>aZ.trans
       ⟨fun hs=>cA.2 (bX fun u=>
        ⟨fun hu=>(hme ⟨u,hs u hu⟩).elim,fun hu=>(aJ u hu).elim⟩),
        fun hs u hu=>(aJ u ((cA.1 hs) ▸ hu)).elim⟩
      have:j8 (ay:W)=dJ ay ay:=bX fun u=>
       cA.trans (bc.trans
        ⟨fun h=>h.elim (fun h'=>(aJ u h').elim) id,Or.inr⟩).symm
      exact hmbad (heq ▸ this ▸ gf fS)
   have heq:bb (am k)=bA (bb k):=
    bX fun x=>(fg (aw hko)).trans aZ.symm
   exact heq ▸ hpow _ ih) n hn
lemma iH {x:W} (hx:E x jC):
 bN x:=by
 obtain ⟨n,hno,hxn⟩:=(je mP).1 hx
 exact ll (lQ hno) fun u hu=>
  jM (aw hno) u x hu hxn
lemma ik {x:W}
 (hsub : ∀ u,E u x→E u jC) (hfin:bN x):E x jC:=by
 let rs:=gR (k:=0) (F:=fun _ u=>dU u) (k8 J) default x
 have hrsfin:bN rs:=g9
  (dy (k:=0) (F:=fun _ u=>dU u) (k8 J) default x) hfin
  fun y=>(bd (k:=0) (F:=fun _ u=>dU u) (k8 J) default x y).trans
   (exists_congr fun u=>and_congr_right fun hu=>by
    rw [bw (k:=0) (F:=fun _ u=>dU u) (k8 J) default hu])
 obtain ⟨b,hbo,hb⟩:=f6 (fun r hr=>by
  obtain ⟨u,hu,rfl⟩:=(bd _ default x r).1 hr
  exact kf.1 (hsub u hu)) hrsfin
 exact (je mP).2 ⟨am b,ae hbo,
  (fg (aw hbo)).2 fun u hu=>
   (jN (aw hbo)).1 (hb _ ((bd _ default x _).2 ⟨u,hu,rfl⟩))⟩
lemma iI:E (ay:W) jC:=
 ik (fun u hu=>(aJ u hu).elim) fS
lemma jO {a x:W}
 (ha:E a jC) (hx:E x jC):E (dJ a x) jC:=
 ik (fun _ hu=>(bc.1 hu).elim (fun h=>jf h hx) (· ▸ ha))
  (gf (iH hx))
lemma kO {a b:W}
 (ha:E a jC) (hb:E b jC):E (js a b) jC:=by
 have heq:js a b=dJ b (dJ a ay):=bX fun z=>by
  simp only [cv,bc]
  exact ⟨fun h=>h.elim (Or.inl ∘ Or.inr) Or.inr,
   fun h=>h.elim (fun h'=>Or.inl (h'.resolve_left (aJ z))) Or.inr⟩
 exact heq ▸ jO hb (jO ha iI)
lemma nK {a:W} (ha:E a jC):
 E (j8 a) jC:=kO ha ha
lemma bx {a b:W}
 (ha:E a jC) (hb:E b jC):E (aP a b) jC:=
 kO (nK ha) (kO ha hb)
lemma aN {n:W} (hn:E n O):
 E n jC:=
 bE (k:=0) (P:=fun _ n=>E n jC) (au J qG) default
  iI (fun _ _ ih=>jO ih ih) n hn
lemma qc {x y:W}
 (hx:E x jC) (hy:E y jC):E (gJ x y) jC:=
 ik (fun _ hu=>(eY.1 hu).elim (fun h=>jf h hx)
  (fun h=>jf h hy)) (jJ (iH hx) (iH hy))
lemma nL {f A B:W}
 (hf:bs f A B) (hA:E A jC) (hB : ∀ b,E b B→E b jC):E f jC:=by
 have hsub : ∀ p,E p f→E p jC:=fun p hp=>by
  obtain ⟨a,b,rfl⟩:=hf.1.1.1 p hp
  exact bx (jf ((hf.1.2 a).2 ⟨b,hp⟩) hA) (hB b (hf.2 a b hp))
 have hfin:bN f:=g9
  (dy (k:=1) (F:=fun p a=>aP a (aC (p 0) a))
   (b5 J (cD (ad 0).wk J)) (fun _=>f) A) (iH hA)
  fun p=>⟨fun hp=>by
   obtain ⟨a,b,rfl⟩:=hf.1.1.1 p hp
   have ha:=(hf.1.2 a).2 ⟨b,hp⟩
   refine ⟨a,ha,?_⟩
   rw [bw _ _ ha,fx hf.1.1 hp],
   fun ⟨a,ha,ep⟩=>by
    rw [ep,bw _ _ ha];exact db hf.1 ha⟩
 exact ik hsub hfin
lemma oK:ab 2 (fun q=>aC (aC (tail q 0) (dU (q 0))) (q 0)):=
 cD (cD (ad 0).wk (k8 J)) J
def kw (f s:W):W:=
 gR (k:=1) (F:=fun q u=>aC (aC (q 0) (dU u)) u) oK (fun _=>f) s
lemma qo:ab 2 (fun p=>kw (tail p 0) (p 0)):=
 bo (cq ((au J J.wk).iff (cL ((au J (ad 3)).and
  (cW (ad 1) (cD (cD (ad 4) (k8 J)) J))))))
  fun _ _ _ p _=>
   let hm:=fun y=>bd (k:=1) (F:=fun q u=>aC (aC (q 0) (dU u)) u)
    oK (fun _=>tail p 0) (p 0) y
   ⟨fun h=>bX fun y=>
    ⟨fun hy=>(hm y).2 ((h y).1 hy),fun hy=>(h y).2 ((hm y).1 hy)⟩,
    fun hy y=>by rw [hy];exact hm y⟩
lemma nw:ab 2 (fun p=>fD (kw (tail p 0) (p 0))):=
 qb qo
def fY (α f:W):W:=
 gK (k:=1) (F:=fun p s=>fD (kw (p 0) s))
  nw (fun _=>f) (bb (am α))
lemma iJ:ab 2 (fun u=>fY (u 1) (u 0)):=by
 have hout:aR 6 (fun w=>w 0=fD (kw (w 4) (w 1))):=
  (nw.reindex (Fin.cases (0:Fin 6) (Fin.cases 1 (fun _=>4)))).of_iff
   fun _ _ _ w=>by dsimp [tail];exact Iff.rfl
 exact bo (cq ((au J J.wk).iff (cL ((au J (k6 (bM (ad 4)))).and
  (cL (hout.and (cW (ad 2) (b5 (ad 1) J))))))))
  fun _ _ _ u y=>
   let hm:=fun p=>gr (k:=1) (F:=fun q s=>fD (kw (q 0) s))
    nw (fun _=>u 0) (bb (am (u 1))) p
   ⟨fun h=>bX fun p=>
    ⟨fun hp=>let ⟨s,hs,v,hv,ep⟩:=(h p).1 hp
     let hv':v=fD (kw (u 0) s):=hv
     (hm p).2 ⟨s,hs,(ep:p=aP s v).trans (congrArg (aP s) hv')⟩,
     fun hp=>let ⟨s,hs,ep⟩:=(hm p).1 hp
      (h p).2 ⟨s,hs,fD (kw (u 0) s),rfl,ep⟩⟩,
    fun hy p=>⟨fun hp=>by
     have hp':E p (fY (u 1) (u 0)):=(hy:y=fY (u 1) (u 0)) ▸ hp
     obtain ⟨s,hs,ep⟩:=(hm p).1 hp'
     exact ⟨s,hs,fD (kw (u 0) s),rfl,ep⟩,
     fun ⟨s,hs,v,hv,ep⟩=>by
      have hv':v=fD (kw (u 0) s):=hv
      have hp':E p (fY (u 1) (u 0)):=
       (hm p).2 ⟨s,hs,(ep:p=aP s v).trans (congrArg (aP s) hv')⟩
      rwa [hy]⟩⟩
def bu (s:W):W:=
 aC (fQ (k:=0) (G:=fun _ α f=>fY α f) iJ default (dU s)) s
lemma gC {k:ℕ} {S:cZ k} (hS:ab k S):ab k (fun v=>bu (S v)):=by
 have hl:ab 1 (fun u=>
  fQ (k:=0) (G:=fun _ α f=>fY α f) iJ default (u 0)):=
  g6 (k:=0) (G:=fun _ α f=>fY α f) iJ
 have hlr:ab k (fun v=>
  fQ (k:=0) (G:=fun _ α f=>fY α f) iJ default (dU (S v))):=
  bo (cL ((k8 hS).wk.and
   ((hl.reindex (Fin.cases 1 (fun _=>0))).of_iff fun _ _ _ _=>Iff.rfl)))
   fun _ _ _ v y=>⟨fun ⟨r,hr,hy⟩=>by
    have er:r=dU (S v):=hr
    have ey:y=fQ (k:=0) (G:=fun _ α f=>fY α f) iJ default r:=hy
    rw [ey,er],
    fun hy=>⟨dU (S v),rfl,hy⟩⟩
 exact cD hlr hS
lemma kP (s:W):
 bu s=fD (gR (k:=0) (F:=fun _ u=>bu u) (gC J) default s):=by
 have hr:=eA s
 rw [bu,k4 iJ default hr.1,fY,bw _ _ hr.2.1]
 congr 1;apply bX;intro y
 rw [kw,bd,bd]
 refine exists_congr fun u=>and_congr_right fun hu => ?_
 rw [bw _ default (l3 hu)];rfl
lemma bP {s:W} (hs:E s jC):
 E (bu s) O:=by
 have hstrong : ∀ n,E n O → ∀ x,E (dU x) n→E (bu x) O:=
  bE (k:=0) (P:=fun _ n => ∀ x,E (dU x) n→E (bu x) O)
   (cq ((au (k8 J) J.wk).imp (au (gC J) aS))) (default:Fin 0→W)
   (fun _ h=>(aJ _ h).elim)
   (fun m hmo ih x hrx=>by
    have hrx':E (dU x) (am m):=hrx
    rcases ap.1 hrx' with hlt | heq
    · exact ih x hlt
    · have hxhf:E x jC:=kf.2 (heq ▸ hmo)
      rw [kP x]
      refine mV (fun k hk => ?_)
       (g9 (dy (k:=0) (F:=fun _ u=>bu u) (gC J) default x)
        (iH hxhf) fun y=>
        (bd (k:=0) (F:=fun _ u=>bu u) (gC J) default x y).trans
         (exists_congr fun u=>and_congr_right fun hu=>by
          rw [bw (k:=0) (F:=fun _ u=>bu u) (gC J) default hu]))
      obtain ⟨u,hu,rfl⟩:=(bd (k:=0) (F:=fun _ z=>bu z) (gC J) default x k).1 hk
      exact ih u (heq ▸ l3 hu))
 exact hstrong (am (dU s)) (ae (kf.1 hs)) s
  (ap.2 (Or.inr rfl))
lemma kg {s:W} (hs:E s jC):
 (∀ k,E k (gR (k:=0) (F:=fun _ u=>bu u) (gC J) default s)→E k O)∧
 bN (gR (k:=0) (F:=fun _ u=>bu u) (gC J) default s):=
 ⟨fun k hk=>by
  obtain ⟨u,hu,rfl⟩:=(bd _ default s k).1 hk
  exact bP (jf hu hs),
  g9 (dy (k:=0) (F:=fun _ u=>bu u) (gC J) default s)
   (iH hs) fun y=>
   (bd (k:=0) (F:=fun _ u=>bu u) (gC J) default s y).trans
    (exists_congr fun u=>and_congr_right fun hu=>by
     rw [bw (k:=0) (F:=fun _ u=>bu u) (gC J) default hu])⟩
lemma gF {s u:W}
 (hs:E s jC) (hu:E u s):E (bu u) (bu s):=by
 obtain ⟨hsub,hfin⟩:=kg hs
 rw [kP s];exact pa hsub hfin ((bd _ default s _).2 ⟨u,hu,rfl⟩)
lemma mh {s₁ s₂:W}
 (h₁:E s₁ jC) (h₂:E s₂ jC) (heq:bu s₁=bu s₂):s₁=s₂:=by
 have hstrong : ∀ n,E n O → ∀ a b,E a jC→E b jC→
  E (bu a) n→bu a=bu b→a=b:=
  bE (k:=0)
   (P:=fun _ n => ∀ a b,E a jC→E b jC→E (bu a) n→bu a=bu b→a=b)
   (cq (cq ((au J.wk qG).imp ((au J qG).imp
    ((au (gC J.wk) J.wk.wk).imp
     ((cW (gC J.wk) (gC J)).imp (cW J.wk J))))))) (default:Fin 0→W)
   (fun _ _ _ _ h=>(aJ _ h).elim)
   (fun m _ ih a b ha hb hlt hab=>by
    have hlt0:E (bu a) (am m):=hlt
    rcases ap.1 hlt0 with hlt' | hkm
    · exact ih a b ha hb hlt' hab
    · obtain ⟨sa,fa⟩:=kg ha
      obtain ⟨sb,fb⟩:=kg hb
      rw [kP a,kP b] at hab
      have himg:=oR sa fa sb fb hab
      apply bX;intro u;constructor <;> intro hu
      · have hm:E (bu u) (gR (k:=0) (F:=fun _ z=>bu z) (gC J) default b):=
         himg ▸ (bd _ default a _).2 ⟨u,hu,rfl⟩
        obtain ⟨v,hv,huv⟩:=(bd (k:=0) (F:=fun _ z=>bu z) (gC J) default b (bu u)).1 hm
        have hlt2:E (bu u) m:=hkm ▸ gF ha hu
        rwa [ih u v (jf hu ha) (jf hv hb) hlt2 huv]
      · have hm:E (bu u) (gR (k:=0) (F:=fun _ z=>bu z) (gC J) default a):=
         himg.symm ▸ (bd _ default b _).2 ⟨u,hu,rfl⟩
        obtain ⟨v,hv,huv⟩:=(bd (k:=0) (F:=fun _ z=>bu z) (gC J) default a (bu u)).1 hm
        have hlt2:E (bu v) m:=hkm ▸ gF ha hv
        rwa [← ih v u (jf hv ha) (jf hu hb) hlt2 huv.symm])
 exact hstrong (am (bu s₁)) (ae (bP h₁)) s₁ s₂ h₁ h₂
  (ap.2 (Or.inr rfl)) heq
def ci
 (l:List W):W:=
 l.foldr dJ ay
lemma bq {z:W}:
 ∀ {l:List W},E z (ci l)↔z∈l
 | []=>⟨fun h=>(aJ z h).elim,fun h=>nomatch h⟩
 | a :: _=>bc.trans ⟨fun h=>h.elim (List.mem_cons_of_mem a ∘ bq.1)
  (fun e=>e ▸ List.mem_cons_self),
  fun h=>(List.mem_cons.1 h).elim Or.inr (Or.inl ∘ bq.2)⟩
lemma mK:
 ∀ l:List W,bN (ci l)
 | []=>fS
 | _ :: l=>gf (mK l)
lemma jP:
 ∀ {l:List W},(∀ x∈l,E x jC)→E (ci l) jC
 | [],_=>iI
 | a :: _,h=>jO (h a List.mem_cons_self)
  (jP fun x hx=>h x (List.mem_cons_of_mem a hx))
lemma kM (S:Finset ℕ):
 ∀ b:ℕ,aT (ci (S.toList.map (H (W:=W)))) (H b)=
  H ((Finset.range b).sum fun j=>if j∈S then 2 ^ j else 0)
 | 0=>jB _
 | b+1=>by
  rw [H,eI _ (ac b),kM S b,
   Finset.sum_range_succ]
  have hmem:E (H b:W) (ci (S.toList.map H))↔b∈S:=by
   rw [bq,List.mem_map]
   exact ⟨fun ⟨j,hj,e⟩=>aK e ▸ Finset.mem_toList.1 hj,
    fun hb=>⟨b,Finset.mem_toList.2 hb,rfl⟩⟩
  by_cases hb:b∈S
  · rw [if_pos (hmem.2 hb),if_pos hb,o9,ke]
  · rw [if_neg (fun h=>hb (hmem.1 h)),if_neg hb,Nat.add_zero]
lemma mi (S:Finset ℕ):
 fD (ci (S.toList.map (H (W:=W))))=
  H (S.sum fun j=>2 ^ j):=by
 let b:ℕ:=S.sup id+1
 have hbound : ∀ k,E k (ci (S.toList.map (H (W:=W))))→E k (H b):=by
  intro k hk
  obtain ⟨j,hj,rfl⟩:=List.mem_map.1 (bq.1 hk)
  exact cB (Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_toList.1 hj)))
 rw [iV (ac b) hbound,kM S b]
 congr 1
 rw [← Finset.sum_filter]
 refine Finset.sum_congr (Finset.ext fun j => ?_) (fun _ _=>rfl)
 simp only [Finset.mem_filter,Finset.mem_range]
 exact ⟨And.right,fun hj=>⟨Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj),hj⟩⟩
def kh (m:ℕ):Finset ℕ:=
 (Finset.range m).filter (fun j=>m.testBit j=true)
lemma kQ {m j:ℕ} (hj:j∈kh m):j < m:=
 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
lemma ov : ∀ m:ℕ,(kh m).sum (fun j=>2 ^ j)=m:=by
 intro m
 induction m using Nat.binaryRec with
 | zero=>simp [kh]
 | bit b k ih=>
  have hsum : ∀ N:ℕ,(2 * k+b.toNat < 2 ^ N)→
   ((Finset.range N).filter (fun j=>(Nat.bit b k).testBit j=true)).sum (2 ^ ·)=
    Nat.bit b k:=by
   intro N hN
   cases N with
   | zero=>
    cases b
    · have hk:k=0:=by simp at hN;omega
      subst hk;simp [Nat.bit]
    · simp at hN
   | succ N=>
    rw [Finset.sum_filter,Finset.sum_range_succ']
    simp only [Nat.testBit_bit_succ,Nat.testBit_bit_zero,Nat.pow_succ',Nat.pow_zero]
    have hmul:(Finset.range N).sum (fun j=>if k.testBit j=true then 2 * 2 ^ j else 0)=
     2 * (Finset.range N).sum (fun j=>if k.testBit j=true then 2 ^ j else 0):=by
     clear * -
     induction N with
     | zero=>simp
     | succ N ihN=>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.mul_add,ihN];split_ifs <;> omega
    rw [hmul]
    have hsub:(Finset.range N).sum (fun j=>if k.testBit j=true then 2 ^ j else 0)=
     (kh k).sum (2 ^ ·):=by
     rw [← Finset.sum_filter]
     refine Finset.sum_congr (Finset.ext fun j => ?_) (fun _ _=>rfl)
     simp only [kh,Finset.mem_filter,Finset.mem_range]
     refine ⟨fun ⟨_,ht⟩=>⟨?_,ht⟩,fun ⟨_,ht⟩=>⟨?_,ht⟩⟩
     · by_contra hge
       have h0:k < 2 ^ j:=Nat.lt_of_le_of_lt (Nat.le_of_not_lt hge) Nat.lt_two_pow_self
       simp [Nat.testBit_lt_two_pow h0] at ht
     · by_contra hge
       have hk2:k < 2 ^ N:=by
        have:2 * k+b.toNat < 2 * 2 ^ N:=by rwa [Nat.pow_succ'] at *
        cases b <;> simp at this <;> omega
       have h0:k < 2 ^ j:=Nat.lt_of_lt_of_le hk2 (Nat.pow_le_pow_right (by omega) (by omega))
       simp [Nat.testBit_lt_two_pow h0] at ht
    rw [hsub,ih]
    cases b <;> simp [Nat.bit]
  have hlt:2 * k+b.toNat < 2 ^ (Nat.bit b k):=by
   have heq:2 * k+b.toNat=Nat.bit b k:=by cases b <;> simp [Nat.bit]
   rw [heq];exact Nat.lt_two_pow_self
  exact hsum (Nat.bit b k) hlt
def mj (m:ℕ):W:=
 ci ((kh m).attach.toList.map fun j=>mj j.1)
termination_by m
decreasing_by exact kQ j.2
lemma ml (m:ℕ):
 E (mj m:W) jC:=by
 rw [mj]
 refine jP fun x hx => ?_
 obtain ⟨j,_,rfl⟩:=List.mem_map.1 hx
 have _:j.1 < m:=kQ j.2
 exact ml j.1
termination_by m
lemma mm (m:ℕ):
 bu (mj m:W)=H m:=by
 have hrepl:gR (k:=0) (F:=fun _ u=>bu u) (gC J) default (mj m:W)=
  ci ((kh m).toList.map (H (W:=W))):=by
  apply bX;intro y
  rw [bd,bq,List.mem_map,mj]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨j,_,rfl⟩:=List.mem_map.1 (bq.1 hu)
    have _:j.1 < m:=kQ j.2
    exact ⟨j.1,Finset.mem_toList.2 j.2,(mm j.1).symm⟩
  · rintro ⟨j,hj,rfl⟩
    have hjm:=Finset.mem_toList.1 hj
    have _:j < m:=kQ hjm
    refine ⟨mj j,bq.2 (List.mem_map.2
     ⟨⟨j,hjm⟩,Finset.mem_toList.2 (Finset.mem_attach _ _),rfl⟩),(mm j).symm⟩
 rw [kP,hrepl,mi,ov]
termination_by m
lemma oS {s:W} {M:ℕ}
 (hs:E s jC) (hlt:E (bu s) (H M)):
 ∃ m < M,s=mj m∧bu s=H m:=by
 obtain ⟨m,hm,heq⟩:=bl.1 hlt
 exact ⟨m,hm,mh hs (ml m) (heq.trans (mm m).symm),heq⟩
def gG (R A:W):Prop:=
 (∀ x,E x A → ¬ E (aP x x) R)∧
 (∀ x y z,E x A→E y A→E z A→E (aP x y) R→E (aP y z) R→E (aP x z) R)∧
 (∀ x y,E x A→E y A→E (aP x y) R∨x=y∨E (aP y x) R)∧
 (∀ S,E S (bA A)→(∃ x,E x S) → ∃ m,E m S ∧ ∀ x,E x S → ¬ E (aP x m) R)
lemma mc (A:W):
 ∃ R:W,gG R A∧
  ∀ x y,E x A→E y A→E (dU x) (dU y)→E (aP x y) R:=by
 obtain ⟨c,_,hc⟩:=lk A
 let iM : ∀ {W':Type} [setLang.Structure W'] [W' ⊨ zfcTheory],W'→W':=fun f=>
  gR (k:=0) (F:=fun _ p=>jI p) (mT J) default f
 have dRng : ∀ {m:ℕ} (Fm:cZ m),ab m Fm→ab m (fun v=>iM (Fm v)):=
  fun Fm hF=>bo (cq ((au J J.wk).iff
   (cL ((au J hF.wk.wk.wk).and (cW J.wk (mT J))))))
   fun _ _ _ v _=>
    let hm:=fun y=>bd (k:=0) (F:=fun _ p=>jI p) (mT J) default (Fm v) y
    ⟨fun h=>bX fun y=>
     ⟨fun hy=>let ⟨p,hp,ep⟩:=(h y).1 hy;(hm y).2 ⟨p,hp,ep⟩,
      fun hy=>let ⟨p,hp,ep⟩:=(hm y).1 hy;(h y).2 ⟨p,hp,ep⟩⟩,
     fun hy y=>by rw [hy];exact hm y⟩
 let sentinel:=A
 have hnotA : ¬ E sentinel A:=b7 A
 let hstep:ab 5 (fun u=>
  if ∃ x,E x (dT (tail (tail u) 0) (iM (u 0)))
  then aC (tail (tail u) 1) (dT (tail (tail u) 0) (iM (u 0)))
  else tail (tail u) 2):=
  kb (cL (au J (n8 (ad 2).wk (dRng _ (ad 0).wk))))
   (cD (ad 3) (n8 (ad 2) (dRng _ (ad 0)))) (ad 4)
 let enumA:W→W:=fQ (k:=3)
  (G:=fun p _ f=>if ∃ x,E x (dT (p 0) (iM f))
   then aC (p 1) (dT (p 0) (iM f)) else p 2)
  hstep ![A,c,sentinel]
 have enum_eq : ∀ α,bU α→enumA α=
  if ∃ x,E x (dT A (iM (gK (g6 hstep) ![A,c,sentinel] α)))
  then aC c (dT A (iM (gK (g6 hstep) ![A,c,sentinel] α))) else sentinel:=
  fun α hα=>k4 hstep ![A,c,sentinel] hα
 have mem_rng_lam : ∀ α y,(E y (iM (gK (g6 hstep) ![A,c,sentinel] α))↔
  ∃ β,E β α∧y=enumA β):=fun α y=>
  (bd _ default _ y).trans
   ⟨fun ⟨p,hp,ep⟩=>by
    obtain ⟨β,hβ,rfl⟩:=(gr (g6 hstep) ![A,c,sentinel] α p).1 hp
    exact ⟨β,hβ,ep.trans (fR _ _)⟩,
    fun ⟨β,hβ,ey⟩=>⟨aP β (enumA β),
     (gr (g6 hstep) ![A,c,sentinel] α _).2 ⟨β,hβ,rfl⟩,
     ey.trans (fR _ _).symm⟩⟩
 have enum_inj : ∀ α β,bU α→bU β→E α β→E (enumA β) A→enumA α≠enumA β:=by
  intro α β _ hβ hαβ hβA heq
  have hβA':=(enum_eq β hβ) ▸ hβA
  split_ifs at hβA' with hne
  · have hmem:=hc _ (aZ.2 fun u hu=>(bi.1 hu).1) hne
    have heq':enumA β=enumA α:=heq.symm
    rw [enum_eq β hβ,if_pos hne] at heq'
    exact (bi.1 hmem).2 ((mem_rng_lam β _).2 ⟨α,hαβ,heq'⟩)
  · exact hnotA hβA'
 have hsurj : ∀ x,E x A → ∃ α,bU α∧enumA α=x:=by
  by_contra hnot
  have hex : ∃ x,E x A ∧ ∀ α,bU α→enumA α≠x:=by
   by_contra h;exact hnot fun x hx=>Classical.not_not.1 fun hn=>
    h ⟨x,hx,fun α hα e=>hn ⟨α,hα,e⟩⟩
  obtain ⟨x0,hx0,hmiss⟩:=hex
  have hallA : ∀ α,bU α→E (enumA α) A:=fun α hα=>by
   have hne : ∃ z,E z (dT A (iM (gK (g6 hstep) ![A,c,sentinel] α))):=
    ⟨x0,bi.2 ⟨hx0,fun hr=>by
     obtain ⟨β,hβ,e⟩:=(mem_rng_lam α x0).1 hr
     exact hmiss β (d8 hα hβ) e.symm⟩⟩
   rw [enum_eq α hα,if_pos hne]
   exact (bi.1 (hc _ (aZ.2 fun u hu=>(bi.1 hu).1) hne)).1
  have hR:aR 5 (fun u=>bU (u 1)∧
   u 0=fQ (k:=3)
    (G:=fun p _ f=>if ∃ x,E x (dT (p 0) (iM f))
     then aC (p 1) (dT (p 0) (iM f)) else p 2)
    hstep (tail (tail u)) (u 1)):=
   (kd (ad 1)).and ((g6 hstep).reindex
    (Fin.cases 0 (Fin.cases 1 (fun r=>r.succ.succ))) |>.of_iff fun _ _ _ _=>Iff.rfl)
  obtain ⟨B,hB⟩:=gN (k:=3)
   (R:=fun p x α=>bU α∧
    x=fQ (G:=fun q _ f=>if ∃ z,E z (dT (q 0) (iM f))
     then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep p α)
   hR ![A,c,sentinel]
   (fun _ α₁ α₂ h1 h2=>by
    rcases cg h1.1 h2.1 with h | h | h
    · exact (enum_inj α₁ α₂ h1.1 h2.1 h (hallA α₂ h2.1) (h1.2.symm.trans h2.2)).elim
    · exact h
    · exact (enum_inj α₂ α₁ h2.1 h1.1 h (hallA α₁ h1.1) (h2.2.symm.trans h1.2)).elim) A
  let θ:=d6 B
  have hθ:bU θ:=kN fun α hα=>((hB α).1 hα).choose_spec.2.1
  have hsθ:E (am θ) B:=(hB (am θ)).2
   ⟨enumA (am θ),hallA (am θ) (cO hθ),cO hθ,rfl⟩
  exact b7 θ (bG.2 ⟨am θ,hsθ,ap.2 (Or.inr rfl)⟩)
 have huniqIdx : ∀ x,E x A → ∃! α,bU α∧enumA α=x:=fun x hx=>by
  obtain ⟨α,hα,e⟩:=hsurj x hx
  refine ⟨α,⟨hα,e⟩,fun β ⟨hβ,e'⟩ => ?_⟩
  rcases cg hβ hα with h | h | h
  · exact (enum_inj β α hβ hα h (e ▸ hx) (e'.trans e.symm)).elim
  · exact h
  · exact (enum_inj α β hα hβ h (e' ▸ hx) (e.trans e'.symm)).elim
 let idxOf:W→W:=fun x=>if h:E x A then choose (huniqIdx x h) else ay
 have idx_spec : ∀ x,E x A→bU (idxOf x)∧enumA (idxOf x)=x:=fun x hx=>by
  simp only [idxOf,dif_pos hx];exact (choose_spec (huniqIdx x hx)).1
 have idx_inj : ∀ x y,E x A→E y A→idxOf x=idxOf y→x=y:=fun x y hx hy e=>
  (idx_spec x hx).2.symm.trans (e ▸ (idx_spec y hy).2)
 have hRpred:aR 4 (fun u => ∃ p1 p2,u 0=aP p1 p2∧
  (E (dU p1) (dU p2)∨(dU p1=dU p2∧
   ∃ α β,bU α∧bU β∧
    p1=fQ (G:=fun q _ f=>if ∃ z,E z (dT (q 0) (iM f))
     then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep (tail u) α∧
    p2=fQ (G:=fun q _ f=>if ∃ z,E z (dT (q 0) (iM f))
     then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep (tail u) β∧
    E α β))):=
  cL (cL ((cW (ad 2) (b5 (ad 1) (ad 0))).and
   ((au (k8 (ad 1)) (k8 (ad 0))).or
    ((cW (k8 (ad 1)) (k8 (ad 0))).and
     (cL (cL ((kd (ad 1)).and ((kd (ad 0)).and
      ((((g6 hstep).reindex
       (Fin.cases 3 (Fin.cases 1 (fun r=>r.succ.succ.succ.succ.succ)))).of_iff
       fun _ _ _ _=>Iff.rfl).and
       ((((g6 hstep).reindex
        (Fin.cases 2 (Fin.cases 0 (fun r=>r.succ.succ.succ.succ.succ)))).of_iff
        fun _ _ _ _=>Iff.rfl).and (au (ad 1) (ad 0))))))))))))
 let R:=eV (k:=3)
  (P:=fun p z => ∃ p1 p2,z=aP p1 p2∧
   (E (dU p1) (dU p2)∨(dU p1=dU p2∧
    ∃ α β,bU α∧bU β∧
     p1=fQ (G:=fun q _ f=>if ∃ w,E w (dT (q 0) (iM f))
      then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep p α∧
     p2=fQ (G:=fun q _ f=>if ∃ w,E w (dT (q 0) (iM f))
      then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep p β∧E α β)))
  hRpred ![A,c,sentinel] (iR A A)
 have memR : ∀ x y,E x A→E y A→(E (aP x y) R↔
  E (dU x) (dU y)∨(dU x=dU y∧E (idxOf x) (idxOf y))):=by
  intro x y hx hy
  rw [af]
  refine ⟨fun ⟨_,p1,p2,ep,h⟩ => ?_,fun h=>⟨dc.2 ⟨x,y,hx,hy,rfl⟩,
   x,y,rfl,h.imp_right fun ⟨hr,hi⟩=>⟨hr,idxOf x,idxOf y,(idx_spec x hx).1,
    (idx_spec y hy).1,(idx_spec x hx).2.symm,(idx_spec y hy).2.symm,hi⟩⟩⟩
  rcases aD ep with ⟨rfl,rfl⟩
  refine h.imp_right fun ⟨hr,α,β,hα,hβ,e1,e2,hlt⟩=>⟨hr,?_⟩
  have ea:α=choose (huniqIdx x hx):=
   (choose_spec (huniqIdx x hx)).2 α ⟨hα,e1.symm⟩
  have eb:β=choose (huniqIdx y hy):=
   (choose_spec (huniqIdx y hy)).2 β ⟨hβ,e2.symm⟩
  simp only [idxOf,dif_pos hx,dif_pos hy,← ea,← eb];exact hlt
 refine ⟨R,⟨fun x hx h => ?_,fun x y z hx hy hz h1 h2 => ?_,fun x y hx hy => ?_,
  fun S hSA hSne => ?_⟩,fun x y hx hy hr=>(memR x y hx hy).2 (Or.inl hr)⟩
 · rcases (memR x x hx hx).1 h with hr | ⟨_,hi⟩
   · exact b7 _ hr
   · exact b7 _ hi
 · rw [memR x y hx hy] at h1;rw [memR y z hy hz] at h2;rw [memR x z hx hz]
   rcases h1 with r1 | ⟨e1,i1⟩ <;> rcases h2 with r2 | ⟨e2,i2⟩
   · exact Or.inl ((eA z).1.1 _ _ r1 r2)
   · exact Or.inl (e2 ▸ r1)
   · exact Or.inl (e1 ▸ r2)
   · exact Or.inr ⟨e1.trans e2,(idx_spec z hz).1.1 _ _ i1 i2⟩
 · rcases cg (eA x).1 (eA y).1 with hr | hr | hr
   · exact Or.inl ((memR x y hx hy).2 (Or.inl hr))
   · rcases cg (idx_spec x hx).1 (idx_spec y hy).1 with hi | hi | hi
     · exact Or.inl ((memR x y hx hy).2 (Or.inr ⟨hr,hi⟩))
     · exact Or.inr (Or.inl (idx_inj x y hx hy hi))
     · exact Or.inr (Or.inr ((memR y x hy hx).2 (Or.inr ⟨hr.symm,hi⟩)))
   · exact Or.inr (Or.inr ((memR y x hy hx).2 (Or.inl hr)))
 · have hsub : ∀ x,E x S→E x A:=aZ.1 hSA
   let rs:=gR (k:=0) (F:=fun _ x=>dU x) (k8 J) default S
   obtain ⟨x0,hx0⟩:=hSne
   obtain ⟨r0,hr0,hrmin⟩:=eZ rs
    ⟨dU x0,(bd _ default S _).2 ⟨x0,hx0,rfl⟩⟩
   obtain ⟨x1,hx1,rfl⟩:=(bd _ default S r0).1 hr0
   let S1:=eV (k:=1) (P:=fun p x=>dU x=p 0)
    (cW (k8 J) (ad 0).wk) (fun _=>dU x1) S
   have hidxR:aR 5 (fun u=>E (u 0) (tail (tail u) 0)∧bU (u 1)∧
    u 0=fQ (G:=fun q _ f=>if ∃ w,E w (dT (q 0) (iM f))
     then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep (tail (tail u)) (u 1)):=
    (au (ad 0) (ad 2)).and ((kd (ad 1)).and (((g6 hstep).reindex
     (Fin.cases 0 (Fin.cases 1 (fun r=>r.succ.succ)))).of_iff fun _ _ _ _=>Iff.rfl))
   obtain ⟨idxs,hidxs⟩:=gN (k:=3)
    (R:=fun p x α=>E x (p 0)∧bU α∧
     x=fQ (G:=fun q _ f=>if ∃ w,E w (dT (q 0) (iM f))
      then aC (q 1) (dT (q 0) (iM f)) else q 2) hstep p α)
    hidxR ![A,c,sentinel]
    (fun x α₁ α₂ ⟨hxA,o1,e1⟩ ⟨_,o2,e2⟩=>by
     have e1':x=enumA α₁:=e1
     have e2':x=enumA α₂:=e2
     rcases cg o1 o2 with h | h | h
     · exact (enum_inj α₁ α₂ o1 o2 h (e2' ▸ hxA) (e1'.symm.trans e2')).elim
     · exact h
     · exact (enum_inj α₂ α₁ o2 o1 h (e1' ▸ hxA) (e2'.symm.trans e1')).elim) S1
   obtain ⟨αm,hαm,hαmin⟩:=eZ idxs
    ⟨idxOf x1,(hidxs _).2 ⟨x1,(af _ _ S x1).2 ⟨hx1,rfl⟩,hsub x1 hx1,
     (idx_spec x1 (hsub x1 hx1)).1,(idx_spec x1 (hsub x1 hx1)).2.symm⟩⟩
   obtain ⟨m,hmS1,_,hαmo,em⟩:=(hidxs αm).1 hαm
   obtain ⟨hmS,hmr⟩:=(af _ _ S m).1 hmS1
   have hαeq:αm=idxOf m:=by
    have:=(choose_spec (huniqIdx m (hsub m hmS))).2 αm ⟨hαmo,em.symm⟩
    simpa only [idxOf,dif_pos (hsub m hmS)] using this
   refine ⟨m,hmS,fun x hxS hlt => ?_⟩
   rcases (memR x m (hsub x hxS) (hsub m hmS)).1 hlt with hr | ⟨hr,hi⟩
   · have hmr':dU m=dU x1:=hmr
     exact hrmin (dU x) ((bd _ default S _).2 ⟨x,hxS,rfl⟩) (hmr' ▸ hr)
   · exact hαmin (idxOf x) ((hidxs _).2 ⟨x,(af _ _ S x).2 ⟨hxS,hr.trans hmr⟩,
      hsub x hxS,(idx_spec x (hsub x hxS)).1,(idx_spec x (hsub x hxS)).2.symm⟩) (hαeq ▸ hi)
end
lemma cC {k:ℕ}
 {F : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→W}
 (hF:ab (k+1) (fun u=>F (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) (A B:W)
 (hcod : ∀ a,E a A→E (F params a) B):
 bs (gK hF params A) A B:=
 ⟨dy hF params A,fun a b hp=>by
  obtain ⟨a',ha',ep⟩:=(gr hF params A _).1 hp
  rcases aD ep with ⟨rfl,rfl⟩;exact hcod a ha'⟩
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
def iM (f:W):W:=
 gR (k:=0) (F:=fun _ p=>jI p) (mT J) default f
lemma jQ {f g A B:W}
 (hf:eF f A) (hg:eF g B) (hAB:A=B)
 (h : ∀ x,E x A→aC f x=aC g x):f=g:=by
 subst hAB;apply bX;intro p;constructor <;> intro hp
 · obtain ⟨a,b,rfl⟩:=hf.1.1 p hp
   have ha:=(hf.2 a).2 ⟨b,hp⟩
   rw [← fx hf.1 hp,h a ha];exact db hg ha
 · obtain ⟨a,b,rfl⟩:=hg.1.1 p hp
   have ha:=(hg.2 a).2 ⟨b,hp⟩
   rw [← fx hg.1 hp,← h a ha];exact db hf ha
lemma qd {k:ℕ} {F:cZ k} (hF:ab k F):ab k (fun v=>iM (F v)):=
 bo (cq ((au J J.wk).iff
  (cL ((au J hF.wk.wk.wk).and (cW J.wk (mT J))))))
  fun _ _ _ v _=>
   let hm:=fun y=>bd (k:=0) (F:=fun _ p=>jI p) (mT J) default (F v) y
   ⟨fun h=>bX fun y=>⟨fun hy=>(hm y).2 ((h y).1 hy),fun hy=>(h y).2 ((hm y).1 hy)⟩,
    fun hy y=>by rw [hy];exact hm y⟩
lemma k9 {f A y:W}
 (hf:eF f A):E y (iM f) ↔ ∃ x,E (aP x y) f:=
 ⟨fun h=>by
  obtain ⟨p,hp,rfl⟩:=(bd (mT J) default f y).1 h
  obtain ⟨x,z,rfl⟩:=hf.1.1 p hp
  rw [fR];exact ⟨x,hp⟩,
  fun ⟨x,hp⟩=>(bd (mT J) default f y).2 ⟨aP x y,hp,(fR x y).symm⟩⟩
end
def jp {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (_:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W):W:=
 if h : ∃! x,P params x then choose h else ay
lemma mI {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W)
 (h : ∃! x,P params x):P params (jp hP params):=by
 simp only [jp,dif_pos h];exact (choose_spec h).1
lemma kR {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W) {a:W}
 (ha:P params a) (hu : ∀ y,P params y→y=a):jp hP params=a:=
 hu _ (mI hP params ⟨a,ha,hu⟩)
lemma ow {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0))):
 ab k (fun v=>jp hP v):=by
 have hP1:aR (k+2) (fun w=>P (tail (tail w)) (w 0)):=
  hP.reindex (Fin.cases 0 (fun i=>i.succ.succ))
 have huniq:aR (k+1) (fun u=>P (tail u) (u 0)∧
  ∀ z,P (tail u) z→z=u 0):=
  hP.and (cq (hP1.imp (cW J J.wk)))
 have hexu:aR k (fun v => ∃ x,P v x ∧ ∀ z,P v z→z=x):=cL huniq
 exact bo (huniq.or (hexu.not.wk.and (cW J dS))) fun _ _ _ v y=>by
  by_cases h : ∃! x,P v x
  · rcases h with ⟨x0,hx0,hu0⟩
    rw [kR hP v hx0 hu0]
    exact ⟨fun hor=>hor.elim (fun ⟨hy,_⟩=>hu0 y hy)
     (fun ⟨hn,_⟩=>(hn ⟨x0,hx0,hu0⟩).elim),
     fun hy=>Or.inl (hy ▸ ⟨hx0,hu0⟩)⟩
  · have hne : ¬ ∃ x,P v x ∧ ∀ z,P v z→z=x:=h
    simp only [jp,dif_neg h]
    exact ⟨fun hor=>hor.elim (fun hy=>(hne ⟨y,hy⟩).elim) And.right,
     fun hy=>Or.inr ⟨hne,hy⟩⟩
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma gH {a b:W}
 (ha:E a jC) (hb:E b jC):E (bu a) (bu (aP a b)):=
 (aw (bP (bx ha hb))).1 _ _
  (gF (nK ha) (cA.2 rfl))
  (gF (bx ha hb) (cv.2 (Or.inl rfl)))
lemma cK {a b:W}
 (ha:E a jC) (hb:E b jC):E (bu b) (bu (aP a b)):=
 (aw (bP (bx ha hb))).1 _ _
  (gF (kO ha hb) (cv.2 (Or.inr rfl)))
  (gF (bx ha hb) (cv.2 (Or.inr rfl)))
lemma aO {a b c:W}
 (hc:E c O) (h1:E a b) (h2:E b c):E a c:=
 (aw hc).1 a b h1 h2
def d7 (a b:W):W:=
 if E a b then b else a
lemma pN {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>d7 (A v) (B v)):=kb (au hA hB) hB hA
lemma dQ {a b:W}
 (ha:E a O) (hb:E b O):E (d7 a b) O:=by
 unfold d7;split_ifs <;> assumption
lemma gn {u a b:W}
 (hb:E b O) (hu:E u a):E u (d7 a b):=by
 unfold d7;split_ifs with h
 · exact aO hb hu h
 · exact hu
lemma fr {u a b:W}
 (ha:E a O) (hb:E b O) (hu:E u b):E u (d7 a b):=by
 unfold d7;split_ifs with h
 · exact hu
 · rcases cg (aw ha) (aw hb) with h' | rfl | h'
   · exact (h h').elim
   · exact hu
   · exact aO ha hu h'
lemma pw {m:W} (hm:E m O):
 E m (bh m)∨m=bh m:=
 bE (k:=0) (P:=fun _ m=>E m (bh m)∨m=bh m)
  ((au J (dK J)).or (cW J (dK J))) (default:Fin 0→W)
  (Or.inr jL.symm)
  (fun k hko ih=>by
   rw [nc hko]
   have ih':E k (bh k)∨k=bh k:=ih
   refine Or.inl (ap.2 ?_)
   rcases ih' with h | e
   · exact Or.inl ((cN (aw hko)
      (aw (bR hko)) h).elim
      (fun h'=>aO (ae (bR hko)) h'
       (ap.2 (Or.inr rfl))) (fun es=>es ▸ ap.2 (Or.inr rfl)))
   · exact Or.inr (congrArg am e)) m hm
lemma ng {u m:W}
 (hm:E m O) (hu:E u m):E u (am (bh m)):=
 aO (ae (bR hm)) hu (ap.2 (pw hm))
lemma lR {n:W}
 (hn:E n O):
 ∀ f,bs f n O → ∃ b,E b O ∧ ∀ r,E r n→E (aC f r) b:=
 bE (k:=0)
  (P:=fun _ n => ∀ f,bs f n O→
   ∃ b,E b O ∧ ∀ r,E r n→E (aC f r) b)
  (cq ((gu J J.wk aS).imp (cL ((au J aS).and
   (cq ((au J (ad 3)).imp (au (cD (ad 2) J) (ad 1))))))))
  (default:Fin 0→W)
  (fun _ _=>⟨ay,bt,fun _ hr=>(aJ _ hr).elim⟩)
  (fun k _ ih f hf=>by
   have hfk:bs (gK (k:=1) (F:=fun p r=>aC (p 0) r)
    (cD (ad 0).wk J) (fun _=>f) k) k O:=
    cC (k:=1) (F:=fun p r=>aC (p 0) r) (cD (ad 0).wk J)
     (fun _=>f) k O fun r hr=>bV hf (ap.2 (Or.inl hr))
   obtain ⟨b0,hb0,hlt0⟩:=ih _ hfk
   have hvk:E (aC f k) O:=bV hf (ap.2 (Or.inr rfl))
   refine ⟨d7 b0 (am (aC f k)),
    dQ hb0 (ae hvk),fun r hr => ?_⟩
   rcases ap.1 hr with hrk | rfl
   · have h1:=hlt0 r hrk
     rw [bw (k:=1) (F:=fun p z=>aC (p 0) z) (cD (ad 0).wk J)
      (fun _=>f) hrk] at h1
     exact gn (ae hvk) h1
   · exact fr hb0 (ae hvk) (ap.2 (Or.inr rfl))) n hn
def cr:W:=
 aP (H 0) ay
def bz (φ ψ:W):W:=
 aP (H 1) (aP φ ψ)
def bJ (v φ:W):W:=
 aP (H 2) (aP v φ)
def hH (u v:W):W:=
 aP (H 3) (aP u v)
def bn (u v:W):W:=
 aP (H 4) (aP u v)
def fh (u:W):W:=
 aP (H 5) u
def dd (n i g u:W):W:=
 aP (H 6) (aP (aP n i) (aP g u))
def fZ (φ:W):W:=
 bz φ cr
def px (φ ψ:W):W:=
 bz (fZ φ) ψ
def e7 (φ ψ:W):W:=
 fZ (bz φ (fZ ψ))
def j9 (φ ψ:W):W:=
 e7 (bz φ ψ) (bz ψ φ)
def ka (v φ:W):W:=
 fZ (bJ v (fZ φ))
lemma iW {k:ℕ}:ab k (fun _=>cr):=b5 (bm 0) dS
lemma d2 {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>bz (A v) (B v)):=b5 (bm 1) (b5 hA hB)
lemma eU {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>bJ (A v) (B v)):=b5 (bm 2) (b5 hA hB)
lemma mW {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>hH (A v) (B v)):=b5 (bm 3) (b5 hA hB)
lemma h9 {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>bn (A v) (B v)):=b5 (bm 4) (b5 hA hB)
lemma kJ {k:ℕ} {A:cZ k} (hA:ab k A):
 ab k (fun v=>fh (A v)):=b5 (bm 5) hA
lemma jR {k:ℕ} {N I G U:cZ k}
 (hN:ab k N) (hI:ab k I) (hG:ab k G) (hU:ab k U):
 ab k (fun v=>dd (N v) (I v) (G v) (U v)):=
 b5 (bm 6) (b5 (b5 hN hI) (b5 hG hU))
lemma lo {k:ℕ} {A:cZ k} (hA:ab k A):
 ab k (fun v=>fZ (A v)):=d2 hA iW
lemma qJ {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>px (A v) (B v)):=d2 (lo hA) hB
lemma lC {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>e7 (A v) (B v)):=lo (d2 hA (lo hB))
lemma qe {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>j9 (A v) (B v)):=lC (d2 hA hB) (d2 hB hA)
lemma oc {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 ab k (fun v=>ka (A v) (B v)):=lo (eU hA (lo hB))
lemma a7 {t₁ t₂:ℕ} {a b:W}
 (h:aP (H t₁) a=aP (H t₂) b):t₁=t₂∧a=b:=
 ⟨aK (aD h).1,(aD h).2⟩
lemma la {a b c d:W}
 (h:bz a b=bz c d):a=c∧b=d:=aD (aD h).2
lemma jt {a b c d:W}
 (h:bJ a b=bJ c d):a=c∧b=d:=aD (aD h).2
lemma n0 {a b c d:W}
 (h:hH a b=hH c d):a=c∧b=d:=aD (aD h).2
lemma nh {a b c d:W}
 (h:bn a b=bn c d):a=c∧b=d:=aD (aD h).2
lemma nx {a b:W}
 (h:fh a=fh b):a=b:=(aD h).2
lemma ny {n₁ i₁ g₁ u₁ n₂ i₂ g₂ u₂:W}
 (h:dd n₁ i₁ g₁ u₁=dd n₂ i₂ g₂ u₂):
 n₁=n₂∧i₁=i₂∧g₁=g₂∧u₁=u₂:=by
 rcases aD (aD h).2 with ⟨h1,h2⟩
 exact ⟨(aD h1).1,(aD h1).2,(aD h2).1,(aD h2).2⟩
def fE (S x:W):Prop:=
 x=cr∨
 (∃ φ ψ,E φ S∧E ψ S∧x=bz φ ψ)∨
 (∃ v φ,E v O∧E φ S∧x=bJ v φ)∨
 (∃ u v,E u O∧E v O∧x=hH u v)∨
 (∃ u v,E u O∧E v O∧x=bn u v)∨
 (∃ u,E u O∧x=fh u)∨
 (∃ n i g u,E n O∧E i O∧bs g (am n) O∧
  E u O∧x=dd n i g u)
lemma oe {k:ℕ} {S X:cZ k} (hS:ab k S) (hX:ab k X):
 aR k (fun v=>fE (S v) (X v)):=
 (cW hX iW).or <|
 (cL (cL ((au (ad 1) hS.wk.wk).and ((au J hS.wk.wk).and
  (cW hX.wk.wk (d2 (ad 1) J)))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J hS.wk.wk).and
  (cW hX.wk.wk (eU (ad 1) J)))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hX.wk.wk (mW (ad 1) J)))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hX.wk.wk (h9 (ad 1) J)))))).or <|
 (cL ((au J aS).and (cW hX.wk (kJ J)))).or <|
 cL (cL (cL (cL ((au (ad 3) aS).and ((au (ad 2) aS).and
  ((gu (ad 1) (bM (ad 3)) aS).and ((au J aS).and
   (cW hX.wk.wk.wk.wk (jR (ad 3) (ad 2) (ad 1) J)))))))))
lemma jy {S T x:W}
 (hST : ∀ z,E z S→E z T) (hx:fE S x):fE T x:=by
 rcases hx with h | ⟨a,b,ha,hb,h⟩ | ⟨v,a,hv,ha,h⟩ | h | h | h | h
 · exact Or.inl h
 · exact Or.inr (Or.inl ⟨a,b,hST a ha,hST b hb,h⟩)
 · exact Or.inr (Or.inr (Or.inl ⟨v,a,hv,hST a ha,h⟩))
 · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
lemma og {x:W}
 (hx:fE jC x):E x jC:=by
 have tag : ∀ m:ℕ,E (H m:W) jC:=fun m=>aN (ac m)
 rcases hx with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨v,a,hv,ha,rfl⟩ |
  ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ |
  ⟨n,i,g,u,hn,hi,hg,hu,rfl⟩
 · exact bx (tag 0) iI
 · exact bx (tag 1) (bx ha hb)
 · exact bx (tag 2) (bx (aN hv) ha)
 · exact bx (tag 3) (bx (aN hu) (aN hv))
 · exact bx (tag 4) (bx (aN hu) (aN hv))
 · exact bx (tag 5) (aN hu)
 · exact bx (tag 6) (bx
    (bx (aN hn) (aN hi))
    (bx (nL hg (aN (ae hn))
     fun _ hb=>aN hb) (aN hu)))
lemma lD:aR 1 (fun u => ∀ S,E S (bA jC)→
 (∀ z,fE S z→E z S)→E (u 0) S):=
 cq ((au J (gM qG)).imp
  ((cq ((oe J.wk J).imp (au J J.wk))).imp
   (au J.wk J)))
def aG:W:=
 eV (k:=0) (P:=fun _ x => ∀ S,E S (bA jC)→
  (∀ z,fE S z→E z S)→E x S) lD default jC
lemma gc {k:ℕ}:ab k (fun _=>aG):=
 bo ((pR (k:=0) qG
  (P:=fun _ x => ∀ S,E S (bA jC)→(∀ z,fE S z→E z S)→E x S)
  lD).reindex (fun _=>0)) fun _ _ _ _ _=>Iff.rfl
lemma bj {x:W}
 (hx:E x aG):E x jC:=((af lD default jC x).1 hx).1
lemma kS {x:W}
 (hx:fE aG x):E x aG:=
 (af lD default jC x).2
  ⟨og (jy (fun _=>bj) hx),
   fun S hS hcl=>hcl x (jy
    (fun z hz=>((af (k:=0)
     (P:=fun _ w => ∀ S,E S (bA jC)→(∀ u,fE S u→E u S)→E w S)
     lD default jC z).1 hz).2 S hS hcl) hx)⟩
end
lemma iE {k:ℕ}
 {P : ∀ {W:Type} [setLang.Structure W] [W ⊨ zfcTheory],(Fin k→W)→W→Prop}
 (hP:aR (k+1) (fun u=>P (tail u) (u 0)))
 {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (params:Fin k→W)
 (hstep : ∀ z,fE (eV hP params aG) z→P params z):
 ∀ x,E x aG→P params x:=fun x hx=>by
 let S:=eV hP params aG
 have hS:E S (bA jC):=aZ.2 fun z hz=>
  bj ((af hP params aG z).1 hz).1
 have hcl : ∀ z,fE S z→E z S:=fun z hz=>
  (af hP params aG z).2
   ⟨kS (jy (fun _ h=>((af hP params aG _).1 h).1) hz),
    hstep z hz⟩
 exact ((af hP params aG x).1 (((af lD default jC x).1 hx).2 S hS hcl)).2
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma py {x:W}
 (hx:E x aG):fE aG x:=
 iE (k:=0) (P:=fun _ z=>fE aG z) (oe gc J) default
  (fun _ hz=>jy (fun _ h=>((af _ default aG _).1 h).1) hz) x hx
lemma bK:E (cr:W) aG:=
 kS (Or.inl rfl)
lemma ar {a b:W}
 (ha:E a aG) (hb:E b aG):E (bz a b) aG:=
 kS (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩))
lemma aB {v a:W}
 (hv:E v O) (ha:E a aG):E (bJ v a) aG:=
 kS (Or.inr (Or.inr (Or.inl ⟨v,a,hv,ha,rfl⟩)))
lemma bS {u v:W}
 (hu:E u O) (hv:E v O):E (hH u v) aG:=
 kS (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,v,hu,hv,rfl⟩))))
lemma ai {u v:W}
 (hu:E u O) (hv:E v O):E (bn u v) aG:=
 kS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,v,hu,hv,rfl⟩)))))
lemma cc {u:W}
 (hu:E u O):E (fh u) aG:=
 kS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,hu,rfl⟩))))))
lemma bB {n i g u:W}
 (hn:E n O) (hi:E i O) (hg:bs g (am n) O)
 (hu:E u O):E (dd n i g u) aG:=
 kS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n,i,g,u,hn,hi,hg,hu,rfl⟩))))))
lemma aV {a:W} (ha:E a aG):
 E (fZ a) aG:=ar ha bK
lemma kT {a b:W}
 (ha:E a aG) (hb:E b aG):E (px a b) aG:=ar (aV ha) hb
lemma bL {a b:W}
 (ha:E a aG) (hb:E b aG):E (e7 a b) aG:=aV (ar ha (aV hb))
lemma fc {a b:W}
 (ha:E a aG) (hb:E b aG):E (j9 a b) aG:=
 bL (ar ha hb) (ar hb ha)
lemma dk {v a:W}
 (hv:E v O) (ha:E a aG):E (ka v a) aG:=
 aV (aB hv (aV ha))
lemma iN {a b:W}
 (ha:E a aG) (hb:E b aG):E (bu a) (bu (bz a b)):=
 aO (bP (bj (ar ha hb)))
  (gH (bj ha) (bj hb))
  (cK (aN (ac 1))
   (bx (bj ha) (bj hb)))
lemma im {a b:W}
 (ha:E a aG) (hb:E b aG):E (bu b) (bu (bz a b)):=
 aO (bP (bj (ar ha hb)))
  (cK (bj ha) (bj hb))
  (cK (aN (ac 1))
   (bx (bj ha) (bj hb)))
lemma jS {v a:W}
 (hv:E v O) (ha:E a aG):E (bu a) (bu (bJ v a)):=
 aO (bP (bj (aB hv ha)))
  (cK (aN hv) (bj ha))
  (cK (aN (ac 2))
   (bx (aN hv) (bj ha)))
def dG (S x:W):Prop:=
 x=cr∨
 (∃ φ ψ,E φ S∧E ψ S∧x=bz φ ψ)∨
 (∃ v φ,E v O∧E φ S∧x=bJ v φ)∨
 (∃ u v,E u O∧E v O∧x=hH u v)∨
 (∃ u v,E u O∧E v O∧x=bn u v)
lemma mQ {k:ℕ} {S X:cZ k} (hS:ab k S) (hX:ab k X):
 aR k (fun v=>dG (S v) (X v)):=
 (cW hX iW).or <|
 (cL (cL ((au (ad 1) hS.wk.wk).and ((au J hS.wk.wk).and
  (cW hX.wk.wk (d2 (ad 1) J)))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J hS.wk.wk).and
  (cW hX.wk.wk (eU (ad 1) J)))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hX.wk.wk (mW (ad 1) J)))))).or <|
 cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hX.wk.wk (h9 (ad 1) J)))))
lemma mL {S x:W}
 (h:dG S x):fE S x:=by
 rcases h with h | h | h | h | h
 · exact Or.inl h
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (Or.inl h))
 · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
lemma jD {S T x:W}
 (hST : ∀ z,E z S→E z T) (hx:dG S x):dG T x:=by
 rcases hx with h | ⟨a,b,ha,hb,h⟩ | ⟨v,a,hv,ha,h⟩ | h | h
 · exact Or.inl h
 · exact Or.inr (Or.inl ⟨a,b,hST a ha,hST b hb,h⟩)
 · exact Or.inr (Or.inr (Or.inl ⟨v,a,hv,hST a ha,h⟩))
 · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
 · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
lemma iX:aR 1 (fun u => ∀ S,E S (bA aG)→
 (∀ z,dG S z→E z S)→E (u 0) S):=
 cq ((au J (gM gc)).imp
  ((cq ((mQ J.wk J).imp (au J J.wk))).imp
   (au J.wk J)))
def gv:W:=
 eV (k:=0) (P:=fun _ x => ∀ S,E S (bA aG)→
  (∀ z,dG S z→E z S)→E x S) iX default aG
lemma pO {k:ℕ}:ab k (fun _=>gv):=
 bo ((pR (k:=0) gc
  (P:=fun _ x => ∀ S,E S (bA aG)→(∀ z,dG S z→E z S)→E x S)
  iX).reindex (fun _=>0)) fun _ _ _ _ _=>Iff.rfl
lemma ck {x:W}
 (hx:E x gv):E x aG:=((af iX default aG x).1 hx).1
lemma ki {x:W}
 (hx:dG gv x):E x gv:=
 (af iX default aG x).2
  ⟨kS (mL (jD (fun _=>ck) hx)),
   fun S hS hcl=>hcl x (jD
    (fun z hz=>((af (k:=0)
     (P:=fun _ w => ∀ S,E S (bA aG)→(∀ u,dG S u→E u S)→E w S)
     iX default aG z).1 hz).2 S hS hcl) hx)⟩
lemma oz {x:W}
 (hx:E x gv):dG gv x:=by
 let hP:aR 1 (fun u=>dG gv (u 0)):=mQ pO J
 let S:=eV (k:=0) (P:=fun _ z=>dG gv z) hP (default:Fin 0→W) gv
 have hS:E S (bA aG):=aZ.2 fun z hz=>
  ck ((af hP default gv z).1 hz).1
 have hcl : ∀ z,dG S z→E z S:=fun z hz=>by
  have hz':=jD (fun _ h=>((af hP default gv _).1 h).1) hz
  exact (af hP default gv z).2 ⟨ki hz',hz'⟩
 exact ((af hP default gv x).1
  (((af iX default aG x).1 hx).2 S hS hcl)).2
def gT (v S x:W):Prop:=
 (∃ a b,E a O∧E b O∧x=hH a b∧(v=a∨v=b))∨
 (∃ a b,E a O∧E b O∧x=bn a b∧(v=a∨v=b))∨
 (∃ a,E a O∧x=fh a∧v=a)∨
 (∃ n i g a,E n O∧E i O∧bs g (am n) O∧E a O∧
  x=dd n i g a∧(v=a ∨ ∃ r,E r (am n)∧v=aC g r))∨
 (∃ φ ψ,E φ aG∧E ψ aG∧x=bz φ ψ∧(E φ S∨E ψ S))∨
 (∃ w φ,E w O∧E φ aG∧x=bJ w φ∧v≠w∧E φ S)
lemma nM {k:ℕ} {V S X:cZ k}
 (hV:ab k V) (hS:ab k S) (hX:ab k X):
 aR k (fun u=>gT (V u) (S u) (X u)):=
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  ((cW hX.wk.wk (mW (ad 1) J)).and
   ((cW hV.wk.wk (ad 1)).or (cW hV.wk.wk J))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  ((cW hX.wk.wk (h9 (ad 1) J)).and
   ((cW hV.wk.wk (ad 1)).or (cW hV.wk.wk J))))))).or <|
 (cL ((au J aS).and ((cW hX.wk (kJ J)).and (cW hV.wk J)))).or <|
 (cL (cL (cL (cL ((au (ad 3) aS).and ((au (ad 2) aS).and
  ((gu (ad 1) (bM (ad 3)) aS).and ((au J aS).and
   ((cW hX.wk.wk.wk.wk (jR (ad 3) (ad 2) (ad 1) J)).and
    ((cW hV.wk.wk.wk.wk J).or (cL ((au J (bM (ad 4))).and
     (cW hV.wk.wk.wk.wk.wk (cD (ad 2) J)))))))))))))).or <|
 (cL (cL ((au (ad 1) gc).and ((au J gc).and
  ((cW hX.wk.wk (d2 (ad 1) J)).and
   ((au (ad 1) hS.wk.wk).or (au J hS.wk.wk))))))).or <|
 cL (cL ((au (ad 1) aS).and ((au J gc).and
  ((cW hX.wk.wk (eU (ad 1) J)).and
   ((cW hV.wk.wk (ad 1)).not.and (au J hS.wk.wk))))))
lemma lE {v S T x:W}
 (h : ∀ z,E z S→E z T) (hx:gT v S x):gT v T x:=by
 rcases hx with h1 | h1 | h1 | h1 | ⟨a,b,ha,hb,e,hor⟩ | ⟨w,a,hw,ha,e,hn,hm⟩
 · exact Or.inl h1
 · exact Or.inr (Or.inl h1)
 · exact Or.inr (Or.inr (Or.inl h1))
 · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,ha,hb,e,hor.imp (h a) (h b)⟩))))
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w,a,hw,ha,e,hn,h a hm⟩))))
def aW (v x:W):Prop:=
 E v O∧E x aG ∧ ∀ S,E S (bA aG)→
  (∀ z,gT v S z→E z S)→E x S
lemma e8 {k:ℕ} {V X:cZ k} (hV:ab k V) (hX:ab k X):
 aR k (fun u=>aW (V u) (X u)):=
 (au hV aS).and <| (au hX gc).and <|
  cq ((au J (gM gc)).imp
   ((cq ((nM hV.wk.wk J.wk J).imp (au J J.wk))).imp
    (au hX.wk J)))
lemma ee {v x:W}
 (hv:E v O) (hx:E x aG):
 aW v x↔
  gT v (eV (k:=1) (P:=fun p z=>aW (p 0) z)
   (e8 (ad 0).wk J) (fun _=>v) aG) x:=by
 let hP:aR 2 (fun u=>aW (tail u 0) (u 0)):=e8 (ad 0).wk J
 let S0:=eV (k:=1) (P:=fun p z=>aW (p 0) z) hP (fun _=>v) aG
 have mk : ∀ z,E z aG→gT v S0 z→aW v z:=fun z hz hst=>
  ⟨hv,hz,fun S hS hcl=>hcl z (lE
   (fun _ hw=>((af hP (fun _=>v) aG _).1 hw).2.2.2 S hS hcl) hst)⟩
 refine ⟨fun h => ?_,fun h=>mk x hx h⟩
 let hQ:aR 3 (fun u=>gT (tail u 0) (tail u 1) (u 0)):=
  nM (ad 0).wk (ad 1).wk J
 let S1:=eV (k:=2) (P:=fun p z=>gT (p 0) (p 1) z) hQ ![v,S0] aG
 have hsub : ∀ z,E z S1→E z S0:=fun z hz=>by
  obtain ⟨hzf,hst⟩:=(af hQ ![v,S0] aG z).1 hz
  exact (af hP (fun _=>v) aG z).2 ⟨hzf,mk z hzf hst⟩
 have hcl : ∀ z,gT v S1 z→E z S1:=fun z hst=>by
  have hst0:=lE hsub hst
  have hzf:E z aG:=by
   rcases hst0 with ⟨a,b,ha,hb,rfl,_⟩ | ⟨a,b,ha,hb,rfl,_⟩ | ⟨a,ha,rfl,_⟩ |
    ⟨n,i,g,a,hn,hi,hg,ha,rfl,_⟩ | ⟨a,b,ha,hb,rfl,_⟩ | ⟨w,a,hw,ha,rfl,_⟩
   · exact bS ha hb
   · exact ai ha hb
   · exact cc ha
   · exact bB hn hi hg ha
   · exact ar ha hb
   · exact aB hw ha
  exact (af hQ ![v,S0] aG z).2 ⟨hzf,hst0⟩
 exact ((af hQ ![v,S0] aG x).1
  (h.2.2 S1 (aZ.2 fun z hz=>((af hQ ![v,S0] aG z).1 hz).1) hcl)).2
lemma d3 (v:W):
 ¬ aW v cr:=fun h=>by
 rcases (ee h.1 bK).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ <;>
  exact absurd (a7 e).1 (by omega)
lemma dB {v a b:W}
 (ha:E a O) (hb:E b O):aW v (hH a b)↔v=a∨v=b:=by
 refine ⟨fun h => ?_,fun h=>
  (ee (h.elim (· ▸ ha) (· ▸ hb)) (bS ha hb)).2 (Or.inl ⟨a,b,ha,hb,rfl,h⟩)⟩
 rcases (ee h.1 (bS ha hb)).1 h with
  ⟨_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · rcases n0 e with ⟨rfl,rfl⟩;exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma cp {v a b:W}
 (ha:E a O) (hb:E b O):aW v (bn a b)↔v=a∨v=b:=by
 refine ⟨fun h => ?_,fun h=>
  (ee (h.elim (· ▸ ha) (· ▸ hb)) (ai ha hb)).2
   (Or.inr (Or.inl ⟨a,b,ha,hb,rfl,h⟩))⟩
 rcases (ee h.1 (ai ha hb)).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hr⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · rcases nh e with ⟨rfl,rfl⟩;exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma fA {v a:W}
 (ha:E a O):aW v (fh a)↔v=a:=by
 refine ⟨fun h => ?_,fun h=>h ▸ (ee ha (cc ha)).2
  (Or.inr (Or.inr (Or.inl ⟨a,ha,rfl,rfl⟩)))⟩
 rcases (ee h.1 (cc ha)).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,hr⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact hr.trans (nx e).symm
 all_goals exact absurd (a7 e).1 (by omega)
lemma df {v n i g a:W}
 (hn:E n O) (hi:E i O) (hg:bs g (am n) O)
 (ha:E a O):
 aW v (dd n i g a)↔v=a ∨ ∃ r,E r (am n)∧v=aC g r:=by
 refine ⟨fun h => ?_,fun h=>
  (ee (h.elim (· ▸ ha) fun ⟨_,hr,e⟩=>e ▸ bV hg hr)
   (bB hn hi hg ha)).2
   (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,i,g,a,hn,hi,hg,ha,rfl,h⟩))))⟩
 rcases (ee h.1 (bB hn hi hg ha)).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases ny e with ⟨rfl,rfl,rfl,rfl⟩;exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma bW {v φ ψ:W}
 (hφ:E φ aG) (hψ:E ψ aG):
 aW v (bz φ ψ)↔aW v φ∨aW v ψ:=by
 refine ⟨fun h => ?_,fun h=>
  (ee (h.elim And.left And.left) (ar hφ hψ)).2
   (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨φ,ψ,hφ,hψ,rfl,h.imp (fun m=>(af _ _ aG φ).2 ⟨hφ,m⟩)
     (fun m=>(af _ _ aG ψ).2 ⟨hψ,m⟩)⟩)))))⟩
 rcases (ee h.1 (ar hφ hψ)).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases la e with ⟨rfl,rfl⟩
   exact hr.imp (fun m=>((af _ _ aG φ).1 m).2)
    (fun m=>((af _ _ aG ψ).1 m).2)
 · exact absurd (a7 e).1 (by omega)
lemma cl {v w φ:W}
 (hw:E w O) (hφ:E φ aG):
 aW v (bJ w φ)↔v≠w∧aW v φ:=by
 refine ⟨fun h => ?_,fun ⟨hne,h⟩=>
  (ee h.1 (aB hw hφ)).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
   ⟨w,φ,hw,hφ,rfl,hne,(af _ _ aG φ).2 ⟨hφ,h⟩⟩)))))⟩
 rcases (ee h.1 (aB hw hφ)).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hne,hm⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases jt e with ⟨rfl,rfl⟩;exact ⟨hne,((af _ _ aG φ).1 hm).2⟩
def gZ (w S x:W):Prop:=
 (∃ φ ψ,E φ aG∧E ψ aG∧x=bz φ ψ∧(E φ S∨E ψ S))∨
 (∃ u φ,E u O∧E φ aG∧x=bJ u φ∧(w=u∨E φ S))
lemma oh {k:ℕ} {V S X:cZ k}
 (hV:ab k V) (hS:ab k S) (hX:ab k X):
 aR k (fun u=>gZ (V u) (S u) (X u)):=
 (cL (cL ((au (ad 1) gc).and ((au J gc).and
  ((cW hX.wk.wk (d2 (ad 1) J)).and
   ((au (ad 1) hS.wk.wk).or (au J hS.wk.wk))))))).or <|
 cL (cL ((au (ad 1) aS).and ((au J gc).and
  ((cW hX.wk.wk (eU (ad 1) J)).and
   ((cW hV.wk.wk (ad 1)).or (au J hS.wk.wk))))))
def ce (w x:W):Prop:=
 E w O∧E x aG ∧ ∀ S,E S (bA aG)→
  (∀ z,gZ w S z→E z S)→E x S
lemma iK {k:ℕ} {V X:cZ k} (hV:ab k V) (hX:ab k X):
 aR k (fun u=>ce (V u) (X u)):=
 (au hV aS).and <| (au hX gc).and <|
  cq ((au J (gM gc)).imp
   ((cq ((oh hV.wk.wk J.wk J).imp (au J J.wk))).imp
    (au hX.wk J)))
lemma ju {w x:W}
 (hw:E w O) (hx:E x aG):
 ce w x↔
  gZ w (eV (k:=1) (P:=fun p z=>ce (p 0) z)
   (iK (ad 0).wk J) (fun _=>w) aG) x:=by
 let hP:aR 2 (fun u=>ce (tail u 0) (u 0)):=iK (ad 0).wk J
 let S0:=eV (k:=1) (P:=fun p z=>ce (p 0) z) hP (fun _=>w) aG
 have mono : ∀ {A B z},(∀ y,E y A→E y B)→gZ w A z→gZ w B z:=by
  intro A B z h hz
  rcases hz with ⟨a,b,ha,hb,e,hor⟩ | ⟨u,a,hu,ha,e,hor⟩
  · exact Or.inl ⟨a,b,ha,hb,e,hor.imp (h a) (h b)⟩
  · exact Or.inr ⟨u,a,hu,ha,e,hor.imp_right (h a)⟩
 have mk : ∀ z,E z aG→gZ w S0 z→ce w z:=fun z hz hst=>
  ⟨hw,hz,fun S hS hcl=>hcl z (mono
   (fun _ hy=>((af hP (fun _=>w) aG _).1 hy).2.2.2 S hS hcl) hst)⟩
 refine ⟨fun h => ?_,fun h=>mk x hx h⟩
 let hQ:aR 3 (fun u=>gZ (tail u 0) (tail u 1) (u 0)):=
  oh (ad 0).wk (ad 1).wk J
 let S1:=eV (k:=2) (P:=fun p z=>gZ (p 0) (p 1) z) hQ ![w,S0] aG
 have hcl : ∀ z,gZ w S1 z→E z S1:=fun z hst=>by
  have hsub : ∀ y,E y S1→E y S0:=fun y hy=>by
   obtain ⟨hyf,hs⟩:=(af (k:=2) (P:=fun p u=>gZ (p 0) (p 1) u)
    hQ ![w,S0] aG y).1 hy
   exact (af hP (fun _=>w) aG y).2 ⟨hyf,mk y hyf hs⟩
  have hst0:=mono hsub hst
  have hzf:E z aG:=by
   rcases hst0 with ⟨a,b,ha,hb,rfl,_⟩ | ⟨u,a,hu,ha,rfl,_⟩
   · exact ar ha hb
   · exact aB hu ha
  exact (af hQ ![w,S0] aG z).2 ⟨hzf,hst0⟩
 exact ((af hQ ![w,S0] aG x).1
  (h.2.2 S1 (aZ.2 fun z hz=>((af hQ ![w,S0] aG z).1 hz).1) hcl)).2
lemma bf {w:W} {t:ℕ} {a:W}
 (ht:t≠1∧t≠2) : ¬ ce w (aP (H t) a):=fun h=>by
 rcases (ju h.1 h.2.1).1 h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact ht.1 (a7 e).1
 · exact ht.2 (a7 e).1
lemma dC {w φ ψ:W}
 (hφ:E φ aG) (hψ:E ψ aG):
 ce w (bz φ ψ)↔ce w φ∨ce w ψ:=by
 refine ⟨fun h => ?_,fun h=>
  (ju (h.elim And.left And.left) (ar hφ hψ)).2 (Or.inl ⟨φ,ψ,hφ,hψ,rfl,
   h.imp (fun m=>(af _ _ aG φ).2 ⟨hφ,m⟩)
    (fun m=>(af _ _ aG ψ).2 ⟨hψ,m⟩)⟩)⟩
 rcases (ju h.1 (ar hφ hψ)).1 h with ⟨_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩
 · rcases la e with ⟨rfl,rfl⟩
   exact hr.imp (fun m=>((af _ _ aG φ).1 m).2)
    (fun m=>((af _ _ aG ψ).1 m).2)
 · exact absurd (a7 e).1 (by omega)
lemma dn {w u φ:W}
 (hu:E u O) (hφ:E φ aG):
 ce w (bJ u φ)↔w=u∨ce w φ:=by
 refine ⟨fun h => ?_,fun h=>
  (ju (h.elim (· ▸ hu) And.left) (aB hu hφ)).2 (Or.inr ⟨u,φ,hu,hφ,rfl,
   h.imp_right fun m=>(af _ _ aG φ).2 ⟨hφ,m⟩⟩)⟩
 rcases (ju h.1 (aB hu hφ)).1 h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hr⟩
 · exact absurd (a7 e).1 (by omega)
 · rcases jt e with ⟨rfl,rfl⟩
   exact hr.imp_right fun m=>((af _ _ aG φ).1 m).2
def jg (v t S x:W):Prop:=
 x=cr∨
 (∃ a b,E a O∧E b O∧x=hH a b)∨
 (∃ a b,E a O∧E b O∧x=bn a b)∨
 (∃ a,E a O∧x=fh a)∨
 (∃ n i g a,E n O∧E i O∧bs g (am n) O∧
  E a O∧x=dd n i g a)∨
 (∃ φ ψ,E φ S∧E ψ S∧x=bz φ ψ)∨
 (∃ w φ,E w O∧E φ aG∧x=bJ w φ∧
  (¬ aW v (bJ w φ)∨(w≠t∧E φ S)))
lemma oL {k:ℕ} {V T S X:cZ k}
 (hV:ab k V) (hT:ab k T) (hS:ab k S) (hX:ab k X):
 aR k (fun u=>jg (V u) (T u) (S u) (X u)):=
 (cW hX iW).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hX.wk.wk (mW (ad 1) J)))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hX.wk.wk (h9 (ad 1) J)))))).or <|
 (cL ((au J aS).and (cW hX.wk (kJ J)))).or <|
 (cL (cL (cL (cL ((au (ad 3) aS).and ((au (ad 2) aS).and
  ((gu (ad 1) (bM (ad 3)) aS).and ((au J aS).and
   (cW hX.wk.wk.wk.wk (jR (ad 3) (ad 2) (ad 1) J)))))))))).or <|
 (cL (cL ((au (ad 1) hS.wk.wk).and ((au J hS.wk.wk).and
  (cW hX.wk.wk (d2 (ad 1) J)))))).or <|
 cL (cL ((au (ad 1) aS).and ((au J gc).and
  ((cW hX.wk.wk (eU (ad 1) J)).and
   ((e8 hV.wk.wk (eU (ad 1) J)).not.or
    ((cW (ad 1) hT.wk.wk).not.and (au J hS.wk.wk)))))))
def bH (v t x:W):Prop:=
 E x aG ∧ ∀ S,E S (bA aG)→(∀ z,jg v t S z→E z S)→E x S
lemma gw {k:ℕ} {V T X:cZ k}
 (hV:ab k V) (hT:ab k T) (hX:ab k X):
 aR k (fun u=>bH (V u) (T u) (X u)):=
 (au hX gc).and <| cq ((au J (gM gc)).imp
  ((cq ((oL hV.wk.wk hT.wk.wk J.wk J).imp (au J J.wk))).imp
   (au hX.wk J)))
lemma eS {v t x:W}
 (hx:E x aG):
 bH v t x↔
  jg v t (eV (k:=2) (P:=fun p z=>bH (p 0) (p 1) z)
   (gw (ad 0).wk (ad 1).wk J) ![v,t] aG) x:=by
 let hP:aR 3 (fun u=>bH (tail u 0) (tail u 1) (u 0)):=
  gw (ad 0).wk (ad 1).wk J
 let S0:=eV (k:=2) (P:=fun p z=>bH (p 0) (p 1) z) hP ![v,t] aG
 have mono : ∀ {A B z},(∀ y,E y A→E y B)→jg v t A z→jg v t B z:=by
  intro A B z h hz
  rcases hz with h1 | h1 | h1 | h1 | h1 | ⟨a,b,ha,hb,e⟩ | ⟨w,a,hw,ha,e,hor⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,h a ha,h b hb,e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
     ⟨w,a,hw,ha,e,hor.imp_right fun ⟨hn,hm⟩=>⟨hn,h a hm⟩⟩)))))
 have mk : ∀ z,E z aG→jg v t S0 z→bH v t z:=fun z hz hst=>
  ⟨hz,fun S hS hcl=>hcl z (mono
   (fun _ hy=>((af hP ![v,t] aG _).1 hy).2.2 S hS hcl) hst)⟩
 refine ⟨fun h => ?_,fun h=>mk x hx h⟩
 let hQ:aR 4 (fun u=>
  jg (tail u 0) (tail u 1) (tail u 2) (u 0)):=
  oL (ad 0).wk (ad 1).wk (ad 2).wk J
 let S1:=eV (k:=3) (P:=fun p z=>jg (p 0) (p 1) (p 2) z) hQ ![v,t,S0] aG
 have hsub : ∀ y,E y S1→E y S0:=fun y hy=>by
  obtain ⟨hyf,hs⟩:=(af hQ ![v,t,S0] aG y).1 hy
  exact (af hP ![v,t] aG y).2 ⟨hyf,mk y hyf hs⟩
 have hcl : ∀ z,jg v t S1 z→E z S1:=fun z hst=>by
  have hst0:=mono hsub hst
  have hzf:E z aG:=by
   rcases hst0 with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
    ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl,_⟩
   · exact bK
   · exact bS ha hb
   · exact ai ha hb
   · exact cc ha
   · exact bB hn hi hg ha
   · exact ar ((af hP ![v,t] aG a).1 ha).1
      ((af hP ![v,t] aG b).1 hb).1
   · exact aB hw ha
  exact (af hQ ![v,t,S0] aG z).2 ⟨hzf,hst0⟩
 exact ((af hQ ![v,t,S0] aG x).1
  (h.2 S1 (aZ.2 fun z hz=>((af hQ ![v,t,S0] aG z).1 hz).1) hcl)).2
lemma lb (v t:W):
 bH v t cr:=(eS bK).2 (Or.inl rfl)
lemma mn (v t:W) {a b:W}
 (ha:E a O) (hb:E b O):bH v t (hH a b):=
 (eS (bS ha hb)).2 (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩))
lemma l4 (v t:W) {a b:W}
 (ha:E a O) (hb:E b O):bH v t (bn a b):=
 (eS (ai ha hb)).2 (Or.inr (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩)))
lemma lF (v t:W) {a:W}
 (ha:E a O):bH v t (fh a):=
 (eS (cc ha)).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,ha,rfl⟩))))
lemma lG (v t:W) {n i g a:W}
 (hn:E n O) (hi:E i O) (hg:bs g (am n) O)
 (ha:E a O):bH v t (dd n i g a):=
 (eS (bB hn hi hg ha)).2
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩)))))
lemma jz {v t φ ψ:W}
 (hφ:E φ aG) (hψ:E ψ aG):
 bH v t (bz φ ψ)↔bH v t φ∧bH v t ψ:=by
 refine ⟨fun h => ?_,fun ⟨h1,h2⟩=>(eS (ar hφ hψ)).2
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
   ⟨φ,ψ,(af _ _ aG φ).2 ⟨hφ,h1⟩,(af _ _ aG ψ).2 ⟨hψ,h2⟩,rfl⟩))))))⟩
 rcases (eS (ar hφ hψ)).1 h with
  e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ |
  ⟨_,_,_,_,_,_,_,_,e⟩ | ⟨_,_,m1,m2,e⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases la e with ⟨rfl,rfl⟩
   exact ⟨((af _ _ aG φ).1 m1).2,((af _ _ aG ψ).1 m2).2⟩
 · exact absurd (a7 e).1 (by omega)
lemma gO {v t w φ:W}
 (hw:E w O) (hφ:E φ aG):
 bH v t (bJ w φ)↔
  ¬ aW v (bJ w φ)∨(w≠t∧bH v t φ):=by
 refine ⟨fun h => ?_,fun hor=>(eS (aB hw hφ)).2
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w,φ,hw,hφ,rfl,
   hor.imp_right fun ⟨hn,hm⟩=>⟨hn,(af _ _ aG φ).2 ⟨hφ,hm⟩⟩⟩))))))⟩
 rcases (eS (aB hw hφ)).1 h with
  e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ |
  ⟨_,_,_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e,hor⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases jt e with ⟨rfl,rfl⟩
   exact hor.imp_right fun ⟨hn,hm⟩=>⟨hn,((af _ _ aG φ).1 hm).2⟩
lemma g2 {v t φ:W}
 (hφ:E φ aG) (hnb : ¬ ce t φ):bH v t φ:=by
 refine iE (k:=2) (P:=fun p z => ¬ ce (p 1) z→bH (p 0) (p 1) z)
  ((iK (ad 1).wk J).not.imp (gw (ad 0).wk (ad 1).wk J))
  ![v,t] (fun z hz hnbz => ?_) φ hφ hnb
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · exact lb _ _
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   exact (jz haf hbf).2
    ⟨iha fun h=>hnbz ((dC haf hbf).2 (Or.inl h)),
     ihb fun h=>hnbz ((dC haf hbf).2 (Or.inr h))⟩
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   exact (gO hw haf).2 (Or.inr
    ⟨fun e=>hnbz ((dn hw haf).2 (Or.inl e.symm)),
     iha fun h=>hnbz ((dn hw haf).2 (Or.inr h))⟩)
 · exact mn _ _ ha hb
 · exact l4 _ _ ha hb
 · exact lF _ _ ha
 · exact lG _ _ hn hi hg ha
def aX (v t a:W):W:=
 if a=v then t else a
lemma jT {k:ℕ} {V T A:cZ k}
 (hV:ab k V) (hT:ab k T) (hA:ab k A):
 ab k (fun u=>aX (V u) (T u) (A u)):=kb (cW hA hV) hT hA
lemma aQ {v t a:W}
 (ht:E t O) (ha:E a O):E (aX v t a) O:=by
 unfold aX;split_ifs <;> assumption
def hJ
 (v t n g:W):W:=
 gK (k:=3) (F:=fun p r=>aX (p 0) (p 1) (aC (p 2) r))
  (jT (ad 0).wk (ad 1).wk (cD (ad 2).wk J)) ![v,t,g] (am n)
lemma pU {k:ℕ} {V T N G:cZ k}
 (hV:ab k V) (hT:ab k T) (hN:ab k N) (hG:ab k G):
 ab k (fun u=>hJ (V u) (T u) (N u) (G u)):=
 bo (cq ((au J J.wk).iff (cL ((au J (bM hN.wk.wk.wk)).and
  (cW J.wk (b5 J
   (jT hV.wk.wk.wk hT.wk.wk.wk (cD hG.wk.wk.wk J))))))))
  fun _ _ _ u _=>
   let hm:=fun p=>gr (k:=3)
    (F:=fun q r=>aX (q 0) (q 1) (aC (q 2) r))
    (jT (ad 0).wk (ad 1).wk (cD (ad 2).wk J))
    ![V u,T u,G u] (am (N u)) p
   ⟨fun h=>bX fun p=>
    ⟨fun hp=>(hm p).2 ((h p).1 hp),fun hp=>(h p).2 ((hm p).1 hp)⟩,
    fun hy p=>by rw [hy];exact hm p⟩
lemma cM {v t n g:W}
 (ht:E t O) (hg:bs g (am n) O):
 bs (hJ v t n g) (am n) O:=
 cC _ ![v,t,g] (am n) O fun _ hr=>
  aQ ht (bV hg hr)
lemma dR {v t n g r:W}
 (hr:E r (am n)):aC (hJ v t n g) r=aX v t (aC g r):=
 bw _ ![v,t,g] hr
def f0 (v t R p:W):Prop:=
 p=aP cr cr∨
 (∃ a b,E a O∧E b O∧
  p=aP (hH a b) (hH (aX v t a) (aX v t b)))∨
 (∃ a b,E a O∧E b O∧
  p=aP (bn a b) (bn (aX v t a) (aX v t b)))∨
 (∃ a,E a O∧p=aP (fh a) (fh (aX v t a)))∨
 (∃ n i g a,E n O∧E i O∧bs g (am n) O∧E a O∧
  p=aP (dd n i g a) (dd n i (hJ v t n g) (aX v t a)))∨
 (∃ a b a' b',E (aP a a') R∧E (aP b b') R∧
  p=aP (bz a b) (bz a' b'))∨
 (∃ w a,E w O∧E a aG∧w=v∧p=aP (bJ w a) (bJ w a))∨
 (∃ w a a',E w O∧w≠v∧E (aP a a') R∧p=aP (bJ w a) (bJ w a'))
lemma ni {k:ℕ} {V T R P:cZ k}
 (hV:ab k V) (hT:ab k T) (hR:ab k R) (hP:ab k P):
 aR k (fun u=>f0 (V u) (T u) (R u) (P u)):=
 (cW hP (b5 iW iW)).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hP.wk.wk (b5 (mW (ad 1) J)
   (mW (jT hV.wk.wk hT.wk.wk (ad 1))
    (jT hV.wk.wk hT.wk.wk J)))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW hP.wk.wk (b5 (h9 (ad 1) J)
   (h9 (jT hV.wk.wk hT.wk.wk (ad 1))
    (jT hV.wk.wk hT.wk.wk J)))))))).or <|
 (cL ((au J aS).and (cW hP.wk (b5 (kJ J)
  (kJ (jT hV.wk hT.wk J)))))).or <|
 (cL (cL (cL (cL ((au (ad 3) aS).and ((au (ad 2) aS).and
  ((gu (ad 1) (bM (ad 3)) aS).and ((au J aS).and
   (cW hP.wk.wk.wk.wk (b5 (jR (ad 3) (ad 2) (ad 1) J)
    (jR (ad 3) (ad 2)
     (pU hV.wk.wk.wk.wk hT.wk.wk.wk.wk (ad 3) (ad 1))
     (jT hV.wk.wk.wk.wk hT.wk.wk.wk.wk J)))))))))))).or <|
 (cL (cL (cL (cL ((au (b5 (ad 3) (ad 1)) hR.wk.wk.wk.wk).and
  ((au (b5 (ad 2) J) hR.wk.wk.wk.wk).and
   (cW hP.wk.wk.wk.wk (b5 (d2 (ad 3) (ad 2))
    (d2 (ad 1) J))))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J gc).and
  ((cW (ad 1) hV.wk.wk).and
   (cW hP.wk.wk (b5 (eU (ad 1) J) (eU (ad 1) J)))))))).or <|
 cL (cL (cL ((au (ad 2) aS).and ((cW (ad 2) hV.wk.wk.wk).not.and
  ((au (b5 (ad 1) J) hR.wk.wk.wk).and
   (cW hP.wk.wk.wk (b5 (eU (ad 2) (ad 1)) (eU (ad 2) J))))))))
def dV (v t φ ψ:W):Prop:=
 E t O∧E φ aG∧E ψ aG∧
  ∀ R,E R (bA (iR aG aG))→
   (∀ p,f0 v t R p→E p R)→E (aP φ ψ) R
lemma ic {k:ℕ} {V T A B:cZ k}
 (hV:ab k V) (hT:ab k T) (hA:ab k A) (hB:ab k B):
 aR k (fun u=>dV (V u) (T u) (A u) (B u)):=
 (au hT aS).and <| (au hA gc).and <| (au hB gc).and <|
  cq ((au J (gM (p7 gc gc))).imp
   ((cq ((ni hV.wk.wk hT.wk.wk J.wk J).imp
    (au J J.wk))).imp (au (b5 hA.wk hB.wk) J)))
lemma bT {v t φ ψ:W}
 (ht:E t O):
 dV v t φ ψ↔
  f0 v t (eV (k:=2)
   (P:=fun q p => ∃ a b,p=aP a b∧dV (q 0) (q 1) a b)
   (cL (cL ((cW (ad 2) (b5 (ad 1) J)).and
    (ic (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 1) J))))
   ![v,t] (iR aG aG)) (aP φ ψ):=by
 let hP:aR 3 (fun u=>
  ∃ a b,u 0=aP a b∧dV (tail u 0) (tail u 1) a b):=
  cL (cL ((cW (ad 2) (b5 (ad 1) J)).and
   (ic (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 1) J)))
 let R0:=eV (k:=2)
  (P:=fun q p => ∃ a b,p=aP a b∧dV (q 0) (q 1) a b)
  hP ![v,t] (iR aG aG)
 have mono : ∀ {A B p},(∀ z,E z A→E z B)→f0 v t A p→f0 v t B p:=by
  intro A B p h hp
  rcases hp with h1 | h1 | h1 | h1 | h1 | ⟨a,b,a',b',h1,h2,e⟩ | h1 |
   ⟨w,a,a',hw,hn,h1,e⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,a',b',h _ h1,h _ h2,e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
     (Or.inr ⟨w,a,a',hw,hn,h _ h1,e⟩))))))
 have step_prod : ∀ p,f0 v t R0 p→E p (iR aG aG):=fun p hp=>by
  rcases hp with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
   ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩ | ⟨a,b,a',b',h1,h2,rfl⟩ |
   ⟨w,a,hw,ha,_,rfl⟩ | ⟨w,a,a',hw,_,h1,rfl⟩
  · exact dc.2 ⟨_,_,bK,bK,rfl⟩
  · exact dc.2 ⟨_,_,bS ha hb,
     bS (aQ ht ha) (aQ ht hb),rfl⟩
  · exact dc.2 ⟨_,_,ai ha hb,
     ai (aQ ht ha) (aQ ht hb),rfl⟩
  · exact dc.2 ⟨_,_,cc ha,cc (aQ ht ha),rfl⟩
  · exact dc.2 ⟨_,_,bB hn hi hg ha,
     bB hn hi (cM ht hg) (aQ ht ha),rfl⟩
  · obtain ⟨_,x1,y1,e1,r1⟩:=(af hP ![v,t] _ _).1 h1
    obtain ⟨_,x2,y2,e2,r2⟩:=(af hP ![v,t] _ _).1 h2
    rcases aD e1 with ⟨rfl,rfl⟩;rcases aD e2 with ⟨rfl,rfl⟩
    exact dc.2 ⟨_,_,ar r1.2.1 r2.2.1,ar r1.2.2.1 r2.2.2.1,rfl⟩
  · exact dc.2 ⟨_,_,aB hw ha,aB hw ha,rfl⟩
  · obtain ⟨_,x1,y1,e1,r1⟩:=(af hP ![v,t] _ _).1 h1
    rcases aD e1 with ⟨rfl,rfl⟩
    exact dc.2 ⟨_,_,aB hw r1.2.1,aB hw r1.2.2.1,rfl⟩
 have mk : ∀ x y,f0 v t R0 (aP x y)→dV v t x y:=fun x y hst=>by
  obtain ⟨x',y',hx',hy',ep⟩:=dc.1 (step_prod _ hst)
  rcases aD ep with ⟨rfl,rfl⟩
  refine ⟨ht,hx',hy',fun R hR hcl=>hcl _ (mono (fun z hz => ?_) hst)⟩
  obtain ⟨_,a,b,rfl,hr⟩:=(af hP ![v,t] _ z).1 hz
  exact hr.2.2.2 R hR hcl
 refine ⟨fun h => ?_,fun h=>mk φ ψ h⟩
 let hQ:aR 4 (fun u=>
  f0 (tail u 0) (tail u 1) (tail u 2) (u 0)):=
  ni (ad 0).wk (ad 1).wk (ad 2).wk J
 let R1:=eV (k:=3) (P:=fun q p=>f0 (q 0) (q 1) (q 2) p)
  hQ ![v,t,R0] (iR aG aG)
 have hsub : ∀ z,E z R1→E z R0:=fun z hz=>by
  obtain ⟨hzp,hs⟩:=(af hQ ![v,t,R0] _ z).1 hz
  obtain ⟨a,b,_,_,rfl⟩:=dc.1 hzp
  exact (af hP ![v,t] _ _).2 ⟨hzp,a,b,rfl,mk a b hs⟩
 have hcl : ∀ p,f0 v t R1 p→E p R1:=fun p hp=>
  (af hQ ![v,t,R0] _ p).2 ⟨step_prod p (mono hsub hp),mono hsub hp⟩
 exact ((af hQ ![v,t,R0] _ _).1
  (h.2.2.2 R1 (aZ.2 fun z hz=>((af hQ ![v,t,R0] _ z).1 hz).1) hcl)).2
lemma jU {v t φ:W}
 (ht:E t O) (hφ:E φ aG) : ∃! ψ,dV v t φ ψ:=by
 have memR0 : ∀ a b,dV v t a b→
  E (aP a b) (eV (k:=2)
   (P:=fun q p => ∃ x y,p=aP x y∧dV (q 0) (q 1) x y)
   (cL (cL ((cW (ad 2) (b5 (ad 1) J)).and
    (ic (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 1) J))))
   ![v,t] (iR aG aG)):=fun a b hr=>
  (af _ ![v,t] _ _).2 ⟨dc.2 ⟨a,b,hr.2.1,hr.2.2.1,rfl⟩,a,b,rfl,hr⟩
 have unR0 : ∀ {a b},E (aP a b) (eV (k:=2)
  (P:=fun q p => ∃ x y,p=aP x y∧dV (q 0) (q 1) x y)
  (cL (cL ((cW (ad 2) (b5 (ad 1) J)).and
   (ic (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 1) J))))
  ![v,t] (iR aG aG))→dV v t a b:=fun h=>by
  obtain ⟨_,x,y,e,hr⟩:=(af _ ![v,t] _ _).1 h
  rcases aD e with ⟨rfl,rfl⟩;exact hr
 refine iE (k:=2)
  (P:=fun p z => ∃ y,dV (p 0) (p 1) z y∧
   ∀ y',dV (p 0) (p 1) z y'→y'=y)
  (cL ((ic (ad 0).wk.wk (ad 1).wk.wk J.wk J).and
   (cq ((ic (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 2) J).imp
    (cW J J.wk))))) ![v,t] (fun z hz => ?_) φ hφ
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · refine ⟨cr,(bT ht).2 (Or.inl rfl),fun y' hy' => ?_⟩
   rcases (bT ht).1 hy' with
    e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
    ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩
   · exact (aD e).2
   all_goals exact absurd (a7 (aD e).1).1 (by omega)
 · obtain ⟨_,a',ha',ua⟩:=(af _ _ aG a).1 ha
   obtain ⟨_,b',hb',ub⟩:=(af _ _ aG b).1 hb
   refine ⟨bz a' b',(bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a,b,a',b',memR0 a a' ha',memR0 b b' hb',rfl⟩)))))),fun y' hy' => ?_⟩
   rcases (bT ht).1 hy' with
    e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
    ⟨_,_,c',d',h1,h2,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · rcases aD e with ⟨e1,rfl⟩;rcases la e1 with ⟨rfl,rfl⟩
     rw [ua c' (unR0 h1),ub d' (unR0 h2)]
   all_goals exact absurd (a7 (aD e).1).1 (by omega)
 · obtain ⟨haf,a',ha',ua⟩:=(af _ _ aG a).1 ha
   by_cases hwv:w=v
   · refine ⟨bJ w a,(bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨w,a,hw,haf,hwv,rfl⟩))))))),fun y' hy' => ?_⟩
     rcases (bT ht).1 hy' with
      e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
      ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,hne,_,e⟩
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · rcases aD e with ⟨e1,rfl⟩;rcases jt e1 with ⟨rfl,rfl⟩;rfl
     · rcases jt (aD e).1 with ⟨rfl,rfl⟩;exact (hne hwv).elim
   · refine ⟨bJ w a',(bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨w,a,a',hw,hwv,memR0 a a' ha',rfl⟩))))))),fun y' hy' => ?_⟩
     rcases (bT ht).1 hy' with
      e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
      ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,he,e⟩ | ⟨_,_,c',_,_,h1,e⟩
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · exact absurd (a7 (aD e).1).1 (by omega)
     · rcases jt (aD e).1 with ⟨rfl,rfl⟩;exact (hwv he).elim
     · rcases aD e with ⟨e1,rfl⟩;rcases jt e1 with ⟨rfl,rfl⟩
       rw [ua c' (unR0 h1)]
 · refine ⟨hH (aX v t a) (aX v t b),
    (bT ht).2 (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩)),fun y' hy' => ?_⟩
   rcases (bT ht).1 hy' with
    e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
    ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩
   · exact absurd (a7 (aD e).1).1 (by omega)
   · rcases aD e with ⟨e1,rfl⟩;rcases n0 e1 with ⟨rfl,rfl⟩;rfl
   all_goals exact absurd (a7 (aD e).1).1 (by omega)
 · refine ⟨bn (aX v t a) (aX v t b),
    (bT ht).2 (Or.inr (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩))),fun y' hy' => ?_⟩
   rcases (bT ht).1 hy' with
    e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
    ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · rcases aD e with ⟨e1,rfl⟩;rcases nh e1 with ⟨rfl,rfl⟩;rfl
   all_goals exact absurd (a7 (aD e).1).1 (by omega)
 · refine ⟨fh (aX v t a),
    (bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,ha,rfl⟩)))),fun y' hy' => ?_⟩
   rcases (bT ht).1 hy' with
    e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
    ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · rcases aD e with ⟨e1,rfl⟩;rcases nx e1 with rfl;rfl
   all_goals exact absurd (a7 (aD e).1).1 (by omega)
 · refine ⟨dd n i (hJ v t n g) (aX v t a),
    (bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
     ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩))))),fun y' hy' => ?_⟩
   rcases (bT ht).1 hy' with
    e | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ |
    ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · exact absurd (a7 (aD e).1).1 (by omega)
   · rcases aD e with ⟨e1,rfl⟩;rcases ny e1 with ⟨rfl,rfl,rfl,rfl⟩;rfl
   all_goals exact absurd (a7 (aD e).1).1 (by omega)
def az (v t φ:W):W:=
 jp (k:=3) (P:=fun p y=>dV (p 0) (p 1) (p 2) y)
  (ic (ad 0).wk (ad 1).wk (ad 2).wk J) ![v,t,φ]
lemma io {k:ℕ} {V T A:cZ k}
 (hV:ab k V) (hT:ab k T) (hA:ab k A):
 ab k (fun u=>az (V u) (T u) (A u)):=by
 have h0:ab 3 (fun p=>az (p 0) (p 1) (p 2)):=
  ow (k:=3) (P:=fun p y=>dV (p 0) (p 1) (p 2) y)
   (ic (ad 0).wk (ad 1).wk (ad 2).wk J)
 exact bo (cL (hV.wk.and (cL (hT.wk.wk.and (cL (hA.wk.wk.wk.and
  (h0.reindex (Fin.cases (3:Fin (k+4)) (Fin.cases 2 (Fin.cases 1 (fun _=>0)))))))))))
  fun _ _ _ u y=>⟨fun ⟨vv,ev,tt,et,aa,ea,hy⟩=>by
   have hy':y=az vv tt aa:=hy
   have ev':vv=V u:=ev;have et':tt=T u:=et;have ea':aa=A u:=ea
   rw [hy',ev',et',ea'],
   fun hy=>⟨V u,rfl,T u,rfl,A u,rfl,hy⟩⟩
lemma kE {v t φ:W}
 (ht:E t O) (hφ:E φ aG):dV v t φ (az v t φ):=
 mI _ ![v,t,φ] (jU ht hφ)
lemma f7 {v t φ ψ:W}
 (hr:dV v t φ ψ):az v t φ=ψ:=by
 obtain ⟨_,_,hu⟩:=jU hr.1 hr.2.1
 exact (hu _ (kE hr.1 hr.2.1)).trans (hu ψ hr).symm
lemma a8 {v t φ:W}
 (ht:E t O) (hφ:E φ aG):E (az v t φ) aG:=(kE ht hφ).2.2.1
lemma eJ {v t:W}
 (ht:E t O):az v t cr=cr:=
 f7 ((bT ht).2 (Or.inl rfl))
lemma cP {v t a b:W}
 (ht:E t O) (ha:E a O) (hb:E b O):
 az v t (hH a b)=hH (aX v t a) (aX v t b):=
 f7 ((bT ht).2 (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩)))
lemma aM {v t a b:W}
 (ht:E t O) (ha:E a O) (hb:E b O):
 az v t (bn a b)=bn (aX v t a) (aX v t b):=
 f7 ((bT ht).2 (Or.inr (Or.inr (Or.inl ⟨a,b,ha,hb,rfl⟩))))
lemma cG {v t a:W}
 (ht:E t O) (ha:E a O):
 az v t (fh a)=fh (aX v t a):=
 f7 ((bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,ha,rfl⟩)))))
lemma c4 {v t n i g a:W}
 (ht:E t O) (hn:E n O) (hi:E i O)
 (hg:bs g (am n) O) (ha:E a O):
 az v t (dd n i g a)=dd n i (hJ v t n g) (aX v t a):=
 f7 ((bT ht).2
  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩))))))
lemma a9 {v t a b:W}
 (ht:E t O) (ha:E a aG) (hb:E b aG):
 az v t (bz a b)=bz (az v t a) (az v t b):=
 f7 ((bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
  ⟨a,b,_,_,(af _ ![v,t] _ _).2
   ⟨dc.2 ⟨_,_,ha,a8 ht ha,rfl⟩,_,_,rfl,kE ht ha⟩,
   (af _ ![v,t] _ _).2
    ⟨dc.2 ⟨_,_,hb,a8 ht hb,rfl⟩,_,_,rfl,kE ht hb⟩,
   rfl⟩)))))))
lemma fd {v t a:W}
 (hv:E v O) (ht:E t O) (ha:E a aG):
 az v t (bJ v a)=bJ v a:=
 f7 ((bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inl ⟨v,a,hv,ha,rfl,rfl⟩))))))))
lemma a3 {v t w a:W}
 (ht:E t O) (hw:E w O) (ha:E a aG) (hne:w≠v):
 az v t (bJ w a)=bJ w (az v t a):=
 f7 ((bT ht).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr ⟨w,a,_,hw,hne,(af _ ![v,t] _ _).2
   ⟨dc.2 ⟨_,_,ha,a8 ht ha,rfl⟩,_,_,rfl,kE ht ha⟩,
   rfl⟩))))))))
lemma dx {v t φ:W}
 (ht:E t O) (hφ:E φ aG) (hnf : ¬ aW v φ):az v t φ=φ:=by
 refine iE (k:=2) (P:=fun p z => ¬ aW (p 0) z→az (p 0) (p 1) z=z)
  ((e8 (ad 0).wk J).not.imp
   (cW (io (ad 0).wk (ad 1).wk J) J))
  ![v,t] ?_ φ hφ hnf
 intro z hz hnfz;change ¬ aW v z at hnfz;change az v t z=z
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · exact eJ ht
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   change ¬ aW v a→az v t a=a at iha
   change ¬ aW v b→az v t b=b at ihb
   rw [a9 ht haf hbf,
    iha fun h=>hnfz ((bW haf hbf).2 (Or.inl h)),
    ihb fun h=>hnfz ((bW haf hbf).2 (Or.inr h))]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   change ¬ aW v a→az v t a=a at iha
   by_cases hwv:w=v
   · subst hwv;exact fd hw ht haf
   · rw [a3 ht hw haf hwv,
      iha fun h=>hnfz ((cl hw haf).2 ⟨Ne.symm hwv,h⟩)]
 · rw [cP ht ha hb,
    aX,if_neg (fun e=>hnfz ((dB ha hb).2 (Or.inl e.symm))),
    aX,if_neg (fun e=>hnfz ((dB ha hb).2 (Or.inr e.symm)))]
 · rw [aM ht ha hb,
    aX,if_neg (fun e=>hnfz ((cp ha hb).2 (Or.inl e.symm))),
    aX,if_neg (fun e=>hnfz ((cp ha hb).2 (Or.inr e.symm)))]
 · rw [cG ht ha,aX,if_neg (fun e=>hnfz ((fA ha).2 e.symm))]
 · rw [c4 ht hn hi hg ha,
    aX,if_neg (fun e=>hnfz ((df hn hi hg ha).2 (Or.inl e.symm)))]
   congr 2
   exact jQ (cM ht hg).1 hg.1 rfl fun r hr=>by
    rw [dR hr,aX,
     if_neg (fun e=>hnfz ((df hn hi hg ha).2 (Or.inr ⟨r,hr,e.symm⟩)))]
lemma go {u v t φ:W}
 (ht:E t O) (hφ:E φ aG) (hu:aW u (az v t φ)):
 (u≠v∧aW u φ)∨(u=t∧aW v φ):=by
 have sw : ∀ a,u=aX v t a→(u≠v∧u=a)∨(u=t∧v=a):=fun a e=>by
  unfold aX at e;split_ifs at e with h
  · exact Or.inr ⟨e,h.symm⟩
  · exact Or.inl ⟨e ▸ h,e⟩
 refine iE (k:=3)
  (P:=fun p z=>aW (p 0) (az (p 1) (p 2) z)→
   (p 0≠p 1∧aW (p 0) z)∨(p 0=p 2∧aW (p 1) z))
  ((e8 (ad 0).wk (io (ad 1).wk (ad 2).wk J)).imp
   (((cW (ad 0).wk (ad 1).wk).not.and (e8 (ad 0).wk J)).or
    ((cW (ad 0).wk (ad 2).wk).and (e8 (ad 1).wk J))))
  ![u,v,t] ?_ φ hφ hu
 intro z hz huz;change aW u (az v t z) at huz
 change (u≠v∧aW u z)∨(u=t∧aW v z)
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · rw [eJ ht] at huz;exact (d3 u huz).elim
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   rw [a9 ht haf hbf,bW (a8 ht haf) (a8 ht hbf)] at huz
   rcases huz.imp iha ihb with (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)
   · exact Or.inl ⟨h1,(bW haf hbf).2 (Or.inl h2)⟩
   · exact Or.inr ⟨h1,(bW haf hbf).2 (Or.inl h2)⟩
   · exact Or.inl ⟨h1,(bW haf hbf).2 (Or.inr h2)⟩
   · exact Or.inr ⟨h1,(bW haf hbf).2 (Or.inr h2)⟩
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   by_cases hwv:w=v
   · subst hwv;rw [fd hw ht haf] at huz
     exact Or.inl ⟨((cl hw haf).1 huz).1,huz⟩
   · rw [a3 ht hw haf hwv,cl hw (a8 ht haf)] at huz
     rcases iha huz.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact Or.inl ⟨h1,(cl hw haf).2 ⟨huz.1,h2⟩⟩
     · exact Or.inr ⟨h1,(cl hw haf).2 ⟨Ne.symm hwv,h2⟩⟩
 · rw [cP ht ha hb,
    dB (aQ ht ha) (aQ ht hb)] at huz
   rcases huz.imp (sw a) (sw b) with (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)
   · exact Or.inl ⟨h1,(dB ha hb).2 (Or.inl h2)⟩
   · exact Or.inr ⟨h1,(dB ha hb).2 (Or.inl h2)⟩
   · exact Or.inl ⟨h1,(dB ha hb).2 (Or.inr h2)⟩
   · exact Or.inr ⟨h1,(dB ha hb).2 (Or.inr h2)⟩
 · rw [aM ht ha hb,
    cp (aQ ht ha) (aQ ht hb)] at huz
   rcases huz.imp (sw a) (sw b) with (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)
   · exact Or.inl ⟨h1,(cp ha hb).2 (Or.inl h2)⟩
   · exact Or.inr ⟨h1,(cp ha hb).2 (Or.inl h2)⟩
   · exact Or.inl ⟨h1,(cp ha hb).2 (Or.inr h2)⟩
   · exact Or.inr ⟨h1,(cp ha hb).2 (Or.inr h2)⟩
 · rw [cG ht ha,fA (aQ ht ha)] at huz
   exact (sw a huz).imp (fun ⟨h1,h2⟩=>⟨h1,(fA ha).2 h2⟩)
    (fun ⟨h1,h2⟩=>⟨h1,(fA ha).2 h2⟩)
 · rw [c4 ht hn hi hg ha,
    df hn hi (cM ht hg) (aQ ht ha)] at huz
   rcases huz with h0 | ⟨r,hr,h0⟩
   · exact (sw a h0).imp (fun ⟨h1,h2⟩=>⟨h1,(df hn hi hg ha).2 (Or.inl h2)⟩)
      (fun ⟨h1,h2⟩=>⟨h1,(df hn hi hg ha).2 (Or.inl h2)⟩)
   · rw [dR hr] at h0
     exact (sw _ h0).imp
      (fun ⟨h1,h2⟩=>⟨h1,(df hn hi hg ha).2 (Or.inr ⟨r,hr,h2⟩)⟩)
      (fun ⟨h1,h2⟩=>⟨h1,(df hn hi hg ha).2 (Or.inr ⟨r,hr,h2⟩)⟩)
lemma iF {w v t φ:W}
 (ht:E t O) (hφ:E φ aG):ce w (az v t φ)↔ce w φ:=by
 refine iE (k:=3)
  (P:=fun p z=>ce (p 0) (az (p 1) (p 2) z)↔ce (p 0) z)
  ((iK (ad 0).wk (io (ad 1).wk (ad 2).wk J)).iff
   (iK (ad 0).wk J)) ![w,v,t] ?_ φ hφ
 intro z hz;change ce w (az v t z)↔ce w z
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨u,a,hu,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · rw [eJ ht]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   have ea:ce w (az v t a)↔ce w a:=iha
   have eb:ce w (az v t b)↔ce w b:=ihb
   rw [a9 ht haf hbf,dC (a8 ht haf) (a8 ht hbf),
    dC haf hbf,ea,eb]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   have ea:ce w (az v t a)↔ce w a:=iha
   by_cases huv:u=v
   · subst huv;rw [fd hu ht haf]
   · rw [a3 ht hu haf huv,dn hu (a8 ht haf),
      dn hu haf,ea]
 · rw [cP ht ha hb]
   exact ⟨fun h=>(bf (by omega) h).elim,fun h=>(bf (by omega) h).elim⟩
 · rw [aM ht ha hb]
   exact ⟨fun h=>(bf (by omega) h).elim,fun h=>(bf (by omega) h).elim⟩
 · rw [cG ht ha]
   exact ⟨fun h=>(bf (by omega) h).elim,fun h=>(bf (by omega) h).elim⟩
 · rw [c4 ht hn hi hg ha]
   exact ⟨fun h=>(bf (by omega) h).elim,fun h=>(bf (by omega) h).elim⟩
lemma nz {v c φ:W}
 (hc:E c O) (hφ:E φ aG) (hnf : ¬ aW c φ):
 bH c v (az v c φ):=by
 refine iE (k:=2)
  (P:=fun p z => ¬ aW (p 1) z→bH (p 1) (p 0) (az (p 0) (p 1) z))
  ((e8 (ad 1).wk J).not.imp
   (gw (ad 1).wk (ad 0).wk (io (ad 0).wk (ad 1).wk J)))
  ![v,c] ?_ φ hφ hnf
 intro z hz hnfz;change ¬ aW c z at hnfz;change bH c v (az v c z)
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · rw [eJ hc];exact lb _ _
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   rw [a9 hc haf hbf]
   exact (jz (a8 hc haf) (a8 hc hbf)).2
    ⟨iha fun h=>hnfz ((bW haf hbf).2 (Or.inl h)),
     ihb fun h=>hnfz ((bW haf hbf).2 (Or.inr h))⟩
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   by_cases hwv:w=v
   · subst hwv;rw [fd hw hc haf];exact (gO hw haf).2 (Or.inl hnfz)
   · rw [a3 hc hw haf hwv]
     by_cases hcw:c=w
     · exact (gO hw (a8 hc haf)).2
        (Or.inl fun h=>((cl hw (a8 hc haf)).1 h).1 hcw)
     · exact (gO hw (a8 hc haf)).2 (Or.inr
        ⟨hwv,iha fun h=>hnfz ((cl hw haf).2 ⟨hcw,h⟩)⟩)
 · rw [cP hc ha hb]
   exact mn _ _ (aQ hc ha) (aQ hc hb)
 · rw [aM hc ha hb]
   exact l4 _ _ (aQ hc ha) (aQ hc hb)
 · rw [cG hc ha];exact lF _ _ (aQ hc ha)
 · rw [c4 hc hn hi hg ha]
   exact lG _ _ hn hi (cM hc hg) (aQ hc ha)
lemma mq {v c φ:W}
 (hv:E v O) (hc:E c O) (hφ:E φ aG)
 (hnf : ¬ aW c φ) (hsf:bH v c φ):
 az c v (az v c φ)=φ:=by
 have sw : ∀ a,c≠a→aX c v (aX v c a)=a:=fun a hne=>by
  unfold aX;by_cases h:a=v
  · rw [if_pos h,if_pos rfl,h]
  · rw [if_neg h,if_neg (Ne.symm hne)]
 refine iE (k:=2)
  (P:=fun p z => ¬ aW (p 1) z→bH (p 0) (p 1) z→
   az (p 1) (p 0) (az (p 0) (p 1) z)=z)
  ((e8 (ad 1).wk J).not.imp ((gw (ad 0).wk (ad 1).wk J).imp
   (cW (io (ad 1).wk (ad 0).wk (io (ad 0).wk (ad 1).wk J)) J)))
  ![v,c] ?_ φ hφ hnf hsf
 intro z hz hnfz hsfz;change ¬ aW c z at hnfz;change bH v c z at hsfz
 change az c v (az v c z)=z
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · rw [eJ hc,eJ hv]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   obtain ⟨s1,s2⟩:=(jz haf hbf).1 hsfz
   have ea:az c v (az v c a)=a:=
    iha (fun h=>hnfz ((bW haf hbf).2 (Or.inl h))) s1
   have eb:az c v (az v c b)=b:=
    ihb (fun h=>hnfz ((bW haf hbf).2 (Or.inr h))) s2
   rw [a9 hc haf hbf,a9 hv (a8 hc haf) (a8 hc hbf),ea,eb]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   by_cases hwv:w=v
   · subst hwv;rw [fd hw hc haf,dx hv (aB hw haf) hnfz]
   · rcases (gO hw haf).1 hsfz with hnfv | ⟨hwc,s1⟩
     · rw [dx hc (aB hw haf) hnfv,
        dx hv (aB hw haf) hnfz]
     · have ea:az c v (az v c a)=a:=
        iha (fun h=>hnfz ((cl hw haf).2 ⟨Ne.symm hwc,h⟩)) s1
       rw [a3 hc hw haf hwv,a3 hv hw (a8 hc haf) hwc,ea]
 · rw [cP hc ha hb,cP hv (aQ hc ha) (aQ hc hb),
    sw a (fun e=>hnfz ((dB ha hb).2 (Or.inl e))),
    sw b (fun e=>hnfz ((dB ha hb).2 (Or.inr e)))]
 · rw [aM hc ha hb,aM hv (aQ hc ha) (aQ hc hb),
    sw a (fun e=>hnfz ((cp ha hb).2 (Or.inl e))),
    sw b (fun e=>hnfz ((cp ha hb).2 (Or.inr e)))]
 · rw [cG hc ha,cG hv (aQ hc ha),
    sw a (fun e=>hnfz ((fA ha).2 e))]
 · rw [c4 hc hn hi hg ha,
    c4 hv hn hi (cM hc hg) (aQ hc ha),
    sw a (fun e=>hnfz ((df hn hi hg ha).2 (Or.inl e)))]
   congr 2
   exact jQ (cM hv (cM hc hg)).1 hg.1 rfl fun r hr=>by
    rw [dR hr,dR hr,
     sw _ (fun e=>hnfz ((df hn hi hg ha).2 (Or.inr ⟨r,hr,e⟩)))]
def gi (φ b:W):Prop:=
 E b O ∧ ∀ u,aW u φ∨ce u φ→E u b
lemma jG {k:ℕ} {A B:cZ k} (hA:ab k A) (hB:ab k B):
 aR k (fun u=>gi (A u) (B u)):=
 (au hB aS).and (cq (((e8 J hA.wk).or (iK J hA.wk)).imp
  (au J hB.wk)))
lemma nA {φ:W}
 (hφ:E φ aG) : ∃ b,gi φ b:=by
 refine iE (k:=0) (P:=fun _ z => ∃ b,gi z b)
  (cL (jG J.wk J)) (default:Fin 0→W) (fun z hz => ?_) φ hφ
 have two : ∀ a b:W,E a O→E b O → ∃ m,E m O∧E a m∧E b m:=fun a b ha hb=>
  ⟨d7 (am a) (am b),dQ (ae ha) (ae hb),
   gn (ae hb) (ap.2 (Or.inr rfl)),
   fr (ae ha) (ae hb) (ap.2 (Or.inr rfl))⟩
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · exact ⟨ay,bt,fun u hu=>
    hu.elim (fun h=>(d3 u h).elim) (fun h=>(bf (by omega) h).elim)⟩
 · obtain ⟨haf,b1,hb1o,hb1⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,b2,hb2o,hb2⟩:=(af _ _ aG b).1 hb
   refine ⟨d7 b1 b2,dQ hb1o hb2o,fun u hu => ?_⟩
   rw [bW haf hbf,dC haf hbf] at hu
   rcases hu with (h | h) | (h | h)
   · exact gn hb2o (hb1 u (Or.inl h))
   · exact fr hb1o hb2o (hb2 u (Or.inl h))
   · exact gn hb2o (hb1 u (Or.inr h))
   · exact fr hb1o hb2o (hb2 u (Or.inr h))
 · obtain ⟨haf,b1,hb1o,hb1⟩:=(af _ _ aG a).1 ha
   refine ⟨d7 (am w) b1,dQ (ae hw) hb1o,fun u hu => ?_⟩
   rw [cl hw haf,dn hw haf] at hu
   rcases hu with ⟨_,h⟩ | (rfl | h)
   · exact fr (ae hw) hb1o (hb1 u (Or.inl h))
   · exact gn hb1o (ap.2 (Or.inr rfl))
   · exact fr (ae hw) hb1o (hb1 u (Or.inr h))
 · obtain ⟨m,hm,h1,h2⟩:=two a b ha hb
   refine ⟨m,hm,fun u hu=>hu.elim (fun h => ?_) (fun h=>(bf (by omega) h).elim)⟩
   rcases (dB ha hb).1 h with rfl | rfl <;> assumption
 · obtain ⟨m,hm,h1,h2⟩:=two a b ha hb
   refine ⟨m,hm,fun u hu=>hu.elim (fun h => ?_) (fun h=>(bf (by omega) h).elim)⟩
   rcases (cp ha hb).1 h with rfl | rfl <;> assumption
 · refine ⟨am a,ae ha,fun u hu=>
    hu.elim (fun h => ?_) (fun h=>(bf (by omega) h).elim)⟩
   rw [(fA ha).1 h];exact ap.2 (Or.inr rfl)
 · obtain ⟨bg,hbgo,hbg⟩:=lR (ae hn) g hg
   refine ⟨d7 (am a) bg,dQ (ae ha) hbgo,
    fun u hu=>hu.elim (fun h => ?_) (fun h=>(bf (by omega) h).elim)⟩
   rcases (df hn hi hg ha).1 h with rfl | ⟨r,hr,rfl⟩
   · exact gn hbgo (ap.2 (Or.inr rfl))
   · exact fr (ae ha) hbgo (hbg r hr)
def gx (φ:W):W:=
 jp (k:=1) (P:=fun p b=>gi (p 0) b ∧ ∀ b',E b' b → ¬ gi (p 0) b')
  ((jG (ad 0).wk J).and
   (cq ((au J J.wk).imp (jG (ad 0).wk.wk J).not))) (fun _=>φ)
lemma oT {k:ℕ} {A:cZ k} (hA:ab k A):
 ab k (fun u=>gx (A u)):=by
 have h0:ab 1 (fun p=>gx (p 0)):=
  ow (k:=1) (P:=fun p b=>gi (p 0) b ∧ ∀ b',E b' b → ¬ gi (p 0) b')
   ((jG (ad 0).wk J).and
    (cq ((au J J.wk).imp (jG (ad 0).wk.wk J).not)))
 exact bo (cL (hA.wk.and (h0.reindex (Fin.cases (1:Fin (k+2)) (fun _=>0)))))
  fun _ _ _ u y=>⟨fun ⟨a,ea,hy⟩=>
   (hy:y=gx a).trans (congrArg gx ea),
   fun hy=>⟨A u,rfl,hy⟩⟩
lemma lp {φ:W}
 (hφ:E φ aG):gi φ (gx φ):=by
 obtain ⟨b0,hb0⟩:=nA hφ
 let S:=eV (k:=1) (P:=fun p b=>gi (p 0) b)
  (jG (ad 0).wk J) (fun _=>φ) O
 obtain ⟨m,hm,hmin⟩:=eZ S ⟨b0,(af _ _ O b0).2 ⟨hb0.1,hb0⟩⟩
 obtain ⟨hmo,hmv⟩:=(af _ _ O m).1 hm
 have hle : ∀ b',E b' m → ¬ gi φ b':=fun b' hb' hv=>
  hmin b' ((af _ _ O b').2 ⟨de.1 b' m hb' hmo,hv⟩) hb'
 have hu : ∃! b,gi φ b ∧ ∀ b',E b' b → ¬ gi φ b':=
  ⟨m,⟨hmv,hle⟩,fun y ⟨hyv,hyl⟩=>by
   rcases cg (aw hyv.1) (aw hmo) with h | h | h
   · exact (hle y h hyv).elim
   · exact h
   · exact (hyl m h hmv).elim⟩
 exact (mI (k:=1)
  (P:=fun p b=>gi (p 0) b ∧ ∀ b',E b' b → ¬ gi (p 0) b')
  ((jG (ad 0).wk J).and
   (cq ((au J J.wk).imp (jG (ad 0).wk.wk J).not)))
  (fun _=>φ) hu).1
def kU (χ:W):Prop:=
 (∃ φ ψ,E φ aG∧E ψ aG∧χ=bz φ (bz ψ φ))∨
 (∃ φ ψ θ,E φ aG∧E ψ aG∧E θ aG∧
  χ=bz (bz φ (bz ψ θ)) (bz (bz φ ψ) (bz φ θ)))∨
 (∃ φ ψ,E φ aG∧E ψ aG∧χ=bz (bz (fZ φ) (fZ ψ)) (bz ψ φ))∨
 (∃ v t φ,E v O∧E t O∧E φ aG∧bH v t φ∧
  χ=bz (bJ v φ) (az v t φ))∨
 (∃ v φ ψ,E v O∧E φ aG∧E ψ aG∧
  χ=bz (bJ v (bz φ ψ)) (bz (bJ v φ) (bJ v ψ)))∨
 (∃ v φ,E v O∧E φ aG ∧ ¬ aW v φ∧χ=bz φ (bJ v φ))∨
 (∃ u,E u O∧χ=hH u u)∨
 (∃ v u w φ,E v O∧E u O∧E w O∧E φ aG∧
  bH v u φ∧bH v w φ∧
  χ=bz (hH u w) (bz (az v u φ) (az v w φ)))
lemma qp {k:ℕ} {X:cZ k} (hX:ab k X):aR k (fun u=>kU (X u)):=
 (cL (cL ((au (ad 1) gc).and ((au J gc).and
  (cW hX.wk.wk (d2 (ad 1) (d2 J (ad 1)))))))).or <|
 (cL (cL (cL ((au (ad 2) gc).and ((au (ad 1) gc).and ((au J gc).and
  (cW hX.wk.wk.wk (d2 (d2 (ad 2) (d2 (ad 1) J))
   (d2 (d2 (ad 2) (ad 1)) (d2 (ad 2) J)))))))))).or <|
 (cL (cL ((au (ad 1) gc).and ((au J gc).and
  (cW hX.wk.wk (d2 (d2 (lo (ad 1)) (lo J)) (d2 J (ad 1)))))))).or <|
 (cL (cL (cL ((au (ad 2) aS).and ((au (ad 1) aS).and ((au J gc).and
  ((gw (ad 2) (ad 1) J).and
   (cW hX.wk.wk.wk (d2 (eU (ad 2) J)
    (io (ad 2) (ad 1) J)))))))))).or <|
 (cL (cL (cL ((au (ad 2) aS).and ((au (ad 1) gc).and ((au J gc).and
  (cW hX.wk.wk.wk (d2 (eU (ad 2) (d2 (ad 1) J))
   (d2 (eU (ad 2) (ad 1)) (eU (ad 2) J)))))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J gc).and
  ((e8 (ad 1) J).not.and
   (cW hX.wk.wk (d2 J (eU (ad 1) J)))))))).or <|
 (cL ((au J aS).and (cW hX.wk (mW J J)))).or <|
 cL (cL (cL (cL ((au (ad 3) aS).and ((au (ad 2) aS).and
  ((au (ad 1) aS).and ((au J gc).and
   ((gw (ad 3) (ad 2) J).and
    ((gw (ad 3) (ad 1) J).and
     (cW hX.wk.wk.wk.wk (d2 (mW (ad 2) (ad 1))
      (d2 (io (ad 3) (ad 2) J)
       (io (ad 3) (ad 1) J)))))))))))))
lemma mt {χ:W}
 (h:kU χ):E χ aG:=by
 rcases h with ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,c,ha,hb,hc,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ |
  ⟨v,t,a,hv,ht,ha,_,rfl⟩ | ⟨v,a,b,hv,ha,hb,rfl⟩ | ⟨v,a,hv,ha,_,rfl⟩ |
  ⟨u,hu,rfl⟩ | ⟨_,u,w,a,_,hu,hw,ha,_,_,rfl⟩
 · exact ar ha (ar hb ha)
 · exact ar (ar ha (ar hb hc)) (ar (ar ha hb) (ar ha hc))
 · exact ar (ar (aV ha) (aV hb)) (ar hb ha)
 · exact ar (aB hv ha) (a8 ht ha)
 · exact ar (aB hv (ar ha hb)) (ar (aB hv ha) (aB hv hb))
 · exact ar ha (aB hv ha)
 · exact bS hu hu
 · exact ar (bS hu hw) (ar (a8 hu ha) (a8 hw ha))
lemma kj:aR 1 (fun u => ∀ S,E S (bA aG)→
 (∀ z,(kU z ∨ ∃ w φ,E w O∧E φ S∧z=bJ w φ)→E z S)→E (u 0) S):=
 cq ((au J (gM gc)).imp
  ((cq (((qp J).or (cL (cL ((au (ad 1) aS).and
   ((au J (ad 3)).and (cW (ad 2) (eU (ad 1) J))))))).imp
    (au J J.wk))).imp (au J.wk J)))
def iY:W:=
 eV (k:=0) (P:=fun _ x => ∀ S,E S (bA aG)→
  (∀ z,(kU z ∨ ∃ w φ,E w O∧E φ S∧z=bJ w φ)→E z S)→E x S)
  kj default aG
lemma pz {k:ℕ}:ab k (fun _=>iY):=
 bo ((pR (k:=0) gc
  (P:=fun _ x => ∀ S,E S (bA aG)→
   (∀ z,(kU z ∨ ∃ w φ,E w O∧E φ S∧z=bJ w φ)→E z S)→E x S)
  kj).reindex (fun _=>0)) fun _ _ _ _ _=>Iff.rfl
lemma pV {χ:W} (h:kU χ):
 E χ iY:=
 (af kj default aG χ).2 ⟨mt h,fun _ _ hcl=>hcl χ (Or.inl h)⟩
lemma qf {w χ:W}
 (hw:E w O) (h:E χ iY):E (bJ w χ) iY:=by
 obtain ⟨hf,hmem⟩:=(af kj default aG χ).1 h
 exact (af kj default aG _).2 ⟨aB hw hf,
  fun S hS hcl=>hcl _ (Or.inr ⟨w,χ,hw,hmem S hS hcl,rfl⟩)⟩
def cX (Γ φ:W):Prop:=
 E φ aG ∧ ∃ l,E l O ∧ ∃ p,bs p (am l) aG∧aC p l=φ∧
  ∀ r,E r (am l)→E (aC p r) Γ ∨ E (aC p r) iY∨
   ∃ a b,E a r∧E b r∧aC p b=bz (aC p a) (aC p r)
lemma oM {k:ℕ} {G A:cZ k} (hG:ab k G) (hA:ab k A):
 aR k (fun u=>cX (G u) (A u)):=
 (au hA gc).and <| cL ((au J aS).and <|
  cL ((gu J (bM J.wk) gc).and <|
   (cW (cD J J.wk) hA.wk.wk).and <|
   cq ((au J (bM (ad 2))).imp <|
    (au (cD J.wk J) hG.wk.wk.wk).or <|
    (au (cD J.wk J) pz).or <|
    cL (cL ((au (ad 1) (ad 2)).and ((au J (ad 2)).and
     (cW (cD (ad 3) J)
      (d2 (cD (ad 3) (ad 1)) (cD (ad 3) (ad 2))))))))))
lemma mu {Γ φ:W}
 (hφ:E φ aG) (h:E φ Γ ∨ E φ iY):cX Γ φ:=by
 let p:=gK (k:=1) (F:=fun q _=>q 0) (ad 0).wk (fun _=>φ) (am ay)
 refine ⟨hφ,ay,bt,p,
  cC _ (fun _=>φ) _ aG (fun _ _=>hφ),
  bw _ (fun _=>φ) (ap.2 (Or.inr rfl)),fun r hr => ?_⟩
 rw [bw (k:=1) (F:=fun q _=>q 0) (ad 0).wk (fun _=>φ) hr]
 exact h.imp_right Or.inl
lemma fF {Γ φ:W}
 (hφ:E φ aG) (h:E φ Γ):cX Γ φ:=mu hφ (Or.inl h)
lemma jV (Γ : W) {φ:W}
 (h:kU φ):cX Γ φ:=mu (mt h) (Or.inr (pV h))
lemma oN (Γ : W) {φ:W}
 (h:E φ iY):cX Γ φ:=
 mu ((af kj default aG φ).1 h).1 (Or.inr h)
lemma kk {Γ Δ φ:W}
 (hsub : ∀ z,E z Γ → E z Δ) (hp:cX Γ φ):cX Δ φ:=by
 rcases hp with ⟨hφ,l,hl,p,hpf,hpl,hst⟩
 exact ⟨hφ,l,hl,p,hpf,hpl,fun r hr=>(hst r hr).imp_left (hsub _)⟩
lemma qg:ab 2 (fun q=>
 jp (k:=2) (P:=fun z d=>E d O∧dE (z 0) d=z 1)
  ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk)) q):=
 ow ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk))
lemma dX {Γ φ ψ:W}
 (h1:cX Γ (bz φ ψ)) (h2:cX Γ φ):cX Γ ψ:=by
 rcases h1 with ⟨himp,l1,hl1,p1,hp1,he1,hs1⟩
 rcases h2 with ⟨_,l2,hl2,p2,hp2,he2,hs2⟩
 have hψ:E ψ aG:=by
  rcases py himp with e | ⟨_,_,_,hb,e⟩ | ⟨_,_,_,_,e⟩ |
   ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩
  · exact absurd (a7 e).1 (by omega)
  · exact (la e).2 ▸ hb
  all_goals exact absurd (a7 e).1 (by omega)
 let s1:=am l1
 have hs1o:=ae hl1
 let tot:=dE s1 (am l2)
 have htoto:=dA hs1o (ae hl2)
 let hsub6:ab 6 (fun u=>
  jp (k:=2) (P:=fun z d=>E d O∧dE (z 0) d=z 1)
   ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk))
   ![tail u 0,u 0]):=
  bo (cL ((ad 0).wk.wk.and (cL (J.wk.wk.and
   (qg.reindex (Fin.cases (2:Fin 9) (Fin.cases 1 (fun _=>0))))))))
   fun _ _ _ u y=>⟨fun ⟨a,ea,b,eb,hy⟩=>by
    have ea':a=tail u 0:=ea;have eb':b=u 0:=eb
    have hy':y=jp (k:=2) (P:=fun z d=>E d O∧dE (z 0) d=z 1)
     ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk)) ![a,b]:=hy
    rw [hy',ea',eb'],
    fun hy=>⟨tail u 0,rfl,u 0,rfl,hy⟩⟩
 let hF:ab 6 (fun u=>
  if E (u 0) (tail u 0) then aC (tail u 1) (u 0)
  else if u 0=tail u 3 then tail u 4
  else aC (tail u 2)
   (jp (k:=2) (P:=fun z d=>E d O∧dE (z 0) d=z 1)
    ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk))
    ![tail u 0,u 0])):=
  kb (au J (ad 0).wk) (cD (ad 1).wk J)
   (kb (cW J (ad 3).wk) (ad 4).wk (cD (ad 2).wk hsub6))
 have sub_eq : ∀ d,E d O→
  jp (k:=2) (P:=fun q z=>E z O∧dE (q 0) z=q 1)
   ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk))
   ![s1,dE s1 d]=d:=fun d hd=>
  kR _ ![s1,dE s1 d] ⟨hd,rfl⟩ fun z ⟨hz,ez⟩=>by
   rcases cg (aw hz) (aw hd) with h | h | h
   · exact (b7 _ (ez ▸ cE hs1o hz hd h)).elim
   · exact h
   · exact (b7 _ (ez.symm ▸ cE hs1o hd hz h)).elim
 have add_ge : ∀ d,E d O → ¬ E (dE s1 d) s1:=fun d hd hlt=>by
  rcases jc (aw hd) with rfl | hpos
  · rw [eR] at hlt;exact b7 s1 hlt
  · have hgt:=cE hs1o bt hd hpos
    rw [eR] at hgt;exact ij hlt hgt
 have s1_lt_tot:E s1 tot:=by
  have hgt:=cE hs1o bt (ae hl2)
   ((jc (aw (ae hl2))).resolve_left (eH l2))
  rwa [eR] at hgt
 have split_r : ∀ r,E r tot→E r s1 ∨ ∃ d,E d (am l2)∧r=dE s1 d:=
  bE (k:=1)
   (P:=fun q k => ∀ x,E x (dE (q 0) k)→E x (q 0) ∨ ∃ d,E d k∧x=dE (q 0) d)
   (cq ((au J (kC (ad 0).wk.wk J.wk)).imp
    ((au J (ad 0).wk.wk).or (cL ((au J (ad 2)).and
     (cW J.wk (kC (ad 0).wk.wk.wk J))))))) (fun _=>s1)
   (fun x hx=>Or.inl ((eR s1) ▸ hx))
   (fun k hko ih x hx=>by
    have hx':E x (dE s1 (am k)):=hx
    rw [gh s1 hko] at hx'
    rcases ap.1 hx' with hlt | rfl
    · exact (ih x hlt).imp_right fun ⟨d,hd,e⟩=>⟨d,ap.2 (Or.inl hd),e⟩
    · exact Or.inr ⟨k,ap.2 (Or.inr rfl),rfl⟩) (am l2) (ae hl2)
 let p:=gK (k:=5)
  (F:=fun q r=>if E r (q 0) then aC (q 1) r else if r=q 3 then q 4
   else aC (q 2) (jp (k:=2) (P:=fun z d=>E d O∧dE (z 0) d=z 1)
    ((au J aS).and (cW (kC (ad 0).wk J) (ad 1).wk)) ![q 0,r]))
  hF ![s1,p1,p2,tot,ψ] (am tot)
 have app1 : ∀ r,E r s1→aC p r=aC p1 r:=fun r hr=>by
  rw [bw hF ![s1,p1,p2,tot,ψ] (ap.2 (Or.inl (aO htoto hr s1_lt_tot)))]
  exact if_pos hr
 have app2 : ∀ d,E d (am l2)→aC p (dE s1 d)=aC p2 d:=fun d hd=>by
  have hdo:=de.1 d _ hd (ae hl2)
  have hlt:E (dE s1 d) tot:=cE hs1o hdo (ae hl2) hd
  rw [bw hF ![s1,p1,p2,tot,ψ] (ap.2 (Or.inl hlt))]
  change (if E (dE s1 d) s1 then aC p1 (dE s1 d)
   else if dE s1 d=tot then ψ else aC p2 _)=aC p2 d
  rw [if_neg (add_ge d hdo),if_neg (fun e:dE s1 d=tot=>b7 tot (e ▸ hlt))]
  exact congrArg (aC p2) (sub_eq d hdo)
 have appt:aC p tot=ψ:=by
  rw [bw hF ![s1,p1,p2,tot,ψ] (ap.2 (Or.inr rfl))]
  change (if E tot s1 then aC p1 tot else if tot=tot then ψ else aC p2 _)=ψ
  rw [if_neg (add_ge _ (ae hl2)),if_pos rfl]
 refine ⟨hψ,tot,htoto,p,cC hF _ _ aG (fun r hr => ?_),appt,fun r hr => ?_⟩
 · change E (if E r s1 then aC p1 r else if r=tot then ψ else aC p2 _) aG
   rcases ap.1 hr with hlt | rfl
   · rcases split_r r hlt with h | ⟨d,hd,rfl⟩
     · rw [if_pos h];exact bV hp1 h
     · have hdo:=de.1 d _ hd (ae hl2)
       rw [if_neg (add_ge d hdo),if_neg (fun e:dE s1 d=tot=>b7 tot (e ▸ hlt))]
       exact (congrArg (aC p2) (sub_eq d hdo)).symm ▸ bV hp2 hd
   · rw [if_neg (add_ge _ (ae hl2)),if_pos rfl];exact hψ
 · rcases ap.1 hr with hlt | rfl
   · rcases split_r r hlt with h | ⟨d,hd,rfl⟩
     · rw [app1 r h]
       refine (hs1 r h).imp_right fun h'=>h'.imp_right fun ⟨a,b,ha,hb,e⟩=>
        ⟨a,b,ha,hb,?_⟩
       rw [app1 b (aO hs1o hb h),app1 a (aO hs1o ha h),e]
     · rw [app2 d hd]
       have hdo:=de.1 d _ hd (ae hl2)
       refine (hs2 d hd).imp_right fun h'=>h'.imp_right fun ⟨a,b,ha,hb,e⟩=>
        ⟨dE s1 a,dE s1 b,
         cE hs1o (de.1 a d ha hdo) hdo ha,
         cE hs1o (de.1 b d hb hdo) hdo hb,?_⟩
       rw [app2 b (aO (ae hl2) hb hd),
        app2 a (aO (ae hl2) ha hd),e]
   · refine Or.inr (Or.inr ⟨dE s1 l2,l1,
      cE hs1o hl2 (ae hl2) (ap.2 (Or.inr rfl)),
      aO htoto (ap.2 (Or.inr rfl)) s1_lt_tot,?_⟩)
     rw [appt,app1 l1 (ap.2 (Or.inr rfl)),app2 l2 (ap.2 (Or.inr rfl)),he1,he2]
lemma nB (Γ : W) {φ ψ:W}
 (hφ:E φ aG) (hψ:E ψ aG):cX Γ (bz φ (bz ψ φ)):=
 jV Γ (Or.inl ⟨φ,ψ,hφ,hψ,rfl⟩)
lemma qh (Γ : W) {φ ψ θ:W}
 (hφ:E φ aG) (hψ:E ψ aG) (hθ:E θ aG):
 cX Γ (bz (bz φ (bz ψ θ)) (bz (bz φ ψ) (bz φ θ))):=
 jV Γ (Or.inr (Or.inl ⟨φ,ψ,θ,hφ,hψ,hθ,rfl⟩))
lemma qq (Γ : W) {φ:W}
 (hφ:E φ aG):cX Γ (bz φ φ):=
 dX (dX (qh Γ hφ (ar hφ hφ) hφ) (nB Γ hφ (ar hφ hφ)))
  (nB Γ hφ hφ)
lemma eK {Γ α φ:W}
 (hα:E α aG) (hp:cX (dJ α Γ) φ):cX Γ (bz α φ):=by
 rcases hp with ⟨_,l,hl,p,hpf,hpl,hst⟩
 have hind : ∀ m,E m O → ∀ r,E r m→E r (am l)→cX Γ (bz α (aC p r)):=
  bE (k:=4)
   (P:=fun q m => ∀ r,E r m→E r (am (q 2))→
    cX (q 0) (bz (q 1) (aC (q 3) r)))
   (cq ((au J J.wk).imp ((au J (bM (ad 2).wk.wk)).imp
    (oM (ad 0).wk.wk (d2 (ad 1).wk.wk (cD (ad 3).wk.wk J))))))
   ![Γ,α,l,p]
   (fun _ hr=>(aJ _ hr).elim)
   (fun m _ ih r hrm hrl=>by
    rcases ap.1 (hrm:E r (am m)) with hlt | rfl
    · exact ih r hlt hrl
    · have hrf:E (aC p r) aG:=bV hpf hrl
      rcases hst r hrl with hmem | hax | ⟨a,b,ha,hb,emp⟩
      · exact (bc.1 hmem).elim
         (fun hG=>dX (nB Γ hrf hα) (fF hrf hG))
         (fun heq=>by change cX Γ (bz α (aC p r));rw [heq];exact qq Γ hα)
      · exact dX (nB Γ hrf hα) (oN Γ hax)
      · have hal:=aO (ae hl) ha hrl
        have hbl:=aO (ae hl) hb hrl
        have ihb:cX Γ (bz α (aC p b)):=ih b hb hbl;rw [emp] at ihb
        exact dX (dX (qh Γ hα (bV hpf hal) hrf) ihb) (ih a ha hal))
 rw [← hpl]
 exact hind (am l) (ae hl) l (ap.2 (Or.inr rfl)) (ap.2 (Or.inr rfl))
lemma nN (Γ : W) {φ ψ:W}
 (hφ:E φ aG) (hψ:E ψ aG):
 cX Γ (bz (bz (fZ φ) (fZ ψ)) (bz ψ φ)):=
 jV Γ (Or.inr (Or.inr (Or.inl ⟨φ,ψ,hφ,hψ,rfl⟩)))
lemma lS {Γ φ:W}
 (hφ:E φ aG) (h:cX Γ cr):cX Γ φ:=by
 have h1:cX (dJ (fZ φ) Γ) (fZ cr):=
  eK bK (kk (fun _ hz=>bc.2 (Or.inl hz))
   (kk (fun _ hz=>bc.2 (Or.inl hz)) h))
 exact dX (dX (nN Γ hφ bK) (eK (aV hφ) h1)) h
lemma pd {Γ φ:W}
 (hφ:E φ aG) (h:cX Γ (fZ (fZ φ))):cX Γ φ:=by
 let Δ := dJ (fZ (fZ φ)) Γ
 have hbot:cX (dJ (fZ φ) Δ) cr:=
  dX (fF (aV (aV hφ))
   (bc.2 (Or.inl (bc.2 (Or.inr rfl)))))
   (fF (aV hφ) (bc.2 (Or.inr rfl)))
 have h1:cX Δ (bz (fZ φ) (fZ (fZ (fZ φ)))):=
  eK (aV hφ) (lS (aV (aV (aV hφ))) hbot)
 exact dX (eK (aV (aV hφ))
  (dX (dX (nN Δ hφ (aV (aV hφ))) h1)
   (fF (aV (aV hφ)) (bc.2 (Or.inr rfl))))) h
lemma nU {Γ φ ψ:W}
 (hφ:E φ aG) (hψ:E ψ aG) (h:cX Γ (fZ (bz φ ψ))):
 cX Γ φ∧cX Γ (fZ ψ):=
 ⟨pd hφ (eK (aV hφ)
  (dX (kk (fun _ hz=>bc.2 (Or.inl hz)) h)
   (eK hφ (lS hψ
    (dX (fF (aV hφ) (bc.2 (Or.inl (bc.2 (Or.inr rfl)))))
     (fF hφ (bc.2 (Or.inr rfl)))))))),
  eK hψ (dX (kk (fun _ hz=>bc.2 (Or.inl hz)) h)
   (dX (nB _ hψ hφ) (fF hψ (bc.2 (Or.inr rfl)))))⟩
lemma pf {Γ v φ:W}
 (hv:E v O) (hnf : ∀ ψ,E ψ Γ → ¬ aW v ψ) (hp:cX Γ φ):
 cX Γ (bJ v φ):=by
 rcases hp with ⟨_,l,hl,p,hpf,hpl,hst⟩
 have hind : ∀ m,E m O → ∀ r,E r m→E r (am l)→cX Γ (bJ v (aC p r)):=
  bE (k:=4)
   (P:=fun q m => ∀ r,E r m→E r (am (q 2))→
    cX (q 0) (bJ (q 1) (aC (q 3) r)))
   (cq ((au J J.wk).imp ((au J (bM (ad 2).wk.wk)).imp
    (oM (ad 0).wk.wk (eU (ad 1).wk.wk (cD (ad 3).wk.wk J))))))
   ![Γ,v,l,p]
   (fun _ hr=>(aJ _ hr).elim)
   (fun m _ ih r hrm hrl=>by
    rcases ap.1 (hrm:E r (am m)) with hlt | rfl
    · exact ih r hlt hrl
    · have hrf:E (aC p r) aG:=bV hpf hrl
      rcases hst r hrl with hmem | hax | ⟨a,b,ha,hb,emp⟩
      · exact dX (jV Γ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
         ⟨v,aC p r,hv,hrf,hnf _ hmem,rfl⟩))))))) (fF hrf hmem)
      · exact oN Γ (qf hv hax)
      · have hal:=aO (ae hl) ha hrl
        have hbl:=aO (ae hl) hb hrl
        have ihb:cX Γ (bJ v (aC p b)):=ih b hb hbl;rw [emp] at ihb
        exact dX (dX (jV Γ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
         ⟨v,aC p a,aC p r,hv,bV hpf hal,hrf,rfl⟩)))))) ihb)
         (ih a ha hal))
 rw [← hpl]
 exact hind (am l) (ae hl) l (ap.2 (Or.inr rfl)) (ap.2 (Or.inr rfl))
lemma pC {Γ v c φ:W}
 (hv:E v O) (hc:E c O) (hφ:E φ aG)
 (hnf : ¬ aW c φ) (hsf:bH v c φ)
 (hp:cX Γ (bJ c (az v c φ))):cX Γ (bJ v φ):=by
 by_cases hcv:c=v
 · subst hcv;rwa [dx hv hφ hnf] at hp
 · let χ:=bJ c (az v c φ)
   have hχ:E χ aG:=aB hc (a8 hc hφ)
   have hinst:cX ay (bz χ φ):=by
    have h0:cX ay (bz χ (az c v (az v c φ))):=
     jV ay (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c,v,az v c φ,hc,hv,a8 hc hφ,
       nz hc hφ hnf,rfl⟩))))
    rwa [mq hv hc hφ hnf hsf] at h0
   have hgen:cX ay (bJ v (bz χ φ)):=
    pf hv (fun _ h=>(aJ _ h).elim) hinst
   have hdist:cX ay (bz (bJ v χ) (bJ v φ)):=
    dX (jV ay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
     ⟨v,χ,φ,hv,hχ,hφ,rfl⟩)))))) hgen
   have hnfv : ¬ aW v χ:=fun h=>by
    rcases go hc hφ ((cl hc (a8 hc hφ)).1 h).2 with
     ⟨hne,_⟩ | ⟨he,_⟩
    · exact hne rfl
    · exact hcv he.symm
   have hvac:cX ay (bz χ (bJ v χ)):=
    jV ay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
     (Or.inl ⟨v,χ,hv,hχ,hnfv,rfl⟩))))))
   exact dX (kk (fun _ h=>(aJ _ h).elim) hdist)
    (dX (kk (fun _ h=>(aJ _ h).elim) hvac) hp)
lemma lH {seq φ:W}
 (hseq:eF seq O)
 (hmono : ∀ r₁ r₂,E r₁ O→E r₂ O→E r₁ r₂→
  ∀ z,E z (aC seq r₁)→E z (aC seq r₂))
 (hp:cX (d6 (iM seq)) φ):
 ∃ r,E r O∧cX (aC seq r) φ:=by
 rcases hp with ⟨hφ,l,hl,p,hpf,hpl,hst⟩
 have hmem_rng : ∀ z,E z (d6 (iM seq)) ↔ ∃ r,E r O∧E z (aC seq r):=
  fun z=>bG.trans ⟨fun ⟨g,hg,hz⟩=>by
   obtain ⟨r,hp0⟩:=(k9 hseq).1 hg
   exact ⟨r,(hseq.2 r).2 ⟨g,hp0⟩,(fx hseq.1 hp0).symm ▸ hz⟩,
   fun ⟨r,hr,hz⟩=>⟨aC seq r,(k9 hseq).2 ⟨r,db hseq hr⟩,hz⟩⟩
 have hbound : ∀ k,E k O→k=am l∨E k (am l)→
  ∃ m,E m O ∧ ∀ r,E r k→E (aC p r) (d6 (iM seq))→
   E (aC p r) (aC seq m):=
  bE (k:=3)
   (P:=fun q k=>(k=am (q 1)∨E k (am (q 1)))→
    ∃ m,E m O ∧ ∀ r,E r k→E (aC (q 2) r) (d6 (iM (q 0)))→
     E (aC (q 2) r) (aC (q 0) m))
   (((cW J (bM (ad 1).wk)).or (au J (bM (ad 1).wk))).imp
    (cL ((au J aS).and (cq ((au J (ad 2)).imp
     ((au (cD (ad 2).wk.wk.wk J) (ku (qd (ad 0).wk.wk.wk))).imp
      (au (cD (ad 2).wk.wk.wk J) (cD (ad 0).wk.wk.wk J.wk))))))))
   ![seq,l,p]
   (fun _=>⟨ay,bt,fun _ hr=>(aJ _ hr).elim⟩)
   (fun k _ ih hle=>by
    have hkl:E k (am l):=(hle:am k=am l∨E (am k) (am l)).elim
     (fun e=>e ▸ ap.2 (Or.inr rfl))
     (fun h=>aO (ae hl) (ap.2 (Or.inr rfl)) h)
    obtain ⟨m0,hm0,ihm⟩:=ih (Or.inr hkl)
    have mle : ∀ a b,E a O→E b O→(E a b∨a=b)→
     ∀ z,E z (aC seq a)→E z (aC seq b):=fun a b ha hb h z hz=>
     h.elim (fun hlt=>hmono a b ha hb hlt z hz) (fun e=>e ▸ hz)
    by_cases hpk:E (aC p k) (d6 (iM seq))
    · obtain ⟨m1,hm1,h1⟩:=(hmem_rng _).1 hpk
      let m:=d7 m0 m1
      have hmo:=dQ hm0 hm1
      have le0:E m0 m∨m0=m:=by
       unfold m d7;split_ifs with h;exacts [Or.inl h,Or.inr rfl]
      have le1:E m1 m∨m1=m:=by
       unfold m d7;split_ifs with h
       · exact Or.inr rfl
       · rcases cg (aw hm0) (aw hm1) with h' | e | h'
         · exact (h h').elim
         · exact Or.inr e.symm
         · exact Or.inl h'
      refine ⟨m,hmo,fun r hr hpr=>(ap.1 hr).elim
       (fun hlt=>mle m0 m hm0 hmo le0 _ (ihm r hlt hpr))
       (fun e=>e ▸ mle m1 m hm1 hmo le1 _ h1)⟩
    · exact ⟨m0,hm0,fun r hr hpr=>(ap.1 hr).elim
       (fun hlt=>ihm r hlt hpr) (fun e=>(hpk (e ▸ hpr)).elim)⟩)
 obtain ⟨m,hm,hsub⟩:=hbound (am l) (ae hl) (Or.inl rfl)
 exact ⟨m,hm,hφ,l,hl,p,hpf,hpl,fun r hr=>(hst r hr).imp_left (hsub r hr)⟩
def bI (ρ v d:W):W:=
 gK (k:=3) (F:=fun p u=>if u=p 1 then p 2 else aC (p 0) u)
  (kb (cW J (ad 1).wk) (ad 2).wk (cD (ad 0).wk J)) ![ρ,v,d] O
lemma nj {k:ℕ} {R V D:cZ k}
 (hR:ab k R) (hV:ab k V) (hD:ab k D):
 ab k (fun u=>bI (R u) (V u) (D u)):=
 bo (cq ((au J J.wk).iff (cL ((au J aS).and
  (cW J.wk (b5 J
   (kb (cW J hV.wk.wk.wk) hD.wk.wk.wk (cD hR.wk.wk.wk J))))))))
  fun _ _ _ u _=>
   let hm:=fun p=>gr (k:=3)
    (F:=fun q z=>if z=q 1 then q 2 else aC (q 0) z)
    (kb (cW J (ad 1).wk) (ad 2).wk (cD (ad 0).wk J))
    ![R u,V u,D u] O p
   ⟨fun h=>bX fun p=>
    ⟨fun hp=>(hm p).2 ((h p).1 hp),fun hp=>(h p).2 ((hm p).1 hp)⟩,
    fun hy p=>by rw [hy];exact hm p⟩
lemma aL {ρ A v d:W}
 (hρ:E ρ (ax O A)) (hd:E d A):E (bI ρ v d) (ax O A):=
 bD.2 <| cC _ ![ρ,v,d] O A fun u hu=>by
  split_ifs;exacts [hd,bV (bD.1 hρ) hu]
lemma aq {ρ v d u:W}
 (hu:E u O):aC (bI ρ v d) u=if u=v then d else aC ρ u:=
 bw _ ![ρ,v,d] hu
def cV (ρ n g:W):W:=
 gK (k:=2) (F:=fun p r=>aC (p 0) (aC (p 1) r))
  (cD (ad 0).wk (cD (ad 1).wk J)) ![ρ,g] (am n)
lemma pW {k:ℕ} {R N G:cZ k}
 (hR:ab k R) (hN:ab k N) (hG:ab k G):
 ab k (fun u=>cV (R u) (N u) (G u)):=
 bo (cq ((au J J.wk).iff (cL ((au J (bM hN.wk.wk.wk)).and
  (cW J.wk (b5 J (cD hR.wk.wk.wk (cD hG.wk.wk.wk J))))))))
  fun _ _ _ u _=>
   let hm:=fun p=>gr (k:=2) (F:=fun q r=>aC (q 0) (aC (q 1) r))
    (cD (ad 0).wk (cD (ad 1).wk J)) ![R u,G u] (am (N u)) p
   ⟨fun h=>bX fun p=>
    ⟨fun hp=>(hm p).2 ((h p).1 hp),fun hp=>(h p).2 ((hm p).1 hp)⟩,
    fun hy p=>by rw [hy];exact hm p⟩
lemma f4 {ρ A n g:W}
 (hρ:E ρ (ax O A)) (hg:bs g (am n) O):
 bs (cV ρ n g) (am n) A:=
 cC _ ![ρ,g] (am n) A fun _ hr=>
  bV (bD.1 hρ) (bV hg hr)
def jh
 (A z0 FF n i tup:W):W:=
 if E (aC (aC FF (aP n i)) tup) A then aC (aC FF (aP n i)) tup else z0
lemma qr {k:ℕ} {A Z F N I P:cZ k}
 (hA:ab k A) (hZ:ab k Z) (hF:ab k F)
 (hN:ab k N) (hI:ab k I) (hP:ab k P):
 ab k (fun u=>jh (A u) (Z u) (F u) (N u) (I u) (P u)):=
 kb (au (cD (cD hF (b5 hN hI)) hP) hA) (cD (cD hF (b5 hN hI)) hP) hZ
def ip
 (A z0 FF T ρ φ:W):Prop:=
 (∃ a b,E a O∧E b O∧φ=hH a b∧aC ρ a=aC ρ b)∨
 (∃ a b,E a O∧E b O∧φ=bn a b∧E (aC ρ a) (aC ρ b))∨
 (∃ a,E a O∧φ=fh a∧aC ρ a=z0)∨
 (∃ n i g a,E n O∧E i O∧bs g (am n) O∧E a O∧
  φ=dd n i g a∧aC ρ a=jh A z0 FF n i (cV ρ n g))∨
 (∃ a b,E a aG∧E b aG∧φ=bz a b∧
  (E (aP ρ a) T→E (aP ρ b) T))∨
 (∃ v a,E v O∧E a aG∧φ=bJ v a∧
  ∀ d,E d A→E (aP (bI ρ v d) a) T)
lemma oi {k:ℕ} {A Z F T R X:cZ k}
 (hA:ab k A) (hZ:ab k Z) (hF:ab k F)
 (hT:ab k T) (hR:ab k R) (hX:ab k X):
 aR k (fun u=>ip (A u) (Z u) (F u) (T u) (R u) (X u)):=
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  ((cW hX.wk.wk (mW (ad 1) J)).and
   (cW (cD hR.wk.wk (ad 1)) (cD hR.wk.wk J))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  ((cW hX.wk.wk (h9 (ad 1) J)).and
   (au (cD hR.wk.wk (ad 1)) (cD hR.wk.wk J))))))).or <|
 (cL ((au J aS).and ((cW hX.wk (kJ J)).and
  (cW (cD hR.wk J) hZ.wk)))).or <|
 (cL (cL (cL (cL ((au (ad 3) aS).and ((au (ad 2) aS).and
  ((gu (ad 1) (bM (ad 3)) aS).and ((au J aS).and
   ((cW hX.wk.wk.wk.wk (jR (ad 3) (ad 2) (ad 1) J)).and
    (cW (cD hR.wk.wk.wk.wk J)
     (qr hA.wk.wk.wk.wk hZ.wk.wk.wk.wk hF.wk.wk.wk.wk
      (ad 3) (ad 2) (pW hR.wk.wk.wk.wk (ad 3) (ad 1))))))))))))).or <|
 (cL (cL ((au (ad 1) gc).and ((au J gc).and
  ((cW hX.wk.wk (d2 (ad 1) J)).and
   ((au (b5 hR.wk.wk (ad 1)) hT.wk.wk).imp
    (au (b5 hR.wk.wk J) hT.wk.wk))))))).or <|
 cL (cL ((au (ad 1) aS).and ((au J gc).and
  ((cW hX.wk.wk (eU (ad 1) J)).and
   (cq ((au J hA.wk.wk.wk).imp
    (au (b5 (nj hR.wk.wk.wk (ad 2) J) (ad 1)) hT.wk.wk.wk)))))))
def iZ
 (A z0 FF m T:W):Prop:=
 E T (bA (iR (ax O A) aG))∧
  ∀ ρ φ,E ρ (ax O A)→E φ aG→E (bu φ) m→
   (E (aP ρ φ) T↔ip A z0 FF T ρ φ)
lemma nO {k:ℕ} {A Z F M T:cZ k}
 (hA:ab k A) (hZ:ab k Z) (hF:ab k F)
 (hM:ab k M) (hT:ab k T):
 aR k (fun u=>iZ (A u) (Z u) (F u) (M u) (T u)):=
 (au hT (gM (p7 (gd aS hA) gc))).and <|
  cq (cq ((au (ad 1) (gd aS hA.wk.wk)).imp
   ((au J gc).imp ((au (gC J) hM.wk.wk).imp
    ((au (b5 (ad 1) J) hT.wk.wk).iff
     (oi hA.wk.wk hZ.wk.wk hF.wk.wk hT.wk.wk (ad 1) J))))))
lemma kl
 {A z0 FF T₁ T₂ ρ φ:W} (hρ:E ρ (ax O A))
 (hag : ∀ ρ' ψ,E ρ' (ax O A)→E ψ aG→E (bu ψ) (bu φ)→
  (E (aP ρ' ψ) T₁↔E (aP ρ' ψ) T₂)):
 ip A z0 FF T₁ ρ φ↔ip A z0 FF T₂ ρ φ:=by
 refine or_congr Iff.rfl <| or_congr Iff.rfl <| or_congr Iff.rfl <| or_congr Iff.rfl <|
  or_congr (exists_congr fun a=>exists_congr fun b=>and_congr_right fun ha=>
   and_congr_right fun hb=>and_congr_right fun e => ?_)
  (exists_congr fun v=>exists_congr fun a=>and_congr_right fun hv=>
   and_congr_right fun ha=>and_congr_right fun e => ?_)
 · subst e
   rw [hag ρ a hρ ha (iN ha hb),hag ρ b hρ hb (im ha hb)]
 · subst e
   exact forall_congr' fun d=>imp_congr_right fun hd=>
    hag (bI ρ v d) a (aL hρ hd) ha (jS hv ha)
lemma l5
 {A z0 FF m₁ m₂ T₁ T₂:W} (hm₁:E m₁ O) (hm₂:E m₂ O)
 (h₁:iZ A z0 FF m₁ T₁) (h₂:iZ A z0 FF m₂ T₂):
 ∀ k,E k O → ∀ ρ φ,E ρ (ax O A)→E φ aG→
  E (bu φ) k→E (bu φ) m₁→E (bu φ) m₂→
  (E (aP ρ φ) T₁↔E (aP ρ φ) T₂):=
 bE (k:=5)
  (P:=fun p k => ∀ ρ φ,E ρ (ax O (p 0))→E φ aG→
   E (bu φ) k→E (bu φ) (p 1)→E (bu φ) (p 2)→
   (E (aP ρ φ) (p 3)↔E (aP ρ φ) (p 4)))
  (cq (cq ((au (ad 1) (gd aS (ad 0).wk.wk.wk)).imp
   ((au J gc).imp ((au (gC J) (ad 2)).imp
    ((au (gC J) (ad 1).wk.wk.wk).imp ((au (gC J) (ad 2).wk.wk.wk).imp
     ((au (b5 (ad 1) J) (ad 3).wk.wk.wk).iff
      (au (b5 (ad 1) J) (ad 4).wk.wk.wk)))))))))
  ![A,m₁,m₂,T₁,T₂]
  (fun _ _ _ _ h=>(aJ _ h).elim)
  (fun k _ ih ρ φ hρ hφ hlt h1' h2'=>by
   rcases ap.1 (hlt:E (bu φ) (am k)) with hk | heq
   · exact ih ρ φ hρ hφ hk h1' h2'
   · change E (aP ρ φ) T₁↔E (aP ρ φ) T₂
     rw [h₁.2 ρ φ hρ hφ h1',h₂.2 ρ φ hρ hφ h2']
     exact kl hρ fun ρ' ψ hρ' hψ hψφ=>
      ih ρ' ψ hρ' hψ (heq ▸ hψφ) (aO hm₁ hψφ h1') (aO hm₂ hψφ h2'))
lemma lI (A z0 FF:W) {m:W}
 (hm:E m O) : ∃ T,iZ A z0 FF m T:=
 bE (k:=3) (P:=fun p m => ∃ T,iZ (p 0) (p 1) (p 2) m T)
  (cL (nO (ad 0).wk.wk (ad 1).wk.wk (ad 2).wk.wk J.wk J))
  ![A,z0,FF]
  ⟨ay,aZ.2 fun _ h=>(aJ _ h).elim,
   fun _ _ _ _ h=>(aJ _ h).elim⟩
  (fun k hko ih=>by
   obtain ⟨T,hT⟩:=ih
   let hP:aR 6 (fun u => ∃ ρ φ,u 0=aP ρ φ∧
    (E (bu φ) (tail u 3)∧E (u 0) (tail u 4)∨
     bu φ=tail u 3∧
      ip (tail u 0) (tail u 1) (tail u 2) (tail u 4) ρ φ)):=
    cL (cL ((cW (ad 2) (b5 (ad 1) J)).and
     (((au (gC J) (ad 3).wk.wk.wk).and (au (ad 2) (ad 4).wk.wk.wk)).or
      ((cW (gC J) (ad 3).wk.wk.wk).and
       (oi (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 2).wk.wk.wk
        (ad 4).wk.wk.wk (ad 1) J)))))
   let T':=eV (k:=5)
    (P:=fun p z => ∃ ρ φ,z=aP ρ φ∧
     (E (bu φ) (p 3)∧E z (p 4)∨
      bu φ=p 3∧ip (p 0) (p 1) (p 2) (p 4) ρ φ))
    hP ![A,z0,FF,k,T] (iR (ax O A) aG)
   have ag : ∀ ρ' ψ,E ρ' (ax O A)→E ψ aG→E (bu ψ) k→
    (E (aP ρ' ψ) T'↔E (aP ρ' ψ) T):=fun ρ' ψ hρ' hψ hlt=>by
    rw [af]
    refine ⟨fun ⟨_,_,_,e,hor⟩ => ?_,
     fun h=>⟨dc.2 ⟨ρ',ψ,hρ',hψ,rfl⟩,ρ',ψ,rfl,Or.inl ⟨hlt,h⟩⟩⟩
    rcases aD e with ⟨rfl,rfl⟩
    exact hor.elim And.right fun ⟨he,_⟩=>by
     have he':bu ψ=k:=he;exact (b7 k (he' ▸ hlt)).elim
   refine ⟨T',aZ.2 fun z hz=>((af hP _ _ z).1 hz).1,
    fun ρ φ hρ hφ hlt => ?_⟩
   rcases ap.1 hlt with hk | heq
   · rw [ag ρ φ hρ hφ hk,hT.2 ρ φ hρ hφ hk]
     exact (kl hρ fun ρ' ψ hρ' hψ hψφ=>
      ag ρ' ψ hρ' hψ (aO hko hψφ hk)).symm
   · change E (aP ρ φ) T'↔ip A z0 FF T' ρ φ
     have hcg:ip A z0 FF T' ρ φ↔ip A z0 FF T ρ φ:=
      kl hρ fun ρ' ψ hρ' hψ hψφ=>ag ρ' ψ hρ' hψ (heq ▸ hψφ)
     rw [hcg]
     exact (af hP ![A,z0,FF,k,T] (iR (ax O A) aG) (aP ρ φ)).trans
      ⟨fun ⟨_,_,_,e,hor⟩=>by
       rcases aD e with ⟨rfl,rfl⟩
       exact hor.elim (fun ⟨hk,_⟩=>(b7 k (heq ▸ hk)).elim) And.right,
       fun h=>⟨dc.2 ⟨ρ,φ,hρ,hφ,rfl⟩,ρ,φ,rfl,Or.inr ⟨heq,h⟩⟩⟩) m hm
def dH (A z0 FF ρ φ:W):Prop:=
 ∃ T,iZ A z0 FF (am (bu φ)) T∧E (aP ρ φ) T
lemma oA {k:ℕ} {A Z F R X:cZ k}
 (hA:ab k A) (hZ:ab k Z) (hF:ab k F)
 (hR:ab k R) (hX:ab k X):
 aR k (fun u=>dH (A u) (Z u) (F u) (R u) (X u)):=
 cL ((nO hA.wk hZ.wk hF.wk (bM (gC hX.wk)) J).and
  (au (b5 hR.wk hX.wk) J))
lemma kx
 {A z0 FF m T ρ φ:W} (hm:E m O) (hT:iZ A z0 FF m T)
 (hρ:E ρ (ax O A)) (hφ:E φ aG) (hlt:E (bu φ) m):
 dH A z0 FF ρ φ↔E (aP ρ φ) T:=by
 have hs:=ae (bP (bj hφ))
 have hself:E (bu φ) (am (bu φ)):=ap.2 (Or.inr rfl)
 obtain ⟨T0,hT0⟩:=lI A z0 FF hs
 exact ⟨fun ⟨T1,hT1,hm1⟩=>
  (l5 hs hm hT1 hT _ hs ρ φ hρ hφ hself hself hlt).1 hm1,
  fun hmT=>⟨T0,hT0,
   (l5 hm hs hT hT0 _ hs ρ φ hρ hφ hself hlt hself).1 hmT⟩⟩
lemma gp
 {A z0 FF ρ φ:W} (hρ:E ρ (ax O A)) (hφ:E φ aG):
 dH A z0 FF ρ φ↔
  (∃ a b,E a O∧E b O∧φ=hH a b∧aC ρ a=aC ρ b)∨
  (∃ a b,E a O∧E b O∧φ=bn a b∧E (aC ρ a) (aC ρ b))∨
  (∃ a,E a O∧φ=fh a∧aC ρ a=z0)∨
  (∃ n i g a,E n O∧E i O∧bs g (am n) O∧E a O∧
   φ=dd n i g a∧aC ρ a=jh A z0 FF n i (cV ρ n g))∨
  (∃ a b,E a aG∧E b aG∧φ=bz a b∧
   (dH A z0 FF ρ a→dH A z0 FF ρ b))∨
  (∃ v a,E v O∧E a aG∧φ=bJ v a∧
   ∀ d,E d A→dH A z0 FF (bI ρ v d) a):=by
 have hs:=ae (bP (bj hφ))
 have hself:E (bu φ) (am (bu φ)):=ap.2 (Or.inr rfl)
 obtain ⟨T,hT⟩:=lI A z0 FF hs
 rw [kx hs hT hρ hφ hself,hT.2 ρ φ hρ hφ hself]
 refine or_congr Iff.rfl <| or_congr Iff.rfl <| or_congr Iff.rfl <| or_congr Iff.rfl <|
  or_congr (exists_congr fun a=>exists_congr fun b=>and_congr_right fun ha=>
   and_congr_right fun hb=>and_congr_right fun e => ?_)
  (exists_congr fun v=>exists_congr fun a=>and_congr_right fun hv=>
   and_congr_right fun ha=>and_congr_right fun e => ?_)
 · subst e
   rw [kx hs hT hρ ha (aO hs (iN ha hb) hself),
    kx hs hT hρ hb (aO hs (im ha hb) hself)]
 · subst e
   exact forall_congr' fun d=>imp_congr_right fun hd=>
    (kx hs hT (aL hρ hd) ha
     (aO hs (jS hv ha) hself)).symm
lemma gy {A z0 FF ρ:W}
 (hρ:E ρ (ax O A)) : ¬ dH A z0 FF ρ cr:=fun h=>by
 rcases (gp hρ bK).1 h with
  ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ <;>
  exact absurd (a7 e).1 (by omega)
lemma ji {A z0 FF ρ a b:W}
 (hρ:E ρ (ax O A)) (ha:E a O) (hb:E b O):
 dH A z0 FF ρ (hH a b)↔aC ρ a=aC ρ b:=by
 rw [gp hρ (bS ha hb)]
 refine ⟨fun h => ?_,fun h=>Or.inl ⟨a,b,ha,hb,rfl,h⟩⟩
 rcases h with ⟨_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · rcases n0 e with ⟨rfl,rfl⟩;exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma d4 {A z0 FF ρ a b:W}
 (hρ:E ρ (ax O A)) (ha:E a O) (hb:E b O):
 dH A z0 FF ρ (bn a b)↔E (aC ρ a) (aC ρ b):=by
 rw [gp hρ (ai ha hb)]
 refine ⟨fun h => ?_,fun h=>Or.inr (Or.inl ⟨a,b,ha,hb,rfl,h⟩)⟩
 rcases h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hr⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · rcases nh e with ⟨rfl,rfl⟩;exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma jj {A z0 FF ρ a:W}
 (hρ:E ρ (ax O A)) (ha:E a O):
 dH A z0 FF ρ (fh a)↔aC ρ a=z0:=by
 rw [gp hρ (cc ha)]
 refine ⟨fun h => ?_,fun h=>Or.inr (Or.inr (Or.inl ⟨a,ha,rfl,h⟩))⟩
 rcases h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,hr⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rw [nx e];exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma gP {A z0 FF ρ n i g a:W}
 (hρ:E ρ (ax O A)) (hn:E n O) (hi:E i O)
 (hg:bs g (am n) O) (ha:E a O):
 dH A z0 FF ρ (dd n i g a)↔aC ρ a=jh A z0 FF n i (cV ρ n g):=by
 rw [gp hρ (bB hn hi hg ha)]
 refine ⟨fun h => ?_,
  fun h=>Or.inr (Or.inr (Or.inr (Or.inl ⟨n,i,g,a,hn,hi,hg,ha,rfl,h⟩)))⟩
 rcases h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases ny e with ⟨rfl,rfl,rfl,rfl⟩;exact hr
 all_goals exact absurd (a7 e).1 (by omega)
lemma bZ {A z0 FF ρ a b:W}
 (hρ:E ρ (ax O A)) (ha:E a aG) (hb:E b aG):
 dH A z0 FF ρ (bz a b)↔(dH A z0 FF ρ a→dH A z0 FF ρ b):=by
 rw [gp hρ (ar ha hb)]
 refine ⟨fun h => ?_,fun h=>Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,ha,hb,rfl,h⟩))))⟩
 rcases h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hr⟩ | ⟨_,_,_,_,e,_⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases la e with ⟨rfl,rfl⟩;exact hr
 · exact absurd (a7 e).1 (by omega)
lemma cH {A z0 FF ρ v a:W}
 (hρ:E ρ (ax O A)) (hv:E v O) (ha:E a aG):
 dH A z0 FF ρ (bJ v a) ↔ ∀ d,E d A→dH A z0 FF (bI ρ v d) a:=by
 rw [gp hρ (aB hv ha)]
 refine ⟨fun h => ?_,fun h=>Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v,a,hv,ha,rfl,h⟩))))⟩
 rcases h with ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,e,_⟩ |
  ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩ | ⟨_,_,_,_,e,hr⟩
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · exact absurd (a7 e).1 (by omega)
 · rcases jt e with ⟨rfl,rfl⟩;exact hr
lemma gz
 {A z0 FF ρ₁ ρ₂ φ:W} (hφ:E φ aG)
 (h1:E ρ₁ (ax O A)) (h2:E ρ₂ (ax O A))
 (hag : ∀ u,aW u φ→aC ρ₁ u=aC ρ₂ u):
 dH A z0 FF ρ₁ φ↔dH A z0 FF ρ₂ φ:=by
 refine iE (k:=3)
  (P:=fun p z => ∀ r1 r2,E r1 (ax O (p 0))→E r2 (ax O (p 0))→
   (∀ u,aW u z→aC r1 u=aC r2 u)→
   (dH (p 0) (p 1) (p 2) r1 z↔dH (p 0) (p 1) (p 2) r2 z))
  (cq (cq ((au (ad 1) (gd aS (ad 0).wk.wk.wk)).imp
   ((au J (gd aS (ad 0).wk.wk.wk)).imp
    ((cq ((e8 J (ad 3)).imp
     (cW (cD (ad 2) J) (cD (ad 1) J)))).imp
      ((oA (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 2).wk.wk.wk (ad 1) (ad 2)).iff
       (oA (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 2).wk.wk.wk J (ad 2))))))))
  ![A,z0,FF] (fun z hz r1 r2 hr1 hr2 h => ?_) φ hφ ρ₁ ρ₂ h1 h2 hag
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨v,a,hv,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · exact ⟨fun s=>(gy hr1 s).elim,fun s=>(gy hr2 s).elim⟩
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   rw [bZ hr1 haf hbf,bZ hr2 haf hbf,
    iha r1 r2 hr1 hr2 (fun u hu=>h u ((bW haf hbf).2 (Or.inl hu))),
    ihb r1 r2 hr1 hr2 (fun u hu=>h u ((bW haf hbf).2 (Or.inr hu)))]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   rw [cH hr1 hv haf,cH hr2 hv haf]
   refine forall_congr' fun d=>imp_congr_right fun hd=>
    iha _ _ (aL hr1 hd) (aL hr2 hd) fun u hu => ?_
   rw [aq hu.1,aq hu.1];split_ifs with huv
   · rfl
   · exact h u ((cl hv haf).2 ⟨huv,hu⟩)
 · rw [ji hr1 ha hb,ji hr2 ha hb,
    h a ((dB ha hb).2 (Or.inl rfl)),h b ((dB ha hb).2 (Or.inr rfl))]
 · rw [d4 hr1 ha hb,d4 hr2 ha hb,
    h a ((cp ha hb).2 (Or.inl rfl)),h b ((cp ha hb).2 (Or.inr rfl))]
 · rw [jj hr1 ha,jj hr2 ha,h a ((fA ha).2 rfl)]
 · rw [gP hr1 hn hi hg ha,gP hr2 hn hi hg ha,
    h a ((df hn hi hg ha).2 (Or.inl rfl))]
   have hca:cV r1 n g=cV r2 n g:=
    jQ (f4 hr1 hg).1 (f4 hr2 hg).1 rfl fun r hr=>by
     rw [cV,cV,bw _ _ hr,bw _ _ hr]
     exact h _ ((df hn hi hg ha).2 (Or.inr ⟨r,hr,rfl⟩))
   rw [hca]
lemma mv
 {A z0 FF ρ v t φ:W} (ht:E t O) (hφ:E φ aG)
 (hsf:bH v t φ) (hρ:E ρ (ax O A)):
 dH A z0 FF ρ (az v t φ)↔dH A z0 FF (bI ρ v (aC ρ t)) φ:=by
 have hd : ∀ r0:W,E r0 (ax O A)→E (aC r0 t) A:=
  fun _ hr=>bV (bD.1 hr) ht
 have sw : ∀ r0 a:W,E a O→
  aC r0 (aX v t a)=aC (bI r0 v (aC r0 t)) a:=fun r0 a ha=>by
  rw [aq ha,aX];split_ifs <;> rfl
 refine iE (k:=5)
  (P:=fun p z=>bH (p 3) (p 4) z → ∀ r0,E r0 (ax O (p 0))→
   (dH (p 0) (p 1) (p 2) r0 (az (p 3) (p 4) z)↔
    dH (p 0) (p 1) (p 2) (bI r0 (p 3) (aC r0 (p 4))) z))
  ((gw (ad 3).wk (ad 4).wk J).imp
   (cq ((au J (gd aS (ad 0).wk.wk)).imp
    ((oA (ad 0).wk.wk (ad 1).wk.wk (ad 2).wk.wk J
     (io (ad 3).wk.wk (ad 4).wk.wk J.wk)).iff
     (oA (ad 0).wk.wk (ad 1).wk.wk (ad 2).wk.wk
      (nj J (ad 3).wk.wk (cD J (ad 4).wk.wk)) J.wk)))))
  ![A,z0,FF,v,t] ?_ φ hφ hsf ρ hρ
 intro z hz hsfz r0 hr0
 change bH v t z at hsfz;change E r0 (ax O A) at hr0
 change dH A z0 FF r0 (az v t z)↔dH A z0 FF (bI r0 v (aC r0 t)) z
 have hu0:=aL (v:=v) hr0 (hd r0 hr0)
 rcases hz with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨w,a,hw,ha,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ |
  ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · rw [eJ ht]
   exact ⟨fun s=>(gy hr0 s).elim,fun s=>(gy hu0 s).elim⟩
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   obtain ⟨hbf,ihb⟩:=(af _ _ aG b).1 hb
   obtain ⟨s1,s2⟩:=(jz haf hbf).1 hsfz
   have ea:dH A z0 FF r0 (az v t a)↔dH A z0 FF (bI r0 v (aC r0 t)) a:=
    iha s1 r0 hr0
   have eb:dH A z0 FF r0 (az v t b)↔dH A z0 FF (bI r0 v (aC r0 t)) b:=
    ihb s2 r0 hr0
   rw [a9 ht haf hbf,bZ hr0 (a8 ht haf) (a8 ht hbf),
    bZ hu0 haf hbf,ea,eb]
 · obtain ⟨haf,iha⟩:=(af _ _ aG a).1 ha
   rcases (gO hw haf).1 hsfz with hnf | ⟨hwt,s1⟩
   · rw [dx ht (aB hw haf) hnf]
     refine gz (aB hw haf) hr0 hu0 fun u hu => ?_
     rw [aq hu.1,if_neg (fun e:u=v=>hnf (e ▸ hu))]
   · by_cases hwv:w=v
     · subst hwv;rw [fd hw ht haf]
       refine gz (aB hw haf) hr0 hu0 fun u hu => ?_
       rw [aq hu.1,if_neg ((cl hw haf).1 hu).1]
     · rw [a3 ht hw haf hwv,cH hr0 hw (a8 ht haf),
        cH hu0 hw haf]
       refine forall_congr' fun d=>imp_congr_right fun hda=>
        (iha s1 _ (aL hr0 hda)).trans
         (gz haf (aL (aL hr0 hda) (hd _ (aL hr0 hda)))
          (aL hu0 hda) fun u hu => ?_)
       change aC (bI (bI r0 w d) v (aC (bI r0 w d) t)) u=
        aC (bI (bI r0 v (aC r0 t)) w d) u
       rw [aq hu.1,aq hu.1,aq hu.1,aq ht,
        if_neg (Ne.symm hwt)]
       by_cases huw:u=w
       · rw [if_pos huw,if_neg (huw ▸ hwv),if_pos huw]
       · rw [if_neg huw,if_neg huw,aq hu.1]
 · rw [cP ht ha hb,ji hr0 (aQ ht ha) (aQ ht hb),
    ji hu0 ha hb,sw r0 a ha,sw r0 b hb]
 · rw [aM ht ha hb,d4 hr0 (aQ ht ha) (aQ ht hb),
    d4 hu0 ha hb,sw r0 a ha,sw r0 b hb]
 · rw [cG ht ha,jj hr0 (aQ ht ha),jj hu0 ha,sw r0 a ha]
 · rw [c4 ht hn hi hg ha,
    gP hr0 hn hi (cM ht hg) (aQ ht ha),
    gP hu0 hn hi hg ha,sw r0 a ha]
   have hca:cV r0 n (hJ v t n g)=cV (bI r0 v (aC r0 t)) n g:=
    jQ (f4 hr0 (cM ht hg)).1 (f4 hu0 hg).1 rfl
     fun r hr=>by
      rw [cV,cV,bw _ _ hr,bw _ _ hr]
      change aC r0 (aC (hJ v t n g) r)=aC (bI r0 v (aC r0 t)) (aC g r)
      rw [dR hr,sw r0 _ (bV hg hr)]
   rw [hca]
lemma nP
 {A z0 FF Γ : W} (hne : ∃ a0,E a0 A)
 (hmod : ∀ ψ,E ψ Γ → E ψ aG → ∀ ρ,E ρ (ax O A)→dH A z0 FF ρ ψ):
 ¬ cX Γ cr:=by
 have haxBase : ∀ χ,kU χ → ∀ ρ,E ρ (ax O A)→dH A z0 FF ρ χ:=by
  intro χ hχ ρ hρ
  rcases hχ with ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,c,ha,hb,hc,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ |
   ⟨v,t,a,hv,ht,ha,hsf,rfl⟩ | ⟨v,a,b,hv,ha,hb,rfl⟩ |
   ⟨v,a,hv,ha,hnf,rfl⟩ | ⟨u,hu,rfl⟩ |
   ⟨v,u,w,a,_,hu,hw,ha,su,sw,rfl⟩
  · rw [bZ hρ ha (ar hb ha)];intro sa
    rw [bZ hρ hb ha];exact fun _=>sa
  · rw [bZ hρ (ar ha (ar hb hc)) (ar (ar ha hb) (ar ha hc))]
    intro s1;rw [bZ hρ (ar ha hb) (ar ha hc)];intro s2
    rw [bZ hρ ha hc];intro sa
    exact (bZ hρ hb hc).1 ((bZ hρ ha (ar hb hc)).1 s1 sa)
     ((bZ hρ ha hb).1 s2 sa)
  · rw [bZ hρ (ar (aV ha) (aV hb)) (ar hb ha)];intro s1
    rw [bZ hρ hb ha];intro sb;by_contra hna
    have snb:=(bZ hρ (aV ha) (aV hb)).1 s1
     ((bZ hρ ha bK).2 fun sa=>(hna sa).elim)
    exact gy hρ ((bZ hρ hb bK).1 snb sb)
  · rw [bZ hρ (aB hv ha) (a8 ht ha),cH hρ hv ha,
     mv ht ha hsf hρ]
    exact fun s=>s _ (bV (bD.1 hρ) ht)
  · rw [bZ hρ (aB hv (ar ha hb)) (ar (aB hv ha) (aB hv hb))]
    intro s1;rw [bZ hρ (aB hv ha) (aB hv hb)];intro s2
    rw [cH hρ hv hb];intro d hd
    exact (bZ (aL hρ hd) ha hb).1 ((cH hρ hv (ar ha hb)).1 s1 d hd)
     ((cH hρ hv ha).1 s2 d hd)
  · rw [bZ hρ ha (aB hv ha)];intro sa;rw [cH hρ hv ha];intro d hd
    refine (gz ha hρ (aL hρ hd) fun u hu => ?_).1 sa
    rw [aq hu.1,if_neg (fun e:u=v=>hnf (e ▸ hu))]
  · exact (ji hρ hu hu).2 rfl
  · rw [bZ hρ (bS hu hw) (ar (a8 hu ha) (a8 hw ha))]
    intro seq;have eqv:=(ji hρ hu hw).1 seq
    rw [bZ hρ (a8 hu ha) (a8 hw ha),
     mv hu ha su hρ,mv hw ha sw hρ,eqv]
    exact id
 have haxCl : ∀ χ,E χ iY → ∀ ρ,E ρ (ax O A)→dH A z0 FF ρ χ:=by
  let hP:aR 4 (fun u => ∀ ρ,E ρ (ax O (tail u 0))→
   dH (tail u 0) (tail u 1) (tail u 2) ρ (u 0)):=
   cq ((au J (gd aS (ad 0).wk.wk)).imp
    (oA (ad 0).wk.wk (ad 1).wk.wk (ad 2).wk.wk J J.wk))
  let S:=eV (k:=3)
   (P:=fun p z => ∀ ρ,E ρ (ax O (p 0))→dH (p 0) (p 1) (p 2) ρ z)
   hP ![A,z0,FF] aG
  have hS:E S (bA aG):=aZ.2 fun z hz=>((af hP _ aG z).1 hz).1
  have hcl : ∀ z,(kU z ∨ ∃ w φ,E w O∧E φ S∧z=bJ w φ)→E z S:=by
   rintro z (hb | ⟨w,φ,hw,hφS,rfl⟩)
   · exact (af hP _ aG z).2 ⟨mt hb,haxBase z hb⟩
   · obtain ⟨hφf,ih⟩:=(af hP _ aG φ).1 hφS
     exact (af hP _ aG _).2 ⟨aB hw hφf,
      fun ρ hρ=>(cH hρ hw hφf).2 fun d hd=>ih _ (aL hρ hd)⟩
  intro χ hχ
  exact ((af hP _ aG χ).1 (((af kj default aG χ).1 hχ).2 S hS hcl)).2
 rintro ⟨_,l,hl,p,hpf,hpl,hst⟩
 have hind : ∀ m,E m O → ∀ r,E r m→E r (am l)→
  ∀ ρ,E ρ (ax O A)→dH A z0 FF ρ (aC p r):=
  bE (k:=5)
   (P:=fun q m => ∀ r,E r m→E r (am (q 3))→
    ∀ ρ,E ρ (ax O (q 0))→dH (q 0) (q 1) (q 2) ρ (aC (q 4) r))
   (cq ((au J J.wk).imp ((au J (bM (ad 3).wk.wk)).imp
    (cq ((au J (gd aS (ad 0).wk.wk.wk)).imp
     (oA (ad 0).wk.wk.wk (ad 1).wk.wk.wk (ad 2).wk.wk.wk J
      (cD (ad 4).wk.wk.wk J.wk)))))))
   ![A,z0,FF,l,p]
   (fun _ hr=>(aJ _ hr).elim)
   (fun m _ ih r hrm hrl ρ hρ=>by
    rcases ap.1 (hrm:E r (am m)) with hlt | rfl
    · exact ih r hlt hrl ρ hρ
    · have hrf:=bV hpf hrl
      rcases hst r hrl with hG | hax | ⟨a,b,ha,hb,emp⟩
      · exact hmod _ hG hrf ρ hρ
      · exact haxCl _ hax ρ hρ
      · have hal:=aO (ae hl) ha hrl
        have hbl:=aO (ae hl) hb hrl
        have sb:dH A z0 FF ρ (aC p b):=ih b hb hbl ρ hρ;rw [emp] at sb
        exact (bZ hρ (bV hpf hal) hrf).1 sb (ih a ha hal ρ hρ))
 obtain ⟨a0,ha0⟩:=hne
 let ρ0:=gK (k:=1) (F:=fun q _=>q 0) (ad 0).wk (fun _=>a0) O
 have hρ0:E ρ0 (ax O A):=
  bD.2 (cC _ (fun _=>a0) O A fun _ _=>ha0)
 have sbot:=hind (am l) (ae hl) l
  (ap.2 (Or.inr rfl)) (ap.2 (Or.inr rfl)) ρ0 hρ0
 rw [hpl] at sbot;exact gy hρ0 sbot
lemma nk:
 ¬ cX (ay:W) cr:=
 nP (A:=j8 ay) (z0:=ay) (FF:=ay)
  ⟨ay,cA.2 rfl⟩ (fun _ h=>(aJ _ h).elim)
def a6 (φ:W):Prop:=
 E φ aG∧(∀ u,aW u φ→ba u)∧(∀ w,ce w φ→dj w)
lemma mX {k:ℕ} {A:cZ k} (hA:ab k A):
 aR k (fun u=>a6 (A u)):=
 (au hA gc).and <|
  (cq ((e8 J hA.wk).imp (pq J))).and
  (cq ((iK J hA.wk).imp (nd J)))
def gA (φ:W):Prop:=
 E φ aG∧(∀ u,¬ aW u φ)∧(∀ w,ce w φ→dj w)
lemma qx {k:ℕ} {A:cZ k} (hA:ab k A):
 aR k (fun u=>gA (A u)):=
 (au hA gc).and <|
  (cq (e8 J hA.wk).not).and
  (cq ((iK J hA.wk).imp (nd J)))
lemma nV {φ:W}
 (h:gA φ):a6 φ:=⟨h.1,fun u hu=>(h.2.1 u hu).elim,h.2.2⟩
lemma oj:
 a6 (cr:W):=
 ⟨bK,fun u h=>(d3 u h).elim,
  fun _ h=>(bf (by omega) h).elim⟩
lemma lq {a b:W}
 (ha:a6 a) (hb:a6 b):a6 (bz a b):=
 ⟨ar ha.1 hb.1,
  fun u h=>((bW ha.1 hb.1).1 h).elim (ha.2.1 u) (hb.2.1 u),
  fun w h=>((dC ha.1 hb.1).1 h).elim (ha.2.2 w) (hb.2.2 w)⟩
lemma mw {a:W}
 (ha:a6 a):a6 (fZ a):=lq ha oj
lemma jW {v c φ:W}
 (hv:E v O) (hφ:E φ aG) (hall:a6 (bJ v φ)) (hc:ba c):
 a6 (az v c φ)∧bH v c φ:=by
 have hco:=ah hc
 refine ⟨⟨a8 hco hφ,fun u hu => ?_,fun w hw=>
  hall.2.2 w ((dn hv hφ).2 (Or.inr ((iF hco hφ).1 hw)))⟩,
  g2 hφ fun hb=>
   jd (hall.2.2 c ((dn hv hφ).2 (Or.inr hb))) hc⟩
 rcases go hco hφ hu with ⟨hne,huf⟩ | ⟨rfl,_⟩
 · exact hall.2.1 u ((cl hv hφ).2 ⟨hne,huf⟩)
 · exact hc
def jX (r χ:W):Prop:=
 a6 χ∧(∃ v φ,E v O∧E φ aG∧χ=bJ v φ)∧bu χ=r
lemma lT {k:ℕ} {R X:cZ k} (hR:ab k R) (hX:ab k X):
 aR k (fun u=>jX (R u) (X u)):=
 (mX hX).and <|
  (cL (cL ((au (ad 1) aS).and ((au J gc).and
   (cW hX.wk.wk (eU (ad 1) J)))))).and (cW (gC hX) hR)
def hO (r:W):W:=
 jp (k:=1) (P:=fun p x=>jX (p 0) x)
  (lT (ad 0).wk J) (fun _=>r)
lemma pY {k:ℕ} {R:cZ k} (hR:ab k R):
 ab k (fun u=>hO (R u)):=by
 have h0:ab 1 (fun p=>hO (p 0)):=ow (lT (ad 0).wk J)
 exact bo (cL (hR.wk.and (h0.reindex (Fin.cases (1:Fin (k+2)) (fun _=>0)))))
  fun _ _ _ u y=>⟨fun ⟨r,er,hy⟩=>
   (hy:y=hO r).trans (congrArg hO er),
   fun hy=>⟨R u,rfl,hy⟩⟩
def ky (b χ:W):W:=
 am (bh (d7 b (gx χ)))
def fO (r gb:W):W:=
 if ∃ χ,jX r χ then
  aP (dJ (bz (fZ (hO r))
   (fZ (az (jb (jI (hO r)))
    (ky (jI gb) (hO r)) (jI (jI (hO r)))))) (jb gb))
   (am (ky (jI gb) (hO r)))
 else gb
lemma iO:ab 3 (fun u=>fO (u 1) (u 0)):=by
 have hχ:=pY (ad (k:=3) 1)
 have hc:=bM (dK (pN (mT J) (oT hχ)))
 have hhax:=d2 (lo hχ) (lo (io (mS (mT hχ)) hc (mT (mT hχ))))
 exact kb (cL (lT (ad 2) J))
  (b5 (lP hhax (mS J)) (bM hc)) J
def b4 (S r:W):W:=
 d9 (k:=1) (B:=fun p=>aP (p 0) ay) (b5 (ad 0) dS)
  (S:=fun _ r gb=>fO r gb) iO (fun _=>S) r
lemma fG:ab 2 (fun u=>b4 (tail u 0) (u 0)):=
 jF (k:=1) (B:=fun p=>aP (p 0) ay) (b5 (ad 0) dS)
  (S:=fun _ r gb=>fO r gb) iO
def jY (S:W):W:=
 d6 (iM (gK (k:=1) (F:=fun p r=>jb (b4 (p 0) r))
  (mS fG) (fun _=>S) O))
lemma oU {k:ℕ} {S:cZ k} (hS:ab k S):
 ab k (fun u=>jY (S u)):=by
 have h0:ab 1 (fun p=>jY (p 0)):=
  ku (qd (qm aS (mS fG)))
 exact bo (cL (hS.wk.and (h0.reindex (Fin.cases (1:Fin (k+2)) (fun _=>0)))))
  fun _ _ _ u y=>⟨fun ⟨s,es,hy⟩=>(hy:y=jY s).trans (congrArg jY es),
   fun hy=>⟨S u,rfl,hy⟩⟩
lemma oB {S:W}
 (hS : ∀ σ,E σ S→gA σ) (hcon : ¬ cX S cr):
 (∀ σ,E σ S→E σ (jY S))∧
 ¬ cX (jY S) cr∧
 (∀ v φ,E v O→E φ aG→a6 (bJ v φ)→
  ∃ c,ba c∧E (bz (fZ (bJ v φ)) (fZ (az v c φ))) (jY S)):=by
 have hinv : ∀ r,E r O→
  E (jI (b4 S r)) O∧
  (∀ ψ,E ψ (jb (b4 S r))→a6 ψ∧
   ∀ u,aW u ψ→E u (jI (b4 S r)))∧
  ¬ cX (jb (b4 S r)) cr:=
  bE (k:=1)
   (P:=fun p r=>E (jI (b4 (p 0) r)) O∧
    (∀ ψ,E ψ (jb (b4 (p 0) r))→a6 ψ∧
     ∀ u,aW u ψ→E u (jI (b4 (p 0) r)))∧
    ¬ cX (jb (b4 (p 0) r)) cr)
   ((au (mT fG) aS).and <|
    (cq ((au J (mS fG.wk)).imp
     ((mX J).and (cq ((e8 J J.wk).imp
      (au J (mT fG.wk.wk))))))).and
    (oM (mS fG) iW).not) (fun _=>S)
   (by
    rw [b4,eG,gY,fR]
    exact ⟨bt,
     fun σ hσ=>⟨nV (hS σ hσ),fun u hu=>((hS σ hσ).2.1 u hu).elim⟩,
     hcon⟩)
   (fun r hro ih=>by
    obtain ⟨hbo,hmem,hrc⟩:=ih
    rw [b4,dz (b5 (ad 0) dS) iO _ hro]
    change E (jI (fO r (b4 S r))) O∧
     (∀ ψ,E ψ (jb (fO r (b4 S r)))→a6 ψ∧
      ∀ u,aW u ψ→E u (jI (fO r (b4 S r))))∧
     ¬ cX (jb (fO r (b4 S r))) cr
    unfold fO
    by_cases hex : ∃ χ,jX r χ
    · rw [if_pos hex]
      rcases hex with ⟨χ0,hχ0⟩
      have heqχ:hO r=χ0:=
       kR _ (fun _=>r) hχ0 fun y hy=>
        mh (bj hy.1.1) (bj hχ0.1.1) (hy.2.2.trans hχ0.2.2.symm)
      rcases hχ0 with ⟨hχev,⟨v,φ,hv,hφ,rfl⟩,_⟩
      rw [gY,fR,heqχ]
      have hfs:jb (jI (bJ v φ))=v:=by
       unfold bJ;rw [fR,gY]
      have hss:jI (jI (bJ v φ))=φ:=by
       unfold bJ;rw [fR,fR]
      rw [hfs,hss];unfold ky
      let b:=jI (b4 S r)
      let Γ := jb (b4 S r)
      have hmb:=lp (aB hv hφ)
      let m:=d7 b (gx (bJ v φ))
      have hmo:E m O:=dQ hbo hmb.1
      let c:=am (bh m)
      have hcodd:ba c:=⟨m,hmo,rfl⟩
      have hco:E c O:=ah hcodd
      obtain ⟨hsev,hsf⟩:=jW hv hφ hχev hcodd
      let hax:=bz (fZ (bJ v φ)) (fZ (az v c φ))
      have hhaxev:a6 hax:=lq (mw hχev) (mw hsev)
      have lt_cb : ∀ u,E u b→E u c:=fun u hu=>
       ng hmo (gn hmb.1 hu)
      have lt_cχ : ∀ u,E u (gx (bJ v φ))→E u c:=fun u hu=>
       ng hmo (fr hbo hmb.1 hu)
      refine ⟨ae hco,fun ψ hψ => ?_,fun hbot => ?_⟩
      · rcases bc.1 hψ with hG | rfl
        · exact ⟨(hmem ψ hG).1,fun u hu=>
           aO (ae hco) (lt_cb u ((hmem ψ hG).2 u hu))
            (ap.2 (Or.inr rfl))⟩
        · refine ⟨hhaxev,fun u hu => ?_⟩
          rw [bW (aV (aB hv hφ)) (aV hsev.1)] at hu
          unfold fZ at hu
          rw [bW (aB hv hφ) bK,
           bW hsev.1 bK] at hu
          rcases hu with (h1 | h1) | (h1 | h1)
          · exact aO (ae hco) (lt_cχ u (hmb.2 u (Or.inl h1)))
             (ap.2 (Or.inr rfl))
          · exact (d3 u h1).elim
          · rcases go hco hφ h1 with ⟨hne,huf⟩ | ⟨rfl,_⟩
            · exact aO (ae hco)
               (lt_cχ u (hmb.2 u (Or.inl ((cl hv hφ).2 ⟨hne,huf⟩))))
               (ap.2 (Or.inr rfl))
            · exact ap.2 (Or.inr rfl)
          · exact (d3 u h1).elim
      · obtain ⟨hnχ,hns⟩:=nU (aV (aB hv hφ)) (aV hsev.1)
         (eK hhaxev.1 hbot)
        have hnfΓ : ∀ ψ,E ψ Γ → ¬ aW c ψ:=fun ψ hψ hfc=>
         b7 c (lt_cb c ((hmem ψ hψ).2 c hfc))
        have hnfφ : ¬ aW c φ:=fun hfc=>by
         have hcv:c≠v:=fun e=>b7 c (e ▸ lt_cχ v
          (hmb.2 v (Or.inr ((dn hv hφ).2 (Or.inl rfl)))))
         exact b7 c (lt_cχ c (hmb.2 c
          (Or.inl ((cl hv hφ).2 ⟨hcv,hfc⟩))))
        exact hrc (dX hnχ
         (pC hv hco hφ hnfφ hsf (pf hco hnfΓ (pd hsev.1 hns))))
    · rw [if_neg hex];exact ⟨hbo,hmem,hrc⟩)
 let seq:=gK (k:=1) (F:=fun p r=>jb (b4 (p 0) r))
  (mS fG) (fun _=>S) O
 have hseq:eF seq O:=
  dy (k:=1) (F:=fun p r=>jb (b4 (p 0) r))
   (mS fG) (fun _=>S) O
 have step_sub : ∀ r,E r O → ∀ z,E z (jb (b4 S r))→
  E z (jb (b4 S (am r))):=fun r hr z hz=>by
  rw [b4,dz _ _ _ hr];change E z (jb (fO r (b4 S r)))
  unfold fO;split_ifs
  · rw [gY];exact bc.2 (Or.inl hz)
  · exact hz
 have hmono : ∀ r₁ r₂,E r₁ O→E r₂ O→E r₁ r₂→
  ∀ z,E z (aC seq r₁)→E z (aC seq r₂):=fun r₁ r₂ hr₁ hr₂ hlt z hz=>by
  rw [bw (k:=1) (F:=fun p r=>jb (b4 (p 0) r)) (mS fG) _ hr₂]
  rw [bw (k:=1) (F:=fun p r=>jb (b4 (p 0) r)) (mS fG) _ hr₁] at hz
  have hhs1:ab 4 (fun u=>b4 (u 2) (u 3)):=
   bo (fG.reindex (Fin.cases (0:Fin 5) (Fin.cases 4 (fun _=>3))))
    fun _ _ _ _ _=>Iff.rfl
  have hhs2:ab 4 (fun u=>b4 (u 2) (u 1)):=
   bo (fG.reindex (Fin.cases (0:Fin 5) (Fin.cases 2 (fun _=>3))))
    fun _ _ _ _ _=>Iff.rfl
  exact bE (k:=2)
   (P:=fun p r=>E (p 1) r → ∀ w,E w (jb (b4 (p 0) (p 1)))→
    E w (jb (b4 (p 0) r)))
   ((au (ad 1).wk J).imp (cq ((au J (mS hhs1)).imp (au J (mS hhs2)))))
   ![S,r₁] (fun h=>(aJ _ h).elim)
   (fun k' hko ih hk w hw=>by
    rcases ap.1 (hk:E r₁ (am k')) with h' | heq
    · exact step_sub k' hko w (ih h' w hw)
    · exact step_sub k' hko w (heq ▸ hw)) r₂ hr₂ hlt z hz
 have memG : ∀ z,E z (jY S) ↔ ∃ r,E r O∧E z (jb (b4 S r)):=
  fun z=>bG.trans ⟨fun ⟨g,hg,hz⟩=>by
   obtain ⟨r,hp⟩:=(k9 hseq).1 hg
   have hr:=(hseq.2 r).2 ⟨g,hp⟩
   exact ⟨r,hr,((fx hseq.1 hp).symm.trans
    (bw (k:=1) (F:=fun p r=>jb (b4 (p 0) r))
     (mS fG) (fun _=>S) hr)) ▸ hz⟩,
   fun ⟨r,hr,hz⟩=>⟨aC seq r,(k9 hseq).2 ⟨r,db hseq hr⟩,
    (bw (k:=1) (F:=fun p r=>jb (b4 (p 0) r))
     (mS fG) (fun _=>S) hr).symm ▸ hz⟩⟩
 refine ⟨fun σ hσ=>(memG σ).2 ⟨ay,bt,by
  rw [b4,eG,gY];exact hσ⟩,
  fun hbot=>by
   obtain ⟨r,hr,hpr⟩:=lH hseq hmono hbot
   rw [bw _ _ hr] at hpr;exact (hinv r hr).2.2 hpr,
  fun v φ hv hφ hev => ?_⟩
 let r:=bu (bJ v φ)
 have hro:E r O:=bP (bj hev.1)
 have hat:jX r (bJ v φ):=⟨hev,⟨v,φ,hv,hφ,rfl⟩,rfl⟩
 have heqχ:hO r=bJ v φ:=
  kR _ (fun _=>r) hat fun y hy=>
   mh (bj hy.1.1) (bj hev.1) hy.2.2
 let m:=d7 (jI (b4 S r)) (gx (bJ v φ))
 have hmo:E m O:=dQ (hinv r hro).1 (lp hev.1).1
 refine ⟨am (bh m),⟨m,hmo,rfl⟩,(memG _).2 ⟨am r,ae hro,?_⟩⟩
 rw [b4,dz (b5 (ad 0) dS) iO _ hro]
 change E _ (jb (fO r (b4 S r)))
 unfold fO;rw [if_pos ⟨bJ v φ,hat⟩,gY,heqχ]
 unfold bJ ky;simp only [fR,gY]
 exact bc.2 (Or.inr rfl)
def lJ (r ψ:W):Prop:=
 a6 ψ∧bu ψ=r
lemma nC {k:ℕ} {R X:cZ k} (hR:ab k R) (hX:ab k X):
 aR k (fun u=>lJ (R u) (X u)):=
 (mX hX).and (cW (gC hX) hR)
def kZ (r:W):W:=
 jp (k:=1) (P:=fun p x=>lJ (p 0) x) (nC (ad 0).wk J) (fun _=>r)
def gU (r Δ : W):W:=
 if ∃ ψ,lJ r ψ then
  if cX (dJ (kZ r) Δ) cr then Δ else dJ (kZ r) Δ
 else Δ
lemma mz:ab 3 (fun u=>gU (u 1) (u 0)):=by
 have hψ0:ab 1 (fun p=>kZ (p 0)):=ow (nC (ad 0).wk J)
 have hψ:ab 3 (fun u=>kZ (u 1)):=
  bo (hψ0.reindex (Fin.cases 0 (fun _=>2))) fun _ _ _ _ _=>Iff.rfl
 exact kb (cL (nC (ad 2) J))
  (kb (oM (lP hψ J) iW) J (lP hψ J)) J
def cQ (S r:W):W:=
 d9 (k:=1) (B:=fun p=>jY (p 0)) (oU (ad 0))
  (S:=fun _ r Δ => gU r Δ) mz (fun _=>S) r
lemma gI:ab 2 (fun u=>cQ (tail u 0) (u 0)):=
 jF (k:=1) (B:=fun p=>jY (p 0)) (oU (ad 0))
  (S:=fun _ r Δ => gU r Δ) mz
def gq (S:W):W:=
 d6 (iM (gK (k:=1) (F:=fun p r=>cQ (p 0) r)
  gI (fun _=>S) O))
lemma qB {k:ℕ} {S:cZ k} (hS:ab k S):
 ab k (fun u=>gq (S u)):=by
 have h0:ab 1 (fun p=>gq (p 0)):=ku (qd (qm aS gI))
 exact bo (cL (hS.wk.and (h0.reindex (Fin.cases (1:Fin (k+2)) (fun _=>0)))))
  fun _ _ _ u y=>⟨fun ⟨s,es,hy⟩=>(hy:y=gq s).trans (congrArg gq es),
   fun hy=>⟨S u,rfl,hy⟩⟩
lemma l6 {S:W}
 (hS : ∀ σ,E σ S→gA σ) (hcon : ¬ cX S cr):
 (∀ σ,E σ S→E σ (gq S))∧
 ¬ E cr (gq S)∧
 (∀ ψ,a6 ψ→cX (gq S) ψ→E ψ (gq S))∧
 (∀ a b,a6 a→a6 b→
  (E (bz a b) (gq S)↔(E a (gq S)→E b (gq S))))∧
 (∀ v φ,E v O→E φ aG→a6 (bJ v φ)→
  (E (bJ v φ) (gq S) ↔ ∀ c,ba c→E (az v c φ) (gq S))):=by
 obtain ⟨hSG,hGcon,hGwit⟩:=oB hS hcon
 have hstep_con : ∀ r,E r O → ¬ cX (cQ S r) cr:=
  bE (k:=1) (P:=fun p r => ¬ cX (cQ (p 0) r) cr)
   (oM gI iW).not (fun _=>S)
   (by rwa [cQ,eG])
   (fun r hro ih=>by
    rw [cQ,dz _ _ _ hro]
    change ¬ cX (gU r (cQ S r)) cr
    unfold gU;split_ifs <;> assumption)
 have step_sub : ∀ r,E r O → ∀ z,E z (cQ S r)→E z (cQ S (am r)):=
  fun r hr z hz=>by
   rw [cQ,dz _ _ _ hr];change E z (gU r (cQ S r))
   unfold gU;by_cases h1 : ∃ ψ,lJ r ψ
   · rw [if_pos h1];by_cases h2:cX (dJ (kZ r) (cQ S r)) cr
     · rw [if_pos h2];exact hz
     · rw [if_neg h2];exact bc.2 (Or.inl hz)
   · rw [if_neg h1];exact hz
 let seq:=gK (k:=1) (F:=fun p r=>cQ (p 0) r) gI (fun _=>S) O
 have hseq:eF seq O:=
  dy (k:=1) (F:=fun p r=>cQ (p 0) r) gI (fun _=>S) O
 have hmono : ∀ r₁ r₂,E r₁ O→E r₂ O→E r₁ r₂→
  ∀ z,E z (aC seq r₁)→E z (aC seq r₂):=fun r₁ r₂ hr₁ hr₂ hlt z hz=>by
  rw [bw (k:=1) (F:=fun p r=>cQ (p 0) r) gI _ hr₂]
  rw [bw (k:=1) (F:=fun p r=>cQ (p 0) r) gI _ hr₁] at hz
  have hls1:ab 4 (fun u=>cQ (u 2) (u 3)):=
   bo (gI.reindex (Fin.cases (0:Fin 5) (Fin.cases 4 (fun _=>3))))
    fun _ _ _ _ _=>Iff.rfl
  have hls2:ab 4 (fun u=>cQ (u 2) (u 1)):=
   bo (gI.reindex (Fin.cases (0:Fin 5) (Fin.cases 2 (fun _=>3))))
    fun _ _ _ _ _=>Iff.rfl
  exact bE (k:=2)
   (P:=fun p r=>E (p 1) r → ∀ w,E w (cQ (p 0) (p 1))→E w (cQ (p 0) r))
   ((au (ad 1).wk J).imp (cq ((au J hls1).imp (au J hls2))))
   ![S,r₁] (fun h=>(aJ _ h).elim)
   (fun k' hko ih hk w hw=>by
    rcases ap.1 (hk:E r₁ (am k')) with h' | heq
    · exact step_sub k' hko w (ih h' w hw)
    · exact step_sub k' hko w (heq ▸ hw)) r₂ hr₂ hlt z hz
 have memD : ∀ z,E z (gq S) ↔ ∃ r,E r O∧E z (cQ S r):=
  fun z=>bG.trans ⟨fun ⟨g,hg,hz⟩=>by
   obtain ⟨r,hp⟩:=(k9 hseq).1 hg
   have hr:=(hseq.2 r).2 ⟨g,hp⟩
   exact ⟨r,hr,((fx hseq.1 hp).symm.trans
    (bw (k:=1) (F:=fun p r=>cQ (p 0) r) gI (fun _=>S) hr)) ▸ hz⟩,
   fun ⟨r,hr,hz⟩=>⟨aC seq r,(k9 hseq).2 ⟨r,db hseq hr⟩,
    (bw (k:=1) (F:=fun p r=>cQ (p 0) r) gI (fun _=>S) hr).symm ▸ hz⟩⟩
 have hGD : ∀ z,E z (jY S)→E z (gq S):=fun z hz=>
  (memD z).2 ⟨ay,bt,by rwa [cQ,eG]⟩
 have hDcon : ¬ cX (gq S) cr:=fun hbot=>by
  obtain ⟨r,hr,hpr⟩:=lH hseq hmono hbot
  rw [bw _ _ hr] at hpr;exact hstep_con r hr hpr
 have hmax : ∀ ψ,a6 ψ → ¬ cX (dJ ψ (gq S)) cr→E ψ (gq S):=
  fun ψ hψ hnc=>by
   let r:=bu ψ
   have hro:E r O:=bP (bj hψ.1)
   have hat:lJ r ψ:=⟨hψ,rfl⟩
   have heqψ:kZ r=ψ:=
    kR _ (fun _=>r) hat fun y hy=>
     mh (bj hy.1.1) (bj hψ.1) hy.2
   have hncr : ¬ cX (dJ ψ (cQ S r)) cr:=fun h=>
    hnc (kk (fun z hz=>(bc.1 hz).elim
     (fun h'=>bc.2 (Or.inl ((memD z).2 ⟨r,hro,h'⟩)))
     (fun e=>bc.2 (Or.inr e))) h)
   refine (memD ψ).2 ⟨am r,ae hro,?_⟩
   rw [cQ,dz (oU (ad 0)) mz _ hro]
   change E ψ (gU r (cQ S r))
   unfold gU;rw [if_pos ⟨ψ,hat⟩,heqψ,if_neg hncr]
   exact bc.2 (Or.inr rfl)
 have hneg : ∀ ψ,a6 ψ → ¬ E ψ (gq S)→E (fZ ψ) (gq S):=fun ψ hψ hn=>by
  have hpn:cX (gq S) (fZ ψ):=
   eK hψ.1 (Classical.not_not.1 fun hnc=>hn (hmax ψ hψ hnc))
  exact hmax (fZ ψ) (mw hψ) fun hbot2=>
   hDcon (dX (eK (aV hψ.1) hbot2) hpn)
 have hcl : ∀ ψ,a6 ψ→cX (gq S) ψ→E ψ (gq S):=fun ψ hψ hp=>by
  by_contra hn;exact hDcon (dX (fF (aV hψ.1) (hneg ψ hψ hn)) hp)
 refine ⟨fun σ hσ=>hGD σ (hSG σ hσ),fun h=>hDcon (fF bK h),hcl,
  fun a b ha hb=>⟨fun himp s=>hcl b hb
   (dX (fF (ar ha.1 hb.1) himp) (fF ha.1 s)),
   fun h=>by
    by_cases s:E a (gq S)
    · exact hcl (bz a b) (lq ha hb)
       (dX (nB _ hb.1 ha.1) (fF hb.1 (h s)))
    · exact hcl (bz a b) (lq ha hb) (eK ha.1 (lS hb.1
       (dX (fF (aV ha.1) (bc.2 (Or.inl (hneg a ha s))))
        (fF ha.1 (bc.2 (Or.inr rfl))))))⟩,
  fun v φ hv hφ hall=>⟨fun hm c hc=>by
   obtain ⟨hsev,hsf⟩:=jW hv hφ hall hc
   exact hcl _ hsev (dX (jV _ (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨v,c,φ,hv,ah hc,hφ,hsf,rfl⟩))))) (fF hall.1 hm)),
   fun hallc=>by
    by_contra hn
    obtain ⟨c,hc,hwit⟩:=hGwit v φ hv hφ hall
    obtain ⟨hsev,_⟩:=jW hv hφ hall hc
    exact hDcon (dX
     (dX (fF (ar (aV hall.1) (aV hsev.1)) (hGD _ hwit))
      (fF (aV hall.1) (hneg _ hall hn)))
     (fF hsev.1 (hallc c hc)))⟩⟩
inductive bk:Type
 | falsum:bk
 | eq:ℕ→ℕ→bk
 | mem:ℕ→ℕ→bk
 | imp:bk→bk→bk
 | all:ℕ→bk→bk
def lU (l:List ℕ):ℕ:=l.toFinset.sum (2 ^ ·)
def nl (a b:ℕ):ℕ:=lU [a,b]
def i0 (a b:ℕ):ℕ:=nl (lU [a]) (nl a b)
lemma kz (l:List ℕ):
 fD (ci (l.map (H (W:=W))))=H (lU l):=by
 have heq:ci (l.map (H (W:=W)))=
  ci (l.toFinset.toList.map (H (W:=W))):=bX fun z=>by
  simp only [bq,List.mem_map,Finset.mem_toList,List.mem_toFinset]
 rw [heq,mi];rfl
def iq:ℕ→ℕ
 | 0=>0
 | k+1=>lU ((List.range (k+1)).attach.map fun j=>iq j.1)
termination_by k=>k
decreasing_by exact List.mem_range.1 j.2
lemma kK {x y:W} {a b:ℕ}
 (ha:bu x=H a) (hb:bu y=H b):
 bu (js x y)=H (nl a b):=by
 have hr:gR (k:=0) (F:=fun _ u=>bu u) (gC J) default (js x y)=
  ci ([a,b].map (H (W:=W))):=bX fun z=>by
  rw [bd,bq];simp only [cv,List.map,List.mem_cons,List.not_mem_nil,
   or_false]
  exact ⟨fun ⟨u,hu,ez⟩=>hu.elim (fun e=>Or.inl (ez.trans (e ▸ ha)))
   (fun e=>Or.inr (ez.trans (e ▸ hb))),
   fun h=>h.elim (fun e=>⟨x,Or.inl rfl,e.trans ha.symm⟩)
    (fun e=>⟨y,Or.inr rfl,e.trans hb.symm⟩)⟩
 rw [kP,hr,kz];rfl
lemma ef {x y:W} {a b:ℕ}
 (ha:bu x=H a) (hb:bu y=H b):
 bu (aP x y)=H (i0 a b):=by
 have hs:nl a a=lU [a]:=by simp [nl,lU]
 exact kK (hs ▸ kK ha ha) (kK ha hb)
lemma fp:
 ∀ k:ℕ,bu (H k:W)=H (iq k)
 | 0=>by
  have hr:gR (k:=0) (F:=fun _ u=>bu u) (gC J) default (ay:W)=
   ci (([]:List ℕ).map (H (W:=W))):=bX fun z=>by
   rw [bd,bq];simp [aJ]
  rw [iq];change bu (ay:W)=H 0
  rw [kP,hr,kz];rfl
 | k+1=>by
  let l:=(List.range (k+1)).attach.map fun j=>iq j.1
  have hr:gR (k:=0) (F:=fun _ u=>bu u) (gC J) default (H (k+1):W)=
   ci (l.map (H (W:=W))):=bX fun z=>by
   rw [bd,bq,List.mem_map]
   constructor
   · rintro ⟨u,hu,rfl⟩
     obtain ⟨j,hj,rfl⟩:=bl.1 hu
     exact ⟨iq j,List.mem_map.2 ⟨⟨j,List.mem_range.2 hj⟩,
      List.mem_attach _ _,rfl⟩,(fp j).symm⟩
   · rintro ⟨m,hm,rfl⟩
     obtain ⟨⟨j,hj⟩,_,rfl⟩:=List.mem_map.1 hm
     have hjk:j < k+1:=List.mem_range.1 hj
     exact ⟨H j,cB hjk,(fp j).symm⟩
  rw [iq,kP,hr,kz]
def bQ (s:W):Prop:=
 E s jC ∧ ∃ m:ℕ,bu s=H m
lemma pg:bQ (ay:W):=
 ⟨iI,0,by have h:=fp (W:=W) 0;rwa [iq] at h⟩
lemma aH (k:ℕ):
 bQ (H k:W):=⟨aN (ac k),iq k,fp k⟩
lemma eL {x y:W}
 (hx:bQ x) (hy:bQ y):bQ (aP x y):=by
 rcases hx with ⟨hxf,a,ea⟩;rcases hy with ⟨hyf,b,eb⟩
 exact ⟨bx hxf hyf,i0 a b,ef ea eb⟩
lemma oV {l:List W}
 (hl : ∀ x∈l,bQ x):bQ (ci l):=by
 have hmem : ∀ x∈l,∃ m:ℕ,bu x=H m:=fun x hx=>(hl x hx).2
 let ms:List ℕ:=l.attach.map fun x=>choose (hmem x.1 x.2)
 refine ⟨jP fun x hx=>(hl x hx).1,lU ms,?_⟩
 have hr:gR (k:=0) (F:=fun _ u=>bu u) (gC J) default (ci l)=
  ci (ms.map (H (W:=W))):=bX fun z=>by
  rw [bd,bq,List.mem_map]
  refine ⟨fun ⟨u,hu,ez⟩ => ?_,fun ⟨m,hm,ez⟩ => ?_⟩
  · have hul:=bq.1 hu
    exact ⟨choose (hmem u hul),List.mem_map.2 ⟨⟨u,hul⟩,List.mem_attach _ _,rfl⟩,
     (ez.trans (choose_spec (hmem u hul))).symm⟩
  · obtain ⟨⟨u,hul⟩,_,rfl⟩:=List.mem_map.1 hm
    exact ⟨u,bq.2 hul,((choose_spec (hmem u hul)).trans ez).symm⟩
 rw [kP,hr,kz]
lemma oC {k:W} (hk:E k O):
 E k (bu k)∨k=bu k:=
 bE (k:=0) (P:=fun _ k=>E k (bu k)∨k=bu k)
  ((au J (gC J)).or (cW J (gC J))) (default:Fin 0→W)
  ((jc (aw (bP iI))).elim
   (fun e=>Or.inr e.symm) Or.inl)
  (fun m hmo ih=>by
   have hlt:E (bu m) (bu (am m)):=
    gF (aN (ae hmo)) (ap.2 (Or.inr rfl))
   have hm_lt:E m (bu (am m)):=(ih:E m (bu m)∨m=bu m).elim
    (fun h=>aO (bP (aN (ae hmo))) h hlt)
    (fun e=>by rwa [← e] at hlt)
   exact (cN (aw hmo)
    (aw (bP (aN (ae hmo)))) hm_lt)) k hk
lemma el {k m:W}
 (hk:E k O) (hm:E m O) (hlt:E (bu k) m):E k m:=
 (oC hk).elim (fun h=>aO hm h hlt) (fun e=>e.symm ▸ hlt)
def it:bk→ℕ
 | .falsum=>i0 (iq 0) 0
 | .eq a b=>i0 (iq 3) (i0 (iq a) (iq b))
 | .mem a b=>i0 (iq 4) (i0 (iq a) (iq b))
 | .imp φ ψ=>i0 (iq 1) (i0 (it φ) (it ψ))
 | .all v φ=>i0 (iq 2) (i0 (iq v) (it φ))
def be:bk→W
 | .falsum=>cr
 | .eq a b=>hH (H a) (H b)
 | .mem a b=>bn (H a) (H b)
 | .imp φ ψ=>bz (be φ) (be ψ)
 | .all v φ=>bJ (H v) (be φ)
lemma lK (φ:bk) {k:ℕ}:ab k (fun _=>be φ):=by
 induction φ with
 | falsum=>exact iW
 | eq a b=>exact mW (bm a) (bm b)
 | mem a b=>exact h9 (bm a) (bm b)
 | imp _ _ i1 i2=>exact d2 i1 i2
 | all v _ ih=>exact eU (bm v) ih
lemma fP (φ:bk):
 E (be φ:W) gv:=by
 induction φ with
 | falsum=>exact ki (Or.inl rfl)
 | eq a b=>exact ki (Or.inr (Or.inr (Or.inr (Or.inl
  ⟨_,_,ac a,ac b,rfl⟩))))
 | mem a b=>exact ki (Or.inr (Or.inr (Or.inr (Or.inr
  ⟨_,_,ac a,ac b,rfl⟩))))
 | imp _ _ i1 i2=>exact ki (Or.inr (Or.inl ⟨_,_,i1,i2,rfl⟩))
 | all v _ ih=>exact ki (Or.inr (Or.inr (Or.inl ⟨_,_,ac v,ih,rfl⟩)))
lemma aU (φ:bk):
 E (be φ:W) aG:=ck (fP φ)
lemma dg (φ:bk):
 bu (be φ:W)=H (it φ):=by
 induction φ with
 | falsum=>
  have h0:bu (ay:W)=H 0:=by
   have h:=fp (W:=W) 0;rwa [iq] at h
  exact ef (fp (W:=W) 0) h0
 | eq a b=>
  exact (ef (fp (W:=W) 3)
   (ef (fp (W:=W) a) (fp (W:=W) b)):
   bu (hH (H a:W) (H b))=_)
 | mem a b=>
  exact (ef (fp (W:=W) 4)
   (ef (fp (W:=W) a) (fp (W:=W) b)):
   bu (bn (H a:W) (H b))=_)
 | imp _ _ i1 i2=>
  exact (ef (fp (W:=W) 1) (ef i1 i2):
   bu (bz _ _)=_)
 | all v _ ih=>
  exact (ef (fp (W:=W) 2)
   (ef (fp (W:=W) v) ih):bu (bJ (H v:W) _)=_)
end
lemma ph {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] {φ ψ:bk}
 (h:it φ=it ψ):φ=ψ:=by
 suffices ∀ a b:bk,(be a:W)=be b→a=b from
  this φ ψ (mh (bj (aU φ)) (bj (aU ψ))
   ((dg φ).trans (h ▸ (dg ψ).symm)))
 intro a;induction a with
 | falsum=>intro b he;cases b <;> first | rfl | exact absurd (a7 he).1 (by omega)
 | eq x y=>
  intro b he;cases b with
  | eq c d=>rcases n0 he with ⟨e1,e2⟩;rw [aK e1,aK e2]
  | _=>exact absurd (a7 he).1 (by omega)
 | mem x y=>
  intro b he;cases b with
  | mem c d=>rcases nh he with ⟨e1,e2⟩;rw [aK e1,aK e2]
  | _=>exact absurd (a7 he).1 (by omega)
 | imp _ _ i1 i2=>
  intro b he;cases b with
  | imp c d=>rcases la he with ⟨e1,e2⟩;rw [i1 c e1,i2 d e2]
  | _=>exact absurd (a7 he).1 (by omega)
 | all _ _ ih=>
  intro b he;cases b with
  | all w c=>rcases jt he with ⟨e1,e2⟩;rw [aK e1,ih c e2]
  | _=>exact absurd (a7 he).1 (by omega)
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma mM:
 ∀ (M:ℕ) {x:W},E x gv→E (bu x) (H M)→
  ∃ φ:bk,x=be φ∧it φ < M:=by
 intro M
 induction M with
 | zero=>intro _ _ h;exact (aJ _ h).elim
 | succ M ih=>
  intro x hx hlt
  rcases ap.1 hlt with hlt' | heq
  · obtain ⟨φ,rfl,hc⟩:=ih hx hlt';exact ⟨φ,rfl,Nat.lt_succ_of_lt hc⟩
  · have hM:=ac (W:=W) M
    have sub_nat : ∀ {u:W},E u O→E (bu u) (bu x) → ∃ a:ℕ,u=H a:=
     fun hu h=>by
      obtain ⟨a,_,e⟩:=bl.1 (el hu hM (heq ▸ h))
      exact ⟨a,e⟩
    rcases oz hx with rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨v,a,hv,ha,rfl⟩ |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩
    · refine ⟨.falsum,rfl,?_⟩
      change bu (be .falsum)=H M at heq
      rw [dg .falsum] at heq;rw [aK heq];exact Nat.lt_succ_self _
    · obtain ⟨φ₁,rfl,_⟩:=ih ha
       (heq ▸ iN (ck ha) (ck hb))
      obtain ⟨φ₂,rfl,_⟩:=ih hb
       (heq ▸ im (ck ha) (ck hb))
      refine ⟨.imp φ₁ φ₂,rfl,?_⟩
      change bu (be (.imp φ₁ φ₂))=H M at heq
      rw [dg] at heq;rw [aK heq];exact Nat.lt_succ_self _
    · have hvl:E (bu v) (bu (bJ v a)):=
       aO (bP (bj (aB hv (ck ha))))
        (gH (aN hv) (bj (ck ha)))
        (cK (aN (ac 2))
         (bx (aN hv) (bj (ck ha))))
      obtain ⟨k,rfl⟩:=sub_nat hv hvl
      obtain ⟨φ₁,rfl,_⟩:=ih ha (heq ▸ jS hv (ck ha))
      refine ⟨.all k φ₁,rfl,?_⟩
      change bu (be (.all k φ₁))=H M at heq
      rw [dg] at heq;rw [aK heq];exact Nat.lt_succ_self _
    · have hul:E (bu u) (bu (hH u v)):=
       aO (bP (bj (bS hu hv)))
        (gH (aN hu) (aN hv))
        (cK (aN (ac 3))
         (bx (aN hu) (aN hv)))
      have hvl:E (bu v) (bu (hH u v)):=
       aO (bP (bj (bS hu hv)))
        (cK (aN hu) (aN hv))
        (cK (aN (ac 3))
         (bx (aN hu) (aN hv)))
      obtain ⟨a,rfl⟩:=sub_nat hu hul;obtain ⟨b,rfl⟩:=sub_nat hv hvl
      refine ⟨.eq a b,rfl,?_⟩
      change bu (be (.eq a b))=H M at heq
      rw [dg] at heq;rw [aK heq];exact Nat.lt_succ_self _
    · have hul:E (bu u) (bu (bn u v)):=
       aO (bP (bj (ai hu hv)))
        (gH (aN hu) (aN hv))
        (cK (aN (ac 4))
         (bx (aN hu) (aN hv)))
      have hvl:E (bu v) (bu (bn u v)):=
       aO (bP (bj (ai hu hv)))
        (cK (aN hu) (aN hv))
        (cK (aN (ac 4))
         (bx (aN hu) (aN hv)))
      obtain ⟨a,rfl⟩:=sub_nat hu hul;obtain ⟨b,rfl⟩:=sub_nat hv hvl
      refine ⟨.mem a b,rfl,?_⟩
      change bu (be (.mem a b))=H M at heq
      rw [dg] at heq;rw [aK heq];exact Nat.lt_succ_self _
def bF {α:Type} (env:ℕ→α) (v:ℕ) (d:α):ℕ→α:=
 fun k=>if k=v then d else env k
def c7 (A:W):
 (ℕ→W)→bk→Prop
 | _,.falsum=>False
 | env,.eq a b=>env a=env b
 | env,.mem a b=>E (env a) (env b)
 | env,.imp φ ψ=>c7 A env φ→c7 A env ψ
 | env,.all v φ => ∀ d,E d A→c7 A (bF env v d) φ
def cR:
 (ℕ→W)→bk→Prop
 | _,.falsum=>False
 | env,.eq a b=>env a=env b
 | env,.mem a b=>E (env a) (env b)
 | env,.imp φ ψ=>cR env φ→cR env ψ
 | env,.all v φ => ∀ d,cR (bF env v d) φ
def cS:bk→ℕ
 | .falsum=>0
 | .eq a b=>max (a+1) (b+1)
 | .mem a b=>max (a+1) (b+1)
 | .imp φ ψ=>max (cS φ) (cS ψ)
 | .all v φ=>max (v+1) (cS φ)
end
lemma jk {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] {A:W}
 (φ:bk) {e₁ e₂:ℕ→W} (h : ∀ k < cS φ,e₁ k=e₂ k):
 c7 A e₁ φ↔c7 A e₂ φ:=by
 induction φ generalizing e₁ e₂ with
 | falsum=>exact Iff.rfl
 | eq a b=>
  dsimp [c7,cS] at h ⊢;rw [h a (by omega),h b (by omega)]
 | mem a b=>
  dsimp [c7,cS] at h ⊢;rw [h a (by omega),h b (by omega)]
 | imp _ _ i1 i2=>
  dsimp [c7,cS] at h ⊢
  rw [i1 fun k hk=>h k (by omega),i2 fun k hk=>h k (by omega)]
 | all v _ ih=>
  dsimp [c7,cS] at h ⊢
  refine forall_congr' fun d=>imp_congr_right fun _=>ih fun k hk => ?_
  unfold bF;split_ifs with hv;exacts [rfl,h k (by omega)]
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
end
lemma jl {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
 (φ:bk) {e₁ e₂:ℕ→W} (h : ∀ k < cS φ,e₁ k=e₂ k):
 cR e₁ φ↔cR e₂ φ:=by
 induction φ generalizing e₁ e₂ with
 | falsum=>exact Iff.rfl
 | eq a b=>dsimp [cR,cS] at h ⊢;rw [h a (by omega),h b (by omega)]
 | mem a b=>dsimp [cR,cS] at h ⊢;rw [h a (by omega),h b (by omega)]
 | imp _ _ i1 i2=>
  dsimp [cR,cS] at h ⊢
  rw [i1 fun k hk=>h k (by omega),i2 fun k hk=>h k (by omega)]
 | all v _ ih=>
  dsimp [cR,cS] at h ⊢
  refine forall_congr' fun d=>ih fun k hk => ?_
  unfold bF;split_ifs;exacts [rfl,h k (by omega)]
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma g3 {A z0 FF ρ:W}
 (φ:bk) (hρ:E ρ (ax O A)):
 dH A z0 FF ρ (be φ)↔c7 A (fun k=>aC ρ (H k)) φ:=by
 induction φ generalizing ρ with
 | falsum=>exact ⟨fun h=>gy hρ h,False.elim⟩
 | eq a b=>exact ji hρ (ac a) (ac b)
 | mem a b=>exact d4 hρ (ac a) (ac b)
 | imp a b i1 i2=>
  exact (bZ hρ (aU a) (aU b)).trans (imp_congr (i1 hρ) (i2 hρ))
 | all v a ih=>
  refine (cH hρ (ac v) (aU a)).trans
   (forall_congr' fun d=>imp_congr_right fun hd=>(ih (aL hρ hd)).trans ?_)
  refine jk a fun k _ => ?_
  rw [aq (ac k)];unfold bF
  by_cases hkv:k=v
  · subst hkv;simp
  · rw [if_neg fun e=>hkv (aK e),if_neg hkv]
lemma qi {k:ℕ}:aR k (fun _=>False):=
 (cW dS dS).not.of_iff fun _ _ _ _=>⟨fun h=>h rfl,False.elim⟩
lemma pi (φ:bk):
 aR 1 (fun u=>cR (fun k=>aC (u 0) (H k)) φ):=by
 induction φ with
 | falsum=>exact qi
 | eq a b=>exact cW (cD J (bm a)) (cD J (bm b))
 | mem a b=>exact au (cD J (bm a)) (cD J (bm b))
 | imp _ _ i1 i2=>exact i1.imp i2
 | all v a ih=>
  have hsub:aR 2 (fun u=>
   cR (fun k=>aC (bI (u 1) (H v) (u 0)) (H k)) a):=
   (cL ((nj (ad 1) (bm v) J).and
    (ih.reindex (fun _=>0)))).of_iff fun _ _ _ u=>
    ⟨fun ⟨e,he,hs⟩=>by
     have he':e=bI (u 1) (H v) (u 0):=he
     have hs':cR (fun k=>aC e (H k)) a:=hs
     rwa [← he'],
     fun hs=>⟨bI (u 1) (H v) (u 0),rfl,hs⟩⟩
  have hsub2:aR 2 (fun u=>
   cR (bF (fun k=>aC (u 1) (H k)) v (u 0)) a):=
   hsub.of_iff fun _ _ _ u=>jl a fun k _=>by
    rw [aq (ac k)];unfold bF
    by_cases hkv:k=v
    · subst hkv;rw [if_pos rfl,if_pos rfl]
    · rw [if_neg fun e=>hkv (aK e),if_neg hkv]
  exact cq hsub2
lemma pj (φ:bk):
 aR 2 (fun u=>c7 (u 1) (fun k=>aC (u 0) (H k)) φ):=by
 induction φ with
 | falsum=>exact qi
 | eq a b=>exact cW (cD J (bm a)) (cD J (bm b))
 | mem a b=>exact au (cD J (bm a)) (cD J (bm b))
 | imp _ _ i1 i2=>exact i1.imp i2
 | all v a ih=>
  have hsub:aR 3 (fun u=>
   c7 (u 2) (bF (fun k=>aC (u 1) (H k)) v (u 0)) a):=
   (cL ((nj (ad 1) (bm v) J).and
    (ih.reindex (Fin.cases 0 (fun _=>3))))).of_iff fun _ _ _ u=>by
    have hc:c7 (u 2) (fun k=>aC (bI (u 1) (H v) (u 0)) (H k)) a↔
     c7 (u 2) (bF (fun k=>aC (u 1) (H k)) v (u 0)) a:=
     jk a fun k _=>by
      rw [aq (ac k)];unfold bF
      by_cases hkv:k=v
      · subst hkv;rw [if_pos rfl,if_pos rfl]
      · rw [if_neg fun e'=>hkv (aK e'),if_neg hkv]
    refine ⟨?_,fun hs=>⟨bI (u 1) (H v) (u 0),rfl,hc.2 hs⟩⟩
    rintro ⟨e,he,hs⟩
    have he':e=bI (u 1) (H v) (u 0):=he
    have hs':c7 (u 2) (fun k=>aC e (H k)) a:=hs
    rw [he'] at hs';exact hc.1 hs'
  exact cq ((au J (ad 2)).imp hsub)
def iu:bk→List bk
 | .falsum=>[.falsum]
 | .eq a b=>[.eq a b]
 | .mem a b=>[.mem a b]
 | .imp a b => .imp a b :: (iu a ++ iu b)
 | .all v a => .all v a :: iu a
lemma gD (φ:bk):φ∈iu φ:=by cases φ <;> simp [iu]
def mY:List bk→ℕ
 | []=>0
 | φ :: L=>max (cS φ) (mY L)
lemma nn {φ:bk} {L:List bk} (h:φ∈L):
 cS φ≤mY L:=by
 induction L with
 | nil=>cases h
 | cons a L ih=>
  rcases List.mem_cons.1 h with rfl | h'
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)
def kV
 (v:ℕ) (θ:bk) (f β:W):Prop:=
 bU β∧(∃ d,dU d=β ∧ ¬ cR (bF (fun k=>aC f (H k)) v d) θ)∧
  ∀ β',E β' β → ¬ ∃ d,dU d=β'∧
   ¬ cR (bF (fun k=>aC f (H k)) v d) θ
lemma km (v:ℕ) (θ:bk):
 aR 2 (fun u => ∃ d,dU d=u 0∧
  ¬ cR (bF (fun k=>aC (tail u 0) (H k)) v d) θ):=by
 have hneg:aR 2 (fun w=>
  ¬ cR (bF (fun k=>aC (w 1) (H k)) v (w 0)) θ):=
  (cL ((nj (ad 1) (bm v) J).and
   ((pi θ).not.reindex (fun _=>0)))).of_iff
   fun _ _ _ w=>⟨fun ⟨e,he,hn⟩ hs=>hn ((jl θ fun k _=>by
    have he':e=bI (w 1) (H v) (w 0):=he
    change aC e (H k)=_
    rw [he',aq (ac k)];unfold bF
    by_cases hkv:k=v
    · subst hkv;simp
    · rw [if_neg fun e'=>hkv (aK e'),if_neg hkv]).2 hs),
    fun hn=>⟨bI (w 1) (H v) (w 0),rfl,fun hs=>
     hn ((jl θ fun k _=>by
      change aC (bI (w 1) (H v) (w 0)) (H k)=_
      rw [aq (ac k)];unfold bF
      by_cases hkv:k=v
      · subst hkv;simp
      · rw [if_neg fun e'=>hkv (aK e'),if_neg hkv]).1 hs)⟩⟩
 exact cL ((cW (k8 J) J.wk).and (hneg.reindex (Fin.cases 0 (fun _=>2))))
lemma lx (v:ℕ) (θ:bk):
 aR 2 (fun u=>kV v θ (tail u 0) (u 0)):=
 (kd J).and <| (km v θ).and <|
  cq ((au J J.wk).imp ((km v θ).reindex (Fin.cases 0 (fun _=>2))).not)
def ft
 (v:ℕ) (θ:bk) (f:W):W:=
 am (jp (k:=1) (P:=fun p β=>kV v θ (p 0) β) (lx v θ) (fun _=>f))
lemma jH (v:ℕ) (θ:bk):
 ab 1 (fun p=>ft v θ (p 0)):=
 bM (ow (lx v θ))
lemma l7
 (v:ℕ) (θ:bk) (f:W):bU (ft v θ f):=by
 unfold ft jp
 split_ifs with h
 · exact cO (choose_spec h).1.1
 · exact cO iT
lemma nW
 (v:ℕ) (θ:bk) (f:W)
 (hex : ∃ d,¬ cR (bF (fun k=>aC f (H k)) v d) θ):
 ∃ d,E d (bb (ft v θ f))∧
  ¬ cR (bF (fun k=>aC f (H k)) v d) θ:=by
 obtain ⟨d0,hd0⟩:=hex
 have hspec0:=eA d0
 let S:=eV (k:=1)
  (P:=fun p β => ∃ d,dU d=β∧
   ¬ cR (bF (fun k=>aC (p 0) (H k)) v d) θ)
  (km v θ) (fun _=>f) (am (dU d0))
 obtain ⟨β,hβ,hmin⟩:=eZ S
  ⟨dU d0,(af (km v θ) (fun _=>f) _ _).2
   ⟨ap.2 (Or.inr rfl),d0,rfl,hd0⟩⟩
 obtain ⟨hβs,d1,hd1r,hd1⟩:=(af (km v θ) (fun _=>f) _ β).1 hβ
 have hβo:bU β:=d8 (cO hspec0.1) hβs
 have hmw:kV v θ f β:=⟨hβo,⟨d1,hd1r,hd1⟩,fun β' hβ' hex'=>
  hmin β' ((af (km v θ) (fun _=>f) _ β').2
   ⟨(cO hspec0.1).1 β' β hβ' hβs,hex'⟩) hβ'⟩
 have hu : ∀ y,kV v θ f y→y=β:=fun y hy=>by
  rcases cg hy.1 hβo with h | h | h
  · exact (hmw.2.2 y h hy.2.1).elim
  · exact h
  · exact (hy.2.2 β h hmw.2.1).elim
 refine ⟨d1,?_,hd1⟩
 rw [ft,kR (lx v θ) (fun _=>f) hmw hu,← hd1r]
 exact (eA d1).2.1
def kn
 (K:ℕ) (ψ:bk) (α:W):W:=
 match ψ with
 | .all v θ=>
  d6 (gR (k:=0) (F:=fun _ f=>ft v θ f) (jH v θ)
   default (ax (H K) (bb α)))
 | _=>ay
lemma pD (K:ℕ) (ψ:bk):
 ab 1 (fun u=>kn K ψ (u 0)):=by
 cases ψ with
 | all v θ=>
  exact ku (bo (cq ((au J J.wk).iff
   (cL ((au J (gd (bm K) (k6 (ad 3)))).and
    ((jH v θ).reindex (Fin.cases (1:Fin 4) (fun _=>0)))))))
   fun _ _ _ u z=>by
    have hm : ∀ y,E y (gR (k:=0) (F:=fun _ f=>ft v θ f)
     (jH v θ) default (ax (H K) (bb (u 0))))↔
     ∃ f,E f (ax (H K) (bb (u 0)))∧y=ft v θ f:=
     fun y=>bd (k:=0) (F:=fun _ f=>ft v θ f)
      (jH v θ) default (ax (H K) (bb (u 0))) y
    refine ⟨fun h=>bX fun y=>⟨fun hy => ?_,fun hy => ?_⟩,fun hz y => ?_⟩
    · obtain ⟨f,hf,ey⟩:=(h y).1 hy
      have hf':E f (ax (H K) (bb (u 0))):=hf
      have ey':y=ft v θ f:=ey
      exact (hm y).2 ⟨f,hf',ey'⟩
    · obtain ⟨f,hf,ey⟩:=(hm y).1 hy;exact (h y).2 ⟨f,hf,ey⟩
    · subst hz;refine ⟨fun hy => ?_,fun hy => ?_⟩
      · obtain ⟨f,hf,ey⟩:=(hm y).1 hy;exact ⟨f,hf,ey⟩
      · obtain ⟨f,hf,ey⟩:=hy
        have hf':E f (ax (H K) (bb (u 0))):=hf
        have ey':y=ft v θ f:=ey
        exact (hm y).2 ⟨f,hf',ey'⟩)
 | _=>exact dS
def dY
 (K:ℕ):List bk→W→W
 | [],α=>am α
 | ψ :: L,α=>d7 (dY K L α) (kn K ψ α)
lemma oW (K:ℕ) (L:List bk):
 ab 1 (fun u=>dY K L (u 0)):=by
 induction L with
 | nil=>exact bM J
 | cons ψ L ih=>exact pN ih (pD K ψ)
lemma jZ {a b:W}
 (ha:bU a) (hb:bU b):
 bU (d7 a b)∧(E a (d7 a b)∨a=d7 a b)∧
  (E b (d7 a b)∨b=d7 a b):=by
 unfold d7;split_ifs with h
 · exact ⟨hb,Or.inl h,Or.inr rfl⟩
 · refine ⟨ha,Or.inr rfl,?_⟩
   rcases cg ha hb with h' | e | h'
   · exact (h h').elim
   · exact Or.inr e.symm
   · exact Or.inl h'
end
lemma oX {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] {a b c:W}
 (hc:bU c) (h1:E a b∨a=b) (h2:E b c∨b=c):E a c∨a=c:=by
 rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
 · exact Or.inl (hc.1 a b h1 h2)
 · exact Or.inl h1
 · exact Or.inl h2
 · exact Or.inr rfl
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma j0 {α β x:W}
 (hβ:bU β) (hle:E α β∨α=β) (hx:E x (bb α)):E x (bb β):=
 hle.elim (fun h=>fq hβ h hx) (fun e=>e ▸ hx)
lemma md
 (L0:List bk):
 let L:=L0.flatMap iu
 let K:=mY L
 ∃ (α seq:W),
  lz α∧E O α∧eF seq O∧
  (∀ r,E r O→bU (aC seq r)∧E (aC seq r) α∧
   E (aC seq r) (aC seq (am r)))∧
  (∀ x,E x (bb α) ↔ ∃ r,E r O∧E x (bb (aC seq r)))∧
  (∀ φ∈L0,∀ env:ℕ→W,(∀ k < K,E (env k) (bb α))→
   (c7 (bb α) env φ↔cR env φ))∧
  (∀ v θ,bk.all v θ∈L0 → ∀ r,E r O → ∀ env:ℕ→W,
   (∀ k < K,E (env k) (bb (aC seq r)))→
   (∃ d,E d (bb α) ∧ ¬ c7 (bb α) (bF env v d) θ)→
   (∃ d,E d (bb (aC seq (am r)))∧
    ¬ c7 (bb α) (bF env v d) θ)):=by
 intro L K
 have hclosed : ∀ φ∈L,∀ ψ∈iu φ,ψ∈L:=by
  have sub_trans : ∀ φ ψ,ψ∈iu φ → ∀ χ∈iu ψ,χ∈iu φ:=by
   intro φ;induction φ with
   | falsum | eq _ _ | mem _ _=>
    intro ψ hψ;simp [iu] at hψ;subst hψ;exact fun _ h=>h
   | imp a b i1 i2=>
    intro ψ hψ χ hχ;simp only [iu,List.mem_cons,List.mem_append] at hψ ⊢
    rcases hψ with rfl | h | h
    · simpa [iu] using hχ
    · exact Or.inr (Or.inl (i1 ψ h χ hχ))
    · exact Or.inr (Or.inr (i2 ψ h χ hχ))
   | all v a ih=>
    intro ψ hψ χ hχ;simp only [iu,List.mem_cons] at hψ ⊢
    rcases hψ with rfl | h
    · simpa [iu] using hχ
    · exact Or.inr (ih ψ h χ hχ)
  intro φ hφ ψ hψ
  obtain ⟨φ0,h0,h1⟩:=List.mem_flatMap.1 hφ
  exact List.mem_flatMap.2 ⟨φ0,h0,sub_trans φ0 φ h1 ψ hψ⟩
 have step_props : ∀ M:List bk,∀ α:W,bU α→
  bU (dY K M α)∧E α (dY K M α)∧
  ∀ ψ∈M,E (kn K ψ α) (dY K M α)∨
   kn K ψ α=dY K M α:=by
  intro M;induction M with
  | nil=>
   intro α hα;exact ⟨cO hα,ap.2 (Or.inr rfl),fun _ h=>by cases h⟩
  | cons ψ M ih=>
   intro α hα
   obtain ⟨ho1,hlt1,hmem1⟩:=ih α hα
   have ho2:bU (kn K ψ α):=by
    cases ψ with
    | all v θ=>
     refine kN fun β hβ => ?_
     obtain ⟨f,_,rfl⟩:=(bd (jH v θ) default _ β).1 hβ
     exact l7 v θ f
    | _=>exact iT
   obtain ⟨hom,le1,le2⟩:=jZ ho1 ho2
   refine ⟨hom,le1.elim (fun h=>hom.1 _ _ hlt1 h)
    (fun e=>by change E α (d7 _ _);rwa [← e]),
    fun χ hχ => ?_⟩
   rcases List.mem_cons.1 hχ with rfl | h'
   · exact le2
   · exact oX hom (hmem1 χ h') le1
 have hdS:ab 2 (fun u=>dY K L (u 0)):=
  bo ((oW K L).reindex (Fin.cases (0:Fin 3) (fun _=>1)))
   fun _ _ _ _ _=>Iff.rfl
 have hdRec:ab 1 (fun u=>d9 (k:=0) (B:=fun _=>am O) (bM aS)
  (S:=fun _ _ β=>dY K L β) hdS default (u 0)):=
  jF (k:=0) (B:=fun _=>am O) (bM aS)
   (S:=fun _ _ β=>dY K L β) hdS
 let aF:W→W:=d9 (k:=0) (B:=fun _=>am O) (bM aS)
  (S:=fun _ _ β=>dY K L β) hdS default
 have haF_ord : ∀ r,E r O→bU (aF r):=
  bE (k:=0) (P:=fun _ r=>bU (d9 (k:=0) (B:=fun _=>am O)
   (bM aS) (S:=fun _ _ β=>dY K L β) hdS default r))
   (kd hdRec) (default:Fin 0→W)
   (by rw [eG (bM aS) hdS];exact cO de)
   (fun r hro ih=>by
    rw [dz (bM aS) hdS _ hro]
    exact (step_props L (aF r) ih).1)
 have haF_step : ∀ r,E r O→E (aF r) (aF (am r)):=fun r hr=>by
  show E (aF r) (d9 (bM aS) hdS default (am r))
  rw [dz (bM aS) hdS _ hr]
  exact (step_props L (aF r) (haF_ord r hr)).2.1
 let seq:=gK (k:=0) (F:=fun _ r=>d9 (k:=0) (B:=fun _=>am O)
  (bM aS) (S:=fun _ _ β=>dY K L β) hdS elim0 r)
  hdRec (elim0:Fin 0→W) O
 have hseq:eF seq O:=dy hdRec default O
 have seq_eq : ∀ r,E r O→aC seq r=aF r:=fun r hr=>bw hdRec default hr
 let α:=d6 (iM seq)
 have mem_rng : ∀ β,E β (iM seq) ↔ ∃ r,E r O∧β=aF r:=fun β=>
  (k9 hseq).trans ⟨fun ⟨r,hp⟩=>by
   have hr:=(hseq.2 r).2 ⟨β,hp⟩
   exact ⟨r,hr,(fx hseq.1 hp).symm.trans (seq_eq r hr)⟩,
   fun ⟨r,hr,e⟩=>⟨r,(e.trans (seq_eq r hr).symm) ▸ db hseq hr⟩⟩
 have hαo:bU α:=kN fun β hβ=>by
  obtain ⟨r,hr,rfl⟩:=(mem_rng β).1 hβ;exact haF_ord r hr
 have aF_lt_α : ∀ r,E r O→E (aF r) α:=fun r hr=>
  bG.2 ⟨aF (am r),(mem_rng _).2 ⟨am r,ae hr,rfl⟩,haF_step r hr⟩
 have hωα:E O α:=bG.2 ⟨aF ay,(mem_rng _).2 ⟨ay,bt,rfl⟩,
  by change E O (d9 _ _ _ ay);rw [eG];exact ap.2 (Or.inr rfl)⟩
 have hlim:lz α:=⟨hαo,hαo.1 ay O bt hωα,fun β hβ=>by
  obtain ⟨γ,hγ,hβγ⟩:=bG.1 hβ
  obtain ⟨r,hr,rfl⟩:=(mem_rng γ).1 hγ
  exact (cN (d8 (haF_ord r hr) hβγ) (haF_ord r hr) hβγ).elim
   (fun h=>hαo.1 _ _ h (aF_lt_α r hr)) (fun e=>e ▸ aF_lt_α r hr)⟩
 have hvα : ∀ x,E x (bb α) ↔ ∃ r,E r O∧E x (bb (aF r)):=fun x=>
  ⟨fun hx=>by
   obtain ⟨β,hβ,hxβ⟩:=(fm hαo).1 hx
   obtain ⟨γ,hγ,hβγ⟩:=bG.1 hβ
   obtain ⟨r,hr,rfl⟩:=(mem_rng γ).1 hγ
   exact ⟨r,hr,(fm (haF_ord r hr)).2 ⟨β,hβγ,hxβ⟩⟩,
   fun ⟨r,hr,hx⟩=>fq hαo (aF_lt_α r hr) hx⟩
 have env_stage : ∀ (env:ℕ→W),(∀ k < K,E (env k) (bb α))→
  ∃ r,E r O ∧ ∀ k < K,E (env k) (bb (aF r)):=by
  have aux : ∀ m:ℕ,m≤K → ∀ env:ℕ→W,(∀ k < m,E (env k) (bb α))→
   ∃ r,E r O ∧ ∀ k < m,E (env k) (bb (aF r)):=by
   intro m;induction m with
   | zero=>exact fun _ _ _=>⟨ay,bt,fun _ h=>by omega⟩
   | succ m ih=>
    intro hm env henv
    obtain ⟨r1,hr1,h1⟩:=ih (by omega) env fun k hk=>henv k (by omega)
    obtain ⟨r2,hr2,h2⟩:=(hvα (env m)).1 (henv m (by omega))
    let r:=d7 r1 r2
    have hro:=dQ hr1 hr2
    have mono_aF : ∀ a b,E a O→E b O→(E a b∨a=b)→
     E (aF a) (aF b)∨aF a=aF b:=fun a b _ hb hle=>
     hle.elim (fun hlt=>Or.inl <|
      bE (k:=1) (P:=fun p x=>E (p 0) x→
       E (d9 (k:=0) (B:=fun _=>am O) (bM aS)
        (S:=fun _ _ β=>dY K L β) hdS elim0 (p 0))
        (d9 (k:=0) (B:=fun _=>am O) (bM aS)
         (S:=fun _ _ β=>dY K L β) hdS elim0 x))
       ((au (ad 0).wk J).imp (au
        (bo (hdRec.reindex (Fin.cases (0:Fin 3) (fun _=>2)))
         fun _ _ _ _ _=>Iff.rfl)
        (bo (hdRec.reindex (Fin.cases (0:Fin 3) (fun _=>1)))
         fun _ _ _ _ _=>Iff.rfl)))
       (fun _=>a) (fun h=>(aJ _ h).elim)
       (fun s hso ihs hs=>(ap.1 (hs:E a (am s))).elim
        (fun h'=>(haF_ord (am s) (ae hso)).1 _ _
         (ihs h') (haF_step s hso))
        (fun e=>e ▸ haF_step s hso)) b hb hlt)
      (fun e=>Or.inr (e ▸ rfl))
    obtain ⟨_,le1,le2⟩:=jZ (aw hr1) (aw hr2)
    refine ⟨r,hro,fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · exact j0 (haF_ord r hro) (mono_aF r1 r hr1 hro le1) (h1 k hlt)
    · exact j0 (haF_ord r hro) (mono_aF r2 r hr2 hro le2) h2
  exact aux K (Nat.le_refl K)
 have wit_step : ∀ v θ,bk.all v θ∈L → ∀ r,E r O → ∀ env:ℕ→W,
  (∀ k < K,E (env k) (bb (aF r)))→
  (∃ d,¬ cR (bF env v d) θ)→
  ∃ d,E d (bb (aF (am r))) ∧ ¬ cR (bF env v d) θ:=by
  intro v θ hmem r hr env henv hex
  have hKθ:cS θ≤K:=
   Nat.le_trans (Nat.le_max_right (v+1) _) (nn hmem)
  let flist:=(List.range K).map fun k=>aP (H k) (env k)
  let f:=ci flist
  have hff:E f (ax (H K) (bb (aF r))):=bD.2
   ⟨⟨⟨fun p hp=>by
    obtain ⟨k,_,rfl⟩:=List.mem_map.1 (bq.1 hp);exact ⟨_,_,rfl⟩,
    fun a b1 b2 h1 h2=>by
     obtain ⟨k1,_,e1⟩:=List.mem_map.1 (bq.1 h1)
     obtain ⟨k2,_,e2⟩:=List.mem_map.1 (bq.1 h2)
     rcases aD e1 with ⟨r1,rfl⟩;rcases aD e2 with ⟨r2,rfl⟩
     rw [aK (r1.trans r2.symm)]⟩,
    fun a=>⟨fun ha=>by
     obtain ⟨k,hk,rfl⟩:=bl.1 ha
     exact ⟨env k,bq.2 (List.mem_map.2 ⟨k,List.mem_range.2 hk,rfl⟩)⟩,
     fun ⟨b,hp⟩=>by
      obtain ⟨k,hk,e⟩:=List.mem_map.1 (bq.1 hp)
      rw [← (aD e).1];exact cB (List.mem_range.1 hk)⟩⟩,
    fun a b hp=>by
     obtain ⟨k,hk,e⟩:=List.mem_map.1 (bq.1 hp)
     rw [← (aD e).2];exact henv k (List.mem_range.1 hk)⟩
  have fapp : ∀ k < K,aC f (H k)=env k:=fun k hk=>
   fx (bD.1 hff).1.1
    (bq.2 (List.mem_map.2 ⟨k,List.mem_range.2 hk,rfl⟩))
  have eq_cls : ∀ d,cR (bF (fun k=>aC f (H k)) v d) θ↔
   cR (bF env v d) θ:=fun d=>
   jl θ fun k hk=>by
    unfold bF;split_ifs;exacts [rfl,fapp k (Nat.lt_of_lt_of_le hk hKθ)]
  obtain ⟨d,hd,hnd⟩:=nW v θ f
   (let ⟨d0,h0⟩:=hex;⟨d0,fun hs=>h0 ((eq_cls d0).1 hs)⟩)
  have hle_sup : ∀ β,E β (ft v θ f)→E β (kn K (.all v θ) (aF r)):=
   fun β hβ=>bG.2 ⟨ft v θ f,
    (bd (jH v θ) default _ _).2 ⟨f,hff,rfl⟩,hβ⟩
  have hsup_le:=(step_props L (aF r) (haF_ord r hr)).2.2 (.all v θ) hmem
  have hsr_eq:aF (am r)=dY K L (aF r):=dz _ _ _ hr
  have hsr_o:=haF_ord (am r) (ae hr)
  obtain ⟨β,hβ,hdβ⟩:=(fm (l7 v θ f)).1 hd
  have hβ_sr:E β (aF (am r)):=by
   exact hsup_le.elim (fun h=>hsr_o.1 _ _ (hle_sup β hβ) (hsr_eq ▸ h))
    (fun e=>by have:=hle_sup β hβ;rwa [e,← hsr_eq] at this)
  exact ⟨d,(fm hsr_o).2 ⟨β,hβ_sr,hdβ⟩,fun hs=>hnd ((eq_cls d).2 hs)⟩
 have tv : ∀ φ∈L,∀ env:ℕ→W,(∀ k < K,E (env k) (bb α))→
  (c7 (bb α) env φ↔cR env φ):=by
  intro φ;induction φ with
  | falsum | eq _ _ | mem _ _=>intros;exact Iff.rfl
  | imp a b i1 i2=>
   intro hφ env henv
   have ha:a∈L:=hclosed _ hφ a (List.mem_cons_of_mem _ (List.mem_append_left _ (gD a)))
   have hb:b∈L:=hclosed _ hφ b (List.mem_cons_of_mem _ (List.mem_append_right _ (gD b)))
   exact imp_congr (i1 ha env henv) (i2 hb env henv)
  | all v θ ih=>
   intro hφ env henv
   have hθ:θ∈L:=hclosed _ hφ θ (List.mem_cons_of_mem _ (gD θ))
   have upd_in : ∀ d,E d (bb α) → ∀ k < K,E (bF env v d k) (bb α):=
    fun d hd k hk=>by unfold bF;split_ifs;exacts [hd,henv k hk]
   refine ⟨fun h=>Classical.not_not.1 fun hn => ?_,
    fun h d hd=>(ih hθ _ (upd_in d hd)).2 (h d)⟩
   have hex : ∃ d,¬ cR (bF env v d) θ:=
    Classical.not_not.1 fun h'=>hn fun d=>Classical.not_not.1 fun hd=>h' ⟨d,hd⟩
   obtain ⟨r,hr,hrenv⟩:=env_stage env henv
   obtain ⟨d,hdsr,hnd⟩:=wit_step v θ hφ r hr env hrenv hex
   have hdα:E d (bb α):=(hvα d).2 ⟨am r,ae hr,hdsr⟩
   exact hnd ((ih hθ _ (upd_in d hdα)).1 (h d hdα))
 refine ⟨α,seq,hlim,hωα,hseq,
  fun r hr=>⟨by rw [seq_eq r hr];exact haF_ord r hr,
   by rw [seq_eq r hr];exact aF_lt_α r hr,
   by rw [seq_eq r hr,seq_eq _ (ae hr)];exact haF_step r hr⟩,
  fun x=>(hvα x).trans (exists_congr fun r=>and_congr_right fun hr=>by rw [seq_eq r hr]),
  fun φ hφ=>tv φ (List.mem_flatMap.2 ⟨φ,hφ,gD φ⟩),
  fun v θ hmem r hr env henv ⟨d0,hd0,hnd0⟩ => ?_⟩
 have hmemL:bk.all v θ∈L:=List.mem_flatMap.2 ⟨_,hmem,gD _⟩
 have hθL:θ∈L:=hclosed _ hmemL θ (List.mem_cons_of_mem _ (gD θ))
 rw [seq_eq r hr] at henv;rw [seq_eq _ (ae hr)]
 have upd_in : ∀ d,E d (bb α) → ∀ k < K,E (bF env v d k) (bb α):=
  fun d hd k hk=>by
   unfold bF;split_ifs
   exacts [hd,(hvα (env k)).2 ⟨r,hr,henv k hk⟩]
 obtain ⟨d,hdsr,hnd⟩:=wit_step v θ hmemL r hr env henv
  ⟨d0,fun hs=>hnd0 ((tv θ hθL _ (upd_in d0 hd0)).2 hs)⟩
 exact ⟨d,hdsr,fun hs=>
  hnd ((tv θ hθL _ (upd_in d ((hvα d).2 ⟨am r,ae hr,hdsr⟩))).1 hs)⟩
def eW {p q:ℕ}:setLang.Term (Fin p ⊕ Fin q)→ℕ
 | Term.var (Sum.inl a)=>2 * a.1
 | Term.var (Sum.inr b)=>2 * (p+b.1)
 | Term.func f _=>nomatch f
def bC {p:ℕ} : ∀ {q:ℕ},setLang.BoundedFormula (Fin p) q→bk
 | _,.falsum => .falsum
 | _,.equal t₁ t₂ => .eq (eW t₁) (eW t₂)
 | _,.rel SetRel.mem ts => .mem (eW (ts 0)) (eW (ts 1))
 | _,.imp φ₁ φ₂ => .imp (bC φ₁) (bC φ₂)
 | q,.all φ => .all (2 * (p+q)) (bC φ)
def fw (σ:setLang.Sentence):bk:=
 bC (p:=0) (σ.relabel Empty.elim)
def eX {n:ℕ} (φ:setLang.Formula (Fin (n+2))):ℕ:=
 it (bC φ)
lemma iv {p q:ℕ}
 (φ:setLang.BoundedFormula (Fin p) q):
 ∀ w:W,ce w (be (bC φ))→dj w:=by
 induction φ with
 | falsum | equal _ _=>intro _ h;exact (bf ⟨by omega,by omega⟩ h).elim
 | rel R _=>cases R;intro _ h;exact (bf ⟨by omega,by omega⟩ h).elim
 | imp a b i1 i2=>
  intro w h
  exact ((dC (aU (bC a)) (aU (bC b))).1 h).elim
   (i1 w) (i2 w)
 | @all k a ih=>
  intro w h
  rcases (dn (ac _) (aU (bC a))).1 h with rfl | h'
  · exact ak (p+k)
  · exact ih w h'
lemma lc {p q:ℕ}
 (φ:setLang.BoundedFormula (Fin p) q) (u:W):
 aW u (be (bC φ))↔
  (∃ a∈φ.freeVarFinset,u=H (2 * a.1))∨
   ∃ b:Fin q,aW (H (2 * (p+b.1)):W) (be (bC φ))∧
    u=H (2 * (p+b.1)):=by
 induction φ with
 | falsum=>
  refine ⟨fun h=>(d3 u h).elim,fun h=>h.elim (fun ⟨_,ha,_⟩ => ?_)
   (fun ⟨b,hb,_⟩=>(d3 (H (2 * (p+b.1)):W) hb).elim)⟩
  simp [BoundedFormula.freeVarFinset] at ha
 | equal t₁ t₂=>
  have fi : ∀ w:W,aW w (hH (H (eW t₁))
   (H (eW t₂)))↔
   w=H (eW t₁)∨w=H (eW t₂):=
   fun _=>dB (ac _) (ac _)
  dsimp only [bC,be]
  rw [fi u];simp only [fi,BoundedFormula.freeVarFinset,Finset.mem_union]
  constructor
  · rintro (rfl | rfl)
    · rcases t₁ with (a | b) | f
      · exact Or.inl ⟨a,Or.inl (by simp [Term.varFinsetLeft]),rfl⟩
      · exact Or.inr ⟨b,Or.inl rfl,rfl⟩
      · exact nomatch f
    · rcases t₂ with (a | b) | f
      · exact Or.inl ⟨a,Or.inr (by simp [Term.varFinsetLeft]),rfl⟩
      · exact Or.inr ⟨b,Or.inr rfl,rfl⟩
      · exact nomatch f
  · rintro (⟨a,ha | ha,rfl⟩ | ⟨_,hb,rfl⟩)
    · rcases t₁ with (a1 | _) | f <;> simp [Term.varFinsetLeft] at ha
      · exact Or.inl (by rw [ha];rfl)
      · exact nomatch f
    · rcases t₂ with (a2 | _) | f <;> simp [Term.varFinsetLeft] at ha
      · exact Or.inr (by rw [ha];rfl)
      · exact nomatch f
    · exact hb
 | rel R ts=>
  cases R
  have h0:=ts 0;have h1:=ts 1
  simp only [bC,be,cp (W:=W) (ac _) (ac _),
   BoundedFormula.freeVarFinset,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro (rfl | rfl)
    · cases e:ts 0 with
      | var s=>cases s with
       | inl a=>exact Or.inl ⟨a,⟨0,by simp [e,Term.varFinsetLeft]⟩,rfl⟩
       | inr b=>exact Or.inr ⟨b,Or.inl rfl,rfl⟩
      | func f _=>exact nomatch f
    · cases e:ts 1 with
      | var s=>cases s with
       | inl a=>exact Or.inl ⟨a,⟨1,by simp [e,Term.varFinsetLeft]⟩,rfl⟩
       | inr b=>exact Or.inr ⟨b,Or.inr rfl,rfl⟩
      | func f _=>exact nomatch f
  · rintro (⟨a,⟨i,hi⟩,rfl⟩ | ⟨b,hb,rfl⟩)
    · match i with
      | ⟨0,_⟩=>
       cases e:ts 0 with
       | var s=>cases s <;> simp [e,Term.varFinsetLeft,eW] at hi ⊢;subst hi;simp
       | func f _=>exact nomatch f
      | ⟨1,_⟩=>
       cases e:ts 1 with
       | var s=>cases s <;> simp [e,Term.varFinsetLeft,eW] at hi ⊢;subst hi;simp
       | func f _=>exact nomatch f
    · exact hb
 | imp a b i1 i2=>
  simp only [bC,be,
   bW (aU (bC a)) (aU (bC b)),
   BoundedFormula.freeVarFinset,Finset.mem_union]
  constructor
  · rintro (h | h)
    · rcases (i1).1 h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
      · exact Or.inl ⟨x,Or.inl hx,rfl⟩
      · exact Or.inr ⟨y,Or.inl hy,rfl⟩
    · rcases (i2).1 h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
      · exact Or.inl ⟨x,Or.inr hx,rfl⟩
      · exact Or.inr ⟨y,Or.inr hy,rfl⟩
  · rintro (⟨x,hx | hx,rfl⟩ | ⟨y,hy | hy,rfl⟩)
    · exact Or.inl (i1.2 (Or.inl ⟨x,hx,rfl⟩))
    · exact Or.inr (i2.2 (Or.inl ⟨x,hx,rfl⟩))
    · exact Or.inl hy
    · exact Or.inr hy
 | @all k a ih=>
  simp only [bC,be,
   cl (W:=W) (ac _) (aU (bC a)),
   BoundedFormula.freeVarFinset]
  constructor
  · rintro ⟨hne,h⟩
    rcases ih.1 h with ⟨x,hx,rfl⟩ | ⟨⟨j,hj⟩,hy,rfl⟩
    · exact Or.inl ⟨x,hx,rfl⟩
    · have hjk:j < k:=by
       by_contra hge;have:j=k:=by omega
       subst this;exact hne rfl
      exact Or.inr ⟨⟨j,hjk⟩,⟨fun e=>by have:=aK e;omega,hy⟩,rfl⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨b,hb,rfl⟩)
    · exact ⟨fun e=>by have:=aK e;omega,ih.2 (Or.inl ⟨x,hx,rfl⟩)⟩
    · exact hb
lemma lr {p:ℕ}
 (φ:setLang.Formula (Fin p)) (u:W):
 aW u (be (bC φ)) ↔ ∃ a∈φ.freeVarFinset,u=H (2 * a.1):=by
 simpa using lc (q:=0) φ u
lemma i4 (σ:setLang.Sentence):
 gA (be (fw σ):W):=
 ⟨aU _,fun u hu=>by
  obtain ⟨a,_,_⟩:=(lr (σ.relabel Empty.elim) u).1 hu;exact elim0 a,
  iv _⟩
def d5 (n φ:W):Prop:=
 E φ gv∧(∀ w,ce w φ→dj w)∧
  ∀ u,aW u φ ↔ ∃ r,E r (am (am n))∧u=bh r
lemma ld {k:ℕ} {N A:cZ k} (hN:ab k N) (hA:ab k A):
 aR k (fun u=>d5 (N u) (A u)):=
 (au hA pO).and <| (cq ((iK J hA.wk).imp (nd J))).and <|
  cq ((e8 J hA.wk).iff
   (cL ((au J (bM (bM hN.wk.wk))).and (cW J.wk (dK J)))))
lemma b8 (r:ℕ):
 bh (H r:W)=H (2 * r):=by
 change dE (H r) (H r)=H (2 * r)
 rw [ke];congr 1;omega
lemma f8 {n:ℕ}
 (φ:setLang.Formula (Fin (n+2))) (hfv:φ.freeVarFinset=Finset.univ):
 d5 (H n:W) (be (bC φ)):=
 ⟨fP _,iv φ,fun u=>(lr φ u).trans <| by
  rw [hfv]
  refine ⟨fun ⟨a,_,e⟩=>⟨H a.1,cB a.2,e.trans (b8 a.1).symm⟩,
   fun ⟨r,hr,e⟩ => ?_⟩
  change E r (H (n+2)) at hr;obtain ⟨j,hj,rfl⟩:=bl.1 hr
  exact ⟨⟨j,hj⟩,Finset.mem_univ _,e.trans (b8 j)⟩⟩
def dN (n xv:W):W:=
 gK (k:=1) (F:=fun p r=>if r=ay then p 0 else bh (am r))
  (kb (cW J dS) (ad 0).wk (dK (bM J))) (fun _=>xv) (am n)
lemma mZ {k:ℕ} {N X:cZ k} (hN:ab k N) (hX:ab k X):
 ab k (fun u=>dN (N u) (X u)):=
 bo (cq ((au J J.wk).iff (cL ((au J (bM hN.wk.wk.wk)).and
  (cW J.wk (b5 J
   (kb (cW J dS) hX.wk.wk.wk (dK (bM J)))))))))
  fun _ _ _ u _=>
   let hm:=fun p=>gr (k:=1)
    (F:=fun q r=>if r=ay then q 0 else bh (am r))
    (kb (cW J dS) (ad 0).wk (dK (bM J)))
    (fun _=>X u) (am (N u)) p
   ⟨fun h=>bX fun p=>
    ⟨fun hp=>(hm p).2 ((h p).1 hp),fun hp=>(h p).2 ((hm p).1 hp)⟩,
    fun hy p=>by rw [hy];exact hm p⟩
lemma eM {n xv:W}
 (hn:E n O) (hx:E xv O):bs (dN n xv) (am n) O:=
 cC _ (fun _=>xv) (am n) O fun r hr=>by
  split_ifs
  · exact hx
  · exact bR (ae (de.1 r _ hr (ae hn)))
lemma lf {n xv r:W}
 (hr:E r (am n)):
 aC (dN n xv) r=if r=ay then xv else bh (am r):=
 bw _ (fun _=>xv) hr
lemma jE (n xk:ℕ):
 bQ (dN (H n:W) (H xk)):=by
 let l:=(List.range (n+1)).map fun j=>
  aP (H j:W) (H (if j=0 then xk else 2 * (j+1)))
 have heq:dN (H n:W) (H xk)=ci l:=bX fun p=>by
  rw [dN,gr,bq,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    change E r (H (n+1)) at hr;obtain ⟨j,hj,rfl⟩:=bl.1 hr
    refine ⟨j,List.mem_range.2 hj,?_⟩
    cases j with
    | zero=>simp [H]
    | succ j=>
     have hne:(H (j+1):W)≠ay:=eH (H j)
     have hss:am (H (j+1):W)=H (j+2):=rfl
     rw [if_neg hne,hss,b8];simp
  · rintro ⟨j,hj,rfl⟩
    refine ⟨H j,cB (List.mem_range.1 hj),?_⟩
    cases j with
    | zero=>simp [H]
    | succ j=>
     have hne:(H (j+1):W)≠ay:=eH (H j)
     have hss:am (H (j+1):W)=H (j+2):=rfl
     rw [if_neg hne,hss,b8];simp
 rw [heq];refine oV fun p hp => ?_
 obtain ⟨j,_,rfl⟩:=List.mem_map.1 hp
 exact eL (aH j) (aH _)
lemma jm:ab 3 (fun u=>bJ (bh (am (am (u 1)))) (u 0)):=
 eU (dK (bM (bM (ad 1)))) J
def aY (n θ:W):W:=
 d9 (k:=1) (B:=fun p=>p 0) (ad 0)
  (S:=fun _ r acc=>bJ (bh (am (am r))) acc) jm (fun _=>θ) n
lemma eh {k:ℕ} {N T:cZ k} (hN:ab k N) (hT:ab k T):
 ab k (fun u=>aY (N u) (T u)):=by
 have h0:ab 2 (fun p=>aY (p 0) (tail p 0)):=
  jF (k:=1) (B:=fun p=>p 0) (ad 0)
   (S:=fun _ r acc=>bJ (bh (am (am r))) acc) jm
 exact bo (cL (hN.wk.and (cL (hT.wk.wk.and
  (h0.reindex (Fin.cases (2:Fin (k+3)) (Fin.cases 1 (fun _=>0))))))))
  fun _ _ _ u y=>⟨fun ⟨nv,en,tv,et,hy⟩=>by
   have en':nv=N u:=en;have et':tv=T u:=et
   have hy':y=aY nv tv:=hy;rw [hy',en',et'],
   fun hy=>⟨N u,rfl,T u,rfl,hy⟩⟩
lemma c8 (θ:W):
 aY ay θ=θ:=eG (ad 0) jm (fun _=>θ)
lemma dI {r:W}
 (hr:E r O) (θ:W):
 aY (am r) θ=bJ (bh (am (am r))) (aY r θ):=
 dz (ad 0) jm (fun _=>θ) hr
lemma j1 {n θ:W}
 (hn:E n O) (hθ:E θ aG):E (aY n θ) aG:=
 bE (k:=1) (P:=fun p r=>E (aY r (p 0)) aG)
  (au (eh J (ad 0).wk) gc) (fun _=>θ)
  (by rwa [c8])
  (fun r hr ih=>by
   rw [dI hr]
   exact aB (bR (ae (ae hr))) ih) n hn
lemma m3 {n θ:W}
 (hn:E n O) (hθ:E θ aG) (hb : ∀ w,ce w θ→dj w)
 (hf : ∀ u,aW u θ → ∃ r,E r n∧u=bh (am (am r))):
 gA (aY n θ):=by
 have hind : ∀ k,E k O→E (aY k θ) aG∧
  (∀ w,ce w (aY k θ)→dj w)∧
  (∀ u,aW u (aY k θ) ↔ ¬ (∃ r,E r k∧u=bh (am (am r)))∧
   aW u θ):=
  bE (k:=1)
   (P:=fun p k=>E (aY k (p 0)) aG∧
    (∀ w,ce w (aY k (p 0))→dj w)∧
    (∀ u,aW u (aY k (p 0))↔
     ¬ (∃ r,E r k∧u=bh (am (am r)))∧aW u (p 0)))
   ((au (eh J (ad 0).wk) gc).and <|
    (cq ((iK J (eh J.wk (ad 0).wk.wk)).imp (nd J))).and <|
    cq ((e8 J (eh J.wk (ad 0).wk.wk)).iff
     ((cL ((au J (ad 2)).and
      (cW J.wk (dK (bM (bM J)))))).not.and
      (e8 J (ad 0).wk.wk))))
   (fun _=>θ)
   (by
    rw [c8]
    exact ⟨hθ,hb,fun u=>⟨fun h=>⟨fun ⟨_,hr,_⟩=>aJ _ hr,h⟩,And.right⟩⟩)
   (fun k hko ih=>by
    obtain ⟨hkf,hkb,hki⟩:=ih
    rw [dI hko]
    have hvo:=bR (ae (ae hko))
    refine ⟨aB hvo hkf,
     fun w hw=>((dn hvo hkf).1 hw).elim
      (fun e=>e ▸ ⟨_,ae (ae hko),rfl⟩) (hkb w),
     fun u=>(cl hvo hkf).trans ((and_congr_right fun _=>hki u).trans
      ⟨fun ⟨hne,hnr,hfu⟩=>⟨fun ⟨r,hr,eu⟩=>(ap.1 hr).elim
       (fun hlt=>hnr ⟨r,hlt,eu⟩) (fun e=>hne (e ▸ eu)),hfu⟩,
       fun ⟨hnr,hfu⟩=>⟨fun eu=>hnr ⟨k,ap.2 (Or.inr rfl),eu⟩,
        fun ⟨r,hlt,eu⟩=>hnr ⟨r,ap.2 (Or.inl hlt),eu⟩,hfu⟩⟩)⟩)
 obtain ⟨hf1,hb1,hi1⟩:=hind n hn
 exact ⟨hf1,fun u hu=>let ⟨hnr,hfu⟩:=(hi1 u).1 hu;hnr (hf u hfu),hb1⟩
lemma i5 {n θ:W}
 (hn:E n O) (hθ:E θ aG):
 E (bu θ) (bu (aY n θ))∨bu θ=bu (aY n θ):=
 bE (k:=1)
  (P:=fun p k=>E (p 0) aG→
   E (bu (p 0)) (bu (aY k (p 0)))∨bu (p 0)=bu (aY k (p 0)))
  ((au (ad 0).wk gc).imp
   ((au (gC (ad 0).wk) (gC (eh J (ad 0).wk))).or
    (cW (gC (ad 0).wk) (gC (eh J (ad 0).wk)))))
  (fun _=>θ) (fun _=>by rw [c8];exact Or.inr rfl)
  (fun k hko ih hθ'=>by
   have hkf:E (aY k θ) aG:=
    bE (k:=1) (P:=fun p s=>E (aY s (p 0)) aG)
     (au (eh J (ad 0).wk) gc) (fun _=>θ)
     (by rwa [c8])
     (fun s hso ihs=>by
      rw [dI hso]
      exact aB (bR (ae (ae hso))) ihs) k hko
   rw [dI hko]
   have hvo:=bR (ae (ae hko))
   have hstep:=jS hvo hkf
   have ho:=bP (bj (aB hvo hkf))
   exact Or.inl ((ih hθ').elim (fun h=>aO ho h hstep) (fun e=>e.symm ▸ hstep)))
  n hn hθ
lemma iP {A z0 FF n θ:W}
 (hn:E n O) (hθ:E θ aG):
 (∀ ρ,E ρ (ax O A)→dH A z0 FF ρ (aY n θ))↔
  (∀ ρ,E ρ (ax O A)→dH A z0 FF ρ θ):=by
 refine bE (k:=4)
  (P:=fun p k=>
   (∀ ρ,E ρ (ax O (p 0))→dH (p 0) (p 1) (p 2) ρ (aY k (p 3)))↔
    (∀ ρ,E ρ (ax O (p 0))→dH (p 0) (p 1) (p 2) ρ (p 3)))
  ((cq ((au J (gd aS (ad 0).wk.wk)).imp
   (oA (ad 0).wk.wk (ad 1).wk.wk (ad 2).wk.wk J
    (eh J.wk (ad 3).wk.wk)))).iff
   (cq ((au J (gd aS (ad 0).wk.wk)).imp
    (oA (ad 0).wk.wk (ad 1).wk.wk (ad 2).wk.wk J (ad 3).wk.wk))))
  ![A,z0,FF,θ] (by rw [c8])
  (fun k hko ih=>by
   have hkf:E (aY k θ) aG:=
    bE (k:=1) (P:=fun p s=>E (aY s (p 0)) aG)
     (au (eh J (ad 0).wk) gc) (fun _=>θ)
     (by rwa [c8])
     (fun s hso ihs=>by
      rw [dI hso]
      exact aB (bR (ae (ae hso))) ihs) k hko
   have hvo:=bR (ae (ae hko))
   have ih':(∀ ρ,E ρ (ax O A)→dH A z0 FF ρ (aY k θ))↔
    (∀ ρ,E ρ (ax O A)→dH A z0 FF ρ θ):=ih
   change (∀ ρ,E ρ (ax O A)→dH A z0 FF ρ (aY (am k) θ))↔
    (∀ ρ,E ρ (ax O A)→dH A z0 FF ρ θ)
   rw [dI hko,← ih']
   refine ⟨fun h ρ hρ => ?_,fun h ρ hρ=>
    (cH hρ hvo hkf).2 fun d hd=>h _ (aL hρ hd)⟩
   have hd:=bV (bD.1 hρ) hvo
   refine (gz hkf (aL hρ hd) hρ fun u hu => ?_).1
    ((cH hρ hvo hkf).1 (h ρ hρ) _ hd)
   rw [aq hu.1];split_ifs with e;exacts [e ▸ rfl,rfl]) n hn
def cI (n:W):ℕ→W
 | 0=>bh (am (am n))
 | k+1=>bh (am (am (dE n (H (k+1)))))
lemma gj (m:ℕ) {k:ℕ} {N:cZ k} (hN:ab k N):
 ab k (fun u=>cI (N u) m):=by
 cases m with
 | zero=>exact dK (bM (bM hN))
 | succ m=>exact dK (bM (bM (kC hN (bm (m+1)))))
lemma cY {n:W}
 (hn:E n O) (m:ℕ):dj (cI n m):=by
 cases m with
 | zero=>exact ⟨_,ae (ae hn),rfl⟩
 | succ m=>exact ⟨_,ae (ae (dA hn (ac _))),rfl⟩
lemma j2 {n r:W}
 (hn:E n O) (hr:E r (am (am n))) (m:ℕ):bh r≠cI n m:=by
 have dbl_lt : ∀ {a b:W},E a O→E b O→E a b→E (bh a) (bh b):=
  fun ha hb h=>aO (bR hb)
   (cE ha ha hb h) (dF ha hb hb h)
 have hro:=de.1 r _ hr (ae (ae hn))
 intro he;cases m with
 | zero=>
  exact b7 _ (he ▸ dbl_lt hro (ae (ae hn)) hr)
 | succ m=>
  have hpos:E (ay:W) (H (m+1)):=cB (Nat.succ_pos m)
  have hnlt:E n (dE n (H (m+1))):=by
   have h:=cE hn bt (ac (m+1)) hpos
   rwa [eR] at h
  have hss:E (am (am n)) (am (am (dE n (H (m+1))))):=by
   have ao:=dA hn (ac (m+1))
   have s1:E (am n) (am (dE n (H (m+1)))):=
    (cN (aw hn) (aw ao) hnlt).elim
     (fun h=>ap.2 (Or.inl h)) (fun e=>e ▸ ap.2 (Or.inr rfl))
   exact (cN (aw (ae hn))
    (aw (ae ao)) s1).elim
     (fun h=>ap.2 (Or.inl h)) (fun e=>e ▸ ap.2 (Or.inr rfl))
  have ha2:=ae (ae (dA hn (ac (m+1))))
  exact b7 _ (he ▸ dbl_lt hro ha2 (aO ha2 hr hss))
lemma iw {n:W}
 (hn:E n O) {a b:ℕ} (hab:a≠b):cI n a≠cI n b:=by
 have val : ∀ m:ℕ,cI n m=bh (am (am (dE n (H m)))):=fun m=>by
  cases m with
  | zero=>simp [cI,H,eR]
  | succ m=>rfl
 have lt_aux : ∀ {x y:ℕ},x < y→cI n x≠cI n y:=fun {x y} hxy he=>by
  rw [val x,val y] at he
  have h1:=cE hn (ac x) (ac y) (cB hxy)
  have ox:=dA hn (ac x)
  have oy:=dA hn (ac y)
  have s1:E (am (dE n (H x))) (am (dE n (H y))):=
   (cN (aw ox) (aw oy) h1).elim
    (fun h=>ap.2 (Or.inl h)) (fun e=>e ▸ ap.2 (Or.inr rfl))
  have s2:E (am (am (dE n (H x)))) (am (am (dE n (H y)))):=
   (cN (aw (ae ox))
    (aw (ae oy)) s1).elim
    (fun h=>ap.2 (Or.inl h)) (fun e=>e ▸ ap.2 (Or.inr rfl))
  have sxo:=ae (ae ox)
  have syo:=ae (ae oy)
  have dl:=aO (bR syo)
   (cE sxo sxo syo s2) (dF sxo syo syo s2)
  exact b7 _ (he ▸ dl)
 rcases Nat.lt_or_gt_of_ne hab with h | h
 · exact lt_aux h
 · exact Ne.symm (lt_aux h)
def iQ (φ:W):W:=
 bJ (H 0) (ka (H 2) φ)
def gV (n:W):W:=
 let zv:=cI n 0;let fv:=cI n 1;let sv:=cI n 2;let uv:=cI n 3
 bJ fv (bz
  (e7 (bJ sv (bz (bn sv fv) (bJ uv (bz (bn uv sv) (bn uv zv)))))
   (ka sv (bn sv fv)))
  (ka sv (e7 (bn sv fv) (bJ uv (bz (bn uv fv)
   (bz (bJ (H 0) (bz (bn (H 0) uv) (bn (H 0) sv))) (hH uv sv)))))))
def lV:W:=
 ka (H 0) (e7 (fh (H 0))
  (bJ (H 2) (bz (fh (H 2)) (hH (H 2) (H 0)))))
def lg:W:=
 bJ (H 0) (bJ (H 2) (bz (fh (H 2)) (fZ (bn (H 0) (H 2)))))
def mA:W:=
 ka (H 0) (e7
  (bJ (H 2) (bz (fh (H 2)) (bn (H 2) (H 0))))
  (bJ (H 2) (bz (bn (H 2) (H 0))
   (ka (H 4) (e7 (bn (H 4) (H 0))
    (bJ (H 6) (j9 (bn (H 6) (H 4))
     (px (bn (H 6) (H 2)) (hH (H 6) (H 2))))))))))
def lW (n i:W):W:=
 let yv:=cI n 0;let y2:=cI n 1
 aY n (bJ (H 0) (ka yv
  (e7 (dd n i (dN n (H 0)) yv)
   (bJ y2 (bz (dd n i (dN n (H 0)) y2) (hH y2 yv))))))
def mB (n φ:W):W:=
 aY n (e7
  (bz (iQ φ) (bJ (H 0) (bJ (H 2)
   (bz (dd n (bu φ) (dN n (H 0)) (H 2)) φ))))
  (bz (fZ (iQ φ)) (bJ (H 0) (bJ (H 2)
   (bz (dd n (bu φ) (dN n (H 0)) (H 2)) (fh (H 2)))))))
def nD (n φ ψ:W):W:=
 let zv:=cI n 0
 aY n (bz
  (e7 (e7 (iQ φ) (iQ ψ))
   (fZ (ka zv (e7 (gV n)
    (bJ (H 0) (bz (fZ (bJ (H 2) (j9 φ ψ))) (bn (H 0) zv)))))))
  (fZ (bJ (H 0) (ka (H 2)
   (e7 (dd n (bu φ) (dN n (H 0)) (H 2))
    (dd n (bu ψ) (dN n (H 0)) (H 2)))))))
def oO (n i:W):W:=
 let av:=cI n 0;let bv:=cI n 1
 aY n (bJ av (ka bv (bJ (H 2) (j9 (bn (H 2) bv)
  (ka (H 0) (e7 (bn (H 0) av)
   (dd n i (dN n (H 0)) (H 2))))))))
lemma n3 {k:ℕ} {A:cZ k} (hA:ab k A):ab k (fun u=>iQ (A u)):=
 eU (bm 0) (oc (bm 2) hA)
lemma qt {k:ℕ} {N:cZ k} (hN:ab k N):ab k (fun u=>gV (N u)):=
 eU (gj 1 hN) (d2
  (lC (eU (gj 2 hN) (d2 (h9 (gj 2 hN) (gj 1 hN))
   (eU (gj 3 hN) (d2 (h9 (gj 3 hN) (gj 2 hN))
    (h9 (gj 3 hN) (gj 0 hN))))))
   (oc (gj 2 hN) (h9 (gj 2 hN) (gj 1 hN))))
  (oc (gj 2 hN) (lC (h9 (gj 2 hN) (gj 1 hN))
   (eU (gj 3 hN) (d2 (h9 (gj 3 hN) (gj 1 hN))
    (d2 (eU (bm 0) (d2 (h9 (bm 0) (gj 3 hN))
     (h9 (bm 0) (gj 2 hN)))) (mW (gj 3 hN) (gj 2 hN))))))))
def ko (σ:W):Prop:=
 σ=be (fw extensionalityAx)∨
 σ=be (fw pairingAx)∨
 σ=be (fw unionAx)∨
 σ=be (fw powersetAx)∨
 σ=be (fw foundationAx)∨
 σ=lV∨σ=lg∨σ=mA∨
 (∃ n i,E n O∧E i O∧σ=lW n i)∨
 (∃ n φ,E n O∧d5 n φ∧σ=mB n φ)∨
 (∃ n φ ψ,E n O∧d5 n φ∧d5 n ψ∧σ=nD n φ ψ)∨
 (∃ n i,E n O∧E i O∧σ=oO n i)
lemma nE:aR 1 (fun u=>ko (u 0)):=
 (cW J (lK (fw extensionalityAx))).or <|
 (cW J (lK (fw pairingAx))).or <|
 (cW J (lK (fw unionAx))).or <|
 (cW J (lK (fw powersetAx))).or <|
 (cW J (lK (fw foundationAx))).or <|
 (cW J (oc (bm 0) (lC (kJ (bm 0))
  (eU (bm 2) (d2 (kJ (bm 2)) (mW (bm 2) (bm 0))))))).or <|
 (cW J (eU (bm 0) (eU (bm 2)
  (d2 (kJ (bm 2)) (lo (h9 (bm 0) (bm 2))))))).or <|
 (cW J (oc (bm 0) (lC
  (eU (bm 2) (d2 (kJ (bm 2)) (h9 (bm 2) (bm 0))))
  (eU (bm 2) (d2 (h9 (bm 2) (bm 0))
   (oc (bm 4) (lC (h9 (bm 4) (bm 0))
    (eU (bm 6) (qe (h9 (bm 6) (bm 4))
     (qJ (h9 (bm 6) (bm 2)) (mW (bm 6) (bm 2)))))))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW (ad 2) (eh (ad 1) (eU (bm 0) (oc (gj 0 (ad 1))
   (lC (jR (ad 1) J (mZ (ad 1) (bm 0)) (gj 0 (ad 1)))
    (eU (gj 1 (ad 1))
     (d2 (jR (ad 1) J (mZ (ad 1) (bm 0)) (gj 1 (ad 1)))
      (mW (gj 1 (ad 1)) (gj 0 (ad 1)))))))))))))).or <|
 (cL (cL ((au (ad 1) aS).and ((ld (ad 1) J).and
  (cW (ad 2) (eh (ad 1) (lC
   (d2 (n3 J) (eU (bm 0) (eU (bm 2)
    (d2 (jR (ad 1) (gC J) (mZ (ad 1) (bm 0)) (bm 2)) J))))
   (d2 (lo (n3 J)) (eU (bm 0) (eU (bm 2)
    (d2 (jR (ad 1) (gC J) (mZ (ad 1) (bm 0)) (bm 2))
     (kJ (bm 2))))))))))))).or <|
 (cL (cL (cL ((au (ad 2) aS).and ((ld (ad 2) (ad 1)).and
  ((ld (ad 2) J).and
   (cW (ad 3) (eh (ad 2) (d2
    (lC (lC (n3 (ad 1)) (n3 J))
     (lo (oc (gj 0 (ad 2)) (lC (qt (ad 2))
      (eU (bm 0) (d2 (lo (eU (bm 2) (qe (ad 1) J)))
       (h9 (bm 0) (gj 0 (ad 2)))))))))
    (lo (eU (bm 0) (oc (bm 2)
     (lC (jR (ad 2) (gC (ad 1)) (mZ (ad 2) (bm 0)) (bm 2))
      (jR (ad 2) (gC J) (mZ (ad 2) (bm 0)) (bm 2))))))))))))))).or <|
 cL (cL ((au (ad 1) aS).and ((au J aS).and
  (cW (ad 2) (eh (ad 1) (eU (gj 0 (ad 1))
   (oc (gj 1 (ad 1)) (eU (bm 2) (qe (h9 (bm 2) (gj 1 (ad 1)))
    (oc (bm 0) (lC (h9 (bm 0) (gj 0 (ad 1)))
     (jR (ad 1) J (mZ (ad 1) (bm 0)) (bm 2)))))))))))))
def aE
 (n:W) (extra:List W) (φ:W):Prop:=
 E φ aG∧(∀ w,ce w φ→dj w)∧
  ∀ u,aW u φ→u∈extra ∨ ∃ r,E r n∧u=bh (am (am r))
lemma pZ (n:W) (ex:List W):
 aE n ex cr:=
 ⟨bK,fun _ h=>(bf ⟨by omega,by omega⟩ h).elim,
  fun u h=>(d3 u h).elim⟩
lemma cT {n a b:W} {ex:List W}
 (ha:aE n ex a) (hb:aE n ex b):aE n ex (bz a b):=
 ⟨ar ha.1 hb.1,
  fun w h=>((dC ha.1 hb.1).1 h).elim (ha.2.1 w) (hb.2.1 w),
  fun u h=>((bW ha.1 hb.1).1 h).elim (ha.2.2 u) (hb.2.2 u)⟩
lemma jq {n a:W} {ex:List W}
 (ha:aE n ex a):aE n ex (fZ a):=cT ha (pZ n ex)
lemma pP {n a b:W} {ex:List W}
 (ha:aE n ex a) (hb:aE n ex b):aE n ex (px a b):=
 cT (jq ha) hb
lemma eD {n a b:W} {ex:List W}
 (ha:aE n ex a) (hb:aE n ex b):aE n ex (e7 a b):=
 jq (cT ha (jq hb))
lemma kp {n a b:W} {ex:List W}
 (ha:aE n ex a) (hb:aE n ex b):aE n ex (j9 a b):=
 eD (cT ha hb) (cT hb ha)
lemma ct {n v a:W} {ex:List W}
 (hv:dj v) (ha:aE n (v :: ex) a):aE n ex (bJ v a):=
 ⟨aB (cF hv) ha.1,
  fun w h=>((dn (cF hv) ha.1).1 h).elim (· ▸ hv) (ha.2.1 w),
  fun u h=>by
   obtain ⟨hne,hfu⟩:=(cl (cF hv) ha.1).1 h
   rcases ha.2.2 u hfu with h1 | h2
   · exact Or.inl ((List.mem_cons.1 h1).resolve_left hne)
   · exact Or.inr h2⟩
lemma gk {n v a:W} {ex:List W}
 (hv:dj v) (ha:aE n (v :: ex) a):aE n ex (ka v a):=
 jq (ct hv (jq ha))
lemma qI {n a:W} {e1 e2:List W}
 (h : ∀ x∈e1,x∈e2) (ha:aE n e1 a):aE n e2 a:=
 ⟨ha.1,ha.2.1,fun u hu=>(ha.2.2 u hu).imp_left (h u)⟩
lemma lL {n a b:W} {ex:List W}
 (ha:E a O) (hb:E b O) (ma:a∈ex) (mb:b∈ex):
 aE n ex (hH a b):=
 ⟨bS ha hb,fun _ h=>(bf (by omega) h).elim,
  fun _ h=>Or.inl (((dB ha hb).1 h).elim (· ▸ ma) (· ▸ mb))⟩
lemma cJ {n a b:W} {ex:List W}
 (ha:E a O) (hb:E b O) (ma:a∈ex) (mb:b∈ex):
 aE n ex (bn a b):=
 ⟨ai ha hb,fun _ h=>(bf (by omega) h).elim,
  fun _ h=>Or.inl (((cp ha hb).1 h).elim (· ▸ ma) (· ▸ mb))⟩
lemma jA {n a:W} {ex:List W}
 (ha:E a O) (ma:a∈ex):aE n ex (fh a):=
 ⟨cc ha,fun _ h=>(bf (by omega) h).elim,
  fun _ h=>Or.inl (((fA ha).1 h) ▸ ma)⟩
lemma eT {n i xv yv:W} {ex:List W}
 (hn:E n O) (hi:E i O) (hx:E xv O) (hy:E yv O)
 (mx:xv∈ex) (my:yv∈ex):
 aE n ex (dd n i (dN n xv) yv):=
 ⟨bB hn hi (eM hn hx) hy,fun _ h=>(bf (by omega) h).elim,
  fun u h=>by
   rcases (df hn hi (eM hn hx) hy).1 h with rfl | ⟨r,hr,rfl⟩
   · exact Or.inl my
   · rw [lf hr]
     rcases lm (de.1 r _ hr (ae hn)) with rfl | ⟨s,hs,rfl⟩
     · rw [if_pos rfl];exact Or.inl mx
     · rw [if_neg (eH s)]
       have hsn:E s n:=by
        rcases cg (aw hs) (aw hn) with h' | rfl | h'
        · exact h'
        · exact (b7 _ hr).elim
        · have h1:E (am n) (am s):=
           ap.2 (cN (aw hn) (aw hs) h')
          exact (ij hr h1).elim
       exact Or.inr ⟨s,hsn,rfl⟩⟩
lemma eN {n φ:W} {ex:List W}
 (hn:E n O) (hφ:d5 n φ) (m0:(H 0:W)∈ex)
 (m2:(H 2:W)∈ex):aE n ex φ:=
 ⟨ck hφ.1,hφ.2.1,fun u hu=>by
  obtain ⟨r,hr,rfl⟩:=(hφ.2.2 u).1 hu
  have hro:=de.1 r _ hr (ae (ae hn))
  rcases lm hro with rfl | ⟨r1,hr1,rfl⟩
  · exact Or.inl ((b8 (W:=W) 0).symm ▸ m0)
  · rcases lm hr1 with rfl | ⟨s,hs,rfl⟩
    · exact Or.inl ((b8 (W:=W) 1).symm ▸ m2)
    · have s_inj : ∀ {x y:W},bU x→bU y→E (am x) (am y)→E x y:=
       fun {x y} _ hb h=>(ap.1 h).elim
        (fun h'=>hb.1 _ _ (ap.2 (Or.inr rfl)) h')
        (fun e=>by have hx:E x (am x):=ap.2 (Or.inr rfl);rwa [e] at hx)
      exact Or.inr ⟨s,s_inj (aw hs) (aw hn)
       (s_inj (aw (ae hs))
        (aw (ae hn)) hr),rfl⟩⟩
lemma j3 {σ:W}
 (h:ko σ):gA σ:=by
 have fin0 : ∀ {a:W},aE (ay:W) [] a→gA a:=fun ha=>
  ⟨ha.1,fun u hu=>by
   cases ha.2.2 u hu with
   | inl h1=>cases h1
   | inr h2=>exact aJ _ h2.choose_spec.1,ha.2.1⟩
 have finN : ∀ {n a:W},E n O→aE n [] a→gA (aY n a):=
  fun hn ha=>m3 hn ha.1 ha.2.1 fun u hu=>
   (ha.2.2 u hu).resolve_left List.not_mem_nil
 have ev : ∀ k:ℕ,dj (H (2 * k):W):=ak
 have om : ∀ k:ℕ,E (H k:W) O:=ac
 have spTot : ∀ {n φ:W} {ex:List W},E n O→d5 n φ→
  aE n ex (iQ φ):=fun hn hφ=>
  ct (ev 0) (gk (ev 1) (eN hn hφ (by simp) (by simp)))
 rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
  ⟨n,i,hn,hi,rfl⟩ | ⟨n,φ,hn,hφ,rfl⟩ | ⟨n,φ,ψ,hn,hφ,hψ,rfl⟩ |
  ⟨n,i,hn,hi,rfl⟩
 · exact i4 _
 · exact i4 _
 · exact i4 _
 · exact i4 _
 · exact i4 _
 · exact fin0 (gk (ev 0) (eD (jA (om 0) (by simp))
    (ct (ev 1) (cT (jA (om 2) (by simp)) (lL (om 2) (om 0) (by simp) (by simp))))))
 · exact fin0 (ct (ev 0) (ct (ev 1) (cT (jA (om 2) (by simp))
    (jq (cJ (om 0) (om 2) (by simp) (by simp))))))
 · exact fin0 (gk (ev 0) (eD
    (ct (ev 1) (cT (jA (om 2) (by simp)) (cJ (om 2) (om 0) (by simp) (by simp))))
    (ct (ev 1) (cT (cJ (om 2) (om 0) (by simp) (by simp))
     (gk (ev 2) (eD (cJ (om 4) (om 0) (by simp) (by simp))
      (ct (ev 3) (kp (cJ (om 6) (om 4) (by simp) (by simp))
       (pP (cJ (om 6) (om 2) (by simp) (by simp))
        (lL (om 6) (om 2) (by simp) (by simp)))))))))))
 · have po:=fun m=>cF (cY hn m)
   exact finN hn (ct (ev 0) (gk (cY hn 0) (eD
    (eT hn hi (om 0) (po 0) (by simp) (by simp))
    (ct (cY hn 1) (cT (eT hn hi (om 0) (po 1) (by simp) (by simp))
     (lL (po 1) (po 0) (by simp) (by simp)))))))
 · have hio:=bP (bj (ck hφ.1))
   exact finN hn (eD
    (cT (spTot hn hφ) (ct (ev 0) (ct (ev 1) (cT
     (eT hn hio (om 0) (om 2) (by simp) (by simp))
     (eN hn hφ (by simp) (by simp))))))
    (cT (jq (spTot hn hφ)) (ct (ev 0) (ct (ev 1) (cT
     (eT hn hio (om 0) (om 2) (by simp) (by simp)) (jA (om 2) (by simp)))))))
 · have hi1:=bP (bj (ck hφ.1))
   have hi2:=bP (bj (ck hψ.1))
   have pe:=cY hn;have po:=fun m=>cF (pe m)
   have hfin:aE n [cI n 0] (gV n):=
    ct (pe 1) (cT
     (eD (ct (pe 2) (cT (cJ (po 2) (po 1) (by simp) (by simp))
      (ct (pe 3) (cT (cJ (po 3) (po 2) (by simp) (by simp))
       (cJ (po 3) (po 0) (by simp) (by simp))))))
      (gk (pe 2) (cJ (po 2) (po 1) (by simp) (by simp))))
     (gk (pe 2) (eD (cJ (po 2) (po 1) (by simp) (by simp))
      (ct (pe 3) (cT (cJ (po 3) (po 1) (by simp) (by simp))
       (cT (ct (ev 0) (cT (cJ (om 0) (po 3) (by simp) (by simp))
        (cJ (om 0) (po 2) (by simp) (by simp))))
        (lL (po 3) (po 2) (by simp) (by simp))))))))
   exact finN hn (cT
    (eD (eD (spTot hn hφ) (spTot hn hψ))
     (jq (gk (pe 0) (eD hfin (ct (ev 0) (cT
      (jq (ct (ev 1) (kp (eN hn hφ (by simp) (by simp))
       (eN hn hψ (by simp) (by simp)))))
      (cJ (om 0) (po 0) (by simp) (by simp))))))))
    (jq (ct (ev 0) (gk (ev 1) (eD
     (eT hn hi1 (om 0) (om 2) (by simp) (by simp))
     (eT hn hi2 (om 0) (om 2) (by simp) (by simp)))))))
 · have pe:=cY hn;have po:=fun m=>cF (pe m)
   exact finN hn (ct (pe 0) (gk (pe 1) (ct (ev 1) (kp
    (cJ (om 2) (po 1) (by simp) (by simp))
    (gk (ev 0) (eD (cJ (om 0) (po 0) (by simp) (by simp))
     (eT hn hi (om 0) (om 2) (by simp) (by simp))))))))
def l8:W:=
 eV (k:=0) (P:=fun _ σ=>ko σ) nE default aG
lemma qy {k:ℕ}:ab k (fun _=>l8):=
 bo ((pR (k:=0) gc (P:=fun _ σ=>ko σ) nE).reindex (fun _=>0))
  fun _ _ _ _ _=>Iff.rfl
lemma k0 {σ:W}:
 E σ l8↔ko σ:=
 (af nE default aG σ).trans
  ⟨And.right,fun h=>⟨(j3 h).1,h⟩⟩
def ls (k:W):W:=
 eV (k:=1) (P:=fun p σ=>E (bu σ) (p 0)) (au (gC J) (ad 0).wk)
  (fun _=>k) l8
lemma qu {k:ℕ} {K:cZ k} (hK:ab k K):
 ab k (fun u=>ls (K u)):=
 bo (cq ((au J J.wk).iff
  ((au J qy).and (au (gC J) hK.wk.wk))))
  fun _ _ _ u _=>
   let hm:=fun s=>af (k:=1) (P:=fun p σ=>E (bu σ) (p 0))
    (au (gC J) (ad 0).wk) (fun _=>K u) l8 s
   ⟨fun h=>bX fun s=>⟨fun hs=>(hm s).2 ((h s).1 hs),fun hs=>(h s).2 ((hm s).1 hs)⟩,
    fun hy s=>by rw [hy];exact hm s⟩
lemma nQ {k σ:W}:
 E σ (ls k)↔ko σ∧E (bu σ) k:=
 (af _ (fun _=>k) l8 σ).trans (and_congr_left' k0)
lemma i6:aR 1 (fun u => ∀ k,E k (am (am (bu (u 0))))→
 ¬ cX (ls k) cr):=
 cq ((au J (bM (bM (gC J.wk)))).imp (oM (qu J) iW).not)
def kq:W:=
 eV (k:=0) (P:=fun _ σ => ∀ k,E k (am (am (bu σ)))→
  ¬ cX (ls k) cr) i6 default l8
lemma oY {k:ℕ}:ab k (fun _=>kq):=
 bo ((pR (k:=0) qy
  (P:=fun _ σ => ∀ k,E k (am (am (bu σ))) → ¬ cX (ls k) cr)
  i6).reindex (fun _=>0)) fun _ _ _ _ _=>Iff.rfl
lemma lu:
 ¬ cX (kq:W) cr:=by
 rintro ⟨hf,l,hl,p,hpf,hpl,hst⟩
 have hmax : ∀ m,E m O→(m=am l∨E m (am l))→
  (∀ r,E r m → ¬ E (aC p r) kq)∨
  ∃ r0,E r0 m∧E (aC p r0) kq ∧ ∀ r,E r m→E (aC p r) kq→
   E (bu (aC p r)) (am (bu (aC p r0))):=
  bE (k:=2)
   (P:=fun q m=>(m=am (q 0)∨E m (am (q 0)))→
    (∀ r,E r m → ¬ E (aC (q 1) r) kq)∨
    ∃ r0,E r0 m∧E (aC (q 1) r0) kq ∧ ∀ r,E r m→E (aC (q 1) r) kq→
     E (bu (aC (q 1) r)) (am (bu (aC (q 1) r0))))
   (((cW J (bM (ad 0).wk)).or (au J (bM (ad 0).wk))).imp <|
    (cq ((au J J.wk).imp (au (cD (ad 1).wk.wk J) oY).not)).or <|
    cL ((au J J.wk).and ((au (cD (ad 1).wk.wk J) oY).and
     (cq ((au J (ad 2)).imp ((au (cD (ad 1).wk.wk.wk J) oY).imp
      (au (gC (cD (ad 1).wk.wk.wk J))
       (bM (gC (cD (ad 1).wk.wk.wk J.wk))))))))))
   ![l,p] (fun _=>Or.inl fun _ hr=>(aJ _ hr).elim)
   (fun m _ ih hle=>by
    have hml:E m (am l):=(hle:am m=am l∨E (am m) (am l)).elim
     (fun e=>e ▸ ap.2 (Or.inr rfl))
     (fun h=>aO (ae hl) (ap.2 (Or.inr rfl)) h)
    have ao : ∀ x,E x kq→E (bu x) O:=fun x hx=>
     bP (bj (j3
      (k0.1 ((af i6 (default:Fin 0→W) l8 x).1 hx).1)).1)
    rcases ih (Or.inr hml) with hnone | ⟨r0,hr0,hs0,hle0⟩
    · by_cases hsm:E (aC p m) kq
      · exact Or.inr ⟨m,ap.2 (Or.inr rfl),hsm,fun r hr hsr=>
         (ap.1 hr).elim (fun h=>(hnone r h hsr).elim)
          (fun e=>e ▸ ap.2 (Or.inr rfl))⟩
      · exact Or.inl fun r hr=>(ap.1 hr).elim (hnone r) (fun e=>e ▸ hsm)
    · by_cases hsm:E (aC p m) kq
      · by_cases hcmp:E (bu (aC p r0)) (bu (aC p m))
        · refine Or.inr ⟨m,ap.2 (Or.inr rfl),hsm,fun r hr hsr=>
           (ap.1 hr).elim (fun h=>ap.2 (Or.inl ?_))
            (fun e=>e ▸ ap.2 (Or.inr rfl))⟩
          exact (ap.1 (hle0 r h hsr)).elim
           (fun h'=>aO (ao _ hsm) h' hcmp) (fun e=>e ▸ hcmp)
        · refine Or.inr ⟨r0,ap.2 (Or.inl hr0),hs0,fun r hr hsr=>
           (ap.1 hr).elim (fun h=>hle0 r h hsr) (fun e=>e ▸ ap.2 ?_)⟩
          rcases cg (aw (ao _ hs0)) (aw (ao _ hsm)) with
           h | e | h
          · exact (hcmp h).elim
          · exact Or.inr e.symm
          · exact Or.inl h
      · exact Or.inr ⟨r0,ap.2 (Or.inl hr0),hs0,fun r hr hsr=>
         (ap.1 hr).elim (fun h=>hle0 r h hsr) (fun e=>(hsm (e ▸ hsr)).elim)⟩)
 rcases hmax (am l) (ae hl) (Or.inl rfl) with hnone | ⟨r0,_,hs0,hle0⟩
 · exact nk ⟨hf,l,hl,p,hpf,hpl,fun r hr=>
    (hst r hr).elim (fun h=>(hnone r hr h).elim) Or.inr⟩
 · obtain ⟨_,hsafe⟩:=(af i6 (default:Fin 0→W) l8 (aC p r0)).1 hs0
   refine hsafe (am (bu (aC p r0))) (ap.2 (Or.inr rfl))
    ⟨hf,l,hl,p,hpf,hpl,fun r hr=>(hst r hr).imp_left fun hs => ?_⟩
   exact nQ.2
    ⟨k0.1 ((af i6 (default:Fin 0→W) l8 _).1 hs).1,hle0 r hr hs⟩
def aj:W:=
 gq kq
lemma lX {k:ℕ}:ab k (fun _=>aj):=qB oY
lemma lh {α:W}
 (hlim:lz α) (hω:E O α):
 let V:=bb α
 E ay V∧E O V∧
 (∀ x y,E x y→E y V→E x V)∧
 (∀ a b,E a V→E b V→E (js a b) V)∧
 (∀ a,E a V→E (d6 a) V)∧
 (∀ a,E a V→E (bA a) V)∧
 (∀ a b,E a V→E b V→E (gJ a b) V)∧
 (∀ a b,E a V→E b V→E (dJ a b) V)∧
 (∀ s a,E a V→(∀ u,E u s→E u a)→E s V):=by
 have sub_in : ∀ s β,E β α→(∀ u,E u s→E u (bb β))→E s (bb α):=fun s β hβ hs=>
  fq hlim.1 (hlim.2.2 β hβ) ((fg (d8 hlim.1 hβ)).2 hs)
 have htr : ∀ x y,E x y→E y (bb α)→E x (bb α):=fun x y=>jM hlim.1 x y
 have subV : ∀ s a,E a (bb α)→(∀ u,E u s→E u a)→E s (bb α):=fun s a ha hs=>by
  obtain ⟨β,hβ,haβ⟩:=(fm hlim.1).1 ha
  exact sub_in s β hβ fun u hu=>haβ u (hs u hu)
 have hpr : ∀ a b,E a (bb α)→E b (bb α)→E (js a b) (bb α):=
  fun a b ha hb=>by
   obtain ⟨β1,h1,ha1⟩:=(je hlim).1 ha
   obtain ⟨β2,h2,hb2⟩:=(je hlim).1 hb
   obtain ⟨hmo,l1,l2⟩:=jZ (d8 hlim.1 h1) (d8 hlim.1 h2)
   have hmα:E (d7 β1 β2) α:=by unfold d7;split_ifs <;> assumption
   exact sub_in (js a b) _ hmα fun u hu=>(cv.1 hu).elim
    (fun e=>e ▸ j0 hmo l1 ha1) (fun e=>e ▸ j0 hmo l2 hb2)
 have hsu : ∀ a,E a (bb α)→E (d6 a) (bb α):=fun a ha=>by
  obtain ⟨β,hβ,haβ⟩:=(fm hlim.1).1 ha
  have hbo:=d8 hlim.1 hβ
  exact sub_in (d6 a) β hβ fun u hu=>by
   obtain ⟨y,hy,huy⟩:=bG.1 hu
   exact jM hbo u y huy (haβ y hy)
 have hpw : ∀ a,E a (bb α)→E (bA a) (bb α):=fun a ha=>by
  obtain ⟨β,hβ,haβ⟩:=(fm hlim.1).1 ha
  have hbo:=d8 hlim.1 hβ
  exact sub_in (bA a) (am β) (hlim.2.2 β hβ) fun s hs=>
   (fg hbo).2 fun u hu=>haβ u (aZ.1 hs u hu)
 have hbu : ∀ a b,E a (bb α)→E b (bb α)→E (gJ a b) (bb α):=
  fun a b ha hb=>hsu _ (hpr a b ha hb)
 exact ⟨sub_in ay ay hlim.2.1 fun _ h=>(aJ _ h).elim,
  sub_in O O hω fun _ h=>aN h,
  htr,hpr,hsu,hpw,hbu,fun a b ha hb=>hbu _ _ hb (hpr a a ha ha),subV⟩
def kW (R S:W):W:=
 jp (k:=2) (P:=fun p m=>E m (p 1) ∧ ∀ x,E x (p 1) → ¬ E (aP x m) (p 0))
  ((au J (ad 1).wk).and
   (cq ((au J (ad 1).wk.wk).imp (au (b5 J J.wk) (ad 0).wk.wk).not)))
  ![R,S]
lemma oZ {k:ℕ} {R S:cZ k} (hR:ab k R) (hS:ab k S):
 ab k (fun u=>kW (R u) (S u)):=by
 have h0:ab 2 (fun p=>kW (p 0) (p 1)):=
  ow ((au J (ad 1).wk).and
   (cq ((au J (ad 1).wk.wk).imp (au (b5 J J.wk) (ad 0).wk.wk).not)))
 exact bo (cL (hR.wk.and (cL (hS.wk.wk.and
  (h0.reindex (Fin.cases (2:Fin (k+3)) (Fin.cases 1 (fun _=>0))))))))
  fun _ _ _ u y=>⟨fun ⟨rv,er,sv,es,hy⟩=>by
   have er':rv=R u:=er;have es':sv=S u:=es
   have hy':y=kW rv sv:=hy;rw [hy',er',es'],
   fun hy=>⟨R u,rfl,S u,rfl,hy⟩⟩
lemma ix {R V S:W}
 (hwo:gG R V) (hsub : ∀ x,E x S→E x V) (hne : ∃ x,E x S):
 E (kW R S) S ∧ ∀ x,E x S → ¬ E (aP x (kW R S)) R:=by
 obtain ⟨m,hm,hmin⟩:=hwo.2.2.2 S (aZ.2 hsub) hne
 exact mI (P:=fun p z=>E z (p 1) ∧ ∀ x,E x (p 1) → ¬ E (aP x z) (p 0))
  _ ![R,S] ⟨m,⟨hm,hmin⟩,fun y ⟨hy,hymin⟩=>by
  rcases hwo.2.2.1 y m (hsub y hy) (hsub m hm) with h | e | h
  · exact (hmin y hy h).elim
  · exact e
  · exact (hymin m hm h).elim⟩
lemma lM {R V S β w:W}
 (hwo:gG R V)
 (hrk : ∀ x y,E x V→E y V→E (dU x) (dU y)→E (aP x y) R)
 (hβ:bU β) (hsub : ∀ x,E x S→E x V) (hwS:E w S) (hwβ:E w (bb β)):
 E (kW R S) (bb β):=by
 obtain ⟨hmS,hmin⟩:=ix hwo hsub ⟨w,hwS⟩
 have hwr:E (dU w) β:=(jN hβ).2 hwβ
 refine (jN hβ).1 ?_
 rcases cg (eA (kW R S)).1 (eA w).1 with h | e | h
 · exact hβ.1 _ _ h hwr
 · exact e ▸ hwr
 · exact (hmin w hwS (hrk w _ (hsub w hwS) (hsub _ hmS) h)).elim
def iy
 (n₀:ℕ) (x y ws:W):W:=
 gK (k:=3) (F:=fun p r=>if r=H 0 then p 0 else if r=H 1 then p 1
  else aC (p 2) (jp (k:=1) (P:=fun q s=>E s O∧am (am s)=q 0)
   ((au J aS).and (cW (bM (bM J)) (ad 0).wk)) (fun _=>r)))
  (kb (cW J (bm 0)) (ad 0).wk <| kb (cW J (bm 1)) (ad 1).wk <|
   cD (ad 2).wk (by
    have h0:ab 1 (fun q=>
     jp (k:=1) (P:=fun z s=>E s O∧am (am s)=z 0)
      ((au J aS).and (cW (bM (bM J)) (ad 0).wk)) q):=
     ow ((au J aS).and (cW (bM (bM J)) (ad 0).wk))
    exact bo (h0.reindex (Fin.cases (0:Fin 5) (fun _=>1)))
     fun _ _ _ _ _=>Iff.rfl))
  ![x,y,ws] (H (n₀+2))
lemma lY (n₀:ℕ) {k:ℕ} {X Y G:cZ k}
 (hX:ab k X) (hY:ab k Y) (hG:ab k G):
 ab k (fun u=>iy n₀ (X u) (Y u) (G u)):=by
 have hpr:ab 1 (fun q=>
  jp (k:=1) (P:=fun z s=>E s O∧am (am s)=z 0)
   ((au J aS).and (cW (bM (bM J)) (ad 0).wk)) q):=
  ow ((au J aS).and (cW (bM (bM J)) (ad 0).wk))
 have hprL:ab (k+3) (fun w=>
  jp (k:=1) (P:=fun z s=>E s O∧am (am s)=z 0)
   ((au J aS).and (cW (bM (bM J)) (ad 0).wk)) (fun _=>w 0)):=
  bo (hpr.reindex (Fin.cases (0:Fin (k+4)) (fun _=>1))) fun _ _ _ _ _=>Iff.rfl
 exact bo (cq ((au J J.wk).iff (cL ((au J (bm (n₀+2))).and
  (cW J.wk (b5 J (kb (cW J (bm 0)) hX.wk.wk.wk
   (kb (cW J (bm 1)) hY.wk.wk.wk (cD hG.wk.wk.wk hprL)))))))))
  fun _ _ _ u _=>
   let hm:=fun p=>gr (k:=3)
    (F:=fun q r=>if r=H 0 then q 0 else if r=H 1 then q 1
     else aC (q 2) (jp (k:=1) (P:=fun z s=>E s O∧am (am s)=z 0)
      ((au J aS).and (cW (bM (bM J)) (ad 0).wk)) (fun _=>r)))
    _ ![X u,Y u,G u] (H (n₀+2)) p
   ⟨fun h=>bX fun p=>
    ⟨fun hp=>(hm p).2 ((h p).1 hp),fun hp=>(h p).2 ((hm p).1 hp)⟩,
    fun hy p=>by rw [hy];exact hm p⟩
lemma pE (n₀:ℕ) (x y ws:W):
 aC (iy n₀ x y ws) (H 0)=x∧
 aC (iy n₀ x y ws) (H 1)=y∧
 ∀ j < n₀,aC (iy n₀ x y ws) (H (j+2))=aC ws (H j):=by
 refine ⟨by rw [iy,bw _ _ (cB (by omega)),if_pos rfl];rfl,
  by rw [iy,bw _ _ (cB (by omega)),
   if_neg (fun e=>by have:=aK e;omega),if_pos rfl];rfl,
  fun j hj => ?_⟩
 rw [iy,bw _ _ (cB (by omega)),
  if_neg (fun e=>by have:=aK e;omega),
  if_neg (fun e=>by have:=aK e;omega)]
 change aC ws _=aC ws (H j);congr 1
 exact kR _ (fun _=>H (j+2)) ⟨ac j,rfl⟩
  fun z ⟨_,ez⟩=>kY (kY ez)
lemma pF {n₀:ℕ} {x y ws V:W}
 (hx:E x V) (hy:E y V) (hws:E ws (ax (H n₀) V)):
 E (iy n₀ x y ws) (ax (H (n₀+2)) V):=by
 refine bD.2 (cC _ ![x,y,ws] (H (n₀+2)) V fun r hr => ?_)
 obtain ⟨k,hk,rfl⟩:=bl.1 hr
 match k with
 | 0=>rw [if_pos rfl];exact hx
 | 1=>rw [if_neg (fun e=>by have:=aK e;omega),if_pos rfl];exact hy
 | j+2=>
  rw [if_neg (fun e=>by have:=aK e;omega),
   if_neg (fun e=>by have:=aK e;omega)]
  have he:jp (k:=1) (P:=fun z s=>E s O∧am (am s)=z 0)
   ((au J aS).and (cW (bM (bM J)) (ad 0).wk))
   (fun _=>H (j+2))=H j:=
   kR (W:=W) (k:=1) (P:=fun z s=>E s O∧am (am s)=z 0)
    ((au J aS).and (cW (bM (bM J)) (ad 0).wk))
    (fun _=>H (j+2)) ⟨ac j,rfl⟩
    fun _ h=>kY (kY h.2)
  rw [he];exact bV (bD.1 hws) (cB (by omega))
def lN
 (n₀:ℕ) (V S ws x:W):W:=
 eV (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
  (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk) ![S,ws,x] V
lemma pG (n₀:ℕ) {k:ℕ} {V S G X:cZ k}
 (hV:ab k V) (hS:ab k S) (hG:ab k G) (hX:ab k X):
 ab k (fun u=>lN n₀ (V u) (S u) (G u) (X u)):=
 bo (cq ((au J J.wk).iff ((au J hV.wk.wk).and
  (au (lY n₀ hX.wk.wk J hG.wk.wk) hS.wk.wk))))
  fun _ _ _ u _=>
   let hm:=fun y=>af (k:=3) (P:=fun p z=>E (iy n₀ (p 2) z (p 1)) (p 0))
    _ ![S u,G u,X u] (V u) y
   ⟨fun h=>bX fun y=>⟨fun hy=>(hm y).2 ((h y).1 hy),fun hy=>(h y).2 ((hm y).1 hy)⟩,
    fun hy y=>by rw [hy];exact hm y⟩
def n4
 (n₀:ℕ) (V R S ws x:W):W:=kW R (lN n₀ V S ws x)
def qD
 (n₀:ℕ) (V R S ws x:W):W:=
 kW R (dT (lN n₀ V S ws x) (j8 (n4 n₀ V R S ws x)))
def fy (n₀:ℕ) (V S ws:W):Prop:=
 ∀ x,E x V → ∃ y,E y (lN n₀ V S ws x)
def jv (n₀:ℕ) (V S ws x:W):Prop:=
 E x V ∧ ∃ y₁ y₂,E y₁ (lN n₀ V S ws x)∧E y₂ (lN n₀ V S ws x)∧y₁≠y₂
def dm (n₀:ℕ) (V S ws:W):Prop:=
 ∃ z,E z V∧bN z ∧ ∀ x,jv n₀ V S ws x→E x z
def jw
 (n₀:ℕ) (V R S prev ws h:W):Prop:=
 E h (ax V V)∧
 (¬ fy n₀ V S ws → ∀ x,E x V→aC h x=ay)∧
 (fy n₀ V S ws∧dm n₀ V S ws → ∀ x,E x V→aC h x=n4 n₀ V R S ws x)∧
 (fy n₀ V S ws ∧ ¬ dm n₀ V S ws→
  (∀ x,E x V→aC h x=n4 n₀ V R S ws x∨
   (jv n₀ V S ws x∧aC h x=qD n₀ V R S ws x))∧
  (∀ p,E p prev→E ws (jb p) → ∃ x,E x V∧aC h x≠aC (aC (jI p) ws) x))
lemma kr (n₀:ℕ):
 aR 6 (fun u=>jw n₀ (tail u 0) (tail u 1) (tail u 2)
  (tail u 3) (tail u 4) (u 0)):=by
 have dTot : ∀ {k} (V S G:cZ k),ab k V→ab k S→ab k G→
  aR k (fun u=>fy n₀ (V u) (S u) (G u)):=fun _ _ _ hV hS hG=>
  cq ((au J hV.wk).imp (cL (au J (pG n₀ hV.wk.wk hS.wk.wk hG.wk.wk J.wk))))
 have dAmb : ∀ {k} (V S G X:cZ k),ab k V→ab k S→ab k G→
  ab k X→aR k (fun u=>jv n₀ (V u) (S u) (G u) (X u)):=
  fun _ _ _ _ hV hS hG hX=>
   let fb:=pG n₀ hV.wk.wk hS.wk.wk hG.wk.wk hX.wk.wk
   (au hX hV).and (cL (cL ((au (ad 1) fb).and
    ((au J fb).and (cW (ad 1) J).not))))
 have dFC : ∀ {k} (V S G:cZ k),ab k V→ab k S→ab k G→
  aR k (fun u=>dm n₀ (V u) (S u) (G u)):=fun _ _ _ hV hS hG=>
  cL ((au J hV.wk).and ((kc J).and
   (cq ((dAmb _ _ _ _ hV.wk.wk hS.wk.wk hG.wk.wk J).imp (au J J.wk)))))
 let hV:=(ad (k:=5) 0).wk;let hR:=(ad (k:=5) 1).wk
 let hS:=(ad (k:=5) 2).wk;let hP:=(ad (k:=5) 3).wk;let hG:=(ad (k:=5) 4).wk
 let hy0:=oZ hR.wk (pG n₀ hV.wk hS.wk hG.wk J)
 let hy1:=oZ hR.wk (n8 (pG n₀ hV.wk hS.wk hG.wk J) (p6 hy0))
 exact (au J (gd hV hV)).and <|
  ((dTot _ _ _ hV hS hG).not.imp
   (cq ((au J hV.wk).imp (cW (cD J.wk J) dS)))).and <|
  (((dTot _ _ _ hV hS hG).and (dFC _ _ _ hV hS hG)).imp
   (cq ((au J hV.wk).imp (cW (cD J.wk J) hy0)))).and <|
  (((dTot _ _ _ hV hS hG).and (dFC _ _ _ hV hS hG).not).imp <|
   (cq ((au J hV.wk).imp ((cW (cD J.wk J) hy0).or
    ((dAmb _ _ _ _ hV.wk hS.wk hG.wk J).and (cW (cD J.wk J) hy1))))).and <|
   cq ((au J hP.wk).imp ((au hG.wk (mS J)).imp
    (cL ((au J hV.wk.wk).and
     (cW (cD (ad 2) J) (cD (cD (mT J.wk) hG.wk.wk) J)).not)))))
lemma oD
 (n₀:ℕ) {V R S ws:W} (prevL:List W) (hwo:gG R V)
 (heV:E ay V) (hinsV : ∀ a b,E a V→E b V→E (dJ a b) V):
 ∃ h,jw n₀ V R S (ci prevL) ws h:=by
 have finV : ∀ xs:List W,(∀ x∈xs,E x V)→E (ci xs) V∧bN (ci xs):=
  fun xs hxs=>by
   induction xs with
   | nil=>exact ⟨heV,fS⟩
   | cons a xs ih=>
    obtain ⟨h1,h2⟩:=ih fun x hx=>hxs x (List.mem_cons_of_mem _ hx)
    exact ⟨hinsV a _ (hxs a (List.mem_cons_self)) h1,gf h2⟩
 have y0_in : ∀ {x},fy n₀ V S ws→E x V→
  E (n4 n₀ V R S ws x) (lN n₀ V S ws x):=fun {x} htot hx=>
  (ix hwo (fun u hu=>((af (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
   (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
   ![S,ws,x] V u).1 hu).1) (htot x hx)).1
 have y1_spec : ∀ {x},jv n₀ V S ws x→
  E (qD n₀ V R S ws x) (lN n₀ V S ws x)∧qD n₀ V R S ws x≠n4 n₀ V R S ws x:=
  fun {x} ⟨_,a,b,ha,hb,hab⟩=>by
   have hne : ∃ u,E u (dT (lN n₀ V S ws x) (j8 (n4 n₀ V R S ws x))):=by
    by_cases h:a=n4 n₀ V R S ws x
    · exact ⟨b,bi.2 ⟨hb,fun e=>hab (h.trans (cA.1 e).symm)⟩⟩
    · exact ⟨a,bi.2 ⟨ha,fun e=>h (cA.1 e)⟩⟩
   have hm:=(ix hwo (fun u hu=>
    ((af _ _ V u).1 (bi.1 hu).1).1) hne).1
   exact ⟨(bi.1 hm).1,fun e=>(bi.1 hm).2 (cA.2 e)⟩
 by_cases htot:fy n₀ V S ws
 · let hy0F:ab 5 (fun u=>n4 n₀ (tail u 0) (tail u 1)
    (tail u 2) (tail u 3) (u 0)):=
    oZ (ad 1).wk (pG n₀ (ad 0).wk (ad 2).wk (ad 3).wk J)
   let h0:=gK (k:=4) (F:=fun p x=>n4 n₀ (p 0) (p 1) (p 2) (p 3) x)
    hy0F ![V,R,S,ws] V
   have hh0:E h0 (ax V V):=bD.2 (cC hy0F _ V V
    fun x hx=>((af _ _ V _).1 (y0_in htot hx)).1)
   by_cases hfc:dm n₀ V S ws
   · exact ⟨h0,hh0,fun hn=>(hn htot).elim,fun _ x hx=>bw hy0F _ hx,
      fun ⟨_,hn⟩=>(hn hfc).elim⟩
   · have build : ∀ ps:List W,∃ (h:W) (used:List W),
      (∀ x∈used,E x V)∧E h (ax V V)∧
      (∀ x,E x V→aC h x=n4 n₀ V R S ws x∨
       (jv n₀ V S ws x∧aC h x=qD n₀ V R S ws x))∧
      (∀ p∈ps,E ws (jb p) → ∃ x∈used,aC h x≠aC (aC (jI p) ws) x):=by
      intro ps;induction ps with
      | nil=>
       exact ⟨h0,[],(fun _ h=>by cases h),hh0,
        (fun x hx=>Or.inl (bw hy0F _ hx)),(fun _ h=>by cases h)⟩
      | cons p ps ih=>
       obtain ⟨h,used,huV,hh,hval,hdiff⟩:=ih
       obtain ⟨hfuV,hfuF⟩:=finV used huV
       have hex : ∃ x,jv n₀ V S ws x∧x ∉ used:=by
        by_contra hn;exact hfc ⟨ci used,hfuV,hfuF,fun x hx=>
         bq.2 (Classical.not_not.1 fun hnu=>hn ⟨x,hx,hnu⟩)⟩
       obtain ⟨x0,hx0,hnu⟩:=hex
       obtain ⟨hy1f,hy1ne⟩:=y1_spec hx0
       let v0:=if aC (aC (jI p) ws) x0=n4 n₀ V R S ws x0
        then qD n₀ V R S ws x0 else n4 n₀ V R S ws x0
       have hv0V:E v0 V:=by
        unfold v0;split_ifs
        · exact ((af _ _ V _).1 hy1f).1
        · exact ((af _ _ V _).1 (y0_in htot hx0.1)).1
       have hv0ne:v0≠aC (aC (jI p) ws) x0:=by
        unfold v0;split_ifs with e;exacts [e ▸ hy1ne,Ne.symm e]
       let h':=gK (k:=3) (F:=fun q x=>if x=q 1 then q 2 else aC (q 0) x)
        (kb (cW J (ad 1).wk) (ad 2).wk (cD (ad 0).wk J)) ![h,x0,v0] V
       have app' : ∀ x,E x V→aC h' x=if x=x0 then v0 else aC h x:=
        fun x hx=>bw _ ![h,x0,v0] hx
       refine ⟨h',x0 :: used,fun x hx=>(List.mem_cons.1 hx).elim (· ▸ hx0.1) (huV x),
        bD.2 (cC _ ![h,x0,v0] V V fun x hx=>by
         split_ifs;exacts [hv0V,bV (bD.1 hh) hx]),
        fun x hx=>by
         rw [app' x hx];split_ifs with ex
         · subst ex;unfold v0;split_ifs
           · exact Or.inr ⟨hx0,rfl⟩
           · exact Or.inl rfl
         · exact hval x hx,
        fun q hq hws=>by
         rcases List.mem_cons.1 hq with rfl | hq'
         · refine ⟨x0,List.mem_cons_self,?_⟩
           rw [app' x0 hx0.1,if_pos rfl];exact hv0ne
         · obtain ⟨x,hxu,hne⟩:=hdiff q hq' hws
           refine ⟨x,List.mem_cons_of_mem _ hxu,?_⟩
           rw [app' x (huV x hxu),if_neg (fun e:x=x0=>hnu (e ▸ hxu))];exact hne⟩
     obtain ⟨h,used,huV,hh,hval,hdiff⟩:=build prevL
     exact ⟨h,hh,fun hn=>(hn htot).elim,fun ⟨_,h⟩=>(hfc h).elim,
      fun _=>⟨hval,fun p hp hws=>
       let ⟨x,hxu,hne⟩:=hdiff p (bq.1 hp) hws;⟨x,huV x hxu,hne⟩⟩⟩
 · let h:=gK (k:=0) (F:=fun _ _=>ay) dS default V
   exact ⟨h,bD.2 (cC dS default V V fun _ _=>heV),
    fun _ x hx=>bw dS default hx,
    fun ⟨ht,_⟩=>(htot ht).elim,fun ⟨ht,_⟩=>(htot ht).elim⟩
lemma qj (n₀:ℕ):
 ab 5 (fun u=>eV (k:=5)
  (P:=fun q h=>jw n₀ (q 0) (q 1) (q 2) (q 3) (q 4) h)
  (kr n₀) u (ax (u 0) (u 0))):=
 pR (k:=5) (A:=fun u=>ax (u 0) (u 0))
  (P:=fun q h=>jw n₀ (q 0) (q 1) (q 2) (q 3) (q 4) h)
  (gd (ad 0) (ad 0)) (kr n₀)
lemma nF (n₀:ℕ):
 ab 6 (fun u=>aC (tail u 4) (eV (k:=5)
  (P:=fun q h=>jw n₀ (q 0) (q 1) (q 2) (q 3) (q 4) h)
  (kr n₀) ![tail u 0,tail u 1,tail u 2,tail u 3,u 0]
  (ax (tail u 0) (tail u 0)))):=
 cD (ad 4).wk (bo ((qj n₀).reindex
  (Fin.cases (0:Fin 7) (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 5 (fun _=>1)))))))
  fun _ _ _ u y=>by
   exact iff_of_eq (congrArg (fun q=>y=eV (kr n₀) q (ax (u 1) (u 1)))
    (funext fun r=>by match r with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩=>rfl)))
lemma ie (n₀:ℕ):
 ab 2 (fun u=>if ∃ r,E r (H (n₀+2))∧u 0=bh r
  then aC (tail u 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
   ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>u 0))
  else ay):=
 let hHalf:ab 1 (fun q=>
  jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
   ((au J aS).and (cW (dK J) (ad 0).wk)) q):=
  ow ((au J aS).and (cW (dK J) (ad 0).wk))
 kb (cL ((au J (bm (n₀+2))).and (cW J.wk (dK J))))
  (cD (ad 0).wk (bo (hHalf.reindex (Fin.cases (0:Fin 3) (fun _=>1)))
   fun _ _ _ _ _=>Iff.rfl)) dS
end
lemma pk (n₀:ℕ) (φ:bk):
 aR 2 (fun u=>c7 (tail u 0) (fun k=>aC (gK (k:=1)
  (F:=fun q m=>if ∃ r,E r (H (n₀+2))∧m=bh r
   then aC (q 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
    ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>m))
   else ay) (ie n₀) (fun _=>u 0) O) (H k)) φ):=by
 have hmap:ab 1 (fun u=>gK (k:=1)
  (F:=fun q m=>if ∃ r,E r (H (n₀+2))∧m=bh r
   then aC (q 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
    ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>m))
   else ay) (ie n₀) u O):=
  qm (k:=1) (A:=fun _=>O) aS (ie n₀)
 exact (cL ((hmap.reindex (Fin.cases (0:Fin 3) (fun _=>1))).and
  ((pj φ).reindex (Fin.cases (0:Fin 3) (fun _=>2))))).of_iff
   fun {W} _ _ (u:Fin 2→W)=>by
  let mkE:(Fin 1→W)→W:=fun q=>gK (k:=1)
   (F:=fun p m=>if ∃ r,E r (H (n₀+2))∧m=bh r
    then aC (p 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
     ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>m))
    else ay) (ie n₀) q O
  have hp:(fun _:Fin 1=>u 0)=
   tail (Fin.cons (mkE (fun _=>u 0)) u ∘ Fin.cases (0:Fin 3) (fun _=>1)):=
   funext fun i=>Fin.cases rfl (fun j=>elim0 j) i
  refine ⟨?_,fun hs=>⟨mkE (fun _=>u 0),congrArg mkE hp,hs⟩⟩
  rintro ⟨e,he0,hs⟩
  have he':e=mkE (fun _=>u 0):=
   (he0:e=_).trans (congrArg mkE (funext fun i=>Fin.cases rfl (fun j=>elim0 j) i))
  have hs':c7 (u 1) (fun k=>aC e (H k)) φ:=hs
  rwa [he'] at hs'
lemma lZ (n₀:ℕ) (pos:Bool):
 aR 3 (fun u=>fy n₀ (tail u 0) (tail u 1) (u 0)∧
  (if pos then dm n₀ (tail u 0) (tail u 1) (u 0)
   else ¬ dm n₀ (tail u 0) (tail u 1) (u 0))):=by
 have htot:aR 3 (fun u=>fy n₀ (tail u 0) (tail u 1) (u 0)):=
  cq ((au J (ad 2)).imp
   (cL (au J (pG n₀ (ad 3) (ad 4) (ad 2) (ad 1)))))
 have hamb:aR 5 (fun u=>jv n₀ (u 3) (u 4) (u 2) (u 0)):=
  let fb:=pG n₀ (ad 5) (ad 6) (ad 4) (ad 2)
  (au J (ad 3)).and
   (cL (cL ((au (ad 1) fb).and ((au J fb).and (cW (ad 1) J).not))))
 have hfc:aR 3 (fun u=>dm n₀ (tail u 0) (tail u 1) (u 0)):=
  cL ((au J (ad 2)).and ((kc J).and
   (cq (hamb.imp (au J J.wk)))))
 cases pos
 · exact htot.and hfc.not
 · exact htot.and hfc
def mC {α:Type} (step:List α→ℕ→α):ℕ→List α
 | 0=>[]
 | i+1=>mC step i ++ [step (mC step i) i]
lemma no {α:Type} (step:List α→ℕ→α):
 ∀ {i j:ℕ},j < i→step (mC step j) j∈mC step i
 | 0,_,h=>(Nat.not_lt_zero _ h).elim
 | _+1,_,h=>(Nat.lt_succ_iff_lt_or_eq.1 h).elim
  (fun hl=>List.mem_append_left _ (no step hl))
  (fun e=>e ▸ List.mem_append_right _ (List.mem_singleton.2 rfl))
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma ok
 (M n₀:ℕ) {V R:W} (relS:ℕ→W) (hwo:gG R V)
 (heV:E ay V) (hinsV : ∀ a b,E a V→E b V→E (dJ a b) V):
 ∃ hF:ℕ→W,
  (∀ i₀ < M,E (hF i₀) (ax (ax (H n₀) V) (ax V V))∧
   ∀ ws,E ws (ax (H n₀) V)→
    (¬ fy n₀ V (relS i₀) ws → ∀ x,E x V→aC (aC (hF i₀) ws) x=ay)∧
    (fy n₀ V (relS i₀) ws∧dm n₀ V (relS i₀) ws→
     ∀ x,E x V→aC (aC (hF i₀) ws) x=n4 n₀ V R (relS i₀) ws x)∧
    (fy n₀ V (relS i₀) ws → ∀ x,E x V→
     aC (aC (hF i₀) ws) x=n4 n₀ V R (relS i₀) ws x∨
      (jv n₀ V (relS i₀) ws x∧
       aC (aC (hF i₀) ws) x=qD n₀ V R (relS i₀) ws x)))∧
  (∀ i₀ < M,∀ j₀ < M,i₀≠j₀ → ∀ ws,E ws (ax (H n₀) V)→
   fy n₀ V (relS i₀) ws→fy n₀ V (relS j₀) ws→
   ¬ (dm n₀ V (relS i₀) ws∧dm n₀ V (relS j₀) ws)→
   ∃ x,E x V∧aC (aC (hF i₀) ws) x≠aC (aC (hF j₀) ws) x):=by
 let Wd:=ax (H n₀) V
 let Fd:=ax V V
 obtain ⟨cf,_,hcf⟩:=lk Fd
 let mkSl:W→W→W:=fun S prev=>
  gK (k:=5) (F:=fun p ws=>aC (p 4) (eV (k:=5)
   (P:=fun q h=>jw n₀ (q 0) (q 1) (q 2) (q 3) (q 4) h)
   (kr n₀) ![p 0,p 1,p 2,p 3,ws] (ax (p 0) (p 0))))
   (nF n₀) ![V,R,S,prev,cf] Wd
 have mkSl_spec : ∀ S (pL:List W),E (mkSl S (ci pL)) (ax Wd Fd)∧
  ∀ ws,E ws Wd→jw n₀ V R S (ci pL) ws (aC (mkSl S (ci pL)) ws):=by
  intro S pL
  have good_ws : ∀ ws,E ws Wd→jw n₀ V R S (ci pL) ws
   (aC cf (eV (kr n₀) ![V,R,S,ci pL,ws] Fd)):=fun ws _=>by
   obtain ⟨h0,hh0⟩:=oD n₀ (S:=S) (ws:=ws) pL hwo heV hinsV
   have ms:=af (k:=5)
    (P:=fun q h=>jw n₀ (q 0) (q 1) (q 2) (q 3) (q 4) h)
    (kr n₀) ![V,R,S,ci pL,ws] Fd
   exact ((ms _).1 (hcf _ (aZ.2 fun z hz=>((ms z).1 hz).1)
    ⟨h0,(ms h0).2 ⟨hh0.1,hh0⟩⟩)).2
  exact ⟨bD.2
   (cC (nF n₀) _ Wd Fd fun ws hws=>(good_ws ws hws).1),
   fun ws hws=>by
    rw [bw (nF n₀) ![V,R,S,ci pL,cf] hws]
    exact good_ws ws hws⟩
 let p1Set:ℕ→W:=fun j=>eV (k:=2)
  (P:=fun p ws=>fy n₀ (p 0) (p 1) ws∧dm n₀ (p 0) (p 1) ws)
  (lZ n₀ true) ![V,relS j] Wd
 let p2Set:ℕ→W:=fun j=>eV (k:=2)
  (P:=fun p ws=>fy n₀ (p 0) (p 1) ws ∧ ¬ dm n₀ (p 0) (p 1) ws)
  (lZ n₀ false) ![V,relS j] Wd
 let g1:ℕ→W:=fun j=>mkSl (relS j) (ci [])
 let p1L:List W:=(List.range M).map fun j=>aP (p1Set j) (g1 j)
 let stepF:List W→ℕ→W:=fun acc i=>
  aP (p2Set i) (mkSl (relS i) (ci (p1L ++ acc)))
 let hPref:ℕ→List W:=mC stepF
 let hF:ℕ→W:=fun i=>mkSl (relS i) (ci (p1L ++ hPref i))
 have hPref_mem : ∀ i j,j < i→aP (p2Set j) (hF j)∈hPref i:=
  fun _ _ hj=>no stepF hj
 have hF_good : ∀ i,E (hF i) (ax Wd Fd) ∧ ∀ ws,E ws Wd→
  jw n₀ V R (relS i) (ci (p1L ++ hPref i)) ws (aC (hF i) ws):=
  fun i=>mkSl_spec _ _
 refine ⟨hF,fun i _=>⟨(hF_good i).1,fun ws hws=>by
  obtain ⟨_,hnt,hp1,hp2⟩:=(hF_good i).2 ws hws
  exact ⟨hnt,hp1,fun ht x hx=>by
   by_cases hfc:dm n₀ V (relS i) ws
   · exact Or.inl (hp1 ⟨ht,hfc⟩ x hx)
   · exact (hp2 ⟨ht,hfc⟩).1 x hx⟩⟩,
  fun i hi j hj hij ws hws hti htj hnb => ?_⟩
 have p2_vs_p1 : ∀ a b,a < M→b < M→
  fy n₀ V (relS a) ws → ¬ dm n₀ V (relS a) ws→
  fy n₀ V (relS b) ws→dm n₀ V (relS b) ws→
  ∃ x,E x V∧aC (aC (hF a) ws) x≠aC (aC (hF b) ws) x:=
  fun a b _ hb ta nfa tb fb=>by
   have hp:E (aP (p1Set b) (g1 b)) (ci (p1L ++ hPref a)):=
    bq.2 (List.mem_append_left _ (List.mem_map.2 ⟨b,List.mem_range.2 hb,rfl⟩))
   have hws1:E ws (jb (aP (p1Set b) (g1 b))):=by
    rw [gY]
    exact (af (k:=2)
     (P:=fun p z=>fy n₀ (p 0) (p 1) z∧dm n₀ (p 0) (p 1) z)
     (lZ n₀ true) ![V,relS b] Wd ws).2 ⟨hws,tb,fb⟩
   obtain ⟨x,hx,hne⟩:=(((hF_good a).2 ws hws).2.2.2 ⟨ta,nfa⟩).2 _ hp hws1
   rw [fR] at hne
   have e1:=((mkSl_spec (relS b) []).2 ws hws).2.2.1 ⟨tb,fb⟩ x hx
   have e2:=((hF_good b).2 ws hws).2.2.1 ⟨tb,fb⟩ x hx
   exact ⟨x,hx,by rwa [e2,← e1]⟩
 have p2_vs_p2 : ∀ a b,b < a→
  fy n₀ V (relS a) ws → ¬ dm n₀ V (relS a) ws→
  fy n₀ V (relS b) ws → ¬ dm n₀ V (relS b) ws→
  ∃ x,E x V∧aC (aC (hF a) ws) x≠aC (aC (hF b) ws) x:=
  fun a b hba ta nfa tb nfb=>by
   have hp:E (aP (p2Set b) (hF b)) (ci (p1L ++ hPref a)):=
    bq.2 (List.mem_append_right _ (hPref_mem a b hba))
   have hws2:E ws (jb (aP (p2Set b) (hF b))):=by
    rw [gY]
    exact (af (k:=2)
     (P:=fun p z=>fy n₀ (p 0) (p 1) z ∧ ¬ dm n₀ (p 0) (p 1) z)
     (lZ n₀ false) ![V,relS b] Wd ws).2 ⟨hws,tb,nfb⟩
   obtain ⟨x,hx,hne⟩:=(((hF_good a).2 ws hws).2.2.2 ⟨ta,nfa⟩).2 _ hp hws2
   rw [fR] at hne;exact ⟨x,hx,hne⟩
 by_cases fi:dm n₀ V (relS i) ws <;> by_cases fj:dm n₀ V (relS j) ws
 · exact (hnb ⟨fi,fj⟩).elim
 · obtain ⟨x,hx,hne⟩:=p2_vs_p1 j i hj hi htj fj hti fi;exact ⟨x,hx,hne.symm⟩
 · exact p2_vs_p1 i j hi hj hti fi htj fj
 · rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
   · obtain ⟨x,hx,hne⟩:=p2_vs_p2 j i hlt htj fj hti fi;exact ⟨x,hx,hne.symm⟩
   · exact p2_vs_p2 i j hlt hti fi htj fj
lemma pH
 (M:ℕ) (V:W) (hFall:(n₀:ℕ)→n₀ < M→ℕ→W)
 (hFmem : ∀ n₀ (hn:n₀ < M) i₀,i₀ < M→
  E (hFall n₀ hn i₀) (ax (ax (H n₀) V) (ax V V))):
 ∃ FF:W,∀ {n₀ i₀:ℕ} (hn:n₀ < M),i₀ < M → ∀ {tup:W},
  E tup (ax (H (n₀+1)) V)→
  jh V ay FF (H n₀) (H i₀) tup=
   aC (aC (hFall n₀ hn i₀)
    (gK (k:=1) (F:=fun p r=>aC (p 0) (am r))
     (cD (ad 0).wk (bM J)) (fun _=>tup) (H n₀)))
    (aC tup (H 0)):=by
 let tailArgs:(n₀:ℕ)→W→W:=fun n₀ tup=>
  gK (k:=1) (F:=fun p r=>aC (p 0) (am r))
   (cD (ad 0).wk (bM J)) (fun _=>tup) (H n₀)
 have dGf : ∀ n₀:ℕ,ab 2 (fun u=>aC (aC (tail u 0)
  (gK (k:=1) (F:=fun q r=>aC (q 0) (am r))
   (cD (ad 0).wk (bM J)) (fun _=>u 0) (H n₀))) (aC (u 0) (H 0))):=
  fun n₀=>
   let dt0:ab 1 (fun q=>gK (k:=1) (F:=fun p r=>aC (p 0) (am r))
    (cD (ad 0).wk (bM J)) q (H n₀)):=
    qm (k:=1) (F:=fun p r=>aC (p 0) (am r)) (A:=fun _=>H n₀)
     (bm n₀) (cD (ad 0).wk (bM J))
   let dt:ab 2 (fun u=>gK (k:=1) (F:=fun p r=>aC (p 0) (am r))
    (cD (ad 0).wk (bM J)) (fun _=>u 0) (H n₀)):=
    aR.of_iff (dt0.reindex (Fin.cases (0:Fin 3) (fun _=>1)))
     fun _ _ _ u=>by
      dsimp only [Function.comp,Fin.cases_zero]
      exact iff_of_eq (congrArg
       (fun q=>u 0=gK (k:=1) (F:=fun p r=>aC (p 0) (am r))
        (cD (ad 0).wk (bM J)) q (H n₀))
       (funext fun i=>Fin.cases rfl (fun j=>elim0 j) i))
   cD (cD (ad 0).wk dt) (cD J (bm 0))
 let gFun:(n₀:ℕ)→n₀ < M→ℕ→W:=fun n₀ hn i₀=>
  gK (k:=1) (F:=fun p tup=>aC (aC (p 0)
   (gK (k:=1) (F:=fun q r=>aC (q 0) (am r))
    (cD (ad 0).wk (bM J)) (fun _=>tup) (H n₀))) (aC tup (H 0)))
   (dGf n₀) (fun _=>hFall n₀ hn i₀) (ax (H (n₀+1)) V)
 let FF:=ci ((List.range M).attach.flatMap fun n₀=>
  (List.range M).map fun i₀=>
   aP (aP (H n₀.1) (H i₀)) (gFun n₀.1 (List.mem_range.1 n₀.2) i₀))
 have hFF_fn:iS FF:=⟨fun p hp=>by
  obtain ⟨n₀,_,h1⟩:=List.mem_flatMap.1 (bq.1 hp)
  obtain ⟨i₀,_,rfl⟩:=List.mem_map.1 h1;exact ⟨_,_,rfl⟩,
  fun a b1 b2 h1 h2=>by
   obtain ⟨n1,_,m1⟩:=List.mem_flatMap.1 (bq.1 h1)
   obtain ⟨i1,_,e1⟩:=List.mem_map.1 m1
   obtain ⟨n2,_,m2⟩:=List.mem_flatMap.1 (bq.1 h2)
   obtain ⟨i2,_,e2⟩:=List.mem_map.1 m2
   rcases aD e1 with ⟨k1,rfl⟩;rcases aD e2 with ⟨k2,rfl⟩
   rcases aD (k1.trans k2.symm) with ⟨en,ei⟩
   have:n1=n2:=Subtype.ext (aK en)
   subst this;rw [aK ei]⟩
 refine ⟨FF,fun {n₀ i₀} hn hi {tup} htup => ?_⟩
 have happ:aC FF (aP (H n₀) (H i₀))=gFun n₀ hn i₀:=
  fx hFF_fn (bq.2 (List.mem_flatMap.2
   ⟨⟨n₀,List.mem_range.2 hn⟩,List.mem_attach _ _,
    List.mem_map.2 ⟨i₀,List.mem_range.2 hi,rfl⟩⟩))
 have hws:E (tailArgs n₀ tup) (ax (H n₀) V):=
  bD.2 (cC (k:=1) (F:=fun p r=>aC (p 0) (am r))
   (cD (ad 0).wk (bM J)) _ (H n₀) V fun r hr=>by
   obtain ⟨j,hj,rfl⟩:=bl.1 hr
   exact bV (bD.1 htup)
    (show E (H (j+1)) (H (n₀+1)) from cB (by omega)))
 have hx:E (aC tup (H 0)) V:=
  bV (bD.1 htup) (cB (Nat.succ_pos n₀))
 have hvalV:E (aC (aC (hFall n₀ hn i₀) (tailArgs n₀ tup)) (aC tup (H 0))) V:=
  bV (bD.1 (bV (bD.1 (hFmem n₀ hn i₀ hi)) hws)) hx
 have hgapp:aC (gFun n₀ hn i₀) tup=
  aC (aC (hFall n₀ hn i₀) (tailArgs n₀ tup)) (aC tup (H 0)):=
  bw _ _ htup
 unfold jh;rw [happ,hgapp,if_pos hvalV]
lemma kF {V z0 FF ρ a:W}
 (hρ:E ρ (ax O V)) (ha:E a aG):
 dH V z0 FF ρ (fZ a) ↔ ¬ dH V z0 FF ρ a:=
 (bZ hρ ha bK).trans ⟨fun h s=>gy hρ (h s),fun h s=>(h s).elim⟩
lemma mD {V z0 FF ρ a b:W}
 (hρ:E ρ (ax O V)) (ha:E a aG) (hb:E b aG):
 dH V z0 FF ρ (e7 a b)↔dH V z0 FF ρ a∧dH V z0 FF ρ b:=by
 unfold e7;rw [kF hρ (ar ha (aV hb)),bZ hρ ha (aV hb),
  kF hρ hb]
 exact ⟨fun h=>⟨Classical.not_not.1 fun na=>h fun sa=>(na sa).elim,
  Classical.not_not.1 fun nb=>h fun _=>nb⟩,fun ⟨sa,sb⟩ h=>h sa sb⟩
lemma qv {V z0 FF ρ a b:W}
 (hρ:E ρ (ax O V)) (ha:E a aG) (hb:E b aG):
 dH V z0 FF ρ (px a b)↔dH V z0 FF ρ a∨dH V z0 FF ρ b:=by
 unfold px;rw [bZ hρ (aV ha) hb,kF hρ ha]
 exact ⟨fun h=>by by_cases s:dH V z0 FF ρ a;exacts [Or.inl s,Or.inr (h s)],
  fun h na=>h.elim (fun s=>(na s).elim) id⟩
lemma pl {V z0 FF ρ a b:W}
 (hρ:E ρ (ax O V)) (ha:E a aG) (hb:E b aG):
 dH V z0 FF ρ (j9 a b)↔(dH V z0 FF ρ a↔dH V z0 FF ρ b):=by
 unfold j9;rw [mD hρ (ar ha hb) (ar hb ha),bZ hρ ha hb,
  bZ hρ hb ha];exact ⟨fun ⟨h1,h2⟩=>⟨h1,h2⟩,fun h=>⟨h.1,h.2⟩⟩
lemma n5 {V z0 FF ρ v a:W}
 (hρ:E ρ (ax O V)) (hv:E v O) (ha:E a aG):
 dH V z0 FF ρ (ka v a) ↔ ∃ d,E d V∧dH V z0 FF (bI ρ v d) a:=by
 unfold ka;rw [kF hρ (aB hv (aV ha)),cH hρ hv (aV ha)]
 exact ⟨fun h=>Classical.not_not.1 fun hn=>h fun d hd=>
  (kF (aL hρ hd) ha).2 fun s=>hn ⟨d,hd,s⟩,
  fun ⟨d,hd,s⟩ h=>(kF (aL hρ hd) ha).1 (h d hd) s⟩
lemma mR {V FF φ ρ:W}
 (hφ:E φ gv) (hρ:E ρ (ax O V)):
 dH V ay FF ρ φ↔dH V ay ay ρ φ:=by
 let hP:aR 3 (fun u => ∀ r,E r (ax O (tail u 0))→
  (dH (tail u 0) ay (tail u 1) r (u 0)↔
   dH (tail u 0) ay ay r (u 0))):=
  cq ((au J (gd aS (ad 0).wk.wk)).imp
   ((oA (ad 0).wk.wk dS (ad 1).wk.wk J J.wk).iff
    (oA (ad 0).wk.wk dS dS J J.wk)))
 let S:=eV (k:=2) (P:=fun p z => ∀ r,E r (ax O (p 0))→
  (dH (p 0) ay (p 1) r z↔dH (p 0) ay ay r z)) hP ![V,FF] aG
 have ms:=af (k:=2) (P:=fun p z => ∀ r,E r (ax O (p 0))→
  (dH (p 0) ay (p 1) r z↔dH (p 0) ay ay r z)) hP ![V,FF] aG
 have hcl : ∀ z,dG S z→E z S:=by
  rintro z (rfl | ⟨a,b,ha,hb,rfl⟩ | ⟨v,a,hv,ha,rfl⟩ |
   ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩)
  · exact (ms _).2 ⟨bK,fun _ hr=>
     ⟨fun s=>(gy hr s).elim,fun s=>(gy hr s).elim⟩⟩
  · obtain ⟨haf,ia⟩:=(ms a).1 ha;obtain ⟨hbf,ib⟩:=(ms b).1 hb
    exact (ms _).2 ⟨ar haf hbf,fun r hr=>
     (bZ hr haf hbf).trans ((imp_congr (ia r hr) (ib r hr)).trans
      (bZ hr haf hbf).symm)⟩
  · obtain ⟨haf,ia⟩:=(ms a).1 ha
    exact (ms _).2 ⟨aB hv haf,fun r hr=>
     (cH hr hv haf).trans ((forall_congr' fun d=>imp_congr_right fun hd=>
      ia _ (aL hr hd)).trans (cH hr hv haf).symm)⟩
  · exact (ms _).2 ⟨bS ha hb,fun _ hr=>
     (ji hr ha hb).trans (ji hr ha hb).symm⟩
  · exact (ms _).2 ⟨ai ha hb,fun _ hr=>
     (d4 hr ha hb).trans (d4 hr ha hb).symm⟩
 exact ((ms φ).1 (((af (k:=0) (P:=fun _ w => ∀ S,E S (bA aG)→
  (∀ u,dG S u→E u S)→E w S)
  iX (default:Fin 0→W) aG φ).1 hφ).2 S
  (aZ.2 fun z hz=>((ms z).1 hz).1) hcl)).2 ρ hρ
lemma fH {α FF:W}
 (hlim:lz α) (hωα:E O α):
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ (be (fw extensionalityAx)))∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ (be (fw pairingAx)))∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ (be (fw unionAx)))∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ (be (fw powersetAx)))∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ (be (fw foundationAx)))∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ lV)∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ lg)∧
 (∀ ρ,E ρ (ax O (bb α))→dH (bb α) ay FF ρ mA)∧
 (∀ n i,E n O→E i O → ∀ ρ,E ρ (ax O (bb α))→
  dH (bb α) ay FF ρ (lW n i)):=by
 let V:=bb α
 obtain ⟨heV,hωV,htrV,hprV,hsuV,hpwV,_,hinsV,_⟩:=lh hlim hωα
 have om:=ac (W:=W)
 have s2:=fun {r:W} (hr:E r (ax O V)) {u:W} (hu:E u O)=>
  bV (bD.1 hr) hu
 have sNot:=fun {r a} (hr:E r (ax O V)) (ha:E a aG)=>
  kF (z0:=ay) (FF:=FF) hr ha
 have sAnd:=fun {r a b} (hr:E r (ax O V)) (ha:E a aG) (hb:E b aG)=>
  mD (z0:=ay) (FF:=FF) hr ha hb
 have sOr:=fun {r a b} (hr:E r (ax O V)) (ha:E a aG) (hb:E b aG)=>
  qv (z0:=ay) (FF:=FF) hr ha hb
 have sIff:=fun {r a b} (hr:E r (ax O V)) (ha:E a aG) (hb:E b aG)=>
  pl (z0:=ay) (FF:=FF) hr ha hb
 have sEx:=fun {r v a} (hr:E r (ax O V)) (hv:E v O) (ha:E a aG)=>
  n5 (z0:=ay) (FF:=FF) hr hv ha
 have set_indep:=fun {φ r} (hφ:E φ gv) (hr:E r (ax O V))=>
  mR (V:=V) (FF:=FF) hφ hr
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun n i hn hi => ?_⟩
 ·
  intro ρ hρ;rw [set_indep (fP _) hρ,g3 _ hρ]
  intro a ha b hb h;exact bX fun z=>
   ⟨fun hza=>byContradiction fun hnb=>
    (h z (htrV z a hza ha)) fun h1 _=>hnb (h1 hza),
    fun hzb=>byContradiction fun hna=>
     (h z (htrV z b hzb hb)) fun _ h2=>hna (h2 hzb)⟩
 ·
  intro ρ hρ;rw [set_indep (fP _) hρ,g3 _ hρ]
  intro a ha b hb hne;refine hne (js a b) (hprV a b ha hb) fun z _ => ?_
  have mp:E z (js a b)↔z=a∨z=b:=cv
  exact fun h1=>h1 (fun hz hna=>(mp.1 hz).elim (fun e=>(hna e).elim) id)
   (fun hor=>mp.2 (by by_cases ea:z=a;exacts [Or.inl ea,Or.inr (hor ea)]))
 ·
  intro ρ hρ;rw [set_indep (fP _) hρ,g3 _ hρ]
  intro a ha hne;refine hne (d6 a) (hsuV a ha) fun z _ h1=>h1
   (fun hz hall=>let ⟨y,hy,hzy⟩:=bG.1 hz
    hall y (htrV y a hy ha) fun h2=>h2 hy hzy)
   (fun hex=>bG.2 (byContradiction fun hn=>
    hex fun y _ hnn=>hnn fun hy hzy=>hn ⟨y,hy,hzy⟩))
 ·
  intro ρ hρ;rw [set_indep (fP _) hρ,g3 _ hρ]
  intro a ha hne;refine hne (bA a) (hpwV a ha) fun u hu h1=>h1
   (fun hup z _ hzu=>aZ.1 hup z hzu)
   (fun hsub=>aZ.2 fun z hzu=>hsub z (htrV z u hzu hu) hzu)
 ·
  intro ρ hρ;rw [set_indep (fP _) hρ,g3 _ hρ]
  intro a ha hne hall
  have hex : ∃ x,E x a:=byContradiction fun hn=>hne fun x _ hx=>hn ⟨x,hx⟩
  obtain ⟨m,hm,hmin⟩:=eZ a hex
  exact hall m (htrV m a hm ha) fun h1=>h1 hm fun hnex=>
   hnex fun z _ hnn=>hnn fun hzm hza=>hmin z hzm hza
 ·
  have hzu:=ar (cc (om 2)) (bS (om 2) (om 0))
  intro ρ hρ
  refine (sEx hρ (om 0) (bL (cc (om 0)) (aB (om 2) hzu))).2
   ⟨ay,heV,(sAnd (aL hρ heV) (cc (om 0)) (aB (om 2) hzu)).2
   ⟨(jj (aL hρ heV) (om 0)).2 (by rw [aq (om 0),if_pos rfl]),
    (cH (aL hρ heV) (om 2) hzu).2 fun d hd=>(bZ (aL
     (aL hρ heV) hd) (cc (om 2)) (bS (om 2) (om 0))).2 fun hz=>by
     have ed:=(jj (aL (aL hρ heV) hd) (om 2)).1 hz
     refine (ji (aL (aL hρ heV) hd) (om 2) (om 0)).2 (ed.trans ?_)
     rw [aq (om 0),if_neg (fun e=>by have:=aK e;omega),
      aq (om 0),if_pos rfl]⟩⟩
 ·
  have hze:=ar (cc (om 2)) (aV (ai (om 0) (om 2)))
  intro ρ hρ;refine (cH hρ (om 0) (aB (om 2) hze)).2 fun z hz=>
   (cH (aL hρ hz) (om 2) hze).2 fun d hd=>by
    have h2:=aL (v:=H 2) (aL (v:=H 0) hρ hz) hd
    refine (bZ h2 (cc (om 2)) (aV (ai (om 0) (om 2)))).2 fun h0=>
     (sNot h2 (ai (om 0) (om 2))).2 fun hm => ?_
    have ed:aC (bI (bI ρ (H 0) z) (H 2) d) (H 2)=ay:=
     (jj h2 (om 2)).1 h0
    have em:E (aC (bI (bI ρ (H 0) z) (H 2) d) (H 0))
     (aC (bI (bI ρ (H 0) z) (H 2) d) (H 2)):=
     (d4 h2 (om 0) (om 2)).1 hm
    rw [ed] at em;exact aJ _ em
 ·
  have fsc6:=fc (ai (om 6) (om 4))
   (kT (ai (om 6) (om 2)) (bS (om 6) (om 2)))
  have fsc4:=bL (ai (om 4) (om 0)) (aB (om 6) fsc6)
  have fsc2:=ar (ai (om 2) (om 0)) (dk (om 4) fsc4)
  have fz2:=ar (cc (om 2)) (ai (om 2) (om 0))
  intro ρ hρ;refine (sEx hρ (om 0) (bL (aB (om 2) fz2) (aB (om 2) fsc2))).2
   ⟨O,hωV,?_⟩
  have h1:=aL (v:=H 0) hρ hωV
  refine (sAnd h1 (aB (om 2) fz2) (aB (om 2) fsc2)).2
   ⟨(cH h1 (om 2) fz2).2 fun d hd=>by
    have h2:=aL (v:=H 2) h1 hd
    refine (bZ h2 (cc (om 2)) (ai (om 2) (om 0))).2 fun h0=>
     (d4 h2 (om 2) (om 0)).2 ?_
    rw [(jj h2 (om 2)).1 h0,aq (om 0),
     if_neg (fun e=>by have:=aK e;omega),aq (om 0),if_pos rfl]
    exact bt,
   (cH h1 (om 2) fsc2).2 fun x hx=>by
    have h2:=aL (v:=H 2) h1 hx
    refine (bZ h2 (ai (om 2) (om 0)) (dk (om 4) fsc4)).2 fun hxo => ?_
    have hxo':E x O:=by
     have:=(d4 h2 (om 2) (om 0)).1 hxo
     rwa [aq (om 2),if_pos rfl,aq (om 0),
      if_neg (fun e=>by have:=aK e;omega),
      aq (om 0),if_pos rfl] at this
    have hsV:E (am x) V:=htrV _ _ (ae hxo') hωV
    refine (sEx h2 (om 4) fsc4).2 ⟨am x,hsV,?_⟩
    have h3:=aL (v:=H 4) h2 hsV
    refine (sAnd h3 (ai (om 4) (om 0)) (aB (om 6) fsc6)).2
     ⟨(d4 h3 (om 4) (om 0)).2 (by
      rw [aq (om 4),if_pos rfl,aq (om 0),
       if_neg (fun e=>by have:=aK e;omega),aq (om 0),
       if_neg (fun e=>by have:=aK e;omega),aq (om 0),if_pos rfl]
      exact ae hxo'),
     (cH h3 (om 6) fsc6).2 fun u hu=>by
      have h4:=aL (v:=H 6) h3 hu
      rw [sIff h4 (ai (om 6) (om 4)) (kT (ai (om 6) (om 2))
       (bS (om 6) (om 2))),
       sOr h4 (ai (om 6) (om 2)) (bS (om 6) (om 2)),
       d4 h4 (om 6) (om 4),d4 h4 (om 6) (om 2),ji h4 (om 6) (om 2)]
      let r3:=bI (bI (bI ρ (H 0) O) (H 2) x)
       (H 4) (am x)
      have e6:aC (bI r3 (H 6) u) (H 6)=u:=by
       rw [aq (om 6),if_pos rfl]
      have e4:aC (bI r3 (H 6) u) (H 4)=am x:=by
       rw [aq (om 4),if_neg (fun e=>by have:=aK e;omega),
        aq (om 4),if_pos rfl]
      have e2:aC (bI r3 (H 6) u) (H 2)=x:=by
       rw [aq (om 2),if_neg (fun e=>by have:=aK e;omega),
        aq (om 2),if_neg (fun e=>by have:=aK e;omega),
        aq (om 2),if_pos rfl]
      rw [e6,e4,e2];exact ap⟩⟩
 ·
  have po:=fun m=>cF (cY hn m)
  have hg:=eM hn (om 0)
  have ff0:=bB hn hi hg (po 0);have ff1:=bB hn hi hg (po 1)
  have fu1:=aB (po 1) (ar ff1 (bS (po 1) (po 0)))
  have hex0:=dk (po 0) (bL ff0 fu1)
  have hbody:=aB (om 0) hex0
  refine (iP hn hbody).2 fun ρ hρ=>(cH hρ (om 0) hex0).2 fun x hx => ?_
  let ρ1:=bI ρ (H 0) x;have h1:=aL (v:=H 0) hρ hx
  let val:=jh V ay FF n i (cV ρ1 n (dN n (H 0)))
  have hvalV:E val V:=by unfold val jh;split_ifs with h;exacts [h,heV]
  have ca_eq : ∀ {ρ':W} (h':E ρ' (ax O V)) (v:ℕ) {d:W} (hd:E d V),
   cV (bI ρ' (cI n v) d) n (dN n (H 0))=
    cV ρ' n (dN n (H 0)):=fun {_} h' v {_} hd=>
   jQ (f4 (aL (v:=cI n v) h' hd) hg).1
    (f4 h' hg).1 rfl fun r hr=>by
     rw [cV,cV,
      bw (k:=2) (F:=fun p u=>aC (p 0) (aC (p 1) u))
       (cD (ad 0).wk (cD (ad 1).wk J)) _ hr,
      bw (k:=2) (F:=fun p u=>aC (p 0) (aC (p 1) u))
       (cD (ad 0).wk (cD (ad 1).wk J)) _ hr]
     dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
     rw [aq (bV hg hr),if_neg]
     rw [lf hr];split_ifs
     · have h0:(H 0:W)=bh ay:=jL.symm
       have he:E (ay:W) (am (am n)):=
        (cg iT (aw (ae (ae hn)))).resolve_right
         fun h=>h.elim (fun e=>eH _ e.symm) (aJ _)
       rw [h0];exact j2 hn he v
     · have ro:=de.1 r _ hr (ae hn)
       have hle:=cN (aw ro)
        (aw (ae hn)) hr
       exact j2 hn (ap.2 hle) v
  refine (sEx h1 (po 0) (bL ff0 fu1)).2 ⟨val,hvalV,?_⟩
  have h2:=aL (v:=cI n 0) h1 hvalV
  refine (sAnd h2 ff0 fu1).2 ⟨(gP h2 hn hi hg (po 0)).2 (by
   rw [aq (po 0),if_pos rfl,
    jQ (f4 h2 hg).1 (f4 h1 hg).1 rfl fun r hr=>by
     have:=congrArg (fun f=>aC f r) (ca_eq h1 0 hvalV)
     exact this]),
   (cH h2 (po 1) (ar ff1 (bS (po 1) (po 0)))).2 fun y2 hy2=>by
    have h3:=aL (v:=cI n 1) h2 hy2
    refine (bZ h3 ff1 (bS (po 1) (po 0))).2 fun hf=>
     (ji h3 (po 1) (po 0)).2 ?_
    have ey:=(gP h3 hn hi hg (po 1)).1 hf
    rw [aq (po 0),if_neg (iw hn (by omega)),
     aq (po 0),if_pos rfl]
    refine ey.trans ?_
    have c3:cV (bI (bI ρ1 (cI n 0) val) (cI n 1) y2) n
     (dN n (H 0))=cV ρ1 n (dN n (H 0)):=by
     exact (ca_eq h2 1 hy2).trans (ca_eq h1 0 hvalV)
    rw [c3]⟩
lemma ol (n₀:ℕ)
 {V FF ρ z:W}
 (hfa:(∀ f,E f V→((∀ s,E s V→E s f → ∀ u,E u V→E u s→E u z)∧
  ∃ s,E s V∧E s f) → ∃ m,E m V∧E m f∧
  ∀ s,E s V→E s f→(∀ u,E u V→E u s→E u m)→s=m)↔bN z)
 (hρ:E ρ (ax O V)) (hz:E z V) (hzf:bN z):
 dH V ay FF (bI ρ (cI (H n₀) 0) z) (gV (H n₀)):=by
 have om:=ac (W:=W)
 have hn:=om n₀
 have po : ∀ m,E (cI (H n₀:W) m) O:=
  fun m=>cF (cY hn m)
 have pne : ∀ {a b:ℕ},a≠b→cI (H n₀:W) a≠cI (H n₀) b:=
  fun h=>iw hn h
 have p0ne : ∀ m:ℕ,(H 0:W)≠cI (H n₀) m:=fun m=>by
  have hlt:E (ay:W) (H (n₀+2)):=cB (Nat.succ_pos (n₀+1))
  have hne:=j2 hn hlt m
  rwa [jL] at hne
 have hz1:=aL (v:=cI (H n₀) 0) hρ hz
 have f3:=ar (ai (po 3) (po 2)) (ai (po 3) (po 0))
 have f2:=ar (ai (po 2) (po 1)) (aB (po 3) f3)
 have fa1:=aB (po 2) f2
 have fa2:=dk (po 2) (ai (po 2) (po 1))
 have fsub:=aB (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))
 have fm3:=ar (ai (po 3) (po 1)) (ar fsub (bS (po 3) (po 2)))
 have fm2:=bL (ai (po 2) (po 1)) (aB (po 3) fm3)
 refine (cH hz1 (po 1) (ar (bL fa1 fa2) (dk (po 2) fm2))).2 fun f hf => ?_
 have h2:=aL (v:=cI (H n₀) 1) hz1 hf
 refine (bZ h2 (bL fa1 fa2) (dk (po 2) fm2)).2 fun hfp => ?_
 obtain ⟨hsubf,hnef⟩:=(mD h2 fa1 fa2).1 hfp
 obtain ⟨s0,hs0V,hs0m⟩:=(n5 h2 (po 2) (ai (po 2) (po 1))).1 hnef
 have hs0f:E s0 f:=by
  have hs:=(d4 (aL (v:=cI (H n₀) 2) h2 hs0V) (po 2) (po 1)).1 hs0m
  rwa [aq (po 2),if_pos rfl,aq (po 1),if_neg (pne (by omega)),
   aq (po 1),if_pos rfl] at hs
 obtain ⟨m,hmV,hmf,hmin⟩:=hfa.2 hzf f hf ⟨fun s hsV hsf u huV hus=>by
  have h3:=aL (v:=cI (H n₀) 2) h2 hsV
  have h4:=aL (v:=cI (H n₀) 3) h3 huV
  have hm1:=(bZ h3 (ai (po 2) (po 1)) (aB (po 3) f3)).1
   ((cH h2 (po 2) f2).1 hsubf s hsV) ((d4 h3 (po 2) (po 1)).2 (by
    rwa [aq (po 2),if_pos rfl,aq (po 1),if_neg (pne (by omega)),
     aq (po 1),if_pos rfl]))
  have hm2:=(d4 h4 (po 3) (po 0)).1
   ((bZ h4 (ai (po 3) (po 2)) (ai (po 3) (po 0))).1
    ((cH h3 (po 3) f3).1 hm1 u huV) ((d4 h4 (po 3) (po 2)).2 (by
     rwa [aq (po 3),if_pos rfl,aq (po 2),if_neg (pne (by omega)),
      aq (po 2),if_pos rfl])))
  rwa [aq (po 3),if_pos rfl,aq (po 0),if_neg (pne (by omega)),
   aq (po 0),if_neg (pne (by omega)),aq (po 0),if_neg (pne (by omega)),
   aq (po 0),if_pos rfl] at hm2,s0,hs0V,hs0f⟩
 refine (n5 h2 (po 2) fm2).2 ⟨m,hmV,?_⟩
 have h3:=aL (v:=cI (H n₀) 2) h2 hmV
 refine (mD h3 (ai (po 2) (po 1)) (aB (po 3) fm3)).2
  ⟨(d4 h3 (po 2) (po 1)).2 (by
   rwa [aq (po 2),if_pos rfl,aq (po 1),if_neg (pne (by omega)),
    aq (po 1),if_pos rfl]),
  (cH h3 (po 3) fm3).2 fun s hsV => ?_⟩
 have h4:=aL (v:=cI (H n₀) 3) h3 hsV
 refine (bZ h4 (ai (po 3) (po 1)) (ar fsub (bS (po 3) (po 2)))).2
  fun hsf0=>(bZ h4 fsub (bS (po 3) (po 2))).2 fun hsm0=>
   (ji h4 (po 3) (po 2)).2 ?_
 have hsf:E s f:=by
  have hs:=(d4 h4 (po 3) (po 1)).1 hsf0
  rwa [aq (po 3),if_pos rfl,aq (po 1),if_neg (pne (by omega)),
   aq (po 1),if_neg (pne (by omega)),aq (po 1),if_pos rfl] at hs
 rw [aq (po 3),if_pos rfl,aq (po 2),if_neg (pne (by omega)),
  aq (po 2),if_pos rfl]
 refine hmin s hsV hsf fun u huV hus => ?_
 have h5:=aL (v:=H 0) h4 huV
 have hu:=(d4 h5 (om 0) (po 2)).1
  ((bZ h5 (ai (om 0) (po 3)) (ai (om 0) (po 2))).1
   ((cH h4 (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))).1
    hsm0 u huV) ((d4 h5 (om 0) (po 3)).2 (by
     rwa [aq (om 0),if_pos rfl,aq (po 3),if_neg (p0ne 3).symm,
      aq (po 3),if_pos rfl])))
 rwa [aq (om 0),if_pos rfl,aq (po 2),if_neg (p0ne 2).symm,
  aq (po 2),if_neg (pne (by omega)),aq (po 2),if_pos rfl] at hu
lemma m4 (M:ℕ):
 ¬ cX (ls (H M):W) cr:=by
 let decFml:ℕ→ℕ→Option bk:=fun n₀ i₀=>
  if h : ∃ φ:bk,it φ=i₀∧d5 (H n₀:W) (be φ)
  then some (choose h) else none
 have decFml_spec : ∀ {n₀ i₀ φ},decFml n₀ i₀=some φ→
  it φ=i₀∧d5 (H n₀:W) (be φ):=fun {n₀ i₀ φ} he=>by
  dsimp only [decFml] at he;split_ifs at he with h
  · cases he;exact choose_spec h
 have decFml_of : ∀ {n₀:ℕ} {x:W},n₀ < M→d5 (H n₀) x→
  E (bu x) (H M) → ∃ i₀ φ,i₀ < M∧x=be φ∧decFml n₀ i₀=some φ:=
  fun _ hx hlt=>by
   obtain ⟨φ,rfl,hc⟩:=mM M hx.1 hlt
   have hex : ∃ ψ:bk,it ψ=it φ∧
    d5 (H _:W) (be ψ):=⟨φ,rfl,hx⟩
   have heq:decFml _ (it φ)=some (choose hex):=dif_pos hex
   have hch:=ph (W:=W) (choose_spec hex).1
   exact ⟨it φ,φ,hc,rfl,heq.trans (congrArg some hch)⟩
 let wit1:bk→bk:=fun φ => .all 2 (.imp φ .falsum)
 let witNe:bk→bk:=fun φ => .all 2 (.imp φ (.eq 2 (cS φ+3)))
 let L0:List bk:=(List.range M).flatMap fun n₀=>(List.range M).flatMap fun i₀=>
  match decFml n₀ i₀ with
  | some φ=>[wit1 φ,witNe φ]
  | none=>[]
 obtain ⟨α,seq,hlim,hωα,_,hseqP,hvα,_,hwit⟩:=md (W:=W) L0
 let V:=bb α
 obtain ⟨heV,hωV,htrV,hprV,hsuV,hpwV,hbuV,hinsV,hsubV⟩:=lh hlim hωα
 obtain ⟨R,hwo,hrk⟩:=mc V
 have fin_abs : ∀ z,E z V→
  ((∀ f,E f V→((∀ s,E s V→E s f → ∀ u,E u V→E u s→E u z)∧
   ∃ s,E s V∧E s f) → ∃ m,E m V∧E m f∧
   ∀ s,E s V→E s f→(∀ u,E u V→E u s→E u m)→s=m)↔bN z):=
  fun z hz=>⟨fun h f ⟨hsub,s0,hs0⟩=>by
   have hfV:E f V:=hsubV f (bA z) (hpwV z hz)
    fun s hs=>aZ.2 (hsub s hs)
   obtain ⟨m,_,hmf,hmin⟩:=h f hfV
    ⟨fun s _ hsf u _ hus=>hsub s hsf u hus,s0,htrV s0 f hs0 hfV,hs0⟩
   exact ⟨m,hmf,fun s hsf hsm=>hmin s (htrV s f hsf hfV) hsf fun u _=>hsm u⟩,
   fun h f hfV ⟨hsub,s0,_,hs0⟩=>by
    obtain ⟨m,hmf,hmin⟩:=h f ⟨fun s hs u hu=>
     hsub s (htrV s f hs ‹_›) hs u (htrV u s hu (htrV s f hs ‹_›)) hu,s0,hs0⟩
    exact ⟨m,htrV m f hmf ‹_›,hmf,fun s _ hsf hsm=>
     hmin s hsf fun u hu=>hsm u (htrV u s hu (htrV s f hsf ‹_›)) hu⟩⟩
 let relSet:(n₀ i₀:ℕ)→W:=fun n₀ i₀=>
  match decFml n₀ i₀ with
  | none=>ay
  | some φ=>
   eV (k:=1) (P:=fun p tup=>
    c7 (p 0) (fun k=>aC (gK (k:=1)
     (F:=fun q m=>if ∃ r,E r (H (n₀+2))∧m=bh r
      then aC (q 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
       ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>m))
      else ay) (ie n₀) (fun _=>tup) O) (H k)) φ)
    (pk n₀ φ) (fun _=>V) (ax (H (n₀+2)) V)
 have mem_relSet : ∀ {n₀ i₀ φ} (hd:decFml n₀ i₀=some φ) {x y ws:W}
  (hx:E x V) (hy:E y V) (hws:E ws (ax (H n₀) V)) {ρ:W}
  (hρ:E ρ (ax O V)) (hρ0:aC ρ (H 0)=x) (hρ2:aC ρ (H 2)=y)
  (hρw : ∀ j < n₀,aC ρ (H (2 * (j+2)))=aC ws (H j)),
  E (iy n₀ x y ws) (relSet n₀ i₀)↔dH V ay ay ρ (be φ):=by
  intro n₀ i₀ φ hd x y ws hx hy hws ρ hρ hρ0 hρ2 hρw
  dsimp only [relSet];rw [hd];dsimp only
  rw [af]
  have hc:=pF hx hy hws
  obtain ⟨c0,c1,cj⟩:=pE n₀ x y ws
  have dbl_half : ∀ m < n₀+2,
   jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
    ((au J aS).and (cW (dK J) (ad 0).wk))
    (fun _=>H (2 * m))=H m:=fun m _=>
   kR (W:=W) (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
    ((au J aS).and (cW (dK J) (ad 0).wk))
    (fun _=>H (2 * m)) ⟨ac m,b8 m⟩ fun z h=>by
    obtain ⟨hz,ez⟩:=h
    rcases cg (aw hz) (aw (ac m)) with
     h | e | h
    · have dl:=aO (bR (ac m))
       (cE hz hz (ac m) h)
       (dF hz (ac m) (ac m) h)
      exact (b7 _ ((ez.trans (b8 m).symm) ▸ dl)).elim
    · exact e
    · have dl:=aO (bR hz)
       (cE (ac m) (ac m) hz h)
       (dF (ac m) hz hz h)
      exact (b7 _ ((ez.trans (b8 m).symm).symm ▸ dl)).elim
  let ρ1:=gK (k:=1)
   (F:=fun q m=>if ∃ r,E r (H (n₀+2))∧m=bh r
    then aC (q 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
     ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>m))
    else ay) (ie n₀) (fun _=>iy n₀ x y ws) O
  have hρ1:E ρ1 (ax O V):=bD.2
   (cC (ie n₀) _ O V
   fun m _=>by
    split_ifs with hex
    · obtain ⟨r,hr,rfl⟩:=hex
      change E r (H (n₀+2)) at hr
      obtain ⟨j,hj,rfl⟩:=bl.1 hr
      rw [b8,dbl_half j hj]
      exact bV (bD.1 hc) (cB hj)
    · exact heV)
  have hco:dH V ay ay ρ1 (be φ)↔dH V ay ay ρ (be φ):=
   gz (aU φ) hρ1 hρ fun u hu=>by
    obtain ⟨r,hr0,rfl⟩:=((decFml_spec hd).2.2.2 u).1 hu
    have hr:E r (H (n₀+2)):=hr0
    obtain ⟨j,hj,rfl⟩:=bl.1 hr
    rw [bw (k:=1) (F:=fun q m=>if ∃ r,E r (H (n₀+2))∧m=bh r
     then aC (q 0) (jp (k:=1) (P:=fun z r=>E r O∧bh r=z 0)
      ((au J aS).and (cW (dK J) (ad 0).wk)) (fun _=>m))
     else ay) (ie n₀) _ (bR (ac j)),
     if_pos ⟨H j,hr,rfl⟩,b8,dbl_half j hj]
    match j with
    | 0=>exact c0.trans hρ0.symm
    | 1=>exact c1.trans hρ2.symm
    | s+2=>exact (cj s (by omega)).trans (hρw s (by omega)).symm
  exact (and_iff_right hc).trans ((g3 φ hρ1).symm.trans hco)
 have build_n:=fun (n₀:ℕ) (_:n₀ < M)=>
  ok M n₀ (relSet n₀) hwo heV hinsV
 let hFall:(n₀:ℕ)→n₀ < M→ℕ→W:=fun n₀ hn=>choose (build_n n₀ hn)
 let tailArgs:(n₀:ℕ)→W→W:=fun n₀ tup=>
  gK (k:=1) (F:=fun p r=>aC (p 0) (am r))
   (cD (ad 0).wk (bM J)) (fun _=>tup) (H n₀)
 obtain ⟨FF,evalFF_eq⟩:=pH M V hFall
  (fun n₀ hn i₀ hi=>((choose_spec (build_n n₀ hn)).1 i₀ hi).1)
 have kpr_lt : ∀ {a b c:W},E a jC→E b jC→E c O→
  E (bu (aP a b)) c→E (bu a) c∧E (bu b) c:=fun ha hb hc h=>
  ⟨aO hc (gH ha hb) h,
   aO hc (cK ha hb) h⟩
 have fFunc_lt : ∀ {n i g u c:W},E n O→E i O→
  bs g (am n) O→E u O→E c O→
  E (bu (dd n i g u)) c→E (bu n) c∧E (bu i) c:=fun hn hi hg hu hc h=>by
  have hgh:=nL hg (aN (ae hn)) fun _ hb=>aN hb
  have h1:=(kpr_lt (aN (ac 6))
   (bx (bx (aN hn) (aN hi))
    (bx hgh (aN hu))) hc h).2
  have h2:=(kpr_lt (bx (aN hn) (aN hi))
   (bx hgh (aN hu)) hc h1).1
  exact kpr_lt (aN hn) (aN hi) hc h2
 have sub_lt : ∀ {a b c:W},E a aG→E b aG→E c O→
  (E (bu a) (bu b)∨bu a=bu b)→E (bu b) c→E (bu a) c:=
  fun _ _ hc hle h=>hle.elim (fun h'=>aO hc h' h) (fun e=>e.symm ▸ h)
 have il : ∀ {a b c:W},E a aG→E b aG→E c O→E (bu (bz a b)) c→
  E (bu a) c:=fun ha hb hc=>aO hc (iN ha hb)
 have ir : ∀ {a b c:W},E a aG→E b aG→E c O→E (bu (bz a b)) c→
  E (bu b) c:=fun ha hb hc=>aO hc (im ha hb)
 have al : ∀ {v a c:W},E v O→E a aG→E c O→E (bu (bJ v a)) c→
  E (bu a) c:=fun hv ha hc=>aO hc (jS hv ha)
 have hMo:=ac (W:=W) M
 have sNot:=fun {ρ a} (hρ:E ρ (ax O V)) (ha:E a aG)=>
  kF (z0:=ay) (FF:=FF) hρ ha
 have sAnd:=fun {ρ a b} (hρ:E ρ (ax O V)) (ha:E a aG) (hb:E b aG)=>
  mD (z0:=ay) (FF:=FF) hρ ha hb
 have sIff:=fun {ρ a b} (hρ:E ρ (ax O V)) (ha:E a aG) (hb:E b aG)=>
  pl (z0:=ay) (FF:=FF) hρ ha hb
 have sEx:=fun {ρ v a} (hρ:E ρ (ax O V)) (hv:E v O) (ha:E a aG)=>
  n5 (z0:=ay) (FF:=FF) hρ hv ha
 have set_indep:=fun {φ ρ} (hφ:E φ gv) (hρ:E ρ (ax O V))=>
  mR (V:=V) (FF:=FF) hφ hρ
 let wsOf:ℕ→W→W:=fun n₀ ρ=>
  gK (k:=1) (F:=fun p r=>aC (p 0) (bh (am (am r))))
   (cD (ad 0).wk (dK (bM (bM J)))) (fun _=>ρ) (H n₀)
 have wsOf_mem : ∀ n₀ {ρ},E ρ (ax O V)→E (wsOf n₀ ρ) (ax (H n₀) V):=
  fun n₀ {ρ} hρ=>bD.2 (cC (k:=1)
   (F:=fun p r=>aC (p 0) (bh (am (am r))))
   (cD (ad 0).wk (dK (bM (bM J)))) (fun _=>ρ) (H n₀) V fun r hr=>
   bV (bD.1 hρ)
    (bR (ae (ae
     (de.1 r _ hr (ac n₀))))))
 have wsOf_app : ∀ n₀ ρ {j:ℕ},j < n₀→
  aC (wsOf n₀ ρ) (H j)=aC ρ (H (2 * (j+2))):=fun n₀ ρ {j} hj=>by
  rw [bw (k:=1) (F:=fun p r=>aC (p 0) (bh (am (am r))))
   (cD (ad 0).wk (dK (bM (bM J)))) (fun _=>ρ) (cB hj)]
  congr 1;exact b8 (j+2)
 have eval_fArgs : ∀ {n₀ i₀:ℕ} (hn:n₀ < M) (hi:i₀ < M) {ρ:W}
  (hρ:E ρ (ax O V)),
  jh V ay FF (H n₀) (H i₀) (cV ρ (H n₀)
   (dN (H n₀) (H 0)))=
   aC (aC (hFall n₀ hn i₀) (wsOf n₀ ρ)) (aC ρ (H 0)):=by
  intro n₀ i₀ hn hi ρ hρ
  have hg:=eM (ac (W:=W) n₀) (ac 0)
  have hca:E (cV ρ (H n₀) (dN (H n₀) (H 0)))
   (ax (H (n₀+1)) V):=bD.2 (f4 hρ hg)
  rw [evalFF_eq hn hi hca]
  have h0lt:E (H 0:W) (am (H n₀)):=cB (Nat.succ_pos n₀)
  have h0:aC (cV ρ (H n₀) (dN (H n₀) (H 0))) (H 0)=
   aC ρ (H 0):=by
   rw [cV,bw (k:=2) (F:=fun p r=>aC (p 0) (aC (p 1) r))
    (cD (ad 0).wk (cD (ad 1).wk J)) _ h0lt]
   dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
   have e00:(H 0:W)=ay:=rfl
   rw [lf h0lt,if_pos e00]
  have htl:tailArgs n₀ (cV ρ (H n₀) (dN (H n₀) (H 0)))=
   wsOf n₀ ρ:=
   jQ (dy (k:=1) (F:=fun p r=>aC (p 0) (am r))
    (cD (ad 0).wk (bM J)) _ (H n₀))
    (dy (k:=1) (F:=fun p r=>aC (p 0) (bh (am (am r))))
     (cD (ad 0).wk (dK (bM (bM J)))) _ (H n₀)) rfl fun r hr=>by
   obtain ⟨j,hj,rfl⟩:=bl.1 hr
   have hj1:E (am (H j):W) (am (H n₀)):=
    cB (Nat.succ_lt_succ hj)
   rw [bw (k:=1) (F:=fun p r=>aC (p 0) (am r))
    (cD (ad 0).wk (bM J)) _ hr,
    bw (k:=1) (F:=fun p r=>aC (p 0) (bh (am (am r))))
     (cD (ad 0).wk (dK (bM (bM J)))) _ hr,
    cV,bw (k:=2) (F:=fun p r=>aC (p 0) (aC (p 1) r))
     (cD (ad 0).wk (cD (ad 1).wk J)) _ hj1]
   dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
   rw [lf hj1,if_neg (eH _)]
  rw [h0];exact congrArg (fun t=>aC (aC (hFall n₀ hn i₀) t) (aC ρ (H 0))) htl
 have wsOf_upd02 : ∀ n₀ {ρ v d},(v=(H 0:W)∨v=H 2)→
  wsOf n₀ (bI ρ v d)=wsOf n₀ ρ:=fun n₀ {ρ v d} hv=>
  jQ (dy (k:=1) (F:=fun p r=>aC (p 0) (bh (am (am r))))
   (cD (ad 0).wk (dK (bM (bM J)))) _ (H n₀))
   (dy (k:=1) (F:=fun p r=>aC (p 0) (bh (am (am r))))
    (cD (ad 0).wk (dK (bM (bM J)))) _ (H n₀)) rfl fun r hr=>by
   obtain ⟨j,hj,rfl⟩:=bl.1 hr
   rw [wsOf_app n₀ (bI ρ v d) hj,wsOf_app n₀ ρ hj,aq (ac _),
    if_neg (fun e=>hv.elim (fun e0=>by have:=aK (e.trans e0);omega)
     (fun e2=>by have:=aK (e.trans e2);omega))]
 have fib_iff : ∀ {n₀ i₀ φ} (hd:decFml n₀ i₀=some φ) {ρ x y}
  (hρ:E ρ (ax O V)) (hx:E x V) (hy:E y V),
  E y (lN n₀ V (relSet n₀ i₀) (wsOf n₀ ρ) x)↔
   dH V ay FF (bI (bI ρ (H 0) x) (H 2) y) (be φ):=by
  intro n₀ i₀ φ hd ρ x y hρ hx hy
  have hρ':=aL (v:=H 2) (aL (v:=H 0) hρ hx) hy
  rw [lN,af,and_iff_right hy,set_indep (fP φ) hρ']
  refine mem_relSet hd hx hy (wsOf_mem n₀ hρ) hρ' ?_ ?_ fun j hj => ?_
  · rw [aq (ac 0),if_neg (fun e=>by have:=aK e;omega),
     aq (ac 0),if_pos rfl]
  · rw [aq (ac 2),if_pos rfl]
  · rw [aq (ac _),if_neg (fun e=>by have:=aK e;omega),
     aq (ac _),if_neg (fun e=>by have:=aK e;omega),
     wsOf_app n₀ ρ hj]
 have tot_iff : ∀ {n₀ i₀ φ} (hd:decFml n₀ i₀=some φ) {ρ} (hρ:E ρ (ax O V)),
  dH V ay FF ρ (iQ (be φ))↔fy n₀ V (relSet n₀ i₀) (wsOf n₀ ρ):=by
  intro n₀ i₀ φ hd ρ hρ
  rw [iQ,cH hρ (ac 0) (dk (ac 2) (aU φ))]
  exact forall_congr' fun x=>imp_congr_right fun hx=>
   (sEx (aL hρ hx) (ac 2) (aU φ)).trans
    (exists_congr fun y=>⟨fun ⟨hy,s⟩=>(fib_iff hd hρ hx hy).2 s,
     fun hf=>⟨((af _ _ V y).1 hf).1,(fib_iff hd hρ hx ((af _ _ V y).1 hf).1).1 hf⟩⟩)
 refine nP (A:=V) (z0:=ay) (FF:=FF) ⟨ay,heV⟩ fun σ hσ _ => ?_
 obtain ⟨hax,hltM⟩:=nQ.1 hσ
 have om:=ac (W:=W)
 have s2:=fun {ρ:W} (hρ:E ρ (ax O V)) {u:W} (hu:E u O)=>
  bV (bD.1 hρ) hu
 rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
  ⟨n,i,hn,hi,rfl⟩ | ⟨n,φ,hn,hφ,rfl⟩ | ⟨n,φ,ψ,hn,hφ,hψ,rfl⟩ |
  ⟨n,i,hn,hi,rfl⟩
 · exact (fH hlim hωα).1
 · exact (fH hlim hωα).2.1
 · exact (fH hlim hωα).2.2.1
 · exact (fH hlim hωα).2.2.2.1
 · exact (fH hlim hωα).2.2.2.2.1
 · exact (fH hlim hωα).2.2.2.2.2.1
 · exact (fH hlim hωα).2.2.2.2.2.2.1
 · exact (fH hlim hωα).2.2.2.2.2.2.2.1
 · exact (fH hlim hωα).2.2.2.2.2.2.2.2 n i hn hi
 ·
  have hφf:=ck hφ.1
  have hio:=bP (bj hφf)
  have hg:=eM hn (om 0);have ff:=bB hn hio hg (om 2)
  have ht:=aB (om 0) (dk (om 2) hφf)
  have c1:=ar ht (aB (om 0) (aB (om 2) (ar ff hφf)))
  have c2:=ar (aV ht)
   (aB (om 0) (aB (om 2) (ar ff (cc (om 2)))))
  have hff_lt:E (bu (dd n (bu φ) (dN n (H 0)) (H 2))) (H M):=by
   have h0:=sub_lt (bL c1 c2) (j1 hn (bL c1 c2)) hMo
    (i5 hn (bL c1 c2)) hltM
   have h1:=il c1 (aV c2) hMo (il (ar c1 (aV c2)) bK hMo h0)
   exact il ff hφf hMo (al (om 2) (ar ff hφf) hMo
    (al (om 0) (aB (om 2) (ar ff hφf)) hMo
     (ir ht (aB (om 0) (aB (om 2) (ar ff hφf))) hMo h1)))
  obtain ⟨hnl,hil⟩:=fFunc_lt hn hio hg (om 2) hMo hff_lt
  obtain ⟨n₀,hn₀,rfl⟩:=bl.1 (el hn hMo hnl)
  obtain ⟨i₀,φ₀,hi₀,rfl,hd⟩:=
   decFml_of hn₀ hφ (el hio hMo hil)
  have hci:bu (be φ₀:W)=H i₀:=
   (dg φ₀).trans (congrArg H (decFml_spec hd).1)
  refine (iP hn (bL c1 c2)).2 fun ρ hρ => ?_
  obtain ⟨hnt,_,hgood⟩:=((choose_spec (build_n n₀ hn₀)).1 i₀ hi₀).2
   (wsOf n₀ ρ) (wsOf_mem n₀ hρ)
  refine (sAnd hρ c1 c2).2 ⟨(bZ hρ ht (aB (om 0) (aB (om 2) (ar ff hφf)))).2 fun htot=>
   (cH hρ (om 0) (aB (om 2) (ar ff hφf))).2 fun x hx=>
    (cH (aL hρ hx) (om 2) (ar ff hφf)).2 fun y hy=>by
    have h2:=aL (v:=H 2) (aL (v:=H 0) hρ hx) hy
    refine (bZ h2 ff hφf).2 fun hfv => ?_
    have hts:=(tot_iff hd hρ).1 htot
    have ey:y=aC (aC (hFall n₀ hn₀ i₀) (wsOf n₀ ρ)) x:=by
     have e0:aC _ (H 2)=jh V ay FF (H n₀)
      (bu (be φ₀)) (cV _ (H n₀) (dN (H n₀) (H 0))):=
      (gP h2 hn hio hg (om 2)).1 hfv
     rw [aq (om 2),if_pos rfl,hci,eval_fArgs hn₀ hi₀ h2,
      wsOf_upd02 n₀ (Or.inr rfl),wsOf_upd02 n₀ (Or.inl rfl),
      aq (om 0),if_neg (fun e=>by have:=aK e;omega),
      aq (om 0),if_pos rfl] at e0;exact e0
    refine (fib_iff hd hρ hx hy).1 ?_
    rw [ey]
    rcases hgood hts x hx with e | ⟨⟨_,a,b,ha,hb,hab⟩,e⟩
    · rw [e];exact (ix hwo (fun u hu=>((af (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
       (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
       ![relSet n₀ i₀,wsOf n₀ ρ,x] V u).1 hu).1) (hts x hx)).1
    · rw [e]
      have hne : ∃ u,E u (dT (lN n₀ V (relSet n₀ i₀) (wsOf n₀ ρ) x)
       (j8 (n4 n₀ V R (relSet n₀ i₀) (wsOf n₀ ρ) x))):=by
       by_cases ea:a=n4 n₀ V R (relSet n₀ i₀) (wsOf n₀ ρ) x
       · exact ⟨b,bi.2 ⟨hb,fun m=>hab (ea.trans (cA.1 m).symm)⟩⟩
       · exact ⟨a,bi.2 ⟨ha,fun m=>ea (cA.1 m)⟩⟩
      exact (bi.1 (ix hwo (fun u hu=>
       ((af (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
       (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
       ![relSet n₀ i₀,wsOf n₀ ρ,x] V u).1 (bi.1 hu).1).1)
       hne).1).1,
   (bZ hρ (aV ht) (aB (om 0) (aB (om 2) (ar ff (cc (om 2)))))).2 fun hntot=>
    (cH hρ (om 0) (aB (om 2) (ar ff (cc (om 2))))).2 fun x hx=>
     (cH (aL hρ hx) (om 2) (ar ff (cc (om 2)))).2 fun y hy=>by
     have h2:=aL (v:=H 2) (aL (v:=H 0) hρ hx) hy
     refine (bZ h2 ff (cc (om 2))).2 fun hfv=>(jj h2 (om 2)).2 ?_
     have hnts : ¬ fy n₀ V (relSet n₀ i₀) (wsOf n₀ ρ):=
      fun s=>(sNot hρ ht).1 hntot ((tot_iff hd hρ).2 s)
     have e0:aC _ (H 2)=jh V ay FF (H n₀)
      (bu (be φ₀)) (cV _ (H n₀) (dN (H n₀) (H 0))):=
      (gP h2 hn hio hg (om 2)).1 hfv
     rw [hci,eval_fArgs hn₀ hi₀ h2,wsOf_upd02 n₀ (Or.inr rfl),
      wsOf_upd02 n₀ (Or.inl rfl),aq (om 0),
      if_neg (fun e=>by have:=aK e;omega),
      aq (om 0),if_pos rfl,hnt hnts x hx] at e0;exact e0⟩
 ·
  have hφf:=ck hφ.1;have hψf:=ck hψ.1
  have hi1:=bP (bj hφf);have hi2:=bP (bj hψf)
  have hg:=eM hn (om 0)
  have ff1:=bB hn hi1 hg (om 2);have ff2:=bB hn hi2 hg (om 2)
  have po:=fun m=>cF (cY hn m)
  have hfinf:E (gV n) aG:=aB (po 1) (ar
   (bL (aB (po 2) (ar (ai (po 2) (po 1))
    (aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) (po 0))))))
    (dk (po 2) (ai (po 2) (po 1))))
   (dk (po 2) (bL (ai (po 2) (po 1)) (aB (po 3)
    (ar (ai (po 3) (po 1)) (ar (aB (om 0)
     (ar (ai (om 0) (po 3)) (ai (om 0) (po 2))))
     (bS (po 3) (po 2))))))))
  have ht1:=aB (om 0) (dk (om 2) hφf)
  have ht2:=aB (om 0) (dk (om 2) hψf)
  have hcov:=dk (po 0) (bL hfinf (aB (om 0)
   (ar (aV (aB (om 2) (fc hφf hψf))) (ai (om 0) (po 0)))))
  have hprem:=bL (bL ht1 ht2) (aV hcov)
  have hconc:=aB (om 0) (dk (om 2) (bL ff1 ff2))
  have hbody:=ar hprem (aV hconc)
  have hand_lt:E (bu (e7 (dd n (bu φ) (dN n (H 0)) (H 2))
   (dd n (bu ψ) (dN n (H 0)) (H 2)))) (H M):=by
   have h0:=sub_lt hbody (j1 hn hbody) hMo (i5 hn hbody) hltM
   have h1:=il hconc bK hMo (ir hprem (aV hconc) hMo h0)
   have hfa:=bL ff1 ff2
   have hna:=aV hfa
   exact il hfa bK hMo (al (om 2) hna hMo
    (il (aB (om 2) hna) bK hMo (al (om 0) (dk (om 2) hfa) hMo h1)))
  have h12:=il (ar ff1 (aV ff2)) bK hMo hand_lt
  obtain ⟨hnl,hi1l⟩:=fFunc_lt hn hi1 hg (om 2) hMo (il ff1 (aV ff2) hMo h12)
  obtain ⟨_,hi2l⟩:=fFunc_lt hn hi2 hg (om 2) hMo
   (il ff2 bK hMo (ir ff1 (aV ff2) hMo h12))
  obtain ⟨n₀,hn₀,rfl⟩:=bl.1 (el hn hMo hnl)
  obtain ⟨i₀,φ₀,hi₀,rfl,hd1⟩:=decFml_of hn₀ hφ (el hi1 hMo hi1l)
  obtain ⟨j₀,ψ₀,hj₀,rfl,hd2⟩:=decFml_of hn₀ hψ (el hi2 hMo hi2l)
  have hc1:bu (be φ₀:W)=H i₀:=
   (dg φ₀).trans (congrArg H (decFml_spec hd1).1)
  have hc2:bu (be ψ₀:W)=H j₀:=
   (dg ψ₀).trans (congrArg H (decFml_spec hd2).1)
  refine (iP hn hbody).2 fun ρ hρ=>
   (bZ hρ hprem (aV hconc)).2 fun hp=>(sNot hρ hconc).2 fun hsame => ?_
  obtain ⟨htt,hncov⟩:=(sAnd hρ (bL ht1 ht2) (aV hcov)).1 hp
  obtain ⟨s_t1,s_t2⟩:=(sAnd hρ ht1 ht2).1 htt
  have t1:=(tot_iff hd1 hρ).1 s_t1;have t2:=(tot_iff hd2 hρ).1 s_t2
  have no_fin_diff : ∀ z,E z V→bN z→
   ∃ x y,E x V∧E y V ∧ ¬ E x z∧
    ¬ (E y (lN n₀ V (relSet n₀ i₀) (wsOf n₀ ρ) x)↔
     E y (lN n₀ V (relSet n₀ j₀) (wsOf n₀ ρ) x)):=fun z hz hzf=>by
   by_contra hall
   refine (sNot hρ hcov).1 hncov ((sEx hρ (po 0) (bL hfinf (aB (om 0)
    (ar (aV (aB (om 2) (fc hφf hψf))) (ai (om 0) (po 0)))))).2
    ⟨z,hz,?_⟩)
   have hz1:=aL (v:=cI (H n₀) 0) hρ hz
   have hsf:dH V ay FF (bI ρ (cI (H n₀) 0) z) (gV (H n₀)):=
    ol n₀ (fin_abs z hz) hρ hz hzf
   have hiff0:=aB (om 2) (fc hφf hψf)
   have himp0:=ar (aV hiff0) (ai (om 0) (po 0))
   refine (sAnd hz1 hfinf (aB (om 0) himp0)).2 ⟨hsf,
    (cH hz1 (om 0) himp0).2 fun x hx => ?_⟩
   have h2:=aL (v:=H 0) hz1 hx
   refine (bZ h2 (aV hiff0) (ai (om 0) (po 0))).2 fun hnd=>
    (d4 h2 (om 0) (po 0)).2 ?_
   have e0:aC (bI (bI ρ (cI (H n₀) 0) z) (H 0) x) (H 0)=x:=by
    rw [aq (om 0),if_pos rfl]
   have ep:aC (bI (bI ρ (cI (H n₀) 0) z) (H 0) x)
    (cI (H n₀) 0)=z:=by
    rw [aq (po 0),if_neg (fun e=>j2 hn (show E ay (H (n₀+2)) from cB (Nat.succ_pos (n₀+1))) 0
     (jL.trans (e:cI (H n₀) 0=H 0).symm)),
     aq (po 0),if_pos rfl]
   rw [e0,ep];by_contra hxz
   refine (sNot h2 hiff0).1 hnd ((cH h2 (om 2) (fc hφf hψf)).2 fun y hy => ?_)
   have h3:=aL (v:=H 2) h2 hy
   rw [sIff h3 hφf hψf]
   have co : ∀ {χ:W},d5 (H n₀) χ→
    (dH V ay FF (bI (bI (bI ρ (cI (H n₀) 0) z)
     (H 0) x) (H 2) y) χ↔
     dH V ay FF (bI (bI ρ (H 0) x) (H 2) y) χ):=fun hχ=>
    gz (ck hχ.1) h3 (aL (v:=H 2) (aL (v:=H 0) hρ hx) hy) fun u hu=>by
     obtain ⟨r,hr,rfl⟩:=(hχ.2.2 u).1 hu
     have uo:=bR (de.1 r _ hr (ac (n₀+2)))
     by_cases e2:bh r=H 2
     · simp only [aq uo,if_pos e2]
     · by_cases e0:bh r=H 0
       · simp only [aq uo,if_neg e2,if_pos e0]
       · simp only [aq uo,if_neg e2,if_neg e0,if_neg (j2 hn hr 0)]
   rw [co hφ,co hψ,← fib_iff hd1 hρ hx hy,← fib_iff hd2 hρ hx hy]
   exact Classical.not_not.1 fun hni=>hall ⟨x,y,hx,hy,hxz,hni⟩
  have agree : ∀ x,E x V→aC (aC (hFall n₀ hn₀ i₀) (wsOf n₀ ρ)) x=
   aC (aC (hFall n₀ hn₀ j₀) (wsOf n₀ ρ)) x:=fun x hx=>by
   obtain ⟨y,hy,hboth⟩:=(sEx (aL hρ hx) (om 2) (bL ff1 ff2)).1
    ((cH hρ (om 0) (dk (om 2) (bL ff1 ff2))).1 hsame x hx)
   have h2:=aL (v:=H 2) (aL (v:=H 0) hρ hx) hy
   obtain ⟨s1,s2'⟩:=(sAnd h2 ff1 ff2).1 hboth
   have e1:aC _ (H 2)=jh V ay FF (H n₀)
    (bu (be φ₀)) (cV _ (H n₀) (dN (H n₀) (H 0))):=
    (gP h2 hn hi1 hg (om 2)).1 s1
   have e2:aC _ (H 2)=jh V ay FF (H n₀)
    (bu (be ψ₀)) (cV _ (H n₀) (dN (H n₀) (H 0))):=
    (gP h2 hn hi2 hg (om 2)).1 s2'
   rw [aq (om 2),if_pos rfl,hc1,eval_fArgs hn₀ hi₀ h2,
    wsOf_upd02 n₀ (Or.inr rfl),wsOf_upd02 n₀ (Or.inl rfl),aq (om 0),
    if_neg (fun e=>by have:=aK e;omega),aq (om 0),if_pos rfl] at e1
   rw [aq (om 2),if_pos rfl,hc2,eval_fArgs hn₀ hj₀ h2,
    wsOf_upd02 n₀ (Or.inr rfl),wsOf_upd02 n₀ (Or.inl rfl),aq (om 0),
    if_neg (fun e=>by have:=aK e;omega),aq (om 0),if_pos rfl] at e2
   exact e1.symm.trans e2
  have hij:i₀≠j₀:=fun e=>by
   subst e;obtain ⟨_,_,_,_,_,hni⟩:=no_fin_diff ay heV fS
   exact hni Iff.rfl
  by_cases hbothFC:dm n₀ V (relSet n₀ i₀) (wsOf n₀ ρ)∧
   dm n₀ V (relSet n₀ j₀) (wsOf n₀ ρ)
  · rcases hbothFC with ⟨⟨z1,hz1,hf1,hc1'⟩,⟨z2,hz2,hf2,hc2'⟩⟩
    obtain ⟨x,y,hx,hy,hxnz,hni⟩:=
     no_fin_diff (gJ z1 z2) (hbuV z1 z2 hz1 hz2) (jJ hf1 hf2)
    have na1 : ¬ jv n₀ V (relSet n₀ i₀) (wsOf n₀ ρ) x:=
     fun h=>hxnz (eY.2 (Or.inl (hc1' x h)))
    have na2 : ¬ jv n₀ V (relSet n₀ j₀) (wsOf n₀ ρ) x:=
     fun h=>hxnz (eY.2 (Or.inr (hc2' x h)))
    have p1_1:=(((choose_spec (build_n n₀ hn₀)).1 i₀ hi₀).2 _ (wsOf_mem n₀ hρ)).2.1
     ⟨t1,z1,hz1,hf1,hc1'⟩ x hx
    have p1_2:=(((choose_spec (build_n n₀ hn₀)).1 j₀ hj₀).2 _ (wsOf_mem n₀ hρ)).2.1
     ⟨t2,z2,hz2,hf2,hc2'⟩ x hx
    have ey0:n4 n₀ V R (relSet n₀ i₀) (wsOf n₀ ρ) x=
     n4 n₀ V R (relSet n₀ j₀) (wsOf n₀ ρ) x:=p1_1.symm.trans ((agree x hx).trans p1_2)
    have m1:E (n4 n₀ V R (relSet n₀ i₀) (wsOf n₀ ρ) x)
     (lN n₀ V (relSet n₀ i₀) (wsOf n₀ ρ) x):=
     (ix hwo (fun u hu=>((af (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
      (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
      ![relSet n₀ i₀,wsOf n₀ ρ,x] V u).1 hu).1) (t1 x hx)).1
    have m2:E (n4 n₀ V R (relSet n₀ j₀) (wsOf n₀ ρ) x)
     (lN n₀ V (relSet n₀ j₀) (wsOf n₀ ρ) x):=
     (ix hwo (fun u hu=>((af (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
      (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
      ![relSet n₀ j₀,wsOf n₀ ρ,x] V u).1 hu).1) (t2 x hx)).1
    refine hni ⟨fun h => ?_,fun h => ?_⟩
    · have:y=n4 n₀ V R (relSet n₀ i₀) (wsOf n₀ ρ) x:=
       Classical.not_not.1 fun ne=>na1 ⟨hx,y,_,h,m1,ne⟩
      rwa [this,ey0]
    · have:y=n4 n₀ V R (relSet n₀ j₀) (wsOf n₀ ρ) x:=
       Classical.not_not.1 fun ne=>na2 ⟨hx,y,_,h,m2,ne⟩
      rwa [this,← ey0]
  · obtain ⟨x,hx,hne⟩:=(choose_spec (build_n n₀ hn₀)).2 i₀ hi₀ j₀ hj₀ hij
     (wsOf n₀ ρ) (wsOf_mem n₀ hρ) t1 t2 hbothFC
    exact hne (agree x hx)
 ·
  have po:=fun m=>cF (cY hn m)
  have hg:=eM hn (om 0);have ff:=bB hn hi hg (om 2)
  have hbody:=aB (po 0) (dk (po 1) (aB (om 2)
   (fc (ai (om 2) (po 1)) (dk (om 0) (bL (ai (om 0) (po 0)) ff)))))
  have hff_lt:E (bu (dd n i (dN n (H 0)) (H 2))) (H M):=by
   have h0:=sub_lt hbody (j1 hn hbody) hMo (i5 hn hbody) hltM
   have fm0:=ai (om 0) (po 0);have fm2:=ai (om 2) (po 1)
   have fand0:=bL fm0 ff;have fex0:=dk (om 0) fand0
   have fiff0:=fc fm2 fex0;have fall2:=aB (om 2) fiff0
   have h1:=al (om 2) fiff0 hMo (il fall2 bK hMo (al (po 1) (aV fall2) hMo
    (il (aB (po 1) (aV fall2)) bK hMo
     (al (po 0) (dk (po 1) fall2) hMo h0))))
   have h2:=ir fm2 fex0 hMo (il (ar fm2 fex0) (aV (ar fex0 fm2)) hMo
    (il (ar (ar fm2 fex0) (aV (ar fex0 fm2))) bK hMo h1))
   have h3:=il fand0 bK hMo (al (om 0) (aV fand0) hMo
    (il (aB (om 0) (aV fand0)) bK hMo h2))
   exact il ff bK hMo (ir fm0 (aV ff) hMo
    (il (ar fm0 (aV ff)) bK hMo h3))
  obtain ⟨hnl,hil⟩:=fFunc_lt hn hi hg (om 2) hMo hff_lt
  obtain ⟨n₀,hn₀,rfl⟩:=bl.1 (el hn hMo hnl)
  obtain ⟨i₀,hi₀,rfl⟩:=bl.1 (el hi hMo hil)
  refine (iP hn hbody).2 fun ρ hρ=>(cH hρ (po 0)
   (dk (po 1) (aB (om 2) (fc (ai (om 2) (po 1))
    (dk (om 0) (bL (ai (om 0) (po 0)) ff)))))).2 fun a ha => ?_
  let ws:=wsOf n₀ ρ;have hws:=wsOf_mem n₀ hρ
  let fn:=aC (hFall n₀ hn₀ i₀) ws
  let b:=gR (k:=1) (F:=fun p x=>aC (p 0) x) (cD (ad 0).wk J) (fun _=>fn) a
  have st_mono : ∀ r₁ r₂,E r₁ O→E r₂ O→(E r₁ r₂∨r₁=r₂)→
   ∀ z,E z (bb (aC seq r₁))→E z (bb (aC seq r₂)):=
   fun r₁ r₂ _ hr₂ hle z hz=>hle.elim (fun hlt=>by
    have hlt_s:E (aC seq r₁) (aC seq r₂):=
     bE (k:=2) (P:=fun p s=>E (p 1) s→E (aC (p 0) (p 1)) (aC (p 0) s))
      ((au (ad 1).wk J).imp
       (au (cD (ad 0).wk (ad 1).wk) (cD (ad 0).wk J))) ![seq,r₁]
      (fun h=>(aJ _ h).elim)
      (fun s hso ih hs=>(ap.1 (hs:E r₁ (am s))).elim
       (fun h'=>(hseqP (am s) (ae hso)).1.1 _ _ (ih h') (hseqP s hso).2.2)
       (fun e=>e ▸ (hseqP s hso).2.2)) r₂ hr₂ hlt
    exact fq (hseqP r₂ hr₂).1 hlt_s hz) (fun e=>e ▸ hz)
  have hstage : ∃ r,E r O∧E a (bb (aC seq r))∧E ay (bb (aC seq r))∧
   ∀ j < n₀,E (aC ws (H j)) (bb (aC seq r)):=by
   have fin_st : ∀ xs:List W,(∀ z∈xs,E z V)→
    ∃ r,E r O ∧ ∀ z∈xs,E z (bb (aC seq r)):=fun xs hxs=>by
    induction xs with
    | nil=>exact ⟨ay,bt,fun _ h=>by cases h⟩
    | cons z xs ih=>
     obtain ⟨r1,hr1,h1⟩:=ih fun u hu=>hxs u (List.mem_cons_of_mem _ hu)
     obtain ⟨r2,hr2,h2⟩:=(hvα z).1 (hxs z (List.mem_cons_self))
     obtain ⟨_,l1,l2⟩:=jZ (aw hr1) (aw hr2)
     have hro:=dQ hr1 hr2
     exact ⟨d7 r1 r2,hro,fun u hu=>(List.mem_cons.1 hu).elim
      (fun e=>e ▸ st_mono r2 _ hr2 hro l2 z h2)
      (fun m=>st_mono r1 _ hr1 hro l1 u (h1 u m))⟩
   obtain ⟨r,hr,hrm⟩:=fin_st (a :: ay :: (List.range n₀).map fun j=>aC ws (H j))
    fun z hz=>by
     rcases List.mem_cons.1 hz with rfl | h1
     · exact ha
     · rcases List.mem_cons.1 h1 with rfl | h2
       · exact heV
       · obtain ⟨j,hj,rfl⟩:=List.mem_map.1 h2
         exact bV (bD.1 hws) (cB (List.mem_range.1 hj))
   exact ⟨r,hr,hrm a (by simp),hrm ay (by simp),fun j hj=>
    hrm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
     (List.mem_map.2 ⟨j,List.mem_range.2 hj,rfl⟩)))⟩
  obtain ⟨r,hr,har,her,hwsr⟩:=hstage
  let r1:=am r;let r2:=am r1
  have hr1:=ae hr;have hr2:=ae hr1
  have hb_sub : ∀ y,E y b→E y (bb (aC seq r2)):=fun y hy=>by
   obtain ⟨x,hxa,rfl⟩:=(bd (cD (ad 0).wk J) (fun _=>fn) a y).1 hy
   have hxr:E x (bb (aC seq r)):=jM (hseqP r hr).1 x a hxa har
   have hxV:E x V:=htrV x a hxa ha
   obtain ⟨hnt,_,hgood⟩:=((choose_spec (build_n n₀ hn₀)).1 i₀ hi₀).2 ws hws
   by_cases hts:fy n₀ V (relSet n₀ i₀) ws
   · cases hd:decFml n₀ i₀ with
     | none=>
      obtain ⟨y',hy'⟩:=hts ay heV
      have hm:=((af _ _ V y').1 hy').2
      dsimp only [relSet] at hm;rw [hd] at hm;exact (aJ _ hm).elim
     | some φ₀=>
      have hL1:wit1 φ₀∈L0:=List.mem_flatMap.2 ⟨n₀,List.mem_range.2 hn₀,
       List.mem_flatMap.2 ⟨i₀,List.mem_range.2 hi₀,by simp [hd]⟩⟩
      have hL2:witNe φ₀∈L0:=List.mem_flatMap.2 ⟨n₀,List.mem_range.2 hn₀,
       List.mem_flatMap.2 ⟨i₀,List.mem_range.2 hi₀,by simp [hd]⟩⟩
      let env1:ℕ→W:=fun k=>
       if k=0 then x
       else if h:k % 2=0∧2≤k / 2∧k / 2 < n₀+2 then aC ws (H (k / 2 - 2))
       else ay
      have henv1 : ∀ k,E (env1 k) (bb (aC seq r)):=fun k=>by
       dsimp only [env1];split_ifs with h1 h2
       · exact hxr
       · exact hwsr _ (by omega)
       · exact her
      have rel_fib : ∀ (env:ℕ→W),(∀ k,E (env k) V)→env 0=x→
       (∀ s < n₀,env (2 * (s+2))=aC ws (H s))→
       ∀ z,E z V→(c7 V (bF env 2 z) φ₀↔
        E z (lN n₀ V (relSet n₀ i₀) ws x)):=fun env heV' he0 hew z hz=>by
       have h2:=aL (v:=H 2) (aL (v:=H 0) hρ hxV) hz
       have huV : ∀ k,E (bF env 2 z k) V:=fun k=>by
        unfold bF;split_ifs;exacts [hz,heV' k]
       let fl:=(List.range (cS φ₀)).map fun k=>
        aP (H k) (bF env 2 z k)
       let ρe:=gK (k:=1) (F:=fun p u=>
        if E u (H (cS φ₀)) then aC (p 0) u else ay)
        (kb (au J (bm (cS φ₀))) (cD (ad 0).wk J) dS)
        (fun _=>ci fl) O
       have hfl_fn:iS (ci fl):=⟨fun p hp=>by
        obtain ⟨k,_,rfl⟩:=List.mem_map.1 (bq.1 hp);exact ⟨_,_,rfl⟩,
        fun a b1 b2 m1 m2=>by
         obtain ⟨k1,_,e1⟩:=List.mem_map.1 (bq.1 m1)
         obtain ⟨k2,_,e2⟩:=List.mem_map.1 (bq.1 m2)
         rcases aD e1 with ⟨r1,rfl⟩;rcases aD e2 with ⟨r2,rfl⟩
         rw [aK (r1.trans r2.symm)]⟩
       have ρe_app : ∀ k < cS φ₀,aC ρe (H k)=bF env 2 z k:=
        fun k hk=>by
         rw [bw (k:=1) (F:=fun p u=>
          if E u (H (cS φ₀)) then aC (p 0) u else ay)
          (kb (au J (bm (cS φ₀))) (cD (ad 0).wk J) dS)
          _ (om k),if_pos (cB hk)]
         exact fx hfl_fn
          (bq.2 (List.mem_map.2 ⟨k,List.mem_range.2 hk,rfl⟩))
       have hρe:E ρe (ax O V):=bD.2
        (cC (k:=1) (F:=fun p u=>
         if E u (H (cS φ₀)) then aC (p 0) u else ay)
         (kb (au J (bm (cS φ₀))) (cD (ad 0).wk J) dS)
         _ O V fun u _=>by
         split_ifs with hu
         · obtain ⟨k,hk,rfl⟩:=bl.1 hu
           rw [fx hfl_fn (bq.2 (List.mem_map.2
            ⟨k,List.mem_range.2 hk,rfl⟩))];exact huV k
         · exact heV)
       have fv_lt : ∀ (ψ:bk) (m:ℕ),aW (H m:W) (be ψ)→
        m < cS ψ:=fun ψ=>by
        induction ψ with
        | falsum=>intro m h;exact (d3 (H m:W) h).elim
        | eq c d=>
         intro _ h;dsimp [cS]
         rcases (dB (ac c) (ac d)).1 h with e | e <;>
          (have:=aK e;omega)
        | mem c d=>
         intro _ h;dsimp [cS]
         rcases (cp (ac c) (ac d)).1 h with e | e <;>
          (have:=aK e;omega)
        | imp c d i1 i2=>
         intro m h;dsimp [cS]
         rcases (bW (aU c) (aU d)).1 h with h' | h'
         · have:=i1 m h';omega
         · have:=i2 m h';omega
        | all v c ih=>
         intro m h;dsimp [cS]
         have:=ih m ((cl (ac v) (aU c)).1 h).2
         omega
       rw [fib_iff hd hρ hxV hz,← jk φ₀ (fun k hk=>ρe_app k hk),
        ← g3 (z0:=ay) (FF:=FF) φ₀ hρe]
       refine gz (aU φ₀) hρe h2 fun u hu => ?_
       obtain ⟨rv,hrv,rfl⟩:=((decFml_spec hd).2.2.2 u).1 hu
       have hrv':E rv (H (n₀+2)):=hrv
       obtain ⟨j,hj,rfl⟩:=bl.1 hrv'
       have hu':=hu;rw [b8] at hu' ⊢
       rw [ρe_app (2 * j) (fv_lt φ₀ (2 * j) hu')]
       match j with
       | 0=>
        rw [bF,if_neg (by omega),he0,aq (om 0),
         if_neg (fun e=>by have:=aK e;omega),
         aq (om 0),if_pos rfl]
       | 1=>rw [bF,if_pos rfl,aq (om 2),if_pos rfl]
       | s+2=>
        rw [bF,if_neg (by omega),hew s (by omega),aq (om _),
         if_neg (fun e=>by have:=aK e;omega),aq (om _),
         if_neg (fun e=>by have:=aK e;omega),wsOf_app n₀ ρ (by omega)]
      have he1V : ∀ k,E (env1 k) V:=fun k=>(hvα _).2 ⟨r,hr,henv1 k⟩
      have he1w : ∀ s < n₀,env1 (2 * (s+2))=aC ws (H s):=fun s hs=>by
       dsimp only [env1];rw [if_neg (by omega),dif_pos ⟨by omega,by omega,by omega⟩]
       congr 2;omega
      obtain ⟨y0',hy0'⟩:=hts x hxV
      have hy0'V:=((af _ _ V y0').1 hy0').1
      obtain ⟨w1,hw1r,hnw1⟩:=hwit 2 (.imp φ₀ .falsum) hL1 r hr env1
       (fun k _=>henv1 k)
       ⟨y0',hy0'V,fun h=>h ((rel_fib env1 he1V rfl he1w y0' hy0'V).2 hy0')⟩
      have hw1V:E w1 V:=(hvα w1).2 ⟨r1,hr1,hw1r⟩
      have hw1f:E w1 (lN n₀ V (relSet n₀ i₀) ws x):=
       (rel_fib env1 he1V rfl he1w w1 hw1V).1 (Classical.not_not.1 hnw1)
      have hy0r1:E (n4 n₀ V R (relSet n₀ i₀) ws x) (bb (aC seq r1)):=
       lM hwo hrk (hseqP r1 hr1).1
        (fun u hu=>((af (k:=3) (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
         (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
         ![relSet n₀ i₀,ws,x] V u).1 hu).1) hw1f hw1r
      rcases hgood hts x hxV with ey | ⟨⟨_,c1,c2,hc1',hc2',hcne⟩,ey⟩
      · rw [ey];exact fq (hseqP r2 hr2).1 (hseqP r1 hr1).2.2 hy0r1
      · rw [ey]
        let y0v:=n4 n₀ V R (relSet n₀ i₀) ws x
        let uv:=cS φ₀+3
        let env2:=bF env1 uv y0v
        have henv2 : ∀ k,E (env2 k) (bb (aC seq r1)):=fun k=>by
         dsimp only [env2,bF];split_ifs
         · exact hy0r1
         · exact fq (hseqP r1 hr1).1 (hseqP r hr).2.2 (henv1 k)
        have he2V : ∀ k,E (env2 k) V:=fun k=>(hvα _).2 ⟨r1,hr1,henv2 k⟩
        have c_ne : ∃ c,E c (lN n₀ V (relSet n₀ i₀) ws x)∧c≠y0v:=by
         by_cases ec:c1=y0v
         · exact ⟨c2,hc2',fun e=>hcne (ec.trans e.symm)⟩
         · exact ⟨c1,hc1',ec⟩
        obtain ⟨c0,hc0f,hc0ne⟩:=c_ne
        have hc0V:=((af _ _ V c0).1 hc0f).1
        have eq_e2 : ∀ z,c7 V (bF env2 2 z) φ₀↔
         c7 V (bF env1 2 z) φ₀:=fun z=>
         jk φ₀ fun k hk=>by
          dsimp only [env2,bF];split_ifs with h1 h2
          · rfl
          · omega
          · rfl
        obtain ⟨w2,hw2r,hnw2⟩:=hwit 2 (.imp φ₀ (.eq 2 uv)) hL2 r1 hr1 env2
         (fun k _=>henv2 k) ⟨c0,hc0V,fun h=>by
          have h1:bF env2 2 c0 2=bF env2 2 c0 uv:=
           h ((eq_e2 c0).2 ((rel_fib env1 he1V rfl he1w c0 hc0V).2 hc0f))
          simp only [bF,if_neg (show uv≠2 by omega),if_true,env2] at h1
          exact hc0ne h1⟩
        have hw2V:E w2 V:=(hvα w2).2 ⟨r2,hr2,hw2r⟩
        have hw2f:E w2 (lN n₀ V (relSet n₀ i₀) ws x):=
         (rel_fib env1 he1V rfl he1w w2 hw2V).1
          ((eq_e2 w2).1 (Classical.not_not.1 fun hn=>hnw2 fun s=>(hn s).elim))
        have hw2ne:w2≠y0v:=fun e=>hnw2 fun _=>by
         change bF env2 2 w2 2=bF env2 2 w2 uv
         simp only [bF,if_neg (show uv≠2 by omega),if_true,env2,e]
        exact lM hwo hrk (hseqP r2 hr2).1
         (fun u hu=>((af (k:=3)
          (P:=fun p y=>E (iy n₀ (p 2) y (p 1)) (p 0))
          (au (lY n₀ (ad 2).wk J (ad 1).wk) (ad 0).wk)
          ![relSet n₀ i₀,ws,x] V u).1 (bi.1 hu).1).1)
         (bi.2 ⟨hw2f,fun m=>hw2ne (cA.1 m)⟩) hw2r
   · rw [hnt hts x hxV];exact st_mono r r2 hr hr2
      (Or.inl (aO hr2 (ap.2 (Or.inr rfl)) (ap.2 (Or.inr rfl))))
      ay her
  have hbV:E b V:=fq hlim.1 (hlim.2.2 _ (hseqP r2 hr2).2.1)
   ((fg (hseqP r2 hr2).1).2 hb_sub)
  have fex_f:=dk (om 0) (bL (ai (om 0) (po 0)) ff)
  have fiff_f:=fc (ai (om 2) (po 1)) fex_f
  have h1:=aL (v:=cI (H n₀) 0) hρ ha
  have h2b:=aL (v:=cI (H n₀) 1) h1 hbV
  refine (sEx h1 (po 1) (aB (om 2) fiff_f)).2 ⟨b,hbV,
   (cH h2b (om 2) fiff_f).2 fun y hy => ?_⟩
  have h3:=aL (v:=H 2) h2b hy
  rw [sIff h3 (ai (om 2) (po 1)) fex_f,d4 h3 (om 2) (po 1),
   sEx h3 (om 0) (bL (ai (om 0) (po 0)) ff)]
  have p02 : ∀ m:ℕ,(H 2:W)≠cI (H n₀) m:=fun m=>by
   have:(H 2:W)=bh (H 1):=(b8 1).symm
   rw [this];exact j2 hn (show E (H 1) (H (n₀+2)) from cB (by omega)) m
  have p00 : ∀ m:ℕ,(H 0:W)≠cI (H n₀) m:=fun m=>by
   have:(H 0:W)=bh (H 0):=(b8 0).symm
   rw [this];exact j2 hn (show E (H 0) (H (n₀+2)) from cB (by omega)) m
  let r2b:=bI (bI ρ (cI (H n₀) 0) a) (cI (H n₀) 1) b
  have ey:aC (bI r2b (H 2) y) (H 2)=y:=by
   rw [aq (om 2),if_pos rfl]
  have eb:aC (bI r2b (H 2) y) (cI (H n₀) 1)=b:=by
   rw [aq (po 1),if_neg (p02 1).symm,aq (po 1),if_pos rfl]
  rw [ey,eb,bd]
  have ws_eq : ∀ x,wsOf n₀ (bI (bI (bI (bI ρ (cI (H n₀) 0) a)
   (cI (H n₀) 1) b) (H 2) y) (H 0) x)=ws:=fun x=>by
   rw [wsOf_upd02 n₀ (Or.inl rfl),wsOf_upd02 n₀ (Or.inr rfl)]
   refine jQ (dy _ _ _) (dy _ _ _) rfl fun rv hrv => ?_
   obtain ⟨j,hj,rfl⟩:=bl.1 hrv
   have he:H (2 * (j+2))=bh (H (j+2):W):=(b8 _).symm
   rw [wsOf_app n₀ _ hj,wsOf_app n₀ _ hj,aq (om _),
    if_neg (he ▸ j2 hn (show E (H (j+2)) (H (n₀+2)) from cB (by omega)) 1),aq (om _),
    if_neg (he ▸ j2 hn (show E (H (j+2)) (H (n₀+2)) from cB (by omega)) 0)]
  refine ⟨fun ⟨x,hxa,eyx⟩=>⟨x,htrV x a hxa ha,?_⟩,
   fun ⟨x,hxV,hs⟩ => ?_⟩
  · have h4:=aL (v:=H 0) h3 (htrV x a hxa ha)
    refine (sAnd h4 (ai (om 0) (po 0)) ff).2 ⟨(d4 h4 (om 0) (po 0)).2 (by
     rwa [aq (om 0),if_pos rfl,aq (po 0),if_neg (p00 0).symm,
      aq (po 0),if_neg (p02 0).symm,aq (po 0),
      if_neg (iw hn (by omega)),aq (po 0),if_pos rfl]),
     (gP h4 hn hi hg (om 2)).2 (by
      rw [eval_fArgs hn₀ hi₀ h4,ws_eq x,aq (om 0),if_pos rfl,
       aq (om 2),if_neg (fun e=>by have:=aK e;omega),
       aq (om 2),if_pos rfl];exact eyx)⟩
  · have h4:=aL (v:=H 0) h3 hxV
    obtain ⟨s1,s2'⟩:=(sAnd h4 (ai (om 0) (po 0)) ff).1 hs
    have hxa:E x a:=by
     have:=(d4 h4 (om 0) (po 0)).1 s1
     rwa [aq (om 0),if_pos rfl,aq (po 0),if_neg (p00 0).symm,
      aq (po 0),if_neg (p02 0).symm,aq (po 0),
      if_neg (iw hn (by omega)),aq (po 0),if_pos rfl] at this
    have eyx:=(gP h4 hn hi hg (om 2)).1 s2'
    rw [eval_fArgs hn₀ hi₀ h4,ws_eq x,aq (om 0),if_pos rfl,
     aq (om 2),if_neg (fun e=>by have:=aK e;omega),
     aq (om 2),if_pos rfl] at eyx
    exact ⟨x,hxa,eyx⟩
lemma c9 {σ:W}
 (hax:ko σ) (hstd:bQ σ):E σ aj:=by
 have hcomp:=l6
  (fun s hs=>j3 (k0.1 ((af (k:=0)
   (P:=fun _ σ => ∀ k,E k (am (am (bu σ))) → ¬ cX (ls k) cr)
   i6 (default:Fin 0→W) l8 s).1 hs).1))
  lu
 refine hcomp.1 σ ((af i6 (default:Fin 0→W) l8 σ).2 ⟨k0.2 hax,fun k hk => ?_⟩)
 obtain ⟨m,em⟩:=hstd.2
 rw [em] at hk
 change E k (H (m+2)) at hk;obtain ⟨k₀,_,rfl⟩:=bl.1 hk
 exact m4 k₀
lemma f9 (φ:bk):
 bQ (be φ:W):=
 ⟨bj (aU φ),it φ,dg φ⟩
lemma oE:bQ (cr:W):=
 eL (aH 0) pg
lemma dv {a b:W}
 (ha:bQ a) (hb:bQ b):bQ (bz a b):=
 eL (aH 1) (eL ha hb)
lemma da {v a:W}
 (hv:bQ v) (ha:bQ a):bQ (bJ v a):=
 eL (aH 2) (eL hv ha)
lemma mJ {a b:W}
 (ha:bQ a) (hb:bQ b):bQ (hH a b):=
 eL (aH 3) (eL ha hb)
lemma eO {a b:W}
 (ha:bQ a) (hb:bQ b):bQ (bn a b):=
 eL (aH 4) (eL ha hb)
lemma kG {a:W}
 (ha:bQ a):bQ (fh a):=eL (aH 5) ha
lemma i7 {n i g a:W}
 (hn:bQ n) (hi:bQ i) (hg:bQ g) (ha:bQ a):
 bQ (dd n i g a):=
 eL (aH 6) (eL (eL hn hi) (eL hg ha))
lemma g4 {a:W}
 (ha:bQ a):bQ (fZ a):=dv ha oE
lemma p0 {a b:W}
 (ha:bQ a) (hb:bQ b):bQ (px a b):=dv (g4 ha) hb
lemma fU {a b:W}
 (ha:bQ a) (hb:bQ b):bQ (e7 a b):=
 g4 (dv ha (g4 hb))
lemma m5 {a b:W}
 (ha:bQ a) (hb:bQ b):bQ (j9 a b):=
 fU (dv ha hb) (dv hb ha)
lemma h6 {v a:W}
 (hv:bQ v) (ha:bQ a):bQ (ka v a):=
 g4 (da hv (g4 ha))
lemma dp (n m:ℕ):
 cI (H n:W) m=H (2 * (n+m+2)):=by
 cases m with
 | zero=>exact b8 (n+2)
 | succ m=>
  change bh (am (am (dE (H n) (H (m+1)))))=_
  rw [ke];exact b8 (n+(m+1)+2)
lemma fV (n m:ℕ):
 bQ (cI (H n:W) m):=by rw [dp];exact aH _
lemma iz (n:ℕ) {θ:W}
 (hθ:bQ θ):bQ (aY (H n) θ):=by
 induction n with
 | zero=>simpa [H,c8] using hθ
 | succ k ih=>
  change bQ (aY (am (H k)) θ)
  rw [dI (ac k)]
  exact da (by
   change bQ (bh (H (k+2)));rw [b8];exact aH _) ih
lemma kX {φ:W}
 (hφ:bQ φ):bQ (iQ φ):=
 da (aH 0) (h6 (aH 2) hφ)
lemma o0 (n:ℕ):
 bQ (gV (H n:W)):=by
 have sp:=fun m=>fV (W:=W) n m
 exact da (sp 1) (dv
  (fU (da (sp 2) (dv (eO (sp 2) (sp 1))
   (da (sp 3) (dv (eO (sp 3) (sp 2)) (eO (sp 3) (sp 0))))))
   (h6 (sp 2) (eO (sp 2) (sp 1))))
  (h6 (sp 2) (fU (eO (sp 2) (sp 1))
   (da (sp 3) (dv (eO (sp 3) (sp 1))
    (dv (da (aH 0) (dv (eO (aH 0) (sp 3))
     (eO (aH 0) (sp 2)))) (mJ (sp 3) (sp 2))))))))
lemma oF:
 E (lV:W) aj:=
 c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  (h6 (aH 0) (fU (kG (aH 0))
   (da (aH 2) (dv (kG (aH 2))
    (mJ (aH 2) (aH 0))))))
lemma nX:
 E (lg:W) aj:=
 c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  (da (aH 0) (da (aH 2)
   (dv (kG (aH 2))
    (g4 (eO (aH 0) (aH 2))))))
lemma o3:
 E (mA:W) aj:=
 c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  (h6 (aH 0) (fU
   (da (aH 2) (dv (kG (aH 2))
    (eO (aH 2) (aH 0))))
   (da (aH 2) (dv (eO (aH 2) (aH 0))
    (h6 (aH 4) (fU (eO (aH 4) (aH 0))
     (da (aH 6) (m5 (eO (aH 6) (aH 4))
      (p0 (eO (aH 6) (aH 2))
       (mJ (aH 6) (aH 2)))))))))))
lemma oG (n c:ℕ):
 E (lW (H n:W) (H c)) aj:=
 c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inl ⟨_,_,ac n,ac c,rfl⟩)))))))))
  (iz n (da (aH 0) (h6 (fV n 0)
   (fU (i7 (aH n) (aH c) (jE n 0) (fV n 0))
    (da (fV n 1) (dv
     (i7 (aH n) (aH c) (jE n 0) (fV n 1))
     (mJ (fV n 1) (fV n 0))))))))
lemma o4 {n:ℕ}
 (φ:setLang.Formula (Fin (n+2))) (hfv:φ.freeVarFinset=Finset.univ):
 E (mB (H n:W) (be (bC φ))) aj:=by
 have hs:=f9 (W:=W) (bC φ)
 have hc:bQ (bu (be (bC φ):W)):=by
  rw [dg];exact aH _
 exact c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr (Or.inl ⟨_,_,ac n,f8 φ hfv,rfl⟩))))))))))
  (iz n (fU
   (dv (kX hs) (da (aH 0) (da (aH 2)
    (dv (i7 (aH n) hc (jE n 0) (aH 2)) hs))))
   (dv (g4 (kX hs)) (da (aH 0)
    (da (aH 2) (dv
     (i7 (aH n) hc (jE n 0) (aH 2))
     (kG (aH 2))))))))
lemma pI {n:ℕ}
 (φ ψ:setLang.Formula (Fin (n+2)))
 (hf1:φ.freeVarFinset=Finset.univ) (hf2:ψ.freeVarFinset=Finset.univ):
 E (nD (H n:W) (be (bC φ)) (be (bC ψ))) aj:=by
 have s1:=f9 (W:=W) (bC φ)
 have s2:=f9 (W:=W) (bC ψ)
 have c1:bQ (bu (be (bC φ):W)):=by
  rw [dg];exact aH _
 have c2:bQ (bu (be (bC ψ):W)):=by
  rw [dg];exact aH _
 exact c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr (Or.inr (Or.inl ⟨_,_,_,ac n,f8 φ hf1,
   f8 ψ hf2,rfl⟩)))))))))))
  (iz n (dv
   (fU (fU (kX s1) (kX s2))
    (g4 (h6 (fV n 0) (fU (o0 n)
     (da (aH 0) (dv
      (g4 (da (aH 2) (m5 s1 s2)))
      (eO (aH 0) (fV n 0))))))))
   (g4 (da (aH 0) (h6 (aH 2)
    (fU (i7 (aH n) c1 (jE n 0) (aH 2))
     (i7 (aH n) c2 (jE n 0) (aH 2))))))))
lemma pJ (n c:ℕ):
 E (oO (H n:W) (H c)) aj:=
 c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr (Or.inr (Or.inr ⟨_,_,ac n,ac c,rfl⟩)))))))))))
  (iz n (da (fV n 0) (h6 (fV n 1)
   (da (aH 2) (m5 (eO (aH 2) (fV n 1))
    (h6 (aH 0) (fU (eO (aH 0) (fV n 0))
     (i7 (aH n) (aH c) (jE n 0) (aH 2)))))))))
def cn (v φ:W):Prop:=
 E φ aG∧(∀ u,aW u φ→u=v∨ba u)∧(∀ w,ce w φ→dj w)
lemma oP:a6 (cr:W):=
 ⟨bK,fun u h=>(d3 u h).elim,
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma j4 {a b:W}
 (ha:a6 a) (hb:a6 b):a6 (bz a b):=
 ⟨ar ha.1 hb.1,
  fun u h=>((bW ha.1 hb.1).1 h).elim (ha.2.1 u) (hb.2.1 u),
  fun w h=>((dC ha.1 hb.1).1 h).elim (ha.2.2 w) (hb.2.2 w)⟩
lemma j5 {a:W}
 (ha:a6 a):a6 (fZ a):=j4 ha oP
lemma qH {a b:W}
 (ha:a6 a) (hb:a6 b):a6 (px a b):=j4 (j5 ha) hb
lemma on {a b:W}
 (ha:a6 a) (hb:a6 b):a6 (e7 a b):=
 j5 (j4 ha (j5 hb))
lemma qK {a b:W}
 (ha:a6 a) (hb:a6 b):a6 (j9 a b):=
 on (j4 ha hb) (j4 hb ha)
lemma j6 {v a:W}
 (hv:dj v) (ha:cn v a):a6 (bJ v a):=
 ⟨aB (cF hv) ha.1,
  fun u h=>let ⟨hne,hf⟩:=(cl (cF hv) ha.1).1 h
   (ha.2.1 u hf).resolve_left hne,
  fun w h=>((dn (cF hv) ha.1).1 h).elim (· ▸ hv) (ha.2.2 w)⟩
lemma l0 {v a:W}
 (ha:cn v a):cn v (fZ a):=
 ⟨ar ha.1 bK,
  fun u h=>((bW ha.1 bK).1 h).elim (ha.2.1 u)
   (fun h'=>(d3 u h').elim),
  fun w h=>((dC ha.1 bK).1 h).elim (ha.2.2 w)
   (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)⟩
lemma pm {v a:W}
 (hv:dj v) (ha:cn v a):a6 (ka v a):=j5 (j6 hv (l0 ha))
lemma np {a b:W}
 (ha:ba a) (hb:ba b):a6 (hH a b):=
 ⟨bS (ah ha) (ah hb),
  fun u h=>((dB (ah ha) (ah hb)).1 h).elim
   (· ▸ ha) (· ▸ hb),
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma gL {a b:W}
 (ha:ba a) (hb:ba b):a6 (bn a b):=
 ⟨ai (ah ha) (ah hb),
  fun u h=>((cp (ah ha) (ah hb)).1 h).elim
   (· ▸ ha) (· ▸ hb),
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma nq {a:W}
 (ha:ba a):a6 (fh a):=
 ⟨cc (ah ha),
  fun u h=>((fA (ah ha)).1 h) ▸ ha,
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma gl {v c φ:W}
 (hc:ba c) (hφ:cn v φ):a6 (az v c φ):=
 ⟨a8 (ah hc) hφ.1,
  fun u hu=>(go (ah hc) hφ.1 hu).elim
   (fun ⟨hne,hf⟩=>(hφ.2.1 u hf).resolve_left hne) (fun ⟨e,_⟩=>e ▸ hc),
  fun w hw=>hφ.2.2 w ((iF (ah hc) hφ.1).1 hw)⟩
lemma jn {v a b:W}
 (ha:cn v a) (hb:cn v b):cn v (bz a b):=
 ⟨ar ha.1 hb.1,
  fun u h=>((bW ha.1 hb.1).1 h).elim (ha.2.1 u) (hb.2.1 u),
  fun w h=>((dC ha.1 hb.1).1 h).elim (ha.2.2 w) (hb.2.2 w)⟩
lemma nr {v a b:W}
 (ha:cn v a) (hb:cn v b):cn v (e7 a b):=
 l0 (jn ha (l0 hb))
lemma qC {v a b:W}
 (ha:cn v a) (hb:cn v b):cn v (px a b):=jn (l0 ha) hb
lemma pQ {v a b:W}
 (ha:cn v a) (hb:cn v b):cn v (j9 a b):=
 nr (jn ha hb) (jn hb ha)
lemma nG {v a b:W}
 (ha:a=v∨ba a) (hb:b=v∨ba b) (hv:E v O):
 cn v (hH a b):=by
 have oa:E a O:=ha.elim (· ▸ hv) ah
 have ob:E b O:=hb.elim (· ▸ hv) ah
 exact ⟨bS oa ob,fun u h=>((dB oa ob).1 h).elim (· ▸ ha) (· ▸ hb),
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma g7 {v a b:W}
 (ha:a=v∨ba a) (hb:b=v∨ba b) (hv:E v O):
 cn v (bn a b):=by
 have oa:E a O:=ha.elim (· ▸ hv) ah
 have ob:E b O:=hb.elim (· ▸ hv) ah
 exact ⟨ai oa ob,fun u h=>((cp oa ob).1 h).elim (· ▸ ha) (· ▸ hb),
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma ns {v a:W}
 (ha:a=v∨ba a) (hv:E v O):cn v (fh a):=by
 have oa:E a O:=ha.elim (· ▸ hv) ah
 exact ⟨cc oa,fun u h=>((fA oa).1 h) ▸ ha,
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma mE {v n i g a:W}
 (hv:E v O) (hn:E n O) (hi:E i O)
 (hg:bs g (am n) O)
 (hgo : ∀ r,E r (am n)→aC g r=v∨ba (aC g r))
 (ha:a=v∨ba a):cn v (dd n i g a):=by
 have oa:E a O:=ha.elim (· ▸ hv) ah
 exact ⟨bB hn hi hg oa,
  fun u h=>((df hn hi hg oa).1 h).elim (· ▸ ha) fun ⟨r,hr,e⟩=>e ▸ hgo r hr,
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma ks:
 ¬ E (cr:W) aj∧
 (∀ ψ:W,a6 ψ→cX aj ψ→E ψ aj)∧
 (∀ a b:W,a6 a→a6 b→
  (E (bz a b) aj↔(E a aj→E b aj)))∧
 (∀ v φ:W,E v O→E φ aG→a6 (bJ v φ)→
  (E (bJ v φ) aj ↔ ∀ c:W,ba c→E (az v c φ) aj)):=by
 have hS : ∀ s:W,E s kq→gA s:=fun s hs=>
  j3 (k0.1 ((af (k:=0)
   (P:=fun _ σ => ∀ k,E k (am (am (bu σ))) → ¬ cX (ls k) cr)
   i6 (default:Fin 0→W) l8 s).1 hs).1)
 exact (l6 hS (lu (W:=W))).2
lemma dh {a b:W}
 (ha:a6 a) (hb:a6 b):
 E (bz a b) aj↔(E a aj→E b aj):=
 ks.2.2.1 a b ha hb
lemma h7 {a:W}
 (ha:a6 a):E (fZ a) aj ↔ ¬ E a aj:=
 (dh ha oP).trans ⟨fun h ha'=>ks.1 (h ha'),fun h ha'=>(h ha').elim⟩
lemma qk {a b:W}
 (ha:a6 a) (hb:a6 b):
 E (px a b) aj↔E a aj∨E b aj:=
 (dh (j5 ha) hb).trans ((imp_congr_left (h7 ha)).trans
  ⟨fun h=>if h1:E a aj then Or.inl h1 else Or.inr (h h1),
   fun h hn=>h.elim (fun h1=>(hn h1).elim) id⟩)
lemma gE {a b:W}
 (ha:a6 a) (hb:a6 b):
 E (e7 a b) aj↔E a aj∧E b aj:=
 (h7 (j4 ha (j5 hb))).trans
  ((not_congr ((dh ha (j5 hb)).trans (imp_congr_right fun _=>h7 hb))).trans
   ⟨fun h=>⟨Classical.not_not.1 fun hn=>h fun h1=>(hn h1).elim,
    Classical.not_not.1 fun hn=>h fun _=>hn⟩,
    fun ⟨h1,h2⟩ h=>h h1 h2⟩)
lemma nH {a b:W}
 (ha:a6 a) (hb:a6 b):
 E (j9 a b) aj↔(E a aj↔E b aj):=
 (gE (j4 ha hb) (j4 hb ha)).trans
  ((and_congr (dh ha hb) (dh hb ha)).trans
   ⟨fun ⟨h1,h2⟩=>⟨h1,h2⟩,fun h=>⟨h.1,h.2⟩⟩)
lemma dq {v φ:W}
 (hv:dj v) (hφ:cn v φ):
 E (bJ v φ) aj ↔ ∀ c,ba c→E (az v c φ) aj:=
 ks.2.2.2 v φ (cF hv) hφ.1 (j6 hv hφ)
lemma ga {v t a:W}
 (ht:E t O) (ha:E a aG):az v t (fZ a)=fZ (az v t a):=by
 rw [fZ,a9 ht ha bK,eJ ht];rfl
lemma m6 {v t a b:W}
 (ht:E t O) (ha:E a aG) (hb:E b aG):
 az v t (px a b)=px (az v t a) (az v t b):=by
 rw [px,a9 ht (aV ha) hb,ga ht ha];rfl
lemma dr {v t a b:W}
 (ht:E t O) (ha:E a aG) (hb:E b aG):
 az v t (e7 a b)=e7 (az v t a) (az v t b):=by
 rw [e7,ga ht (ar ha (aV hb)),
  a9 ht ha (aV hb),ga ht hb];rfl
lemma ig {v t a b:W}
 (ht:E t O) (ha:E a aG) (hb:E b aG):
 az v t (j9 a b)=j9 (az v t a) (az v t b):=by
 rw [j9,dr ht (ar ha hb) (ar hb ha),
  a9 ht ha hb,a9 ht hb ha];rfl
lemma ek {v t w a:W}
 (ht:E t O) (hw:E w O) (ha:E a aG) (hne:w≠v):
 az v t (ka w a)=ka w (az v t a):=by
 rw [ka,ga ht (aB hw (aV ha)),
  a3 ht hw (aV ha) hne,ga ht ha];rfl
lemma iG {v φ:W}
 (hv:dj v) (hφ:cn v φ):
 E (ka v φ) aj ↔ ∃ c,ba c∧E (az v c φ) aj:=by
 rw [ka,h7 (j6 hv (l0 hφ)),dq hv (l0 hφ)]
 refine ⟨fun h=>Classical.not_not.1 fun hn=>h fun c hc => ?_,fun ⟨c,hc,hs⟩ h => ?_⟩
 · rw [ga (ah hc) hφ.1]
   exact (h7 (gl hc hφ)).2 fun hs=>hn ⟨c,hc,hs⟩
 · have hc':=h c hc;rw [ga (ah hc) hφ.1] at hc'
   exact (h7 (gl hc hφ)).1 hc' hs
lemma g5 {v c₁ c₂ φ:W}
 (hv:E v O) (h1:ba c₁) (h2:ba c₂) (hφ:cn v φ)
 (heq:E (hH c₁ c₂) aj) (hs:E (az v c₁ φ) aj):
 E (az v c₂ φ) aj:=by
 have sf1:bH v c₁ φ:=
  g2 hφ.1 fun hb=>jd (hφ.2.2 c₁ hb) h1
 have sf2:bH v c₂ φ:=
  g2 hφ.1 fun hb=>jd (hφ.2.2 c₂ hb) h2
 have hax:E (bz (hH c₁ c₂) (bz (az v c₁ φ) (az v c₂ φ))) aj:=
  ks.2.1 _ (j4 (np h1 h2) (j4 (gl h1 hφ) (gl h2 hφ)))
   (jV aj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨v,c₁,c₂,φ,hv,ah h1,ah h2,hφ.1,sf1,sf2,rfl⟩))))))))
 exact (dh (gl h1 hφ) (gl h2 hφ)).1
  ((dh (np h1 h2) (j4 (gl h1 hφ) (gl h2 hφ))).1 hax heq) hs
end
lemma aA {W:Type} [setLang.Structure W] [W ⊨ zfcTheory] (v t:W):
 aX v t v=t:=if_pos rfl
section
variable {W:Type} [setLang.Structure W] [W ⊨ zfcTheory]
lemma a5 {v t c:W}
 (hv:dj v) (hc:ba c):aX v t c=c:=
 if_neg fun e=>jd (e ▸ hv) hc
lemma iL {c:W} (hc:ba c):
 E (hH c c) aj:=
 ks.2.1 _ (np hc hc) (jV aj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
  (Or.inr (Or.inl ⟨c,ah hc,rfl⟩))))))))
lemma kA {a b:W}
 (ha:ba a) (hb:ba b) (h:E (hH a b) aj):E (hH b a) aj:=by
 have h0:=ac (W:=W) 0
 have h':=g5 h0 ha hb (nG (Or.inl rfl) (Or.inr ha) h0) h (by
  rw [cP (ah ha) h0 (ah ha),aA,
   a5 (ak 0) ha];exact iL ha)
 rwa [cP (ah hb) h0 (ah ha),aA,
  a5 (ak 0) ha] at h'
lemma oo {a b c:W}
 (ha:ba a) (hb:ba b) (hc:ba c)
 (h1:E (hH a b) aj) (h2:E (hH b c) aj):E (hH a c) aj:=by
 have h0:=ac (W:=W) 0
 have h':=g5 h0 hb hc (nG (Or.inr ha) (Or.inl rfl) h0) h2 (by
  rwa [cP (ah hb) (ah ha) h0,
   a5 (ak 0) ha,aA])
 rwa [cP (ah hc) (ah ha) h0,
  a5 (ak 0) ha,aA] at h'
lemma nY {a₁ a₂ b₁ b₂:W}
 (ha1:ba a₁) (ha2:ba a₂) (hb1:ba b₁) (hb2:ba b₂)
 (ea:E (hH a₁ a₂) aj) (eb:E (hH b₁ b₂) aj)
 (hm:E (bn a₁ b₁) aj):E (bn a₂ b₂) aj:=by
 have h0:=ac (W:=W) 0
 have m1:=g5 h0 ha1 ha2 (g7 (Or.inl rfl) (Or.inr hb1) h0) ea (by
  rwa [aM (ah ha1) h0 (ah hb1),
   aA,a5 (ak 0) hb1])
 rw [aM (ah ha2) h0 (ah hb1),
  aA,a5 (ak 0) hb1] at m1
 have m2:=g5 h0 hb1 hb2 (g7 (Or.inr ha2) (Or.inl rfl) h0) eb (by
  rwa [aM (ah hb1) (ah ha2) h0,
   a5 (ak 0) ha2,aA])
 rwa [aM (ah hb2) (ah ha2) h0,
  a5 (ak 0) ha2,aA] at m2
lemma nI {a b:W}
 (ha:ba a) (hb:ba b) (e:E (hH a b) aj)
 (hz:E (fh a) aj):E (fh b) aj:=by
 have h0:=ac (W:=W) 0
 have h:=g5 h0 ha hb (ns (Or.inl rfl) h0) e (by
  rwa [cG (ah ha) h0,aA])
 rwa [cG (ah hb) h0,aA] at h
lemma o5 {v φ:W}
 (h:aE ay [v] φ):cn v φ:=
 ⟨h.1,fun u hu=>(h.2.2 u hu).elim (fun m=>Or.inl (List.mem_singleton.1 m))
  (fun ⟨_,hr,_⟩=>(aJ _ hr).elim),h.2.1⟩
lemma fI:
 ∃ c:W,ba c∧E (fh c) aj∧
  ∀ y,ba y→(E (fh y) aj↔E (hH c y) aj):=by
 have om:=ac (W:=W)
 have ne20:(H 2:W)≠H 0:=fun e=>by have:=aK e;omega
 have hb:cn (H 0)
  (e7 (fh (H 0)) (bJ (H 2) (bz (fh (H 2))
   (hH (H 2) (H 0))))):=
  o5 (eD (jA (om 0) (by simp))
   (ct (ak 1) (cT (jA (om 2) (by simp))
    (lL (om 2) (om 0) (by simp) (by simp)))))
 obtain ⟨c,hc,hs⟩:=(iG (ak 0) hb).1 oF
 have co:=ah hc
 rw [dr co (cc (om 0))
  (aB (om 2) (ar (cc (om 2)) (bS (om 2) (om 0)))),
  cG co (om 0),aA,
  a3 co (om 2) (ar (cc (om 2)) (bS (om 2) (om 0))) ne20,
  a9 co (cc (om 2)) (bS (om 2) (om 0)),
  cG co (om 2),aX,if_neg ne20,
  cP co (om 2) (om 0),aX,if_neg ne20,aA] at hs
 have h2:=jn (ns (Or.inl rfl) (om 2)) (nG (Or.inl rfl) (Or.inr hc) (om 2))
 obtain ⟨hzc,hunq⟩:=(gE (nq hc) (j6 (ak 1) h2)).1 hs
 refine ⟨c,hc,hzc,fun y hy=>⟨fun hzy => ?_,fun heq=>nI hc hy heq hzc⟩⟩
 have yo:=ah hy
 have hy':=(dq (ak 1) h2).1 hunq y hy
 rw [a9 yo (cc (om 2)) (bS (om 2) co),
  cG yo (om 2),aA,
  cP yo (om 2) co,aA,a5 (ak 1) hc] at hy'
 exact kA hy hc ((dh (nq hy) (np hy hc)).1 hy' hzy)
def bY:
 ∀ (k:ℕ),(Fin k→W)→W
 | 0,_=>ay
 | k+1,cs=>dJ (aP (H k) (cs (Fin.last k))) (bY k (Fin.init cs))
lemma oQ : ∀ (k:ℕ),ab k (fun cs=>bY k cs)
 | 0=>dS
 | k+1=>
  lP (b5 (bm k) (ad (Fin.last k)))
   (bo ((oQ k).reindex (Fin.cases (0:Fin (k+2))
    (fun r=>r.castSucc.succ))) fun _ _ _ _ _=>Iff.rfl)
lemma gB:
 ∀ {k:ℕ} (cs:Fin k→W) (p:W),
  E p (bY k cs) ↔ ∃ r:Fin k,p=aP (H r.1) (cs r)
 | 0,_,p=>⟨fun h=>(aJ p h).elim,fun ⟨r,_⟩=>elim0 r⟩
 | k+1,cs,p=>by
  rw [bY,bc,gB (Fin.init cs) p]
  constructor
  · rintro (⟨r,e⟩ | e)
    · exact ⟨r.castSucc,e⟩
    · exact ⟨Fin.last k,e⟩
  · rintro ⟨r,e⟩
    exact lastCases (motive:=fun r=>p=aP (H r.1) (cs r)→_)
     (fun e=>Or.inr e) (fun j e=>Or.inl ⟨j,e⟩) r e
lemma j7 {k:ℕ}
 (cs:Fin k→W):eF (bY k cs) (H k):=
 ⟨⟨fun p hp=>by obtain ⟨_,e⟩:=(gB cs p).1 hp;exact ⟨_,_,e⟩,
  fun _ _ _ h1 h2=>by
   obtain ⟨r1,e1⟩:=(gB cs _).1 h1
   obtain ⟨r2,e2⟩:=(gB cs _).1 h2
   rcases aD e1 with ⟨ea1,ey1⟩;rcases aD e2 with ⟨ea2,ey2⟩
   exact ey1.trans ((congrArg cs (Fin.ext (aK (ea1.symm.trans ea2)))).trans ey2.symm)⟩,
  fun a=>⟨fun ha=>by
   obtain ⟨j,hj,rfl⟩:=bl.1 ha
   exact ⟨cs ⟨j,hj⟩,(gB cs _).2 ⟨⟨j,hj⟩,rfl⟩⟩,
   fun ⟨_,hp⟩=>by
    obtain ⟨r,e⟩:=(gB cs _).1 hp
    rw [(aD e).1];exact cB r.2⟩⟩
lemma fe {k:ℕ}
 (cs:Fin k→W) (r:Fin k):aC (bY k cs) (H r.1)=cs r:=
 fx (j7 cs).1 ((gB cs _).2 ⟨r,rfl⟩)
lemma b9 {k:ℕ}
 {cs:Fin k→W} (hcs : ∀ r,E (cs r) O):
 bs (bY k cs) (H k) O:=
 ⟨j7 cs,fun _ _ hp=>by
  obtain ⟨r,e⟩:=(gB cs _).1 hp
  rw [(aD e).2];exact hcs r⟩
lemma gs {k:ℕ}
 (cs:Fin k→W) {g:W} (hg:eF g (H k))
 (happ : ∀ r:Fin k,aC g (H r.1)=cs r):g=bY k cs:=
 jQ hg (j7 cs) rfl fun a ha=>by
  obtain ⟨j,hj,rfl⟩:=bl.1 ha
  rw [happ ⟨j,hj⟩,fe cs ⟨j,hj⟩]
lemma i8 (n:ℕ) {i y:W}
 (hi:E i O) {cs:Fin (n+1)→W} (hcs : ∀ r,ba (cs r)) (hy:ba y):
 a6 (dd (H n) i (bY (n+1) cs) y):=by
 have hg:bs (bY (n+1) cs) (am (H n)) O:=
  b9 fun r=>ah (hcs r)
 exact ⟨bB (ac n) hi hg (ah hy),
  fun u hu=>((df (ac n) hi hg (ah hy)).1 hu).elim
   (· ▸ hy) fun ⟨r,hr,e⟩=>by
    change E r (H (n+1)) at hr;obtain ⟨j,hj,rfl⟩:=bl.1 hr
    rw [fe cs ⟨j,hj⟩] at e;exact e ▸ hcs ⟨j,hj⟩,
  fun _ h=>(bf ⟨by omega,by omega⟩ h).elim⟩
lemma lO (n c:ℕ)
 {x y:Fin (n+1)→W} {u v:W}
 (hx : ∀ r,ba (x r)) (hy : ∀ r,ba (y r)) (hu:ba u) (hv:ba v)
 (exy : ∀ r,E (hH (x r) (y r)) aj) (euv:E (hH u v) aj)
 (hf:E (dd (H n) (H c) (bY (n+1) x) u) aj):
 E (dd (H n) (H c) (bY (n+1) y) v) aj:=by
 have om:=ac (W:=W)
 have step_arg : ∀ (m:ℕ),m≤n+1→
  E (dd (H n) (H c)
   (bY (n+1) (fun r=>if r.1 < m then y r else x r)) u) aj:=by
  intro m;induction m with
  | zero=>intro _;simpa using hf
  | succ m ih=>
   intro hm
   have hprev:=ih (Nat.le_of_succ_le hm)
   let f1:Fin (n+1)→W:=fun r=>if r.1 < m then y r else x r
   let f2:Fin (n+1)→W:=fun r=>if r.1 < m+1 then y r else x r
   let g0:Fin (n+1)→W:=fun r=>if r.1=m then H 0 else f1 r
   have hf1o : ∀ r,ba (f1 r):=fun r=>by dsimp only [f1];split_ifs;exacts [hy r,hx r]
   have hg0:bs (bY (n+1) g0) (am (H n)) O:=
    b9 fun r=>by
     dsimp only [g0];split_ifs;exacts [om 0,ah (hf1o r)]
   have hφ:cn (H 0) (dd (H n) (H c) (bY (n+1) g0) u):=
    mE (om 0) (om n) (om c) hg0 (fun r hr=>by
     change E r (H (n+1)) at hr;obtain ⟨j,hj,rfl⟩:=bl.1 hr
     rw [fe g0 ⟨j,hj⟩];dsimp only [g0]
     split_ifs;exacts [Or.inl rfl,Or.inr (hf1o ⟨j,hj⟩)]) (Or.inr hu)
   have sw_g : ∀ (t:W),ba t→
    hJ (H 0) t (H n) (bY (n+1) g0)=
     bY (n+1) (fun r=>if r.1=m then t else f1 r):=fun t ht=>
    gs _ (cM (ah ht) hg0).1 fun r=>by
     rw [dR (cB r.2),fe g0 r];dsimp only [g0]
     split_ifs;exacts [aA _ _,a5 (ak 0) (hf1o r)]
   have ef1:(fun r:Fin (n+1)=>if r.1=m then x ⟨m,hm⟩ else f1 r)=f1:=by
    ext r;dsimp only [f1];split_ifs with e h
    · omega
    · exact congrArg x (Fin.ext e.symm)
    · rfl
    · rfl
   have ef2:(fun r:Fin (n+1)=>if r.1=m then y ⟨m,hm⟩ else f1 r)=f2:=by
    ext r;dsimp only [f1,f2];split_ifs with e h1 h2 <;>
     first | rfl | omega | exact congrArg y (Fin.ext e.symm)
   have h':=g5 (om 0) (hx ⟨m,hm⟩) (hy ⟨m,hm⟩) hφ (exy ⟨m,hm⟩) (by
    rw [c4 (ah (hx ⟨m,hm⟩)) (om n) (om c) hg0 (ah hu),
     sw_g _ (hx ⟨m,hm⟩),ef1,a5 (ak 0) hu];exact hprev)
   rwa [c4 (ah (hy ⟨m,hm⟩)) (om n) (om c) hg0 (ah hu),
    sw_g _ (hy ⟨m,hm⟩),ef2,a5 (ak 0) hu] at h'
 have hy_all:E (dd (H n) (H c) (bY (n+1) y) u) aj:=by
  have h:=step_arg (n+1) (Nat.le_refl _)
  rwa [show (fun r:Fin (n+1)=>if r.1 < n+1 then y r else x r)=y from by
   ext r;exact if_pos r.2] at h
 have hgy:bs (bY (n+1) y) (am (H n)) O:=
  b9 fun r=>ah (hy r)
 have hφ:cn (H 0) (dd (H n) (H c) (bY (n+1) y) (H 0)):=
  mE (om 0) (om n) (om c) hgy (fun r hr=>by
   change E r (H (n+1)) at hr;obtain ⟨j,hj,rfl⟩:=bl.1 hr
   rw [fe y ⟨j,hj⟩];exact Or.inr (hy ⟨j,hj⟩)) (Or.inl rfl)
 have sw_id : ∀ (t:W),ba t→
  hJ (H 0) t (H n) (bY (n+1) y)=bY (n+1) y:=
  fun t ht=>gs y (cM (ah ht) hgy).1 fun r=>by
   rw [dR (cB r.2),fe y r]
   exact a5 (ak 0) (hy r)
 have h':=g5 (om 0) hu hv hφ euv (by
  rwa [c4 (ah hu) (om n) (om c) hgy (om 0),sw_id u hu,aA])
 rwa [c4 (ah hv) (om n) (om c) hgy (om 0),sw_id v hv,aA] at h'
def aI (base:ℕ):
 ∀ {k:ℕ},(Fin k→W)→W→W
 | 0,_,φ=>φ
 | _+1,cs,φ=>aI (base+1) (tail cs) (az (H (2 * base)) (cs 0) φ)
def dL (base:ℕ):
 ∀ {k:ℕ},(Fin k→W)→W→W
 | 0,_,a=>a
 | _+1,cs,a=>dL (base+1) (tail cs) (aX (H (2 * base)) (cs 0) a)
lemma l9:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {c:W},ba c→dL base cs c=c
 | _,0,_,_,_,_=>rfl
 | b,_+1,_,hcs,_,hc=>by
  rw [dL,a5 (ak b) hc]
  exact l9 (b+1) (fun r=>hcs r.succ) hc
lemma gQ:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ (r:Fin k),dL base cs (H (2 * (base+r.1)))=cs r
 | _,0,_,_,r=>elim0 r
 | b,_+1,_,hcs,r=>Fin.cases
  (by
   simp only [dL,Fin.val_zero,Nat.add_zero,aA]
   exact l9 (b+1) (fun j=>hcs j.succ) (hcs 0))
  (fun j=>by
   simp only [dL,Fin.val_succ]
   rw [aX,if_neg (fun e=>by have:=aK e;omega),
    show 2 * (b+(j.1+1))=2 * (b+1+j.1) from by omega]
   exact gQ (b+1) (fun i=>hcs i.succ) j) r
lemma c5:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W} {v:W},
  (∀ r:Fin k,v≠H (2 * (base+r.1)))→dL base cs v=v
 | _,0,_,_,_=>rfl
 | b,_+1,_,_,hv=>by
  rw [dL,aX,if_neg (by simpa using hv 0)]
  exact c5 (b+1) fun j=>by
   simpa [show b+1+j.1=b+(j.1+1) from by omega]
    using hv j.succ
lemma bp:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {φ:W},E φ aG→E (aI base cs φ) aG
 | _,0,_,_,_,hφ=>hφ
 | b,_+1,_,hcs,_,hφ=>bp (b+1) (fun r=>hcs r.succ)
  (a8 (ah (hcs 0)) hφ)
lemma fM:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {w φ:W},E φ aG→(ce w (aI base cs φ)↔ce w φ)
 | _,0,_,_,_,_,_=>Iff.rfl
 | b,_+1,_,hcs,_,_,hφ=>
  (fM (b+1) (fun r=>hcs r.succ)
   (a8 (ah (hcs 0)) hφ)).trans
   (iF (ah (hcs 0)) hφ)
lemma fW:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {u φ:W},E φ aG→aW u (aI base cs φ)→
   ba u∨(aW u φ ∧ ∀ r:Fin k,u≠H (2 * (base+r.1)))
 | _,0,_,_,_,_,_,hu=>Or.inr ⟨hu,fun r=>elim0 r⟩
 | b,_+1,cs,hcs,u,φ,hφ,hu=>by
  rcases fW (b+1) (fun r=>hcs r.succ)
   (a8 (ah (hcs 0)) hφ) hu with ho | ⟨hf1,hne⟩
  · exact Or.inl ho
  · rcases go (ah (hcs 0)) hφ hf1 with ⟨hne0,hf0⟩ | ⟨rfl,_⟩
    · refine Or.inr ⟨hf0,fun r=>Fin.cases (by simpa using hne0) (fun j => ?_) r⟩
      simpa [show b+(j.1+1)=b+1+j.1 from by omega]
       using hne j
    · exact Or.inl (hcs 0)
lemma i9:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  aI base cs (cr:W)=cr
 | _,0,_,_=>rfl
 | b,_+1,_,hcs=>by
  rw [aI,eJ (ah (hcs 0))]
  exact i9 (b+1) (fun r=>hcs r.succ)
lemma c6:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {x y:W},E x aG→E y aG→
   aI base cs (bz x y)=
    bz (aI base cs x) (aI base cs y)
 | _,0,_,_,_,_,_,_=>rfl
 | b,_+1,_,hcs,_,_,hx,hy=>by
  have h0:=ah (hcs 0)
  rw [aI,a9 h0 hx hy]
  exact c6 (b+1) (fun r=>hcs r.succ) (a8 h0 hx) (a8 h0 hy)
lemma e5 (base:ℕ) {k:ℕ}
 {cs:Fin k→W} (hcs : ∀ r,ba (cs r)) {x:W} (hx:E x aG):
 aI base cs (fZ x)=fZ (aI base cs x):=by
 rw [fZ,c6 base hcs hx bK,i9 base hcs];rfl
lemma eC (base:ℕ) {k:ℕ}
 {cs:Fin k→W} (hcs : ∀ r,ba (cs r)) {x y:W} (hx:E x aG) (hy:E y aG):
 aI base cs (e7 x y)=e7 (aI base cs x) (aI base cs y):=by
 rw [e7,e5 base hcs (ar hx (aV hy)),
  c6 base hcs hx (aV hy),e5 base hcs hy];rfl
lemma lv (base:ℕ) {k:ℕ}
 {cs:Fin k→W} (hcs : ∀ r,ba (cs r)) {x y:W} (hx:E x aG) (hy:E y aG):
 aI base cs (j9 x y)=j9 (aI base cs x) (aI base cs y):=by
 rw [j9,eC base hcs (ar hx hy) (ar hy hx),
  c6 base hcs hx hy,c6 base hcs hy hx];rfl
lemma kt:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {x y:W},E x O→E y O→
   aI base cs (hH x y)=hH (dL base cs x) (dL base cs y)
 | _,0,_,_,_,_,_,_=>rfl
 | b,_+1,_,hcs,_,_,hx,hy=>by
  have h0:=ah (hcs 0)
  rw [aI,cP h0 hx hy]
  exact kt (b+1) (fun r=>hcs r.succ)
   (aQ h0 hx) (aQ h0 hy)
lemma gm:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {x y:W},E x O→E y O→
   aI base cs (bn x y)=bn (dL base cs x) (dL base cs y)
 | _,0,_,_,_,_,_,_=>rfl
 | b,_+1,_,hcs,_,_,hx,hy=>by
  have h0:=ah (hcs 0)
  rw [aI,aM h0 hx hy]
  exact gm (b+1) (fun r=>hcs r.succ)
   (aQ h0 hx) (aQ h0 hy)
lemma li:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {x:W},E x O→aI base cs (fh x)=fh (dL base cs x)
 | _,0,_,_,_,_=>rfl
 | b,_+1,_,hcs,_,hx=>by
  have h0:=ah (hcs 0)
  rw [aI,cG h0 hx]
  exact li (b+1) (fun r=>hcs r.succ) (aQ h0 hx)
lemma ch:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {v x:W},E v O→E x aG→(∀ r:Fin k,v≠H (2 * (base+r.1)))→
   aI base cs (bJ v x)=bJ v (aI base cs x)
 | _,0,_,_,_,_,_,_,_=>rfl
 | b,_+1,_,hcs,v,x,hv,hx,hne=>by
  have h0:=ah (hcs 0)
  rw [aI,a3 h0 hv hx (by simpa using hne 0)]
  exact ch (b+1) (fun r=>hcs r.succ) hv (a8 h0 hx) fun j=>by
   simpa [show b+1+j.1=b+(j.1+1) from by omega]
    using hne j.succ
lemma eo (base:ℕ) {k:ℕ}
 {cs:Fin k→W} (hcs : ∀ r,ba (cs r)) {v x:W} (hv:E v O) (hx:E x aG)
 (hne : ∀ r:Fin k,v≠H (2 * (base+r.1))):
 aI base cs (ka v x)=ka v (aI base cs x):=by
 rw [ka,e5 base hcs (aB hv (aV hx)),
  ch base hcs hv (aV hx) hne,e5 base hcs hx];rfl
lemma iA:
 ∀ (base:ℕ) {k:ℕ} (cs:Fin k→W) (c φ:W),
  aI base (snoc cs c) φ=
   az (H (2 * (base+k))) c (aI base cs φ)
 | b,0,cs,c,φ=>by
  have h0:(snoc cs c:Fin 1→W) 0=c:=by simp [snoc]
  simp [aI,h0]
 | b,k+1,cs,c,φ=>by
  have h0:(snoc cs c:Fin (k+1+1)→W) 0=cs 0:=by simp [snoc]
  have htl:tail (@snoc (k+1) (fun _=>W) cs c)=
   @snoc k (fun _=>W) (tail cs) c:=
   funext fun j=>by
    by_cases hj:j.1 < k
    · have h1 := @snoc_castSucc (k+1) (fun _=>W) c cs ⟨j.1+1,Nat.succ_lt_succ hj⟩
      have h2 := @snoc_castSucc k (fun _=>W) c (tail cs) ⟨j.1,hj⟩
      exact h1.trans h2.symm
    · have ej:j=Fin.last k:=Fin.ext (by have:=j.2;dsimp;omega)
      subst ej
      have h1 := @snoc_last (k+1) (fun _=>W) c cs
      have h2 := @snoc_last k (fun _=>W) c (tail cs)
      exact h1.trans h2.symm
  rw [aI,h0,htl,iA (b+1) (tail cs) c,
   show b+1+k=b+(k+1) from by omega];rfl
lemma nt
 {v₁ v₂ c₁ c₂ φ:W} (hv1:dj v₁) (hv2:dj v₂) (hne:v₁≠v₂)
 (hc1:ba c₁) (hc2:ba c₂) (hφ:E φ aG):
 az v₁ c₁ (az v₂ c₂ φ)=az v₂ c₂ (az v₁ c₁ φ):=by
 have o1:=ah hc1;have o2:=ah hc2
 have sw : ∀ a,aX v₁ c₁ (aX v₂ c₂ a)=aX v₂ c₂ (aX v₁ c₁ a):=fun a=>by
  by_cases e2:a=v₂
  · subst e2
    have h1:aX v₁ c₁ a=a:=if_neg hne.symm
    rw [aA,a5 hv1 hc2,h1,aA]
  · have h2:aX v₂ c₂ a=a:=if_neg e2
    rw [h2]
    by_cases e1:a=v₁
    · subst e1;rw [aA,a5 hv2 hc1]
    · have h1:aX v₁ c₁ a=a:=if_neg e1
      rw [h1];exact (if_neg e2).symm
 let dP:aR 5 (fun u=>az (tail u 0) (tail u 2)
  (az (tail u 1) (tail u 3) (u 0))=
  az (tail u 1) (tail u 3) (az (tail u 0) (tail u 2) (u 0))):=
  cW (io (ad 0).wk (ad 2).wk (io (ad 1).wk (ad 3).wk J))
   (io (ad 1).wk (ad 3).wk (io (ad 0).wk (ad 2).wk J))
 refine iE (k:=4)
  (P:=fun p z=>az (p 0) (p 2) (az (p 1) (p 3) z)=
   az (p 1) (p 3) (az (p 0) (p 2) z))
  dP ![v₁,v₂,c₁,c₂] (fun z hz => ?_) φ hφ
 have unpack : ∀ {q},E q (eV (k:=4)
  (P:=fun p z=>az (p 0) (p 2) (az (p 1) (p 3) z)=
   az (p 1) (p 3) (az (p 0) (p 2) z)) dP ![v₁,v₂,c₁,c₂] aG)→
  E q aG∧az v₁ c₁ (az v₂ c₂ q)=az v₂ c₂ (az v₁ c₁ q):=
  fun {q} h=>(af (k:=4)
   (P:=fun p z=>az (p 0) (p 2) (az (p 1) (p 3) z)=
    az (p 1) (p 3) (az (p 0) (p 2) z)) dP ![v₁,v₂,c₁,c₂] aG q).1 h
 rcases hz with rfl | ⟨a,b,ha0,hb0,rfl⟩ | ⟨w,a,hw,ha0,rfl⟩ |
  ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨n,i,g,a,hn,hi,hg,ha,rfl⟩
 · change az v₁ c₁ (az v₂ c₂ cr)=az v₂ c₂ (az v₁ c₁ cr)
   simp only [eJ o2,eJ o1]
 · obtain ⟨ha,iha⟩:=unpack ha0;obtain ⟨hb,ihb⟩:=unpack hb0
   change az v₁ c₁ (az v₂ c₂ (bz a b))=az v₂ c₂ (az v₁ c₁ (bz a b))
   rw [a9 (v:=v₂) o2 ha hb,
    a9 (v:=v₁) o1 (a8 o2 ha) (a8 o2 hb),
    a9 (v:=v₁) o1 ha hb,
    a9 (v:=v₂) o2 (a8 o1 ha) (a8 o1 hb)]
   exact congrArg₂ bz iha ihb
 · obtain ⟨ha,iha⟩:=unpack ha0
   change az v₁ c₁ (az v₂ c₂ (bJ w a))=az v₂ c₂ (az v₁ c₁ (bJ w a))
   by_cases ew1:w=v₁
   · subst ew1
     rw [a3 (v:=v₂) o2 hw ha hne,
      fd (v:=w) hw o1 (a8 o2 ha),
      fd (v:=w) hw o1 ha,
      a3 (v:=v₂) o2 hw ha hne]
   · by_cases ew2:w=v₂
     · subst ew2
       rw [fd (v:=w) hw o2 ha,
        a3 (v:=v₁) o1 hw ha hne.symm,
        fd (v:=w) hw o2 (a8 o1 ha)]
     · rw [a3 (v:=v₂) o2 hw ha ew2,
        a3 (v:=v₁) o1 hw (a8 o2 ha) ew1,
        a3 (v:=v₁) o1 hw ha ew1,
        a3 (v:=v₂) o2 hw (a8 o1 ha) ew2]
       exact congrArg (bJ w) iha
 · change az v₁ c₁ (az v₂ c₂ (hH a b))=az v₂ c₂ (az v₁ c₁ (hH a b))
   rw [cP (v:=v₂) o2 ha hb,
    cP (v:=v₁) o1 (aQ o2 ha) (aQ o2 hb),
    cP (v:=v₁) o1 ha hb,
    cP (v:=v₂) o2 (aQ o1 ha) (aQ o1 hb),sw a,sw b]
 · change az v₁ c₁ (az v₂ c₂ (bn a b))=az v₂ c₂ (az v₁ c₁ (bn a b))
   rw [aM (v:=v₂) o2 ha hb,
    aM (v:=v₁) o1 (aQ o2 ha) (aQ o2 hb),
    aM (v:=v₁) o1 ha hb,
    aM (v:=v₂) o2 (aQ o1 ha) (aQ o1 hb),sw a,sw b]
 · change az v₁ c₁ (az v₂ c₂ (fh a))=az v₂ c₂ (az v₁ c₁ (fh a))
   rw [cG (v:=v₂) o2 ha,cG (v:=v₁) o1 (aQ o2 ha),
    cG (v:=v₁) o1 ha,cG (v:=v₂) o2 (aQ o1 ha),sw a]
 · change az v₁ c₁ (az v₂ c₂ (dd n i g a))=az v₂ c₂ (az v₁ c₁ (dd n i g a))
   rw [c4 (v:=v₂) o2 hn hi hg ha,
    c4 (v:=v₁) o1 hn hi (cM o2 hg) (aQ o2 ha),
    c4 (v:=v₁) o1 hn hi hg ha,
    c4 (v:=v₂) o2 hn hi (cM o1 hg) (aQ o1 ha),sw a]
   congr 1
   exact jQ (cM o1 (cM o2 hg)).1
    (cM o2 (cM o1 hg)).1 rfl fun r hr=>by
     rw [dR hr,dR hr,dR hr,dR hr,sw]
lemma g8:
 ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {v c φ:W},dj v→ba c→E φ aG→
   (∀ r:Fin k,v≠H (2 * (base+r.1)))→
   az v c (aI base cs φ)=aI base cs (az v c φ)
 | _,0,_,_,_,_,_,_,_,_,_=>rfl
 | b,_+1,cs,hcs,v,c,φ,hv,hc,hφ,hne=>by
  simp only [aI]
  rw [g8 (b+1) (cs:=tail cs) (fun r=>hcs r.succ) hv hc
   (a8 (ah (hcs 0)) hφ) (fun j=>by
    have hj:=hne j.succ
    rwa [show 2 * (b+1+j.1)=2 * (b+j.succ.1) from by simp [Fin.val_succ];omega]),
   nt hv (ak b) (by simpa using hne 0) hc (hcs 0) hφ]
lemma eP (n:ℕ) {i:W}
 (hi:E i O) {cw:Fin n→W} (hcw : ∀ r,ba (cw r)) {xv yv:W}
 (hx:E xv O) (hy:E yv O) (hxn : ∀ r:Fin n,xv≠H (2 * (2+r.1)))
 (hyn : ∀ r:Fin n,yv≠H (2 * (2+r.1))):
 aI 2 cw (dd (H n) i (dN (H n) xv) yv)=
  dd (H n) i (bY (n+1) (Fin.cons xv cw)) yv:=by
 have aux : ∀ (base:ℕ) {k:ℕ} {cs:Fin k→W},(∀ r,ba (cs r))→
  ∀ {g a:W},bs g (am (H n)) O→E a O→
  ∃ g',bs g' (am (H n)) O∧
   (∀ r,E r (am (H n))→aC g' r=dL base cs (aC g r))∧
   aI base cs (dd (H n) i g a)=
    dd (H n) i g' (dL base cs a):=by
  intro base k;induction k generalizing base with
  | zero=>intro _ _ g _ hg _;exact ⟨g,hg,fun _ _=>rfl,rfl⟩
  | succ _ ih=>
   intro cs hcs g a hg ha
   have h0:=ah (hcs 0)
   obtain ⟨g',hg',happ,heq⟩:=ih (base+1) (cs:=tail cs) (fun r=>hcs r.succ)
    (cM h0 hg) (aQ h0 ha)
   refine ⟨g',hg',fun r hr=>by rw [happ r hr,dR hr];rfl,?_⟩
   rw [aI,c4 h0 (ac n) hi hg ha,heq];rfl
 obtain ⟨g',hg',happ,heq⟩:=aux 2 hcw (eM (ac n) hx) hy
 rw [heq,c5 2 hyn];congr 1
 refine gs (Fin.cons xv cw) hg'.1 fun r => ?_
 rw [happ _ (cB r.2),lf (cB r.2)]
 refine Fin.cases ?_ (fun j => ?_) r
 · simp only [Fin.val_zero,H,Fin.cons_zero]
   exact c5 2 hxn
 · have hne:(H j.succ.1:W)≠ay:=eH (H j.1)
   rw [Fin.cons_succ,if_neg hne]
   change dL 2 cw (bh (H (j.1+2)))=cw j
   rw [b8 (j.1+2),show 2 * (j.1+2)=2 * (2+j.1) from by omega]
   exact gQ 2 hcw j
lemma dD (n:ℕ) {i:W}
 (hi:E i O) {cw:Fin n→W} (hcw : ∀ r,ba (cw r)) {v t xv yv:W}
 (hv:dj v) (ht:ba t) (hx:E xv O) (hy:E yv O):
 az v t (dd (H n) i (bY (n+1) (Fin.cons xv cw)) yv)=
  dd (H n) i (bY (n+1) (Fin.cons (aX v t xv) cw)) (aX v t yv):=by
 have hg:bs (bY (n+1) (Fin.cons xv cw)) (am (H n)) O:=
  b9 fun r=>Fin.cases hx (fun j=>ah (hcw j)) r
 rw [c4 (ah ht) (ac n) hi hg hy];congr 1
 refine gs _ (cM (ah ht) hg).1 fun r => ?_
 rw [dR (cB r.2),fe]
 exact Fin.cases rfl (fun j=>a5 hv (hcw j)) r
lemma ds {n:ℕ} {θ:W}
 (hθ:aE (H n) [] θ) {cw:Fin n→W} (hcw : ∀ r,ba (cw r)):
 a6 (aI 2 cw θ):=
 ⟨bp 2 hcw hθ.1,
  fun u hu=>(fW 2 hcw hθ.1 hu).elim id fun ⟨hf,hne⟩=>by
   obtain ⟨r,hr,rfl⟩:=(hθ.2.2 u hf).resolve_left List.not_mem_nil
   obtain ⟨j,hj,rfl⟩:=bl.1 hr
   exact (hne ⟨j,hj⟩ (by
    change bh (H (j+2))=_;rw [b8];dsimp;congr 1;omega)).elim,
  fun w hw=>hθ.2.1 w ((fM 2 hcw hθ.1).1 hw)⟩
lemma fJ {n:ℕ} {v θ:W}
 (hθ:aE (H n) [v] θ) {cw:Fin n→W} (hcw : ∀ r,ba (cw r)):
 cn v (aI 2 cw θ):=
 ⟨bp 2 hcw hθ.1,
  fun u hu=>(fW 2 hcw hθ.1 hu).elim Or.inr fun ⟨hf,hne⟩=>by
   rcases hθ.2.2 u hf with hm | ⟨r,hr,rfl⟩
   · exact Or.inl (List.mem_singleton.1 hm)
   · obtain ⟨j,hj,rfl⟩:=bl.1 hr
     exact (hne ⟨j,hj⟩ (by
      change bh (H (j+2))=_;rw [b8];dsimp;congr 1;omega)).elim,
  fun w hw=>hθ.2.1 w ((fM 2 hcw hθ.1).1 hw)⟩
lemma dZ {n:ℕ} {v₁ v₂ c₁ θ:W}
 (hc1:ba c₁) (hθ:aE (H n) [v₁,v₂] θ)
 {cw:Fin n→W} (hcw : ∀ r,ba (cw r)):
 cn v₂ (az v₁ c₁ (aI 2 cw θ)):=
 ⟨a8 (ah hc1) (bp 2 hcw hθ.1),
  fun u hu=>(go (ah hc1) (bp 2 hcw hθ.1) hu).elim
   (fun ⟨hne1,hf1⟩=>(fW 2 hcw hθ.1 hf1).elim Or.inr fun ⟨hf0,hne⟩=>by
    rcases hθ.2.2 u hf0 with hm | ⟨r,hr,rfl⟩
    · rcases List.mem_cons.1 hm with rfl | hm'
      · exact (hne1 rfl).elim
      · exact Or.inl (List.mem_singleton.1 hm')
    · obtain ⟨j,hj,rfl⟩:=bl.1 hr
      exact (hne ⟨j,hj⟩ (by
       change bh (H (j+2))=_;rw [b8];dsimp;congr 1;omega)).elim)
   (fun ⟨e,_⟩=>Or.inr (e ▸ hc1)),
  fun w hw=>hθ.2.1 w ((fM 2 hcw hθ.1).1
   ((iF (ah hc1) (bp 2 hcw hθ.1)).1 hw))⟩
lemma lj:
 ∀ (s:ℕ) {θ:W},E θ aG→(∀ w,ce w θ→dj w)→
  E (aY (H s) θ) aG∧
  (∀ w,ce w (aY (H s) θ)→dj w)∧
  (∀ u,aW u (aY (H s) θ)→
   aW u θ ∧ ∀ j < s,u≠H (2 * (2+j)))∧
  (∀ v c,ba c→(∀ j < s,v≠H (2 * (2+j)))→
   az v c (aY (H s) θ)=aY (H s) (az v c θ))
 | 0,θ,hθ,hb=>
  ⟨by simpa [H,c8] using hθ,
   fun w hw=>hb w (by simpa [H,c8] using hw),
   fun u hu=>⟨by simpa [H,c8] using hu,
    fun _ hj=>(Nat.not_lt_zero _ hj).elim⟩,
   fun _ _ _ _=>by simp [H,c8]⟩
 | s+1,θ,hθ,hb=>by
  obtain ⟨hf,hb',hi,hps⟩:=lj s hθ hb
  have hvs:bh (am (am (H s:W)))=H (2 * (2+s)):=by
   change bh (H (s+2))=_;rw [b8];congr 1;omega
  have hstep:aY (H (s+1)) θ=
   bJ (H (2 * (2+s))) (aY (H s) θ):=by
   change aY (am (H s)) θ=_
   rw [dI (ac s),hvs]
  rw [hstep]
  refine ⟨aB (ac _) hf,
   fun w hw=>((dn (ac _) hf).1 hw).elim
    (· ▸ ak (2+s)) (hb' w),
   fun u hu=>by
    obtain ⟨hne,hfu⟩:=(cl (ac _) hf).1 hu
    obtain ⟨h0,hlt⟩:=hi u hfu
    exact ⟨h0,fun j hj=>(Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
     (fun e=>e ▸ hne) (hlt j)⟩,
   fun v c hc hv=>by
    change _=aY (am (H s)) _
    rw [dI (ac s),hvs,
     a3 (ah hc) (ac _) hf
      (Ne.symm (hv s (Nat.lt_succ_self s))),
     hps v c hc fun j hj=>hv j (Nat.lt_succ_of_lt hj)]⟩
lemma iB (n:ℕ) {θ:W}
 (hθ:aE (H n) [] θ):
 E (aY (H n) θ) aj↔
  ∀ cw:Fin n→W,(∀ r,ba (cw r))→E (aI 2 cw θ) aj:=by
 suffices ∀ (k:ℕ) {a:W},E a aG→(∀ w,ce w a→dj w)→
  (∀ u,aW u a→ba u ∨ ∃ j < k,u=H (2 * (2+j)))→
  (E (aY (H k) a) aj↔
   ∀ cw:Fin k→W,(∀ r,ba (cw r))→E (aI 2 cw a) aj) from
  this n hθ.1 hθ.2.1 fun u hu=>by
   obtain ⟨r,hr,rfl⟩:=(hθ.2.2 u hu).resolve_left List.not_mem_nil
   obtain ⟨j,hj,rfl⟩:=bl.1 hr
   exact Or.inr ⟨j,hj,by change bh (H (j+2))=_;rw [b8];congr 1;omega⟩
 intro k;induction k with
 | zero=>
  intro a _ _ _;simp only [H,c8,aI]
  exact ⟨fun h _ _=>h,fun h=>h default fun r=>elim0 r⟩
 | succ k ih=>
  intro a ha hb hi
  obtain ⟨hfk,hbk,hik,hpsk⟩:=lj k ha hb
  have hvk:bh (am (am (H k:W)))=H (2 * (2+k)):=by
   change bh (H (k+2))=_;rw [b8];congr 1;omega
  have hev1:cn (H (2 * (2+k))) (aY (H k) a):=
   ⟨hfk,fun u hu=>by
    obtain ⟨h0,hlt⟩:=hik u hu
    rcases hi u h0 with ho | ⟨j,hj,rfl⟩
    · exact Or.inr ho
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h'
      · exact Or.inl rfl
      · exact (hlt j h' rfl).elim,hbk⟩
  change E (aY (am (H k)) a) aj↔_
  rw [dI (ac k),hvk,dq (ak (2+k)) hev1]
  have step_c : ∀ {c:W} (hc:ba c),
   E (az (H (2 * (2+k))) c (aY (H k) a)) aj↔
    ∀ cw0:Fin k→W,(∀ r,ba (cw0 r))→
     E (aI 2 (snoc cw0 c) a) aj:=fun {c} hc=>by
   rw [hpsk _ c hc fun j hj e=>by have:=aK e;omega,
    ih (a8 (ah hc) ha)
     (fun w hw=>hb w ((iF (ah hc) ha).1 hw))
     (fun u hu=>(go (ah hc) ha hu).elim
      (fun ⟨hne,hf⟩=>(hi u hf).imp_right fun ⟨j,hj,ej⟩=>
       ⟨j,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) fun e=>hne (e ▸ ej),ej⟩)
      (fun ⟨e,_⟩=>Or.inl (e ▸ hc)))]
   refine forall_congr' fun cw0=>imp_congr_right fun hcw0 => ?_
   rw [iA,g8 2 hcw0 (ak (2+k)) hc ha
    fun r e=>by have:=aK e;omega]
  constructor
  · intro h cw hcw
    have h':=(step_c (hcw (Fin.last k))).1 (h _ (hcw (Fin.last k)))
     (Fin.init cw) (fun r=>hcw r.castSucc)
    rwa [snoc_init_self] at h'
  · intro h c hc
    exact (step_c hc).2 fun cw0 hcw0=>h (snoc cw0 c)
     fun r=>lastCases (by simpa [snoc] using hc)
      (fun j=>by simpa [snoc] using hcw0 j) r
lemma fK (n c:ℕ)
 (cs:Fin (n+1)→W) (hcs : ∀ r,ba (cs r)):
 ∃ y:W,ba y∧
  E (dd (H n) (H c) (bY (n+1) cs) y) aj∧
  ∀ z,ba z→
   (E (dd (H n) (H c) (bY (n+1) cs) z) aj↔
    E (hH y z) aj):=by
 have om:=ac (W:=W)
 let yv:W:=cI (H n) 0
 let y2:W:=cI (H n) 1
 have ey0:yv=H (2 * (n+2)):=dp n 0
 have ey1:y2=H (2 * (n+3)):=dp n 1
 have pne : ∀ (m:ℕ) (r:Fin n),cI (H n:W) m≠H (2 * (2+r.1)):=
  fun m r e=>by rw [dp] at e;have:=aK e;omega
 have ne0 : ∀ r:Fin n,(H 0:W)≠H (2 * (2+r.1)):=
  fun r e=>by have:=aK e;omega
 have p0ne : ∀ m:ℕ,cI (H n:W) m≠H 0:=
  fun m e=>by rw [dp] at e;have:=aK e;omega
 have y10:y2≠yv:=iw (om n) (by omega)
 let fa:W→W:=fun v=>dd (H n) (H c) (dN (H n) (H 0)) v
 have oyv:E yv O:=ey0 ▸ om (2 * (n+2))
 have oy2:E y2 O:=ey1 ▸ om (2 * (n+3))
 have ev0:=ak (W:=W) 0
 have spb:aE (H n) []
  (bJ (H 0) (ka yv (e7 (fa yv) (bJ y2 (bz (fa y2) (hH y2 yv)))))):=
  ct ev0 (gk (cY (om n) 0) (eD
   (eT (om n) (om c) (om 0) oyv (by simp) (by simp))
   (ct (cY (om n) 1) (cT
    (eT (om n) (om c) (om 0) oy2 (by simp) (by simp))
    (lL oy2 oyv (by simp) (by simp))))))
 let cw:Fin n→W:=tail cs
 have hcw : ∀ r,ba (cw r):=fun r=>hcs r.succ
 let cx:W:=cs 0
 have hcx:ba cx:=hcs 0
 have hecs:Fin.cons cx cw=cs:=cons_self_tail cs
 have hw:=(iB n spb).1 (oG n c) cw hcw
 let ff:W→W:=fun v=>dd (H n) (H c) (bY (n+1) (Fin.cons (H 0) cw)) v
 let ffc:W→W:=fun v=>dd (H n) (H c) (bY (n+1) cs) v
 have ffa : ∀ m,E (fa (cI (H n) m)) aG:=fun m=>
  bB (om n) (om c) (eM (om n) (om 0)) (dp (W:=W) n m ▸ om (2 * (n+m+2)))
 have hgu:bs (bY (n+1) (Fin.cons (H 0) cw)) (am (H n)) O:=
  b9 fun r=>Fin.cases (om 0) (fun j=>ah (hcw j)) r
 have hgc:bs (bY (n+1) cs) (am (H n)) O:=
  b9 fun r=>ah (hcs r)
 have fu:=aB oy2 (ar (ffa 1) (bS oy2 oyv))
 have ev1_x:cn (H 0)
  (aI 2 cw (ka yv (e7 (fa yv) (bJ y2 (bz (fa y2) (hH y2 yv)))))):=
  fJ (gk (cY (om n) 0) (eD
   (eT (om n) (om c) (om 0) oyv (by simp) (by simp [yv]))
   (ct (cY (om n) 1) (cT
    (eT (om n) (om c) (om 0) oy2 (by simp) (by simp [y2]))
    (lL oy2 oyv (by simp [y2]) (by simp [yv])))))) hcw
 rw [ch 2 hcw (om 0) (dk oyv (bL (ffa 0) fu)) ne0] at hw
 have hx:=(dq (ak 0) ev1_x).1 hw cx hcx
 rw [eo 2 hcw oyv (bL (ffa 0) fu) (pne 0),
  eC 2 hcw (ffa 0) fu,
  eP n (om c) hcw (om 0) oyv ne0 (pne 0),
  ch 2 hcw oy2 (ar (ffa 1) (bS oy2 oyv)) (pne 1),
  c6 2 hcw (ffa 1) (bS oy2 oyv),
  eP n (om c) hcw (om 0) oy2 ne0 (pne 1),
  kt 2 hcw oy2 oyv,c5 2 (pne 1),c5 2 (pne 0)] at hx
 have cxo:=ah hcx
 have ffu0:=bB (om n) (om c) hgu oyv
 have ffu1:=bB (om n) (om c) hgu oy2
 have fu':=aB oy2 (ar ffu1 (bS oy2 oyv))
 rw [ek cxo oyv (bL ffu0 fu') (p0ne 0),
  dr cxo ffu0 fu',
  dD n (om c) hcw (ak 0) hcx (om 0) oyv,
  aA,aX,if_neg (p0ne 0),hecs,
  a3 cxo oy2 (ar ffu1 (bS oy2 oyv)) (p0ne 1),
  a9 cxo ffu1 (bS oy2 oyv),
  dD n (om c) hcw (ak 0) hcx (om 0) oy2,
  aA,aX,if_neg (p0ne 1),hecs,
  cP cxo oy2 oyv,aX,if_neg (p0ne 1),aX,if_neg (p0ne 0)] at hx
 have hgo_cs : ∀ r,E r (am (H n))→ba (aC (bY (n+1) cs) r):=
  fun r hr=>by
   change E r (H (n+1)) at hr;obtain ⟨j,hj,rfl⟩:=bl.1 hr
   rw [fe cs ⟨j,hj⟩];exact hcs ⟨j,hj⟩
 have ffc0:=bB (om n) (om c) hgc oyv
 have ffc1:=bB (om n) (om c) hgc oy2
 have ev1_y:cn yv (e7 (ffc yv) (bJ y2 (bz (ffc y2) (hH y2 yv)))):=
  nr (mE oyv (om n) (om c) hgc (fun r hr=>Or.inr (hgo_cs r hr)) (Or.inl rfl))
   ⟨aB oy2 (ar ffc1 (bS oy2 oyv)),
    fun u hu=>by
     obtain ⟨hne,hf⟩:=(cl oy2 (ar ffc1 (bS oy2 oyv))).1 hu
     rcases (bW ffc1 (bS oy2 oyv)).1 hf with h1 | h2
     · exact ((df (om n) (om c) hgc oy2).1 h1).elim
        (fun e=>(hne e).elim) fun ⟨r,hr,e⟩=>Or.inr (e ▸ hgo_cs r hr)
     · exact ((dB oy2 oyv).1 h2).elim (fun e=>(hne e).elim) Or.inl,
    fun w hw=>((dn oy2 (ar ffc1 (bS oy2 oyv))).1 hw).elim
     (· ▸ cY (om n) 1) fun h'=>
      ((dC ffc1 (bS oy2 oyv)).1 h').elim
       (fun h=>(bf ⟨by omega,by omega⟩ h).elim)
       (fun h=>(bf ⟨by omega,by omega⟩ h).elim)⟩
 obtain ⟨y,hy,hsy⟩:=(iG (cY (om n) 0) ev1_y).1 hx
 have yo:=ah hy
 have sw_cs : ∀ v t,dj v→ba t→
  hJ v t (H n) (bY (n+1) cs)=bY (n+1) cs:=
  fun v t hv ht=>gs cs (cM (ah ht) hgc).1 fun r=>by
   rw [dR (cB r.2),fe cs r];exact a5 hv (hcs r)
 rw [dr yo ffc0 (aB oy2 (ar ffc1 (bS oy2 oyv))),
  c4 yo (om n) (om c) hgc oyv,sw_cs yv y (cY (om n) 0) hy,aA,
  a3 yo oy2 (ar ffc1 (bS oy2 oyv)) y10,
  a9 yo ffc1 (bS oy2 oyv),
  c4 yo (om n) (om c) hgc oy2,sw_cs yv y (cY (om n) 0) hy,
  aX,if_neg y10,
  cP yo oy2 oyv,aX,if_neg y10,aA] at hsy
 have ev1_y2:cn y2 (bz (ffc y2) (hH y2 y)):=
  jn (mE oy2 (om n) (om c) hgc (fun r hr=>Or.inr (hgo_cs r hr)) (Or.inl rfl))
   (nG (Or.inl rfl) (Or.inr hy) oy2)
 obtain ⟨hfy,hunq⟩:=
  (gE (i8 n (om c) hcs hy) (j6 (cY (om n) 1) ev1_y2)).1 hsy
 refine ⟨y,hy,hfy,fun z hz=>⟨fun hfz => ?_,fun heq=>
  lO n c hcs hcs hy hz (fun r=>iL (hcs r)) heq hfy⟩⟩
 have zo:=ah hz
 have hz':=(dq (cY (om n) 1) ev1_y2).1 hunq z hz
 rw [a9 zo ffc1 (bS oy2 yo),
  c4 zo (om n) (om c) hgc oy2,sw_cs y2 z (cY (om n) 1) hz,aA,
  cP zo oy2 yo,aA,a5 (cY (om n) 1) hy] at hz'
 exact kA hz hy
  ((dh (i8 n (om c) hcs hz) (np hz hy)).1 hz' hfz)
def aR.toFormula {k:ℕ} {P:k3 k} (h:aR k P):
 setLang.Formula (Fin k):=choose h
end
lemma aR.realize_toFormula {k:ℕ} {P:k3 k} (h:aR k P)
 (W:Type) [setLang.Structure W] [W ⊨ zfcTheory] (v:Fin k→W):
 h.toFormula.Realize v↔P v:=choose_spec h W v
lemma oH (m:ℕ):ab (m+1) (fun v=>bY m (Fin.init v)):=
 bo ((oQ m).reindex (Fin.cases (0:Fin (m+2)) (fun r=>r.castSucc.succ)))
  fun _ _ _ _ _=>Iff.rfl
def ja (enum:(n:ℕ)→ℕ→setLang.Formula (Fin (n+2))):
 RelInterpretation zdfLang setLang where
 domain:=(pq (ad 0)).toFormula
 eqv:=(au (mW (ad 0) (ad 1)) lX).toFormula
 onRel:=fun {k} R=>match k,R with
  | 2,SetRel.mem=>(au (h9 (ad 0) (ad 1)) lX).toFormula
 onFunc:=fun {k} f=>match k,f with
  | 0,ZDFFunc.zero=>(au (kJ (ad 0)) lX).toFormula
  | n+1,ZDFFunc.f _ i=>
   (au (jR (bm n) (bm (eX (enum n i)))
    (oH (n+1)) (ad (Fin.last (n+1)))) lX).toFormula
def b6 (enum:(n:ℕ)→ℕ→setLang.Formula (Fin (n+2)))
 (W:Type) [setLang.Structure W] [W ⊨ zfcTheory]:cU (ja enum) W where
 D:=ba
 Q x y:=E (hH x y) aj
 hD _:=(aR.realize_toFormula _ W _).trans Iff.rfl
 hQ _ _:=(aR.realize_toFormula _ W _).trans Iff.rfl
 nonempty:=⟨H 1,pt 0⟩
 refl _ hx:=iL hx
 symm _ _ hx hy h:=kA hx hy h
 trans _ _ _ hx hy hz:=oo hx hy hz
 relCong {_} R x y hx hy hxy h:=by
  cases R
  simp only [ja,aR.realize_toFormula] at h ⊢
  exact nY (hx 0) (hy 0) (hx 1) (hy 1) (hxy 0) (hxy 1) h
 fn {k} f xs:=match k,f with
  | 0,ZDFFunc.zero=>choose (fI (W:=W))
  | n+1,ZDFFunc.f _ i=>
   if h : ∀ r,ba (xs r)
   then choose (fK n (eX (enum n i)) xs h)
   else H 1
 fnDom {_} f xs hxs:=by
  cases f with
  | zero=>exact (choose_spec (fI (W:=W))).1
  | f n i=>
   change ba (if h:_ then _ else _);rw [dif_pos hxs]
   exact (choose_spec (fK n (eX (enum n i)) xs hxs)).1
 fnSpec {_} f xs y hxs hy:=by
  cases f with
  | zero=>
   dsimp only [ja];rw [aR.realize_toFormula]
   exact (choose_spec (fI (W:=W))).2.2 y hy
  | f n i=>
   dsimp only [ja]
   change (aR.toFormula _).Realize _↔_
   rw [aR.realize_toFormula]
   change E _ aj↔E (hH (if h:_ then _ else _) y) aj
   rw [dif_pos hxs]
   have hinit:Fin.init (lastCases y xs:Fin (n+2)→W)=xs:=by
    ext r;simp [Fin.init,lastCases_castSucc]
   have hlast:(lastCases y xs:Fin (n+2)→W) (Fin.last (n+1))=y:=
    lastCases_last
   rw [hinit,hlast]
   exact (choose_spec (fK n (eX (enum n i)) xs hxs)).2.2 y hy
 fnCong {_} f x y hx hy hxy:=by
  cases f with
  | zero=>exact iL (choose_spec (fI (W:=W))).1
  | f n i=>
   change E (hH (if h:_ then _ else _) (if h:_ then _ else _)) aj
   rw [dif_pos hx,dif_pos hy]
   have sx:=choose_spec (fK n (eX (enum n i)) x hx)
   have sy:=choose_spec (fK n (eX (enum n i)) y hy)
   exact kA sy.1 sx.1 ((sy.2.2 _ sx.1).1
    (lO n (eX (enum n i)) hx hy sx.1 sx.1 hxy
     (iL sx.1) sx.2.1))
section QT
variable (enum:(n:ℕ)→ℕ→setLang.Formula (Fin (n+2)))
variable (W:Type) [setLang.Structure W] [W ⊨ zfcTheory]
abbrev di:={c:W // ba c}
abbrev fz (c:di W):(b6 enum W).Quot:=
 Quotient.mk (b6 enum W).setoid c
lemma op {a b:di W}:
 fz enum W a=fz enum W b↔E (hH a.1 b.1) aj:=
 ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound (s:=(b6 enum W).setoid) h⟩
lemma n6 {a b:di W}:
 Structure.RelMap (L:=zdfLang) SetRel.mem ![fz enum W a,fz enum W b]↔
  E (bn a.1 b.1) aj:=by
 have heq:(![fz enum W a,fz enum W b]:Fin 2→_)=
  fun r=>fz enum W (Fin.cases a (fun _=>b) r):=by
  ext r;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun t=>elim0 t) j) r
 exact (iff_of_eq (congrArg (Structure.RelMap (L:=zdfLang) SetRel.mem) heq)).trans
  (((b6 enum W).relMap_mk SetRel.mem _).trans
   ((aR.realize_toFormula _ W _).trans Iff.rfl))
lemma mF {α:Type} {k:ℕ} (v:α→(b6 enum W).Quot)
 (xs:Fin k→(b6 enum W).Quot) (c:di W):
 (zeroT.realize (Sum.elim v xs):(b6 enum W).Quot)=fz enum W c↔
  E (fh c.1) aj:=by
 have h0:(zeroT.realize (Sum.elim v xs):(b6 enum W).Quot)=
  fz enum W ⟨choose (fI (W:=W)),
   (choose_spec (fI (W:=W))).1⟩:=by
  change Structure.funMap (L:=zdfLang) ZDFFunc.zero _=_
  refine Eq.trans (congrArg (Structure.funMap (L:=zdfLang) ZDFFunc.zero)
   (funext fun r=>elim0 r))
   ((b6 enum W).funMap_mk ZDFFunc.zero elim0)
 rw [h0,op]
 exact ((choose_spec (fI (W:=W))).2.2 c.1 c.2).symm
lemma kH (n i:ℕ) {m:ℕ} (x:Fin m) (h:n≤m) (cs:Fin m→di W) (cy:di W):
 ((fAppT n i x h).realize (Sum.elim default (fun r=>fz enum W (cs r))):
  (b6 enum W).Quot)=fz enum W cy↔
  E (dd (H n) (H (eX (enum n i)))
   (bY (n+1) (Fin.cons (cs x).1 (fun r:Fin n=>
    (cs ⟨r.1,Nat.lt_of_lt_of_le r.2 h⟩).1))) cy.1) aj:=by
 let args:Fin (n+1)→di W:=
  Fin.cons (cs x) (fun r:Fin n=>cs ⟨r.1,Nat.lt_of_lt_of_le r.2 h⟩)
 have hargs : ∀ r,ba (args r).1:=fun r=>(args r).2
 have hf:((fAppT n i x h).realize (Sum.elim default (fun r=>fz enum W (cs r))):
  (b6 enum W).Quot)=
  fz enum W ⟨choose (fK n (eX (enum n i))
   (fun r=>(args r).1) hargs),
   (choose_spec (fK n (eX (enum n i))
    (fun r=>(args r).1) hargs)).1⟩:=by
  refine Eq.trans (congrArg (Structure.funMap (L:=zdfLang) (ZDFFunc.f n i))
   (funext fun j=>Fin.cases rfl (fun _=>rfl) j))
   (Eq.trans ((b6 enum W).funMap_mk (ZDFFunc.f n i) args) ?_)
  apply Quotient.sound (s:=(b6 enum W).setoid)
  change E (hH (if h:_ then _ else _) _) aj;rw [dif_pos hargs]
  exact iL (choose_spec
   (fK n (eX (enum n i)) (fun r=>(args r).1) hargs)).1
 have hval:(fun r=>(args r).1)=
  Fin.cons (cs x).1 (fun r:Fin n=>(cs ⟨r.1,Nat.lt_of_lt_of_le r.2 h⟩).1):=by
  ext j;exact Fin.cases rfl (fun _=>rfl) j
 rw [hf,op]
 exact (((choose_spec (fK n (eX (enum n i))
  (fun r=>(args r).1) hargs)).2.2 cy.1 cy.2).symm).trans (by rw [hval])
lemma lw {p:(b6 enum W).Quot→Prop}:
 (∀ q,p q) ↔ ∀ c:di W,p (fz enum W c):=
 ⟨fun h c=>h (fz enum W c),fun h q=>Quotient.inductionOn q h⟩
lemma o6 {p:(b6 enum W).Quot→Prop}:
 (∃ q,p q) ↔ ∃ c:di W,p (fz enum W c):=
 ⟨fun ⟨q,h⟩=>Quotient.inductionOn q (fun c hc=>⟨c,hc⟩) h,fun ⟨c,h⟩=>⟨fz enum W c,h⟩⟩
lemma mG {n:ℕ} (body:zdfLang.BoundedFormula Empty n):
 (b6 enum W).Quot ⊨ forallN body↔
  ∀ cs:Fin n→di W,body.Realize default (fun r=>fz enum W (cs r)):=by
 rw [jx]
 refine ⟨fun h cs=>h _,fun h xs => ?_⟩
 have he:xs=fun r=>fz enum W (Quotient.out (xs r)):=
  funext fun r=>(Quotient.out_eq (xs r)).symm
 rw [he];exact h _
lemma fN {p:ℕ}:
 ∀ {q:ℕ} (φ:setLang.BoundedFormula (Fin p) q) (ca:Fin p→di W) (cb:Fin q→di W),
  E (aI 0 (fun r=>(du ca cb r).1) (be (bC φ))) aj↔
   (setToZDF.onBoundedFormula φ).Realize
    (fun a=>fz enum W (ca a)) (fun b=>fz enum W (cb b))
 | _,.falsum,ca,cb=>by
  have ho : ∀ r,ba (du ca cb r).1:=fun r=>(du ca cb r).2
  simp only [bC,be,i9 0 ho,LHom.onBoundedFormula,
   BoundedFormula.Realize]
  exact ⟨ks.1,False.elim⟩
 | q,.equal t₁ t₂,ca,cb=>by
  have ho : ∀ r,ba (du ca cb r).1:=fun r=>(du ca cb r).2
  have tm : ∀ (t:setLang.Term (Fin p ⊕ Fin q)),
   ∃ c:di W,dL 0 (fun r=>(du ca cb r).1) (H (eW t))=c.1∧
    (setToZDF.onTerm t).realize
     (Sum.elim (fun a=>fz enum W (ca a)) (fun b=>fz enum W (cb b)))=
     fz enum W c:=fun t=>by
   rcases t with (a | b) | f
   · refine ⟨ca a,?_,rfl⟩
     have h:=gQ 0 ho ⟨a.1,Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩
     simpa [eW,dW ca cb ⟨a.1,Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩ a.2] using h
   · refine ⟨cb b,?_,rfl⟩
     have h:=gQ 0 ho ⟨p+b.1,Nat.add_lt_add_left b.2 p⟩
     simpa [eW,dO ca cb ⟨p+b.1,_⟩ b rfl] using h
   · exact nomatch f
  obtain ⟨c1,e1,r1⟩:=tm t₁;obtain ⟨c2,e2,r2⟩:=tm t₂
  rw [bC,be,
   kt 0 ho (ac _) (ac _),e1,e2]
  change E (hH c1.1 c2.1) aj↔Term.realize _ (setToZDF.onTerm t₁)=
   Term.realize _ (setToZDF.onTerm t₂)
  rw [r1,r2];exact (op enum W).symm
 | q,.rel SetRel.mem ts,ca,cb=>by
  have ho : ∀ r,ba (du ca cb r).1:=fun r=>(du ca cb r).2
  have tm : ∀ (t:setLang.Term (Fin p ⊕ Fin q)),
   ∃ c:di W,dL 0 (fun r=>(du ca cb r).1) (H (eW t))=c.1∧
    (setToZDF.onTerm t).realize
     (Sum.elim (fun a=>fz enum W (ca a)) (fun b=>fz enum W (cb b)))=
     fz enum W c:=fun t=>by
   rcases t with (a | b) | f
   · refine ⟨ca a,?_,rfl⟩
     have h:=gQ 0 ho ⟨a.1,Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩
     simpa [eW,dW ca cb ⟨a.1,Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩ a.2] using h
   · refine ⟨cb b,?_,rfl⟩
     have h:=gQ 0 ho ⟨p+b.1,Nat.add_lt_add_left b.2 p⟩
     simpa [eW,dO ca cb ⟨p+b.1,_⟩ b rfl] using h
   · exact nomatch f
  obtain ⟨c0,e0,r0⟩:=tm (ts 0);obtain ⟨c1,e1,r1⟩:=tm (ts 1)
  rw [bC,be,
   gm 0 ho (ac _) (ac _),e0,e1]
  have hvec:(fun i:Fin 2=>(setToZDF.onTerm (ts i)).realize
   (Sum.elim (fun a=>fz enum W (ca a)) (fun b=>fz enum W (cb b))))=
   ![fz enum W c0,fz enum W c1]:=by
   ext i;exact Fin.cases r0 (fun j=>Fin.cases r1 (fun t=>elim0 t) j) i
  change E (bn c0.1 c1.1) aj↔
   Structure.RelMap (L:=zdfLang) SetRel.mem (fun i=>(setToZDF.onTerm (ts i)).realize _)
  rw [hvec,n6]
 | q,.imp a b,ca,cb=>by
  have ho : ∀ r,ba (du ca cb r).1:=fun r=>(du ca cb r).2
  have evf : ∀ ψ:setLang.BoundedFormula (Fin p) q,
   a6 (aI 0 (fun r=>(du ca cb r).1) (be (bC ψ))):=
   fun ψ=>⟨bp 0 ho (aU _),
    fun u hu=>(fW 0 ho (aU _) hu).elim id fun ⟨hf,hne⟩=>by
     rcases (lc ψ u).1 hf with ⟨x,_,rfl⟩ | ⟨y,_,rfl⟩
     · exact (hne ⟨x.1,Nat.lt_of_lt_of_le x.2 (Nat.le_add_right p q)⟩ (by simp)).elim
     · exact (hne ⟨p+y.1,Nat.add_lt_add_left y.2 p⟩ (by simp)).elim,
    fun w hw=>iv ψ w ((fM 0 ho (aU _)).1 hw)⟩
  simp only [bC,be,c6 0 ho (aU _) (aU _),
   dh (evf a) (evf b),LHom.onBoundedFormula,BoundedFormula.Realize,
   fN a ca cb,fN b ca cb]
 | q,.all a,ca,cb=>by
  have ho : ∀ r,ba (du ca cb r).1:=fun r=>(du ca cb r).2
  have ev1:cn (H (2 * (p+q)))
   (aI 0 (fun r=>(du ca cb r).1) (be (bC a))):=
   ⟨bp 0 ho (aU _),
    fun u hu=>(fW 0 ho (aU _) hu).elim Or.inr fun ⟨hf,hne⟩=>by
     rcases (lc a u).1 hf with ⟨x,_,rfl⟩ | ⟨y,_,rfl⟩
     · exact (hne ⟨x.1,Nat.lt_of_lt_of_le x.2 (Nat.le_add_right p q)⟩ (by simp)).elim
     · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y.2) with ey | hlt
       · exact Or.inl (by rw [ey])
       · exact (hne ⟨p+y.1,Nat.add_lt_add_left hlt p⟩ (by simp)).elim,
    fun w hw=>iv a w ((fM 0 ho (aU _)).1 hw)⟩
  have fX : ∀ (cd:di W),
   (fun r=>(du ca (snoc cb cd) r).1)=
    snoc (fun r=>(du ca cb r).1) cd.1:=fun cd=>by
   ext r;by_cases hr:r.1 < p
   · rw [dW _ _ r hr]
     have hr2:r.1 < p+q:=Nat.lt_of_lt_of_le hr (Nat.le_add_right p q)
     simp only [snoc,hr2,dif_pos,cast_eq]
     exact congrArg Subtype.val (dW ca cb ⟨r.1,hr2⟩ hr).symm
   · have hge:=Nat.le_of_not_lt hr
     have hsub0:r.1 - p < q+1:=Nat.sub_lt_left_of_lt_add hge r.2
     rw [dO ca (snoc cb cd) r ⟨r.1 - p,hsub0⟩ (Nat.add_sub_of_le hge).symm]
     by_cases hr2:r.1 < p+q
     · have hsub:r.1 - p < q:=by omega
       have hL:(snoc cb cd:Fin (q+1)→di W) ⟨r.1 - p,hsub0⟩=
        cb ⟨r.1 - p,hsub⟩ := @snoc_castSucc q (fun _=>di W) cd cb ⟨r.1 - p,hsub⟩
       have hR:(snoc (fun s=>(du ca cb s).1) cd.1:Fin (p+q+1)→W) r=
        (du ca cb ⟨r.1,hr2⟩).1:=
        @snoc_castSucc (p+q) (fun _=>W) cd.1 (fun s=>(du ca cb s).1) ⟨r.1,hr2⟩
       rw [hL,hR,
        dO ca cb ⟨r.1,hr2⟩ ⟨r.1 - p,hsub⟩ (Nat.add_sub_of_le hge).symm]
     · have hr_lt:r.1 < p+(q+1):=r.2
       have e1:(⟨r.1 - p,hsub0⟩:Fin (q+1))=Fin.last q:=Fin.ext (by dsimp;omega)
       have e2:r=Fin.last (p+q):=Fin.ext (by dsimp;omega)
       rw [e1,e2,snoc_last,snoc_last]
  have snoc_z : ∀ cd:di W,
   snoc (α:=fun _=>(b6 enum W).Quot)
    (fun b=>fz enum W (cb b)) (fz enum W cd)=
   fun b=>fz enum W (snoc (α:=fun _=>di W) cb cd b):=fun cd=>
   funext fun b=>by
    by_cases hb:b.1 < q
    · have h1 := @snoc_castSucc q (fun _=>(b6 enum W).Quot)
       (fz enum W cd) (fun s=>fz enum W (cb s)) ⟨b.1,hb⟩
      have h2 := @snoc_castSucc q (fun _=>di W) cd cb ⟨b.1,hb⟩
      exact h1.trans (congrArg (fz enum W) h2).symm
    · have eb:b=Fin.last q:=Fin.ext (by have:=b.2;dsimp;omega)
      subst eb
      have h1 := @snoc_last q (fun _=>(b6 enum W).Quot)
       (fz enum W cd) (fun s=>fz enum W (cb s))
      have h2 := @snoc_last q (fun _=>di W) cd cb
      exact h1.trans (congrArg (fz enum W) h2).symm
  rw [bC,be,
   ch 0 ho (ac _) (aU _)
    (fun r e=>by have:=aK e;omega),
   dq (ak (p+q)) ev1]
  simp only [LHom.onBoundedFormula,realize_all,lw]
  exact ⟨fun h c=>by
   rw [snoc_z c];exact (fN a ca (snoc cb c)).1
    (by rw [fX c,iA,Nat.zero_add];exact h c.1 c.2),
   fun h c hc=>by
    have hc':=h ⟨c,hc⟩;rw [snoc_z ⟨c,hc⟩] at hc'
    have h':=(fN a ca (snoc cb ⟨c,hc⟩)).2 hc'
    rwa [fX ⟨c,hc⟩,iA,Nat.zero_add] at h'⟩
lemma h8 {α β:Type} {m:ℕ} (g:α→β ⊕ Fin m):
 ∀ {q:ℕ} (φ:setLang.BoundedFormula α q),
  setToZDF.onBoundedFormula (φ.relabel g)=(setToZDF.onBoundedFormula φ).relabel g
 | _,.falsum=>rfl
 | q,.equal t₁ t₂=>by
  have tm : ∀ t:setLang.Term (α ⊕ Fin q),
   setToZDF.onTerm (t.relabel (BoundedFormula.relabelAux g q))=
   (setToZDF.onTerm t).relabel (BoundedFormula.relabelAux g q):=fun t=>by
   rcases t with (a | _) | f
   · cases g a <;> rfl
   · rfl
   · exact nomatch f
  exact congrArg₂ BoundedFormula.equal (tm t₁) (tm t₂)
 | q,.rel SetRel.mem ts=>by
  have tm : ∀ t:setLang.Term (α ⊕ Fin q),
   setToZDF.onTerm (t.relabel (BoundedFormula.relabelAux g q))=
   (setToZDF.onTerm t).relabel (BoundedFormula.relabelAux g q):=fun t=>by
   rcases t with (a | _) | f
   · cases g a <;> rfl
   · rfl
   · exact nomatch f
  exact congrArg (BoundedFormula.rel SetRel.mem) (funext fun i=>tm (ts i))
 | _,.imp a b=>congrArg₂ BoundedFormula.imp (h8 g a) (h8 g b)
 | q,.all a=>by
  have ih:=h8 g a
  simp only [BoundedFormula.relabel,BoundedFormula.mapTermRel,LHom.onBoundedFormula,
    BoundedFormula.castLE_rfl] at ih ⊢
  exact congrArg BoundedFormula.all ih
lemma fL (σ:setLang.Sentence)
 (hd:E (be (fw σ):W) aj):
 (b6 enum W).Quot ⊨ setToZDF.onSentence σ:=by
 have h:=(fN enum W (p:=0) (q:=0) (σ.relabel Empty.elim)
  elim0 elim0).1 hd
 rw [Formula.relabel,h8,realize_relabel] at h
 simp only [LHom.onSentence,LHom.onFormula,Sentence.Realize,Formula.Realize] at h ⊢
 exact Eq.mp (congrArg₂ (BoundedFormula.Realize (setToZDF.onBoundedFormula σ))
  (Subsingleton.elim _ _) (Subsingleton.elim _ _)) h
lemma gW {n m:ℕ} (φ:setLang.Formula (Fin (n+2)))
 (x y:Fin m) (h:n≤m) (cs:Fin m→di W):
 (instParamF φ x y h).Realize default (fun r=>fz enum W (cs r))↔
  E (az (H 2) (cs y).1 (az (H 0) (cs x).1
   (aI 2 (fun r:Fin n=>(cs ⟨r.1,Nat.lt_of_lt_of_le r.2 h⟩).1)
    (be (bC φ))))) aj:=by
 let ca:Fin (n+2)→di W:=
  Fin.cases (cs x) (Fin.cases (cs y) (fun r:Fin n=>cs ⟨r.1,Nat.lt_of_lt_of_le r.2 h⟩))
 let cw:Fin n→W:=fun r=>(cs ⟨r.1,Nat.lt_of_lt_of_le r.2 h⟩).1
 have hcw : ∀ r,ba (cw r):=fun r=>(cs _).2
 have htr:=fN enum W (p:=n+2) (q:=0) φ ca elim0
 have hsub:aI 0 (fun r=>(du ca elim0 r).1) (be (bC φ))=
  az (H 2) (cs y).1 (az (H 0) (cs x).1
   (aI 2 cw (be (bC φ)))):=by
  have h0:(du ca elim0 (0:Fin (n+2+0))).1=(cs x).1:=by
   rw [dW ca elim0 (0:Fin (n+2+0)) (by simp)];rfl
  have h1:(tail (fun r=>(du ca elim0 r).1)) 0=(cs y).1:=by
   simp only [tail]
   rw [dW ca elim0 (Fin.succ (0:Fin (n+1+0))) (by simp)];rfl
  have h2:tail (tail (fun r=>(du ca elim0 r).1))=cw:=by
   ext r;simp only [tail,cw]
   rw [dW ca elim0 r.succ.succ (by simp)];rfl
  rw [aI,aI,h0,h1,h2]
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
  rw [← g8 2 hcw (ak 1) (cs y).2
   (a8 (ah (cs x).2) (aU _))
   (fun r e=>by have:=aK e;omega),
   ← g8 2 hcw (ak 0) (cs x).2 (aU _)
    (fun r e=>by have:=aK e;omega)]
 have hrel:(instParamF φ x y h).Realize default (fun r=>fz enum W (cs r))↔
  (setToZDF.onBoundedFormula φ).Realize (fun a=>fz enum W (ca a))
   (fun b=>fz enum W (elim0 b)):=by
  rw [instParamF,instFormula,h8,realize_relabel]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize (setToZDF.onBoundedFormula φ)) ?_
   (Subsingleton.elim _ _))
  ext a;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) a
 rw [hrel,← htr,hsub]
lemma kL {n:ℕ} (φ:setLang.Formula (Fin (n+2)))
 (hfv:φ.freeVarFinset=Finset.univ) (cw:Fin n→di W):
 (isTotalF φ).Realize default (fun r=>fz enum W (cw r))↔
  E (aI 2 (fun r=>(cw r).1) (iQ (be (bC φ)))) aj:=by
 let cwv:Fin n→W:=fun r=>(cw r).1
 have hcw : ∀ r,ba (cwv r):=fun r=>(cw r).2
 have om:=ac (W:=W)
 have hsp:aE (H n) [H 0,H 2] (be (bC φ)):=
  eN (om n) (f8 φ hfv) (by simp) (by simp)
 have hsp2:aE (H n) [H 2,H 0] (be (bC φ)):=
  eN (om n) (f8 φ hfv) (by simp) (by simp)
 rw [iQ,ch 2 hcw (om 0) (dk (om 2) (aU _))
  (fun r e=>by have:=aK e;omega),
  dq (ak 0) (fJ (gk (ak 1) hsp2) hcw)]
 simp only [isTotalF,realize_all,realize_ex,lw,o6]
 refine ⟨fun h cx hcx => ?_,fun h cx => ?_⟩
 · obtain ⟨cy,hcy⟩:=h ⟨cx,hcx⟩
   rw [eo 2 hcw (om 2) (aU _)
    (fun r e=>by have:=aK e;omega),
    ek (ah hcx) (om 2) (bp 2 hcw (aU _))
     (fun e=>by have:=aK e;omega),
    iG (ak 1) (dZ hcx hsp hcw)]
   refine ⟨cy.1,cy.2,?_⟩
   have htr:=(gW enum W φ ⟨n,by omega⟩ ⟨n+1,by omega⟩
    (Nat.le_add_right n 2) (snoc (snoc cw ⟨cx,hcx⟩) cy)).1 (by
     refine Eq.mp (congrArg ((instParamF φ _ _ _).Realize default) ?_) hcy
     ext j;exact lastCases (by simp [snoc]) (fun i=>
      lastCases (by simp [snoc]) (fun r=>by simp [snoc]) i) j)
   let s2:Fin (n+2)→di W:=snoc (snoc cw ⟨cx,hcx⟩) cy
   have ex:(s2 ⟨n,by omega⟩).1=cx:=by simp [s2,snoc]
   have ey:(s2 ⟨n+1,by omega⟩).1=cy.1:=by simp [s2,snoc]
   have ew:(fun r:Fin n=>
    (s2 ⟨r.1,Nat.lt_of_lt_of_le r.2 (Nat.le_add_right n 2)⟩).1)=cwv:=by
    dsimp only [s2]
    ext r;simp [snoc,Nat.lt_succ_of_lt r.2,r.2,cwv]
   rwa [ex,ey,ew] at htr
 · have hx:=h cx.1 cx.2
   rw [eo 2 hcw (om 2) (aU _)
    (fun r e=>by have:=aK e;omega),
    ek (ah cx.2) (om 2) (bp 2 hcw (aU _))
     (fun e=>by have:=aK e;omega),
    iG (ak 1) (dZ cx.2 hsp hcw)] at hx
   obtain ⟨yv,hyv,hsy⟩:=hx
   let cy:di W:=⟨yv,hyv⟩
   refine ⟨cy,?_⟩
   have htr:=(gW enum W φ ⟨n,by omega⟩ ⟨n+1,by omega⟩
    (Nat.le_add_right n 2) (snoc (snoc cw cx) cy)).2 (by
     let s2:Fin (n+2)→di W:=snoc (snoc cw cx) cy
     have ex:(s2 ⟨n,by omega⟩).1=cx.1:=by simp [s2,snoc]
     have ey:(s2 ⟨n+1,by omega⟩).1=yv:=by simp [s2,cy,snoc]
     have ew:(fun r:Fin n=>
      (s2 ⟨r.1,Nat.lt_of_lt_of_le r.2 (Nat.le_add_right n 2)⟩).1)=cwv:=by
      dsimp only [s2]
      ext r;simp [snoc,Nat.lt_succ_of_lt r.2,r.2,cwv]
     rwa [ex,ey,ew])
   refine Eq.mp (congrArg ((instParamF φ _ _ _).Realize default) ?_) htr
   ext j;exact lastCases (by simp [snoc]) (fun i=>
    lastCases (by simp [snoc]) (fun r=>by simp [snoc]) i) j
lemma kI {k:ℕ} (i j:Fin k) (xs:Fin k→di W):
 (memF SetRel.mem (bvar (L:=zdfLang) (α:=Empty) i) (bvar j)).Realize default
  (fun r=>fz enum W (xs r))↔E (bn (xs i).1 (xs j).1) aj:=
 (iff_of_eq (congrArg (Structure.RelMap (L:=zdfLang) SetRel.mem)
  (funext fun r=>Fin.cases rfl (fun s=>Fin.cases rfl (fun t=>elim0 t) s) r))).trans
  (n6 enum W)
lemma me (n:ℕ) (cw:Fin n→di W) (cz:di W):
 (isFiniteF (L:=zdfLang) SetRel.mem (⟨n,Nat.lt_succ_self n⟩:Fin (n+1))).Realize
  (default:Empty→_) (snoc (fun r=>fz enum W (cw r)) (fz enum W cz))↔
 ∀ cf:di W,
  ((∀ cs:di W,E (bn cs.1 cf.1) aj→
   ∀ cu:di W,E (bn cu.1 cs.1) aj→E (bn cu.1 cz.1) aj)∧
   ∃ cs:di W,E (bn cs.1 cf.1) aj)→
  ∃ cm:di W,E (bn cm.1 cf.1) aj∧
   ∀ cu:di W,E (bn cu.1 cf.1) aj→
    (∀ cx:di W,E (bn cx.1 cu.1) aj→E (bn cx.1 cm.1) aj)→
     E (hH cu.1 cm.1) aj:=by
 have nex : ∀ P:di W→Prop,((∀ c,P c→False)→False) ↔ ∃ c,P c:=
  fun _=>⟨fun h=>byContradiction fun hn=>h fun c hc=>hn ⟨c,hc⟩,
   fun ⟨c,hc⟩ h=>h c hc⟩
 dsimp only [isFiniteF,BoundedFormula.ex,BoundedFormula.not]
 simp only [realize_all,realize_imp,realize_inf,
  realize_bot,realize_bdEqual,lw,nex]
 have mr : ∀ {m:ℕ} (xs:Fin m→di W) (i j:Fin m),
  (memF (L:=zdfLang) SetRel.mem (bvar i) (bvar j)).Realize (default:Empty→_)
   (fun r=>fz enum W (xs r))↔E (bn (xs i).1 (xs j).1) aj:=
  fun xs i j=>kI enum W i j xs
 have sn : ∀ {m:ℕ} (xs:Fin m→di W) (c:di W),
  snoc (α:=fun _=>(b6 enum W).Quot)
   (fun r=>fz enum W (xs r)) (fz enum W c)=
  fun r=>fz enum W (snoc (α:=fun _=>di W) xs c r):=fun {m} xs c=>
  funext fun b=>by
   by_cases hb:b.1 < m
   · have h1 := @snoc_castSucc m (fun _=>(b6 enum W).Quot)
      (fz enum W c) (fun s=>fz enum W (xs s)) ⟨b.1,hb⟩
     have h2 := @snoc_castSucc m (fun _=>di W) c xs ⟨b.1,hb⟩
     exact h1.trans (congrArg (fz enum W) h2).symm
   · have eb:b=Fin.last m:=Fin.ext (by have:=b.2;dsimp;omega)
     subst eb
     have h1 := @snoc_last m (fun _=>(b6 enum W).Quot)
      (fz enum W c) (fun s=>fz enum W (xs s))
     have h2 := @snoc_last m (fun _=>di W) c xs
     exact h1.trans (congrArg (fz enum W) h2).symm
 have sl : ∀ {m:ℕ} (xs:Fin m→di W) (c:di W),
  (snoc (α:=fun _=>di W) xs c (Fin.last m)).1=c.1:=
  fun {m} xs c=>congrArg Subtype.val (@snoc_last m (fun _=>di W) c xs)
 have sc : ∀ {m:ℕ} (xs:Fin m→di W) (c:di W) (j:Fin m),
  (snoc (α:=fun _=>di W) xs c j.castSucc).1=(xs j).1:=
  fun {m} xs c j=>congrArg Subtype.val (@snoc_castSucc m (fun _=>di W) c xs j)
 have eqi : ∀ {m:ℕ} (xs:Fin m→di W) (c:di W) (i:Fin (m+1)),
  (i.1=m→(snoc (α:=fun _=>di W) xs c i).1=c.1)∧
  (∀ hi:i.1 < m,(snoc (α:=fun _=>di W) xs c i).1=(xs ⟨i.1,hi⟩).1):=
  fun {m} xs c i=>⟨fun h=>(Fin.ext h:i=Fin.last m) ▸ sl xs c,fun hi=>sc xs c ⟨i.1,hi⟩⟩
 refine forall_congr' fun cf=>imp_congr
  (and_congr (forall_congr' fun cs=>imp_congr ?_ (forall_congr' fun cu=>imp_congr ?_ ?_))
   (exists_congr fun cs => ?_))
  (exists_congr fun cm=>and_congr ?_ (forall_congr' fun cu=>imp_congr ?_
   (imp_congr (forall_congr' fun cx=>imp_congr ?_ ?_) ?_)))
 · rw [sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cs _).1 rfl,(eqi _ cs _).2 (by dsimp;omega),(eqi _ cf _).1 rfl]
 · rw [sn,sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cu _).1 rfl,(eqi _ cu _).2 (by dsimp;omega),(eqi _ cs _).1 rfl]
 · rw [sn,sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cu _).1 rfl,(eqi _ cu _).2 (by dsimp;omega),
    (eqi _ cs _).2 (by dsimp;omega),(eqi _ cf _).2 (by dsimp;omega),(eqi _ cz _).1 rfl]
 · rw [sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cs _).1 rfl,(eqi _ cs _).2 (by dsimp;omega),(eqi _ cf _).1 rfl]
 · rw [sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cm _).1 rfl,(eqi _ cm _).2 (by dsimp;omega),(eqi _ cf _).1 rfl]
 · rw [sn,sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cu _).1 rfl,(eqi _ cu _).2 (by dsimp;omega),
    (eqi _ cm _).2 (by dsimp;omega),(eqi _ cf _).1 rfl]
 · rw [sn,sn,sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cx _).1 rfl,(eqi _ cx _).2 (by dsimp;omega),(eqi _ cu _).1 rfl]
 · rw [sn,sn,sn,sn,sn];refine (mr _ _ _).trans ?_
   rw [(eqi _ cx _).1 rfl,(eqi _ cx _).2 (by dsimp;omega),
    (eqi _ cu _).2 (by dsimp;omega),(eqi _ cm _).1 rfl]
 · rw [sn,sn,sn,sn];dsimp only [bvar,Term.realize,Sum.elim_inr]
   rw [op,(eqi _ cu _).1 rfl,(eqi _ cu _).2 (by dsimp;omega),(eqi _ cm _).1 rfl]
lemma nZ (n:ℕ) (cw:Fin n→di W) (cz:di W):
 (isFiniteF (L:=zdfLang) SetRel.mem (⟨n,Nat.lt_succ_self n⟩:Fin (n+1))).Realize (default:Empty→_)
  (snoc (fun r=>fz enum W (cw r)) (fz enum W cz))↔
  E (az (cI (H n) 0) cz.1 (gV (H n))) aj:=by
 have om:=ac (W:=W)
 let pv:ℕ→W:=fun m=>cI (H n:W) m
 have po : ∀ m,E (pv m) O:=fun m=>by change E (cI _ m) _;rw [dp];exact om _
 have pe : ∀ m,dj (pv m):=fun m=>cY (om n) m
 have pne : ∀ a b,a≠b→pv a≠pv b:=fun a b h=>iw (om n) h
 have pn0 : ∀ a,pv a≠H 0:=
  fun a e=>by change cI _ a=_ at e;rw [dp] at e;have:=aK e;omega
 have od : ∀ {x:W},ba x→E x O:=ah
 have sw_ne : ∀ a b t,a≠b→aX (pv a) t (pv b)=pv b:=
  fun a b _ h=>if_neg (pne b a h.symm)
 have push_z:az (pv 0) cz.1 (gV (H n))=
  bJ (pv 1) (bz
   (e7 (bJ (pv 2) (bz (bn (pv 2) (pv 1))
    (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) cz.1)))))
    (ka (pv 2) (bn (pv 2) (pv 1))))
   (ka (pv 2) (e7 (bn (pv 2) (pv 1)) (bJ (pv 3) (bz (bn (pv 3) (pv 1))
    (bz (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
     (hH (pv 3) (pv 2)))))))):=by
  have cz0:=od cz.2
  have hsub:=aB (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))
  have hmin:=dk (po 2) (bL (ai (po 2) (po 1))
   (aB (po 3) (ar (ai (po 3) (po 1))
    (ar hsub (bS (po 3) (po 2))))))
  have ha1:=aB (po 2) (ar (ai (po 2) (po 1))
   (aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) (po 0)))))
  have ha2:=dk (po 2) (ai (po 2) (po 1))
  have nm : ¬ aW (pv 0)
   (ka (pv 2) (e7 (bn (pv 2) (pv 1)) (bJ (pv 3) (bz (bn (pv 3) (pv 1))
    (bz (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
     (hH (pv 3) (pv 2))))))):=by
   have spm:aE (ay:W) [pv 1]
    (ka (pv 2) (e7 (bn (pv 2) (pv 1)) (bJ (pv 3) (bz (bn (pv 3) (pv 1))
     (bz (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
      (hH (pv 3) (pv 2))))))):=
    gk (pe 2) (eD (cJ (po 2) (po 1) (by simp) (by simp))
     (ct (pe 3) (cT (cJ (po 3) (po 1) (by simp) (by simp))
      (cT (ct (ak 0) (cT (cJ (om 0) (po 3) (by simp) (by simp))
       (cJ (om 0) (po 2) (by simp) (by simp))))
       (lL (po 3) (po 2) (by simp) (by simp))))))
   intro hf;rcases spm.2.2 _ hf with hm | ⟨_,hr,_⟩
   · exact pne 0 1 (by omega) (List.mem_singleton.1 hm)
   · exact aJ _ hr
  have na2 : ¬ aW (pv 0) (ka (pv 2) (bn (pv 2) (pv 1))):=by
   have sp2:aE (ay:W) [pv 1] (ka (pv 2) (bn (pv 2) (pv 1))):=
    gk (pe 2) (cJ (po 2) (po 1) (by simp) (by simp))
   intro hf;rcases sp2.2.2 _ hf with hm | ⟨_,hr,_⟩
   · exact pne 0 1 (by omega) (List.mem_singleton.1 hm)
   · exact aJ _ hr
  change az (pv 0) cz.1 (bJ (pv 1) _)=_
  rw [a3 cz0 (po 1) (ar (bL ha1 ha2) hmin) (pne 1 0 (by omega)),
   a9 cz0 (bL ha1 ha2) hmin,dx cz0 hmin nm,
   dr cz0 ha1 ha2,dx cz0 ha2 na2,
   a3 cz0 (po 2) (ar (ai (po 2) (po 1))
    (aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) (po 0)))))
    (pne 2 0 (by omega)),
   a9 cz0 (ai (po 2) (po 1))
    (aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) (po 0)))),
   aM cz0 (po 2) (po 1),sw_ne 0 2 _ (by omega),sw_ne 0 1 _ (by omega),
   a3 cz0 (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) (po 0)))
    (pne 3 0 (by omega)),
   a9 cz0 (ai (po 3) (po 2)) (ai (po 3) (po 0)),
   aM cz0 (po 3) (po 2),sw_ne 0 3 _ (by omega),sw_ne 0 2 _ (by omega),
   aM cz0 (po 3) (po 0),sw_ne 0 3 _ (by omega),aA]
 have eval_f : ∀ (cf:di W),
  E (az (pv 1) cf.1
   (bz (e7 (bJ (pv 2) (bz (bn (pv 2) (pv 1))
    (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) cz.1)))))
    (ka (pv 2) (bn (pv 2) (pv 1))))
   (ka (pv 2) (e7 (bn (pv 2) (pv 1)) (bJ (pv 3) (bz (bn (pv 3) (pv 1))
    (bz (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
     (hH (pv 3) (pv 2))))))))) aj↔
  (((∀ cs:di W,E (bn cs.1 cf.1) aj→
   ∀ cu:di W,E (bn cu.1 cs.1) aj→E (bn cu.1 cz.1) aj)∧
   (∃ cs:di W,E (bn cs.1 cf.1) aj))→
   ∃ cm:di W,E (bn cm.1 cf.1) aj∧
    ∀ cu:di W,E (bn cu.1 cf.1) aj→
     (∀ cx:di W,E (bn cx.1 cu.1) aj→E (bn cx.1 cm.1) aj)→
      E (hH cu.1 cm.1) aj):=fun cf=>by
  have fo:=od cf.2;have zo:=od cz.2
  have hsub0:=aB (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))
  have nsub : ¬ aW (pv 1)
   (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2)))):=by
   intro h;obtain ⟨_,h1⟩:=(cl (om 0)
    (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))).1 h
   rcases (bW (ai (om 0) (po 3)) (ai (om 0) (po 2))).1 h1 with h2 | h2
   · exact ((cp (om 0) (po 3)).1 h2).elim (pn0 1) (pne 1 3 (by omega))
   · exact ((cp (om 0) (po 2)).1 h2).elim (pn0 1) (pne 1 2 (by omega))
  have h3z:=aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) zo))
  have ha1z:=aB (po 2) (ar (ai (po 2) (po 1)) h3z)
  have ha2z:=dk (po 2) (ai (po 2) (po 1))
  have hm3:=ar (ai (po 3) (po 1)) (ar hsub0 (bS (po 3) (po 2)))
  have hmin2:=bL (ai (po 2) (po 1)) (aB (po 3) hm3)
  rw [a9 fo (bL ha1z ha2z) (dk (po 2) hmin2),
   dr fo ha1z ha2z,
   a3 fo (po 2) (ar (ai (po 2) (po 1)) h3z) (pne 2 1 (by omega)),
   a9 fo (ai (po 2) (po 1)) h3z,
   aM fo (po 2) (po 1),sw_ne 1 2 _ (by omega),aA,
   a3 fo (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) zo))
    (pne 3 1 (by omega)),
   a9 fo (ai (po 3) (po 2)) (ai (po 3) zo),
   aM fo (po 3) (po 2),sw_ne 1 3 _ (by omega),sw_ne 1 2 _ (by omega),
   aM fo (po 3) zo,sw_ne 1 3 _ (by omega),a5 (pe 1) cz.2,
   ek fo (po 2) (ai (po 2) (po 1)) (pne 2 1 (by omega)),
   aM fo (po 2) (po 1),sw_ne 1 2 _ (by omega),aA,
   ek fo (po 2) hmin2 (pne 2 1 (by omega)),
   dr fo (ai (po 2) (po 1)) (aB (po 3) hm3),
   aM fo (po 2) (po 1),sw_ne 1 2 _ (by omega),aA,
   a3 fo (po 3) hm3 (pne 3 1 (by omega)),
   a9 fo (ai (po 3) (po 1)) (ar hsub0 (bS (po 3) (po 2))),
   aM fo (po 3) (po 1),sw_ne 1 3 _ (by omega),aA,
   a9 fo hsub0 (bS (po 3) (po 2)),dx fo hsub0 nsub,
   cP fo (po 3) (po 2),sw_ne 1 3 _ (by omega),sw_ne 1 2 _ (by omega)]
  have e_p1:cn (pv 2) (bz (bn (pv 2) cf.1)
   (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) cz.1)))):=
   jn (g7 (Or.inl rfl) (Or.inr cf.2) (po 2))
    ⟨aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) zo)),
     fun u hu=>by
      obtain ⟨hne,hf⟩:=(cl (po 3)
       (ar (ai (po 3) (po 2)) (ai (po 3) zo))).1 hu
      rcases (bW (ai (po 3) (po 2)) (ai (po 3) zo)).1 hf with h | h
      · exact ((cp (po 3) (po 2)).1 h).elim (fun e=>(hne e).elim) Or.inl
      · exact ((cp (po 3) zo).1 h).elim
         (fun e=>(hne e).elim) (fun e=>Or.inr (e ▸ cz.2)),
     fun w hw=>((dn (po 3)
      (ar (ai (po 3) (po 2)) (ai (po 3) zo))).1 hw).elim (· ▸ pe 3)
      fun h=>((dC (ai (po 3) (po 2)) (ai (po 3) zo)).1 h).elim
       (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)
       (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)⟩
  have e_p2:cn (pv 2) (bn (pv 2) cf.1):=g7 (Or.inl rfl) (Or.inr cf.2) (po 2)
  have f3:=ar (ai (po 3) fo) (ar hsub0 (bS (po 3) (po 2)))
  have e_p3:cn (pv 2) (e7 (bn (pv 2) cf.1) (bJ (pv 3)
   (bz (bn (pv 3) cf.1) (bz
    (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
    (hH (pv 3) (pv 2)))))):=
   nr e_p2 ⟨aB (po 3) f3,fun u hu=>by
    obtain ⟨hne3,hf⟩:=(cl (po 3) f3).1 hu
    rcases (bW (ai (po 3) fo) (ar hsub0 (bS (po 3) (po 2)))).1 hf
     with h | h
    · exact ((cp (po 3) fo).1 h).elim
       (fun e=>(hne3 e).elim) (fun e=>Or.inr (e ▸ cf.2))
    · rcases (bW hsub0 (bS (po 3) (po 2))).1 h with h1 | h1
      · obtain ⟨hne0,h2⟩:=(cl (om 0)
         (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))).1 h1
        rcases (bW (ai (om 0) (po 3)) (ai (om 0) (po 2))).1 h2
         with h3 | h3
        · exact ((cp (om 0) (po 3)).1 h3).elim
           (fun e=>(hne0 e).elim) (fun e=>(hne3 e).elim)
        · exact ((cp (om 0) (po 2)).1 h3).elim (fun e=>(hne0 e).elim) Or.inl
      · exact ((dB (po 3) (po 2)).1 h1).elim (fun e=>(hne3 e).elim) Or.inl,
    fun w hw=>((dn (po 3) f3).1 hw).elim (· ▸ pe 3) fun h=>
     ((dC (ai (po 3) fo) (ar hsub0 (bS (po 3) (po 2)))).1 h).elim
      (fun h'=>(bf ⟨by omega,by omega⟩ h').elim) fun h1=>
      ((dC hsub0 (bS (po 3) (po 2))).1 h1).elim
       (fun h2=>((dn (om 0)
        (ar (ai (om 0) (po 3)) (ai (om 0) (po 2)))).1 h2).elim
        (· ▸ ak 0) fun h3=>
        ((dC (ai (om 0) (po 3)) (ai (om 0) (po 2))).1 h3).elim
         (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)
         (fun h'=>(bf ⟨by omega,by omega⟩ h').elim))
       (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)⟩
  rw [dh (on (j6 (pe 2) e_p1) (pm (pe 2) e_p2)) (pm (pe 2) e_p3),
   gE (j6 (pe 2) e_p1) (pm (pe 2) e_p2),
   dq (pe 2) e_p1,iG (pe 2) e_p2,iG (pe 2) e_p3]
  have i1:(∀ c,ba c→E (az (pv 2) c (bz (bn (pv 2) cf.1)
   (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) cz.1))))) aj)↔
   ∀ cs:di W,E (bn cs.1 cf.1) aj→
    ∀ cu:di W,E (bn cu.1 cs.1) aj→E (bn cu.1 cz.1) aj:=by
   have one : ∀ (cs:di W),
    E (az (pv 2) cs.1 (bz (bn (pv 2) cf.1)
     (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) cz.1))))) aj↔
    (E (bn cs.1 cf.1) aj→
     ∀ cu:di W,E (bn cu.1 cs.1) aj→E (bn cu.1 cz.1) aj):=
    fun cs=>by
     have so:=od cs.2
     have e3:=jn (g7 (Or.inl rfl) (Or.inr cs.2) (po 3))
      (g7 (Or.inl rfl) (Or.inr cz.2) (po 3))
     rw [a9 so (ai (po 2) fo) (aB (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) zo))),
      aM so (po 2) fo,aA,a5 (pe 2) cf.2,
      a3 so (po 3) (ar (ai (po 3) (po 2)) (ai (po 3) zo)) (pne 3 2 (by omega)),
      a9 so (ai (po 3) (po 2)) (ai (po 3) zo),
      aM so (po 3) (po 2),sw_ne 2 3 _ (by omega),aA,
      aM so (po 3) zo,sw_ne 2 3 _ (by omega),a5 (pe 2) cz.2,
      dh (gL cs.2 cf.2) (j6 (pe 3) e3),dq (pe 3) e3]
     refine imp_congr_right fun _=>⟨fun h cu => ?_,fun h u hu => ?_⟩
     · have h':=h cu.1 cu.2
       rwa [a9 (od cu.2) (ai (po 3) so) (ai (po 3) zo),
        aM (od cu.2) (po 3) so,aA,a5 (pe 3) cs.2,
        aM (od cu.2) (po 3) zo,aA,a5 (pe 3) cz.2,
        dh (gL cu.2 cs.2) (gL cu.2 cz.2)] at h'
     · have h':=h ⟨u,hu⟩
       rwa [a9 (od hu) (ai (po 3) so) (ai (po 3) zo),
        aM (od hu) (po 3) so,aA,a5 (pe 3) cs.2,
        aM (od hu) (po 3) zo,aA,a5 (pe 3) cz.2,
        dh (gL hu cs.2) (gL hu cz.2)]
   exact ⟨fun h cs=>(one cs).1 (h cs.1 cs.2),fun h c hc=>(one ⟨c,hc⟩).2 (h ⟨c,hc⟩)⟩
  have i2:(∃ c,ba c∧E (az (pv 2) c (bn (pv 2) cf.1)) aj)↔
   ∃ cs:di W,E (bn cs.1 cf.1) aj:=
   ⟨fun ⟨c,hc,h⟩=>⟨⟨c,hc⟩,by
    rwa [aM (od hc) (po 2) fo,aA,a5 (pe 2) cf.2] at h⟩,
    fun ⟨cs,h⟩=>⟨cs.1,cs.2,by
     rwa [aM (od cs.2) (po 2) fo,aA,a5 (pe 2) cf.2]⟩⟩
  have i3:(∃ c,ba c∧E (az (pv 2) c (e7 (bn (pv 2) cf.1) (bJ (pv 3)
   (bz (bn (pv 3) cf.1) (bz
    (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
    (hH (pv 3) (pv 2))))))) aj)↔
   ∃ cm:di W,E (bn cm.1 cf.1) aj∧
    ∀ cu:di W,E (bn cu.1 cf.1) aj→
     (∀ cx:di W,E (bn cx.1 cu.1) aj→E (bn cx.1 cm.1) aj)→
      E (hH cu.1 cm.1) aj:=by
   have one : ∀ (cm:di W),
    E (az (pv 2) cm.1 (e7 (bn (pv 2) cf.1) (bJ (pv 3)
     (bz (bn (pv 3) cf.1) (bz
      (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
      (hH (pv 3) (pv 2))))))) aj↔
    E (bn cm.1 cf.1) aj∧
     ∀ cu:di W,E (bn cu.1 cf.1) aj→
      (∀ cx:di W,E (bn cx.1 cu.1) aj→E (bn cx.1 cm.1) aj)→
       E (hH cu.1 cm.1) aj:=fun cm=>by
    have mo:=od cm.2
    have sub_m:=aB (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) mo))
    have e3:cn (pv 3) (bz (bn (pv 3) cf.1) (bz
     (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) cm.1)))
     (hH (pv 3) cm.1))):=
     jn (g7 (Or.inl rfl) (Or.inr cf.2) (po 3))
      (jn ⟨sub_m,fun u hu=>by
       obtain ⟨hne0,h1⟩:=(cl (om 0)
        (ar (ai (om 0) (po 3)) (ai (om 0) mo))).1 hu
       rcases (bW (ai (om 0) (po 3)) (ai (om 0) mo)).1 h1 with h | h
       · exact ((cp (om 0) (po 3)).1 h).elim (fun e=>(hne0 e).elim) Or.inl
       · exact ((cp (om 0) mo).1 h).elim
          (fun e=>(hne0 e).elim) (fun e=>Or.inr (e ▸ cm.2)),
       fun w hw=>((dn (om 0)
        (ar (ai (om 0) (po 3)) (ai (om 0) mo))).1 hw).elim
        (· ▸ ak 0) fun h=>
        ((dC (ai (om 0) (po 3)) (ai (om 0) mo)).1 h).elim
         (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)
         (fun h'=>(bf ⟨by omega,by omega⟩ h').elim)⟩
       (nG (Or.inl rfl) (Or.inr cm.2) (po 3)))
    rw [dr mo (ai (po 2) fo) (aB (po 3) f3),
     aM mo (po 2) fo,aA,a5 (pe 2) cf.2,
     a3 mo (po 3) f3 (pne 3 2 (by omega)),
     a9 mo (ai (po 3) fo) (ar hsub0 (bS (po 3) (po 2))),
     aM mo (po 3) fo,sw_ne 2 3 _ (by omega),a5 (pe 2) cf.2,
     a9 mo hsub0 (bS (po 3) (po 2)),
     a3 mo (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) (po 2))) (pn0 2).symm,
     a9 mo (ai (om 0) (po 3)) (ai (om 0) (po 2)),
     aM mo (om 0) (po 3),aX,if_neg (pn0 2).symm,sw_ne 2 3 _ (by omega),
     aM mo (om 0) (po 2),aX,if_neg (pn0 2).symm,aA,
     cP mo (po 3) (po 2),sw_ne 2 3 _ (by omega),aA,
     gE (gL cm.2 cf.2) (j6 (pe 3) e3),dq (pe 3) e3]
    refine and_congr_right fun _ => ?_
    have one_u : ∀ (cu:di W),
     E (az (pv 3) cu.1 (bz (bn (pv 3) cf.1) (bz
      (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) cm.1)))
      (hH (pv 3) cm.1)))) aj↔
     (E (bn cu.1 cf.1) aj→
      (∀ cx:di W,E (bn cx.1 cu.1) aj→E (bn cx.1 cm.1) aj)→
       E (hH cu.1 cm.1) aj):=fun cu=>by
     have uo:=od cu.2
     have e0:=jn (g7 (Or.inl rfl) (Or.inr cu.2) (om 0))
      (g7 (Or.inl rfl) (Or.inr cm.2) (om 0))
     rw [a9 uo (ai (po 3) fo) (ar sub_m (bS (po 3) mo)),
      aM uo (po 3) fo,aA,a5 (pe 3) cf.2,
      a9 uo sub_m (bS (po 3) mo),
      a3 uo (om 0) (ar (ai (om 0) (po 3)) (ai (om 0) mo)) (pn0 3).symm,
      a9 uo (ai (om 0) (po 3)) (ai (om 0) mo),
      aM uo (om 0) (po 3),aX,if_neg (pn0 3).symm,aA,
      aM uo (om 0) mo,aX,if_neg (pn0 3).symm,a5 (pe 3) cm.2,
      cP uo (po 3) mo,aA,a5 (pe 3) cm.2,
      dh (gL cu.2 cf.2) (j4 (j6 (ak 0) e0) (np cu.2 cm.2)),
      dh (j6 (ak 0) e0) (np cu.2 cm.2),
      dq (ak 0) e0]
     refine imp_congr_right fun _=>imp_congr_left ⟨fun h cx => ?_,fun h x hx => ?_⟩
     · have h':=h cx.1 cx.2
       rwa [a9 (od cx.2) (ai (om 0) uo) (ai (om 0) mo),
        aM (od cx.2) (om 0) uo,aA,a5 (ak 0) cu.2,
        aM (od cx.2) (om 0) mo,aA,a5 (ak 0) cm.2,
        dh (gL cx.2 cu.2) (gL cx.2 cm.2)] at h'
     · have h':=h ⟨x,hx⟩
       rwa [a9 (od hx) (ai (om 0) uo) (ai (om 0) mo),
        aM (od hx) (om 0) uo,aA,a5 (ak 0) cu.2,
        aM (od hx) (om 0) mo,aA,a5 (ak 0) cm.2,
        dh (gL hx cu.2) (gL hx cm.2)]
    exact ⟨fun h cu=>(one_u cu).1 (h cu.1 cu.2),
     fun h u hu=>(one_u ⟨u,hu⟩).2 (h ⟨u,hu⟩)⟩
   exact ⟨fun ⟨c,hc,h⟩=>⟨⟨c,hc⟩,(one ⟨c,hc⟩).1 h⟩,
    fun ⟨cm,h⟩=>⟨cm.1,cm.2,(one cm).2 h⟩⟩
  rw [i1,i2,i3]
 have ev_top:cn (pv 1)
  (bz (e7 (bJ (pv 2) (bz (bn (pv 2) (pv 1))
   (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) cz.1)))))
   (ka (pv 2) (bn (pv 2) (pv 1))))
  (ka (pv 2) (e7 (bn (pv 2) (pv 1)) (bJ (pv 3) (bz (bn (pv 3) (pv 1))
   (bz (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
    (hH (pv 3) (pv 2)))))))):=by
  have sp0:aE (ay:W) [pv 0,pv 1]
   (bz (e7 (bJ (pv 2) (bz (bn (pv 2) (pv 1))
    (bJ (pv 3) (bz (bn (pv 3) (pv 2)) (bn (pv 3) (pv 0))))))
    (ka (pv 2) (bn (pv 2) (pv 1))))
   (ka (pv 2) (e7 (bn (pv 2) (pv 1)) (bJ (pv 3) (bz (bn (pv 3) (pv 1))
    (bz (bJ (H 0) (bz (bn (H 0) (pv 3)) (bn (H 0) (pv 2))))
     (hH (pv 3) (pv 2)))))))):=
   cT (eD (ct (pe 2) (cT (cJ (po 2) (po 1) (by simp) (by simp))
    (ct (pe 3) (cT (cJ (po 3) (po 2) (by simp) (by simp))
     (cJ (po 3) (po 0) (by simp) (by simp))))))
    (gk (pe 2) (cJ (po 2) (po 1) (by simp) (by simp))))
   (gk (pe 2) (eD (cJ (po 2) (po 1) (by simp) (by simp))
    (ct (pe 3) (cT (cJ (po 3) (po 1) (by simp) (by simp))
     (cT (ct (ak 0) (cT (cJ (om 0) (po 3) (by simp) (by simp))
      (cJ (om 0) (po 2) (by simp) (by simp))))
      (lL (po 3) (po 2) (by simp) (by simp)))))))
  have h1:=jt (push_z.symm.trans
   (a3 (od cz.2) (po 1) sp0.1 (pne 1 0 (by omega))))
  rw [h1.2]
  exact dZ (n:=0) cz.2 sp0 (cw:=elim0) (fun r=>elim0 r)
 rw [push_z,dq (pe 1) ev_top]
 have rhs_iff:(∀ c,ba c→E (az (pv 1) c _) aj)↔
  ∀ cf:di W,
   ((∀ cs:di W,E (bn cs.1 cf.1) aj→
    ∀ cu:di W,E (bn cu.1 cs.1) aj→E (bn cu.1 cz.1) aj)∧
    (∃ cs:di W,E (bn cs.1 cf.1) aj))→
    ∃ cm:di W,E (bn cm.1 cf.1) aj∧
     ∀ cu:di W,E (bn cu.1 cf.1) aj→
      (∀ cx:di W,E (bn cx.1 cu.1) aj→E (bn cx.1 cm.1) aj)→
       E (hH cu.1 cm.1) aj:=
  ⟨fun h cf=>(eval_f cf).1 (h cf.1 cf.2),fun h c hc=>(eval_f ⟨c,hc⟩).2 (h ⟨c,hc⟩)⟩
 rw [rhs_iff]
 exact me enum W n cw cz
lemma oq:
 (b6 enum W).Quot ⊨ zdfInfinityAx:=by
 have om:=ac (W:=W)
 have od : ∀ {x:W},ba x→E x O:=fun h=>ah h
 have ne_ev : ∀ a b:ℕ,a≠b→(H (2 * a):W)≠H (2 * b):=
  fun a b h e=>by have:=aK e;omega
 have m64:E (bn (H 6:W) (H 4)) aG:=ai (om 6) (om 4)
 have m62:E (bn (H 6:W) (H 2)) aG:=ai (om 6) (om 2)
 have e62:E (hH (H 6:W) (H 2)) aG:=bS (om 6) (om 2)
 let sc6:W:=bJ (H 6) (j9 (bn (H 6) (H 4))
  (px (bn (H 6) (H 2)) (hH (H 6) (H 2))))
 have fsc6:E sc6 aG:=aB (om 6) (fc m64 (kT m62 e62))
 have fz0:E (bz (fh (H 2:W)) (bn (H 2) (H 0))) aG:=
  ar (cc (om 2)) (ai (om 2) (om 0))
 have fex0:E (ka (H 4:W) (e7 (bn (H 4) (H 0)) sc6)) aG:=
  dk (om 4) (bL (ai (om 4) (om 0)) fsc6)
 have fs0:E (bz (bn (H 2:W) (H 0))
  (ka (H 4) (e7 (bn (H 4) (H 0)) sc6))) aG:=
  ar (ai (om 2) (om 0)) fex0
 have sps6:aE (ay:W) [H 2,H 4] sc6:=
  ct (ak 3) (kp (cJ (om 6) (om 4) (by simp) (by simp))
   (pP (cJ (om 6) (om 2) (by simp) (by simp))
    (lL (om 6) (om 2) (by simp) (by simp))))
 have sp2:aE (ay:W) [H 0,H 2]
  (bz (bn (H 2) (H 0))
   (ka (H 4) (e7 (bn (H 4) (H 0)) sc6))):=
  cT (cJ (om 2) (om 0) (by simp) (by simp))
   (gk (ak 2) (eD (cJ (om 4) (om 0) (by simp) (by simp))
    (ct (ak 3) (kp (cJ (om 6) (om 4) (by simp) (by simp))
     (pP (cJ (om 6) (om 2) (by simp) (by simp))
      (lL (om 6) (om 2) (by simp) (by simp)))))))
 have sp_inf:cn (H 0:W)
  (e7 (bJ (H 2) (bz (fh (H 2)) (bn (H 2) (H 0))))
   (bJ (H 2) (bz (bn (H 2) (H 0))
    (ka (H 4) (e7 (bn (H 4) (H 0)) sc6))))):=
  o5 (eD
   (ct (ak 1) (cT (jA (om 2) (by simp))
    (cJ (om 2) (om 0) (by simp) (by simp))))
   (ct (ak 1) (cT (cJ (om 2) (om 0) (by simp) (by simp))
    (gk (ak 2) (eD (cJ (om 4) (om 0) (by simp) (by simp))
     (ct (ak 3) (kp (cJ (om 6) (om 4) (by simp) (by simp))
      (pP (cJ (om 6) (om 2) (by simp) (by simp))
       (lL (om 6) (om 2) (by simp) (by simp))))))))))
 obtain ⟨w,hw,hsw⟩:=(iG (ak 0) sp_inf).1 o3
 have wo:=od hw
 have hsc_nf : ¬ aW (H 0) sc6:=fun h=>by
  rcases sps6.2.2 _ h with hm | ⟨_,hr,_⟩
  · simp at hm;rcases hm with e | e <;> have:=aK e <;> omega
  · exact aJ _ hr
 have sub_s0:az (H 0) w
  (bz (bn (H 2) (H 0))
   (ka (H 4) (e7 (bn (H 4) (H 0)) sc6)))=
  bz (bn (H 2) w) (ka (H 4) (e7 (bn (H 4) w) sc6)):=by
  have n10:=ne_ev 1 0 (by omega);have n20:=ne_ev 2 0 (by omega)
  have s1:aX (H 0) w (H 2)=H 2:=if_neg n10
  have s2:aX (H 0) w (H 4)=H 4:=if_neg n20
  rw [a9 wo (ai (om 2) (om 0)) fex0,
   aM wo (om 2) (om 0),s1,aA,
   ek wo (om 4) (bL (ai (om 4) (om 0)) fsc6) n20,
   dr wo (ai (om 4) (om 0)) fsc6,
   aM wo (om 4) (om 0),s2,aA,
   dx wo fsc6 hsc_nf]
 have n10:=ne_ev 1 0 (by omega)
 have s10:aX (H 0) w (H 2)=H 2:=if_neg n10
 rw [dr wo (aB (om 2) fz0) (aB (om 2) fs0),
  a3 wo (om 2) fz0 n10,
  a9 wo (cc (om 2)) (ai (om 2) (om 0)),
  cG wo (om 2),s10,
  aM wo (om 2) (om 0),s10,aA,
  a3 wo (om 2) fs0 n10,sub_s0] at hsw
 have e_z:=jn (ns (Or.inl rfl) (om 2)) (g7 (Or.inl rfl) (Or.inr hw) (om 2))
 have e_s:cn (H 2)
  (bz (bn (H 2) w) (ka (H 4) (e7 (bn (H 4) w) sc6))):=by
  have h':=dZ (n:=0) hw sp2 (cw:=elim0) (fun r=>elim0 r)
  simp only [aI] at h';rwa [sub_s0] at h'
 obtain ⟨hz_in,hsc⟩:=
  (gE (j6 (ak 1) e_z) (j6 (ak 1) e_s)).1 hsw
 simp only [zdfInfinityAx,Sentence.Realize,Formula.Realize,realize_ex,
  realize_inf,realize_all,realize_imp,
  realize_iff,realize_sup,realize_bdEqual,
  o6,lw]
 refine ⟨⟨w,hw⟩,?_,fun cx hxw => ?_⟩
 · obtain ⟨c0,hc0,hz0,_⟩:=fI (W:=W)
   have h0:=(dq (ak 1) e_z).1 hz_in c0 hc0
   rw [a9 (od hc0) (cc (om 2)) (ai (om 2) wo),
    cG (od hc0) (om 2),aA,
    aM (od hc0) (om 2) wo,aA,a5 (ak 1) hw] at h0
   have hm:=(dh (nq hc0) (gL hc0 hw)).1 h0 hz0
   have e0:(zeroT.realize (Sum.elim (default:Empty→_)
    (snoc (default:Fin 0→_) (fz enum W ⟨w,hw⟩))):
    (b6 enum W).Quot)=fz enum W ⟨c0,hc0⟩:=
    (mF enum W _ _ ⟨c0,hc0⟩).2 hz0
   have heq:(fun i:Fin 2=>Term.realize
    (Sum.elim (default:Empty→_) (snoc (default:Fin 0→_) (fz enum W ⟨w,hw⟩)))
    (![zeroT,bvar 0] i)) = ![fz enum W ⟨c0,hc0⟩,fz enum W ⟨w,hw⟩]:=
    funext fun r=>Fin.cases e0 (fun s=>Fin.cases rfl (fun t=>elim0 t) s) r
   change Structure.RelMap (L:=zdfLang) SetRel.mem _
   rw [heq];exact (n6 enum W).2 hm
 · have hsn2:snoc (snoc (default:Fin 0→_) (fz enum W ⟨w,hw⟩)) (fz enum W cx)=
    fun r=>fz enum W (![⟨w,hw⟩,cx] r):=
    funext fun r=>match r with | ⟨0,_⟩ | ⟨1,_⟩=>rfl
   rw [hsn2,kI] at hxw
   have hxm:E (bn cx.1 w) aj:=hxw
   have xo:=od cx.2
   have n31:=ne_ev 3 1 (by omega);have n21:=ne_ev 2 1 (by omega)
   have s31:aX (H 2) cx.1 (H 6)=H 6:=if_neg n31
   have s21:aX (H 2) cx.1 (H 4)=H 4:=if_neg n21
   let sc6x:W:=bJ (H 6) (j9 (bn (H 6) (H 4))
    (px (bn (H 6) cx.1) (hH (H 6) cx.1)))
   have fsc6x:E sc6x aG:=
    aB (om 6) (fc m64 (kT (ai (om 6) xo) (bS (om 6) xo)))
   have eq6:az (H 2) cx.1 sc6=sc6x:=by
    rw [a3 xo (om 6) (fc m64 (kT m62 e62)) n31,
     ig xo m64 (kT m62 e62),
     aM xo (om 6) (om 4),s31,s21,
     m6 xo m62 e62,aM xo (om 6) (om 2),s31,aA,
     cP xo (om 6) (om 2),s31,aA]
   have h1:=(dq (ak 1) e_s).1 hsc cx.1 cx.2
   rw [a9 xo (ai (om 2) wo) (dk (om 4) (bL (ai (om 4) wo) fsc6)),
    aM xo (om 2) wo,aA,a5 (ak 1) hw,
    ek xo (om 4) (bL (ai (om 4) wo) fsc6) n21,
    dr xo (ai (om 4) wo) fsc6,
    aM xo (om 4) wo,s21,a5 (ak 1) hw,eq6] at h1
   have e4:cn (H 4) (e7 (bn (H 4) w) sc6x):=
    nr (g7 (Or.inl rfl) (Or.inr hw) (om 4)) (by
     have h':=dZ (n:=0) cx.2 sps6 (cw:=elim0) (fun r=>elim0 r)
     simp only [aI] at h';rwa [eq6] at h')
   obtain ⟨y,hy,hsy⟩:=(iG (ak 2) e4).1
    ((dh (gL cx.2 hw) (pm (ak 2) e4)).1 h1 hxm)
   have yo:=od hy
   have n32:=ne_ev 3 2 (by omega)
   have s32:aX (H 4) y (H 6)=H 6:=if_neg n32
   have m6x:=ai (om 6) xo;have e6x:=bS (om 6) xo
   rw [dr yo (ai (om 4) wo) fsc6x,
    aM yo (om 4) wo,aA,a5 (ak 2) hw,
    a3 yo (om 6) (fc m64 (kT m6x e6x)) n32,
    ig yo m64 (kT m6x e6x),
    aM yo (om 6) (om 4),s32,aA,
    m6 yo m6x e6x,aM yo (om 6) xo,s32,a5 (ak 2) cx.2,
    cP yo (om 6) xo,s32,a5 (ak 2) cx.2] at hsy
   have e6:=pQ (g7 (Or.inl rfl) (Or.inr hy) (om 6))
    (qC (g7 (Or.inl rfl) (Or.inr cx.2) (om 6))
     (nG (Or.inl rfl) (Or.inr cx.2) (om 6)))
   obtain ⟨hyw,hiff⟩:=(gE (gL hy hw) (j6 (ak 3) e6)).1 hsy
   refine ⟨⟨y,hy⟩,?_,fun cu => ?_⟩
   · have hsn3:snoc (snoc (snoc (default:Fin 0→_) (fz enum W ⟨w,hw⟩))
      (fz enum W cx)) (fz enum W ⟨y,hy⟩)=
      fun r=>fz enum W (![⟨w,hw⟩,cx,⟨y,hy⟩] r):=
      funext fun r=>match r with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩=>rfl
     rw [hsn3,kI];exact hyw
   · have uo:=od cu.2
     have hu:=(dq (ak 3) e6).1 hiff cu.1 cu.2
     rw [ig uo (ai (om 6) yo) (kT m6x e6x),
      aM uo (om 6) yo,aA,a5 (ak 3) hy,
      m6 uo m6x e6x,aM uo (om 6) xo,aA,
      a5 (ak 3) cx.2,
      cP uo (om 6) xo,aA,a5 (ak 3) cx.2,
      nH (gL cu.2 hy) (qH (gL cu.2 cx.2) (np cu.2 cx.2)),
      qk (gL cu.2 cx.2) (np cu.2 cx.2)] at hu
     let cs4:Fin 4→di W := ![⟨w,hw⟩,cx,⟨y,hy⟩,cu]
     have hsn4:snoc (snoc (snoc (snoc (default:Fin 0→_)
      (fz enum W ⟨w,hw⟩)) (fz enum W cx)) (fz enum W ⟨y,hy⟩)) (fz enum W cu)=
      fun r=>fz enum W (cs4 r):=
      funext fun r=>match r with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩=>rfl
     rw [hsn4,kI,kI]
     simpa [cs4,bvar,Term.realize,op] using hu
lemma os (henum:IsFormulaEnumeration enum):
 ∀ σ∈zDiffFuncTheory enum,(b6 enum W).Quot ⊨ σ:=by
 have om:=ac (W:=W)
 have od : ∀ {x:W},ba x→E x O:=ah
 have ne0 : ∀ {n} (r:Fin n),(H 0:W)≠H (2 * (2+r.1)):=
  fun r e=>by have:=aK e;omega
 have ne2 : ∀ {n} (r:Fin n),(H 2:W)≠H (2 * (2+r.1)):=
  fun r e=>by have:=aK e;omega
 have ne20:(H 2:W)≠H 0:=fun e=>by have:=aK e;omega
 intro σ hσ
 rcases hσ with ((h0 | ⟨n,i,rfl⟩) | ⟨n,i,j,rfl⟩) | ⟨n,i,rfl⟩
 · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact fL enum W extensionalityAx
      (c9 (Or.inl rfl) (f9 _))
   · simp only [zeroEmptyAx,Sentence.Realize,Formula.Realize,realize_all,
      realize_not,lw]
     intro cz hm
     obtain ⟨c0,hc0,hz0,_⟩:=fI (W:=W)
     have e0:(zeroT.realize (Sum.elim (default:Empty→_) (snoc (default:Fin 0→_) (fz enum W cz))):
      (b6 enum W).Quot)=fz enum W ⟨c0,hc0⟩:=
      (mF enum W _ _ ⟨c0,hc0⟩).2 hz0
     have hm':E (bn cz.1 c0) aj:=by
      have heq:(fun i:Fin 2=>Term.realize
       (Sum.elim (default:Empty→_) (snoc (default:Fin 0→_) (fz enum W cz)))
       (![bvar 0,zeroT] i)) = ![fz enum W cz,fz enum W ⟨c0,hc0⟩]:=
       funext fun r=>Fin.cases rfl (fun s=>Fin.cases e0 (fun t=>elim0 t) s) r
      change Structure.RelMap (L:=zdfLang) SetRel.mem _ at hm
      rw [heq] at hm;exact (n6 enum W).1 hm
     have h1:=(dq (ak 0) (o5 (ct (ak 1)
      (cT (jA (om 2) (by simp))
       (jq (cJ (om 0) (om 2) (by simp) (by simp))))))).1 nX cz.1 cz.2
     have s20:aX (H 0) cz.1 (H 2)=H 2:=if_neg ne20
     rw [a3 (od cz.2) (om 2)
      (ar (cc (om 2)) (aV (ai (om 0) (om 2)))) ne20,
      a9 (od cz.2) (cc (om 2)) (aV (ai (om 0) (om 2))),
      cG (od cz.2) (om 2),s20,
      ga (od cz.2) (ai (om 0) (om 2)),
      aM (od cz.2) (om 0) (om 2),aA,s20] at h1
     have h2:=(dq (ak 1)
      (jn (ns (Or.inl rfl) (om 2))
       (l0 (g7 (Or.inr cz.2) (Or.inl rfl) (om 2))))).1 h1 c0 hc0
     rw [a9 (od hc0) (cc (om 2)) (aV (ai (od cz.2) (om 2))),
      cG (od hc0) (om 2),aA,
      ga (od hc0) (ai (od cz.2) (om 2)),
      aM (od hc0) (od cz.2) (om 2),
      a5 (ak 1) cz.2,aA] at h2
     exact (h7 (gL cz.2 hc0)).1
      ((dh (nq hc0) (j5 (gL cz.2 hc0))).1 h2 hz0) hm'
   · exact fL enum W pairingAx
      (c9 (Or.inr (Or.inl rfl)) (f9 _))
   · exact fL enum W unionAx
      (c9 (Or.inr (Or.inr (Or.inl rfl))) (f9 _))
   · exact fL enum W powersetAx
      (c9 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (f9 _))
   · exact oq enum W
   · exact fL enum W foundationAx
      (c9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (f9 _))
 · let φ:=enum n i
   have hfv:=(henum n).1 i
   let eφ:W:=be (bC φ)
   let c:=eX φ
   have ec:bu eφ=H c:=dg (bC φ)
   have hφx:=f8 (W:=W) φ hfv
   have spT:aE (H n) [] (iQ eφ):=
    ct (ak 0) (gk (ak 1) (eN (om n) hφx (by simp) (by simp)))
   let fa:W:=dd (H n) (H c) (dN (H n) (H 0)) (H 2)
   have spB1:aE (H n) [] (bJ (H 0) (bJ (H 2) (bz fa eφ))):=
    ct (ak 0) (ct (ak 1) (cT
     (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))
     (eN (om n) hφx (by simp) (by simp))))
   have spB2:aE (H n) []
    (bJ (H 0) (bJ (H 2) (bz fa (fh (H 2))))):=
    ct (ak 0) (ct (ak 1) (cT
     (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))
     (jA (om 2) (by simp))))
   have hax:=o4 (W:=W) φ hfv
   unfold mB at hax;rw [ec] at hax
   have hax':=(iB n (eD (cT spT spB1) (cT (jq spT) spB2))).1 hax
   clear hax;rename' hax'=>hax
   rw [attributionAx,mG];intro cw
   let cwv:Fin n→W:=fun r=>(cw r).1
   have hcw : ∀ r,ba (cwv r):=fun r=>(cw r).2
   have hw:=hax cwv hcw
   rw [eC 2 hcw (ar spT.1 spB1.1) (ar (aV spT.1) spB2.1),
    c6 2 hcw spT.1 spB1.1,c6 2 hcw (aV spT.1) spB2.1,
    e5 2 hcw spT.1,
    gE (j4 (ds spT hcw) (ds spB1 hcw))
     (j4 (j5 (ds spT hcw)) (ds spB2 hcw)),
    dh (ds spT hcw) (ds spB1 hcw),
    dh (j5 (ds spT hcw)) (ds spB2 hcw),
    h7 (ds spT hcw)] at hw
   have ffa:=bB (om n) (om c) (eM (om n) (om 0)) (om 2)
   simp only [realize_inf,realize_imp,
    realize_not]
   rw [kL enum W φ hfv cw]
   simp only [realize_all,realize_imp,
    realize_bdEqual,lw]
   refine ⟨fun ht cx cy hfeq => ?_,fun hnt cx => ?_⟩
   · have h1:=hw.1 ht
     rw [ch 2 hcw (om 0) (aB (om 2) (ar ffa (aU _))) ne0] at h1
     have sp1:aE (H n) [H 0] (bJ (H 2) (bz fa eφ)):=
      ct (ak 1) (cT (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))
       (eN (om n) hφx (by simp) (by simp)))
     have sp2:aE (H n) [H 0,H 2] (bz fa eφ):=
      cT (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))
       (eN (om n) hφx (by simp) (by simp))
     have spφ:aE (H n) [H 0,H 2] eφ:=
      eN (om n) hφx (by simp) (by simp)
     have hx:=(dq (ak 0) (fJ sp1 hcw)).1 h1 cx.1 cx.2
     rw [ch 2 hcw (om 2) (ar ffa (aU _)) ne2,
      a3 (od cx.2) (om 2)
       (bp 2 hcw (ar ffa (aU _))) ne20] at hx
     have hy:=(dq (ak 1) (dZ cx.2 sp2 hcw)).1 hx cy.1 cy.2
     rw [c6 2 hcw ffa (aU _),
      eP n (om c) hcw (om 0) (om 2) ne0 ne2,
      a9 (od cx.2) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0) (fun j=>od (hcw j)) r) (om 2))
        (bp 2 hcw (aU _)),
      dD n (om c) hcw (ak 0) cx.2 (om 0) (om 2),
      aA,aX,if_neg ne20,a9 (od cy.2) (bB (om n) (om c) (b9 fun r=>Fin.cases (od cx.2) (fun j=>od
        (hcw j)) r) (om 2)) (a8 (od cx.2) (bp 2 hcw (aU _))),
      dD n (om c) hcw (ak 1) cy.2 (od cx.2) (om 2),
      a5 (ak 1) cx.2,aA] at hy
     let cs2:Fin (n+2)→di W:=snoc (snoc cw cx) cy
     have hsn:snoc (snoc (fun r=>fz enum W (cw r)) (fz enum W cx)) (fz enum W cy)=
      fun r=>fz enum W (cs2 r):=by
      ext j;exact lastCases (by simp [cs2,snoc]) (fun k=>
       lastCases (by simp [cs2,snoc]) (fun r=>by simp [cs2,snoc]) k) j
     have hf':E (dd (H n) (H c) (bY (n+1) (Fin.cons cx.1 cwv)) cy.1)
      aj:=by
      rw [hsn] at hfeq
      have h':=(kH enum W n i ⟨n,by omega⟩ (Nat.le_add_right n 2) cs2 cy).1
       (by simpa [bvar,Term.realize,cs2,snoc] using hfeq)
      have ec2:(Fin.cons (cs2 ⟨n,by omega⟩).1
       (fun r:Fin n=>(cs2 ⟨r.1,by omega⟩).1):Fin (n+1)→W)=Fin.cons cx.1 cwv:=by
       ext j;exact Fin.cases (by simp [cs2,snoc])
        (fun r=>by simp [cs2,snoc,cwv]) j
      rwa [ec2] at h'
     have hres:=(dh (i8 n (om c)
      (fun r=>Fin.cases cx.2 (fun j=>hcw j) r) cy.2)
      (gl cy.2 (dZ cx.2 spφ hcw))).1 hy hf'
     rw [hsn,gW]
     have ex:(cs2 ⟨n,by omega⟩).1=cx.1:=by simp [cs2,snoc]
     have ey:(cs2 ⟨n+1,by omega⟩).1=cy.1:=by simp [cs2,snoc]
     have ew:(fun r:Fin n=>(cs2 ⟨r.1,by omega⟩).1)=cwv:=by
      ext r;simp [cs2,snoc,Nat.lt_succ_of_lt r.2,r.2,cwv]
     rwa [ex,ey,ew]
   · have h2:=hw.2 hnt
     rw [ch 2 hcw (om 0)
      (aB (om 2) (ar ffa (cc (om 2)))) ne0] at h2
     have sp1:aE (H n) [H 0] (bJ (H 2) (bz fa (fh (H 2)))):=
      ct (ak 1) (cT (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))
       (jA (om 2) (by simp)))
     have sp2:aE (H n) [H 0,H 2] (bz fa (fh (H 2))):=
      cT (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))
       (jA (om 2) (by simp))
     have hx:=(dq (ak 0) (fJ sp1 hcw)).1 h2 cx.1 cx.2
     rw [ch 2 hcw (om 2) (ar ffa (cc (om 2))) ne2,
      a3 (od cx.2) (om 2)
       (bp 2 hcw (ar ffa (cc (om 2)))) ne20] at hx
     let cs1:Fin (n+1)→di W:=snoc cw cx
     have hsn:snoc (fun r=>fz enum W (cw r)) (fz enum W cx)=
      fun r=>fz enum W (cs1 r):=by
      ext j;exact lastCases (by simp [cs1,snoc]) (fun r=>by simp [cs1,snoc]) j
     obtain ⟨cy,hcy⟩:=Quotient.exists_rep
      ((fAppT n i ⟨n,Nat.lt_succ_self n⟩ (Nat.le_add_right n 1)).realize
       (Sum.elim (default:Empty→_) (fun r=>fz enum W (cs1 r))))
     have hcy':fz enum W cy=_:=hcy
     rw [hsn,← hcy'];refine ((mF enum W _ _ cy).2 ?_).symm
     have hf':=(kH enum W n i ⟨n,Nat.lt_succ_self n⟩
      (Nat.le_add_right n 1) cs1 cy).1 hcy.symm
     have ec1:(Fin.cons (cs1 ⟨n,Nat.lt_succ_self n⟩).1
      (fun r:Fin n=>(cs1 ⟨r.1,by omega⟩).1):Fin (n+1)→W)=Fin.cons cx.1 cwv:=by
      ext j;exact Fin.cases (by simp [cs1,snoc]) (fun r=>by simp [cs1,snoc,cwv]) j
     rw [ec1] at hf'
     have hy:=(dq (ak 1) (dZ cx.2 sp2 hcw)).1 hx cy.1 cy.2
     rw [c6 2 hcw ffa (cc (om 2)),
      eP n (om c) hcw (om 0) (om 2) ne0 ne2,
      li 2 hcw (om 2),c5 2 ne2,
      a9 (od cx.2) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0) (fun j=>od (hcw j)) r) (om 2))
        (cc (om 2)),
      dD n (om c) hcw (ak 0) cx.2 (om 0) (om 2),
      aA,aX,if_neg ne20,
      cG (od cx.2) (om 2),aX,if_neg ne20,
      a9 (od cy.2) (bB (om n) (om c) (b9 fun r=>Fin.cases (od cx.2) (fun j=>od (hcw j)) r) (om 2))
        (cc (om 2)),
      dD n (om c) hcw (ak 1) cy.2 (od cx.2) (om 2),
      a5 (ak 1) cx.2,aA,
      cG (od cy.2) (om 2),aA] at hy
     exact (dh (i8 n (om c)
      (fun r=>Fin.cases cx.2 (fun j=>hcw j) r) cy.2) (nq cy.2)).1 hy hf'
 · let φ:=enum n i;let ψ:=enum n j
   have hf1:=(henum n).1 i;have hf2:=(henum n).1 j
   let eφ:W:=be (bC φ);let eψ:W:=be (bC ψ)
   let c1:=eX φ;let c2:=eX ψ
   have ec1:bu eφ=H c1:=dg (bC φ)
   have ec2:bu eψ=H c2:=dg (bC ψ)
   have h1x:=f8 (W:=W) φ hf1;have h2x:=f8 (W:=W) ψ hf2
   let zv:W:=cI (H n) 0
   have ozv:E zv O:=by change E (cI _ 0) _;rw [dp];exact om _
   have ezv:dj zv:=cY (om n) 0
   have zne : ∀ r:Fin n,zv≠H (2 * (2+r.1)):=
    fun r e=>by change cI _ 0=_ at e;rw [dp] at e;have:=aK e;omega
   have zn0:zv≠H 0:=
    fun e=>by change cI _ 0=_ at e;rw [dp] at e;have:=aK e;omega
   have spFin0:aE (ay:W) [zv] (gV (H n)):=
    have po : ∀ m,E (cI (H n:W) m) O:=fun m=>by rw [dp];exact om _
    let pe:=fun m=>cY (om n) m
    ct (pe 1) (cT
     (eD (ct (pe 2) (cT (cJ (po 2) (po 1) (by simp) (by simp))
      (ct (pe 3) (cT (cJ (po 3) (po 2) (by simp) (by simp))
       (cJ (po 3) ozv (by simp) (by simp [zv]))))))
      (gk (pe 2) (cJ (po 2) (po 1) (by simp) (by simp))))
     (gk (pe 2) (eD (cJ (po 2) (po 1) (by simp) (by simp))
      (ct (pe 3) (cT (cJ (po 3) (po 1) (by simp) (by simp))
       (cT (ct (ak 0) (cT (cJ (om 0) (po 3) (by simp) (by simp))
        (cJ (om 0) (po 2) (by simp) (by simp))))
        (lL (po 3) (po 2) (by simp) (by simp))))))))
   have spFinN:aE (H n) [zv] (gV (H n)):=
    ⟨spFin0.1,spFin0.2.1,fun u hu=>(spFin0.2.2 u hu).imp_right
     fun ⟨_,h,_⟩=>(aJ _ h).elim⟩
   have subFin : ∀ (cwv:Fin n→W),(∀ r,ba (cwv r))→
    aI 2 cwv (gV (H n))=gV (H n):=fun cwv hcw=>by
    have aux : ∀ (b:ℕ) {k:ℕ} (cs:Fin k→W),(∀ r,ba (cs r))→
     (∀ r:Fin k,zv≠H (2 * (b+r.1)))→
     aI b cs (gV (H n))=gV (H n):=by
     intro b k;induction k generalizing b with
     | zero=>exact fun _ _ _=>rfl
     | succ _ ih=>
      intro cs hcs hnf
      rw [aI,dx (od (hcs 0)) spFin0.1 fun hf=>
       (spFin0.2.2 _ hf).elim (fun m=>hnf 0 (by simpa using (List.mem_singleton.1 m).symm))
        fun ⟨_,h,_⟩=>aJ _ h]
      exact ih (b+1) (tail cs) (fun r=>hcs r.succ) fun l=>by
       simpa [show b+1+l.1=b+(l.1+1) from by omega]
        using hnf l.succ
    exact aux 2 cwv hcw zne
   have spT1:aE (H n) [] (iQ eφ):=
    ct (ak 0) (gk (ak 1) (eN (om n) h1x (by simp) (by simp)))
   have spT2:aE (H n) [] (iQ eψ):=
    ct (ak 0) (gk (ak 1) (eN (om n) h2x (by simp) (by simp)))
   let covB:W:=bJ (H 0)
    (bz (fZ (bJ (H 2) (j9 eφ eψ))) (bn (H 0) zv))
   have spCovB:aE (H n) [zv] covB:=
    ct (ak 0) (cT (jq (ct (ak 1)
     (kp (eN (om n) h1x (by simp) (by simp))
      (eN (om n) h2x (by simp) (by simp)))))
     (cJ (om 0) ozv (by simp) (by simp)))
   have spEx:aE (H n) [] (ka zv (e7 (gV (H n)) covB)):=
    gk ezv (eD spFinN spCovB)
   let eqB:W:=bJ (H 0) (ka (H 2)
    (e7 (dd (H n) (H c1) (dN (H n) (H 0)) (H 2))
     (dd (H n) (H c2) (dN (H n) (H 0)) (H 2))))
   have spEq:aE (H n) [] eqB:=
    ct (ak 0) (gk (ak 1) (eD
     (eT (om n) (om c1) (om 0) (om 2) (by simp) (by simp))
     (eT (om n) (om c2) (om 0) (om 2) (by simp) (by simp))))
   have spAnt:=eD (eD spT1 spT2) (jq spEx)
   have hax:=pI (W:=W) φ ψ hf1 hf2
   unfold nD at hax;rw [ec1,ec2] at hax
   have hax':=(iB n (cT spAnt (jq spEq))).1 hax
   clear hax;rename' hax'=>hax
   rw [differentiabilityAx,mG];intro cw
   let cwv:Fin n→W:=fun r=>(cw r).1
   have hcw : ∀ r,ba (cwv r):=fun r=>(cw r).2
   have hw:=hax cwv hcw
   rw [c6 2 hcw spAnt.1 (aV spEq.1),
    eC 2 hcw (bL spT1.1 spT2.1) (aV spEx.1),
    eC 2 hcw spT1.1 spT2.1,e5 2 hcw spEx.1,
    e5 2 hcw spEq.1,
    dh (on (on (ds spT1 hcw) (ds spT2 hcw))
     (j5 (ds spEx hcw))) (j5 (ds spEq hcw)),
    gE (on (ds spT1 hcw) (ds spT2 hcw))
     (j5 (ds spEx hcw)),
    gE (ds spT1 hcw) (ds spT2 hcw),
    h7 (ds spEx hcw),h7 (ds spEq hcw)] at hw
   simp only [realize_imp,realize_inf,
    realize_not]
   rw [kL enum W φ hf1 cw,kL enum W ψ hf2 cw]
   simp only [realize_ex,realize_inf,
    realize_all,realize_imp,realize_not,
    realize_iff,realize_bdEqual,o6,lw]
   rintro ⟨⟨ht1,ht2⟩,hncov⟩ hall_eq
   refine hw ⟨⟨ht1,ht2⟩,fun hex=>hncov ?_⟩ ?_
   · rw [eo 2 hcw ozv (bL spFin0.1 spCovB.1) zne,
      iG ezv (fJ (eD spFinN spCovB) hcw)] at hex
     obtain ⟨z,hz,hsz⟩:=hex
     let cz:di W:=⟨z,hz⟩
     rw [eC 2 hcw spFin0.1 spCovB.1,subFin cwv hcw,
      dr (od hz) spFin0.1 (bp 2 hcw spCovB.1)] at hsz
     have evF:a6 (az zv z (gV (H n))):=by
      have h':=gl hz (fJ spFinN hcw);rwa [subFin cwv hcw] at h'
     obtain ⟨hfin,hcov⟩:=(gE evF (gl hz (fJ spCovB hcw))).1 hsz
     refine ⟨cz,(nZ enum W n cw cz).2 hfin,fun cx hdis => ?_⟩
     have spIff:aE (H n) [H 0] (bJ (H 2) (j9 eφ eψ)):=
      ct (ak 1) (kp (eN (om n) h1x (by simp) (by simp))
       (eN (om n) h2x (by simp) (by simp)))
     have nfIff : ¬ aW zv (aI 2 cwv (bJ (H 2) (j9 eφ eψ))):=fun hf=>
      ((fJ spIff hcw).2.1 zv hf).elim zn0 (jd ezv)
     rw [ch 2 hcw (om 0) (ar (aV (aB (om 2) (fc (aU _) (aU _)))) (ai (om 0) ozv)) ne0,
      a3 (od hz) (om 0) (bp 2 hcw (ar (aV (aB (om 2) (fc (aU _) (aU _)))) (ai (om 0) ozv)))
        zn0.symm] at hcov
     have spCB2:aE (H n) [zv,H 0]
      (bz (fZ (bJ (H 2) (j9 eφ eψ))) (bn (H 0) zv)):=
      cT (jq (ct (ak 1) (kp (eN (om n) h1x (by simp) (by simp))
       (eN (om n) h2x (by simp) (by simp)))))
       (cJ (om 0) ozv (by simp) (by simp))
     have hx:=(dq (ak 0) (dZ hz spCB2 hcw)).1 hcov cx.1 cx.2
     rw [c6 2 hcw (aV (aB (om 2) (fc (aU _) (aU _)))) (ai (om 0) ozv),e5 2 hcw spIff.1,
      gm 2 hcw (om 0) ozv,c5 2 ne0,c5 2 zne,
      a9 (od hz) (aV (bp 2 hcw spIff.1)) (ai (om 0) ozv),ga (od hz) (bp 2 hcw spIff.1),
      dx (od hz) (bp 2 hcw spIff.1) nfIff,
      aM (od hz) (om 0) ozv,aX,if_neg zn0.symm,aA,
      a9 (od cx.2) (aV (bp 2 hcw spIff.1)) (ai (om 0) (od hz)),ga (od cx.2) (bp 2 hcw spIff.1),
      aM (od cx.2) (om 0) (od hz),aA,
      a5 (ak 0) hz] at hx
     have evAll:=gl cx.2 (fJ spIff hcw)
     have hmx:=(dh (j5 evAll) (gL cx.2 hz)).1 hx
      ((h7 evAll).2 fun hall=>hdis fun cy=>by
       rw [ch 2 hcw (om 2) (fc (aU _) (aU _)) ne2,
        a3 (od cx.2) (om 2)
         (bp 2 hcw (fc (aU _) (aU _))) ne20] at hall
       have sp2:aE (H n) [H 0,H 2] (j9 eφ eψ):=
        kp (eN (om n) h1x (by simp) (by simp))
         (eN (om n) h2x (by simp) (by simp))
       have hy:=(dq (ak 1) (dZ cx.2 sp2 hcw)).1 hall cy.1 cy.2
       have sf1:=bp 2 hcw (aU (bC φ))
       have sf2:=bp 2 hcw (aU (bC ψ))
       rw [lv 2 hcw (aU _) (aU _),
        ig (od cx.2) sf1 sf2,
        ig (od cy.2) (a8 (od cx.2) sf1) (a8 (od cx.2) sf2)] at hy
       have hiff:=(nH
        (gl cy.2 (dZ cx.2 (eN (om n) h1x (by simp) (by simp)) hcw))
        (gl cy.2 (dZ cx.2 (eN (om n) h2x (by simp) (by simp)) hcw))).1 hy
       let cs3:Fin (n+3)→di W:=snoc (snoc (snoc cw cz) cx) cy
       have hsn:snoc (snoc (snoc (fun r=>fz enum W (cw r)) (fz enum W cz))
        (fz enum W cx)) (fz enum W cy)=fun r=>fz enum W (cs3 r):=by
        ext k;exact lastCases (by simp [cs3,snoc]) (fun k1=>
         lastCases (by simp [cs3,snoc]) (fun k2=>
          lastCases (by simp [cs3,snoc]) (fun r=>by
           simp [cs3,snoc,show r.1 < n+2 from by omega,
            show r.1 < n+1 from by omega,r.2]) k2) k1) k
       have ex:(cs3 ⟨n+1,by omega⟩).1=cx.1:=by
        simp [cs3,snoc,show n+1 < n+2 from by omega]
       have ey:(cs3 ⟨n+2,by omega⟩).1=cy.1:=by simp [cs3,snoc]
       have ew:(fun r:Fin n=>(cs3 ⟨r.1,by omega⟩).1)=cwv:=by
        ext r;simp [cs3,snoc,show r.1 < n+2 from by omega,
         show r.1 < n+1 from by omega,r.2,cwv]
       rw [hsn,gW,gW,ex,ey,ew];exact hiff)
     let cs2:Fin (n+2)→di W:=snoc (snoc cw cz) cx
     have hsn2:snoc (snoc (fun r=>fz enum W (cw r)) (fz enum W cz)) (fz enum W cx)=
      fun r=>fz enum W (cs2 r):=by
      ext k;exact lastCases (by simp [cs2,snoc]) (fun k1=>
       lastCases (by simp [cs2,snoc]) (fun r=>by
        simp [cs2,snoc,show r.1 < n+1 from by omega,r.2]) k1) k
     have ex2:(cs2 ⟨n+1,by omega⟩).1=cx.1:=by simp [cs2,snoc]
     have ez2:(cs2 ⟨n,by omega⟩).1=z:=by
      simp [cs2,snoc,show n < n+1 from by omega,cz]
     rw [hsn2,kI (enum:=enum) (W:=W),ex2,ez2];exact hmx
   · have spE1:aE (H n) [H 0] (ka (H 2)
      (e7 (dd (H n) (H c1) (dN (H n) (H 0)) (H 2))
       (dd (H n) (H c2) (dN (H n) (H 0)) (H 2)))):=
      gk (ak 1) (eD
       (eT (om n) (om c1) (om 0) (om 2) (by simp) (by simp))
       (eT (om n) (om c2) (om 0) (om 2) (by simp) (by simp)))
     have spE2:aE (H n) [H 0,H 2]
      (e7 (dd (H n) (H c1) (dN (H n) (H 0)) (H 2))
       (dd (H n) (H c2) (dN (H n) (H 0)) (H 2))):=
      eD (eT (om n) (om c1) (om 0) (om 2) (by simp) (by simp))
       (eT (om n) (om c2) (om 0) (om 2) (by simp) (by simp))
     rw [ch 2 hcw (om 0) spE1.1 ne0,
      dq (ak 0) (fJ spE1 hcw)]
     intro x hx
     let cx:di W:=⟨x,hx⟩
     let cs1:Fin (n+1)→di W:=snoc cw cx
     have hsn:snoc (fun r=>fz enum W (cw r)) (fz enum W cx)=
      fun r=>fz enum W (cs1 r):=by
      ext k;exact lastCases (by simp [cs1,snoc]) (fun r=>by simp [cs1,snoc]) k
     have heq:=hall_eq cx;rw [hsn] at heq
     obtain ⟨cy,hcy⟩:=Quotient.exists_rep
      ((fAppT n i ⟨n,Nat.lt_succ_self n⟩ (Nat.le_add_right n 1)).realize
       (Sum.elim (default:Empty→_) (fun r=>fz enum W (cs1 r))))
     have hf_i:=(kH enum W n i ⟨n,Nat.lt_succ_self n⟩
      (Nat.le_add_right n 1) cs1 cy).1 hcy.symm
     have hf_j:=(kH enum W n j ⟨n,Nat.lt_succ_self n⟩
      (Nat.le_add_right n 1) cs1 cy).1 (heq.symm.trans hcy.symm)
     have ec:(Fin.cons (cs1 ⟨n,Nat.lt_succ_self n⟩).1
      (fun r:Fin n=>(cs1 ⟨r.1,by omega⟩).1):Fin (n+1)→W)=Fin.cons x cwv:=by
      ext k;exact Fin.cases (by simp [cs1,snoc,cx])
       (fun r=>by simp [cs1,snoc,cwv]) k
     rw [ec] at hf_i hf_j
     rw [eo 2 hcw (om 2) spE2.1 ne2,
      ek (od hx) (om 2) (bp 2 hcw spE2.1) ne20,
      iG (ak 1) (dZ hx spE2 hcw)]
     refine ⟨cy.1,cy.2,?_⟩
     rw [eC 2 hcw (bB (om n) (om c1) (eM (om n) (om 0)) (om 2)) (bB (om n) (om c2) (eM (om n) (om
       0)) (om 2)),
      eP n (om c1) hcw (om 0) (om 2) ne0 ne2,
      eP n (om c2) hcw (om 0) (om 2) ne0 ne2,
      dr (od hx) (bB (om n) (om c1) (b9 fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2)) (bB
        (om n) (om c2) (b9 fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2)),
      dD n (om c1) hcw (ak 0) hx (om 0) (om 2),
      dD n (om c2) hcw (ak 0) hx (om 0) (om 2),
      aA,aX,if_neg ne20,dr (od cy.2) (bB (om n) (om c1) (b9 fun r=>Fin.cases (od cx.2) (fun k=>od
        (hcw k)) r) (om 2)) (bB (om n) (om c2) (b9 fun r=>Fin.cases (od cx.2) (fun k=>od (hcw k))
        r) (om 2)),
      dD n (om c1) hcw (ak 1) cy.2 (od hx) (om 2),
      dD n (om c2) hcw (ak 1) cy.2 (od hx) (om 2),
      a5 (ak 1) hx,aA]
     exact (gE
      (i8 n (om c1) (fun r=>Fin.cases hx (fun k=>hcw k) r) cy.2)
      (i8 n (om c2) (fun r=>Fin.cases hx (fun k=>hcw k) r) cy.2)).2 ⟨hf_i,hf_j⟩
 · let c:=eX (enum n i)
   let av:W:=cI (H n) 0;let bv:W:=cI (H n) 1
   have oav:E av O:=by change E (cI _ 0) _;rw [dp];exact om _
   have obv:E bv O:=by change E (cI _ 1) _;rw [dp];exact om _
   have eav:dj av:=cY (om n) 0
   have ebv:dj bv:=cY (om n) 1
   have ane : ∀ r:Fin n,av≠H (2 * (2+r.1)):=
    fun r e=>by change cI _ 0=_ at e;rw [dp] at e;have:=aK e;omega
   have bne : ∀ r:Fin n,bv≠H (2 * (2+r.1)):=
    fun r e=>by change cI _ 1=_ at e;rw [dp] at e;have:=aK e;omega
   have an0:av≠H 0:=
    fun e=>by change cI _ 0=_ at e;rw [dp] at e;have:=aK e;omega
   have an2:av≠H 2:=
    fun e=>by change cI _ 0=_ at e;rw [dp] at e;have:=aK e;omega
   have bn0:bv≠H 0:=
    fun e=>by change cI _ 1=_ at e;rw [dp] at e;have:=aK e;omega
   have bn2:bv≠H 2:=
    fun e=>by change cI _ 1=_ at e;rw [dp] at e;have:=aK e;omega
   have bna:bv≠av:=iw (om n) (by omega)
   let fa:W:=dd (H n) (H c) (dN (H n) (H 0)) (H 2)
   have spB:aE (H n) []
    (bJ av (ka bv (bJ (H 2) (j9 (bn (H 2) bv)
     (ka (H 0) (e7 (bn (H 0) av) fa)))))):=
    ct eav (gk ebv (ct (ak 1) (kp
     (cJ (om 2) obv (by simp) (by simp))
     (gk (ak 0) (eD (cJ (om 0) oav (by simp) (by simp))
      (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp)))))))
   have spA:aE (H n) [av]
    (ka bv (bJ (H 2) (j9 (bn (H 2) bv)
     (ka (H 0) (e7 (bn (H 0) av) fa))))):=
    gk ebv (ct (ak 1) (kp (cJ (om 2) obv (by simp) (by simp))
     (gk (ak 0) (eD (cJ (om 0) oav (by simp) (by simp))
      (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp))))))
   have spAB:aE (H n) [av,bv]
    (bJ (H 2) (j9 (bn (H 2) bv)
     (ka (H 0) (e7 (bn (H 0) av) fa)))):=
    ct (ak 1) (kp (cJ (om 2) obv (by simp) (by simp))
     (gk (ak 0) (eD (cJ (om 0) oav (by simp) (by simp))
      (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp)))))
   have hax:=(iB n spB).1 (pJ (W:=W) n c)
   rw [functionalityAx,mG];intro cw
   let cwv:Fin n→W:=fun r=>(cw r).1
   have hcw : ∀ r,ba (cwv r):=fun r=>(cw r).2
   simp only [realize_all,realize_ex,realize_iff,
    realize_inf,realize_bdEqual,lw,o6]
   intro ca
   have hw:=hax cwv hcw
   rw [ch 2 hcw oav spA.1 ane] at hw
   have ha:=(dq eav (fJ spA hcw)).1 hw ca.1 ca.2
   rw [eo 2 hcw obv spAB.1 bne,ek (od ca.2) obv (bp 2 hcw spAB.1) bna] at ha
   obtain ⟨b,hb,hsb⟩:=(iG ebv (dZ ca.2 spAB hcw)).1 ha
   let cb:di W:=⟨b,hb⟩
   refine ⟨cb,fun cy => ?_⟩
   rw [ch 2 hcw (om 2) (fc (ai (om 2) obv) (dk (om 0) (bL (ai (om 0) oav) (bB (om n) (om c) (eM
     (om n) (om 0)) (om 2))))) ne2,lv 2 hcw (ai (om 2) obv) (dk (om 0) (bL (ai (om 0) oav) (bB (om
     n) (om c) (eM (om n) (om 0)) (om 2)))),
    gm 2 hcw (om 2) obv,c5 2 ne2,c5 2 bne,
    eo 2 hcw (om 0) (bL (ai (om 0) oav) (bB (om n) (om c) (eM (om n) (om 0)) (om 2))) ne0,eC 2 hcw
      (ai (om 0) oav) (bB (om n) (om c) (eM (om n) (om 0)) (om 2)),
    gm 2 hcw (om 0) oav,c5 2 ne0,c5 2 ane,
    eP n (om c) hcw (om 0) (om 2) ne0 ne2,
    a3 (od ca.2) (om 2) (fc (ai (om 2) obv) (dk (om 0) (bL (ai (om 0) oav) (bB (om n) (om c) (b9
      fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2))))) an2.symm,ig (od ca.2) (ai (om 2)
      obv) (dk (om 0) (bL (ai (om 0) oav) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0) (fun k=>od
      (hcw k)) r) (om 2)))),
    aM (od ca.2) (om 2) obv,aX,if_neg an2.symm,aX,if_neg bna,
    ek (od ca.2) (om 0) (bL (ai (om 0) oav) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0) (fun
      k=>od (hcw k)) r) (om 2))) an0.symm,dr (od ca.2) (ai (om 0) oav) (bB (om n) (om c) (b9 fun
      r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2)),
    aM (od ca.2) (om 0) oav,aX,if_neg an0.symm,aA,
    dD n (om c) hcw eav ca.2 (om 0) (om 2),
    aX,if_neg an0.symm,aX,if_neg an2.symm,
    a3 (od hb) (om 2) (fc (ai (om 2) obv) (dk (om 0) (bL (ai (om 0) (od ca.2)) (bB (om n) (om c)
      (b9 fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2))))) bn2.symm,ig (od hb) (ai (om 2)
      obv) (dk (om 0) (bL (ai (om 0) (od ca.2)) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0) (fun
      k=>od (hcw k)) r) (om 2)))),
    aM (od hb) (om 2) obv,aX,if_neg bn2.symm,aA,
    ek (od hb) (om 0) (bL (ai (om 0) (od ca.2)) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0) (fun
      k=>od (hcw k)) r) (om 2))) bn0.symm,dr (od hb) (ai (om 0) (od ca.2)) (bB (om n) (om c) (b9
      fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2)),
    aM (od hb) (om 0) (od ca.2),aX,if_neg bn0.symm,a5 ebv ca.2,
    dD n (om c) hcw ebv hb (om 0) (om 2),
    aX,if_neg bn0.symm,aX,if_neg bn2.symm] at hsb
   have hg0:bs (bY (n+1) (Fin.cons (H 0) cwv)) (am (H n)) O:=
    b9 fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r
   have sp0:aE (H n) [av,H 2]
    (ka (H 0) (e7 (bn (H 0) av) fa)):=
    gk (ak 0) (eD (cJ (om 0) oav (by simp) (by simp))
     (eT (om n) (om c) (om 0) (om 2) (by simp) (by simp)))
   have e2r:cn (H 2) (ka (H 0) (e7 (bn (H 0) ca.1)
    (dd (H n) (H c) (bY (n+1) (Fin.cons (H 0) cwv)) (H 2)))):=by
    have h':=dZ ca.2 sp0 hcw
    have hff0:=bB (om n) (om c) (eM (om n) (om 0)) (om 2)
    have hff1:=bB (om n) (om c) hg0 (om 2)
    have n0a:(H 0:W)≠av:=an0.symm
    have s0a:aX av ca.1 (H 0)=H 0:=if_neg n0a
    have nf_ff1 : ¬ aW av
     (dd (H n) (H c) (bY (n+1) (Fin.cons (H 0) cwv)) (H 2)):=by
     intro hf;rcases (df (om n) (om c) hg0 (om 2)).1 hf with e | ⟨r,hr,e⟩
     · exact an2 e
     · have hr':E r (H (n+1)):=hr
       obtain ⟨k,hk,rfl⟩:=bl.1 hr'
       rw [fe (Fin.cons (H 0) cwv) ⟨k,hk⟩] at e
       cases k with
       | zero=>exact an0 e
       | succ k'=>exact jd eav (e ▸ hcw ⟨k',Nat.lt_of_succ_lt_succ hk⟩)
    rwa [eo 2 hcw (om 0) (bL (ai (om 0) oav) hff0) ne0,
     eC 2 hcw (ai (om 0) oav) hff0,
     gm 2 hcw (om 0) oav,c5 2 ne0,c5 2 ane,
     eP n (om c) hcw (om 0) (om 2) ne0 ne2,
     ek (od ca.2) (om 0) (bL (ai (om 0) oav) hff1) n0a,
     dr (od ca.2) (ai (om 0) oav) hff1,
     aM (od ca.2) (om 0) oav,s0a,aA,
     dx (od ca.2) hff1 nf_ff1] at h'
   have hy:=(dq (ak 1)
    (pQ (g7 (Or.inl rfl) (Or.inr hb) (om 2)) e2r)).1 hsb cy.1 cy.2
   have e0:cn (H 0) (e7 (bn (H 0) ca.1)
    (dd (H n) (H c) (bY (n+1) (Fin.cons (H 0) cwv)) cy.1)):=
    nr (g7 (Or.inl rfl) (Or.inr ca.2) (om 0))
     (mE (om 0) (om n) (om c) hg0 (fun r hr=>by
      change E r (H (n+1)) at hr;obtain ⟨k,hk,rfl⟩:=bl.1 hr
      rw [fe _ ⟨k,hk⟩]
      exact Fin.cases (Or.inl rfl) (fun l=>Or.inr (hcw l)) (⟨k,hk⟩:Fin (n+1)))
      (Or.inr cy.2))
   rw [ig (od cy.2) (ai (om 2) (od hb)) (dk (om 0) (bL (ai (om 0) (od ca.2)) (bB (om n) (om c) (b9
     fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2)))),
    aM (od cy.2) (om 2) (od hb),aA,a5 (ak 1) hb,
    ek (od cy.2) (om 0) (bL (ai (om 0) (od ca.2)) (bB (om n) (om c) (b9 fun r=>Fin.cases (om 0)
      (fun k=>od (hcw k)) r) (om 2))) ne20.symm,dr (od cy.2) (ai (om 0) (od ca.2)) (bB (om n) (om
      c) (b9 fun r=>Fin.cases (om 0) (fun k=>od (hcw k)) r) (om 2)),
    aM (od cy.2) (om 0) (od ca.2),aX,if_neg ne20.symm,
    a5 (ak 1) ca.2,
    dD n (om c) hcw (ak 1) cy.2 (om 0) (om 2),
    aX,if_neg ne20.symm,aA,
    nH (gL cy.2 hb) (pm (ak 0) e0),
    iG (ak 0) e0] at hy
   let cs3:Fin (n+3)→di W:=snoc (snoc (snoc cw ca) cb) cy
   have hsn3:snoc (snoc (snoc (fun r=>fz enum W (cw r))
    (fz enum W ca)) (fz enum W cb)) (fz enum W cy)=fun r=>fz enum W (cs3 r):=by
    ext k;exact lastCases (by simp [cs3,snoc]) (fun k1=>
     lastCases (by simp [cs3,snoc]) (fun k2=>
      lastCases (by simp [cs3,snoc]) (fun r=>by
       simp [cs3,snoc,r.2,show r.1 < n+1 from by omega,
        show r.1 < n+2 from by omega]) k2) k1) k
   have lhs_iff:(memF (L:=zdfLang) SetRel.mem (bvar ⟨n+2,by omega⟩) (bvar ⟨n+1,by omega⟩)).Realize
    (default:Empty→_) (fun r=>fz enum W (cs3 r))↔E (bn cy.1 b) aj:=by
    rw [kI]
    have e_y:(cs3 ⟨n+2,by omega⟩).1=cy.1:=by simp [cs3,snoc]
    have e_b:(cs3 ⟨n+1,by omega⟩).1=b:=by
     simp [cs3,snoc,show n+1 < n+2 from by omega,cb]
    rw [e_y,e_b]
   have one : ∀ (cx:di W),
    ((memF (L:=zdfLang) SetRel.mem (bvar ⟨n+3,by omega⟩) (bvar ⟨n,by omega⟩)).Realize
     (default:Empty→_) (snoc (fun r=>fz enum W (cs3 r)) (fz enum W cx))∧
    (bvar ⟨n+2,by omega⟩:zdfLang.Term _).realize (Sum.elim (default:Empty→_)
     (snoc (fun r=>fz enum W (cs3 r)) (fz enum W cx)))=
    (fAppT n i ⟨n+3,by omega⟩ (Nat.le_add_right n 4)).realize (Sum.elim default
     (snoc (fun r=>fz enum W (cs3 r)) (fz enum W cx))))↔
    E (az (H 0) cx.1 (e7 (bn (H 0) ca.1)
     (dd (H n) (H c) (bY (n+1) (Fin.cons (H 0) cwv)) cy.1)))
     aj:=fun cx=>by
    rw [dr (od cx.2) (ai (om 0) (od ca.2))
     (bB (om n) (om c) hg0 (od cy.2)),
     aM (od cx.2) (om 0) (od ca.2),aA,a5 (ak 0) ca.2,
     dD n (om c) hcw (ak 0) cx.2 (om 0) (od cy.2),
     aA,a5 (ak 0) cy.2,
     gE (gL cx.2 ca.2)
      (i8 n (om c) (fun r=>Fin.cases cx.2 (fun k=>hcw k) r) cy.2)]
    let cs4:Fin (n+4)→di W:=snoc cs3 cx
    have hsn4:snoc (fun r=>fz enum W (cs3 r)) (fz enum W cx)=
     fun r=>fz enum W (cs4 r):=by
     ext k;exact lastCases (by simp [cs4,snoc]) (fun r=>by simp [cs4,snoc]) k
    have ec:(Fin.cons (cs4 ⟨n+3,by omega⟩).1
     (fun r:Fin n=>(cs4 ⟨r.1,by omega⟩).1):Fin (n+1)→W)=Fin.cons cx.1 cwv:=by
     ext k;exact Fin.cases (by simp [cs4,snoc]) (fun r=>by
      simp [cs4,cs3,snoc,show r.1 < n+3 from by omega,
       show r.1 < n+2 from by omega,cwv]) k
    rw [hsn4];refine and_congr ?_ ?_
    · rw [kI enum W ⟨n+3,by omega⟩ ⟨n,by omega⟩ cs4]
      have ex4:(cs4 ⟨n+3,by omega⟩).1=cx.1:=by simp [cs4,snoc]
      have ea4:(cs4 ⟨n,by omega⟩).1=ca.1:=by
       simp [cs4,cs3,snoc,show n < n+3 from by omega,show n < n+2 from by omega,
        show n < n+1 from by omega]
      rw [ex4,ea4]
    · have ey4:(bvar ⟨n+2,by omega⟩:zdfLang.Term _).realize
       (Sum.elim (default:Empty→_) (fun r=>fz enum W (cs4 r)))=fz enum W cy:=by
       simp [bvar,cs4,cs3,snoc,show n+2 < n+3 from by omega]
      rw [ey4,eq_comm,kH,ec]
   simp only [hsn3]
   exact lhs_iff.trans (hy.trans ⟨fun ⟨x,hx,h⟩=>⟨⟨x,hx⟩,(one ⟨x,hx⟩).2 h⟩,
    fun ⟨cx,h⟩=>⟨cx.1,cx.2,(one cx).1 h⟩⟩)
end QT
end
end P
theorem OMA.solution : type_of% @OMA.S_mo_509868.main := by
 intro enum henum
 refine ⟨P.ja enum,fun ψ hψ M v xs => ?_,fun σ hσ M v xs => ?_⟩
 · have h:FirstOrder.Language.BoundedFormula.Realize (M:=M) ψ default default:=
    (P.b6 enum M).models_conditions ψ hψ
   exact Eq.mp (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize (M:=M) ψ)
    (funext fun x=>Empty.elim x) (funext fun x=>Fin.elim0 x)) h
 · have h:FirstOrder.Language.BoundedFormula.Realize (M:=M)
    ((P.ja enum).translateFormula σ) default default:=
    ((P.b6 enum M).models_translateSentence σ).2
     (P.os enum M henum σ hσ)
   exact Eq.mp (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize (M:=M)
    ((P.ja enum).translateFormula σ))
    (funext fun x=>Empty.elim x) (funext fun x=>Fin.elim0 x)) h
