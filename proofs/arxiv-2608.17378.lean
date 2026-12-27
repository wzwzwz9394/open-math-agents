import OMAStatements.S_arxiv_2608_17378
/-
引理来源：Ali Uyar (aliuyar1234)，Apache-2.0
https://github.com/lefttosolve2/open-math-agents/pull/184801 (e1101a1)
沿用其局部化、除子递推、有理参数化及余维引理，移除原来的支撑归纳与主定理。
下文 SuffixRank 通过约化后缀的长度界和逐层取等给出单边判据，再由交换律收尾。
原猜想见 arXiv:2608.17378，已知证明见 arXiv:2611.33966，Corollary B.1.6。
-/
namespace OMA.S_arxiv_2608_17378
variable {n:ℕ}
def a6 (i:Fin (n - 1)):Perm n :=
 Equiv.swap (adjacentPositions i).1 (adjacentPositions i).2
@[simp] theorem pE:wordProduct (n:=n) []=1:=rfl
@[simp] theorem fV (i:Fin (n - 1)) (l:List (Fin (n - 1))) :
   wordProduct (i :: l)=a6 i*wordProduct l:=rfl
@[simp] theorem s7 (l m:List (Fin (n - 1))) :
   wordProduct (l ++ m)=wordProduct l*wordProduct m:=by simp [wordProduct]
def d3 (w:Perm n):Finset (Fin n × Fin n) :=
 Finset.univ.filter fun x=>x.1< x.2∧w x.2< w x.1
@[simp] theorem ci (w:Perm n) (x:Fin n × Fin n) :
   x∈d3 w↔ x.1< x.2∧w x.2< w x.1:=by simp [d3]
lemma bD (w:Perm n):inversionLength w=(d3 w).card:=rfl
@[simp] theorem dK:inversionLength (1:Perm n)=0:=by simp [inversionLength];grind
lemma cC (w:Perm n):inversionLength w≤ n*(n - 1) / 2:=by
 calc
   _≤(Finset.univ.filter fun x:Fin n × Fin n=>x.1< x.2).card:=by
     apply Finset.card_le_card;intro x hx
     simpa using ((ci _ _).mp hx).1
   _=_:=by rw [Fintype.card_product_filter_lt,Fintype.card_fin,Nat.choose_two_right]
@[simp] theorem c5 (w:Perm n):inversionLength w⁻¹=inversionLength w:=by
 rw [bD,bD]
 apply Finset.card_bij' (fun x _=>(w⁻¹ x.2,w⁻¹ x.1)) (fun x _=>(w x.2,w x.1))
 all_goals simp [and_comm]
lemma qk (i:Fin (n - 1)) (x y:Fin n) (_hxy:x≠y):a6 i x< a6 i y↔(x< y∧(x,y)≠adjacentPositions i)∨(y,x)=adjacentPositions i:=by
 simp only [a6,adjacentPositions,Equiv.swap_apply_def,Prod.mk.injEq]
 split_ifs <;> simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff,Fin.lt_def] at * <;> omega
lemma fP (w:Perm n) (i:Fin (n - 1)) (h:w⁻¹ (adjacentPositions i).1< w⁻¹ (adjacentPositions i).2):d3 (a6 i*w)=insert (w⁻¹ (adjacentPositions i).1,w⁻¹ (adjacentPositions i).2) (d3 w):=by
 let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2
 have hab:a< b:=by simp [a,b,adjacentPositions,Fin.lt_def]
 ext ⟨x,y⟩;simp only [ci,Finset.mem_insert,Prod.mk.injEq,Equiv.Perm.mul_apply]
 by_cases hxy:x=y
 · subst y
   simp_all
   grind
 · rw [qk _ _ _ (w.injective.ne (Ne.symm hxy))];change (x< y∧((w y< w x∧(w y,w x)≠(a,b))∨(w x,w y)=(a,b)))↔ _
   simp only [Prod.mk.injEq,← Equiv.eq_symm_apply,Equiv.Perm.inv_def] at *
   grind
lemma cc (w:Perm n) (i:Fin (n - 1)) (h:w⁻¹ (adjacentPositions i).1< w⁻¹ (adjacentPositions i).2):inversionLength (a6 i*w)=inversionLength w+1:=by
 let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2
 have hab:a< b:=by simp [a,b,adjacentPositions,Fin.lt_def]
 have hins:(w⁻¹ a,w⁻¹ b)∉d3 w:=by simp [not_lt_of_ge hab.le]
 rw [bD,fP _ _ h,Finset.card_insert_of_notMem hins,bD]
@[simp] theorem kv (i:Fin (n - 1)):(a6 i)⁻¹=a6 i :=
 Equiv.swap_inv _ _
@[simp] theorem fX (i:Fin (n - 1)):a6 i*a6 i=1 :=
 Equiv.swap_mul_self _ _
lemma b6 (w:Perm n) (i:Fin (n - 1)) (h:w⁻¹ (adjacentPositions i).2< w⁻¹ (adjacentPositions i).1):inversionLength (a6 i*w)+1=inversionLength w:=by
 have hh:=cc (a6 i*w) i
 simp only [mul_inv_rev,kv,Equiv.Perm.mul_apply,← mul_assoc,fX,
   one_mul] at hh
 exact (hh (by simpa [a6] using h)).symm
lemma aY (w:Perm n) (i:Fin (n - 1)) (h:w (adjacentPositions i).1< w (adjacentPositions i).2):inversionLength (w*a6 i)=inversionLength w+1:=by
 rw [← c5 (w*_),mul_inv_rev,kv,← c5 w]
 exact cc w⁻¹ i (by simpa using h)
lemma aU (w:Perm n) (i:Fin (n - 1)) (h:w (adjacentPositions i).2< w (adjacentPositions i).1):inversionLength (w*a6 i)+1=inversionLength w:=by
 rw [← c5 (w*_),mul_inv_rev,kv,← c5 w]
 exact b6 w⁻¹ i (by simpa using h)
lemma cY (w:Perm n) (i:Fin (n - 1)):inversionLength (a6 i*w)≤ inversionLength w+1:=by
 have hne:(adjacentPositions i).1≠(adjacentPositions i).2:=by
   simp [adjacentPositions,Fin.ext_iff]
 rcases lt_or_gt_of_ne (w⁻¹.injective.ne hne) with h|h
 · exact (cc _ _ h).le
 · have:=b6 _ _ h;omega
lemma jf (w:Perm n) (hne:w≠1):∃ i:Fin (n - 1),w⁻¹ (adjacentPositions i).2< w⁻¹ (adjacentPositions i).1:=by
 cases n with
|zero=>exact (hne (Subsingleton.elim _ _)).elim
|succ k =>
   by_contra! h
   have hm:StrictMono (w⁻¹:Perm (k+1)):=Fin.strictMono_iff_lt_succ.mpr fun i=>by
     exact lt_of_le_of_ne (h i) (w⁻¹.injective.ne (by simp [Fin.ext_iff]))
   apply hne;apply inv_injective;apply Equiv.ext;exact congrFun hm.eq_id
lemma aC (w:Perm n):∃ l,IsReducedWordFor l w:=by
 by_cases hw:w=1
 · subst w;exact ⟨[],rfl,dK.symm⟩
 obtain ⟨i,hi⟩:=jf w hw;have hlen:=b6 w i hi;obtain ⟨l,hl,hr⟩:=aC (a6 i*w)
 exact ⟨i :: l,by rw [fV,hl,← mul_assoc,fX,one_mul],
   by simpa [hr] using hlen⟩
termination_by inversionLength w
lemma bq (l:List (Fin (n - 1))):inversionLength (wordProduct l)≤ l.length:=by
 induction l with
|nil=>simp
|cons i l ih=>exact (cY _ _).trans (Nat.add_le_add_right ih 1)
lemma fb (u v:Perm n):inversionLength (u*v)≤ inversionLength u+inversionLength v:=by
 obtain ⟨l,hl,ll⟩:=aC u;obtain ⟨m,hm,lm⟩:=aC v
 simpa [hl,hm,ll,lm] using bq (l ++ m)
def Suffix (b u:Perm n):Prop:=∃ a:Perm n,IsReducedProduct a b u
lemma Suffix.refl (u:Perm n):Suffix u u :=
 ⟨1,one_mul _,by simp⟩
lemma Suffix.trans {a b c:Perm n} (hab:Suffix a b) (hbc:Suffix b c):Suffix a c:=by
 obtain ⟨x,rfl,hx⟩:=hab;obtain ⟨y,rfl,hy⟩:=hbc
 refine ⟨y*x,mul_assoc ..,?_⟩
 have h1:=fb y x;have h2:=fb (y*x) a;rw [mul_assoc] at h2;omega
def d1 (b u:Perm n):Prop :=
 ∃ i,u=a6 i*b∧inversionLength u=inversionLength b+1
lemma Suffix.induction {b u:Perm n} (h:Suffix b u) {P:Perm n→ Prop} (hb:P b) (step:∀ {x y},d1 x y→ P x→ P y):P u:=by
 obtain ⟨a,rfl,ha⟩:=h
 by_cases he:a=1
 · simpa [he] using hb
 obtain ⟨i,hi⟩:=jf a he;let c:=a6 i*a;have hc:inversionLength c+1=inversionLength a:=b6 _ _ hi
 have heq:a6 i*(c*b)=a*b:=by simp [c,← mul_assoc]
 have h1:=cY (c*b) i;rw [heq] at h1;have h2:=fb c b
 apply step (x:=c*b) ⟨i,heq.symm,by omega⟩
 exact Suffix.induction ⟨c,rfl,by omega⟩ hb step
termination_by inversionLength u
decreasing_by
 subst_vars
 change inversionLength (c*b)< inversionLength (a*b);omega
def aP (v z:Perm n):Prop :=
 ∃ a b:Fin n,a< b∧z=v*Equiv.swap a b∧inversionLength z=inversionLength v+1
def a3 (u w:Perm n):Prop:=Relation.ReflTransGen aP u w
lemma a3.refl (u:Perm n):a3 u u:=Relation.ReflTransGen.refl
lemma a3.trans {u v w:Perm n} (hu:a3 u v) (hv:a3 v w):a3 u w :=
 Relation.ReflTransGen.trans hu hv
lemma a3.eq_or_length_lt {u w:Perm n} (h:a3 u w):u=w∨inversionLength u< inversionLength w:=by
 induction h with
|refl=>exact Or.inl rfl
|tail h hc ih =>
   obtain ⟨_,_,_,_,hl⟩:=hc
   rcases ih with rfl|ih <;> exact Or.inr (by omega)
lemma a3.length_le {u w:Perm n} (h:a3 u w):inversionLength u≤ inversionLength w :=
 h.eq_or_length_lt.elim (fun e=>e▸le_rfl) LT.lt.le
lemma a3.eq_of_length_eq {u w:Perm n} (h:a3 u w) (hl:inversionLength u=inversionLength w):u=w :=
 h.eq_or_length_lt.resolve_right (by omega)
lemma a3.antisymm {u w:Perm n} (h:a3 u w) (g:a3 w u):u=w :=
 h.eq_of_length_eq (Nat.le_antisymm h.length_le g.length_le)
lemma i0 {v:Perm n} {a b c d:Fin n} (hab:a< b) (hcd:c< d) (heq:v*Equiv.swap a b=v*Equiv.swap c d):a=c∧b=d:=by
 have he:=mul_left_cancel heq
 have ha:=Equiv.congr_fun he a
 have hb:=Equiv.congr_fun he b
 simp only [Equiv.swap_apply_left] at ha;simp only [Equiv.swap_apply_right] at hb;simp only [Equiv.swap_apply_def] at ha hb
 split_ifs at ha hb <;> grind
noncomputable def ba (v z:Perm n):ℚ:=by
 classical
 exact if h:aP v z then
   ((h.choose_spec.choose:Fin n).val:ℚ) - (h.choose.val:ℚ) else 0
lemma fI {v z:Perm n} {a b:Fin n} (hab:a< b) (hz:z=v*Equiv.swap a b) (hl:inversionLength z=inversionLength v+1):ba v z=(b.val:ℚ) - (a.val:ℚ):=by have h:aP v z:=⟨a,b,hab,hz,hl⟩;have hs:=h.choose_spec.choose_spec;obtain ⟨ha,hb⟩:=i0 hs.1 hab (hs.2.1.symm.trans hz);simp only [ba,dif_pos h];rw [hb,ha]
noncomputable def dO (v:Perm n):Finset (Perm n):=by classical exact Finset.univ.filter (aP v)
noncomputable def ef (w:Perm n):Finset (Perm n):=by classical exact Finset.univ.filter (fun v=>aP v w)
lemma mS {A:Type*} [AddCommMonoid A] (g:Fin n→ A) {a b:Fin n} (hab:a≠b):∑ i,g i=(∑ i∈(Finset.univ.erase a).erase b,g i)+g b+g a:=by rw [Finset.sum_erase_add _ _ (by simp [hab.symm]),Finset.sum_erase_add _ _ (Finset.mem_univ _)]
def iB (p:Perm n) (x y:Fin n):ℤ:=if x< y∧p y< p x then 1 else 0
lemma ox (p:Perm n):(∑ x,∑ y,iB p x y)=(inversionLength p:ℤ):=by
 rw [← Fintype.sum_prod_type (fun x:Fin n × Fin n=>iB p x.1 x.2)]
 simp [iB,inversionLength,Finset.sum_boole]
lemma cX (p:Perm n) {a b:Fin n} (hab:a< b) (hp:p a< p b):(inversionLength (p*Equiv.swap a b):ℤ) - inversionLength p=1+2*((Finset.univ.filter (fun k=>a< k∧k< b∧p a< p k∧p k< p b)).card:ℤ):=by
 let R:=(Finset.univ.erase a).erase b;let z:=p*Equiv.swap a b
 let d:=fun x y=>iB z x y - iB p x y
 have outside {x:Fin n} (hx:x∈R):x≠a∧x≠b:=by simpa [R,and_comm] using hx
 have hz {x:Fin n} (hx:x∈R):z x=p x :=
   congrArg p (Equiv.swap_apply_of_ne_of_ne (outside hx).1 (outside hx).2)
 have hza:z a=p b:=by simp [z]
 have hzb:z b=p a:=by simp [z]
 have h00:∀ x∈R,∀ y∈R,d x y=0:=by
   intro x hx y hy;simp [d,iB,hz hx,hz hy]
 have h01:∀ x∈R,d x b+d x a+d b x+d a x =
     if a< x∧x< b∧p a< p x∧p x< p b then 2 else 0:=by
   intro x hx;obtain ⟨hxa,hxb⟩:=outside hx;have hpa:=p.injective.ne hxa;have hpb:=p.injective.ne hxb;simp only [d,iB,hz hx,hza,hzb];grind
 have h11:d b b+d b a+(d a b+d a a)=1:=by
   simp [d,iB,hza,hzb,hab,hab.not_gt,hp,hp.not_gt]
 rw [← ox,← ox,← Finset.sum_sub_distrib];simp_rw [← Finset.sum_sub_distrib];change ∑ x,∑ y,d x y=_;rw [mS _ hab.ne];simp_rw [mS (d _) hab.ne]
 change (∑ x∈R,((∑ y∈R,d x y)+d x b+d x a)) +
   ((∑ y∈R,d b y)+d b b+d b a)+((∑ y∈R,d a y)+d a b+d a a)=_
 have re:(∑ x∈R,((∑ y∈R,d x y)+d x b+d x a)) =
     ∑ x∈R,(d x b+d x a):=by
   apply Finset.sum_congr rfl;intro x hx;simp [Finset.sum_eq_zero (h00 x hx)]
 rw [re]
 calc
   _=(∑ x∈R,(d x b+d x a+d b x+d a x))+(d b b+d b a+(d a b+d a a)):=by
     simp only [Finset.sum_add_distrib];ring
   _=_:=by
     rw [h11,Finset.sum_congr rfl h01,← Finset.sum_filter]
     have hR:R.filter (fun k=>a< k∧k< b∧p a< p k∧p k< p b) =
         Finset.univ.filter (fun k=>a< k∧k< b∧p a< p k∧p k< p b):=by
       ext x;simp [R];grind
     rw [hR];simp;ring
lemma cN (p:Perm n) {a b:Fin n} (hab:a< b):inversionLength p< inversionLength (p*Equiv.swap a b)↔ p a< p b:=by
 constructor
 · intro h
   by_contra! hle
   have hba:=lt_of_le_of_ne hle (p.injective.ne hab.ne.symm)
   have h':=cX (p*Equiv.swap a b) hab (by simpa using hba)
   simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at h';omega
 · intro h;have hh:=cX p hab h;omega
lemma aP.ascending {p q:Perm n} {a b:Fin n} (hab:a< b) (heq:q=p*Equiv.swap a b) (hlen:inversionLength q=inversionLength p+1):p a< p b :=
 (cN _ hab).mp (by rw [← heq,hlen]; omega)
def ag (p:Perm n) (k r:ℕ):ℤ :=
 ∑ j:Fin n,if j.val< k∧(p j).val< r then 1 else 0
def i9 (u w:Perm n):Prop:=∀ k r,ag w k r≤ ag u k r
lemma bG (p:Perm n) {a b:Fin n} (hab:a< b) (hp:p a< p b) (k r:ℕ):ag p k r - ag (p*Equiv.swap a b) k r=if a.val< k∧k≤ b.val∧(p a).val< r∧r≤(p b).val then 1 else 0:=by
 let d:=fun j:Fin n=>(if j.val< k∧(p j).val< r then (1:ℤ) else 0) -
   (if j.val< k∧(p (Equiv.swap a b j)).val< r then 1 else 0)
 rw [ag,ag,← Finset.sum_sub_distrib];change ∑ j,d j=_
 rw [← Finset.sum_erase_add _ d (Finset.mem_univ a),
     ← Finset.sum_erase_add _ d (show b∈Finset.univ.erase a by simp [hab.ne.symm])]
 have h0:∑ j∈(Finset.univ.erase a).erase b,d j=0:=by
   apply Finset.sum_eq_zero;intro j hj
   have H:j≠b∧j≠a:=by simpa using hj
   simp [d,Equiv.swap_apply_of_ne_of_ne H.2 H.1]
 rw [h0];simp only [d,Equiv.swap_apply_left,Equiv.swap_apply_right];change a.val< b.val at hab;change (p a).val<(p b).val at hp
 split_ifs <;> omega
lemma cW (p:Perm n) (a:Fin n) (r:ℕ):ag p (a.val+1) r=ag p a.val r+(if (p a).val< r then 1 else 0):=by
 unfold ag;rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),← Finset.sum_erase_add _ _ (Finset.mem_univ a)];simp only [Nat.lt_add_one,true_and,lt_self_iff_false,false_and,if_false,add_zero]
 congr 1
 apply Finset.sum_congr rfl;intro j hj;have hn:=Finset.ne_of_mem_erase hj
 have hv:j.val≠a.val:=fun e=>hn (Fin.ext e)
 split_ifs <;> omega
lemma m5 {p q:Perm n} {a:Fin n} (hp:∀ i< a,p i=q i) (r:ℕ):ag p a.val r=ag q a.val r:=by
 apply Finset.sum_congr rfl;intro i _
 by_cases hi:i< a
 · simp [hp i hi]
 · have hh:¬ i.val< a.val:=hi;simp [hh]
lemma ly (p:Perm n) (k r t:ℕ) (hrt:r≤ t):ag p k t - ag p k r=∑ i:Fin n,if i.val< k∧r≤(p i).val∧(p i).val< t then (1:ℤ) else 0:=by
 rw [ag,ag,← Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _
 split_ifs <;> omega
lemma nH {p q:Perm n} {a b:Fin n} (hpq:i9 p q) (hab:a< b) (hpa:p a< p b) (hpb:p b≤ q a) (hbefore:∀ i< a,p i=q i) (hgap:∀ i,a< i→ i< b→ p a< p i→ q a< p i):i9 (p*Equiv.swap a b) q:=by
 intro k r;have H:=bG p hab hpa k r
 split_ifs at H with h
 · obtain ⟨hak,hkb,har,hrb⟩:=h;let t:=(q a).val+1;have hrq:r≤(q a).val:=hrb.trans hpb;have hrt:r≤ t:=Nat.le_succ_of_le hrq;have hp:=ly p k r t hrt;have hq:=ly q k r t hrt;have hle:=hpq k t
   let entry:=fun (w:Perm n) (i:Fin n) =>
     if i.val< k∧r≤(w i).val∧(w i).val< t then (1:ℤ) else 0
   change _=∑ i,entry p i at hp;change _=∑ i,entry q i at hq
   have hqa:entry q a=1:=by simp [entry,hak,hrq,t]
   have hpo:entry p a=0:=by simp [entry,Nat.not_le.mpr har]
   rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),hpo] at hp;rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),hqa] at hq
   have hh:(∑ i∈Finset.univ.erase a,entry p i)≤∑ i∈Finset.univ.erase a,entry q i:=by
     apply Finset.sum_le_sum;intro i hi;rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hia|hai
     · simp [entry,hbefore i hia]
     · by_cases hk:i.val< k
       · have hib:i< b:=(show i.val< b.val from Nat.lt_of_lt_of_le hk hkb)
         by_cases hri:r≤(p i).val
         · have hg:=hgap i hai hib (Nat.lt_of_lt_of_le har hri);have hn:¬ (p i).val< t:=Nat.not_lt_of_ge hg;simp [entry,hn]
           split_ifs <;> omega
         · simp [entry,hri]
           split_ifs <;> omega
       · simp [entry,hk]
   omega
 · have:=hpq k r;omega
lemma n9 {p q:Perm n} (hpq:i9 p q) (hne:p≠q):∃ z,aP p z∧i9 z q:=by
 let D:=Finset.univ.filter (fun i=>p i≠q i)
 have hD:D.Nonempty:=by
   by_contra! h
   apply hne;apply Equiv.ext;intro i
   by_contra hi
   have hh:i∈D:=by simp [D,hi]
   rw [h] at hh;exact Finset.notMem_empty _ hh
 let a:=D.min' hD;have haD:=D.min'_mem hD;have ha:p a≠q a:=(Finset.mem_filter.mp haD).2
 have hbefore (i:Fin n) (hi:i< a):p i=q i:=by
   by_contra hh
   exact (not_le_of_gt hi) (D.min'_le i (by simp [D,hh]))
 have hpa:p a< q a:=by
   by_contra! hle
   have hl:=lt_of_le_of_ne hle ha.symm;have H:=hpq (a.val+1) ((q a).val+1);rw [cW,cW,m5 hbefore] at H;have hn:¬ (p a).val<(q a).val+1:=Nat.not_lt_of_ge hl;simp [hn] at H
 let B:=Finset.univ.filter fun i=>a< i∧p a< p i∧p i≤ q a
 have hB:B.Nonempty:=by
   let j:=p⁻¹ (q a);have hj:p j=q a:=p.apply_symm_apply _
   have haj:a< j:=by
     by_contra! hja
     rcases lt_or_eq_of_le hja with h|h
     · exact h.ne (q.injective ((hbefore j h).symm.trans hj))
     · exact ha (h▸hj)
   exact ⟨j,by simp [B,haj,hj,hpa]⟩
 let b:=B.min' hB;have hb:a< b∧p a< p b∧p b≤ q a:=(Finset.mem_filter.mp (B.min'_mem hB)).2
 have gap (i:Fin n) (hai:a< i) (hib:i< b) (hpi:p a< p i):q a< p i:=by
   by_contra! h
   exact (not_le_of_gt hib) (B.min'_le i (by simp [B,hai,hpi,h]))
 refine ⟨p*Equiv.swap a b,⟨a,b,hb.1,rfl,?_⟩,nH hpq hb.1 hb.2.1 hb.2.2 hbefore gap⟩
 have H:=cX p hb.1 hb.2.1
 have h0:(Finset.univ.filter fun i=>a< i∧i< b∧p a< p i∧p i< p b)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi;have hi':=(Finset.mem_filter.mp hi).2;exact (not_lt_of_ge hb.2.2) ((gap i hi'.1 hi'.2.1 hi'.2.2.1).trans hi'.2.2.2)
 rw [h0] at H
 simp at H
 omega
lemma ai (u w:Perm n):a3 u w↔ i9 u w:=by
 constructor
 · intro h
   induction h with
  |refl=>exact fun _ _=>le_rfl
  |tail _ hc ih =>
     obtain ⟨a,b,hab,rfl,hl⟩:=hc;have hh:=aP.ascending hab rfl hl;intro k r;have he:=bG _ hab hh k r;have:=ih k r
     split_ifs at he <;> omega
 · intro h
   by_cases he:u=w
   · exact he▸a3.refl _
   obtain ⟨z,huz,hzw⟩:=n9 h he
   have hl:inversionLength z=inversionLength u+1:=by
     obtain ⟨_,_,_,_,hh⟩:=huz;exact hh
   have bound:=cC z;exact a3.trans (Relation.ReflTransGen.single huz) ((ai z w).mpr hzw)
termination_by n*(n - 1) / 2 - inversionLength u
decreasing_by omega
lemma middle_of_rank {u w:Perm n} {a b:Fin n} (hab:b.val=a.val+1) (hu:u a< u b∨w b< w a) (outside:∀ k r,k≠b.val→ ag w k r≤ ag u k r):i9 u w:=by
 intro k r
 by_cases hk:k=b.val
 · subst k
   have H:=outside a.val r (by omega)
   have J:=outside (b.val+1) r (by omega)
   rw [cW,cW,hab,cW,cW] at J;rw [hab,cW,cW];simp only [Fin.lt_def] at hu
   split_ifs at * <;> omega
 · exact outside k r hk
lemma cP (p:Perm n) (i:Fin (n-1)) {k:ℕ} (hk:k≠(adjacentPositions i).2.val) (r:ℕ):ag (p*a6 i) k r=ag p k r:=by
 let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2
 have hab:a< b:=by simp [a,b,adjacentPositions,Fin.lt_def]
 have hnot:¬ (a.val< k∧k≤ b.val):=by
   change k≠i.val+1 at hk;change ¬ (i.val< k∧k≤ i.val+1);omega
 rcases lt_or_gt_of_ne (p.injective.ne hab.ne) with hu|hd
 · have H:=bG p hab hu k r;change ag (p*Equiv.swap a b) k r=_
   split_ifs at H <;> omega
 · have H:=bG (p*Equiv.swap a b) hab (by simpa using hd) k r
   simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at H;change ag (p*Equiv.swap a b) k r=_
   split_ifs at H <;> omega
lemma oa {u p:Perm n} (i:Fin (n-1)) (hup:p (adjacentPositions i).1< p (adjacentPositions i).2):a3 u (p*a6 i)↔ a3 u p∨(a3 (u*a6 i) p∧inversionLength u=inversionLength (u*a6 i)+1):=by
 let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2
 have hab:a< b:=by simp [a,b,adjacentPositions,Fin.lt_def]
 have hba:b.val=a.val+1:=rfl
 have hdb:(p*a6 i) b<(p*a6 i) a:=by simpa [a6,a,b] using hup
 simp only [ai];constructor
 · intro h;rcases lt_or_gt_of_ne (u.injective.ne hab.ne) with hu|hd
   · left
     apply middle_of_rank hba (.inl hu);intro k r hk
     simpa only [cP _ _ hk] using h k r
   · right
     refine ⟨?_,(aU _ _ hd).symm⟩
     apply middle_of_rank hba (.inl (by simpa [a6,a,b] using hd))
     intro k r hk;rw [cP _ _ hk]
     simpa only [cP _ _ hk] using h k r
 · intro h;apply middle_of_rank hba (.inr hdb);intro k r hk;rw [cP _ _ hk];rcases h with h|⟨h,_⟩
   · exact h k r
   · simpa only [cP _ _ hk] using h k r
lemma q9 (p:Perm n) (k r:ℕ):ag p⁻¹ k r=ag p r k:=by unfold ag;apply Fintype.sum_equiv p⁻¹;intro x;simp [and_comm]
lemma qi (u w:Perm n):a3 u⁻¹ w⁻¹↔ a3 u w:=by
 simp only [ai,i9,q9]
 exact ⟨fun h k r=>h r k,fun h k r=>h r k⟩
lemma qQ {u p:Perm n} (i:Fin (n-1)) (hup:p⁻¹ (adjacentPositions i).1< p⁻¹ (adjacentPositions i).2):a3 u (a6 i*p)↔ a3 u p∨(a3 (a6 i*u) p∧inversionLength u=inversionLength (a6 i*u)+1):=by
 have H:=oa (u:=u⁻¹) i hup
 have h (x:Perm n):x⁻¹*a6 i=(a6 i*x)⁻¹:=by simp
 simpa only [h,qi,c5] using H
def cx {m:ℕ} (S:Finset (Fin (m+1))):Finset (Fin m) :=
 Finset.univ.filter fun j=>j.succ∈S
lemma dw (i:Fin (n - 1)) (l:List (Fin (n - 1))) (S:Finset (Fin (i :: l).length)):selectedWord (i :: l) S=if (0:Fin (l.length+1))∈S then i :: selectedWord l (cx S) else selectedWord l (cx S):=by
 unfold selectedWord;rw [List.ofFn_succ]
 have he:(List.ofFn fun j:Fin l.length=>j.succ) =
     (List.ofFn fun j:Fin l.length=>j).map Fin.succ:=by rw [List.map_ofFn]; rfl
 rw [he]
 by_cases h:(0:Fin (l.length+1))∈S <;>
   simp [h,cx] <;> rw [← List.map_ofFn,List.filterMap_map] <;> rfl
lemma eU (i:Fin (n-1)) (l:List (Fin (n-1))) (p:Perm n):IsReducedWordFor (i :: l) p↔ IsReducedWordFor l (a6 i*p)∧inversionLength p=inversionLength (a6 i*p)+1:=by
 constructor
 · rintro ⟨he,hl⟩
   have e:wordProduct l=a6 i*p:=by simp [← he,← mul_assoc]
   have h1:=bq l;have h2:=cY (wordProduct l) i;rw [← fV,he,e] at h2;rw [e] at h1;change l.length+1=inversionLength p at hl
   exact ⟨⟨e,by omega⟩,by omega⟩
 · rintro ⟨⟨he,hl⟩,hp⟩
   exact ⟨by simp [he,← mul_assoc],by simpa [hl] using hp.symm⟩
lemma ke (i:Fin (n - 1)) (l:List (Fin (n - 1))) (u:Perm n):(∃ S,IsReducedWordFor (selectedWord (i :: l) S) u)↔(∃ S,IsReducedWordFor (selectedWord l S) u)∨((∃ S,IsReducedWordFor (selectedWord l S) (a6 i*u))∧inversionLength u=inversionLength (a6 i*u)+1):=by
 constructor
 · rintro ⟨S,hS⟩
   rw [dw] at hS
   split_ifs at hS
   · obtain ⟨h,hh⟩:=(eU ..).mp hS;exact Or.inr ⟨⟨_,h⟩,hh⟩
   · exact Or.inl ⟨_,hS⟩
 · have hm (S:Finset (Fin l.length)):cx (S.map (Fin.succEmb _))=S:=by
     ext j;simp [cx]
   have hi (S:Finset (Fin l.length)):cx (insert 0 (S.map (Fin.succEmb _)))=S:=by
     ext j;simp [cx]
   rintro (⟨S,h⟩|⟨⟨S,h⟩,hh⟩)
   · refine ⟨S.map (Fin.succEmb _),?_⟩
     simpa [dw,hm] using h
   · refine ⟨insert 0 (S.map (Fin.succEmb _)),?_⟩
     simpa [dw,hi,eU] using And.intro h hh
lemma bruhat_iff_selectedWord {p:Perm n} {l:List (Fin (n - 1))} (hp:IsReducedWordFor l p) (u:Perm n):a3 u p↔∃ S,IsReducedWordFor (selectedWord l S) u:=by
 induction l generalizing p u with
|nil =>
   obtain ⟨rfl,_⟩:=hp;constructor
   · intro h;have hl:=h.length_le
     simp at hl
     have he:=h.eq_of_length_eq (by simpa using hl)
     subst u
     exact ⟨Finset.univ,by simp [IsReducedWordFor,selectedWord]⟩
   · rintro ⟨S,hs⟩
     have he:selectedWord ([]:List (Fin (n-1))) S=[]:=rfl;rw [he] at hs;exact hs.1▸a3.refl _
|cons i l ih =>
   obtain ⟨hr,hlen⟩:=(eU ..).mp hp;let q:=a6 i*p
   have H:a6 i*q=p:=by simp [q,← mul_assoc]
   have hne:(adjacentPositions i).1≠(adjacentPositions i).2:=by simp [adjacentPositions,Fin.ext_iff]
   have hq:q⁻¹ (adjacentPositions i).1< q⁻¹ (adjacentPositions i).2:=by
     by_contra! h
     have hd:=b6 q i (lt_of_le_of_ne h (q⁻¹.injective.ne hne.symm));rw [H] at hd;change inversionLength p=inversionLength q+1 at hlen;omega
   rw [← H,qQ i hq,ke,ih hr,ih hr]
lemma left_adjSwap_cases (i:Fin (n-1)) (v:Perm n):(v⁻¹ (adjacentPositions i).1< v⁻¹ (adjacentPositions i).2∧inversionLength (a6 i*v)=inversionLength v+1)∨(v⁻¹ (adjacentPositions i).2< v⁻¹ (adjacentPositions i).1∧inversionLength (a6 i*v)+1=inversionLength v):=by
 have hn:(adjacentPositions i).1≠(adjacentPositions i).2:=by simp [adjacentPositions,Fin.ext_iff]
 rcases lt_or_gt_of_ne (v⁻¹.injective.ne hn) with h|h
 · exact Or.inl ⟨h,cc _ _ h⟩
 · exact Or.inr ⟨h,b6 _ _ h⟩
@[simp] theorem aX (i:Fin (n-1)) (v:Perm n):a6 i*(a6 i*v)=v:=by rw [← mul_assoc,fX,one_mul]
lemma kG {i:Fin (n-1)} {v z:Perm n} (hc:aP v z) (hv:inversionLength (a6 i*v)=inversionLength v+1) (hz:inversionLength (a6 i*z)+1=inversionLength z):z=a6 i*v:=by
 have h:=(Relation.ReflTransGen.single hc:a3 v z)
 have hlo:(a6 i*z)⁻¹ (adjacentPositions i).1<(a6 i*z)⁻¹ (adjacentPositions i).2:=by
   rcases left_adjSwap_cases i (a6 i*z) with hh|hh
   · exact hh.1
   · simp only [aX] at hh;omega
 have H:=(qQ (u:=v) i hlo).mp (by rw [aX]; exact h)
 rcases H with H|⟨_,H⟩
 · obtain ⟨_,_,_,_,hr⟩:=hc
   have he:=H.eq_of_length_eq (by omega)
   rw [he,aX]
 · omega
noncomputable def bf (v z:Perm n):Coeff n:=MvPolynomial.C (ba v z)
@[simp] theorem sq {v z:Perm n} (h:¬ aP v z):ba v z=0:=by simp [ba,h]
lemma p9 {i:Fin (n-1)} {v z:Perm n} (hv:inversionLength v=inversionLength (a6 i*v)+1) (hz:inversionLength z=inversionLength (a6 i*z)+1):ba v z=ba (a6 i*v) (a6 i*z):=by
 by_cases hc:aP v z
 · obtain ⟨a,b,hab,he,hl⟩:=hc
   rw [fI hab he hl,fI hab (show a6 i*z=(a6 i*v)*Equiv.swap a b by rw [he,mul_assoc]) (by omega)]
 · have hn:¬ aP (a6 i*v) (a6 i*z):=by
     rintro ⟨a,b,hab,he,hl⟩
     exact hc ⟨a,b,hab,by simpa only [mul_assoc,aX] using congrArg (a6 i*·) he,by omega⟩
   simp [hc,hn]
lemma iW (v:Perm n) (i:Fin (n-1)):a6 i*v=v*Equiv.swap (v⁻¹ (adjacentPositions i).1) (v⁻¹ (adjacentPositions i).2):=by rw [Equiv.mul_swap_eq_swap_mul];simp [a6]
lemma d1.toBruhatCover {v z:Perm n} (hc:d1 v z):aP v z:=by
 obtain ⟨i,rfl,hl⟩:=hc;rcases left_adjSwap_cases i v with h|h
 · exact ⟨_,_,h.1,iW v i,hl⟩
 · omega
lemma d1.toSuffix {v z:Perm n} (hc:d1 v z):Suffix v z:=by
 obtain ⟨i,rfl,hl⟩:=hc
 have ha:(adjacentPositions i).1<(adjacentPositions i).2:=by simp [adjacentPositions,Fin.lt_def]
 have hs:=aY (1:Perm n) i (by simpa using ha)
 exact ⟨a6 i,rfl,by simpa [hl,Nat.add_comm] using congrArg (·+inversionLength v) (show inversionLength (a6 i)=1 by simpa using hs)⟩
lemma jx (u:Perm n) (hu:¬ ∃ i:Fin (n-1),inversionLength (a6 i*u)=inversionLength u+1):inversionLength u=n*(n-1) / 2:=by
 have ha:StrictAnti (u⁻¹:Perm n):=by
   cases n with
  |zero=>intro i; exact i.elim0
  |succ k =>
     apply Fin.strictAnti_iff_succ_lt.mpr;intro i;rcases left_adjSwap_cases (n:=k+1) i u with h|h
     · exact (hu ⟨i,h.2⟩).elim
     · exact h.1
 have he:d3 u⁻¹=Finset.univ.filter (fun x:Fin n × Fin n=>x.1< x.2):=by
   ext x;simp only [ci,Finset.mem_filter,Finset.mem_univ,true_and,and_iff_left_iff_imp]
   exact fun h=>ha h
 rw [← c5 u,bD,he,
   Fintype.card_product_filter_lt,Fintype.card_fin,Nat.choose_two_right]
end OMA.S_arxiv_2608_17378
namespace OMA.S_arxiv_2608_17378
variable {n:ℕ}
lemma nE (word:List (Fin (n - 1))) (S:Finset (Fin word.length)):selectedWord word S=((List.finRange word.length).filter (fun j=>decide (j∈S))).map word.get:=by
 unfold selectedWord;rw [← List.filterMap_eq_filter,List.map_filterMap];change List.filterMap _ (List.finRange word.length)=_
 congr 1
 funext i
 by_cases hi:i∈S <;> simp [hi,Option.guard]
@[simp] theorem j3 (word:List (Fin (n - 1))) (S:Finset (Fin word.length)) :
   (selectedWord word S).length=S.card:=by
 rw [nE,List.length_map,
   ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),List.toFinset_filter]
 simp
@[simp] theorem oG (word:List (Fin (n - 1))) :
   selectedWord word Finset.univ=word:=by simp only [selectedWord,Finset.mem_univ,if_true];change List.filterMap (some∘word.get) _=_;rw [List.filterMap_eq_map,List.map_ofFn];exact List.ofFn_get _
lemma oh (word:List (Fin (n - 1))) (j:Fin word.length):rootWeight word j≠0:=by apply sub_ne_zero.mpr;apply MvPolynomial.X_injective.ne;apply (wordProduct (word.take j.val)).injective.ne;simp [Fin.ext_iff]
lemma kY (word:List (Fin (n - 1))) (j:Fin word.length):(rootWeight word j).IsHomogeneous 1 :=
 (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)
lemma e0 (w:Perm n) (word:List (Fin (n - 1))):(localization w word).IsHomogeneous (inversionLength w):=by
 classical
 apply MvPolynomial.IsHomogeneous.sum;intro S _
 split_ifs with h
 · rw [← h.2,j3]
   simpa using MvPolynomial.IsHomogeneous.prod S _ (fun _=>1) (fun j _=>kY word j)
 · exact MvPolynomial.isHomogeneous_zero _ _ _
lemma hZ {word:List (Fin (n - 1))} {S:Finset (Fin word.length)} {w:Perm n} (hr:IsReducedWordFor (selectedWord word S) w) (hle:word.length≤ inversionLength w):S=Finset.univ:=by
 apply Finset.eq_univ_of_card;have hc:=S.card_le_univ;have hl:=hr.2
 simp only [Fintype.card_fin,j3] at *
 omega
lemma d9 {p w:Perm n} {word:List (Fin (n - 1))} (hp:IsReducedWordFor word p) (hwp:w≠p) (hle:inversionLength p≤ inversionLength w):localization w word=0:=by
 classical
 apply Finset.sum_eq_zero;intro S _
 split_ifs with h
 · have hs:=hZ h (hp.2▸hle);subst S;rw [oG] at h;exact (hwp (h.1.symm.trans hp.1)).elim
 · rfl
lemma cQ {p:Perm n} {word:List (Fin (n - 1))} (hp:IsReducedWordFor word p):localization p word=∏ j,rootWeight word j:=by
 classical
 unfold localization;rw [Finset.sum_eq_single Finset.univ]
 · simp [hp]
 · intro S _ hs
   split_ifs with h
   · exact (hs (hZ h hp.2.le)).elim
   · rfl
 · simp
lemma e4 {p:Perm n} {word:List (Fin (n - 1))} (hp:IsReducedWordFor word p):localization p word≠0:=by
 rw [cQ hp]
 exact Finset.prod_ne_zero_iff.mpr fun j _=>oh word j
noncomputable def bw (w p:Perm n):Coeff n :=
 localization w (aC p).choose
lemma fw {c d:Perm n→ Coeff n} (h:∀ p:Perm n,∀ word,IsReducedWordFor word p→∑ w,c w*localization w word=∑ w,d w*localization w word):c=d:=by
 classical
 funext p
 induction k:inversionLength p using Nat.strong_induction_on generalizing p with
|h k ih =>
   obtain ⟨word,hp⟩:=aC p;have H:=h p word hp
   rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
     ← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at H
   have he:(∑ w∈Finset.univ.erase p,c w*localization w word) =
       ∑ w∈Finset.univ.erase p,d w*localization w word:=by
     apply Finset.sum_congr rfl;intro w hw
     by_cases hl:inversionLength w< inversionLength p
     · rw [ih _ (by omega) w rfl]
     · simp [d9 hp (Finset.ne_of_mem_erase hw) (by omega:inversionLength p≤ inversionLength w)]
   exact mul_right_cancel₀ (e4 hp) (by simpa only [he,add_right_inj] using H)
lemma jo {u v:Perm n} {c d:Perm n→ Coeff n} (hc:IsProductExpansion u v c) (hd:IsProductExpansion u v d):c=d :=
 fw fun p l h=>(hc p l h).symm.trans (hd p l h)
section
open MvPolynomial
noncomputable def gs (d k:ℕ) (P:Coeff n):Coeff n :=
 if k≤ d then homogeneousComponent (d - k) P else 0
lemma kl (d k:ℕ) (P Q:Coeff n) (hQ:Q.IsHomogeneous k):homogeneousComponent d (P*Q)=gs d k P*Q:=by
 induction P using MvPolynomial.induction_on' with
|monomial e r =>
   have he:=isHomogeneous_monomial (σ:=Fin n) r (rfl:e.degree=e.degree);simp only [gs,homogeneousComponent_of_mem (he.mul hQ),homogeneousComponent_of_mem he]
   split_ifs <;> first|rfl|omega
|add P R ih jh =>
   simp only [add_mul,map_add,ih,jh,gs]
   split_ifs <;> simp [add_mul]
lemma IsProductExpansion.eq_coefficientPart {u v:Perm n} {c:Perm n→ Coeff n} (hc:IsProductExpansion u v c) (w:Perm n):c w=(if inversionLength w≤ inversionLength u+inversionLength v then homogeneousComponent (inversionLength u+inversionLength v - inversionLength w) (c w) else 0):=by
 let d:=inversionLength u+inversionLength v
 have hd:IsProductExpansion u v (fun z=>gs d (inversionLength z) (c z)):=by
   intro p word hp;have H:=congrArg (homogeneousComponent d (σ:=Fin n) (R:=ℚ)) (hc p word hp)
   rw [homogeneousComponent_eq_self ((e0 _ _).mul
     (e0 _ _)),map_sum] at H
   simpa only [fun z=>kl d _ (c z) _ (e0 z word)] using H
 exact congrFun (jo hc hd) w
lemma IsProductExpansion.coeff_isHomogeneous {u v:Perm n} {c:Perm n→ Coeff n} (hc:IsProductExpansion u v c) (w:Perm n):(c w).IsHomogeneous (inversionLength u+inversionLength v - inversionLength w):=by
 conv_lhs=>rw [hc.eq_coefficientPart w]
 split_ifs
 · exact homogeneousComponent_isHomogeneous _ _
 · exact isHomogeneous_zero _ _ _
lemma IsProductExpansion.zero_of_length_lt {u v w:Perm n} {c:Perm n→ Coeff n} (hc:IsProductExpansion u v c) (hl:inversionLength u+inversionLength v< inversionLength w):c w=0:=by simpa only [if_neg (Nat.not_le.mpr hl)] using hc.eq_coefficientPart w
lemma gj (u v w:Perm n):singleSupport u v w↔ doubleSupport u v w∧inversionLength u+inversionLength v=inversionLength w:=by
 constructor
 · rintro ⟨c,hc,h⟩
   have hn:c w≠0:=fun e=>h (by simp [e])
   have hle:inversionLength w≤ inversionLength u+inversionLength v:=by
     by_contra! hlt
     exact hn (hc.zero_of_length_lt hlt)
   have hzero:=hc.coeff_isHomogeneous w (d:=0) (by simpa only [← constantCoeff_eq] using h)
   simp at hzero
   exact ⟨⟨c,hc,hn⟩,by omega⟩
 · rintro ⟨⟨c,hc,hn⟩,hl⟩
   refine ⟨c,hc,fun h=>hn ?_⟩
   have he:=hc.eq_coefficientPart w
   simpa only [hl,le_refl,if_true,Nat.sub_self,homogeneousComponent_zero,← constantCoeff_eq,
     h,map_zero] using he
end
lemma eJ {p:Perm n} {word:List (Fin (n - 1))} (hp:IsReducedWordFor word p):(∏ j,rootWeight word j)=∏ x∈d3 p⁻¹,(MvPolynomial.X x.2 - MvPolynomial.X x.1):=by
 induction word using List.reverseRecOn generalizing p with
|nil =>
   obtain ⟨rfl,_⟩:=hp
   have he:d3 (1:Perm n)=∅:=by
     apply Finset.eq_empty_iff_forall_notMem.mpr;intro x hx;obtain ⟨hl,hr⟩:=(ci _ _).mp hx;exact hl.not_gt hr
   simp [he]
|append_singleton l i ih =>
   let q:=wordProduct l;let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2
   have hab:a< b:=by simp [a,b,adjacentPositions,Fin.lt_def]
   have heq:p=q*a6 i:=by simpa [q] using hp.1.symm
   have hlen:l.length+1=inversionLength (q*a6 i):=by simpa [heq] using hp.2
   have hle:inversionLength q≤ l.length:=bq l
   have hup:q a< q b:=by
     by_contra! h
     have hh:=aU q i (lt_of_le_of_ne h (q.injective.ne hab.ne.symm));omega
   have hlen':=aY q i hup
   have hq:IsReducedWordFor l q:=⟨rfl,by omega⟩
   have hs:=fP q⁻¹ i (by simpa using hup)
   rw [heq,mul_inv_rev,kv];simp only [inv_inv] at hs
   rw [hs,Finset.prod_insert (by simp; exact fun _=>hab.le)]
   let E:Fin (l.length+1) ≃ Fin (l ++ [i]).length:=finCongr (by simp)
   rw [← Equiv.prod_comp E (rootWeight (l ++ [i]))];have hj (j:Fin l.length) :
       rootWeight (l ++ [i]) (E j.castSucc)=rootWeight l j:=by
     simp only [rootWeight,List.get_eq_getElem,Fin.val_castSucc,E,finCongr_apply,Fin.val_cast];rw [List.take_append_of_le_length j.isLt.le,List.getElem_append_left j.isLt]
   have hi:rootWeight (l ++ [i]) (E (Fin.last l.length)) =
       MvPolynomial.X (q b) - MvPolynomial.X (q a):=by
     simp [rootWeight,E,q,a,b,List.get_eq_getElem]
   rw [Fin.prod_univ_castSucc,hi,Finset.prod_congr rfl (fun j _=>hj j),ih hq,mul_comm]
noncomputable def c6 (p:Perm n):Coeff n :=
 ∑ j:Fin n,((n - 1 - j.val:ℕ):ℚ)•MvPolynomial.X (p j)
lemma mv (p:Perm n) {a b:Fin n} (hab:a< b):c6 (p*Equiv.swap a b) - c6 p=((b.val:ℚ) - a.val)•(MvPolynomial.X (p b) - MvPolynomial.X (p a)):=by
 let c:=fun j:Fin n=>((n - 1 - j.val:ℕ):ℚ)
 let d:Fin n→ Coeff n:=fun j=>c j•MvPolynomial.X ((p*Equiv.swap a b) j) - c j•MvPolynomial.X (p j)
 unfold c6;rw [← Finset.sum_sub_distrib];change ∑ j,d j=_
 rw [← Finset.sum_erase_add _ d (Finset.mem_univ a),
     ← Finset.sum_erase_add _ d (show b∈Finset.univ.erase a by simp [hab.ne.symm])]
 have h0:∑ j∈(Finset.univ.erase a).erase b,d j=0:=by
   apply Finset.sum_eq_zero;intro j hj
   have H:j≠b∧j≠a:=by simpa using hj
   simp [d,Equiv.swap_apply_of_ne_of_ne H.2 H.1]
 have hc:c a - c b=(b.val:ℚ) - a.val:=by
   have ha:=a.isLt;have hb:=b.isLt;unfold c
   push_cast [Nat.cast_sub (show a.val≤ n - 1 by omega),Nat.cast_sub (show b.val≤ n - 1 by omega)]
   ring
 rw [h0,zero_add,← hc];simp only [d,Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_left,sub_smul,smul_sub];abel
lemma oZ {m:ℕ} {R:Type*} [AddCommMonoid R] (f:Finset (Fin (m+1))→ R):(∑ S∈Finset.univ.powerset,f S)=(∑ S∈Finset.univ.powerset,f (S.map (Fin.succEmb m)))+∑ S∈Finset.univ.powerset,f (insert 0 (S.map (Fin.succEmb m))):=by
 classical
 have he:(Finset.univ:Finset (Fin (m+1)))=insert 0 (Finset.univ.map (Fin.succEmb m)):=by
   ext x
   induction x using Fin.cases <;> simp
 rw [he,Finset.sum_powerset_insert (by simp)]
 have sumMap (g:Finset (Fin (m+1))→ R) :
     ∑ S∈(Finset.univ.map (Fin.succEmb m)).powerset,g S =
       ∑ S∈Finset.univ.powerset,g (S.map (Fin.succEmb m)):=by
   simp only [Finset.map_eq_image,Finset.powerset_image];rw [Finset.sum_image];apply Set.injOn_of_injective;exact Finset.image_injective (Fin.succ_injective m)
 exact congrArg₂ (·+·) (sumMap f) (sumMap (fun S=>f (insert 0 S)))
noncomputable def bx (i:Fin (n-1)):Coeff n :=
 MvPolynomial.X (adjacentPositions i).2 - MvPolynomial.X (adjacentPositions i).1
lemma n7 (i:Fin (n-1)) (l:List (Fin (n-1))):rootWeight (i :: l) 0=bx i:=by simp [bx,rootWeight]
lemma iH (i:Fin (n-1)) (l:List (Fin (n-1))) (j:Fin l.length):rootWeight (i :: l) j.succ=MvPolynomial.rename (a6 i) (rootWeight l j):=by simp [rootWeight,List.get_eq_getElem,Equiv.Perm.mul_apply]
lemma kA (i:Fin (n-1)) (l:List (Fin (n-1))) (u:Perm n):localization u (i :: l)=MvPolynomial.rename (a6 i) (localization u l)+(if inversionLength u=inversionLength (a6 i*u)+1 then bx i*MvPolynomial.rename (a6 i) (localization (a6 i*u) l) else 0):=by
 classical
 have hm (S:Finset (Fin l.length)):cx (S.map (Fin.succEmb _))=S:=by
   ext j;simp [cx]
 have hi (S:Finset (Fin l.length)):cx (insert 0 (S.map (Fin.succEmb _)))=S:=by
   ext j;simp [cx]
 unfold localization
 erw [oZ (m:=l.length) (fun S=>if IsReducedWordFor (selectedWord (i :: l) S) u then ∏ j∈S,rootWeight (i :: l) j else 0)]
 simp only [map_sum]
 congr 1
 · apply Finset.sum_congr rfl;intro S _
   by_cases hr:IsReducedWordFor (selectedWord l S) u <;> simp [hr,dw,hm,Finset.prod_map,iH]
 · split_ifs with h
   · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro S _
     by_cases hr:IsReducedWordFor (selectedWord l S) (a6 i*u) <;> simp [hr,dw,hi,eU,h,Finset.prod_map,iH,
       n7]
   · apply Finset.sum_eq_zero;intro S _
     by_cases hr:IsReducedWordFor (selectedWord l S) (a6 i*u) <;> simp [hr,dw,hi,eU,h]
noncomputable def e8 (F:Perm n→ Coeff n) (v:Perm n):Coeff n :=
 ∑ z,bf v z*F z
noncomputable def g8 (i:Fin (n-1)) (F:Perm n→ Coeff n) (v:Perm n):Coeff n :=
 if inversionLength v=inversionLength (a6 i*v)+1 then F (a6 i*v) else 0
lemma qg (i:Fin (n-1)) (v y:Perm n) (hvy:y≠v):(if inversionLength (a6 i*y)=inversionLength y+1 then bf v (a6 i*y) else 0)=(if inversionLength v=inversionLength (a6 i*v)+1 then bf (a6 i*v) y else 0):=by
 rcases left_adjSwap_cases i v with ⟨_,hv⟩|⟨_,hv⟩ <;>
   rcases left_adjSwap_cases i y with ⟨_,hy⟩|⟨_,hy⟩
 · have hn:¬ aP v (a6 i*y):=by
     intro h
     have hh:=kG h hv (by simp [hy])
     exact hvy (mul_left_cancel hh)
   simp [bf,hv,hy,hn];omega
 · simp [hv,show inversionLength (a6 i*y)≠inversionLength y+1 by omega]
   omega
 · have hz:inversionLength (a6 i*y)=inversionLength (a6 i*(a6 i*y))+1:=by simpa using hy
   simp [hy,hv.symm,bf,p9 hv.symm hz]
 · have hn:¬ aP (a6 i*v) y:=by
     intro hc
     have hh:=kG hc (by simp [hv]) hy
     exact hvy (by simpa using hh)
   simp [hn,bf,hv.symm,show inversionLength (a6 i*y)≠inversionLength y+1 by omega]
lemma s5 (i:Fin (n-1)) (F:Perm n→ Coeff n) (v:Perm n):e8 (g8 i F) v - g8 i (e8 F) v=((if inversionLength (a6 i*v)=inversionLength v+1 then bf v (a6 i*v) else 0) - (if inversionLength v=inversionLength (a6 i*v)+1 then bf (a6 i*v) v else 0))*F v:=by
 classical
 let A:=fun y:Perm n =>
   if inversionLength (a6 i*y)=inversionLength y+1 then bf v (a6 i*y) else 0
 let B:=fun y:Perm n =>
   if inversionLength v=inversionLength (a6 i*v)+1 then bf (a6 i*v) y else 0
 have ha:e8 (g8 i F) v=∑ y,A y*F y:=by
   unfold e8;apply Fintype.sum_equiv (Equiv.mulLeft (a6 i));intro y;simp [A,g8,mul_ite,ite_mul]
 have hb:g8 i (e8 F) v=∑ y,B y*F y:=by
   unfold g8 B e8
   split_ifs <;> simp
 rw [ha,hb,← Finset.sum_sub_distrib,Finset.sum_eq_single v]
 · ring
 · intro y _ h;change A y*F y - B y*F y=0;rw [show A y=B y from qg i v y h,sub_self]
 · simp
lemma k7 (p:Perm n) (x:Fin n):MvPolynomial.eval (fun j=>if j=x then (1:ℚ) else 0) (c6 p)=((n - 1 - (p⁻¹ x).val:ℕ):ℚ):=by
 classical
 simp only [c6,map_sum,Algebra.smul_def,MvPolynomial.algebraMap_eq,
   map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,mul_ite,mul_one,mul_zero,
   ← Equiv.eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 rfl
lemma pb:Function.Injective (c6 (n:=n)):=by
 intro p q hh;apply inv_injective;apply Equiv.ext;intro x
 have H:=congrArg (MvPolynomial.eval fun j=>if j=x then (1:ℚ) else 0) hh
 rw [k7,k7] at H
 have he:n - 1 - (p⁻¹ x).val=n - 1 - (q⁻¹ x).val:=by exact_mod_cast H
 apply Fin.ext;have hp:=(p⁻¹ x).isLt;have hq:=(q⁻¹ x).isLt;omega
lemma qF (v:Perm n) (i:Fin (n-1)):MvPolynomial.rename (a6 i) (c6 v)=c6 (a6 i*v):=by simp [c6,Algebra.smul_def,Equiv.Perm.mul_apply]
lemma nm (v:Perm n) (i:Fin (n-1)):c6 (a6 i*v) - c6 v=bx i*((if inversionLength (a6 i*v)=inversionLength v+1 then bf v (a6 i*v) else 0) - (if inversionLength v=inversionLength (a6 i*v)+1 then bf (a6 i*v) v else 0)):=by
 have H (w:Perm n) (h:w⁻¹ (adjacentPositions i).1< w⁻¹ (adjacentPositions i).2)
     (hl:inversionLength (a6 i*w)=inversionLength w+1) :
     c6 (a6 i*w) - c6 w=bx i*bf w (a6 i*w):=by
   rw [bf,fI h (iW _ _) hl,iW,mv _ h];simp [bx,Algebra.smul_def,mul_comm]
 rcases left_adjSwap_cases i v with ⟨h,hl⟩|⟨h,hl⟩
 · simp only [if_pos hl,if_neg (show inversionLength v≠inversionLength (a6 i*v)+1 by omega),sub_zero]
   exact H v h hl
 · have hh:=H (a6 i*v) (by simpa [mul_inv_rev,a6,Equiv.Perm.mul_apply] using h)
       (by simpa using hl.symm)
   simp only [aX] at hh
   simp only [if_pos hl.symm,if_neg (show inversionLength (a6 i*v)≠inversionLength v+1 by omega),zero_sub]
   linear_combination -hh
lemma p6 (v:Perm n):localization v []=if v=1 then 1 else 0:=by
 classical
 by_cases hv:v=1
 · subst v
   simpa using cQ (p:=(1:Perm n)) (word:=[]) ⟨rfl,dK.symm⟩
 · simpa [hv] using d9 (word:=[]) (p:=(1:Perm n)) ⟨rfl,dK.symm⟩ hv (by simp)
lemma kS (word:List (Fin (n-1))) (v:Perm n):(c6 (wordProduct word) - c6 v)*localization v word=e8 (fun z=>localization z word) v:=by
 classical
 induction word generalizing v with
|nil =>
   have h0 (p:Perm n):bf p 1=0:=by
     have hh:¬ aP p 1:=by
       rintro ⟨_,_,_,_,hl⟩
       simp at hl
     simp [bf,hh]
   simp [e8,p6,mul_ite,h0]
   rintro rfl
   simp
|cons i l ih =>
   let s:=a6 i
   let F:=fun z=>MvPolynomial.rename s (localization z l)
   let E:=g8 i F
   have act (z:Perm n):localization z (i :: l)=F z+bx i*E z:=by
     simp only [kA,F,E,g8,s,mul_ite,mul_zero]
   have hF (z:Perm n):e8 F z=(c6 (s*wordProduct l) - c6 (s*z))*F z:=by
     have hh:=congrArg (MvPolynomial.rename (a6 i)) (ih z).symm
     simpa only [e8,map_mul,map_sum,bf,MvPolynomial.rename_C,map_sub,qF] using hh
   have hE (z:Perm n):g8 i (e8 F) z=(c6 (s*wordProduct l) - c6 z)*E z:=by
     simp only [g8,E,s,hF]
     split_ifs <;> simp
   have hc:=s5 i F v;have hd:=nm v i;rw [hE] at hc
   have he:e8 (fun z=>localization z (i :: l)) v =
       e8 F v+bx i*e8 E v:=by
     simp only [e8,act,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
     congr 1
     apply Finset.sum_congr rfl;intros;ring
   rw [he,fV,act,hF]
   change (c6 (s*wordProduct l) - c6 v)*(F v+bx i*E v) =
     (c6 (s*wordProduct l) - c6 (s*v))*F v+bx i*e8 E v
   change e8 E v - _=_ at hc
   linear_combination -(bx i)*hc+F v*hd
lemma gL (v:Perm n) {p:Perm n} {l m:List (Fin (n-1))} (hl:IsReducedWordFor l p) (hm:IsReducedWordFor m p):localization v l=localization v m:=by
 by_cases hv:p=v
 · subst v
   rw [cQ hl,cQ hm,eJ hl,
     eJ hm]
 apply mul_left_cancel₀ (sub_ne_zero.mpr (pb.ne hv));have h1:=kS l v;have h2:=kS m v;rw [hl.1] at h1;rw [hm.1] at h2;rw [h1,h2];apply Finset.sum_congr rfl;intro z _
 by_cases hc:aP v z
 · have hh:inversionLength z=inversionLength v+1:=by obtain ⟨_,_,_,_,h⟩:=hc; exact h
   have hz:=cC z;exact congrArg (bf v z*·) (gL z hl hm)
 · simp [bf,hc]
termination_by n*(n - 1) / 2 - inversionLength v
decreasing_by omega
lemma eQ {l:List (Fin (n-1))} {p:Perm n} (hp:IsReducedWordFor l p) (v:Perm n):bw v p=localization v l:=gL _ (aC p).choose_spec hp
lemma dJ {p v:Perm n} (h:¬ a3 v p):bw v p=0:=by
 obtain ⟨l,hl⟩:=aC p;rw [eQ hl];apply Finset.sum_eq_zero;intro S _
 split_ifs with hs
 · exact (h ((bruhat_iff_selectedWord hl v).mpr ⟨S,hs⟩)).elim
 · rfl
lemma ii {p:Perm n} (i:Fin (n-1)) (h:inversionLength (a6 i*p)=inversionLength p+1) (u:Perm n):bw u (a6 i*p)=MvPolynomial.rename (a6 i) (bw u p)+if inversionLength u=inversionLength (a6 i*u)+1 then bx i*MvPolynomial.rename (a6 i) (bw (a6 i*u) p) else 0:=by
 obtain ⟨l,hl⟩:=aC p
 have hc:IsReducedWordFor (i :: l) (a6 i*p):=⟨by simp [hl.1],by simp [hl.2,h]⟩
 rw [eQ hc,eQ hl,eQ hl,kA]
lemma kX (i:Fin (n-1)):MvPolynomial.rename (a6 i) (bx i)=-bx i:=by simp [bx,a6]
lemma eR (i:Fin (n-1)) (u p:Perm n):MvPolynomial.rename (a6 i) (bw u (a6 i*p))=bw u p - if inversionLength u=inversionLength (a6 i*u)+1 then bx i*bw (a6 i*u) p else 0:=by
 let s:=a6 i
 have hs (P:Coeff n):MvPolynomial.rename s (MvPolynomial.rename s P)=P:=by
   rw [MvPolynomial.rename_rename,show (s∘s:Fin n→ Fin n)=id by
     funext x; exact Equiv.congr_fun (fX i) x,MvPolynomial.rename_id_apply]
 rcases left_adjSwap_cases i p with ⟨_,hp⟩|⟨_,hp⟩
 · rw [ii i hp]
   split_ifs <;> simp [map_add,map_mul,kX,hs,s]
   ring
 · have H:=ii i (p:=s*p) (by simpa [s] using hp.symm) u
   simp only [s,aX] at H
   by_cases hu:inversionLength u=inversionLength (s*u)+1
   · have hnot:¬ inversionLength (s*u)=inversionLength (s*(s*u))+1:=by
       simp only [s,aX] at *
       omega
     have hh:=ii i (p:=s*p) (by simpa [s] using hp.symm) (s*u)
     simp only [s,aX] at hu hnot hh ⊢;simp only [hu,if_true] at H ⊢;simp only [hnot,if_false,add_zero] at hh;rw [← hh] at H
     linear_combination -H
   · simpa [hu,s] using H.symm
lemma lO (a b:Fin n) (P:Coeff n):(MvPolynomial.X b - MvPolynomial.X a) ∣ MvPolynomial.rename (Equiv.swap a b) P - P:=by
 induction P using MvPolynomial.induction_on with
|C r=>simp
|add P Q hp hq =>
   convert dvd_add hp hq using 1
   simp only [map_add];ring
|mul_X P j hp =>
   have hj:(MvPolynomial.X b - MvPolynomial.X a:Coeff n) ∣
       MvPolynomial.X (Equiv.swap a b j) - MvPolynomial.X j:=by
     by_cases h:j=a
     · subst j;simp
     by_cases h':j=b
     · subst j;simp only [Equiv.swap_apply_right]
       exact ⟨-1,by ring⟩
     simp [Equiv.swap_apply_of_ne_of_ne h h']
   convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X j))
     (dvd_mul_of_dvd_right hj (MvPolynomial.rename (Equiv.swap a b) P)) using 1
   simp only [map_mul,MvPolynomial.rename_X];ring
lemma jW (i:Fin (n-1)):bx i≠0:=by apply sub_ne_zero.mpr;apply MvPolynomial.X_injective.ne;simp [adjacentPositions,Fin.ext_iff]
noncomputable def eO (n:ℕ):Submodule (Coeff n) (Perm n→ Coeff n) :=
 Submodule.span (Coeff n) (Set.range bw)
lemma s9 (u:Perm n):bw u∈eO n:=Submodule.subset_span ⟨_,rfl⟩
noncomputable def cL (i:Fin (n-1)) (F:Perm n→ Coeff n) (p:Perm n):Coeff n :=
 MvPolynomial.rename (a6 i) (F (a6 i*p))
lemma mh (i:Fin (n-1)) {F:Perm n→ Coeff n} (hF:F∈eO n):∃ G∈eO n,∀ p,F p - cL i F p=bx i*G p:=by
 induction hF using Submodule.span_induction with
|mem f hf =>
   obtain ⟨v,rfl⟩:=hf
   by_cases h:inversionLength v=inversionLength (a6 i*v)+1
   · exact ⟨_,s9 (a6 i*v),fun p=>by simp [cL,eR,h]⟩
   · exact ⟨0,(eO n).zero_mem,fun p=>by simp [cL,eR,h]⟩
|zero=>exact ⟨0,(eO n).zero_mem,fun p=>by simp [cL]⟩
|add x y _ _ hx hy =>
   obtain ⟨a,ha,ea⟩:=hx;obtain ⟨b,hb,eb⟩:=hy
   refine ⟨a+b,(eO n).add_mem ha hb,fun p=>?_⟩
   simp only [cL,Pi.add_apply,map_add] at *
   linear_combination ea p+eb p
|smul c x hx ih =>
   obtain ⟨a,ha,ea⟩:=ih;obtain ⟨d,hd⟩:=lO (adjacentPositions i).1 (adjacentPositions i).2 c;change MvPolynomial.rename (a6 i) c - c=bx i*d at hd
   refine ⟨MvPolynomial.rename (a6 i) c•a - d•x,
     (eO n).sub_mem ((eO n).smul_mem _ ha) ((eO n).smul_mem _ hx),fun p=>?_⟩
   simp only [cL,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul] at *
   linear_combination MvPolynomial.rename (a6 i) c*ea p - x p*hd
lemma r0 (i:Fin (n-1)) {F:Perm n→ Coeff n} (hF:F∈eO n):cL i F∈eO n:=by
 obtain ⟨a,ha,ea⟩:=mh i hF
 have he:cL i F=F - bx i•a:=by
   funext p;simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
   linear_combination -(ea p)
 rw [he];exact (eO n).sub_mem hF ((eO n).smul_mem _ ha)
lemma ig (b v:Perm n):bw b*bw v∈eO n:=by
 classical
 by_cases h:∃ i:Fin (n-1),inversionLength (a6 i*b)=inversionLength b+1
 · obtain ⟨i,hi⟩:=h;let u:=a6 i*b;have hu:inversionLength u=inversionLength b+1:=hi;have hb:a6 i*u=b:=aX _ _;have bound:=cC u;have hprod:=ig u v;obtain ⟨G,hG,eG⟩:=mh i hprod
   have eu (p:Perm n):cL i (bw u) p=bw u p - bx i*bw b p:=by
     simp only [cL,eR,hb,hu,if_true]
   have eqG (p:Perm n):bw u p*bw v p - cL i (bw u) p*cL i (bw v) p =
       bx i*G p:=by simpa [cL] using eG p
   by_cases hv:inversionLength v=inversionLength (a6 i*v)+1
   · let z:=a6 i*v
     have hz:¬ inversionLength z=inversionLength (a6 i*z)+1:=by
       simp only [z,aX];omega
     have he (p:Perm n):cL i (bw z) p=bw z p:=by
       simp [cL,eR,hz]
     have hK:=r0 i (ig u z)
     have HK:bw b*bw v=G - cL i (bw u*bw z):=by
       funext p;apply mul_left_cancel₀ (jW i)
       have ev:cL i (bw v) p=bw v p - bx i*bw z p:=by
         simp [cL,eR,hv,z]
       have e:=eqG p;rw [eu,ev] at e;simp only [Pi.mul_apply,Pi.sub_apply]
       rw [show cL i (bw u*bw z) p=cL i (bw u) p*cL i (bw z) p by simp [cL],eu,he]
       linear_combination e
     exact HK▸(eO n).sub_mem hG hK
   · have heq:bw b*bw v=G:=by
       funext p;apply mul_left_cancel₀ (jW i);have e:=eqG p
       rw [eu,show cL i (bw v) p=bw v p by simp [cL,eR,hv]] at e
       simp only [Pi.mul_apply]
       linear_combination e
     exact heq▸hG
 · have hb:=jx b h
   have he:bw b*bw v=bw v b•bw b:=by
     funext p
     by_cases hh:b=p
     · subst p;exact mul_comm _ _
     · have hz:bw b p=0:=by
         obtain ⟨l,hl⟩:=aC p;rw [eQ hl];exact d9 hl hh (hb▸cC p)
       simp [hz]
   rw [he];exact (eO n).smul_mem _ (s9 b)
termination_by n*(n - 1) / 2 - inversionLength b
decreasing_by all_goals omega
lemma lG (u v:Perm n):∃! c,IsProductExpansion u v c:=by
 obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun (Coeff n)).mp (ig u v)
 have he:IsProductExpansion u v c:=by
   intro p l hl;have h:=congrFun hc p
   simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,eQ hl] using h.symm
 exact ⟨c,he,fun d hd=>jo hd he⟩
noncomputable def cV (u v:Perm n):Perm n→ Coeff n:=(lG u v).exists.choose
lemma d5 (u v:Perm n):IsProductExpansion u v (cV u v) :=
 (lG u v).exists.choose_spec
lemma p1 (u v w:Perm n):cV u v w=cV v u w:=by apply congrFun (jo (u:=u) (v:=v) (d5 u v) _);intro p l hl;rw [mul_comm];exact d5 v u p l hl
lemma oI (u v w:Perm n):doubleSupport u v w↔ cV u v w≠0:=by
 constructor
 · rintro ⟨c,hc,hn⟩
   rwa [← jo hc (d5 u v)]
 · exact fun h=>⟨_,d5 u v,h⟩
lemma cM {u v w:Perm n} (h:¬ (a3 u w∧a3 v w)):cV u v w=0:=by
 classical
 obtain ⟨l,hl⟩:=aC w;have H:=d5 u v w l hl;simp_rw [← eQ hl] at H
 have hz:bw u w*bw v w=0:=by
   rcases not_and_or.mp h with hh|hh <;> simp [dJ hh]
 rw [hz,Finset.sum_eq_single w] at H
 · exact (mul_eq_zero.mp H.symm).resolve_right (by rw [eQ hl]; exact e4 hl)
 · intro z _ hne
   by_cases hb:a3 z w
   · have hnot:¬ (a3 u z∧a3 v z):=fun ⟨hx,hy⟩=>h ⟨hx.trans hb,hy.trans hb⟩
     have hh:=hb.eq_or_length_lt.resolve_left hne;rw [cM hnot,zero_mul]
   · simp [dJ hb]
 · simp
termination_by inversionLength w
lemma mA (w:Perm n):cV w w w=bw w w:=by
 classical
 obtain ⟨l,hl⟩:=aC w;have H:=d5 w w w l hl;simp_rw [← eQ hl] at H;rw [Finset.sum_eq_single w] at H
 · exact mul_right_cancel₀ (by rw [eQ hl]; exact e4 hl) H.symm
 · intro z _ hne
   by_cases h:a3 z w
   · have hn:¬ (a3 w z∧a3 w z):=fun ht=>hne (h.antisymm ht.1)
     simp [cM hn]
   · simp [dJ h]
 · simp
end OMA.S_arxiv_2608_17378
namespace OMA.S_arxiv_2608_17378
variable {n:ℕ}
namespace PT
structure oW (W:Type*) where
 rank:W→ℕ
 bound:ℕ
 rank_le:∀ w,rank w≤ bound
 below:W→ W→ Prop
 higher:W→ Finset W
 lower:W→ Finset W
 rise:∀ {w z},z∈higher w→ rank w< rank z
 fall:∀ {w z},z∈lower w→ rank z< rank w
 h:W→ W→ℚ
 H:W→ℚ
 separated:∀ {v w},below v w→ v≠w→ H w≠H v
 top:W→ℚ
structure f6 {W:Type*} (d:oW W) (f:W→ W→ W→ℚ):Prop where
 outside:∀ {u v w},¬(d.below u w∧d.below v w)→ f u v w=0
 swap:∀ u v w,f u v w=f v u w
 diagonal:∀ w,f w w w=d.top w
 step:∀ {u v w},d.below u w→ d.below v w→ v≠w →
   (d.H w - d.H v)*f u v w =
     (∑ z∈d.higher v,d.h v z*f u z w) -
       ∑ z∈d.lower w,d.h z w*f u v z
lemma eE {W:Type*} [DecidableEq W] (d:oW W) {f g:W→ W→ W→ℚ} (hf:f6 d f) (hg:f6 d g) (u v w:W):f u v w=g u v w:=by
 classical
 by_cases inside:d.below u w∧d.below v w
 · by_cases hv:v=w
   · subst v
     by_cases hu:u=w
     · subst u;rw [hf.diagonal,hg.diagonal]
     · rw [hf.swap u w w,hg.swap u w w];exact eE d hf hg w u w
   · have hhi:(∑ z∈d.higher v,d.h v z*f u z w) =
         ∑ z∈d.higher v,d.h v z*g u z w:=by
       apply Finset.sum_congr rfl;intro z hz;rw [eE d hf hg u z w]
     have hlo:(∑ z∈d.lower w,d.h z w*f u v z) =
         ∑ z∈d.lower w,d.h z w*g u v z:=by
       apply Finset.sum_congr rfl;intro z hz;rw [eE d hf hg u v z]
     apply mul_left_cancel₀ (sub_ne_zero.mpr (d.separated inside.2 hv));rw [hf.step inside.1 inside.2 hv,hg.step inside.1 inside.2 hv,hhi,hlo]
 · rw [hf.outside inside,hg.outside inside]
termination_by (d.rank w,(if u=w then 0 else 1:ℕ),d.bound - d.rank v)
decreasing_by
 all_goals simp_wf
 · simp [hu]
   exact Prod.Lex.right _ (Prod.Lex.left _ _ (by decide))
 · exact Prod.Lex.right _ (Prod.Lex.right _ (by have:=d.rise hz; have:=d.rank_le z; omega))
 · exact Prod.Lex.left _ _ (d.fall hz)
end PT
open MvPolynomial in
lemma mK {n:ℕ} (P:Coeff n) (b:ℤ) (h:∀ f:Fin n→ℤ,StrictMono f→(∀ i,b< f i)→ eval (fun i=>(f i:ℚ)) P=0):P=0:=by
 induction n generalizing b with
|zero =>
   apply (isEmptyRingEquiv ℚ (Fin 0)).injective
   have e:=h 0 (fun i=>i.elim0) (fun i=>i.elim0)
   simpa [isEmptyRingEquiv,constantCoeff,MvPolynomial.coeff,MvPolynomial.eval] using e
|succ n ih =>
   apply (finSuccEquiv ℚ n).injective;rw [map_zero];apply Polynomial.eq_zero_of_infinite_isRoot
   let g:ℤ→ MvPolynomial (Fin n) ℚ:=fun k=>C (k:ℚ)
   have hg:Function.Injective g:=fun _ _ hxy=>Int.cast_injective (α:=ℚ) (C_injective (Fin n) ℚ hxy)
   apply ((Set.Ioi_infinite b).image hg.injOn).mono
   rintro _ ⟨k,hk,rfl⟩
   apply ih _ k;intro f hf hf';rw [eval_polynomial_eval_finSuccEquiv]
   let t:=Fin.cons (α:=fun _=>ℤ) k f
   have ht:StrictMono t:=Fin.strictMono_cons.mpr ⟨hf',hf⟩
   convert h t ht (fun i=>Fin.cases hk (fun j=>lt_trans hk (hf' j)) i) using 2
   congr 1
   funext i
   refine Fin.cases ?_ (fun j=>?_) i <;> simp [g,t]
lemma it {n:ℕ} (P:Coeff n) (h:∀ f:Fin n→ℤ,StrictMono f→ MvPolynomial.eval (fun i=>(f i:ℚ)) P=0):P=0:=mK P 0 fun f hf _=>h f hf
lemma mL (H:Perm n→ Coeff n) (A:Perm n→ Perm n→ Coeff n) (C:Perm n→ Perm n→ Perm n→ Coeff n) (hC:∀ u v,IsProductExpansion u v (C u v)) (hD:∀ p word,IsReducedWordFor word p→∀ v,H p*localization v word=H v*localization v word+∑ z,A v z*localization z word) (u v w:Perm n):(H w - H v)*C u v w=(∑ z,A v z*C u z w) - ∑ z,A z w*C u v z:=by
 classical
 let L:=fun x=>H x*C u v x+∑ z,C u v z*A z x
 let R:=fun x=>H v*C u v x+∑ z,A v z*C u z x
 have E:L=R:=by
   apply fw;intro p word hp
   let B:=fun w=>localization w word
   have prodC (i j:Perm n):B i*B j=∑ z,C i j z*B z:=hC i j p word hp;have act (i:Perm n):H p*B i=H i*B i+∑ z,A i z*B z:=hD p word hp i;change ∑ x,L x*B x=∑ x,R x*B x
   calc
     _=∑ x,C u v x*(H x*B x+∑ z,A x z*B z):=by
       simp only [L,add_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
       rw [Finset.sum_comm (f:=fun x z=>C u v z*A z x*B x)]
       apply congrArg₂ (·+·)
       · apply Finset.sum_congr rfl;intros;ring
       · apply Finset.sum_congr rfl;intros;apply Finset.sum_congr rfl;intros;ring
     _=H p*(B u*B v):=by
       simp only [← act,prodC u v,Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
     _=B u*(H v*B v+∑ z,A v z*B z):=by rw [← act]; ring
     _=_:=by
       simp only [R,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
       rw [Finset.sum_comm (f:=fun x z=>A v z*C u z x*B x)]
       simp_rw [mul_assoc,← Finset.mul_sum,← prodC];apply congrArg₂ (·+·)
       · ring
       · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
 have hw:=congrFun E w;dsimp [L,R] at hw;simp_rw [mul_comm (C u v _) (A _ w)] at hw
 linear_combination hw
open PT
lemma rP (t:Fin n→ℚ) (ht:StrictMono t) {v z:Perm n} (hc:aP v z):MvPolynomial.eval t (c6 v)< MvPolynomial.eval t (c6 z):=by
 obtain ⟨a,b,hab,rfl,hl⟩:=hc;have hh:=congrArg (MvPolynomial.eval t) (mv v hab);simp only [map_sub,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X] at hh
 have h1:(a.val:ℚ)< b.val:=by exact_mod_cast hab
 have h2:=ht (aP.ascending hab rfl hl);linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
lemma pT (t:Fin n→ℚ) (ht:StrictMono t) {v w:Perm n} (h:a3 v w):v=w∨MvPolynomial.eval t (c6 v)< MvPolynomial.eval t (c6 w):=by
 induction h with
|refl=>exact Or.inl rfl
|tail h hc ih =>
   have hh:=rP t ht hc
   exact Or.inr (ih.elim (fun e=>e▸hh) (fun hi=>hi.trans hh))
noncomputable def dx (t:Fin n→ℚ) (ht:StrictMono t):oW (Perm n) where
 rank:=inversionLength
 bound:=n*(n - 1) / 2
 rank_le:=cC
 below:=a3
 higher:=dO
 lower:=ef
 rise:=by
   classical
   intro w z hz;obtain ⟨_,_,_,_,hl⟩:=(Finset.mem_filter.mp hz).2;omega
 fall:=by
   classical
   intro w z hz;obtain ⟨_,_,_,_,hl⟩:=(Finset.mem_filter.mp hz).2;omega
 h:=ba
 H:=fun w=>MvPolynomial.eval t (c6 w)
 separated:=fun hw hn=>((pT t ht hw).resolve_left hn).ne'
 top:=fun w=>MvPolynomial.eval t (bw w w)
lemma p0 (v:Perm n) (F:Perm n→ Coeff n):(∑ z∈dO v,ba v z•F z)=∑ z,bf v z*F z:=by
 classical
 unfold dO;rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro z _
 by_cases h:aP v z <;> simp [h,bf,Algebra.smul_def]
lemma pH (w:Perm n) (F:Perm n→ Coeff n):(∑ z∈ef w,ba z w•F z)=∑ z,bf z w*F z:=by
 classical
 unfold ef;rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro z _
 by_cases h:aP z w <;> simp [h,bf,Algebra.smul_def]
lemma nl (u v w:Perm n):(c6 w - c6 v)*cV u v w=(∑ z∈dO v,ba v z•cV u z w) - ∑ z∈ef w,ba z w•cV u v z:=by rw [p0,pH];apply mL c6 bf cV d5 _ u v w;intro p l hl x;have hh:=kS l x;rw [hl.1,sub_mul] at hh;exact sub_eq_iff_eq_add'.mp hh
lemma kW (t:Fin n→ℚ) (ht:StrictMono t):f6 (dx t ht) (fun u v w=>MvPolynomial.eval t (cV u v w)) where
 outside:=by
   intro u v w h;simp [cM h]
 swap:=fun u v w=>congrArg (MvPolynomial.eval t) (p1 u v w)
 diagonal:=fun w=>congrArg (MvPolynomial.eval t) (mA w)
 step:=by
   intro u v w _ _ _;have hh:=congrArg (MvPolynomial.eval t) (nl u v w)
   simpa only [dx,map_mul,map_sub,map_sum,Algebra.smul_def,MvPolynomial.algebraMap_eq,
     MvPolynomial.eval_C] using hh
lemma nD (t:Fin n→ℚ) (ht:StrictMono t) {M:Perm n→ Perm n→ Perm n→ℚ} (hM:f6 (dx t ht) M) (u v w:Perm n):MvPolynomial.eval t (cV u v w)=M u v w :=
 eE _ (kW t ht) hM u v w
lemma i3 {f:Fin n→ℤ} (hf:StrictMono f):StrictMono (fun i=>(f i:ℚ)):=by intro i j h;exact Int.cast_lt.mpr (hf h)
lemma qx (u v w:Perm n) (predicate:Prop) (M:(Fin n→ℤ)→ Perm n→ Perm n→ Perm n→ℚ) (hM:∀ (f:Fin n→ℤ) (hf:StrictMono f),f6 (dx (fun i=>(f i:ℚ)) (i3 hf)) (M f)) (hpos:∀ f:Fin n→ℤ,StrictMono f→ predicate→0< M f u v w) (hzero:∀ f:Fin n→ℤ,StrictMono f→¬predicate→ M f u v w=0):doubleSupport u v w↔ predicate:=by
 rw [oI]
 have he (f:Fin n→ℤ) (hf:StrictMono f) :=
   nD _ (i3 hf) (hM f hf) u v w
 constructor
 · intro hn
   by_contra hp
   exact hn (it _ (fun f hf=>(he f hf).trans (hzero f hf hp)))
 · intro hp hz
   let f:=fun i:Fin n=>(i.val:ℤ)
   have hf:StrictMono f:=fun _ _ h=>Int.ofNat_lt.mpr h
   have hh:=he f hf;rw [hz,map_zero] at hh;exact (hpos f hf hp).ne hh
end OMA.S_arxiv_2608_17378
namespace OMA.S_arxiv_2608_17378.GD
open Polynomial
noncomputable section
abbrev QF:=RatFunc ℚ
abbrev poly:=algebraMap (Polynomial ℚ) QF
abbrev q:QF:=RatFunc.X
def b3 (F:QF) (a:ℚ):Prop :=
 ∃ A B:Polynomial ℚ,B.eval 1≠0∧F*poly B=poly A∧A.eval 1=a*B.eval 1
def aK (d:ℕ) (F:QF) (a:ℚ):Prop:=b3 ((1 - q)^d*F) a
lemma b3.unique {F:QF} {a b:ℚ} (h:b3 F a) (k:b3 F b):a=b:=by
 obtain ⟨A,B,hB,hAB,ea⟩:=h;obtain ⟨C,D,hD,hCD,ec⟩:=k
 have he:A*D=C*B:=by
   apply RatFunc.algebraMap_injective ℚ;simp only [map_mul,← hAB,← hCD];ring
 have ev:=congrArg (Polynomial.eval (1:ℚ)) he;simp only [eval_mul,ea,ec] at ev
 exact mul_right_cancel₀ (mul_ne_zero hB hD) (by linear_combination ev:a*(B.eval 1*D.eval 1)=_)
lemma b3.ofPoly (A:Polynomial ℚ):b3 (poly A) (A.eval 1) :=
 ⟨A,1,by simp,by simp,by simp⟩
lemma b3.add {F G:QF} {a b:ℚ} (h:b3 F a) (k:b3 G b):b3 (F+G) (a+b):=by
 obtain ⟨A,B,hB,e,v⟩:=h;obtain ⟨C,D,hD,f,w⟩:=k
 refine ⟨A*D+C*B,B*D,by simpa using mul_ne_zero hB hD,?_,?_⟩
 · simp only [map_mul,map_add,← e,← f]; ring
 · simp only [eval_add,eval_mul,v,w]; ring
lemma b3.neg {F:QF} {a:ℚ} (h:b3 F a):b3 (-F) (-a):=by
 obtain ⟨A,B,hB,e,v⟩:=h
 exact ⟨-A,B,hB,by simp [e],by simp [v]⟩
lemma b3.mul {F G:QF} {a b:ℚ} (h:b3 F a) (k:b3 G b):b3 (F*G) (a*b):=by
 obtain ⟨A,B,hB,e,v⟩:=h;obtain ⟨C,D,hD,f,w⟩:=k
 refine ⟨A*C,B*D,by simpa using mul_ne_zero hB hD,?_,?_⟩
 · simp only [map_mul,← e,← f]; ring
 · simp only [eval_mul,v,w]; ring
lemma b3.inv {F:QF} {a:ℚ} (h:b3 F a) (ha:a≠0):b3 F⁻¹ a⁻¹:=by
 obtain ⟨A,B,hB,e,v⟩:=h;have hA:A.eval 1≠0:=v▸mul_ne_zero ha hB
 have nz:poly A≠0:=RatFunc.algebraMap_ne_zero (fun hz=>hA (by simp [hz]))
 have hF:F≠0:=fun h=>nz (by simp [h] at e; exact e.symm)
 exact ⟨B,A,hA,by rw [← e,inv_mul_cancel_left₀ hF],by rw [v,inv_mul_cancel_left₀ ha]⟩
lemma aK.unique {d:ℕ} {F:QF} {a b:ℚ} (h:aK d F a) (k:aK d F b):a=b:=b3.unique h k
lemma aK.sub {d:ℕ} {F G:QF} {a b:ℚ} (h:aK d F a) (k:aK d G b):aK d (F - G) (a - b):=by simpa only [aK,sub_eq_add_neg,mul_add,mul_neg] using b3.add h (b3.neg k)
lemma aK.mul {d e:ℕ} {F G:QF} {a b:ℚ} (h:aK d F a) (k:aK e G b):aK (d+e) (F*G) (a*b):=by simpa only [aK,pow_add,mul_mul_mul_comm] using b3.mul h k
lemma aK.weaken {d:ℕ} {F:QF} {a:ℚ} (h:aK d F a):aK (d+1) F 0:=by
 have k:b3 (1 - q) 0:=by
   have t:=b3.ofPoly ((1:Polynomial ℚ) - X);rw [map_sub,map_one,RatFunc.algebraMap_X,eval_sub,eval_one,eval_X,sub_self] at t;exact t
 simpa only [aK,pow_succ,mul_assoc,mul_left_comm,mul_comm,zero_mul,mul_zero] using k.mul h
lemma kM (n:ℕ):b3 (q^n) 1:=by simpa using b3.ofPoly (X^n)
lemma q8 (n:ℤ):b3 (q^n) 1:=by
 cases n with
|ofNat n=>simpa using kM n
|negSucc n=>simpa using (kM (n+1)).inv one_ne_zero
lemma gT:1 - q≠0:=by
 intro h
 have he:poly (1 - X)=0:=by simpa using h
 have hz:(1 - X:Polynomial ℚ)=0:=(RatFunc.algebraMap_injective ℚ) (by simpa using he)
 simpa using congrArg (Polynomial.eval (0:ℚ)) hz
lemma ie (n:ℕ):b3 ((1 - q^n) / (1 - q)) (n:ℚ):=by
 rw [← geom_sum_mul_neg q n,mul_div_cancel_right₀ _ gT]
 simpa [Polynomial.eval_finsetSum] using
   b3.ofPoly (∑ i∈Finset.range n,(X:Polynomial ℚ)^i)
lemma oz (n:ℤ):b3 ((1 - q^n) / (1 - q)) (n:ℚ):=by
 cases n with
|ofNat n=>simpa using ie n
|negSucc n =>
   have h:=(ie (n+1)).neg.mul ((kM (n+1)).inv one_ne_zero);have hq:q^(n+1)≠0:=pow_ne_zero _ RatFunc.X_ne_zero;rw [zpow_negSucc]
   convert h using 1
   · field_simp [hq,gT];ring
   · push_cast
     ring
lemma ok {d:ℕ} {F T A B:QF} {a:ℚ} (f g:ℤ) (h:aK (d+1) F a) (hf:A=T - q^f*F) (hg:B=T - q^g*F):aK d (A - B) (((f:ℚ) - g)*a):=by
 have k:=b3.add (oz f) (oz g).neg
 have eqn:(1 - q)^d*(A - B) =
     (((1 - q^f) / (1 - q))+-((1 - q^g) / (1 - q)))*((1 - q)^(d+1)*F):=by
   rw [hf,hg,pow_succ];field_simp [gT];ring
 unfold aK;rw [eqn]
 simpa only [sub_eq_add_neg] using k.mul h
lemma h6 {n:ℕ} (hn:0< n):aK 1 ((1 - q^n)⁻¹) (n:ℚ)⁻¹:=by
 have h:=(ie n).inv (by exact_mod_cast hn.ne')
 simpa [aK,div_eq_mul_inv,mul_comm] using h
lemma ql (ws:List ℕ) (hw:∀ n∈ws,0< n):aK ws.length (ws.map fun n=>(1 - q^n)⁻¹).prod (ws.map fun n:ℕ=>(n:ℚ)⁻¹).prod:=by
 induction ws with
|nil=>simpa [aK] using b3.ofPoly (1:Polynomial ℚ)
|cons n ns ih =>
   simpa [Nat.add_comm] using
     (h6 (hw n (by simp))).mul (ih (fun k hk=>hw k (by simp [hk])))
lemma aK.add {d:ℕ} {F G:QF} {a b:ℚ} (h:aK d F a) (k:aK d G b):aK d (F+G) (a+b):=by simpa only [aK,mul_add] using b3.add h k
lemma aK.zero (d:ℕ):aK d 0 0:=by simpa [aK] using b3.ofPoly (0:Polynomial ℚ)
lemma aK.shift {d:ℕ} {F:QF} {a:ℚ} (h:aK d F a) (j:ℤ):aK d (q^j*F) a:=by simpa only [aK,mul_left_comm,one_mul] using (q8 j).mul h
abbrev bo:=PowerSeries ℚ
abbrev f0:=FractionRing bo
abbrev dt:=algebraMap bo f0
def bS:QF →+* f0 :=
 IsFractionRing.lift (g:=dt.comp Polynomial.coeToPowerSeries.ringHom)
   ((IsFractionRing.injective bo f0).comp (Polynomial.coe_injective ℚ))
lemma fF:bS q=dt PowerSeries.X:=by change bS (RatFunc.X:QF)=_;rw [← RatFunc.algebraMap_X];unfold bS;rw [IsFractionRing.lift_algebraMap];simp
def aD (S:bo) (F:QF):Prop:=bS F=dt S
def dZ (H:bo):Prop :=
 ∃ (c:ℚ) (N:ℕ),c<0∧∀ n≥ N,H.coeff n≤ c
lemma nJ {H:bo} (h:dZ ((1 - PowerSeries.X)*H)):dZ H:=by
 obtain ⟨c,N,hc,h⟩:=h
 have step (n:ℕ) (hn:N≤ n):H.coeff (n+1)≤ H.coeff n+c:=by
   have d:=h (n+1) (by omega)
   simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul] at d;linarith
 have bound (j:ℕ):H.coeff (N+j)≤ H.coeff N+(j:ℚ)*c:=by
   induction j with
  |zero=>simp
  |succ j ih =>
     have q:=step (N+j) (by omega)
     rw [← Nat.add_assoc]
     push_cast
     linarith
 obtain ⟨j,hj⟩:=exists_nat_gt ((H.coeff N+1) / (-c));have small:=(div_lt_iff₀ (neg_pos.mpr hc)).mp hj
 refine ⟨-1,N+j,by decide,?_⟩
 intro n hn;obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn;have hb:=bound (j+k);rw [← Nat.add_assoc] at hb
 push_cast at hb
 have negprod:(k:ℚ)*c≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le
 linarith [show ((j:ℚ)+k)*c=j*c+k*c by ring]
lemma j0 {H:bo} (d:ℕ) (h:dZ ((1 - PowerSeries.X)^d*H)):dZ H:=by
 induction d with
|zero=>simpa using h
|succ d ih =>
   apply ih;apply nJ
   simpa [pow_succ',mul_assoc] using h
lemma oN (H:bo) (n:ℕ):∑ i∈Finset.range (n+1),(((1 - PowerSeries.X)*H).coeff i)=H.coeff n:=by
 induction n with
|zero=>simp [sub_mul]
|succ n ih =>
   rw [Finset.sum_range_succ,ih,sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul];ring
lemma lH (P:Polynomial ℚ) (m:ℕ) (hm:P.natDegree≤ m):∑ i∈Finset.range (m+1),P.coeff i=P.eval 1:=by
 conv_rhs=>rw [P.as_sum_range]
 simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one]
 symm
 apply Finset.sum_subset (Finset.range_mono (by omega))
 intro i _ hi
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
lemma m6 {H:bo} (h:∀ n,0≤ H.coeff n) {P:Polynomial ℚ} (d:ℕ) (eq:(1 - PowerSeries.X)^d*H=(P:bo)):0≤ P.eval 1:=by
 cases d with
|zero =>
   have e:H=(P:bo):=by simpa using eq
   rw [← lH P _ le_rfl];apply Finset.sum_nonneg;intro i _
   simpa [e] using h i
|succ d =>
   by_contra! neg
   have negH:dZ ((1 - PowerSeries.X)^d*H):=by
     refine ⟨P.eval 1,P.natDegree,neg,?_⟩
     intro n hn;rw [← oN,← mul_assoc,← pow_succ',eq]
     simpa using (lH P n hn).le
   obtain ⟨c,N,hc,b⟩:=j0 d negH;exact hc.not_ge ((h N).trans (b N le_rfl))
open Polynomial
def weightUnit (n:ℕ):Polynomial ℚ:=∑ i∈Finset.range n,X^i
def weightDen (ws:List ℕ):Polynomial ℚ :=
 (ws.map fun n=>1 - X^n).prod
def unitProduct (ws:List ℕ):Polynomial ℚ:=(ws.map weightUnit).prod
lemma g1 (ws:List ℕ):weightDen ws=(1 - X)^ws.length*unitProduct ws:=by
 induction ws with
|nil=>simp [weightDen,unitProduct]
|cons n ws ih =>
   change (1 - X^n)*weightDen ws=(1 - X)^(ws.length+1)*(weightUnit n*unitProduct ws);rw [← geom_sum_mul_neg X n,ih,pow_succ];unfold weightUnit;ring
lemma lL (ws:List ℕ) (H:bo) (h:∀ i,0≤ H.coeff i):∀ i,0≤(((unitProduct ws:Polynomial ℚ):bo)*H).coeff i:=by
 induction ws with
|nil=>simpa [unitProduct] using h
|cons n ws ih =>
   intro i;change 0≤(((weightUnit n*unitProduct ws:Polynomial ℚ):bo)*H).coeff i;rw [Polynomial.coe_mul,mul_assoc]
   have es:((weightUnit n:Polynomial ℚ):bo)=∑ j∈Finset.range n,PowerSeries.X^j:=by
     change Polynomial.coeToPowerSeries.ringHom (∑ j∈Finset.range n,(X:Polynomial ℚ)^j)=_;rw [map_sum];simp
   simp only [es,
     Finset.sum_mul,map_sum]
   apply Finset.sum_nonneg;intro j _;rw [PowerSeries.coeff_X_pow_mul']
   split <;> simp_all
lemma iD (ws:List ℕ) (hw:∀ n∈ws,0< n):0<(unitProduct ws).eval 1:=by
 induction ws with
|nil=>simp [unitProduct]
|cons n ws ih =>
   change 0<(weightUnit n*unitProduct ws).eval 1;rw [eval_mul]
   apply mul_pos _ (ih (fun k hk=>hw k (by simp [hk])))
   simpa [weightUnit,Polynomial.eval_finsetSum] using hw n (by simp)
variable {K:Type*} [Field K]
lemma oi {S T U:bo} {F G H:QF} (s:aD S F) (t:aD T G) (u:aD U H) (a:ℕ) (e:U=T - PowerSeries.X^a*S):H=G - q^a*F:=by unfold aD at s t u;apply bS.injective;simp only [map_sub,map_mul,map_pow,fF,s,t,u,e]
open scoped Pointwise
section HomogeneousFactors
variable {ι σ R:Type*} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
 [AddCancelCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
 (G:ι→ σ) [GradedRing G]
omit [IsOrderedCancelAddMonoid ι] in
lemma eC {I:Ideal R} (hI:I.IsHomogeneous G) {x:R} {j:ι} (hx:x∈G j):(I.colon {x}).IsHomogeneous G:=by intro i r hr;rw [Submodule.mem_colon_singleton,smul_eq_mul] at hr ⊢;rw [← DirectSum.coe_decompose_mul_add_of_right_mem G hx];exact hI (i+j) hr
lemma fy [IsNoetherianRing R] (P:Ideal R→ Prop) (top:P ⊤) (prime:∀ I:Ideal R,I.IsHomogeneous G→ I.IsPrime→ P I) (step:∀ (I:Ideal R) (j:ι) (x:R),I.IsHomogeneous G→ x∈G j→ P (I⊔Ideal.span {x})→ P (I.colon {x})→ P I) (I:Ideal R) (hI:I.IsHomogeneous G):P I:=by
 classical
 induction I using WellFoundedGT.induction with
|ind I ih =>
   by_cases ht:I=⊤
   · simpa [ht] using top
   by_cases hp:I.IsPrime
   · exact prime I hI hp
   obtain ⟨x,y,hx,_,hxy,nx,ny⟩ :
       ∃ x y:R,SetLike.IsHomogeneousElem G x∧SetLike.IsHomogeneousElem G y ∧
         x*y∈I∧x∉I∧y∉I:=by
     by_contra! h
     exact hp (hI.isPrime_of_homogeneous_mem_or_mem ht fun hx hy hxy =>
       or_iff_not_imp_left.mpr (h _ _ hx hy hxy))
   obtain ⟨j,hx⟩:=hx;apply step I j x hI hx
   · apply ih _ (Submodule.lt_sup_iff_notMem.mpr nx);apply hI.sup
     exact Ideal.homogeneous_span G _ (by simpa using (show SetLike.IsHomogeneousElem G x from ⟨j,hx⟩))
   · have lt:I< I.colon {x}:=by
       apply lt_of_le_of_ne
       · intro r hr;rw [Submodule.mem_colon_singleton,smul_eq_mul];exact I.mul_mem_right _ hr
       · intro he;apply ny;rw [he,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm];exact hxy
     exact ih _ lt (eC G hI hx)
end HomogeneousFactors
open DirectSum
section Pieces
variable {K A:Type*} [Field K] [CommRing A] [Algebra K A]
 {ι:Type*} [AddCancelCommMonoid ι] [DecidableEq ι]
 (G:ι→ Submodule K A) [GradedRing G]
def bM (I:Ideal A) (i:ι):Submodule K (G i) :=
 (I.restrictScalars K).comap (G i).subtype
def pieceRank (I:Ideal A) (i:ι):ℕ:=Module.finrank K (G i⧸bM G I i)
def rh (i:ι) {a:ι} {x:A} (hx:x∈G a):G i →ₗ[K] G (i+a) :=
 (((LinearMap.mulRight K x).comp (G i).subtype).codRestrict (G (i+a))
   (fun z=>SetLike.GradedMul.mul_mem z.2 hx))
lemma rX {I:Ideal A} (hI:I.IsHomogeneous G) (i:ι) {a:ι} {x:A} (hx:x∈G a):bM G (I⊔Ideal.span {x}) (i+a)=bM G I (i+a)⊔LinearMap.range (rh G i hx):=by
 apply le_antisymm
 · intro z hz;obtain ⟨b,hb,y,hy,e⟩:=Submodule.mem_sup.mp (show z.val∈I⊔Ideal.span {x} from hz);obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton'.mp hy
   refine Submodule.mem_sup.mpr ⟨decompose G b (i+a),hI _ hb,_,
     ⟨decompose G r i,rfl⟩,?_⟩
   apply Subtype.ext
   have ee:=congrArg (fun t:A=>(decompose G t (i+a):A)) e
   change (decompose G b (i+a):A)+(decompose G r i:A)*x=z.val
   simpa only [decompose_add,DirectSum.add_apply,Submodule.coe_add,
     coe_decompose_mul_add_of_right_mem G hx,decompose_of_mem_same G z.2] using ee
 · apply sup_le
   · exact fun _ h=>Ideal.mem_sup_left h
   · rintro _ ⟨r,rfl⟩
     exact Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩)
lemma kO {I:Ideal A} (hI:I.IsHomogeneous G) (i:ι) {a:ι} {x:A} (hx:x∈G a) [FiniteDimensional K (G (i+a))]:pieceRank G (I⊔Ideal.span {x}) (i+a)+pieceRank G (I.colon {x}) i=pieceRank G I (i+a):=by
 let S:=bM G I (i+a);let L:=rh G i hx;let f:=S.mkQ.comp L
 have ker:f.ker=bM G (I.colon {x}) i:=by
   ext y;change S.mkQ (L y)=0↔ y.val∈I.colon {x};rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_colon_singleton];rfl
 have q:=(L.range.map S.mkQ).finrank_quotient_add_finrank;rw [(Submodule.quotientQuotientEquivQuotientSup S L.range).finrank_eq] at q;have ran:L.range.map S.mkQ=f.range:=(LinearMap.range_comp L S.mkQ).symm;rw [ran,← f.quotKerEquivRange.finrank_eq,ker] at q;unfold pieceRank;rw [rX G hI i hx];exact q
end Pieces
section Small
variable {K A:Type*} [Field K] [CommRing A] [Algebra K A]
 (G:ℕ→ Submodule K A) [GradedRing G]
lemma lz {I:Ideal A} (hI:I.IsHomogeneous G) {i a:ℕ} (h:i< a) {x:A} (hx:x∈G a):bM G (I⊔Ideal.span {x}) i=bM G I i:=by
 apply le_antisymm
 · intro z hz;obtain ⟨b,hb,y,hy,e⟩:=Submodule.mem_sup.mp (show z.val∈I⊔Ideal.span {x} from hz);obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton'.mp hy
   have ee:=congrArg (fun t:A=>(decompose G t i:A)) e
   simp only [decompose_add,DirectSum.add_apply,Submodule.coe_add,
     coe_decompose_mul_of_right_mem_of_not_le G hx h.not_ge,add_zero,
     decompose_of_mem_same G z.2] at ee
   change z.val∈I;rw [← ee];exact hI i hb
 · exact fun _ h=>Ideal.mem_sup_left h
end Small
section WeightedQuotients
variable {K A:Type*} [Field K] [CommRing A] [Algebra K A]
 (G:ℕ→ Submodule K A) [GradedRing G] [∀ i,FiniteDimensional K (G i)]
def an (I:Ideal A):bo:=PowerSeries.mk fun i=>(pieceRank G I i:ℚ)
lemma jp {I:Ideal A} (hI:I.IsHomogeneous G) {a:ℕ} {x:A} (hx:x∈G a):an G (I⊔Ideal.span {x})+PowerSeries.X^a*an G (I.colon {x})=an G I:=by
 ext n;simp only [map_add,PowerSeries.coeff_X_pow_mul']
 by_cases hn:a≤ n
 · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le hn;simp only [Nat.le_add_right,if_true,an,PowerSeries.coeff_mk]
   rw [show a+i-a=i by omega,Nat.add_comm a i]
   exact_mod_cast kO G hI i hx
 · simp only [hn,if_false,add_zero,an,PowerSeries.coeff_mk,pieceRank]
   exact_mod_cast (Submodule.quotEquivOfEq _ _ (lz G hI (lt_of_not_ge hn) hx)).finrank_eq
def ao (H:bo):Prop :=
 ∃ (ws:List ℕ) (P:Polynomial ℚ),(∀ n∈ws,0< n)∧(weightDen ws:bo)*H=P
lemma ao.poly (P:Polynomial ℚ):ao (P:bo) :=
 ⟨[],P,by simp,by simp [weightDen]⟩
lemma ao.add_shift {S T:bo} (hs:ao S) (ht:ao T) (a:ℕ):ao (S+PowerSeries.X^a*T):=by
 obtain ⟨u,P,hu,ep⟩:=hs;obtain ⟨v,Q,hv,eq⟩:=ht
 refine ⟨u ++ v,weightDen v*P+X^a*weightDen u*Q,?_,?_⟩
 · simpa only [List.mem_append,or_imp,forall_and] using And.intro hu hv
 · have hd:weightDen (u++v)=weightDen u*weightDen v:=by simp [weightDen]
   rw [hd];simp only [Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_X,← ep,← eq];ring
lemma ao.div_shift {H:bo} {a:ℕ} (ha:0< a) (h:ao ((1-PowerSeries.X^a)*H)):ao H:=by
 obtain ⟨w,P,hw,eq⟩:=h
 refine ⟨a :: w,P,fun n hn=>(List.mem_cons.mp hn).elim (fun e=>e▸ha) (hw n),?_⟩
 change (((1-X^a)*weightDen w:Polynomial ℚ):bo)*H=_;rw [← eq,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X];ring
omit [GradedRing G] in
lemma eK (I:Ideal A) (h:∀ a>0,∀ x∈G a,x∈I):an G I=((Polynomial.C (pieceRank G I 0:ℚ):Polynomial ℚ):bo):=by
 ext i
 cases i with
|zero=>simp [an]
|succ i =>
   have top:bM G I (i+1)=⊤:=by
     apply top_unique
     exact fun y _=>h _ (by omega) y.val y.2
   have z:pieceRank G I (i+1)=0:=by
     have e:=(Submodule.quotEquivOfEq _ _ top).finrank_eq;have dim:=(⊤:Submodule K (G (i+1))).finrank_quotient_add_finrank;rw [finrank_top] at dim
     exact e.trans (by omega)
   simp [an,z]
lemma ky [IsNoetherianRing A] (I:Ideal A) (hI:I.IsHomogeneous G):ao (an G I):=by
 classical
 induction I using WellFoundedGT.induction with
|ind I ih =>
   by_cases nontriv:∃ a>0,∃ x∈G a,x∉I
   · obtain ⟨a,ha,x,hx,nx⟩:=nontriv;have hJ:(I⊔Ideal.span {x}).IsHomogeneous G:=hI.sup
       (Ideal.homogeneous_span G _ (by simpa using (show SetLike.IsHomogeneousElem G x from ⟨a,hx⟩)))
     have qJ:=ih _ (Submodule.lt_sup_iff_notMem.mpr nx) hJ;have eq:=jp G hI hx
     have le:I≤ I.colon {x}:=by
       intro z hz;exact Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ hz)
     rcases le.eq_or_lt with same|proper
     · rw [← same] at eq;apply ao.div_shift ha
       convert qJ using 1
       linear_combination -eq
     · rw [← eq];exact qJ.add_shift (ih _ proper (eC G hI hx)) a
   · push Not at nontriv
     rw [eK G I nontriv];exact ao.poly _
end WeightedQuotients
lemma fH (T:Polynomial ℚ):bS (poly T)=dt (T:bo) :=
 IsFractionRing.lift_algebraMap _ _
lemma mF {F:QF} {c:ℚ} (reg:b3 F c) (m:ℕ) {P:Polynomial ℚ} (eq:(1-q)^m*F=poly P):∃ B:Polynomial ℚ,F=poly B:=by
 induction m generalizing P with
|zero=>exact ⟨P,by simpa using eq⟩
|succ m ih =>
   obtain ⟨A,D,hD,fr,_⟩:=reg
   have pe:P*D=(1-X)^(m+1)*A:=by
     apply RatFunc.algebraMap_injective ℚ;simp only [map_mul,map_pow,map_sub,map_one,RatFunc.algebraMap_X,← eq,← fr,mul_assoc]
   have ev:=congrArg (Polynomial.eval (1:ℚ)) pe
   have zero:P.eval 1=0:=(mul_eq_zero.mp (by simpa using ev)).resolve_right hD
   obtain ⟨T,ht⟩:=(Polynomial.dvd_iff_isRoot.mpr zero:X - C 1 ∣ P)
   refine ih (P:=-T) ?_
   apply mul_left_cancel₀ gT;rw [← mul_assoc,← pow_succ',eq,ht];simp;ring
lemma nK {H:bo} (hn:∀ i,0≤ H.coeff i) (present:ao H) {F:QF} (rep:aD H F) {d:ℕ} {a:ℚ} (h:aK d F a):0≤ a:=by
 obtain ⟨ws,P,hw,hP⟩:=present
 have eq:poly (weightDen ws)*F=poly P:=by
   apply bS.injective;rw [map_mul,fH,show bS F=_ from rep,← map_mul,hP,fH]
 let U:=unitProduct ws;let G:=poly U*((1-q)^d*F);have rg:b3 G (U.eval 1*a):=(b3.ofPoly U).mul h
 have eg:(1-q)^ws.length*G=poly ((1-X)^d*P):=by
   rw [g1,map_mul,map_pow,map_sub,map_one,RatFunc.algebraMap_X] at eq;simp only [map_mul,map_pow,map_sub,map_one,RatFunc.algebraMap_X,← eq,G,U];ring
 obtain ⟨B,hB⟩:=mF rg _ eg
 have poweq:(1-PowerSeries.X)^d*((U:bo)*H)=(B:bo):=by
   apply IsFractionRing.injective bo f0;have mapped:=congrArg bS hB
   simp only [G,map_mul,map_pow,map_sub,map_one,fF,fH,
     show bS F=_ from rep] at mapped
   simp only [map_mul,map_pow,map_sub,map_one];rw [← mapped]; ring
 have pos:=m6 (lL ws H hn) d poweq;have value:U.eval 1*a=B.eval 1:=(hB▸rg:b3 (poly B) _).unique (b3.ofPoly B);rw [← value] at pos;exact nonneg_of_mul_nonneg_right pos (iD ws hw)
lemma dR {K A B:Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B] (f:A →ₐ[K] B) (surj:Function.Surjective f) (proper:¬Function.Injective f) (finite:Algebra.trdeg K A< Cardinal.aleph0):Algebra.trdeg K B< Algebra.trdeg K A:=by
 classical
 by_contra! hle
 obtain ⟨s,basis⟩:=exists_isTranscendenceBasis K B
 let x:s→ A:=fun i=>(surj i).choose
 have lift_eq (i:s):f (x i)=i:=(surj i).choose_spec
 have ind:AlgebraicIndependent K (f∘x):=by
   simpa only [Function.comp_def,lift_eq] using basis.1
 have upstairs:=(AlgebraicIndependent.of_comp f ind).isTranscendenceBasis_of_trdeg_le finite
   (hle.trans_eq basis.cardinalMk_eq_trdeg.symm)
 apply proper;apply (injective_iff_map_eq_zero _).mpr;intro a ha
 by_contra hn
 obtain ⟨r,nr,hdiv⟩:=(upstairs.isAlgebraic.isAlgebraic a).exists_nonzero_dvd
   (mem_nonZeroDivisors_of_ne_zero hn)
 have hz:f r.val=0:=by
   simpa [ha] using map_dvd f hdiv
 obtain ⟨p,hp⟩:∃ p:MvPolynomial s K,MvPolynomial.aeval x p=r.val:=by
   exact (Algebra.adjoin_range_eq_range_aeval K x).le r.property
 have ep:MvPolynomial.aeval (f∘x) p=0:=by
   change MvPolynomial.aeval (fun i=>f (x i)) p=0
   rw [← MvPolynomial.comp_aeval_apply,hp,hz]
 have pz:p=0:=(algebraicIndependent_iff_injective_aeval.mp ind) (by simpa using ep)
 exact nr (Subtype.ext (by simpa [pz] using hp.symm))
def c4 (d:ℕ) (H:bo):Prop:=∃ F a,aD H F∧aK d F a
lemma pJ (P:Polynomial ℚ):c4 0 (P:bo):=by
 refine ⟨poly P,P.eval 1,IsFractionRing.lift_algebraMap _ _,?_⟩
 simpa [aK] using b3.ofPoly P
lemma c4.raise {e d:ℕ} {S:bo} (h:c4 e S) (le:e≤ d):c4 d S:=by
 induction le with
|refl=>exact h
|step _ ih=>obtain ⟨F,a,rep,k⟩:=ih; exact ⟨F,0,rep,k.weaken⟩
lemma c4.add_shift {d a:ℕ} {S T:bo} (hs:c4 d S) (ht:c4 d T):c4 d (S+PowerSeries.X^a*T):=by
 obtain ⟨F,b,hf,hb⟩:=hs;obtain ⟨G,c,hg,hc⟩:=ht
 refine ⟨F+q^a*G,b+c,?_,hb.add (by simpa using hc.shift (a:ℤ))⟩
 unfold aD at *
 simp [map_add,map_mul,map_pow,fF,hf,hg]
lemma c4.peel {d a:ℕ} {S:bo} (ha:0< a) (k:c4 d ((1-PowerSeries.X^a)*S)):c4 (d+1) S:=by
 obtain ⟨F,c,rep,h⟩:=k
 refine ⟨F*(1-q^a)⁻¹,_,?_,h.mul (h6 ha)⟩
 unfold aD at *
 have nz:(1 - PowerSeries.X^a:bo)≠0:=by
   intro e;have:=congrArg (PowerSeries.constantCoeff (R:=ℚ)) e;simp [ha.ne'] at this
 have nn:dt (1-PowerSeries.X^a)≠0 :=
   (map_ne_zero_iff dt (IsFractionRing.injective bo f0)).mpr nz
 simp only [map_mul,map_inv₀,map_sub,map_pow,map_one,fF,rep];simp only [map_sub,map_one,map_pow] at nn;field_simp [nn]
variable {K A:Type} [Field K] [CommRing A] [Algebra K A]
 (G:ℕ→ Submodule K A) [GradedRing G] [∀ i,FiniteDimensional K (G i)]
abbrev ad (K:Type) {A:Type} [Field K] [CommRing A] [Algebra K A] (I:Ideal A) :=
 (Algebra.trdeg K (A⧸I)).toNat
lemma bB [Algebra.FiniteType K A] {I J:Ideal A} (hI:I.IsPrime) (hJ:J.IsPrime) (lt:I< J):ad K J< ad K I:=by
 let f:=Ideal.Quotient.factorₐ K lt.le;have fi:Algebra.trdeg K (A⧸I)< Cardinal.aleph0:=trdeg_lt_aleph0_of_finiteType;have fj:Algebra.trdeg K (A⧸J)< Cardinal.aleph0:=trdeg_lt_aleph0_of_finiteType;apply (Cardinal.toNat_lt_iff_lt_of_lt_aleph0 fj fi).mpr
 refine dR f (Ideal.Quotient.factor_surjective lt.le) ?_ fi
 intro inj;obtain ⟨x,hx,ni⟩:=SetLike.exists_of_lt lt;apply ni;apply Ideal.Quotient.eq_zero_iff_mem.mp;apply inj;rw [map_zero];exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
lemma g3 [IsNoetherianRing A] [Algebra.FiniteType K A] (d:ℕ) (I:Ideal A) (hI:I.IsHomogeneous G) (bound:∀ P:Ideal A,P.IsPrime→ I≤ P→ ad K P≤ d):c4 d (an G I):=by
 classical
 induction I using WellFoundedGT.induction generalizing d with
|ind I ih =>
   by_cases nontriv:∃ a>0,∃ x∈G a,x∉I
   · obtain ⟨a,ha,x,hx,nx⟩:=nontriv;let J:=I⊔Ideal.span {x};have hJ:J.IsHomogeneous G:=hI.sup
       (Ideal.homogeneous_span G _ (by simpa using (show SetLike.IsHomogeneousElem G x from ⟨a,hx⟩)))
     have lt:I< J:=Submodule.lt_sup_iff_notMem.mpr nx;have eq:=jp G hI hx
     by_cases prime:I.IsPrime
     · have same:I.colon {x}=I:=by
         ext z;rw [Submodule.mem_colon_singleton,smul_eq_mul]
         exact ⟨fun h=>(prime.mem_or_mem h).resolve_right nx,fun h=>I.mul_mem_right _ h⟩
       rw [same] at eq;have small:=lz G hI ha hx
       have proper:J≠⊤:=by
         intro hj;have one:(1:A)∈G 0:=SetLike.GradedOne.one_mem
         have z:(⟨1,one⟩:G 0)∈bM G J 0:=by change (1:A)∈J; rw [hj]; trivial
         have:(⟨1,one⟩:G 0)∈bM G I 0:=small▸z;exact prime.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
       obtain ⟨M,hm,le⟩:=J.exists_le_maximal proper;have maxlt:=bB (K:=K) prime hm.isPrime (lt.trans_le le);have upper:=bound I prime le_rfl
       have lower:0< d:=by omega
       have qJ:=ih J lt (d-1) hJ (by
         intro P hp hJP;have:=bB (K:=K) prime hp (lt.trans_le hJP)
         omega)
       have e:(1-PowerSeries.X^a)*an G I=an G J:=by
         linear_combination -eq
       have k:=c4.peel ha (e.symm▸qJ)
       simpa [Nat.sub_add_cancel lower] using k
     · have hp:=hI.isPrime_iff
       have ht:I≠⊤:=fun e=>nx (e▸Submodule.mem_top)
       obtain ⟨z,y,hz,_,hzy,nz,ny⟩:∃ z y:A,SetLike.IsHomogeneousElem G z ∧
           SetLike.IsHomogeneousElem G y∧z*y∈I∧z∉I∧y∉I:=by
         by_contra! h
         exact prime (hp.mpr ⟨ht,fun az ay p=>or_iff_not_imp_left.mpr (h _ _ az ay p)⟩)
       obtain ⟨j,hz⟩:=hz;have h₁:I< I⊔Ideal.span {z}:=Submodule.lt_sup_iff_notMem.mpr nz
       have h₂:I< I.colon {z}:=by
         apply lt_of_le_of_ne (fun t ht=>Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ ht))
         intro he
         exact ny (he▸Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul,mul_comm y z] using hzy))
       rw [← jp G hI hz]
       exact (ih _ h₁ d (hI.sup (Ideal.homogeneous_span G _ (by simpa using
         (show SetLike.IsHomogeneousElem G z from ⟨j,hz⟩)))) (fun P p v=>bound P p (h₁.le.trans v))).add_shift
         (ih _ h₂ d (eC G hI hz) (fun P p v=>bound P p (h₂.le.trans v)))
   · push Not at nontriv
     rw [eK G I nontriv];exact (pJ _).raise (Nat.zero_le _)
def fC (D r:ℕ) (hD:D≠0):bo :=
 PowerSeries.expand D hD ((PowerSeries.invOneSubPow ℚ r).val)
lemma iP (D r:ℕ) (hD:D≠0):(1-PowerSeries.X^D)^r*fC D r hD=1:=by
 have h:=(PowerSeries.invOneSubPow ℚ r).inv_val;rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h;have e:=congrArg (PowerSeries.expand D hD) h
 simpa only [map_mul,map_one,map_pow,map_sub,PowerSeries.expand_X,fC] using e
lemma l5 (D r:ℕ) (hD:D≠0):ao (fC D r hD):=by
 refine ⟨List.replicate r D,1,fun n hn=>?_,?_⟩
 · have:=List.eq_of_mem_replicate hn;omega
 · simpa [weightDen] using iP D r hD
lemma pO (D r:ℕ) (hD:D≠0):aD (fC D r hD) (((1-q^D)⁻¹)^r):=by
 have nz:1 - PowerSeries.X^D≠(0:bo):=by
   intro e;have:=congrArg (PowerSeries.constantCoeff (R:=ℚ)) e;simp [hD] at this
 have nn:=(map_ne_zero_iff dt (IsFractionRing.injective bo f0)).mpr nz;have e:=congrArg dt (iP D r hD);unfold aD
 simp only [map_mul,map_pow,map_one,map_inv₀,map_sub,fF] at *
 rw [inv_pow];apply mul_left_cancel₀ (pow_ne_zero r nn);rw [mul_inv_cancel₀ (pow_ne_zero r nn),e]
lemma qc {K A ι:Type} [Field K] [CommRing A] [Algebra K A] [Fintype ι] (G:ℕ→ Submodule K A) [GradedRing G] [∀ i,FiniteDimensional K (G i)] (I:Ideal A) (D:ℕ) (hD:D≠0) (x:ι→ A) (hx:∀ i,x i∈G D) (ind:AlgebraicIndependent K (fun i=>Ideal.Quotient.mk I (x i))) (n:ℕ):(fC D (Fintype.card ι) hD).coeff n≤(an G I).coeff n:=by
 classical
 by_cases dvd:D ∣ n
 · obtain ⟨m,rfl⟩:=dvd;let s:=(Finset.univ:Finset ι).finsuppAntidiag m
   let v (k:s):G (D*m):=⟨∏ i,x i^k.val i,by
     have h:=SetLike.prod_pow_mem_graded G (fun _:ι=>D) x (F:=Finset.univ)
       k.val fun i _=>hx i
     have hn:(∑ j:ι,k.val j)=m:=(Finset.mem_finsuppAntidiag.mp k.property).1
     simpa [nsmul_eq_mul,← Finset.sum_mul,hn,Nat.mul_comm D m] using h⟩
   let S:=bM G I (D*m);let L:=((Ideal.Quotient.mkₐ K I).toLinearMap.comp (G (D*m)).subtype)
   let f:=S.liftQ L (by intro z hz; exact Ideal.Quotient.eq_zero_iff_mem.mpr hz)
   have li:LinearIndependent K (fun k:s=>S.mkQ (v k)):=by
     apply LinearIndependent.of_comp f
     have h:=((MvPolynomial.basisMonomials ι K).linearIndependent.comp
       (fun k:s=>k.val) Subtype.val_injective).map'
       (MvPolynomial.aeval (fun i=>Ideal.Quotient.mk I (x i))).toLinearMap
       (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp ind))
     convert h using 1
     ext k;change Ideal.Quotient.mk I (∏ i,x i^k.val i)=MvPolynomial.aeval _
       ((MvPolynomial.basisMonomials ι K) k.val)
     simp [MvPolynomial.coe_basisMonomials,MvPolynomial.aeval_monomial,Finsupp.prod_fintype]
   have count:=li.fintype_card_le_finrank;change Fintype.card s≤ pieceRank G I (D*m) at count;simp only [s,Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ] at count;simp only [fC,PowerSeries.coeff_expand_mul,an,PowerSeries.coeff_mk]
   cases he:Fintype.card ι with
  |zero =>
     rw [PowerSeries.invOneSubPow_zero]
     by_cases mm:m=0
     · subst m; simpa [he] using count
     · simp [PowerSeries.coeff_one,mm]
  |succ r =>
     simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,PowerSeries.coeff_mk]
     rw [he,show r+1+m-1=r+m by omega] at count
     rw [Nat.choose_symm_add]
     exact_mod_cast count
 · simp [fC,PowerSeries.coeff_expand_of_not_dvd _ _ _ dvd,an]
lemma oj {K A ι:Type} [Field K] [CommRing A] [Algebra K A] [Fintype ι] (G:ℕ→ Submodule K A) [GradedRing G] (I:Ideal A) [I.IsPrime] (x:ι→ A) (w:ι→ℕ) (hw:∀ i,0< w i) (hx:∀ i,x i∈G (w i)) (generates:Algebra.adjoin K (Set.range fun i=>Ideal.Quotient.mk I (x i))=⊤):∃ (D:ℕ) (y:Fin ((Algebra.trdeg K (A⧸I)).toNat)→ A),0< D∧(∀ i,y i∈G D)∧AlgebraicIndependent K (fun i=>Ideal.Quotient.mk I (y i)):=by
 classical
 let z:=fun i=>Ideal.Quotient.mk I (x i)
 have gen:Algebra.IsAlgebraic (Algebra.adjoin K (Set.range z)) (A⧸I):=by
   rw [show Algebra.adjoin K (Set.range z)=⊤ from generates]
   exact ⟨fun a=>(isIntegral_algebraMap (x:=(⟨a,trivial⟩:(⊤:Subalgebra K (A⧸I))))).isAlgebraic⟩
 obtain ⟨s,sub,basis⟩:=exists_isTranscendenceBasis_subset (R:=K) (Set.range z);let _:Fintype s:=((Set.finite_range z).subset sub).fintype
 have card:Fintype.card s=(Algebra.trdeg K (A⧸I)).toNat:=by
   simpa using congrArg Cardinal.toNat basis.cardinalMk_eq_trdeg
 let e:=(Fintype.equivFinOfCardEq card).symm;let j (i:Fin ((Algebra.trdeg K (A⧸I)).toNat)):ι:=(sub (e i).2).choose;have je (i):z (j i)=(e i).val:=(sub (e i).2).choose_spec
 have ind:AlgebraicIndependent K (fun i=>z (j i)):=by
   simp_rw [je];exact basis.1.comp e e.injective
 let D:=∏ i,w i
 have pos:0< D:=Finset.prod_pos fun i _=>hw i
 let b:=fun i=>D / w (j i)
 have wb (i):b i*w (j i)=D :=
   Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
 have bn (i):b i≠0:=by
   intro h;have:=wb i;rw [h,zero_mul] at this;omega
 refine ⟨D,fun i=>(x (j i))^(b i),pos,?_,?_⟩
 · intro i
   have eq:b i•w (j i)=D:=by simpa [nsmul_eq_mul] using wb i
   exact eq▸SetLike.pow_mem_graded (b i) (hx (j i))
 · have h:=ind.polynomial_aeval_of_transcendental (f:=fun i=>(X:Polynomial K)^b i)
     (fun i=>Polynomial.transcendental ((X:Polynomial K)^b i) (by simpa using bn i) (by simp))
   simpa [z] using h
lemma ao.sub {H S:bo} (hh:ao H) (hs:ao S):ao (H-S):=by
 obtain ⟨u,P,hu,ep⟩:=hh;obtain ⟨v,Q,hv,eq⟩:=hs
 refine ⟨u++v,weightDen v*P - weightDen u*Q,?_,?_⟩
 · simpa only [List.mem_append,or_imp,forall_and] using And.intro hu hv
 · have hd:weightDen (u++v)=weightDen u*weightDen v:=by simp [weightDen]
   rw [hd];simp only [Polynomial.coe_mul,Polynomial.coe_sub,← ep,← eq];ring
lemma mE {K A ι:Type} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A] [Algebra.FiniteType K A] [Fintype ι] (G:ℕ→ Submodule K A) [GradedRing G] [∀ i,FiniteDimensional K (G i)] (I:Ideal A) [I.IsPrime] (hI:I.IsHomogeneous G) (x:ι→ A) (w:ι→ℕ) (hw:∀ i,0< w i) (hx:∀ i,x i∈G (w i)) (generates:Algebra.adjoin K (Set.range fun i=>Ideal.Quotient.mk I (x i))=⊤):∃ (F:QF) (a:ℚ),aD (an G I) F∧aK (ad K I) F a∧0< a:=by
 classical
 let r:=ad K I
 obtain ⟨F,a,rep,lead⟩:=g3 G r I hI (by
   intro P hp le;rcases le.eq_or_lt with same|lt
   · subst P; exact le_rfl
   · exact (bB (K:=K) inferInstance hp lt).le)
 obtain ⟨D,y,hd,hy,ind⟩:=oj G I x w hw hx generates;have cmp (i):=qc G I D hd.ne' y hy ind i
 have hfree:=ql (List.replicate r D) (fun n hn=>(List.eq_of_mem_replicate hn)▸hd)
 have wf:aK r (((1-q^D)⁻¹)^r) (((D:ℚ)⁻¹)^r):=by simpa using hfree
 let S:=fC D r hd.ne';have ps:ao S:=l5 D r hd.ne';have rf:aD S (((1-q^D)⁻¹)^r):=pO D r hd.ne'
 have rd:aD (an G I - S) (F - ((1-q^D)⁻¹)^r):=by
   unfold aD at *
   rw [map_sub,rep,rf,map_sub]
 have nn:=nK (H:=an G I - S)
   (fun n=>by rw [map_sub]; exact sub_nonneg.mpr (by simpa [S,r,ad] using cmp n))
   ((ky G I hI).sub ps) rd (lead.sub wf)
 refine ⟨F,a,rep,lead,?_⟩
 have pos:0<((D:ℚ)⁻¹)^r:=pow_pos (inv_pos.mpr (by exact_mod_cast hd)) _
 linarith
lemma i2 {K ι:Type} [Field K] [Fintype ι] (w:ι→ℕ) (hw:∀ i,0< w i) (I:Ideal (MvPolynomial ι K)) [I.IsPrime] (closed:∀ p∈I,∀ m,MvPolynomial.weightedHomogeneousComponent w m p∈I):∃ (F:QF) (a:ℚ),aD (an (MvPolynomial.weightedHomogeneousSubmodule K w) I) F∧aK (ad K I) F a∧0< a:=by
 classical
 let G:=MvPolynomial.weightedHomogeneousSubmodule K w;let _:GradedAlgebra G:=MvPolynomial.weightedGradedAlgebra K w
 let _ (n:ℕ):FiniteDimensional K (G n) :=
   Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg K w (fun i=>(hw i).ne') n)
 have hi:I.IsHomogeneous G:=by
   intro m p hp;exact MvPolynomial.weightedDecomposition.decompose'_apply K w p m▸closed p hp m
 apply mE G I hi (fun i=>MvPolynomial.X i) w hw
 · exact MvPolynomial.isWeightedHomogeneous_X K w
 · let f:=Ideal.Quotient.mkₐ K I;rw [Algebra.adjoin_range_eq_range_aeval];change (MvPolynomial.aeval (f∘MvPolynomial.X)).range=⊤;rw [← MvPolynomial.aeval_unique f];rw [AlgHom.range_eq_top];exact Ideal.Quotient.mkₐ_surjective K I
lemma aD.sub {S T:bo} {F G:QF} (s:aD S F) (t:aD T G):aD (S-T) (F-G):=by unfold aD at *; rw [map_sub,s,t,map_sub]
lemma aD.shift {S:bo} {F:QF} (h:aD S F) (n:ℕ):aD (PowerSeries.X^n*S) (q^n*F):=by
 unfold aD at *
 simp [map_mul,map_pow,fF,h]
lemma ao.bounded {S:bo} (hs:ao S):∃ d,c4 d S:=by
 obtain ⟨w,P,hw,hp⟩:=hs;let D:=weightDen w;have pos:=iD w hw
 have nu:unitProduct w≠0:=fun h=>pos.ne' (by simp [h])
 have nd:D≠0:=by
   rw [show D=_ from g1 w]
   exact mul_ne_zero (pow_ne_zero _ (by
     intro h; have:=congrArg (Polynomial.eval (0:ℚ)) h; simp at this)) nu
 let F:=GD.poly P / GD.poly D
 refine ⟨w.length,F,P.eval 1*((unitProduct w).eval 1)⁻¹,?_,?_⟩
 · unfold aD F;rw [map_div₀,fH,fH,div_eq_iff]
   · rw [← map_mul,mul_comm S]; exact congrArg dt hp.symm
   · exact (map_ne_zero_iff dt (IsFractionRing.injective bo f0)).mpr
       (by simpa using nd)
 · have e:(1-q)^w.length*F=GD.poly P*(GD.poly (unitProduct w))⁻¹:=by
     unfold F D;rw [g1];simp only [map_mul,map_pow,map_sub,map_one,RatFunc.algebraMap_X];field_simp [gT,RatFunc.algebraMap_ne_zero nu]
   unfold aK;rw [e];exact (b3.ofPoly P).mul ((b3.ofPoly _).inv pos.ne')
def br {A:Type*} [CommRing A] (T:Submonoid A) (I:Ideal A):ℕ∞ :=
 Module.length (Localization T) (LocalizedModule T (A⧸I))
lemma j9 {A:Type*} [CommRing A] (T:Submonoid A) (I:Ideal A) (x:A):br T I=br T (I.colon {x})+br T (I⊔Ideal.span {x}):=by
 let C:=I.colon {x};let J:=I⊔Ideal.span {x};let m:=I.mkQ.comp (LinearMap.mulRight A x)
 have ker:m.ker=C:=by
   ext z;change I.mkQ (z*x)=0↔ z∈I.colon {x};rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_colon_singleton,smul_eq_mul]
 let f:=C.liftQ m ker.ge;let g:=(Ideal.Quotient.factorₐ A (show I≤ J from le_sup_left)).toLinearMap
 have inj:Function.Injective f:=by
   apply LinearMap.ker_eq_bot.mp;exact Submodule.ker_liftQ_eq_bot _ _ _ ker.le
 have surj:Function.Surjective g:=Ideal.Quotient.factor_surjective (show I≤ J from le_sup_left)
 have ex:Function.Exact f g:=by
   intro z;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective z;constructor
   · intro hr;have mem:r∈J:=Ideal.Quotient.eq_zero_iff_mem.mp hr;obtain ⟨b,hb,y,hy,e⟩:=Submodule.mem_sup.mp mem;obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton'.mp hy
     refine ⟨Ideal.Quotient.mk C a,?_⟩
     change Ideal.Quotient.mk I (a*x)=Ideal.Quotient.mk I r;rw [← e,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,zero_add]
   · rintro ⟨y,e⟩
     obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective y;rw [← e];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩))
 exact Module.length_eq_add_of_exact (LocalizedModule.map T f) (LocalizedModule.map T g)
   (LocalizedModule.map_injective T f inj) (LocalizedModule.map_surjective T g surj)
   (LocalizedModule.map_exact T f g ex)
lemma k3 {A:Type*} [CommRing A] (T:Submonoid A) (I:Ideal A):br T I=Module.length (Localization T) (Localization T⧸I.map (algebraMap A (Localization T))):=by
 let S:=Localization T;let m:=Algebra.linearMap A S;let J:=I.localized' S T m
 have eq:J=I.map (algebraMap A S):=by
   unfold J m;rw [Ideal.map,Ideal.span,Submodule.localized'_eq_span,Algebra.coe_linearMap]
 let f:=I.toLocalizedQuotient' S T m;have:=IsLocalization.linearMap_compatibleSMul T
 let e:(S⧸J) ≃ₗ[S] LocalizedModule T (A⧸I) :=
   (IsLocalizedModule.linearEquiv T f (LocalizedModule.mkLinearMap _ _)).restrictScalars S
 exact e.symm.length_eq.trans (Submodule.quotEquivOfEq _ _ eq).length_eq
lemma iM {A:Type*} [CommRing A] (P:Ideal A) [P.IsPrime]:br P.primeCompl P=1:=by
 rw [k3,Module.length_eq_one_iff,isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def,
   IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
 infer_instance
lemma dB {A:Type*} [CommRing A] {P Q:Ideal A} [P.IsPrime] (out:¬Q≤ P):br P.primeCompl Q=0:=by
 obtain ⟨x,hx,nx⟩:=SetLike.not_le_iff_exists.mp out
 have sub:Subsingleton (LocalizedModule P.primeCompl (A⧸Q)):=by
   apply LocalizedModule.subsingleton_iff.mpr;intro a
   refine ⟨x,nx,?_⟩
   change Ideal.Quotient.mk Q x*a=0;rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_mul]
 exact Module.length_eq_zero
def fk {K A ι:Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι] (G:ι→ Submodule K A) [GradedRing G] (I:Ideal A) (L:List (ι × Ideal A)):Prop :=
     (∀ p∈L,I≤ p.2∧p.2.IsHomogeneous G∧p.2.IsPrime) ∧
     (∀ i,pieceRank G I i=(L.map (fun p=>pieceRank G p.2 (i-p.1))).sum) ∧
     ∀ T:Submonoid A,br T I=(L.map (fun p=>br T p.2)).sum
lemma qv {K A ι:Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι] [IsNoetherianRing A] (G:ι→ Submodule K A) [GradedRing G] [∀ i,FiniteDimensional K (G i)] (I:Ideal A) (hi:I.IsHomogeneous G):∃ L,fk G I L:=by
 refine fy G (fun J=>∃ L,fk G J L) ?_ ?_ ?_ I hi
 · refine ⟨[],by simp,?_,?_⟩
   · intro i
     have top:bM G ⊤ i=⊤:=top_unique fun _ _=>trivial
     have e:=(Submodule.quotEquivOfEq _ _ top).finrank_eq;have dim:=(⊤:Submodule K (G i)).finrank_quotient_add_finrank;rw [finrank_top] at dim
     exact e.trans (by simp; omega)
   · intro T;let _:Subsingleton (A⧸(⊤:Ideal A)):=Submodule.Quotient.subsingleton_iff.mpr rfl;exact Module.length_eq_zero
 · intro P hp prime
   exact ⟨[(0,P)],by simpa using And.intro hp prime,by simp,by simp⟩
 · intro I j x hI hx hJ hC;obtain ⟨U,pu,gu,lu⟩:=hJ;obtain ⟨V,pv,gv,lv⟩:=hC
   let shift:ι × Ideal A→ ι × Ideal A:=fun p=>(j+p.1,p.2)
   refine ⟨U ++ V.map shift,?_,?_,?_⟩
   · intro p h;rcases List.mem_append.mp h with u|v
     · obtain ⟨le,hp⟩:=pu p u;exact ⟨le_sup_left.trans le,hp⟩
     · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp v;obtain ⟨le,hp⟩:=pv q hq
       exact ⟨fun z hz=>le (Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hz)),hp⟩
   · intro i;have e:=kO G hI (i-j) hx;rw [sub_add_cancel,gu,gv] at e
     simpa only [List.map_append,List.map_map,List.sum_append,Function.comp_def,shift,
       sub_add_eq_sub_sub] using e.symm
   · intro T;rw [j9 T I x,lu,lv];simp [shift,Function.comp_def,add_comm]
lemma fk.multiplicity {K A ι:Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι] [DecidableEq (Ideal A)] {G:ι→ Submodule K A} [GradedRing G] {I P:Ideal A} [P.IsPrime] {L:List (ι × Ideal A)} (hL:fk G I L) (hp:I.IsMinimalPrime P):br P.primeCompl I=((L.filter (fun q=>q.2=P)).length:ℕ∞):=by
 obtain ⟨le,ranks,lengths⟩:=hL;rw [lengths];have term (q) (hq:q∈L) :
     br P.primeCompl q.2=if q.2=P then 1 else 0:=by
   by_cases eq:q.2=P
   · simp [eq,iM]
   · rw [if_neg eq];apply dB;intro below;obtain ⟨inc,_,prime⟩:=le q hq;exact eq (below.antisymm (hp.2 ⟨prime,inc⟩ below))
 clear lengths ranks le
 induction L with
|nil=>simp
|cons q qs ih =>
   have e:=term q (by simp)
   have t:=ih (fun p h=>term p (by simp [h]))
   by_cases eq:q.2=P <;> simp_all [add_comm]
end
end OMA.S_arxiv_2608_17378.GD
namespace OMA.S_arxiv_2608_17378.SW
open Matrix
noncomputable section
abbrev a1 (d:ℕ):=FractionRing (MvPolynomial (Fin d) ℚ)
lemma mW (K A:Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]:Algebra.trdeg K (FractionRing A)=Algebra.trdeg K A:=by
 rw [← trdeg_add_eq K A,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic
   (FractionRing A) (nonZeroDivisors A)),add_zero]
lemma iC (d:ℕ):Algebra.trdeg ℚ (a1 d)=d:=by
 let A:=MvPolynomial (Fin d) ℚ
 rw [← trdeg_add_eq ℚ A (A:=a1 d),trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic
   (a1 d) (nonZeroDivisors A)),add_zero]
 simp [A,MvPolynomial.trdeg_of_isDomain]
def bk {K A B:Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ:A →ₐ[K] B):ℕ :=
 (Algebra.trdeg K φ.range).toNat
lemma k5 {K A B:Type} [Field K] [CommRing A] [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B] (φ:A →ₐ[K] B):(RingHom.ker φ.toRingHom).IsPrime :=
 RingHom.ker_isPrime _
lemma jd {ι:Type} {d:ℕ} (φ:MvPolynomial ι ℚ →ₐ[ℚ] a1 d):bk φ≤ d:=by
 have h:=trdeg_le_of_injective φ.range.val Subtype.val_injective;rw [iC] at h
 simpa [bk] using Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0
lemma lB {ι B:Type} [Fintype ι] [CommRing B] [Algebra ℚ B] (φ:MvPolynomial ι ℚ →ₐ[ℚ] B):bk φ≤ Fintype.card ι:=by
 have h:=trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective;rw [MvPolynomial.trdeg_of_isDomain] at h
 simpa [bk] using Cardinal.toNat_le_toNat h (by simp)
lemma jO (K A:Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]:Algebra.trdeg K (Polynomial A)=Algebra.trdeg K A+1:=by rw [← trdeg_add_eq K A,Polynomial.trdeg_of_isDomain]
lemma ot {K A B:Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B] [Algebra K B] (ψ:B →ₐ[K] Polynomial A) (fin:Algebra.trdeg K A< Cardinal.aleph0):bk ψ≤(Algebra.trdeg K A).toNat+1:=by
 have h:=trdeg_le_of_injective ψ.range.val Subtype.val_injective;rw [jO] at h
 simpa [bk,Cardinal.toNat_add fin Cardinal.one_lt_aleph0] using
   Cardinal.toNat_le_toNat h (Cardinal.add_lt_aleph0 fin Cardinal.one_lt_aleph0)
lemma oE {K A B:Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] (ψ:B →ₐ[K] Polynomial A) (e:Polynomial A →ₐ[K] A) (onto:Function.Surjective (e.comp ψ)) (lost:∃ p,e (ψ p)=0∧ψ p≠0) (fin:Algebra.trdeg K A< Cardinal.aleph0):bk ψ=(Algebra.trdeg K A).toNat+1:=by
 let f:=e.comp ψ.range.val
 have surj:Function.Surjective f:=by
   intro a;obtain ⟨p,hp⟩:=onto a;exact ⟨ψ.rangeRestrict p,hp⟩
 have ni:¬Function.Injective f:=by
   intro inj;obtain ⟨p,hp,hn⟩:=lost;apply hn
   have eq:ψ.rangeRestrict p=0:=inj (by rw [map_zero]; exact hp)
   exact congrArg Subtype.val eq
 have finite:Algebra.trdeg K ψ.range< Cardinal.aleph0:=by
   apply (trdeg_le_of_injective ψ.range.val Subtype.val_injective).trans_lt;rw [jO];exact Cardinal.add_lt_aleph0 fin Cardinal.one_lt_aleph0
 have lower:=(Cardinal.toNat_lt_iff_lt_of_lt_aleph0 fin finite).mpr
   (GD.dR f surj ni finite)
 exact (ot ψ fin).antisymm lower
abbrev Sq (n:ℕ) (R:Type):=Matrix (Fin n) (Fin n) R
abbrev aj (n:ℕ):={ij:Fin n × Fin n // ij.1< ij.2}
def ko {n:ℕ} {R:Type} [CommRing R] (G:Sq n R) (i j:Fin n):Sq n (Polynomial R) :=
 G.map Polynomial.C*Matrix.transvection i j Polynomial.X
def ap {n:ℕ} (u:Perm n) (wrd:List (Fin (n-1))):List (Fin (n-1) × Bool) :=
 (wrd.reverse.foldl (fun (z,acc) i =>
   let (a,b):=adjacentPositions i
   if z b< z a then (z*Equiv.swap a b,(i,true) :: acc)
   else (z,(i,false) :: acc)) (u,[])).2
def ar {n:ℕ} (w:Perm n):List (Fin (n-1)):=by
 classical
 exact if h:∃ q,IsReducedWordFor q w then h.choose else []
def parameter (d j:ℕ):a1 d :=
 if h:j< d then algebraMap _ _ (MvPolynomial.X (⟨j,h⟩:Fin d):MvPolynomial (Fin d) ℚ)
 else 0
def al {n d:ℕ} (steps:List (Fin (n-1) × Bool)) (offset:ℕ):Sq n (a1 d) × ℕ :=
 steps.foldl (fun (A,k) (i,take) =>
   let (a,b):=adjacentPositions i
   if take then (A.submatrix id (Equiv.swap a b),k)
   else (A.updateCol a (fun r=>A r a+parameter d k*A r b),k+1)) (1,offset)
def c0 {n:ℕ} {R:Type} [Field R] (w:Perm n) (A:Sq n R):Sq n R :=
 let cols:=(List.finRange n).foldl (fun (M:Sq n R) j =>
   let T:=(List.finRange n).foldl (fun (N:Sq n R) k =>
     if k< j then N.updateCol j (fun r=>N r j - N (w k) j*N r k) else N) M
   T.updateCol j (fun r=>T r j / T (w j) j)) A
 cols.submatrix id w.symm
def aF {n:ℕ} (d:ℕ) (w:Perm n) (offset:ℕ):Sq n (a1 d) :=
 let pairs:=(List.finRange n).flatMap (fun i=>(List.finRange n).map (fun j=>(i,j)))
 (pairs.foldl (fun (M,k) (i,j) =>
   if i< j∧w.symm i< w.symm j then (M+Matrix.single i j (parameter d k),k+1)
   else (M,k)) ((1:Sq n (a1 d)),offset)).1
def af {n:ℕ} (u v w:Perm n):ℕ :=
 Fintype.card (aj n)+inversionLength w - (inversionLength u+inversionLength v)
def aE {n:ℕ} (u v w:Perm n):Sq n (a1 (af u v w)) :=
 let word:=ar w;let (A,k):=al (d:=af u v w) (ap v word) 0;let (B,l):=al (d:=af u v w) (ap u word) k
 c0 w A*aF _ w l*(c0 w B)⁻¹
def aq {n:ℕ} (u v w:Perm n):MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 (af u v w) :=
 MvPolynomial.aeval (fun p=>aE u v w p.1.1 p.1.2)
def aW {n:ℕ} (u v w:Perm n):ℕ :=
 Fintype.card (aj n) - bk (aq u v w)
lemma pR {n:ℕ} (u v w:Perm n) (nonnegative:inversionLength u+inversionLength v≤ Fintype.card (aj n)+inversionLength w):inversionLength u+inversionLength v≤ aW u v w+inversionLength w:=by
 have arith (s m w k:ℕ) (h:s≤ m+w) (b:k≤ m+w-s):s≤ m-k+w:=by omega
 exact arith _ _ _ _ nonnegative (jd (aq u v w))
lemma cE {n:ℕ} (u:Perm n):inversionLength u≤ Fintype.card (aj n):=by unfold inversionLength aj;rw [Fintype.card_subtype];apply Finset.card_le_card;intro p hp;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.1⟩
lemma kk {n:ℕ} (u v w:Perm n) (hu:inversionLength u≤ inversionLength w):inversionLength u+inversionLength v≤ aW u v w+inversionLength w :=
 pR u v w (by have:=cE v; omega)
section Generation
variable {n:ℕ} {R:Type} [CommRing R]
def bK (n:ℕ) (R:Type) [CommRing R]:Submonoid (Sq n R) :=
 Submonoid.closure {A|∃ (i j:Fin n) (c:R),i.val+1=j.val∧A=Matrix.transvection i j c}
lemma lM {i j k:Fin n} (h:i< j) (h':j< k) (c:R):transvection i j c*transvection j k 1*transvection i j (-c)*transvection j k (-1)=transvection i k c:=by
 have ji:=h.ne';have kj:=h'.ne';have ki:=(h.trans h').ne'
 simp only [Matrix.transvection,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
   Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ ji,
   Matrix.single_mul_single_of_ne _ _ _ _ kj,Matrix.single_mul_single_of_ne _ _ _ _ ki,
   mul_one,add_zero,mul_neg,neg_mul,← Matrix.single_neg]
 abel
lemma dP (i j:Fin n) (h:i< j) (c:R):transvection i j c∈bK n R:=by
 by_cases hn:i.val+1=j.val
 · exact Submonoid.subset_closure ⟨i,j,c,hn,rfl⟩
 let k:Fin n:=⟨j.val-1,by omega⟩
 have hik:i< k:=by change i.val< j.val-1; omega
 have hkj:k< j:=by change j.val-1< j.val; omega
 have step (b:R):transvection k j b∈bK n R:=by
   exact Submonoid.subset_closure ⟨k,j,b,by change j.val-1+1=j.val; omega,rfl⟩
 rw [← lM hik hkj];apply Submonoid.mul_mem _ _ (step _);apply Submonoid.mul_mem _ _ (dP i k hik _);exact Submonoid.mul_mem _ (dP i k hik _) (step _)
termination_by j.val
def dh (A:Sq n R):Finset (Fin n × Fin n):=by
 classical
 exact Finset.univ.filter fun p=>p.1< p.2∧A p.1 p.2≠0
def a9 (A:Sq n R):Prop :=
 (∀ i,A i i=1)∧∀ i j,j< i→ A i j=0
lemma bF (A:Sq n R) (hA:a9 A):A∈bK n R:=by
 classical
 by_cases nz:(dh A).Nonempty
 · obtain ⟨⟨i,j⟩,hij,least⟩:=(dh A).exists_min_image Prod.snd nz
   obtain ⟨lt,ne⟩:i< j∧A i j≠0:=by simpa [dh] using hij
   have pivot (r:Fin n) (hr:r≠i):A r i=0:=by
     rcases lt_or_gt_of_ne hr with h|h
     · by_contra hn
       exact (not_le_of_gt lt) (least (r,i) (by simp [dh,h,hn]))
     · exact hA.2 _ _ h
   let B:=A*transvection i j (-A i j)
   have erase:B i j=0:=by simp [B,hA.1]
   have other (r s:Fin n) (h:(r,s)≠(i,j)):B r s=A r s:=by
     by_cases hs:s=j
     · subst s
       have hr:r≠i:=fun e=>h (by simp [e])
       simp [B,pivot r hr]
     · exact mul_transvection_apply_of_ne _ _ _ _ hs _ _
   have good:a9 B:=by
     constructor
     · intro r;rw [other,hA.1]
       exact fun e=>lt.ne ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
     · intro r s hs;rw [other,hA.2 _ _ hs]
       rintro ⟨⟩
       exact lt.asymm hs
   have mem:B∈bK n R:=bF B good
   have undo:B*transvection i j (A i j)=A:=by
     rw [show B=A*transvection i j (-A i j) from rfl,Matrix.mul_assoc,
       transvection_mul_transvection_same _ _ lt.ne,neg_add_cancel,transvection_zero,Matrix.mul_one]
   rw [← undo];exact Submonoid.mul_mem _ mem (dP i j lt _)
 · have eq:A=1:=by
     ext i j;rcases lt_trichotomy i j with h|h|h
     · have:A i j=0:=by
         by_contra he
         exact nz ⟨(i,j),by simp [dh,h,he]⟩
       simp [h.ne,this]
     · subst j; simp [hA.1]
     · simp [h.ne',hA.2 _ _ h]
   rw [eq];exact Submonoid.one_mem _
termination_by (dh A).card
decreasing_by
 apply Finset.card_lt_card
 have ss:dh B ⊆ dh A:=by
   rintro ⟨r,s⟩ hp
   obtain ⟨h,hb⟩:r< s∧B r s≠0:=by simpa [dh] using hp
   have nd:(r,s)≠(i,j):=by rintro ⟨⟩; exact hb erase
   simpa [dh,h,← other r s nd] using hb
 exact (Finset.ssubset_iff_of_subset ss).mpr ⟨(i,j),hij,by simp [dh,erase]⟩
lemma eD {A:Sq n R} (ha:A∈bK n R):∃ B∈bK n R,A*B=1:=by
 induction ha using Submonoid.closure_induction with
|mem x hx =>
   obtain ⟨i,j,c,hn,rfl⟩:=hx
   have lt:i< j:=by change i.val< j.val; omega
   exact ⟨_,dP i j lt (-c),by
     rw [transvection_mul_transvection_same _ _ lt.ne,add_neg_cancel,transvection_zero]⟩
|one=>exact ⟨1,Submonoid.one_mem _,one_mul _⟩
|mul x y _ _ hx hy =>
   obtain ⟨a,ha,ea⟩:=hx;obtain ⟨b,hb,eb⟩:=hy
   exact ⟨b*a,Submonoid.mul_mem _ hb ha,by
     rw [← Matrix.mul_assoc _ b,Matrix.mul_assoc x y b,eb,Matrix.mul_one,ea]⟩
lemma mb (Z:Set (Sq n R)) (inside:∃ A∈Z,a9 A) (outside:∃ B∉Z,a9 B):∃ A∈Z,∃ (i j:Fin n) (c:R),i.val+1=j.val∧A*transvection i j c∉Z:=by
 by_contra! h
 have stable {B:Sq n R} (hb:B∈bK n R):∀ A∈Z,A*B∈Z:=by
   induction hb using Submonoid.closure_induction with
  |mem x hx =>
     obtain ⟨i,j,c,hn,rfl⟩:=hx
     exact fun A ha=>h A ha i j c hn
  |one=>simp
  |mul x y _ _ hx hy =>
     intro A ha;rw [← Matrix.mul_assoc];exact hy _ (hx A ha)
 obtain ⟨A,ha,ua⟩:=inside;obtain ⟨B,hb,ub⟩:=outside;obtain ⟨C,hc,eq⟩:=eD (bF A ua);have he:(1:Sq n R)∈Z:=eq▸stable hc A ha
 exact hb (by simpa using stable (bF B ub) 1 he)
end Generation
section ClosedSweep
variable {n:ℕ} {K A:Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
def a2 {B:Type} [Zero B] [One B] (x:aj n→ B):Sq n B :=
 fun i j=>if h:i< j then x ⟨(i,j),h⟩ else if i=j then 1 else 0
def entries {B:Type} (G:Sq n B) (p:aj n):B:=G p.1.1 p.1.2
lemma aG {B:Type} [CommRing B] (G:Sq n B) (hG:a9 G):a2 (entries G)=G:=by
 ext i j;rcases lt_trichotomy i j with h|h|h
 · simp [a2,entries,h]
 · subst j; simp [a2,hG.1]
 · simp [a2,h.asymm,h.ne',hG.2 _ _ h]
lemma a9.transvection {B:Type} [CommRing B] {G:Sq n B} (hG:a9 G) {i j:Fin n} (hij:i< j) (c:B):a9 (G*Matrix.transvection i j c):=by
 constructor
 · intro r
   by_cases hr:r=j
   · subst r; simp [hG.1,hG.2 _ _ hij]
   · simp [mul_transvection_apply_of_ne _ _ _ _ hr,hG.1]
 · intro r s hsr
   by_cases hs:s=j
   · subst s; simp [hG.2 _ _ hsr,hG.2 _ _ (hij.trans hsr)]
   · simp [mul_transvection_apply_of_ne _ _ _ _ hs,hG.2 _ _ hsr]
def bg (φ:MvPolynomial (aj n) K →ₐ[K] A) (i j:Fin n):MvPolynomial (aj n) K →ₐ[K] Polynomial A :=
 MvPolynomial.aeval (entries (ko (a2 (fun p=>φ (MvPolynomial.X p))) i j))
omit [IsDomain A] in
lemma ic {B:Type} [CommRing B] [Algebra K B] (φ:MvPolynomial (aj n) K →ₐ[K] A) (η:A →ₐ[K] B) (c:B) (i j:Fin n):(Polynomial.aevalTower η c).comp (bg φ i j)=MvPolynomial.aeval (entries (a2 (fun p=>η (φ (MvPolynomial.X p)))*Matrix.transvection i j c)):=by
 ext p;simp only [AlgHom.comp_apply,bg,MvPolynomial.aeval_X,entries,ko]
 by_cases h:p.1.2=j
 · simp [h,a2,apply_dite η,apply_ite η]
   split <;> simp [mul_comm]
 · simp [Matrix.mul_transvection_apply_of_ne _ _ _ _ h,a2,p.2]
def eZ (φ:MvPolynomial (aj n) K →ₐ[K] A):Set (Sq n K) :=
 {G|a9 G∧∃ η:A →ₐ[K] K,∀ p:aj n,η (φ (MvPolynomial.X p))=entries G p}
lemma lT (φ:MvPolynomial (aj n) K →ₐ[K] A) (surj:Function.Surjective φ) (inside:(eZ φ).Nonempty) (outside:∃ G∉eZ φ,a9 G):∃ i j:Fin n,i.val+1=j.val∧bk (bg φ i j)=(Algebra.trdeg K A).toNat+1:=by
 classical
 obtain ⟨U,hu⟩:=inside
 obtain ⟨G,⟨upper,η,hη⟩,i,j,c,adj,moves⟩ :=
   mb (eZ φ) ⟨U,hu,hu.1⟩ outside
 refine ⟨i,j,adj,?_⟩
 let ψ:=bg φ i j;let e:=Polynomial.aevalTower (AlgHom.id K A) (0:A)
 have atZero:e.comp ψ=φ:=by
   rw [show e.comp ψ=_ from ic φ (AlgHom.id K A) 0 i j];ext p;simp [entries,a2,p.2]
 have atPoint:(Polynomial.aevalTower η c).comp ψ =
     MvPolynomial.aeval (entries (G*Matrix.transvection i j c)):=by
   rw [show (Polynomial.aevalTower η c).comp ψ=_ from ic φ η c i j];simp_rw [hη];rw [aG G upper]
 have finite:Algebra.trdeg K A< Cardinal.aleph0:=by
   apply (trdeg_le_of_surjective φ surj).trans_lt;rw [MvPolynomial.trdeg_of_isDomain];simp
 apply oE ψ e (atZero▸surj) _ finite
 by_contra! h
 let g:=MvPolynomial.aeval (R:=K) (entries (G*Matrix.transvection i j c))
 have liftable:RingHom.ker φ.toRingHom≤ RingHom.ker g.toRingHom:=by
   intro p hp;change g p=0
   have old:e (ψ p)=0:=by change (e.comp ψ) p=0; rw [atZero]; exact hp
   change MvPolynomial.aeval _ p=0;rw [← atPoint,AlgHom.comp_apply,h p old,map_zero]
 apply moves
 have lt:i< j:=by change i.val< j.val; omega
 refine ⟨upper.transvection lt c,AlgHom.liftOfSurjective φ surj g liftable,?_⟩
 intro p;simp [g]
end ClosedSweep
def bE {ι:Type} {d:ℕ} (φ:MvPolynomial ι ℚ →ₐ[ℚ] a1 d):ℕ :=
 Module.finrank (IntermediateField.adjoin ℚ (φ.range:Set (a1 d))) (a1 d)
open scoped IntermediateField.algebraAdjoinAdjoin
lemma cR {K L:Type} [Field K] [Field L] [Algebra K L] (S:Set L):Algebra.trdeg K (IntermediateField.adjoin K S)=Algebra.trdeg K (Algebra.adjoin K S):=by
 rw [← trdeg_add_eq K (Algebra.adjoin K S),trdeg_eq_zero_iff.mpr
   (inferInstance:Algebra.IsAlgebraic (Algebra.adjoin K S) (IntermediateField.adjoin K S)),add_zero]
lemma mJ {K L:Type} [Field K] [Field L] [Algebra K L] [Algebra.EssFiniteType K L] (E:IntermediateField K L) (d:ℕ) (hL:Algebra.trdeg K L=d):0< Module.finrank E L↔(Algebra.trdeg K E).toNat=d:=by
 have tower:=trdeg_add_eq K E (A:=L);rw [hL] at tower
 have fin₁:Algebra.trdeg K E< Cardinal.aleph0:=by
   exact (le_self_add.trans_eq tower).trans_lt Cardinal.natCast_lt_aleph0
 have fin₂:Algebra.trdeg E L< Cardinal.aleph0:=by
   exact (le_add_self.trans_eq tower).trans_lt Cardinal.natCast_lt_aleph0
 have dims:=congrArg Cardinal.toNat tower;rw [Cardinal.toNat_add fin₁ fin₂,Cardinal.toNat_natCast] at dims;constructor
 · intro h;have:=Module.finite_of_finrank_pos h;rw [trdeg_eq_zero_iff.mpr (inferInstance:Algebra.IsAlgebraic E L)] at dims
   simpa using dims
 · intro h
   have z:(Algebra.trdeg E L).toNat=0:=by omega
   have zero:=Cardinal.cast_toNat_of_lt_aleph0 fin₂;rw [z,Nat.cast_zero] at zero;have:=trdeg_eq_zero_iff.mp zero.symm;have:=Algebra.EssFiniteType.of_comp K E L;have:=Algebra.finite_of_essFiniteType_of_isAlgebraic (F:=E) (E:=L);exact Module.finrank_pos
lemma e3 {ι:Type} {d:ℕ} (φ:MvPolynomial ι ℚ →ₐ[ℚ] a1 d):0< bE φ↔ bk φ=d:=by
 let _:Algebra.EssFiniteType (MvPolynomial (Fin d) ℚ) (a1 d) :=
   Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (MvPolynomial (Fin d) ℚ))
 let _:Algebra.EssFiniteType ℚ (a1 d) :=
   Algebra.EssFiniteType.comp ℚ (MvPolynomial (Fin d) ℚ) _
 unfold bE bk;rw [mJ _ d (iC d),cR,Algebra.adjoin_eq]
lemma km {n:ℕ} (u v w:Perm n) (hu:inversionLength u≤ inversionLength w):0< bE (aq u v w)↔ aW u v w+inversionLength w=inversionLength u+inversionLength v:=by
 rw [e3]
 have arith (m l s k:ℕ) (b:k≤ m) (h:s≤ m+l):(k=m+l-s↔ m-k+l=s):=by omega
 exact arith _ _ _ _ (lB (aq u v w)) (by have:=cE v; omega)
def aI {n:ℕ} (f:Fin n→ℤ) (p:aj n):ℕ:=(f p.1.2 - f p.1.1).toNat
lemma bt {n:ℕ} {f:Fin n→ℤ} (hf:StrictMono f) (p:aj n):0< aI f p:=by have:=hf p.2;unfold aI;omega
lemma g6 {n d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (w:aj n→ℕ) (hw:∀ i,0< w i):let G:=MvPolynomial.weightedHomogeneousSubmodule ℚ w
   let _:=MvPolynomial.weightedGradedAlgebra ℚ w;let P:=((RingHom.ker φ.toRingHom).homogeneousCore G).toIdeal
   ∃ a:ℚ,0< a∧∃ F,GD.aD (GD.an G P) F ∧
     GD.aK (GD.ad ℚ P) F a:=by
 classical
 let G:=MvPolynomial.weightedHomogeneousSubmodule ℚ w;let _:=MvPolynomial.weightedGradedAlgebra ℚ w;let P:=((RingHom.ker φ.toRingHom).homogeneousCore G);have _:P.toIdeal.IsPrime:=(k5 φ).homogeneousCore;obtain ⟨F,a,rep,lead,pos⟩:=GD.i2 w hw P.toIdeal
   (fun p hp m=>MvPolynomial.weightedHomogeneousComponent_mem_of_mem ℚ w P.isHomogeneous hp m)
 exact ⟨a,pos,F,rep,lead⟩
def dk {n d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (w:aj n→ℕ) (hw:∀ i,0< w i):ℚ:=(g6 φ w hw).choose
lemma mr {n d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (w:aj n→ℕ) (hw:∀ i,0< w i):0< dk φ w hw :=
 (g6 φ w hw).choose_spec.1
lemma cS {n d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (w:aj n→ℕ) (hw:∀ i,0< w i) (closed:∀ p∈RingHom.ker φ.toRingHom,∀ m,MvPolynomial.weightedHomogeneousComponent w m p∈RingHom.ker φ.toRingHom):let G:=MvPolynomial.weightedHomogeneousSubmodule ℚ w
   let P:=RingHom.ker φ.toRingHom
   ∃ F,GD.aD (GD.an G P) F ∧
     GD.aK (GD.ad ℚ P) F (dk φ w hw):=by
 let G:=MvPolynomial.weightedHomogeneousSubmodule ℚ w;let _:=MvPolynomial.weightedGradedAlgebra ℚ w;let P:=RingHom.ker φ.toRingHom
 have hp:P.IsHomogeneous G:=by
   intro m p h;exact MvPolynomial.weightedDecomposition.decompose'_apply ℚ w p m▸closed p h m
 have spec:=(g6 φ w hw).choose_spec.2
 change ∃ F,GD.aD (GD.an G (P.homogeneousCore G).toIdeal) F ∧
   GD.aK (GD.ad ℚ (P.homogeneousCore G).toIdeal) F (dk φ w hw)
   at spec
 rw [hp.toIdeal_homogeneousCore_eq_self] at spec;exact spec
def c2 {n:ℕ} (below:Perm n→ Perm n→ Prop) (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n):ℚ:=by
 classical
 let φ:=aq u v w
 exact if below u w∧below v w then
   (∏ i:aj n,(aI f i:ℚ))*dk φ _ (bt hf)*bE φ else 0
lemma qE {n:ℕ} (below:Perm n→ Perm n→ Prop) (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n):0≤ c2 below f hf u v w:=by
 classical
 unfold c2;dsimp only
 split
 · have a:=mr (aq u v w) _ (bt hf);positivity
 · exact le_rfl
lemma n3 {n:ℕ} (below:Perm n→ Perm n→ Prop) (len:∀ a b,below a b→ inversionLength a≤ inversionLength b) (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n):0< c2 below f hf u v w↔ below u w∧below v w∧aW u v w+inversionLength w=inversionLength u+inversionLength v:=by
 classical
 by_cases inside:below u w∧below v w
 · have hp:0<∏ i:aj n,(aI f i:ℚ) :=
     Finset.prod_pos fun i _=>by exact_mod_cast bt hf i
   have h:=mul_pos hp (mr (aq u v w) _ (bt hf));rw [c2,if_pos inside,mul_pos_iff_of_pos_left h,Nat.cast_pos];simp only [inside.1,inside.2,true_and];exact km u v w (len _ _ inside.1)
 · simp [c2,inside];tauto
lemma l8 {n:ℕ} (below:Perm n→ Perm n→ Prop) (len:∀ a b,below a b→ inversionLength a≤ inversionLength b) (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n) (no:¬(below u w∧below v w∧aW u v w+inversionLength w=inversionLength u+inversionLength v)):c2 below f hf u v w=0 :=
 (le_of_not_gt (no∘(n3 below len f hf u v w).mp)).antisymm (qE below f hf u v w)
end
end OMA.S_arxiv_2608_17378.SW
namespace OMA.S_arxiv_2608_17378.SS
open MvPolynomial GD
noncomputable section
abbrev ak (K ι κ:Type*) [CommSemiring K]:=MvPolynomial (ι ⊕ κ) K
abbrev iT (K ι:Type*) [CommSemiring K]:=MvPolynomial ι K
abbrev fB:=Lex (ℤ × ℤ)
variable {K ι κ:Type*} [Field K]
def pDeg:ι ⊕ κ→ℕ:=Sum.elim (fun _=>0) (fun _=>1)
def aA (C:ℕ) (w:ι→ℕ) (μ:κ→ℤ):ι ⊕ κ→ℕ :=
 Sum.elim w (fun k=>((C:ℤ)+μ k).toNat)
lemma c8 {C:ℕ} {w:ι→ℕ} {μ:κ→ℤ} (hw:∀ i,0< w i) (hC:∀ k,0<(C:ℤ)+μ k):∀ x,0< aA C w μ x
|.inl i=>hw i
|.inr k=>by change 0<((C:ℤ)+μ k).toNat; have:=hC k; omega
def e9 (v:ι ⊕ κ→ℕ) (x:ι ⊕ κ):fB:=toLex ((pDeg x:ℤ),(v x:ℤ))
abbrev be (K:Type*) [Field K] (v:ι ⊕ κ→ℕ) :=
 weightedHomogeneousSubmodule K (e9 v)
local instance biGrading (v:ι ⊕ κ→ℕ):GradedAlgebra (be K v) :=
 weightedGradedAlgebra K (e9 v)
def am (v:ι ⊕ κ→ℕ) (I:Ideal (ak K ι κ)):Prop :=
 I.IsHomogeneous (be K v)
lemma eo (v:ι ⊕ κ→ℕ) (m:(ι ⊕ κ) →₀ ℕ):Finsupp.weight (e9 v) m=toLex ((Finsupp.weight pDeg m:ℤ),(Finsupp.weight v m:ℤ)):=by
 induction m using Finsupp.induction_linear with
|zero=>simp; rfl
|add x y hx hy =>
   simp only [map_add,hx,hy,Nat.cast_add];rfl
|single i n =>
   simp only [Finsupp.weight_single,nsmul_eq_mul,Nat.cast_mul];change ((n•((pDeg i:ℤ),(v i:ℤ))):ℤ × ℤ)=_
   simp; rfl
lemma dj {v:ι ⊕ κ→ℕ} {p:ak K ι κ} {j:fB}:p∈be K v j↔∀ m∈p.support,(Finsupp.weight pDeg m:ℤ)=(ofLex j).1∧(Finsupp.weight v m:ℤ)=(ofLex j).2:=by
 simp only [be,mem_weightedHomogeneousSubmodule,IsWeightedHomogeneous,
   mem_support_iff,eo]
 constructor
 · intro h m hm
   exact ⟨congrArg (fun t:fB=>(ofLex t).1) (h hm),
     congrArg (fun t:fB=>(ofLex t).2) (h hm)⟩
 · intro h m hm;exact Prod.ext (h m hm).1 (h m hm).2
lemma kI (v:ι ⊕ κ→ℕ) (j:fB):be K v j≤ weightedHomogeneousSubmodule K v (ofLex j).2.toNat:=by intro p hp m hm;have e:=(dj.mp hp m (mem_support_iff.mpr hm)).2;omega
lemma n1 [Finite ι] [Finite κ] (v:ι ⊕ κ→ℕ) (hv:∀ x,0< v x) (j:fB):FiniteDimensional K (be K v j):=by
 let _:FiniteDimensional K (weightedHomogeneousSubmodule K v (ofLex j).2.toNat) :=
   Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg K v (fun i=>(hv i).ne') _)
 exact Module.Finite.of_injective _ (Submodule.inclusion_injective (kI v j))
def df (w:ι→ℕ) (μ:κ→ℤ) (C:ℕ) (I:Ideal (ak K ι κ)) (l:ℕ):bo:=PowerSeries.mk fun s=>(pieceRank (be K (aA C w μ)) I
     (toLex ((l:ℤ),(s:ℤ))):ℚ)
lemma jC [Fintype ι] [Fintype κ] {v:ι ⊕ κ→ℕ} (hv:∀ x,0< v x) (I:Ideal (ak K ι κ)) (hi:am v I):∃ L,fk (be K v) I L:=by let _:=n1 (K:=K) v hv;exact qv _ _ hi
def dE (K:Type*) [Field K] (l:ℕ):Ideal (ak K ι κ) :=
 Ideal.span ((fun m=>monomial m (1:K)) '' {m|l≤ Finsupp.weight pDeg m})
lemma d2 {l:ℕ} {p:ak K ι κ}:p∈dE K l↔∀ m∈p.support,l≤ Finsupp.weight pDeg m:=by
 rw [dE,mem_ideal_span_monomial_image];constructor
 · intro h m hm;obtain ⟨a,ha,ham⟩:=h m hm;obtain ⟨b,rfl⟩:=le_iff_exists_add.mp ham;change l≤ Finsupp.weight pDeg a at ha
   exact ha.trans (by simp)
 · exact fun h m hm=>⟨m,h m hm,le_rfl⟩
lemma jZ {M:Type*} [AddCommMonoid M] [DecidableEq M] (v:ι ⊕ κ→ M) (l:ℕ):letI:=weightedGradedAlgebra K v
   (dE (ι:=ι) (κ:=κ) K l).IsHomogeneous (weightedHomogeneousSubmodule K v):=by
 let _:=weightedGradedAlgebra K v;intro n p hp
 refine (weightedDecomposition.decompose'_apply K v p n).symm▸?_
 apply d2.mpr;intro m hm;rw [support_weightedHomogeneousComponent,Finset.mem_filter] at hm;exact d2.mp hp m hm.1
def aT (K:Type*) [Field K]:Ideal (ak K ι κ) :=
 Ideal.span (Set.range fun k:κ=>X (Sum.inr k:ι ⊕ κ))
def aS (I:Ideal (ak K ι κ)):Ideal (iT K ι) :=
 I.comap (rename (R:=K) Sum.inl).toRingHom
lemma am.component_mem {v:ι ⊕ κ→ℕ} {I:Ideal (ak K ι κ)} (hi:am v I) {p:ak K ι κ} (hp:p∈I) (u:ι ⊕ κ→ℕ) (coord:fB→ℤ) (hcoord:∀ m:(ι ⊕ κ) →₀ ℕ,(Finsupp.weight u m:ℤ)=coord (Finsupp.weight (e9 v) m)) (n:ℕ):weightedHomogeneousComponent u n p∈I:=by
 classical
 apply (mem_iff_weightedHomogeneousComponent_mem K (e9 v) hi _).mpr;intro j
 have e:weightedHomogeneousComponent (e9 v) j (weightedHomogeneousComponent u n p) =
     if coord j=(n:ℤ) then weightedHomogeneousComponent (e9 v) j p else 0:=by
   ext m
   by_cases h:Finsupp.weight (e9 v) m=j
   · have he:=(hcoord m).trans (congrArg coord h)
     by_cases hn:Finsupp.weight u m=n
     · simp [coeff_weightedHomogeneousComponent,h,hn,← he]
     · simp [coeff_weightedHomogeneousComponent,h,hn,← he]
   · split <;> simp [coeff_weightedHomogeneousComponent,h]
 rw [e]
 split
 · exact weightedHomogeneousComponent_mem_of_mem K (e9 v) hi hp j
 · exact I.zero_mem
lemma am.scalar_mem {v:ι ⊕ κ→ℕ} {I:Ideal (ak K ι κ)} (hi:am v I) {p:ak K ι κ} (hp:p∈I) (s:ℕ):weightedHomogeneousComponent v s p∈I :=
 hi.component_mem hp v (fun j=>(ofLex j).2) (fun m=>by rw [eo]; rfl) s
lemma am.projective_mem {v:ι ⊕ κ→ℕ} {I:Ideal (ak K ι κ)} (hi:am v I) {p:ak K ι κ} (hp:p∈I) (l:ℕ):weightedHomogeneousComponent pDeg l p∈I :=
 hi.component_mem hp pDeg (fun j=>(ofLex j).1) (fun m=>by rw [eo]; rfl) l
lemma kH {v:ι ⊕ κ→ℕ} {I:Ideal (ak K ι κ)}:am v I↔(∀ p∈I,∀ l,weightedHomogeneousComponent pDeg l p∈I)∧(∀ p∈I,∀ s,weightedHomogeneousComponent v s p∈I):=by
 classical
 refine ⟨fun h=>⟨fun _=>h.projective_mem,fun _=>h.scalar_mem⟩,?_⟩
 rintro ⟨hp,hs⟩ j p h
 refine (weightedDecomposition.decompose'_apply K (e9 v) p j).symm▸?_
 by_cases hn:0≤(ofLex j).1∧0≤(ofLex j).2
 · have e:weightedHomogeneousComponent (e9 v) j p =
       weightedHomogeneousComponent pDeg (ofLex j).1.toNat
         (weightedHomogeneousComponent v (ofLex j).2.toNat p):=by
     ext m;simp only [coeff_weightedHomogeneousComponent,eo]
     have cond:toLex ((Finsupp.weight pDeg m:ℤ),(Finsupp.weight v m:ℤ))=j ↔
         Finsupp.weight pDeg m=(ofLex j).1.toNat∧Finsupp.weight v m=(ofLex j).2.toNat:=by
       change (_,_)=ofLex j↔ _;rw [Prod.ext_iff];dsimp;omega
     rw [if_congr cond rfl rfl]
     split_ifs <;> tauto
   rw [e];exact hp _ (hs _ h _) _
 · suffices e:weightedHomogeneousComponent (e9 v) j p=0 by rw [e]; exact I.zero_mem
   ext m;rw [coeff_zero,coeff_weightedHomogeneousComponent,if_neg];intro he;rw [eo] at he;subst j;exact hn ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
lemma na {p:ak K ι κ} {l:ℕ} (h:p∈dE K l) (v:ι ⊕ κ→ℕ) (s:ℕ):weightedHomogeneousComponent v s p∈dE K l:=by
 classical
 apply d2.mpr;intro m hm;rw [support_weightedHomogeneousComponent,Finset.mem_filter] at hm;exact d2.mp h _ hm.1
lemma qu {p:ak K ι κ} {l:ℕ} (h:p∈dE K l):p - weightedHomogeneousComponent pDeg l p∈dE K (l+1):=by
 classical
 apply d2.mpr;intro m hm;rw [mem_support_iff,coeff_sub,coeff_weightedHomogeneousComponent] at hm
 split at hm
 · simp at hm
 · have:=d2.mp h m (mem_support_iff.mpr (by simpa using hm))
   omega
lemma i4 {p:ak K ι κ} {l:ℕ} (h:p∈dE K (l+1)):weightedHomogeneousComponent pDeg l p=0:=by
 classical
 ext m;rw [coeff_zero,coeff_weightedHomogeneousComponent]
 split
 · by_contra hn
   have:=d2.mp h m (mem_support_iff.mpr hn);omega
 · rfl
lemma ld [Finite ι] [Finite κ] {v:ι ⊕ κ→ℕ} (hv:∀ x,0< v x) {I:Ideal (ak K ι κ)} (hi:am v I) (l s:ℕ):pieceRank (weightedHomogeneousSubmodule K v) (I⊔dE K l) s+pieceRank (be K v) I (toLex ((l:ℤ),(s:ℤ)))=pieceRank (weightedHomogeneousSubmodule K v) (I⊔dE K (l+1)) s:=by
 classical
 let V:=weightedHomogeneousSubmodule K v;let j:fB:=toLex ((l:ℤ),(s:ℤ));let B:=be K v;let S:=bM V (I⊔dE K (l+1)) s;let E:=bM V (I⊔dE K l) s;let _:FiniteDimensional K (V s):=Module.Finite.iff_fg.mpr
   (weightedHomogeneousSubmodule_fg K v (fun i=>(hv i).ne') _)
 have incl:B j≤ V s:=by simpa [j,V,B] using kI (K:=K) v j
 let b:=Submodule.inclusion incl
 have same (z:B j):weightedHomogeneousComponent pDeg l z.val=z.val:=by
   apply IsWeightedHomogeneous.weightedHomogeneousComponent_same;intro m hm;have e:=(dj.mp z.2 _ (mem_support_iff.mpr hm)).1;change (_:ℤ)=(l:ℤ) at e
   exact_mod_cast e
 have ker:(S.mkQ.comp b).ker=bM B I j:=by
   ext z;change S.mkQ (b z)=0↔ z.val∈I;rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];constructor
   · intro hz;obtain ⟨u,hu,t,ht,eq⟩:=Submodule.mem_sup.mp
       (show z.val∈I⊔dE K (l+1) from hz)
     rw [← same z,← eq,map_add,i4 ht,add_zero];exact hi.projective_mem hu l
   · exact fun hz=>Ideal.mem_sup_left hz
 have sup:E=S⊔b.range:=by
   apply le_antisymm
   · intro z hz;obtain ⟨u,hu,t,ht,eq⟩:=Submodule.mem_sup.mp (show z.val∈I⊔dE K l from hz);let t':=weightedHomogeneousComponent v s t;let a:=weightedHomogeneousComponent pDeg l t';have ht':t'∈dE K l:=na ht v s
     have ha:a∈B j:=by
       apply dj.mpr;intro m hm;change m∈(weightedHomogeneousComponent pDeg l t').support at hm;rw [support_weightedHomogeneousComponent,Finset.mem_filter] at hm;change (_:ℤ)=(l:ℤ)∧(_:ℤ)=(s:ℤ)
       exact ⟨by exact_mod_cast hm.2,by exact_mod_cast
         (weightedHomogeneousComponent_isWeightedHomogeneous s t (w:=v) (mem_support_iff.mp hm.1))⟩
     have eq':=congrArg (weightedHomogeneousComponent v s) eq;rw [map_add,IsWeightedHomogeneous.weightedHomogeneousComponent_same z.2] at eq';let az:=b ⟨a,ha⟩
     refine Submodule.mem_sup.mpr ⟨z-az,?_,az,⟨⟨a,ha⟩,rfl⟩,sub_add_cancel _ _⟩
     change z.val - a∈I⊔dE K (l+1);rw [← eq',add_sub_assoc];exact Submodule.add_mem_sup (hi.scalar_mem hu s) (qu ht')
   · apply sup_le
     · apply Submodule.comap_mono;intro p hp
       exact (sup_le_sup_left (fun f (hf:f∈dE K (l+1)) =>
         d2.mpr fun m hm=>(Nat.le_succ l).trans (d2.mp hf m hm)) I) hp
     · rintro _ ⟨y,rfl⟩
       apply Ideal.mem_sup_right
       exact d2.mpr fun m hm=>by
         have e:=(dj.mp y.2 m hm).1;change (_:ℤ)=(l:ℤ) at e;omega
 have h:=(b.range.map S.mkQ).finrank_quotient_add_finrank
 rw [(Submodule.quotientQuotientEquivQuotientSup S b.range).finrank_eq,← sup,
   ← LinearMap.range_comp,← (S.mkQ.comp b).quotKerEquivRange.finrank_eq,ker] at h
 exact h
lemma q3 [Fintype ι] [Fintype κ] {w:ι→ℕ} {μ:κ→ℤ} {C:ℕ} (hw:∀ i,0< w i) (hC:∀ k,0<(C:ℤ)+μ k) {I:Ideal (ak K ι κ)} (hi:am (aA C w μ) I) (l:ℕ):ao (df w μ C I l):=by
 let v:=aA C w μ;have hv:=c8 hw hC;let V:=weightedHomogeneousSubmodule K v;let _:GradedAlgebra V:=weightedGradedAlgebra K v;let _ (s:ℕ):FiniteDimensional K (V s):=Module.Finite.iff_fg.mpr
   (weightedHomogeneousSubmodule_fg K v (fun i=>(hv i).ne') s)
 have homog:I.IsHomogeneous V:=fun s p hp =>
   (weightedDecomposition.decompose'_apply K v p s).symm▸hi.scalar_mem hp s
 have present (m:ℕ):=ky V (I⊔dE K m)
   (homog.sup (jZ v m))
 suffices e:df w μ C I l =
     an V (I⊔dE K (l+1)) - an V (I⊔dE K l) by
   rw [e];exact (present _).sub (present _)
 ext s;rw [map_sub];simp only [an,df,PowerSeries.coeff_mk];have e:=ld hv hi l s;apply eq_sub_of_add_eq'
 exact_mod_cast e
lemma p3 [Fintype ι] [Fintype κ] {w:ι→ℕ} {μ:κ→ℤ} {C:ℕ} (hw:∀ i,0< w i) (hC:∀ k,0<(C:ℤ)+μ k) {I:Ideal (ak K ι κ)} (hi:am (aA C w μ) I) (l:ℕ):∃ F,aD (df w μ C I l) F:=by obtain ⟨_,F,_,hr,_⟩:=(q3 hw hC hi l).bounded;exact ⟨F,hr⟩
lemma mem_irrelevant [Fintype ι] [Fintype κ] {p:ak K ι κ}:p∈aT K↔ p∈dE K 1:=by
 classical
 have setEq:Set.range (fun k:κ=>X (R:=K) (Sum.inr k:ι ⊕ κ)) =
     X '' (Set.range (Sum.inr:κ→ ι ⊕ κ)):=Set.range_comp X Sum.inr
 rw [aT,setEq,mem_ideal_span_X_image,d2];apply forall₂_congr;intro m _
 simp only [Set.mem_range,exists_exists_eq_and,Finsupp.weight_eq_sum,Fintype.sum_sum_type,
   pDeg,Sum.elim_inl,Sum.elim_inr,nsmul_eq_mul,mul_zero,mul_one,Finset.sum_const_zero,
   zero_add]
 constructor
 · rintro ⟨k,hk⟩
   exact (Nat.one_le_iff_ne_zero.mpr hk).trans (Finset.single_le_sum (f:=fun i:κ=>m (Sum.inr i)) (fun i _=>Nat.zero_le _) (Finset.mem_univ k))
 · intro h
   by_contra! hz
   have e:∀ k:κ,m (Sum.inr k)=0:=hz;simp [e] at h
lemma nj [Fintype ι] [Fintype κ] {I:Ideal (ak K ι κ)} (hi:aT K≤ I) (v:ι ⊕ κ→ℕ) {j:fB} (hj:0<(ofLex j).1):pieceRank (be K v) I j=0:=by
 have top:bM (be K v) I j=⊤:=by
   apply top_unique;intro y _;apply hi;apply mem_irrelevant.mpr;apply d2.mpr;intro m hm;have:=(dj.mp y.2 m hm).1;omega
 unfold pieceRank;rw [top];exact Module.finrank_zero_of_subsingleton
lemma mH [Fintype ι] [Fintype κ] {I:Ideal (ak K ι κ)} (hi:aT K≤ I) (w:ι→ℕ) (μ:κ→ℤ) (C:ℕ) {l:ℕ} (hl:0< l):df w μ C I l=0:=by
 ext s;simp only [df,PowerSeries.coeff_mk,map_zero]
 rw [nj (j:=toLex ((l:ℤ),(s:ℤ))) hi _ (show (0:ℤ)<(l:ℤ) by exact_mod_cast hl),Nat.cast_zero]
lemma lK (k:κ) (l:ℕ):X (R:=K) (Sum.inr k:ι ⊕ κ)^l∈dE K l:=by
 apply d2.mpr;intro m hm;have h:=(isWeightedHomogeneous_X K (pDeg (ι:=ι) (κ:=κ)) (Sum.inr k)).pow l
 simpa [pDeg] using (h (mem_support_iff.mp hm)).ge
section Dimension
variable {k α β:Type} [Field k] [Fintype α] [Fintype β]
   {w:α→ℕ} {μ:β→ℤ} {C:ℕ}
lemma ln (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {I:Ideal (ak k α β)} (hi:am (aA C w μ) I) (d:ℕ) (bound:∀ P:Ideal (ak k α β),P.IsPrime→ I≤ P→ aT k≤ P→ ad k P≤ d) (l:ℕ):c4 d (df w μ C I l):=by
 let v:=aA C w μ;let V:=weightedHomogeneousSubmodule k v;let _:GradedAlgebra V:=weightedGradedAlgebra k v;let _ (s:ℕ):FiniteDimensional k (V s):=Module.Finite.iff_fg.mpr
   (weightedHomogeneousSubmodule_fg k v (fun i=>(c8 hw hC i).ne') s)
 have homog:I.IsHomogeneous V:=fun s p hp =>
   (weightedDecomposition.decompose'_apply k v p s).symm▸hi.scalar_mem hp s
 have pole (m:ℕ):=g3 V d (I⊔dE k m)
   (homog.sup (jZ v m)) (by
     intro P hp hle;apply bound P hp (le_sup_left.trans hle);apply Ideal.span_le.mpr
     rintro _ ⟨t,rfl⟩
     exact hp.mem_of_pow_mem m (hle (Ideal.mem_sup_right (lK t m))))
 obtain ⟨F,a,rf,hf⟩:=pole (l+1);obtain ⟨G,b,rg,hg⟩:=pole l
 refine ⟨F-G,a-b,?_,hf.sub hg⟩
 have e:df w μ C I l=an V (I⊔dE k (l+1)) -
     an V (I⊔dE k l):=by
   ext s;rw [map_sub];simp only [df,an,PowerSeries.coeff_mk];apply eq_sub_of_add_eq'
   exact_mod_cast ld (c8 hw hC) hi l s
 rw [e];exact rf.sub rg
lemma lx (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hn:¬ aT k≤ P) (l:ℕ):c4 (ad k P - 1) (df w μ C P l):=by
 apply ln hw hC hb;intro Q hQ le hQ'
 have:=bB (K:=k) hp hQ (lt_of_le_of_ne le (fun e=>hn (e▸hQ')))
 omega
end Dimension
abbrev bQ {A:Type*} [CommRing A] (I Q:Ideal A) [Q.IsPrime] :=
 Localization.AtPrime Q⧸I.map (algebraMap A (Localization.AtPrime Q))
def localMult {A:Type*} [CommRing A] (J Q:Ideal A):ℕ:=by
 classical
 exact if h:Q.IsPrime then (br (@Ideal.primeCompl _ _ Q h) J).toNat else 0
lemma dH {A:Type*} [CommRing A] (J Q:Ideal A) [h:Q.IsPrime]:localMult J Q=(br Q.primeCompl J).toNat:=by simp [localMult,h]
lemma nb {A:Type*} [CommRing A] (I Q:Ideal A) [Q.IsPrime] (f:A):br Q.primeCompl (I⊔Ideal.span {f})=Module.length (bQ I Q) (bQ I Q⧸Ideal.span {algebraMap A (bQ I Q) f}):=by
 let S:=Localization.AtPrime Q;let U:=I.map (algebraMap A S);let V:=(Ideal.span {f}).map (algebraMap A S);rw [k3,Ideal.map_sup];change Module.length S (S⧸U⊔V)=_;rw [← (DoubleQuot.quotQuotEquivQuotSupₐ S U V).toLinearEquiv.length_eq];rw [Module.length_eq_of_surjective (R:=S⧸U) (Ideal.Quotient.mk_surjective)]
 refine (Submodule.quotEquivOfEq _ _ ?_).length_eq
 change V.map (Ideal.Quotient.mk U)=Ideal.span _;dsimp [V];rw [Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton];rfl
lemma kg {A:Type*} [CommRing A] (I Q:Ideal A) [Q.IsPrime] [IsDomain (bQ I Q)] [IsDiscreteValuationRing (bQ I Q)] (f:A) (π:bQ I Q) (u:(bQ I Q)ˣ) (r:ℕ) (gen:Ideal.span {π}=IsLocalRing.maximalIdeal (bQ I Q)) (eq:algebraMap A (bQ I Q) f=u*π^r):localMult (I⊔Ideal.span {f}) Q=r:=by
 rw [dH,nb,eq,Ideal.span_singleton_mul_left_unit u.isUnit,
   ← Ideal.span_singleton_pow,gen,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
 rfl
def f2 (v:ι ⊕ κ→ℕ) (I:Ideal (ak K ι κ)) (l:ℤ):bo :=
 PowerSeries.mk fun s=>(pieceRank (be K v) I (toLex (l,(s:ℤ))):ℚ)
lemma mC (v:ι ⊕ κ→ℕ) (I:Ideal (ak K ι κ)) (j:fB) (h:(ofLex j).1<0∨(ofLex j).2<0):pieceRank (be K v) I j=0:=by
 have sub:Subsingleton (be K v j):=by
   apply subsingleton_of_forall_eq (0:be K v j);intro x;apply Subtype.ext;ext m;rw [Submodule.coe_zero,coeff_zero]
   by_contra hm
   obtain ⟨hp,hs⟩:=dj.mp x.2 m (mem_support_iff.mpr hm);omega
 exact Module.finrank_zero_of_subsingleton
lemma kr [Finite ι] [Finite κ] {v:ι ⊕ κ→ℕ} (hv:∀ i,0< v i) {I:Ideal (ak K ι κ)} (hi:am v I) {p a:ℕ} {x:ak K ι κ} (hx:x∈be K v (toLex ((p:ℤ),(a:ℤ)))) (l:ℤ):f2 v I l=f2 v (I⊔Ideal.span {x}) l+PowerSeries.X^a*f2 v (I.colon {x}) (l-p):=by
 let _:=n1 (K:=K) v hv;ext s;rw [map_add,PowerSeries.coeff_X_pow_mul'];let i:fB:=toLex (l-p,(s:ℤ)-a);have e:=kO (be K v) hi i hx
 have eq:i+toLex ((p:ℤ),(a:ℤ))=toLex (l,(s:ℤ)):=by
   apply Prod.ext
   · exact sub_add_cancel l (p:ℤ)
   · exact sub_add_cancel (s:ℤ) (a:ℤ)
 rw [eq] at e;simp only [f2,PowerSeries.coeff_mk]
 split <;> rename_i hn
 · have eq':toLex (l-p,((s-a:ℕ):ℤ))=i:=by
     simp only [Int.ofNat_sub hn,i]
   rw [eq']
   exact_mod_cast e.symm
 · rw [mC v _ i (Or.inr (show (s:ℤ)-a<0 by omega)),add_zero] at e
   simpa using congrArg (Nat.cast:ℕ→ℚ) e.symm
def en (v:ι ⊕ κ→ℕ) (I:Ideal (ak K ι κ)) (l:ℤ) (d:ℕ) (a:ℚ) :=
 ∃ F,aD (f2 v I l) F∧aK d F a
def gQ (v:ι ⊕ κ→ℕ) (I:Ideal (ak K ι κ)) (d:ℕ) (a:ℚ) :=
 ∀ᶠ l:ℕ in Filter.atTop,en v I l d a
lemma qq {v:ι ⊕ κ→ℕ} {I:Ideal (ak K ι κ)} {d:ℕ} {a b:ℚ} (h:gQ v I d a) (h':gQ v I d b):a=b:=by obtain ⟨l,hl,h'l⟩:=(h.and h').exists;obtain ⟨F,rf,hf⟩:=hl;obtain ⟨G,rg,hg⟩:=h'l;obtain rfl:=bS.injective (rf.trans rg.symm);exact hf.unique hg
lemma rV [Finite ι] [Finite κ] {v:ι ⊕ κ→ℕ} (hv:∀ i,0< v i) {I:Ideal (ak K ι κ)} (hi:am v I) {p s:ℕ} {x:ak K ι κ} (hx:x∈be K v (toLex ((p:ℤ),(s:ℤ)))) {d:ℕ} {a b:ℚ} (ha:gQ v (I⊔Ideal.span {x}) d a) (hb:gQ v (I.colon {x}) d b):gQ v I d (a+b):=by
 obtain ⟨L,hL⟩:=Filter.eventually_atTop.mp hb
 filter_upwards [ha,Filter.eventually_ge_atTop (L+p)] with l hl hle
 obtain ⟨F,rf,hf⟩:=hl
 obtain ⟨G,rg,hg⟩:=hL (l-p) (by omega)
 rw [Int.ofNat_sub (show p≤ l by omega)] at rg
 refine ⟨F+q^s*G,?_,hf.add (by simpa using hg.shift (s:ℤ))⟩
 rw [kr hv hi hx];change bS (F+q^s*G)=_;rw [map_add,rf,show bS (q^s*G)=_ from rg.shift s,map_add]
lemma jU [Fintype ι] [Fintype κ] {v:ι ⊕ κ→ℕ} (hv:∀ i,0< v i) (J:Ideal (ak K ι κ)) (d:ℕ) (m:Ideal (ak K ι κ)→ℚ) (top:m ⊤=0) (cut:∀ I,J≤ I→ am v I→∀ j x,x∈be K v j→ m (I⊔Ideal.span {x})+m (I.colon {x})=m I) (h:∀ P:Ideal (ak K ι κ),J≤ P→ am v P→ P.IsPrime→ gQ v P d (m P)) (hj:am v J):gQ v J d (m J):=by
 apply fy (be K v) (fun I=>J≤ I→ gQ v I d (m I)) _ _ _ J hj le_rfl
 · intro _;rw [top];apply Filter.Eventually.of_forall;intro l
   refine ⟨0,?_,aK.zero _⟩
   have e:f2 v (⊤:Ideal (ak K ι κ)) l=0:=by
     ext s;simp only [f2,PowerSeries.coeff_mk,map_zero,Nat.cast_eq_zero]
     have top:bM (be K v) ⊤ (toLex ((l:ℤ),(s:ℤ)))=⊤:=by
       exact top_unique fun _ _=>trivial
     unfold pieceRank;rw [top];exact Module.finrank_zero_of_subsingleton
   simp [aD,e]
 · intro P hb hp le;exact h P le hb hp
 · intro I j x hi hx hJ hC le
   by_cases hz:x=0
   · simpa [hz] using hJ (le.trans le_sup_left)
   obtain ⟨m,hm⟩:=Finset.nonempty_iff_ne_empty.mpr (support_nonempty.mpr hz).ne_empty;obtain ⟨pj,sj⟩:=dj.mp hx m hm
   have eq:j=toLex (((ofLex j).1.toNat:ℤ),((ofLex j).2.toNat:ℤ)):=by
     apply Prod.ext
     · change (ofLex j).1=((ofLex j).1.toNat:ℤ); omega
     · change (ofLex j).2=((ofLex j).2.toNat:ℤ); omega
   rw [eq] at hx
   have hc:=hC (le.trans (fun z hz=>Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hz)))
   rw [← cut I le hi _ x hx];exact rV hv hi hx (hJ (le.trans le_sup_left)) hc
section Stabilization
variable {k α β:Type} [Field k] [Fintype α] [Fintype β]
   {w:α→ℕ} {μ:β→ℤ} {C:ℕ}
lemma nI {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) (hn:¬ aT k≤ P):0< ad k P:=by
 let Q:Ideal (ak k α β):=RingHom.ker (constantCoeff (σ:=α ⊕ β) (R:=k));have hQ:Q.IsPrime:=RingHom.ker_isPrime _
 have sub:P≤ Q:=by
   intro f hf;change constantCoeff f=0;rw [constantCoeff_eq]
   by_contra h
   have H:=hb.scalar_mem hf 0
   rw [weightedHomogeneousComponent_zero f (fun i=>(c8 hw hC i).ne')] at H
   exact hp.ne_top (P.eq_top_of_isUnit_mem H ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C))
 have ir:aT k≤ Q:=by
   apply Ideal.span_le.mpr
   rintro _ ⟨i,rfl⟩
   change constantCoeff (X (R:=k) (Sum.inr i:α ⊕ β))=0;simp
 have lt:=bB (K:=k) hp hQ (lt_of_le_of_ne sub (fun e=>hn (e▸ir)))
 omega
lemma iL (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hn:¬ aT k≤ P) {d:ℕ} (dim:ad k P< d+1) (l:ℕ):en (aA C w μ) P l d 0:=by
 have pos:=nI hp hb hw hC hn
 have pole:=(lx hw hC hp hb hn l).raise (show ad k P - 1≤ d-1 by omega)
 obtain ⟨F,a,rf,h⟩:=pole
 exact ⟨F,rf,(show d-1+1=d by omega)▸h.weaken⟩
lemma kB (w:α→ℕ) (μ:β→ℤ) (C:ℕ) {I:Ideal (ak k α β)} (hi:aT k≤ I) (d:ℕ):gQ (aA C w μ) I d 0:=by
 filter_upwards [Filter.eventually_ge_atTop 1] with l hl
 refine ⟨0,?_,aK.zero _⟩
 change aD (df w μ C I l) 0;rw [mH hi _ _ _ hl];simp [aD]
lemma o2 {A:Type*} [CommRing A] {I:Ideal A} (hp:I.IsPrime) {x:A} (hx:x∉I):I.colon {x}=I:=by
 ext y;rw [Submodule.mem_colon_singleton,smul_eq_mul]
 exact ⟨fun h=>(hp.mem_or_mem h).resolve_right hx,I.mul_mem_right x⟩
lemma nM (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hn:¬ aT k≤ P):∃ a:ℚ,gQ (aA C w μ) P (ad k P - 1) a:=by
 classical
 let v:=aA C w μ;let d:=ad k P - 1
 obtain ⟨t,ht⟩:∃ t:β,X (Sum.inr t:α ⊕ β)∉P:=by
   by_contra! h
   exact hn (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))
 let x:ak k α β:=X (Sum.inr t);let a:=v (Sum.inr t)
 have hx:x∈be k v (toLex (((1:ℕ):ℤ),(a:ℤ))) :=
   isWeightedHomogeneous_X k (e9 v) _
 let J:=P⊔Ideal.span {x}
 have jh:am v J:=hb.sup (Ideal.homogeneous_span _ _ (by
   simpa using (show SetLike.IsHomogeneousElem (be k v) x from ⟨_,hx⟩)))
 have van:gQ v J d 0:=by
   apply jU (c8 hw hC) J d (fun _=>0) rfl (by simp) _ jh
   intro Q le qh qp
   by_cases ir:aT k≤ Q
   · exact kB w μ C ir d
   · have lt:=bB (K:=k) hp qp
         ((Submodule.lt_sup_iff_notMem.mpr ht).trans_le le)
     exact Filter.Eventually.of_forall (iL hw hC qp qh ir (by dsimp [d]; omega))
 obtain ⟨L,hL⟩:=Filter.eventually_atTop.mp van;obtain ⟨F,b,rf,lf⟩:=lx hw hC hp hb hn L
 refine ⟨b,Filter.eventually_atTop.mpr ⟨L,?_⟩⟩
 intro l hl
 induction l,hl using Nat.le_induction with
|base=>exact ⟨F,rf,lf⟩
|succ l hl ih =>
   obtain ⟨G,rg,lg⟩:=ih
   obtain ⟨T,rt,lt⟩:=hL (l+1) (by omega)
   refine ⟨T+q^a*G,?_,by simpa using lt.add (show aK d (q^a*G) b by simpa using lg.shift (a:ℤ))⟩
   change bS _=dt (f2 v P ((l+1:ℕ):ℤ));rw [kr (c8 hw hC) hb hx,o2 hp ht];simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right];rw [map_add,map_add,show bS T=_ from rt,show bS (q^a*G)=_ from rg.shift a];simp [J,v]
def bX (w:α→ℕ) (μ:β→ℤ) (C:ℕ) (P:Ideal (ak k α β)):ℚ:=by
 classical
 exact if h:∃ a,gQ (aA C w μ) P (ad k P - 1) a then h.choose else 0
lemma f7 (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hn:¬ aT k≤ P):gQ (aA C w μ) P (ad k P - 1) (bX w μ C P):=by
 classical
 have h:=nM hw hC hp hb hn
 simpa [bX,h] using h.choose_spec
end Stabilization
lemma jc [Fintype ι] [Fintype κ] {v:ι ⊕ κ→ℕ} (hv:∀ i,0< v i) {I J Q:Ideal (ak K ι κ)} (le:J≤ I) (hi:am v I) [Q.IsPrime] (min:J.IsMinimalPrime Q):br Q.primeCompl I≠⊤:=by
 classical
 by_cases sub:I≤ Q
 · have hm:I.IsMinimalPrime Q :=
     ⟨⟨inferInstance,sub⟩,fun R ⟨rp,ir⟩ rQ=>min.2 ⟨rp,le.trans ir⟩ rQ⟩
   obtain ⟨L,hL⟩:=jC hv I hi;rw [hL.multiplicity hm];simp
 · rw [dB sub];simp
section Divisors
variable {k α β:Type} [Field k] [Fintype α] [Fintype β]
   {w:α→ℕ} {μ:β→ℤ} {C:ℕ}
def os (J:Ideal (ak k α β)) (d:ℕ) (T:Finset (Ideal (ak k α β))):Prop :=
 (∀ Q∈T,J.IsMinimalPrime Q∧¬ aT k≤ Q∧ad k Q=d+1) ∧
 ∀ Q:Ideal (ak k α β),J≤ Q→ Q.IsPrime→¬ aT k≤ Q →
   d+1≤ ad k Q→ Q∈T
lemma iE (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {J:Ideal (ak k α β)} (hj:am (aA C w μ) J) {d:ℕ} {T:Finset (Ideal (ak k α β))} (ht:os J d T):gQ (aA C w μ) J d (∑ Q∈T,(localMult J Q:ℚ)*bX w μ C Q):=by
 classical
 let v:=aA C w μ;let m (I:Ideal (ak k α β)):=∑ Q∈T,(localMult I Q:ℚ)*bX w μ C Q;have hv:=c8 hw hC;apply jU hv J d m _ _ _ hj
 · apply Finset.sum_eq_zero;intro Q hQ;have qp:=(ht.1 Q hQ).1.1.1
   rw [dH,dB (show ¬ ⊤≤ Q by simpa using qp.ne_top)]
   simp
 · intro I le hi j x hx;dsimp [m];rw [← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro Q hQ;have qp:=(ht.1 Q hQ).1.1.1;have H:=jc hv (Q:=Q) (le.trans (show I≤ I⊔Ideal.span {x} from le_sup_left))
     (show am v (I⊔Ideal.span {x}) from hi.sup (Ideal.homogeneous_span _ _
       (by simpa using (show SetLike.IsHomogeneousElem (be k v) x from ⟨j,hx⟩)))) (ht.1 Q hQ).1
   have U:=jc hv (Q:=Q)
     (le.trans (show I≤ I.colon {x} from fun y hy=>Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hy)))
     (eC _ hi hx) (ht.1 Q hQ).1
   rw [← add_mul,dH,dH,dH,j9 _ I x,
     ENat.toNat_add U H,Nat.cast_add,add_comm]
 · intro P le hb hp
   have outside (Q:Ideal (ak k α β)) (hQ:Q∈T) (ne:Q≠P):localMult P Q=0:=by
     have min:=(ht.1 Q hQ).1;have qp:=min.1.1
     rw [dH,dB (show ¬ P≤ Q from
       fun sub=>ne ((min.2 ⟨hp,le⟩ sub).antisymm sub))]
     rfl
   by_cases mem:P∈T
   · have h:=ht.1 P mem
     have e:m P=bX w μ C P:=by
       dsimp [m]
       rw [Finset.sum_eq_single_of_mem P mem (fun Q hQ ne=>by simp [outside Q hQ ne]),
         dH,iM]
       simp
     rw [e]
     simpa [h.2.2] using f7 hw hC hp hb h.2.1
   · have e:m P=0:=Finset.sum_eq_zero fun Q hQ=>by
           simp [outside Q hQ (fun e=>mem (e▸hQ))]
     rw [e]
     by_cases ir:aT k≤ P
     · exact kB w μ C ir d
     · have dim:=lt_of_not_ge (fun h=>mem (ht.2 P le hp ir h))
       exact Filter.Eventually.of_forall (iL hw hC hp hb ir dim)
lemma kc (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hn:¬ aT k≤ P) {d:ℕ} (dim:ad k P=d+2) (f g:ak k α β) (nf:f∉P) (ng:g∉P) (μf μg:ℤ) {a b:ℕ} (ea:(a:ℤ)=C+μf) (eb:(b:ℤ)=C+μg) (hf:f∈be k (aA C w μ) (toLex (1,(a:ℤ)))) (hg:g∈be k (aA C w μ) (toLex (1,(b:ℤ)))) {Tf Tg:Finset (Ideal (ak k α β))} (tf:os (P⊔Ideal.span {f}) d Tf) (tg:os (P⊔Ideal.span {g}) d Tg):((μf - μg:ℤ):ℚ)*bX w μ C P=(∑ Q∈Tf,(localMult (P⊔Ideal.span {f}) Q:ℚ)*bX w μ C Q) - (∑ Q∈Tg,(localMult (P⊔Ideal.span {g}) Q:ℚ)*bX w μ C Q):=by
 let v:=aA C w μ
 have cut {x:ak k α β} {j} (hx:x∈be k v j):am v (P⊔Ideal.span {x}) :=
   hb.sup (Ideal.homogeneous_span _ _ (by simpa using (show SetLike.IsHomogeneousElem (be k v) x from ⟨j,hx⟩)))
 obtain ⟨l₁,h₁⟩:=Filter.eventually_atTop.mp (iE hw hC (cut hf) tf);obtain ⟨l₂,h₂⟩:=Filter.eventually_atTop.mp (iE hw hC (cut hg) tg);obtain ⟨l₃,h₃⟩:=Filter.eventually_atTop.mp (f7 hw hC hp hb hn);let l:=max l₁ (max l₂ l₃)
 obtain ⟨A,rA,hA⟩:=h₁ (l+1) (by dsimp [l]; omega)
 obtain ⟨B,rB,hB⟩:=h₂ (l+1) (by dsimp [l]; omega)
 obtain ⟨F,rF,hF⟩:=h₃ l (by dsimp [l]; omega)
 obtain ⟨T,rT⟩:=p3 hw hC hb (l+1);have sec {x:ak k α β} {c:ℕ} {G:QF}
     (hx:x∈be k v (toLex (1,(c:ℤ)))) (nx:x∉P)
     (rG:aD (f2 v (P⊔Ideal.span {x}) ((l+1:ℕ):ℤ)) G) :
     G=T - q^(c:ℤ)*F:=by
   rw [zpow_natCast];apply oi rF rT rG;apply eq_sub_of_add_eq;have e:=kr (p:=1) (a:=c) (c8 hw hC) hb hx ((l+1:ℕ):ℤ);rw [o2 hp nx] at e;change _=f2 v P ((l+1:ℕ):ℤ)
   simpa [v] using e.symm
 rw [dim] at hF;have val:=(hA.sub hB).unique (ok (a:ℤ) (b:ℤ) hF (sec hf nf rA) (sec hg ng rB));rw [val]
 congr 1
 exact_mod_cast (show μf - μg=(a:ℤ) - b by omega)
end Divisors
def cD:ak K ι κ →ₐ[K] iT K ι:=aeval (Sum.elim X (fun _=>0))
lemma iR {Q:Ideal (ak K ι κ)} (hir:aT K≤ Q):Function.Surjective ((Ideal.Quotient.mkₐ K Q).comp (rename Sum.inl:iT K ι →ₐ[K] _)):=by
 let g:=(Ideal.Quotient.mkₐ K Q).comp (rename Sum.inl:iT K ι →ₐ[K] _)
 have he:g.comp cD=Ideal.Quotient.mkₐ K Q:=by
   apply algHom_ext;intro i
   cases i with
  |inl t=>simp [cD,g]
  |inr t =>
     simp only [AlgHom.comp_apply,cD,aeval_X,Sum.elim_inr,map_zero];exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hir (Ideal.subset_span ⟨t,rfl⟩))).symm
 intro y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
 exact ⟨cD x,DFunLike.congr_fun he x⟩
lemma i1 {k α β:Type} [Field k] [Fintype α] [Fintype β] {I Q:Ideal (ak k α β)} (le:I≤ Q) (hir:aT k≤ Q):ad k Q≤ ad k (aS I):=by
 let g:=(Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl:iT k α →ₐ[k] _)
 have sub:∀ a∈aS I,g a=0:=fun _ h=>Ideal.Quotient.eq_zero_iff_mem.mpr (le h)
 let f:=Ideal.Quotient.liftₐ (aS I) g sub
 have sur:Function.Surjective f:=fun y=>by
   obtain ⟨x,rfl⟩:=iR hir y;exact ⟨Ideal.Quotient.mk _ x,rfl⟩
 exact Cardinal.toNat_le_toNat (trdeg_le_of_surjective f sur) trdeg_lt_aleph0_of_finiteType
lemma im {k α β:Type} [Field k] [Fintype α] [Fintype β] {w:α→ℕ} {μ:β→ℤ} {C:ℕ} (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am (aA C w μ) P) (hn:¬ aT k≤ P) (hd:ad k (aS P)< ad k P - 1):bX w μ C P=0:=by
 apply qq (f7 hw hC hp hb hn);apply Filter.Eventually.of_forall;intro l;let d:=ad k P - 1;have h:=ln hw hC hb (ad k (aS P))
   (fun _ _ le ir=>i1 le ir) l
 obtain ⟨F,a,rf,hf⟩:=h.raise (show ad k (aS P)≤ d - 1 by dsimp [d]; omega)
 refine ⟨F,rf,?_⟩
 change aK d F 0
 exact (show d-1+1=d by dsimp [d]; omega)▸hf.weaken
abbrev aJ (L:Type) [Field L]:=FractionRing (Polynomial L)
def coneX (L:Type) [Field L]:aJ L:=algebraMap (Polynomial L) _ Polynomial.X
def bb {k α β L:Type} [Field k] [Field L] [Algebra k L] (φ:iT k α →ₐ[k] L) (z:β→ L):ak k α β →ₐ[k] aJ L :=
 aeval (Sum.elim (fun i=>algebraMap L _ (φ (X i)))
   (fun j=>coneX L*algebraMap L _ (z j)))
def dG {k α β L:Type} [Field k] [Field L] [Algebra k L] (φ:iT k α →ₐ[k] L) (z:β→ L):Ideal (ak k α β):=RingHom.ker (bb φ z).toRingHom
lemma qf {k α β L:Type} [Field k] [Field L] [Algebra k L] (φ:iT k α →ₐ[k] L) (z:β→ L) (t:β) (ht:z t≠0) (gen:IntermediateField.adjoin k ((φ.range:Set L) ∪ Set.range (fun j=>z j / z t))=⊤) (d:ℕ) (hd:Algebra.trdeg k L=d):ad k (RingHom.ker (bb φ z).toRingHom)=d+1:=by
 let ψ:=bb φ z;let E:=IntermediateField.adjoin k (ψ.range:Set (aJ L));let c:L →ₐ[k] (aJ L):=IsScalarTower.toAlgHom k L (aJ L);have hm (p:ak k α β):ψ p∈E:=IntermediateField.subset_adjoin k _ ⟨p,rfl⟩
 have hbase:ψ.comp (rename Sum.inl)=c.comp φ:=by
   apply algHom_ext;intro i;simp [ψ,c,bb]
 have hz (j:β):coneX L*c (z j)∈E:=by
   simpa [ψ,bb,c] using hm (X (Sum.inr j))
 have nx:coneX L≠0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (aJ L))).mpr Polynomial.X_ne_zero
 have c_all (a:L):c a∈E:=by
   have le:IntermediateField.adjoin k ((φ.range:Set L) ∪ Set.range (fun j=>z j / z t)) ≤
       E.comap c:=by
     apply IntermediateField.adjoin_le_iff.mpr
     rintro y (⟨b,rfl⟩|⟨j,rfl⟩)
     · change (c.comp φ) b∈E;rw [← hbase];exact hm _
     · change c (z j / z t)∈E;rw [map_div₀,← mul_div_mul_left _ _ nx];exact E.div_mem (hz j) (hz t)
   rw [gen] at le;exact le (show a∈(⊤:IntermediateField k L) from trivial)
 have x_mem:coneX L∈E:=by
   have h:=E.div_mem (hz t) (c_all (z t))
   rwa [mul_div_cancel_right₀ _ ((map_ne_zero_iff c c.injective).mpr ht)] at h
 have all_poly (p:Polynomial L):algebraMap (Polynomial L) (aJ L) p∈E:=by
   induction p using Polynomial.induction_on' with
  |add f g hf hg=>rw [map_add]; exact E.add_mem hf hg
  |monomial n a =>
     rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow];apply E.mul_mem
     · exact c_all a
     · change coneX L^n∈E;exact E.pow_mem x_mem n
 have top:E=⊤:=by
   apply top_unique;intro y _;obtain ⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (Polynomial L) y;exact E.div_mem (all_poly p) (all_poly q)
 have dim:=SW.cR (K:=k) (ψ.range:Set (aJ L));change Algebra.trdeg k E=_ at dim;rw [top,Algebra.adjoin_eq] at dim;have e:=(IntermediateField.topEquiv:(⊤:IntermediateField k (aJ L)) ≃ₐ[k] (aJ L)).trdeg_eq;rw [e,SW.mW,SW.jO,hd] at dim;change (Algebra.trdeg k (ak k α β⧸RingHom.ker ψ.toRingHom)).toNat=_
 calc
   _=(Algebra.trdeg k ψ.range).toNat:=congrArg Cardinal.toNat (Ideal.quotientKerEquivRange ψ).trdeg_eq
   _=_:=by rw [← dim,← Nat.cast_one,← Nat.cast_add,Cardinal.toNat_natCast]
lemma iQ {α β:Type} {d:ℕ} (φ:iT ℚ α →ₐ[ℚ] SW.a1 d) (z:β→ SW.a1 d) (t:β) (ht:z t≠0) (gen:IntermediateField.adjoin ℚ ((φ.range:Set _) ∪ Set.range (fun j=>z j / z t))=⊤):ad ℚ (dG φ z)=d+1 :=
 by
   exact qf φ z t ht gen d (SW.iC d)
lemma jY {σ τ:Type*} (e:σ→ τ) (he:Function.Injective e) (v:τ→ℕ) {p:MvPolynomial σ K} {s:ℕ}:(rename e p).IsWeightedHomogeneous v s↔ p.IsWeightedHomogeneous (v∘e) s:=by
 classical
 have eq (m:σ →₀ ℕ):Finsupp.weight v (m.mapDomain e)=Finsupp.weight (v∘e) m:=by
   unfold Finsupp.weight;simp
 constructor
 · intro h m hm;rw [← eq];apply h;rw [← mem_support_iff,support_rename_of_injective he];exact Finset.mem_image_of_mem _ (mem_support_iff.mpr hm)
 · intro h m hm;rw [← mem_support_iff,support_rename_of_injective he] at hm;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hm;exact (eq a).trans (h (mem_support_iff.mp ha))
lemma d6 (p:iT K ι):(rename (Sum.inl:ι→ ι ⊕ κ) p).IsWeightedHomogeneous pDeg 0:=by apply (jY _ Sum.inl_injective _).mpr;intro m _;simp [Finsupp.weight_apply,pDeg,Function.comp_def]
lemma n2 [Fintype ι] [Fintype κ] {p:ak K ι κ} (hp:p.IsWeightedHomogeneous pDeg 0):rename Sum.inl (cD p)=p:=by
 let Q:Ideal (ak K ι κ):=aT K;let g:=(Ideal.Quotient.mkₐ K Q).comp (rename Sum.inl:iT K ι →ₐ[K] _)
 have he:g.comp cD=Ideal.Quotient.mkₐ K Q:=by
   apply algHom_ext;intro i
   cases i with
  |inl t=>simp [cD,g]
  |inr t =>
     simp only [AlgHom.comp_apply,cD,aeval_X,Sum.elim_inr,map_zero];change 0=Ideal.Quotient.mk Q (X (Sum.inr t));exact (Ideal.Quotient.eq_zero_iff_mem.mpr (show X (Sum.inr t)∈aT K from Ideal.subset_span ⟨t,rfl⟩)).symm
 have fir:rename Sum.inl (cD p) - p∈Q:=Ideal.Quotient.eq.mp (DFunLike.congr_fun he p)
 have z:=i4 (l:=0) (mem_irrelevant.mp fir);rw [(IsWeightedHomogeneous.sub (d6 _) hp).weightedHomogeneousComponent_same] at z;exact sub_eq_zero.mp z
lemma kJ (v:ι ⊕ κ→ℕ) (s:ℕ) {p:iT K ι}:rename Sum.inl p∈be K v (toLex ((0:ℤ),(s:ℤ)))↔ p∈weightedHomogeneousSubmodule K (v∘Sum.inl) s:=by
 rw [dj,mem_weightedHomogeneousSubmodule,← jY _ Sum.inl_injective v];constructor
 · intro h m hm;have e:=(h m (mem_support_iff.mpr hm)).2;change (_:ℤ)=(s:ℤ) at e
   exact_mod_cast e
 · intro h m hm
   exact ⟨Int.ofNat_inj.mpr (d6 p (mem_support_iff.mp hm)),
     Int.ofNat_inj.mpr (h (mem_support_iff.mp hm))⟩
lemma jV [Fintype ι] [Fintype κ] (v:ι ⊕ κ→ℕ) (I:Ideal (ak K ι κ)):f2 v I 0=an (weightedHomogeneousSubmodule K (v∘Sum.inl)) (aS I):=by
 ext s;let V:=weightedHomogeneousSubmodule K (v∘Sum.inl) s;let B:=be K v (toLex ((0:ℤ),(s:ℤ)));let f:V →ₗ[K] B:=(((rename Sum.inl).toLinearMap).comp V.subtype).codRestrict B
   (fun p=>(kJ v s).mpr p.2)
 have sur:Function.Surjective f:=by
   intro p
   have hp:p.val.IsWeightedHomogeneous pDeg 0:=by
     intro m hm;have e:=(dj.mp p.2 m (mem_support_iff.mpr hm)).1;change (_:ℤ)=0 at e;omega
   have eq:=n2 hp
   refine ⟨⟨cD p.val,(kJ v s).mp (by rw [eq]; exact p.2)⟩,Subtype.ext eq⟩
 let S:=bM (be K v) I (toLex ((0:ℤ),(s:ℤ)));let g:=S.mkQ.comp f
 have ker:g.ker=bM (weightedHomogeneousSubmodule K (v∘Sum.inl)) (aS I) s:=by
   ext x;change S.mkQ (f x)=0↔ _;rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];rfl
 have e:=(g.quotKerEquivOfSurjective (S.mkQ_surjective.comp sur)).finrank_eq;rw [ker] at e;simp only [f2,an,PowerSeries.coeff_mk];exact congrArg (Nat.cast:ℕ→ℚ) e.symm
lemma fv {v:ι ⊕ κ→ℕ} {I:Ideal (ak K ι κ)} (hi:am v I) (p:iT K ι) (hp:p∈aS I) (s:ℕ):weightedHomogeneousComponent (v∘Sum.inl) s p∈aS I:=by
 classical
 have eq:rename Sum.inl (weightedHomogeneousComponent (v∘Sum.inl) s p) =
     weightedHomogeneousComponent v s (rename Sum.inl p):=by
   ext m
   by_cases h:m∈Set.range (Finsupp.mapDomain (Sum.inl:ι→ ι ⊕ κ))
   · obtain ⟨a,rfl⟩:=h
     rw [coeff_rename_mapDomain _ Sum.inl_injective,coeff_weightedHomogeneousComponent,
       coeff_weightedHomogeneousComponent,coeff_rename_mapDomain _ Sum.inl_injective]
     simp [Finsupp.weight]; rfl
   · rw [coeff_rename_eq_zero _ _ _ (fun u hu=>(h ⟨u,hu⟩).elim),coeff_weightedHomogeneousComponent,
       coeff_rename_eq_zero _ _ _ (fun u hu=>(h ⟨u,hu⟩).elim),ite_self]
 change rename Sum.inl _∈I;rw [eq];exact hi.scalar_mem hp s
def fG {k α:Type} [Field k] (w:α→ℕ) (B:Ideal (iT k α)):ℚ:=by
 classical
 exact if h:∃ a:ℚ,∃ F,aD (an (weightedHomogeneousSubmodule k w) B) F ∧
   aK (ad k B) F a then h.choose else 0
lemma il {k α:Type} [Field k] [Fintype α] {w:α→ℕ} (hw:∀ i,0< w i) {B:Ideal (iT k α)} [B.IsPrime] (closed:∀ p∈B,∀ s,weightedHomogeneousComponent w s p∈B):0< fG w B∧∃ F,aD (an (weightedHomogeneousSubmodule k w) B) F∧aK (ad k B) F (fG w B):=by
 classical
 obtain ⟨F,a,rf,hf,ha⟩:=i2 w hw B closed
 have e:=(show ∃ a:ℚ,∃ F,aD (an (weightedHomogeneousSubmodule k w) B) F ∧
   aK (ad k B) F a from ⟨a,F,rf,hf⟩)
 obtain ⟨G,rg,hg⟩:=e.choose_spec;obtain rfl:=bS.injective (rf.trans rg.symm);simp only [fG,dif_pos e,← hf.unique hg];exact ⟨ha,F,rf,hf⟩
section Generic
variable {k α β L:Type} [Field k] [Field L] [Algebra k L]
variable (e:ak k α β →ₐ[k] L)
abbrev dF:=e.comp (rename Sum.inl:iT k α →ₐ[k] _)
abbrev bp:=IntermediateField.adjoin k ((dF e).range:Set L)
abbrev i8 (k α β:Type) [Field k]:=weightedHomogeneousSubmodule k (pDeg (ι:=α) (κ:=β))
def bh (J:Ideal (ak k α β)) (l:ℕ):Submodule (bp e) L :=
 Submodule.span _ {y|∃ p∈J,p∈i8 k α β l∧e p=y}
lemma eY {J:Ideal (ak k α β)} {l:ℕ} {p:ak k α β} (hp:p∈J) (hl:p∈i8 k α β l):e p∈bh e J l :=
 Submodule.subset_span ⟨p,hp,hl,rfl⟩
lemma qD (u:bp e):∃ a b:iT k α,dF e b≠0∧(u:L)=dF e a / dF e b:=by
 obtain ⟨r,hr,s,hs,eq⟩:=IntermediateField.mem_adjoin_iff_div.mp u.2;rw [Algebra.adjoin_eq] at hr hs;obtain ⟨a,rfl⟩:=hr;obtain ⟨b,rfl⟩:=hs
 by_cases hn:dF e b=0
 · exact ⟨0,1,by simp,by simpa [hn] using eq⟩
 · exact ⟨a,b,hn,eq⟩
lemma kR {J:Ideal (ak k α β)} {l:ℕ} {x:L} (h:x∈bh e J l):∃ b:iT k α,dF e b≠0∧∃ p∈J,p∈i8 k α β l∧e p=dF e b*x:=by
 have mul {p:ak k α β} (hp:p∈J) (hl:p∈i8 k α β l) (a:iT k α) :
     rename Sum.inl a*p∈J∧rename Sum.inl a*p∈i8 k α β l :=
   ⟨J.mul_mem_left _ hp,by simpa using (d6 a).mul hl⟩
 induction h using Submodule.span_induction with
|mem y hy =>
   obtain ⟨p,hp,hl,rfl⟩:=hy
   exact ⟨1,by simp,p,hp,hl,by simp⟩
|zero=>exact ⟨1,by simp,0,J.zero_mem,Submodule.zero_mem _,by simp⟩
|add y z _ _ hy hz =>
   obtain ⟨a,ha,p,hp,pl,ep⟩:=hy;obtain ⟨b,hb,r,hr,rl,er⟩:=hz;obtain ⟨mem₁,hl₁⟩:=mul hp pl b;obtain ⟨mem₂,hl₂⟩:=mul hr rl a
   refine ⟨a*b,by rw [map_mul]; exact mul_ne_zero ha hb,_,J.add_mem mem₁ mem₂,
     Submodule.add_mem _ hl₁ hl₂,?_⟩
   simp only [map_add,map_mul,ep,er];change dF e b*_+dF e a*_=_;ring
|smul u y _ hy =>
   obtain ⟨a,ha,p,hp,pl,ep⟩:=hy;obtain ⟨r,b,hb,eu⟩:=qD e u;obtain ⟨mem,hl⟩:=mul hp pl r
   refine ⟨a*b,by rw [map_mul]; exact mul_ne_zero ha hb,_,mem,hl,?_⟩
   simp only [map_mul,ep];change dF e r*_=_*((u:L)*y);rw [eu];field_simp
lemma kD {I J:Ideal (ak k α β)} (le:I≤ J) (l:ℕ):bh e I l≤ bh e J l:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨p,hp,hl,rfl⟩
 exact eY e (le hp) hl
lemma p7 [Fintype α] [Fintype β] {J:Ideal (ak k α β)} {v:α ⊕ β→ℕ} (hj:am v J) {l:ℕ} {x:ak k α β} (hx:x∈i8 k α β l):bh e (J⊔Ideal.span {x}) l=bh e J l⊔Submodule.span (bp e) {e x}:=by
 apply le_antisymm
 · apply Submodule.span_le.mpr
   rintro _ ⟨p,hp,hl,rfl⟩
   obtain ⟨z,hz,r,hr,eq⟩:=Submodule.mem_sup.mp hp;obtain ⟨b,rfl⟩:=Ideal.mem_span_singleton'.mp hr;let V:=i8 k α β;let _:GradedAlgebra V:=weightedGradedAlgebra k pDeg
   have H:=congrArg (fun y=>(DirectSum.decompose V y l:ak k α β)) eq
   have prod:(DirectSum.decompose V (b*x) l:ak k α β) =
       (DirectSum.decompose V b 0:ak k α β)*x:=by
     have h:=DirectSum.coe_decompose_mul_add_of_right_mem (a:=b) (i:=0) V hx
     exact (congrArg (fun n=>(DirectSum.decompose V (b*x) n:ak k α β)) (Nat.zero_add l)).symm.trans h
   rw [DirectSum.decompose_add,DirectSum.add_apply,Submodule.coe_add,prod,
     DirectSum.decompose_of_mem_same V hl] at H
   rw [← H,map_add,map_mul];apply Submodule.add_mem_sup
   · apply eY e _ (DirectSum.decompose V z l).2;exact (weightedDecomposition.decompose'_apply k pDeg z l).symm▸hj.projective_mem hz l
   · let b₀:=(DirectSum.decompose V b 0:ak k α β);have eqb:=n2 (DirectSum.decompose V b 0).2;let c:bp e:=⟨dF e (cD b₀),IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩
     exact Submodule.mem_span_singleton.mpr ⟨c,by change e (rename Sum.inl (cD b₀))*_=_; rw [eqb]⟩
 · apply sup_le (kD e le_sup_left l)
   exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (eY e
     (Ideal.mem_sup_right (Ideal.subset_span (by simp))) hx))
lemma mi {v:α ⊕ β→ℕ} (J:Ideal (ak k α β)) (l:ℕ) (h:∀ s:ℕ,∀ x∈be k v (toLex ((l:ℤ),(s:ℤ))),x∈J):f2 v J l=0:=by
 ext s;simp only [f2,PowerSeries.coeff_mk,map_zero,Nat.cast_eq_zero]
 have top:bM (be k v) J (toLex ((l:ℤ),(s:ℤ)))=⊤ :=
   top_unique fun y _=>h s y y.2
 unfold pieceRank;rw [top];exact Module.finrank_zero_of_subsingleton
lemma lP {v:α ⊕ β→ℕ} {l s:ℕ} {p:ak k α β} (h:p∈i8 k α β l):weightedHomogeneousComponent v s p∈be k v (toLex ((l:ℤ),(s:ℤ))):=by
 classical
 apply dj.mpr;intro m hm;rw [support_weightedHomogeneousComponent,Finset.mem_filter] at hm;exact ⟨Int.ofNat_inj.mpr (h (mem_support_iff.mp hm.1)),Int.ofNat_inj.mpr hm.2⟩
lemma oR [Fintype α] [Fintype β] {v:α ⊕ β→ℕ} (hv:∀ i,0< v i) {P J:Ideal (ak k α β)} (hp:P.IsPrime) (hb:am v J) (lt:aS P< aS J):en v J 0 (ad k (aS P)) 0:=by
 let B:=aS P;let D:=ad k B
 by_cases top:aS J=⊤
 · have jt:J=⊤:=J.eq_top_iff_one.mpr (by
     have h:(1:iT k α)∈aS J:=top▸Submodule.mem_top;change rename Sum.inl 1∈J at h
     simpa using h)
   refine ⟨0,?_,aK.zero _⟩
   rw [jt,show f2 v (⊤:Ideal (ak k α β)) 0=0 from mi _ 0 (by simp)]
   simp [aD]
 have dim (Q:Ideal (iT k α)) (hq:Q.IsPrime) (le:aS J≤ Q) :=
   bB (K:=k) (hp.comap _) hq (lt.trans_le le)
 obtain ⟨Q,hQ,le⟩:=Ideal.exists_le_maximal _ top;have pos:ad k Q< D:=dim Q hQ.isPrime le;let V:=weightedHomogeneousSubmodule k (v∘Sum.inl);let _:GradedAlgebra V:=weightedGradedAlgebra _ _;let _ (s:ℕ):FiniteDimensional k (V s):=Module.Finite.iff_fg.mpr
   (weightedHomogeneousSubmodule_fg k _ (fun i=>(hv (Sum.inl i)).ne') s)
 have h:=g3 V (D-1) (aS J) (fun s p h =>
   (weightedDecomposition.decompose'_apply k _ p s).symm▸fv hb p h s)
   (fun Q hQ le=>by have h:ad k Q< D:=dim Q hQ le; omega)
 obtain ⟨F,a,rf,hf⟩:=h
 refine ⟨F,?_,?_⟩
 · rw [jV]; exact rf
 · change aK D F 0
   exact (show D-1+1=D by omega)▸hf.weaken
lemma eP [Fintype β] (J:Ideal (ak k α β)) (l:ℕ):FiniteDimensional (bp e) (bh e J l):=by
 let S:=Submodule.span (bp e) (Set.range fun i:β=>e (X (Sum.inr i)))
 have fg:S.FG:=Submodule.fg_span (Set.finite_range _);let _:=Module.Finite.iff_fg.mpr (fg.pow l)
 have incl:bh e J l≤ S^l:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨p,hj,hp,rfl⟩
   clear hj;change p.IsWeightedHomogeneous pDeg l at hp
   induction hp using IsWeightedHomogeneous.induction_on with
  |zero=>simp
  |add f g _ _ hf hg=>rw [map_add]; exact Submodule.add_mem _ hf hg
  |monomial m a hd =>
     rw [← hd];clear hd
     induction m using Finsupp.induction with
    |zero =>
       rw [map_zero,pow_zero];change e (MvPolynomial.C a)∈(1:Submodule (bp e) L);rw [algHom_C]
       exact Submodule.mem_one.mpr ⟨algebraMap k (bp e) a,by simp⟩
    |single_add i n m _ _ ih =>
       rw [map_add,Finsupp.weight_single,monomial_single_add,map_mul,map_pow,pow_add];apply Submodule.mul_mem_mul _ ih
       cases i with
      |inl i =>
         change e (X (Sum.inl i))^n∈S^(n•(0:ℕ));rw [nsmul_zero,pow_zero];let c:bp e:=⟨dF e (X i),IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩;apply Submodule.mem_one.mpr
         exact ⟨c^n,by simp [c,dF]⟩
      |inr i =>
         change e (X (Sum.inr i))^n∈S^(n•(1:ℕ))
         simpa using Submodule.pow_mem_pow S (Submodule.subset_span (Set.mem_range_self i)) n
 exact Module.Finite.of_injective _ (Submodule.inclusion_injective incl)
lemma n6 [Fintype α] [Fintype β] {v:α ⊕ β→ℕ} (hv:∀ i,0< v i) {P:Ideal (ak k α β)} (hp:P.IsPrime) (ph:am v P) (ker:∀ l p,p∈i8 k α β l→(e p=0↔ p∈P)) (l:ℕ):en v P l (ad k (aS P)) ((Module.finrank (bp e) (bh e ⊤ l):ℚ)*fG (v∘Sum.inl) (aS P)):=by
 classical
 let B:=aS P;let D:=ad k B;let b:=fG (v∘Sum.inl) B;let _ (J:Ideal (ak k α β)):=eP e J l;let r (J:Ideal (ak k α β)):=(Module.finrank (bp e) (bh e J l):ℚ);have _:B.IsPrime:=hp.comap _;have kerB (u:iT k α):=ker 0 (rename Sum.inl u) (d6 u);have aux (J:Ideal (ak k α β)) (le:P≤ J) (hj:am v J) :
     en v J l D ((r ⊤-r J)*b):=by
   induction J using WellFoundedGT.induction with
  |ind J ih =>
     by_cases existsX:∃ (s:ℕ) (x:ak k α β),x∈be k v (toLex ((l:ℤ),(s:ℤ)))∧x∉J
     · obtain ⟨s,x,hx,nx⟩:=existsX
       have xl:x∈i8 k α β l:=by
         intro m hm;exact Int.ofNat_inj.mp (dj.mp hx m (mem_support_iff.mpr hm)).1
       let U:=J⊔Ideal.span {x};let H:=J.colon {x};have ch:am v H:=eC _ hj hx
       have inc:B≤ aS H:=fun y hy =>
         Submodule.mem_colon_singleton.mpr (J.mul_mem_right _ (le hy))
       obtain ⟨F,rf,hf⟩:=ih U (Submodule.lt_sup_iff_notMem.mpr nx) (le.trans le_sup_left)
         (hj.sup (Ideal.homogeneous_span _ _ (by simpa using (show SetLike.IsHomogeneousElem (be k v) x from ⟨_,hx⟩))))
       have eq:=kr hv hj hx (l:ℤ);rw [sub_self] at eq
       have add {a:ℚ} (h:en v H 0 D a):en v J l D (((r ⊤ - r U)*b)+a):=by
         obtain ⟨G,rg,hg⟩:=h
         refine ⟨F+q^s*G,?_,hf.add (by simpa using hg.shift (s:ℤ))⟩
         rw [eq];change bS _=_;rw [map_add,rf,show bS (q^s*G)=_ from rg.shift s,map_add]
       have space:=p7 e hj xl
       by_cases dep:e x∈bh e J l
       · have eqr:r U=r J:=by
           dsimp [r,U];rw [space,sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr dep))]
         obtain ⟨u,nu,p,pj,pl,ep⟩:=kR e dep
         have m:rename Sum.inl u*x - p∈P:=(ker l _
           ((show (rename Sum.inl u*x).IsWeightedHomogeneous pDeg l by
             simpa using (d6 u).mul xl).sub pl)).mp (by simp [dF] at ep; simp [ep])
         have uh:u∈aS H:=Submodule.mem_colon_singleton.mpr
           (show rename Sum.inl u*x∈J by simpa using J.add_mem (le m) pj)
         have lt:=lt_of_le_of_ne inc (fun eq=>nu ((kerB u).mpr (show u∈B by rw [eq]; exact uh)))
         simpa [eqr] using add (oR hv hp ch lt)
       · have same:aS H=B:=le_antisymm (by
           intro u hu;apply (kerB u).mp
           by_contra nz
           let c:bp e:=⟨dF e u,IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩;apply dep
           apply (Submodule.smul_mem_iff _ (show c≠0 from fun eq=>nz (congrArg Subtype.val eq))).mp
           have hh:rename Sum.inl u*x∈J:=Submodule.mem_colon_singleton.mp hu
           have m:=eY e hh (show rename Sum.inl u*x∈i8 k α β l by simpa using (d6 u).mul xl)
           rwa [map_mul] at m) inc
         have base:en v H 0 D b:=by
           obtain ⟨_,G,rg,hg⟩:=il (fun i=>hv (Sum.inl i)) (fv ph)
           exact ⟨G,by rw [jV,same]; exact rg,hg⟩
         have nr:r U=r J+1:=by
           have h:=(bh e J l).finrank_sup_add_finrank_inf_eq (Submodule.span (bp e) {e x})
           rw [← space,(Submodule.disjoint_span_singleton_of_notMem dep).eq_bot,finrank_bot,add_zero,
             finrank_span_singleton (show e x≠0 from fun eq=>dep (by rw [eq]; exact Submodule.zero_mem _))] at h
           dsimp [r,U]
           exact_mod_cast h
         convert add base using 1
         rw [nr]; ring
     · push Not at existsX
       have eq:bh e ⊤ l=bh e J l:=le_antisymm (by
         apply Submodule.span_le.mpr
         rintro _ ⟨p,_,pl,rfl⟩
         apply eY e _ pl;have hh:=kH.mp hj;let _:=weightedGradedAlgebra k v
         have hs:J.IsHomogeneous (weightedHomogeneousSubmodule k v):=fun s x h =>
           (weightedDecomposition.decompose'_apply k v x s).symm▸hh.2 x h s
         exact (mem_iff_weightedHomogeneousComponent_mem k v hs p).mpr fun s =>
           existsX s _ (lP pl)) (kD e le_top l)
       have eqr:r ⊤=r J:=congrArg (fun S:Submodule (bp e) L=>(Module.finrank (bp e) S:ℚ)) eq
       rw [eqr,sub_self,zero_mul]
       exact ⟨0,by rw [mi J l existsX]; simp [aD],aK.zero _⟩
 have zero:bh e P l=⊥:=by
   apply bot_unique (Submodule.span_le.mpr ?_)
   rintro _ ⟨p,hp,hl,rfl⟩
   exact (ker l p hl).mpr hp
 have rz:r P=0:=by
   dsimp [r]; rw [zero,finrank_bot,Nat.cast_zero]
 simpa only [rz,sub_zero] using aux P le_rfl ph
lemma lC (i j:ℕ):bh e ⊤ i*bh e ⊤ j≤ bh e ⊤ (i+j):=by
 apply Submodule.mul_le.mpr;intro a ha b hb;obtain ⟨u,nu,p,_,pl,ep⟩:=kR e ha;obtain ⟨v,nv,r,_,rl,er⟩:=kR e hb;let c:bp e:=⟨dF e (u*v),IntermediateField.subset_adjoin k _ ⟨u*v,rfl⟩⟩
 have nc:c≠0:=by
   intro h;have h':=congrArg Subtype.val h
   exact (mul_ne_zero nu nv) (by simpa [c] using h')
 apply (Submodule.smul_mem_iff _ nc).mp;have m:=eY e (Submodule.mem_top:p*r∈(⊤:Ideal _)) (pl.mul rl);rw [map_mul,ep,er] at m;change dF e (u*v)*(a*b)∈_;rw [map_mul]
 convert m using 1
 ring
set_option maxHeartbeats 1000000 in
lemma kZ [Fintype α] [Fintype β] {w:α→ℕ} {μ:β→ℤ} {C:ℕ} (hw:∀ i,0< w i) (hC:∀ t,0<(C:ℤ)+μ t) {P:Ideal (ak k α β)} (hp:P.IsPrime) (ph:am (aA C w μ) P) (hn:¬ aT k≤ P) (dim:ad k (aS P)=ad k P - 1) (ker:∀ l p,p∈i8 k α β l→(e p=0↔ p∈P)) (t:β) (et:e (X (Sum.inr t))=1):bX w μ C P=(Module.finrank (bp e) (IntermediateField.adjoin (bp e) (e.range:Set L)):ℚ)*fG w (aS P)∧0< bX w μ C P:=by
 classical
 let E:=bp e;let Y:=IntermediateField.adjoin E (e.range:Set L);let V:=bh e ⊤;let b:=fG w (aS P);have _:(aS P).IsPrime:=hp.comap _;have cl:=fv (v:=aA C w μ) ph;have pos:0< b:=(il hw cl).1;let _ (i:ℕ):=eP e ⊤ i
 have v1:1∈V 1:=by
   rw [← et]; exact eY e Submodule.mem_top (isWeightedHomogeneous_X k pDeg (Sum.inr t))
 have mono:Monotone V:=monotone_nat_of_le_succ (fun i y hy=>by
   simpa using lC e i 1 (Submodule.mul_mem_mul hy v1))
 have ranks:∀ᶠ i:ℕ in Filter.atTop,bX w μ C P=(Module.finrank E (V i):ℚ)*b:=by
   filter_upwards [f7 hw hC hp ph hn] with i hi
   obtain ⟨F,rf,hf⟩:=hi;obtain ⟨G,rg,hg⟩:=n6 e (c8 hw hC) hp ph ker i;obtain rfl:=bS.injective (rf.trans rg.symm);rw [dim] at hg;exact hf.unique hg
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp ranks;let n:=N+1;have hn':N≤ n:=Nat.le_succ _
 have stable (i:ℕ) (hi:n≤ i):V n=V i:=by
   apply Submodule.eq_of_le_of_finrank_eq (mono hi)
   exact_mod_cast mul_right_cancel₀ pos.ne' ((hN n hn').symm.trans (hN i (hn'.trans hi)))
 let A:Subalgebra E (L) :=
   { (V n) with
     one_mem':=mono (Nat.succ_le_succ (Nat.zero_le N)) v1
     mul_mem':=fun {x y} hx hy=>(stable (n+n) (Nat.le_add_right _ _)) ▸
       lC e n n (Submodule.mul_mem_mul hx hy)
     algebraMap_mem':=fun r=>by
       simpa [Algebra.algebraMap_eq_smul_one] using (V n).smul_mem r (mono (Nat.succ_le_succ (Nat.zero_le N)) v1) }
 let _:FiniteDimensional E A:=eP e ⊤ n;let U:=Algebra.IsAlgebraic.toIntermediateField A
 have range_mem (p:ak k α β):e p∈U:=by
   induction p using MvPolynomial.induction_on with
  |C a =>
     rw [algHom_C];exact U.algebraMap_mem (algebraMap k E a)
  |add p r hp hr=>rw [map_add]; exact U.add_mem hp hr
  |mul_X p i hp =>
     rw [map_mul];apply U.mul_mem hp
     cases i with
    |inl i =>
       let a:E:=⟨dF e (X i),IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩
       simpa [a,dF] using U.algebraMap_mem a
    |inr i =>
       exact mono (Nat.succ_le_succ (Nat.zero_le N))
         (eY e Submodule.mem_top (isWeightedHomogeneous_X k pDeg (Sum.inr i)))
 have eq:V n=Y.toSubalgebra.toSubmodule:=by
   apply le_antisymm
   · apply Submodule.span_le.mpr
     rintro _ ⟨p,_,_,rfl⟩
     exact IntermediateField.subset_adjoin E _ ⟨p,rfl⟩
   · have le:Y≤ U:=IntermediateField.adjoin_le_iff.mpr (fun _ ⟨p,hp⟩=>hp▸range_mem p)
     exact le
 have d:=(LinearEquiv.ofEq _ _ eq).finrank_eq;change Module.finrank E (V n)=Module.finrank E Y at d
 have eqn:=(hN n hn').trans (congrArg (fun r:ℕ=>(r:ℚ)*b) d)
 have _:FiniteDimensional E Y:=by
   change FiniteDimensional E Y.toSubalgebra.toSubmodule;rw [← eq]; exact eP e ⊤ n
 exact ⟨eqn,eqn▸mul_pos (by exact_mod_cast (Module.finrank_pos:0< Module.finrank E Y)) pos⟩
end Generic
lemma nL {k σ R:Type} [Field k] [CommRing R] [Algebra k R] (e f:MvPolynomial σ k →ₐ[k] R) (u:R) (v:σ→ℕ) (hx:∀ i,f (X i)=u^(v i)*e (X i)) {p:MvPolynomial σ k} {l:ℕ} (hl:p.IsWeightedHomogeneous v l):f p=u^l*e p:=by
 induction hl using IsWeightedHomogeneous.induction_on with
|zero=>simp
|add p r _ _ hp hr=>rw [map_add,map_add,hp,hr,mul_add]
|monomial m a hd =>
   rw [← hd,monomial_eq];simp only [map_mul,algHom_C,Finsupp.prod,map_prod,map_pow,hx,mul_pow,Finset.prod_mul_distrib]
   have eq:(∏ x∈m.support,(u^(v x))^(m x))=u^(Finsupp.weight v m):=by
     rw [Finsupp.weight_apply];simp only [Finsupp.sum,nsmul_eq_mul,← pow_mul];rw [← Finset.prod_pow_eq_pow_sum];apply Finset.prod_congr rfl;intro i _;rw [Nat.mul_comm]; rfl
   rw [eq];ring
section ChartComparison
variable {k α β L:Type} [Field k] [Field L] [Algebra k L] (φ:iT k α →ₐ[k] L) (z:β→ L)
def fR (t:β):ak k α β →ₐ[k] L :=
 aeval (Sum.elim (fun i=>φ (X i)) (fun j=>z j / z t))
lemma jS (t:β):dF (fR φ z t)=φ:=by apply algHom_ext;intro i;simp [dF,fR]
lemma mO (t:β) (ht:z t≠0) (l:ℕ) (p:ak k α β) (hl:p∈i8 k α β l):fR φ z t p=0↔ p∈dG φ z:=by
 let c:L →ₐ[k] aJ L:=IsScalarTower.toAlgHom k L _;let u:=coneX L*c (z t);have nx:coneX L≠0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) _)).mpr Polynomial.X_ne_zero;have nc:=(map_ne_zero_iff c c.injective).mpr ht
 have eq:=nL (c.comp (fR φ z t)) (bb φ z) u pDeg (by
   intro i
   cases i with
  |inl i=>simp [bb,fR,pDeg,c]
  |inr j =>
     simp only [bb,fR,pDeg,aeval_X,Sum.elim_inr,AlgHom.comp_apply,pow_one,map_div₀];change coneX L*c (z j)=coneX L*c (z t)*(c (z j) / c (z t))
     field_simp) hl
 change _↔ bb φ z p=0;rw [eq,mul_eq_zero,or_iff_right (pow_ne_zero _ (mul_ne_zero nx nc))];exact (map_eq_zero_iff c c.injective).symm
lemma pS (t:β) (ht:z t≠0):aS (dG φ z)=RingHom.ker φ.toRingHom:=by ext p;change rename Sum.inl p∈dG φ z↔ φ p=0;rw [← mO φ z t ht 0 _ (d6 p)];change dF (fR φ z t) p=0↔ _;rw [jS]
lemma lI (t:β) (ht:z t≠0):¬ aT k≤ dG φ z:=by
 intro h;have eq:=(mO φ z t ht 1 _ (isWeightedHomogeneous_X k pDeg (Sum.inr t))).mpr
   (h (Ideal.subset_span ⟨t,rfl⟩))
 simp [fR,ht] at eq
lemma oQ (t:β) (gen:IntermediateField.adjoin k ((φ.range:Set L) ∪ Set.range (fun j=>z j / z t))=⊤):IntermediateField.adjoin k (((dF (fR φ z t)).range:Set L) ∪ Set.range (fun j:β=>fR φ z t (X (Sum.inr j))))=⊤:=by
 rw [jS]
 simpa only [fR,aeval_X,Sum.elim_inr] using gen
end ChartComparison
set_option maxHeartbeats 1000000 in
lemma jv {n d:ℕ} {β:Type} [Fintype β] (φ:iT ℚ (SW.aj n) →ₐ[ℚ] SW.a1 d) (z:β→ SW.a1 d) (t:β) (ht:z t≠0) (gen:IntermediateField.adjoin ℚ ((φ.range:Set _) ∪ Set.range (fun j=>z j / z t))=⊤) (f:Fin n→ℤ) (hf:StrictMono f) (μ:β→ℤ) (C:ℕ) (hC:∀ i,0<(C:ℤ)+μ i) (hb:am (aA C (SW.aI f) μ) (dG φ z)):(∏ i:SW.aj n,(SW.aI f i:ℚ))*bX (SW.aI f) μ C (dG φ z)=(∏ i:SW.aj n,(SW.aI f i:ℚ))*SW.dk φ (SW.aI f) (SW.bt hf)*SW.bE φ:=by
 let P:=dG φ z;let w:=SW.aI f;have hw:=SW.bt hf;have hp:P.IsPrime:=RingHom.ker_isPrime _;have ir:=lI φ z t ht;have dp:=iQ φ z t ht gen
 have dim:ad ℚ P - 1=d:=by rw [show ad ℚ P=d+1 from dp]; omega
 have base:=pS φ z t ht
 have img:ad ℚ (aS P)=SW.bk φ:=by
   rw [show aS P=_ from base];exact congrArg Cardinal.toNat (Ideal.quotientKerEquivRange φ).trdeg_eq
 have eq:bX w μ C P=SW.dk φ w hw*SW.bE φ:=by
   by_cases finite:0< SW.bE φ
   · let e:=fR φ z t
     have degree:Module.finrank (bp e) (SW.a1 d)=SW.bE φ:=by
       unfold bp;rw [show dF e=φ from jS φ z t];rfl
     have hd:=(SW.e3 φ).mp finite
     have num:=(kZ e hw hC hp hb ir (img.trans (hd.trans dim.symm))
       (mO φ z t ht) t (by simp [e,fR,ht])).1
     let Y:=IntermediateField.adjoin (bp e) (e.range:Set (SW.a1 d))
     have all:Y=⊤:=by
       have le:IntermediateField.adjoin ℚ (((dF e).range:Set _) ∪
           Set.range (fun j:β=>e (X (Sum.inr j))))≤ Y.restrictScalars ℚ:=by
         apply IntermediateField.adjoin_le_iff.mpr
         rintro y (⟨b,rfl⟩|⟨j,rfl⟩)
         · change e (rename Sum.inl b)∈Y;exact IntermediateField.subset_adjoin (bp e) (e.range:Set (SW.a1 d)) ⟨_,rfl⟩
         · change e (X (Sum.inr j))∈Y;exact IntermediateField.subset_adjoin (bp e) (e.range:Set (SW.a1 d)) ⟨_,rfl⟩
       rw [show IntermediateField.adjoin ℚ _=⊤ from oQ φ z t gen] at le
       exact top_unique fun _ _=>le trivial
     have degY:Module.finrank (bp e) Y=SW.bE φ:=by
       rw [all];exact (IntermediateField.topEquiv:(⊤:IntermediateField (bp e) _) ≃ₐ[bp e] (SW.a1 d)).toLinearEquiv.finrank_eq.trans degree
     have cl:=fv hb;rw [base] at cl;obtain ⟨G,rg,hg⟩:=SW.cS φ w hw cl;have _:=SW.k5 φ;obtain ⟨_,F,rf,h⟩:=il hw cl;obtain rfl:=bS.injective (rf.trans rg.symm);rw [num,degY,show aS P=_ from base,h.unique hg,mul_comm]
   · have hlt:SW.bk φ< d:=lt_of_le_of_ne (SW.jd φ)
         (fun eq=>finite ((SW.e3 φ).mpr eq))
     rw [im hw hC hp hb ir (by rw [img,dim]; exact hlt),
       Nat.eq_zero_of_not_pos finite,Nat.cast_zero,mul_zero]
 rw [eq,mul_assoc]
lemma r9 {n:ℕ} {β:Type} [Fintype β] (below:Perm n→ Perm n→ Prop) (u v w:Perm n) (hu:below u w) (hv:below v w) (f:Fin n→ℤ) (hf:StrictMono f) (z:β→ SW.a1 (SW.af u v w)) (t:β) (ht:z t≠0) (gen:IntermediateField.adjoin ℚ (((SW.aq u v w).range:Set _) ∪ Set.range (fun j=>z j / z t))=⊤) (μ:β→ℤ) (C:ℕ) (hC:∀ i,0<(C:ℤ)+μ i) (hb:am (aA C (SW.aI f) μ) (dG (SW.aq u v w) z)):(∏ i:SW.aj n,(SW.aI f i:ℚ))*bX (SW.aI f) μ C (dG (SW.aq u v w) z)=SW.c2 below f hf u v w:=by simpa [SW.c2,hu,hv] using jv (SW.aq u v w) z t ht gen f hf μ C hC hb
section Intrinsic
variable {k α β:Type} [Field k]
end Intrinsic
end
end OMA.S_arxiv_2608_17378.SS
namespace OMA.S_arxiv_2608_17378.SW.SD
open Matrix MvPolynomial GD
noncomputable section
variable {n:ℕ}
def markStep (p:Perm n × List (Fin (n-1) × Bool)) (i:Fin (n-1)) :=
 if p.1 (adjacentPositions i).2< p.1 (adjacentPositions i).1 then
   (p.1*a6 i,(i,true) :: p.2) else (p.1,(i,false) :: p.2)
def gF (l:List (Fin (n-1) × Bool)):=(l.filter (! ·.2)).length
lemma sK (l:List (Fin (n-1))) (z w:Perm n) (red:IsReducedWordFor l w) (below:a3 z w) (acc:List (Fin (n-1) × Bool)):gF (l.reverse.foldl markStep (z,acc)).2+inversionLength z=inversionLength w+gF acc∧(z=w→(l.reverse.foldl markStep (z,acc)).2=(l.map (·,true)) ++ acc):=by
 induction l using List.reverseRecOn generalizing z w acc with
|nil =>
   obtain ⟨rfl,_⟩:=red;have h:=below.length_le;simp only [pE,dK,Nat.le_zero] at h;simp [h]
|append_singleton l i ih =>
   let p:=wordProduct l
   have e:w=p*a6 i:=by simpa [p] using red.1.symm
   subst w
   have ne:(adjacentPositions i).1≠(adjacentPositions i).2:=by simp [adjacentPositions,Fin.ext_iff]
   have len:=bq l;change inversionLength p≤ l.length at len
   have eq:l.length+1=inversionLength (p*a6 i):=by simpa using red.2
   have up:p (adjacentPositions i).1< p (adjacentPositions i).2:=by
     rcases lt_or_gt_of_ne (p.injective.ne ne) with h|h
     · exact h
     · have:=aU _ _ h; omega
   have plen:=aY _ _ up
   have red':IsReducedWordFor l p:=⟨rfl,by omega⟩
   have lift:=(oa i up).mp below;simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.foldl_cons]
   by_cases h:z (adjacentPositions i).2< z (adjacentPositions i).1
   · have down:=aU z i h
     have bz:a3 (z*a6 i) p:=by
       rcases lift with hv|hv
       · apply a3.trans _ hv
         exact Relation.ReflTransGen.single ⟨(adjacentPositions i).1,(adjacentPositions i).2,Nat.lt_succ_self i.val,by simp [a6,mul_assoc],down.symm⟩
       · exact hv.1
     obtain ⟨H,D⟩:=ih _ _ red' bz ((i,true)::acc);simp only [markStep,h,if_true];constructor
     · simp [gF,markStep] at H ⊢; omega
     · rintro rfl
       simpa [markStep] using D (by simp [mul_assoc])
   · have va:=aY z i ((lt_or_gt_of_ne (z.injective.ne ne)).resolve_right h)
     have bz:=lift.resolve_right (fun ⟨_,bad⟩=>by omega)
     obtain ⟨H,_⟩:=ih _ _ red' bz ((i,false)::acc);simp only [markStep,h,if_false];constructor
     · simp [gF,markStep] at H ⊢; omega
     · rintro rfl; simp [a6,Equiv.Perm.mul_apply,up] at h
lemma kT (w:Perm n):IsReducedWordFor (ar w) w:=by simpa [ar,aC] using (aC w).choose_spec
lemma oy {z w:Perm n} (hz:a3 z w):gF (ap z (ar w))+inversionLength z=inversionLength w:=by simpa [ap,markStep,a6,gF] using (sK _ z w (kT w) hz []).1
lemma pL (w:Perm n):ap w (ar w)=(ar w).map (·,true):=by simpa [ap,markStep,a6] using (sK _ w w (kT w) (a3.refl w) []).2 rfl
def permMat {R:Type} [Zero R] [One R] (w:Perm n):Sq n R :=
 fun i j=>if i=w j then 1 else 0
def colStep {d:ℕ} (p:Sq n (a1 d) × ℕ) (s:Fin (n-1) × Bool) :=
 let (a,b):=adjacentPositions s.1
 if s.2 then (p.1.submatrix id (Equiv.swap a b),p.2)
 else (p.1.updateCol a (fun r=>p.1 r a+parameter d p.2*p.1 r b),p.2+1)
lemma oP (d:ℕ) (w:Perm n) (offset:ℕ):al (d:=d) (ap w (ar w)) offset=(permMat w,offset):=by
 have run (l:List (Fin (n-1))) (v:Perm n) :
     (l.map (·,true)).foldl colStep (permMat (R:=a1 d) v,offset) =
       (permMat (v*wordProduct l),offset):=by
   induction l generalizing v with
  |nil=>simp
  |cons i l ih =>
     change (l.map (·,true)).foldl colStep (permMat (v*a6 i),offset)=_;rw [ih,fV,mul_assoc]
 have one:permMat (R:=a1 d) (1:Perm n)=1:=by
   ext i j; rw [Matrix.one_apply]; rfl
 rw [pL];change ((ar w).map (·,true)).foldl colStep (1,offset)=_;rw [← one,run,(kT w).1,one_mul]
lemma pQ {K:Type} [Field K] (w:Perm n):c0 w (permMat (R:=K) w)=1:=by
 unfold c0;rw [List.foldl_fixed']
 · ext i j;simp [permMat,Matrix.one_apply]
 · intro j;rw [List.foldl_fixed']
   · ext i s
     by_cases h:s=j
     · subst s; simp [permMat]
     · simp [h]
   · intro k
     split
     · rename_i h
       have zero:permMat (R:=K) w (w k) j=0:=by simp [permMat,h.ne]
       simp [zero]
     · rfl
lemma oX (w:Perm n):aE w w w=aF _ w 0:=by simp [aE,oP,pQ]
def pairs (n:ℕ):=(List.finRange n).product (List.finRange n)
def test (w:Perm n) (p:Fin n × Fin n):=decide (p.1< p.2∧w.symm p.1< w.symm p.2)
def aO (w:Perm n):=(pairs n).filter (test w)
lemma bO (w:Perm n) (p:Fin n × Fin n):p∈aO w↔ p.1< p.2∧w.symm p.1< w.symm p.2:=by rcases p with ⟨i,j⟩; simp [aO,pairs,test]
lemma e7 (w:Perm n):(aO w).Nodup :=
 ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _
lemma eV (w:Perm n):(aO w).length=af w w w:=by
 classical
 let A:=Finset.univ.filter (fun p:Fin n × Fin n=>p.1< p.2)
 let pred:=fun p:Fin n × Fin n=>w.symm p.1< w.symm p.2
 have e:(aO w).toFinset=A.filter pred:=by
   ext p; simp [A,pred,bO]
 have no:A.filter (fun p=>¬ pred p)=d3 w⁻¹:=by
   ext ⟨i,j⟩;simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,pred,ci,Equiv.Perm.inv_def]
   exact and_congr_right fun h=>⟨fun hh=>lt_of_le_of_ne (le_of_not_gt hh) (w.symm.injective.ne h.ne'),LT.lt.asymm⟩
 have eq:=Finset.card_filter_add_card_filter_not (s:=A) pred;rw [← e,List.toFinset_card_of_nodup (e7 w),no,← bD,c5] at eq;have sz:Fintype.card (aj n)=A.card:=Fintype.card_subtype _;unfold af; omega
def oo (d:ℕ) (p:Sq n (a1 d) × ℕ) (ij:Fin n × Fin n) :=
 (p.1+Matrix.single ij.1 ij.2 (parameter d p.2),p.2+1)
lemma s1 (d:ℕ) (l:List (Fin n × Fin n)) (hl:l.Nodup) (p:Sq n (a1 d) × ℕ) (a:Fin n × Fin n):(l.foldl (oo d) p).1 a.1 a.2=p.1 a.1 a.2+if a∈l then parameter d (p.2+l.idxOf a) else 0:=by
 induction l generalizing p with
|nil=>simp
|cons b l ih =>
   rw [List.foldl_cons,ih hl.of_cons]
   by_cases h:a=b
   · subst b; simp [oo,hl.notMem]
   · have h':b≠a:=Ne.symm h
     have nz:¬(b.1=a.1∧b.2=a.2):=fun z=>h' (Prod.ext z.1 z.2)
     simp [oo,nz,h,h',Nat.add_assoc,Nat.add_comm 1]
lemma bL (w:Perm n) (d k:ℕ) (i j:Fin n):aF d w k i j=(1:Sq n (a1 d)) i j+if (i,j)∈aO w then parameter d (k+(aO w).idxOf (i,j)) else 0:=by
 have e:=(List.foldl_filter (l:=pairs n) (p:=test w) (f:=oo d) (init:=(1,k))).symm
 simpa only [aF,pairs,List.product,test,oo,aO,decide_eq_true_eq] using
   (congrArg (fun x:Sq n (a1 d) × ℕ=>x.1 i j) e).trans
     (s1 d (aO w) (e7 w) (1,k) (i,j))
lemma p2 (w:Perm n) (d k:ℕ) (p:aj n):aF d w k p.1.1 p.1.2=if p.val∈aO w then parameter d (k+(aO w).idxOf p.val) else 0:=by simpa [p.2.ne] using bL w d k p.1.1 p.1.2
def gR (w:Perm n):Finset (aj n) :=
 Finset.univ.filter fun p=>w.symm p.1.1< w.symm p.1.2
def jJ (w:Perm n) (i:Fin (af w w w)):aj n :=
 let p:=(aO w)[i.val]'(by rw [eV]; exact i.isLt)
 ⟨p,((bO w p).mp (List.getElem_mem _)).1⟩
lemma mV (w:Perm n) (i:Fin (af w w w)):(aO w).idxOf (jJ w i).val=i.val :=
 (e7 w).idxOf_getElem _ _
def ek (w:Perm n):MvPolynomial (aj n) ℚ →ₐ[ℚ] MvPolynomial (Fin (af w w w)) ℚ :=
 aeval fun p=>if h:p.val∈aO w then
   X ⟨(aO w).idxOf p.val,eV w▸List.idxOf_lt_length_of_mem h⟩ else 0
lemma rC (w:Perm n) (i:Fin (af w w w)):ek w (X (jJ w i))=X i:=by
 have h:(jJ w i).val∈aO w:=List.getElem_mem _;simp only [ek,aeval_X,dif_pos h]
 congr 1
 exact Fin.ext (mV w i)
lemma o5 (w:Perm n):aq w w w=(IsScalarTower.toAlgHom ℚ _ _).comp (ek w):=by
 ext p
 simp only [aq,aeval_X,oX,p2,zero_add,AlgHom.comp_apply,
   ek,IsScalarTower.coe_toAlgHom']
 by_cases h:p.val∈aO w
 · have hi:(aO w).idxOf p.val< af w w w:=eV w▸List.idxOf_lt_length_of_mem h;simp [h,parameter,hi]
 · simp [h]
lemma k6 (w:Perm n):bE (aq w w w)=1:=by
 let d:=af w w w;let E:=IntermediateField.adjoin ℚ ((aq w w w).range:Set (a1 d))
 have mem (p:MvPolynomial (Fin d) ℚ):algebraMap _ (a1 d) p∈E:=by
   apply IntermediateField.subset_adjoin
   refine ⟨rename (jJ w) p,?_⟩
   rw [o5]
   have eq:(ek w).comp (rename (jJ w))=AlgHom.id ℚ _:=by ext i; simp [rC]
   exact congrArg (algebraMap _ (a1 d)) (DFunLike.congr_fun eq p)
 have top:E=⊤:=by
   apply top_unique;intro x _;obtain ⟨a,b,h⟩:=IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin d) ℚ)) x;rw [← h,IsFractionRing.mk'_eq_div];exact E.div_mem (mem a) (mem b)
 change Module.finrank E _=_
 exact (congrArg (fun L:IntermediateField ℚ (a1 d)=>Module.finrank L (a1 d)) top).trans IntermediateField.finrank_top
section Coordinates
variable {ι:Type} [DecidableEq ι]
def f4 (s:Finset ι):Ideal (MvPolynomial ι ℚ) :=
 Ideal.span (X '' {i|i∉s})
def gl (s:Finset ι):MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
 aeval fun i=>if i∈s then X i else 0
lemma jR (s:Finset ι):f4 s=RingHom.ker (gl s).toRingHom:=by
 apply le_antisymm
 · apply Ideal.span_le.mpr
   rintro _ ⟨i,hi,rfl⟩
   change gl s (X i)=0;simp [gl,show i∉s from hi]
 · intro p hp;let π:=Ideal.Quotient.mkₐ ℚ (f4 s)
   have eq:π.comp (gl s)=π:=by
     ext i
     by_cases h:i∈s
     · simp [gl,h]
     · have hz:π (X i)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,h,rfl⟩);simp [gl,h,hz]
   apply Ideal.Quotient.eq_zero_iff_mem.mp;change π p=0
   rw [← DFunLike.congr_fun eq p,AlgHom.comp_apply,show gl s p=0 from hp,map_zero]
omit [DecidableEq ι] in
lemma rq (s:Finset ι) (wt:ι→ℕ):let _:=weightedGradedAlgebra ℚ wt
   (f4 s).IsHomogeneous (weightedHomogeneousSubmodule ℚ wt):=by
 let _:=weightedGradedAlgebra ℚ wt;apply Ideal.homogeneous_span
 rintro _ ⟨i,_,rfl⟩
 exact ⟨_,isWeightedHomogeneous_X ℚ wt i⟩
end Coordinates
lemma oO (w:Perm n):RingHom.ker (aq w w w).toRingHom=f4 (gR w):=by
 rw [jR]
 have eq:(rename (jJ w)).comp (ek w)=gl (gR w):=by
   apply MvPolynomial.algHom_ext;intro p
   have mem:p.val∈aO w↔ p∈gR w:=by simp [bO,gR,p.2]
   by_cases h:p.val∈aO w
   · simp only [AlgHom.comp_apply,ek,aeval_X,dif_pos h,rename_X,gl,if_pos (mem.mp h)]
     congr 1
     apply Subtype.ext;exact List.getElem_idxOf _
   · simp [ek,gl,h,mt mem.mpr h]
 ext p;change aq w w w p=0↔ gl (gR w) p=0;rw [o5,← eq,AlgHom.comp_apply,AlgHom.comp_apply]
 have inj:Function.Injective (jJ w):=fun a b h =>
   Fin.ext (by simpa only [mV] using congrArg (fun p:aj n=>(aO w).idxOf p.val) h)
 exact ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).trans (map_eq_zero_iff _ (rename_injective _ inj)).symm)
section Hilbert
variable {ι:Type} [DecidableEq ι] [fi:Fintype ι]
omit [DecidableEq ι] in
include fi in
lemma rK (wt:ι→ℕ) (hw:∀ i,0< wt i) (s:Finset ι):aD (an (weightedHomogeneousSubmodule ℚ wt) (f4 s)) (∏ i∈s,(1 - q^wt i)⁻¹):=by
 classical
 let G:=weightedHomogeneousSubmodule ℚ wt;let _:=weightedGradedAlgebra ℚ wt
 let _ (m:ℕ):FiniteDimensional ℚ (G m) :=
   Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ wt (fun i=>(hw i).ne') m)
 induction s using Finset.induction_on with
|empty =>
   let I:=f4 (∅:Finset ι)
   have mem (p:MvPolynomial ι ℚ):p∈I↔ constantCoeff p=0:=by
     change p∈Ideal.span _↔ _;rw [mem_ideal_span_X_image];constructor
     · intro h
       by_contra hn
       obtain ⟨i,_,hi⟩:=h 0 (mem_support_iff.mpr hn);exact hi rfl
     · intro hp m hm
       have hn:m≠0:=fun e=>(mem_support_iff.mp hm) (e▸hp)
       obtain ⟨i,hi⟩:=Function.ne_iff.mp (show (fun i=>m i)≠0 from fun e=>hn (DFunLike.ext' e))
       exact ⟨i,by simp,hi⟩
   let T:=(lcoeff (σ:=ι) ℚ 0).comp (G 0).subtype
   have ker:bM G I 0=LinearMap.ker T:=by ext x; exact mem x.val
   have surj:Function.Surjective T:=fun a=>⟨⟨C a,isWeightedHomogeneous_C _ _⟩,by simp [T]⟩
   have rank:pieceRank G I 0=1:=by
     unfold pieceRank;rw [ker,(T.quotKerEquivOfSurjective surj).finrank_eq,Module.finrank_self]
   have eq:=eK G I (fun m hm p h=>(mem p).mpr (by
     by_contra hn
     have hh:=(mem_weightedHomogeneousSubmodule ℚ wt m p).mp h hn;simp only [map_zero] at hh
     omega))
   change aD (an G I) _;rw [eq,rank]; simp [GD.aD]
|insert i s hi ih =>
   let I:=f4 (insert i s)
   have x:X i∉I:=by
     rw [show I=_ from jR (insert i s)];simp [RingHom.mem_ker,gl]
   have prime:I.IsPrime:=by rw [show I=_ from jR (insert i s)]; exact RingHom.ker_isPrime _
   have colon:I.colon {X i}=I:=by
     ext p;rw [Submodule.mem_colon_singleton]
     exact ⟨fun h=>(prime.mem_or_mem h).resolve_right x,fun h=>I.mul_mem_right _ h⟩
   have cut:I⊔Ideal.span {X i}=f4 s:=by
     change Ideal.span _⊔Ideal.span _=Ideal.span _;rw [← Ideal.span_union]
     congr 1
     ext p;simp only [Set.mem_union,Set.mem_image,Set.mem_ofPred_eq,Finset.mem_insert,not_or,Set.mem_singleton_iff];constructor
     · rintro (⟨j,⟨_,hj⟩,rfl⟩|rfl)
       · exact ⟨j,hj,rfl⟩
       · exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,rfl⟩
       by_cases e:j=i
       · simp [e]
       · exact Or.inl ⟨j,⟨e,hj⟩,rfl⟩
   have eq:=jp G (rq (insert i s) wt) (isWeightedHomogeneous_X ℚ wt i);change an G (I⊔Ideal.span {X i})+_*an G (I.colon {X i})=an G I at eq;rw [cut,colon] at eq
   have nz:1 - PowerSeries.X^wt i≠(0:bo):=by
     intro e;have hh:=congrArg (PowerSeries.constantCoeff (R:=ℚ)) e;simp [(hw i).ne'] at hh
   have nF:=(map_ne_zero_iff dt (IsFractionRing.injective bo f0)).mpr nz;change aD (an G I) _;unfold GD.aD at ih ⊢;rw [Finset.prod_insert hi,map_mul,map_inv₀,ih,map_sub,map_pow,map_one,fF];rw [← map_one dt,← map_pow,← map_sub,inv_mul_eq_iff_eq_mul₀ nF];rw [← map_mul]
   congr 1
   linear_combination eq
omit [DecidableEq ι] [Fintype ι] in
lemma r8 (wt:ι→ℕ) (hw:∀ i,0< wt i) (s:Finset ι):aK s.card (∏ i∈s,(1 - q^wt i)⁻¹) (∏ i∈s,(wt i:ℚ)⁻¹):=by
 classical
 induction s using Finset.induction_on with
|empty=>simpa [aK] using b3.ofPoly (1:Polynomial ℚ)
|insert i s hi ih=>simpa only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Nat.add_comm 1] using (h6 (hw i)).mul ih
end Hilbert
lemma r7 (w:Perm n):(gR w).card=af w w w:=by
 rw [← eV,← List.toFinset_card_of_nodup (e7 w)]
 apply Finset.card_bij (fun p _=>p.val)
 · intro p hp; simpa [bO,p.2] using (Finset.mem_filter.mp hp).2
 · intro _ _ _ _ h; exact Subtype.ext h
 · intro p hp;obtain ⟨h,k⟩:=(bO w p).mp (List.mem_toFinset.mp hp)
   exact ⟨⟨p,h⟩,by simp [gR,k],rfl⟩
lemma oJ (f:Fin n→ℤ) (hf:StrictMono f) (w:Perm n):(∏ i∈(gR w)ᶜ,(aI f i:ℚ))=eval (fun i=>(f i:ℚ)) (bw w w):=by
 classical
 obtain ⟨l,h⟩:=aC w;rw [eQ h,cQ h,eJ h,map_prod]
 apply Finset.prod_bij (fun p _=>p.val)
 · intro p hp;have ne:=w.symm.injective.ne p.2.ne'
   have h':¬ w.symm p.1.1< w.symm p.1.2:=by simpa [gR] using hp
   exact (ci _ _).mpr ⟨p.2,lt_of_le_of_ne (le_of_not_gt h') ne⟩
 · intro _ _ _ _ eq; exact Subtype.ext eq
 · intro p hp;obtain ⟨h₁,h₂⟩:=(ci _ _).mp hp
   refine ⟨⟨p,h₁⟩,?_,rfl⟩
   simpa [gR] using (show w.symm p.2≤ w.symm p.1 from h₂.le)
 · intro p _;simp only [map_sub,eval_X,aI]
   exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hf p.2).le)
lemma rO (f:Fin n→ℤ) (hf:StrictMono f) (w:Perm n):c2 a3 f hf w w w=eval (fun i=>(f i:ℚ)) (bw w w):=by
 classical
 let φ:=aq w w w;let wt:=aI f;let s:=gR w;have hw:=bt hf;let _:=weightedGradedAlgebra ℚ wt;have eq:RingHom.ker φ.toRingHom=f4 s:=oO w
 obtain ⟨F,rep,lead⟩:=cS φ wt hw (by
   rw [eq]; exact fun p hp m=>weightedHomogeneousComponent_mem_of_mem ℚ wt (rq s wt) hp m)
 have dim:ad ℚ (RingHom.ker φ.toRingHom)=s.card:=by
   have hdim:=(e3 φ).mp (by simp [φ,k6])
   exact (congrArg Cardinal.toNat (Ideal.quotientKerEquivRange φ).trdeg_eq).trans (hdim.trans (r7 w).symm)
 rw [eq] at rep;have rat:=rK wt hw s;have e:=GD.bS.injective (rep.trans rat.symm);rw [e,dim] at lead;have val:=lead.unique (r8 wt hw s);rw [c2,if_pos ⟨a3.refl w,a3.refl w⟩,k6,Nat.cast_one,mul_one,← oJ f hf w];change (∏ i,(wt i:ℚ))*dk φ wt hw=_
 rw [val,← Finset.prod_mul_prod_compl s (fun i=>(wt i:ℚ)),Finset.prod_inv_distrib]
 have nz:(∏ i∈s,(wt i:ℚ))≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>by exact_mod_cast (hw i).ne'
 field_simp;rfl
end
end OMA.S_arxiv_2608_17378.SW.SD
namespace OMA.S_arxiv_2608_17378.SW.TS
open MvPolynomial Matrix Finsupp SD
noncomputable section
variable {ι:Type} {K:Type} [Field K] [Algebra ℚ K]
lemma eW (φ:MvPolynomial ι ℚ →ₐ[ℚ] K) (wt:ι→ℕ) (action:∀ s:ℚ,s≠0→∃ σ:K →ₐ[ℚ] K,∀ i,σ (φ (X i))=(algebraMap ℚ K s)^wt i*φ (X i)) (p:MvPolynomial ι ℚ) (hp:φ p=0) (m:ℕ):φ (weightedHomogeneousComponent wt m p)=0:=by
 classical
 let F:Polynomial K:=∑ d∈p.support,Polynomial.monomial (weight wt d) (φ (monomial d (coeff d p)))
 have root (s:ℚ) (hs:s≠0):F.IsRoot (algebraMap ℚ K s):=by
   obtain ⟨σ,hσ⟩:=action s hs;have mono (d:ι →₀ ℕ) (c:ℚ) :
       σ (φ (monomial d c))=φ (monomial d c)*(algebraMap ℚ K s)^weight wt d:=by
     have eval:=MvPolynomial.aeval_unique φ
     have form:φ (monomial d c)=_:=(DFunLike.congr_fun eval _).trans (aeval_monomial _ _ _)
     rw [form];simp only [map_mul,AlgHom.commutes,Finsupp.prod,map_prod,map_pow,Function.comp_apply,hσ,mul_pow,Finset.prod_mul_distrib]
     simp only [weight,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,← pow_mul,
       Finset.prod_pow_eq_pow_sum]
     simp only [Nat.mul_comm (wt _)];ring
   change F.eval _=0
   rw [show (0:K)=σ (φ p) by simp [hp]]
   conv_rhs=>rw [p.as_sum,map_sum,map_sum]
   simp [F,Polynomial.eval_finsetSum,mono]
 have zero:F=0:=by
   apply Polynomial.eq_zero_of_infinite_isRoot;apply ((Set.Ioi_infinite (0:ℚ)).image (algebraMap ℚ K).injective.injOn).mono
   rintro _ ⟨s,hs,rfl⟩
   exact root s (ne_of_gt hs)
 have hc:=congrArg (fun P:Polynomial K=>P.coeff m) zero
 simpa [F,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,weightedHomogeneousComponent_apply,
   Finset.sum_filter,apply_ite φ,eq_comm] using hc
def nw (g:ι→ℚˣ):MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
 aeval fun i=>C (g i:ℚ)*X i
lemma pc (g:ι→ℚˣ):(nw g).comp (nw fun i=>(g i)⁻¹)=AlgHom.id ℚ _:=by apply algHom_ext;intro i;simp only [nw,AlgHom.comp_apply,aeval_X,map_mul,aeval_C,AlgHom.id_apply];change C _*(C _*X i)=_;rw [← mul_assoc,← map_mul]; simp
def fW {d:ℕ} (g:ℕ→ℚˣ):a1 d ≃ₐ[ℚ] a1 d :=
 let v:Fin d→ℚˣ:=fun i=>g i.val
 let e:=AlgEquiv.ofAlgHom (nw v) (nw fun i=>(v i)⁻¹) (pc v)
   (by simpa using pc (fun i=>(v i)⁻¹))
 IsFractionRing.algEquivOfAlgEquiv e
lemma dQ {d:ℕ} (g:ℕ→ℚˣ) (k:ℕ):fW (d:=d) g (parameter d k) =
     algebraMap ℚ (a1 d) (g k:ℚ)*parameter d k:=by
 by_cases h:k< d
 · simp [fW,parameter,h,IsFractionRing.algEquivOfAlgEquiv_algebraMap,nw];exact (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin d) ℚ) (a1 d) _).symm
 · simp [parameter,h]
variable {n d:ℕ}
def Eigen (σ:K →ₐ[ℚ] K) (a:ℚˣ) (x:K) :=
 σ x=algebraMap ℚ K (a:ℚ)*x
lemma Eigen.mul {σ:K →ₐ[ℚ] K} {a b:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ b y):Eigen σ (a*b) (x*y):=by unfold Eigen at h h' ⊢;simp only [map_mul,Units.val_mul,h,h']; ring
lemma Eigen.div {σ:K →ₐ[ℚ] K} {a b:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ b y):Eigen σ (a/b) (x/y):=by unfold Eigen at h h' ⊢;simp only [map_div₀,Units.val_div_eq_div_val,h,h']; ring
lemma Eigen.add {σ:K →ₐ[ℚ] K} {a:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ a y):Eigen σ a (x+y):=by unfold Eigen at h h' ⊢;simp only [map_add,h,h',mul_add]
lemma Eigen.sub {σ:K →ₐ[ℚ] K} {a:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ a y):Eigen σ a (x-y):=by unfold Eigen at h h' ⊢;simp only [map_sub,h,h',mul_sub]
def Cov (σ:K →ₐ[ℚ] K) (r c:Fin n→ℚˣ) (A:Sq n K) :=
 ∀ i j,Eigen σ (r i / c j) (A i j)
lemma cov_one (σ:K →ₐ[ℚ] K) (r:Fin n→ℚˣ):Cov σ r r 1:=by
 intro i j
 by_cases h:i=j <;> simp [Eigen,Matrix.one_apply,h]
lemma Cov.mul {σ:K →ₐ[ℚ] K} {r c b:Fin n→ℚˣ} {A B:Sq n K} (hA:Cov σ r c A) (hB:Cov σ c b B):Cov σ r b (A*B):=by
 intro i j;simp only [Eigen,Matrix.mul_apply,map_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
 simpa only [Eigen,div_mul_div_cancel] using (hA i k).mul (hB k j)
def Scales (σ:a1 d →ₐ[ℚ] a1 d) (g:ℕ→ℚˣ) (k:ℕ) :=
 ∀ j< k,Eigen σ (g j) (parameter d j)
lemma flag_plan (l:List (Fin (n-1) × Bool)) (p:Sq n (a1 d) × ℕ) (r c:Fin n→ℚˣ) (g:ℕ→ℚˣ):let out:=l.foldl colStep p
   ∃ (g':ℕ→ℚˣ) (c':Fin n→ℚˣ),(∀ j< p.2,g' j=g j)∧p.2≤ out.2 ∧
     ∀ σ,Scales σ g' out.2→ Cov σ r c p.1→ Cov σ r c' out.1:=by
 induction l generalizing p c g with
|nil=>exact ⟨g,c,fun _ _=>rfl,le_rfl,fun _ _ h=>h⟩
|cons s l ih =>
   obtain ⟨i,b⟩:=s;let a:=(adjacentPositions i).1;let b':=(adjacentPositions i).2
   cases b with
  |true =>
     let π:=Equiv.swap a b';obtain ⟨g',c',he,hk,run⟩:=ih (colStep p (i,true)) (c∘π) g
     exact ⟨g',c',he,hk,fun σ sc h=>run σ sc (fun x y=>h x (π y))⟩
  |false =>
     let g₁:=Function.update g p.2 (c b' / c a);obtain ⟨g',c',he,hk,run⟩:=ih (colStep p (i,false)) c g₁;change p.2+1≤ _ at hk
     refine ⟨g',c',fun j hj=>(he j (by change j< p.2+1; omega)).trans
       (Function.update_of_ne hj.ne _ _),by exact (Nat.le_succ _).trans hk,?_⟩
     intro σ sc h;have tp:=sc p.2 (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
     rw [he p.2 (by exact Nat.lt_succ_self _),show g₁ p.2=_ from Function.update_self ..] at tp
     apply run σ sc;intro x y
     by_cases ey:y=a
     · subst y;change Eigen σ _ (Matrix.updateCol _ a _ x a);rw [Matrix.updateCol_self];apply (h x a).add;have hh:=tp.mul (h x b');rw [mul_comm (c b' / c a),div_mul_div_cancel] at hh;exact hh
     · change Eigen σ _ (Matrix.updateCol _ a _ x y);rw [Matrix.updateCol_ne ey];exact h x y
lemma columns_plan (l:List (Fin (n-1) × Bool)) (k:ℕ) (r:Fin n→ℚˣ) (g:ℕ→ℚˣ):let out:=al (d:=d) l k
   ∃ (g':ℕ→ℚˣ) (c':Fin n→ℚˣ),(∀ j< k,g' j=g j)∧k≤ out.2 ∧
     ∀ σ,Scales σ g' out.2→ Cov σ r c' out.1:=by
 obtain ⟨g',c',he,hk,run⟩:=flag_plan l ((1:Sq n (a1 d)),k) r r g
 exact ⟨g',c',he,hk,fun σ sc=>run σ sc (cov_one σ r)⟩
def elimStep (w:Perm n) (j:Fin n) (A:Sq n K) (k:Fin n) :=
 if k< j then A.updateCol j (fun i=>A i j - A (w k) j*A i k) else A
def pivotStep (w:Perm n) (A:Sq n K) (j:Fin n) :=
 let T:=(List.finRange n).foldl (elimStep w j) A
 T.updateCol j (fun i=>T i j / T (w j) j)
lemma cov_pivot (σ:K →ₐ[ℚ] K) (r c:Fin n→ℚˣ) (w:Perm n) (j:Fin n) (before:∀ k< j,c k=r (w k)) (A:Sq n K) (h:Cov σ r c A):Cov σ r (Function.update c j (r (w j))) (pivotStep w A j):=by
 have elim (l:List (Fin n)) (B:Sq n K) (hb:Cov σ r c B) :
     Cov σ r c (l.foldl (elimStep w j) B):=by
   induction l generalizing B with
  |nil=>exact hb
  |cons k l ih =>
     apply ih;unfold elimStep
     split
     · rename_i hk
       intro i s
       by_cases e:s=j
       · subst s; rw [Matrix.updateCol_self];apply (hb i j).sub;have hh:=(hb (w k) j).mul (hb i k);rw [before k hk,mul_comm (r (w k) / c j),div_mul_div_cancel] at hh;exact hh
       · rw [Matrix.updateCol_ne e]; exact hb i s
     · exact hb
 have he:=elim (List.finRange n) A h;intro i s;unfold pivotStep
 by_cases e:s=j
 · subst s; rw [Matrix.updateCol_self,Function.update_self]
   simpa only [div_div_div_cancel_right] using (he i j).div (he (w j) j)
 · rw [Matrix.updateCol_ne e,Function.update_of_ne e]; exact he i s
lemma echelon_cov (σ:K →ₐ[ℚ] K) {r c:Fin n→ℚˣ} (w:Perm n) (A:Sq n K) (h:Cov σ r c A):Cov σ r r (c0 w A):=by
 have run (l:List (Fin n)) (ord:l.Pairwise (·< ·)) (c:Fin n→ℚˣ)
     (done_:∀ k∉l,c k=r (w k)) (B:Sq n K) (hb:Cov σ r c B) :
     Cov σ r (r∘w) (l.foldl (pivotStep w) B):=by
   induction l generalizing c B with
  |nil=>simpa [show c=r∘w from funext fun k=>done_ k (by simp)] using hb
  |cons j l ih =>
     apply ih ord.of_cons (Function.update c j (r (w j)))
     · intro k hk
       by_cases e:k=j
       · simp [e]
       · rw [Function.update_of_ne e]; exact done_ k (by simp [e,hk])
     · apply cov_pivot σ r c w j _ B hb;intro k hk;apply done_;simp only [List.mem_cons,not_or]
       exact ⟨hk.ne,fun hm=>hk.asymm (List.pairwise_cons.mp ord |>.1 k hm)⟩
 have eq:=run (List.finRange n) (List.pairwise_lt_finRange n) c (by simp) A h
 intro i j;change Eigen σ _ ((List.finRange n).foldl (pivotStep w) A i (w.symm j))
 simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq i (w.symm j)
def diagScale (K:Type) [Field K] [Algebra ℚ K] (r:Fin n→ℚˣ):Sq n K :=
 diagonal fun i=>algebraMap ℚ K (r i:ℚ)
lemma diagScale_inv (r:Fin n→ℚˣ):(diagScale K r)⁻¹=diagScale K (fun i=>(r i)⁻¹):=by
 apply Matrix.inv_eq_right_inv;rw [diagScale,diagScale,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
 congr 1; funext i
 rw [← map_mul]; simp
lemma cov_matrix (σ:K ≃ₐ[ℚ] K) (r c:Fin n→ℚˣ) (A:Sq n K):Cov σ.toAlgHom r c A↔ σ.mapMatrix A=diagScale K r*A*(diagScale K c)⁻¹:=by
 rw [diagScale_inv];constructor
 · intro h;ext i j
   simpa only [Eigen,AlgEquiv.mapMatrix_apply,Matrix.map_apply,AlgEquiv.coe_toAlgHom,diagScale,
     Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_mul,map_mul,Units.val_inv_eq_inv_val,map_inv₀,
     div_eq_mul_inv,mul_right_comm] using h i j
 · intro h i j
   simpa only [Eigen,AlgEquiv.mapMatrix_apply,Matrix.map_apply,AlgEquiv.coe_toAlgHom,diagScale,
     Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_mul,map_mul,Units.val_inv_eq_inv_val,map_inv₀,
     div_eq_mul_inv,mul_right_comm] using congrArg (fun M:Sq n K=>M i j) h
lemma matrix_map_inverse {R S:Type} [CommRing R] [CommRing S] (g:R ≃+* S) (A:Sq n R):g.mapMatrix A⁻¹=(g.mapMatrix A)⁻¹:=by
 simp only [Matrix.nonsing_inv_eq_ringInverse]
 by_cases h:IsUnit A
 · obtain ⟨a,rfl⟩:=h;let u:(Sq n S)ˣ:=Units.map (g.mapMatrix (m:=Fin n)).toMonoidHom a;change g.mapMatrix (Ring.inverse (a:Sq n R))=Ring.inverse (u:Sq n S);rw [Ring.inverse_unit,Ring.inverse_unit];rfl
 · rw [Ring.inverse_non_unit _ h,map_zero,Ring.inverse_non_unit _ (fun hu=>h (by exact (g.mapMatrix.symm_apply_apply A)▸hu.map (g.mapMatrix (m:=Fin n)).symm.toMonoidHom))]
lemma cov_inv (σ:K ≃ₐ[ℚ] K) (r c:Fin n→ℚˣ) (A:Sq n K) (h:Cov σ.toAlgHom r c A):Cov σ.toAlgHom c r A⁻¹:=by rw [cov_matrix] at h ⊢;change σ.toRingEquiv.mapMatrix A⁻¹=_;rw [matrix_map_inverse,show σ.toRingEquiv.mapMatrix A=_ from h,Matrix.mul_inv_rev,Matrix.mul_inv_rev];rw [diagScale_inv,diagScale_inv];simp [Matrix.mul_assoc]
lemma oD (u v w:Perm n) (r:Fin n→ℚˣ):∃ σ:a1 (af u v w) ≃ₐ[ℚ] a1 (af u v w),∀ i j,σ (aE u v w i j)=algebraMap ℚ _ (↑(r i / r j):ℚ)*aE u v w i j:=by
 let d:=af u v w;let A:=al (d:=d) (ap v (ar w)) 0;let B:=al (d:=d) (ap u (ar w)) A.2
 obtain ⟨gA,cA,_,_,hA⟩:=columns_plan (d:=d) (ap v (ar w)) 0 r (fun _=>1)
 obtain ⟨gB,cB,old,le,hB⟩:=columns_plan (d:=d) (ap u (ar w)) A.2 r gA;let l:=aO w
 let g (j:ℕ):=if j< B.2 then gB j else
   if h:j-B.2< l.length then r (l[j-B.2]).1 / r (l[j-B.2]).2 else 1
 let σ:=fW (d:=d) g
 have scB:Scales σ.toAlgHom gB B.2:=by
   intro j hj;change σ (parameter d j)=_;rw [show σ (parameter d j)=_ from dQ g j,show g j=gB j from if_pos hj]
 have scA:Scales σ.toAlgHom gA A.2:=fun j hj=>old j hj▸scB j (lt_of_lt_of_le hj le)
 have st:Cov σ.toAlgHom r r (aF d w B.2):=by
   intro i j;rw [bL];apply (cov_one σ.toAlgHom r i j).add
   by_cases h:(i,j)∈l
   · have hlt:=List.idxOf_lt_length_of_mem h;rw [if_pos h]
     have he:g (B.2+l.idxOf (i,j))=r i / r j:=by
       simp [g,l.getElem_idxOf,hlt]
     rw [← he];exact dQ g _
   · rw [if_neg h]; simp [Eigen]
 exact ⟨σ,(echelon_cov σ.toAlgHom w A.1 (hA _ scA)).mul st |>.mul
   (cov_inv σ _ _ _ (echelon_cov σ.toAlgHom w B.1 (hB _ scB)))⟩
lemma eF (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n) (P:MvPolynomial (aj n) ℚ) (hp:P∈RingHom.ker (aq u v w).toRingHom) (m:ℕ):weightedHomogeneousComponent (aI f) m P∈RingHom.ker (aq u v w).toRingHom:=by
 apply eW _ _ _ P hp m;intro s hs;let t:=Units.mk0 s hs
 obtain ⟨σ,h⟩:=oD u v w (fun i=>t^(-f i))
 refine ⟨σ.toAlgHom,fun p=>?_⟩
 simp only [aq,aeval_X,AlgEquiv.coe_toAlgHom];rw [h]
 congr 1
 have ha:(aI f p:ℤ)=f p.1.2 - f p.1.1:=Int.toNat_of_nonneg (sub_nonneg.mpr (hf p.2).le)
 rw [div_eq_mul_inv,← _root_.zpow_sub,show -f p.1.1 - -f p.1.2=_ from (by omega:-f p.1.1 - -f p.1.2=(aI f p:ℤ)),zpow_natCast]
 simp [t]
section Unitriangular
variable {R S:Type} [CommRing R] [CommRing S]
lemma d4 (x:aj n→ R):a9 (a2 x) :=
 ⟨fun i=>by simp [a2],fun i j h=>by simp [a2,h.ne',h.asymm]⟩
lemma ms {A:Sq n R} (h:A∈bK n R):a9 A:=by
 induction h using Submonoid.closure_induction_right with
|one=>exact ⟨fun _=>by simp,fun _ _ h=>by simp [h.ne']⟩
|mul_right B _ y hy ih =>
   obtain ⟨i,j,c,e,rfl⟩:=hy
   exact ih.transvection (by change i.val< j.val; omega) c
lemma b8 {A:Sq n R} (h:a9 A):a9 A⁻¹∧A*A⁻¹=1∧A⁻¹*A=1:=by obtain ⟨B,hB,e⟩:=eD (bF A h);rw [Matrix.inv_eq_right_inv e];exact ⟨ms hB,e,mul_eq_one_comm.mp e⟩
lemma eA (φ:R →+* S) (A:Sq n R) (h:a9 A):φ.mapMatrix A⁻¹=(φ.mapMatrix A)⁻¹:=by apply Eq.symm;apply Matrix.inv_eq_right_inv;rw [← map_mul,(b8 h).2.1,map_one]
def g9 (n:ℕ):MvPolynomial (aj n) ℚ →ₐ[ℚ] MvPolynomial (aj n) ℚ :=
 aeval (entries ((a2 X:Sq n (MvPolynomial (aj n) ℚ))⁻¹))
lemma mo [Algebra ℚ R] (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] R):φ.toRingHom.mapMatrix ((a2 X:Sq n (MvPolynomial (aj n) ℚ))⁻¹)=(a2 (fun i=>φ (X i)))⁻¹:=by
 rw [eA _ _ (d4 _)]
 congr 1
 ext i j;change φ (if h:i< j then X ⟨(i,j),h⟩ else if i=j then 1 else 0)=_
 split <;> rename_i h <;> simp [a2,h,apply_ite φ]
lemma jQ (n:ℕ):(g9 n).comp (g9 n)=AlgHom.id ℚ _:=by
 apply algHom_ext;intro i;have E:=mo (g9 n)
 have he:a2 (fun i:aj n=>g9 n (X i))=(a2 X:Sq n (MvPolynomial (aj n) ℚ))⁻¹:=by
   simp only [g9,aeval_X];exact aG _ (b8 (d4 _)).1
 rw [he,Matrix.inv_eq_right_inv (b8 (d4 (X (R:=ℚ) (σ:=aj n)))).2.2] at E;simp only [AlgHom.comp_apply,g9,aeval_X,AlgHom.id_apply]
 exact
   (congrArg (fun M:Sq n (MvPolynomial (aj n) ℚ)=>entries M i) E).trans
     (by simp [entries,a2,i.2]:entries (a2 X) i=X i)
def o7 (n:ℕ):MvPolynomial (aj n) ℚ ≃ₐ[ℚ] MvPolynomial (aj n) ℚ :=
 AlgEquiv.ofAlgHom (g9 n) (g9 n) (jQ n) (jQ n)
lemma kC (n:ℕ):Function.Involutive (o7 n) :=
 fun p=>DFunLike.congr_fun (jQ n) p
end Unitriangular
lemma iN (f:Fin n→ℤ) (hf:StrictMono f) (i j:Fin n) (hij:i≤ j):let U:Sq n (MvPolynomial (aj n) ℚ):=a2 X
   IsWeightedHomogeneous (aI f) (U⁻¹ i j) (f j - f i).toNat:=by
 let U:Sq n (MvPolynomial (aj n) ℚ):=a2 X;have inv:=b8 (d4 (X (R:=ℚ) (σ:=aj n)));change IsWeightedHomogeneous _ (U⁻¹ i j) _;rcases hij.eq_or_lt with e|lt
 · subst j;rw [show U⁻¹ i i=1 from inv.1.1 i]; simpa using isWeightedHomogeneous_one ℚ (aI f)
 · let T:=Finset.univ.erase i
   have eq:=congrArg (fun A:Sq n (MvPolynomial (aj n) ℚ)=>A i j) inv.2.1
   change (∑ k,U i k*U⁻¹ k j)=(1:Sq n (MvPolynomial (aj n) ℚ)) i j at eq;rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),show U i i=1 from (d4 _).1 i,one_mul,Matrix.one_apply_ne lt.ne] at eq;rw [eq_neg_of_add_eq_zero_left eq];apply IsWeightedHomogeneous.neg;apply (weightedHomogeneousSubmodule ℚ (aI f) _).sum_mem;intro k hk;have ne:=Finset.ne_of_mem_erase hk;rcases lt_or_gt_of_ne ne with low|high
   · simp [U,a2,low.asymm,low.ne']
   · by_cases hkj:k≤ j
     · have hk':=iN f hf k j hkj
       have hU:U i k=X ⟨(i,k),high⟩:=by simp [U,a2,high]
       rw [hU];have hh:=(isWeightedHomogeneous_X ℚ (aI f) ⟨(i,k),high⟩).mul hk'
       have e:aI f ⟨(i,k),high⟩+(f j - f k).toNat=(f j - f i).toNat:=by
         have:=hf high; have:=hf.monotone hkj;change (f k-f i).toNat+(f j-f k).toNat=_; omega
       exact e▸hh
     · rw [show U⁻¹ k j=0 from inv.1.2 k j (lt_of_not_ge hkj),mul_zero];exact (weightedHomogeneousSubmodule _ _ _).zero_mem
termination_by j.val - i.val
decreasing_by change i.val< k.val at high; change k.val≤ j.val at hkj; omega
lemma nY (f:Fin n→ℤ) (hf:StrictMono f) (p:MvPolynomial (aj n) ℚ) (m:ℕ) (h:IsWeightedHomogeneous (aI f) p m):IsWeightedHomogeneous (aI f) (o7 n p) m:=by
 classical
 let wt:=aI f
 conv in o7 n p=>rw [p.as_sum,map_sum]
 apply (weightedHomogeneousSubmodule ℚ wt m).sum_mem;intro a ha;change IsWeightedHomogeneous wt (aeval _ (monomial a (coeff a p))) m;rw [aeval_monomial];apply IsWeightedHomogeneous.C_mul;rw [← h (MvPolynomial.mem_support_iff.mp ha)];change IsWeightedHomogeneous wt (∏ i∈a.support,_^a i) (∑ i∈a.support,a i•wt i);apply IsWeightedHomogeneous.prod;intro i _;exact (iN f hf i.1.1 i.1.2 i.2.le).pow _
lemma qo (u v w:Perm n) (τ:a1 (af u v w) ≃ₐ[ℚ] a1 (af v u w)) (square:∀ p,τ (aq u v w p)=aq v u w (o7 n p)) (f:Fin n→ℤ) (hf:StrictMono f):aW u v w=aW v u w∧bE (aq u v w)=bE (aq v u w)∧dk (aq u v w) _ (bt hf)=dk (aq v u w) _ (bt hf)∧c2 a3 f hf u v w=c2 a3 f hf v u w:=by
 let φ:=aq u v w;let ψ:=aq v u w;let t:=o7 n
 have ran:φ.range.map τ.toAlgHom=ψ.range:=by
   ext x;constructor
   · rintro ⟨_,⟨p,rfl⟩,rfl⟩; exact ⟨t p,(square p).symm⟩
   · rintro ⟨p,rfl⟩; obtain ⟨q,rfl⟩:=t.surjective p
     exact ⟨φ q,⟨q,rfl⟩,square q⟩
 let iso:=(Subalgebra.equivMapOfInjective φ.range τ.toAlgHom τ.injective).trans
   (Subalgebra.equivOfEq _ _ ran)
 have dim:bk φ=bk ψ:=congrArg Cardinal.toNat iso.trdeg_eq
 have deg:bE φ=bE ψ:=by
   let L:=IntermediateField.adjoin ℚ (φ.range:Set (a1 (af u v w)));let L':=IntermediateField.adjoin ℚ (ψ.range:Set (a1 (af v u w)))
   have er:L.map τ.toAlgHom=L':=by
     rw [show L=_ from rfl,IntermediateField.adjoin_map];exact congrArg (IntermediateField.adjoin ℚ) (congrArg SetLike.coe ran)
   let g:=(L.equivMap τ.toAlgHom).trans (IntermediateField.equivOfEq er);exact Algebra.finrank_eq_of_equiv_equiv g.toRingEquiv τ.toRingEquiv rfl
 refine ⟨congrArg (Fintype.card (aj n) - ·) dim,deg,?_⟩
 let G:=weightedHomogeneousSubmodule ℚ (aI f);let P:=RingHom.ker φ.toRingHom;let Q:=RingHom.ker ψ.toRingHom
 have eq (p):p∈P↔ t p∈Q:=by
   change φ p=0↔ ψ (t p)=0;rw [← square]; exact (map_eq_zero_iff _ τ.injective).symm
 have series:GD.an G P=GD.an G Q:=by
   ext m;simp only [GD.an,PowerSeries.coeff_mk]
   congr 1
   let g:G m ≃ₗ[ℚ] G m:={
     toFun:=fun p=>⟨t p,nY f hf p m p.2⟩
     invFun:=fun p=>⟨t p,nY f hf p m p.2⟩
     left_inv:=fun p=>Subtype.ext (kC n p)
     right_inv:=fun p=>Subtype.ext (kC n p)
     map_add':=fun p q=>Subtype.ext (map_add t p.val q.val)
     map_smul':=fun a p=>Subtype.ext (map_smul t a p.val) }
   apply (Submodule.Quotient.equiv _ _ g _).finrank_eq;ext x;constructor
   · rintro ⟨y,hy,rfl⟩; exact (eq y.val).mp hy
   · intro hx
     exact ⟨g.symm x,(eq _).mpr (show (g (g.symm x)).val∈Q from by rw [g.apply_symm_apply]; exact hx),
       g.apply_symm_apply x⟩
 have pd (a b:Perm n):GD.ad ℚ (RingHom.ker (aq a b w).toRingHom) =
     bk (aq a b w):=congrArg Cardinal.toNat (Ideal.quotientKerEquivRange _).trdeg_eq
 obtain ⟨F,rep,lead⟩:=cS φ _ (bt hf) (eF f hf u v w);obtain ⟨H,rep',lead'⟩:=cS ψ _ (bt hf) (eF f hf v u w);have fe:F=H:=GD.bS.injective (rep.trans ((congrArg GD.dt series).trans rep'.symm));rw [pd u v,fe] at lead;rw [pd v u,← dim] at lead';have wt:=lead.unique lead'
 exact ⟨wt,by simp only [c2,wt,deg,φ,ψ]; split_ifs <;> tauto⟩
def rb {R:Type} [CommRing R] (w:Perm n) (A:Sq n R) :=
 a9 A∧a9 (A.submatrix w w)
lemma se {R:Type} [CommRing R] {w:Perm n} {A:Sq n R} (h:rb w A):rb w A⁻¹:=by exact ⟨(b8 h.1).1,Matrix.inv_submatrix_equiv A w w▸(b8 h.2).1⟩
lemma sy {R:Type} [CommRing R] {w:Perm n} {A B:Sq n R} (ha:rb w A) (hb:rb w B) (h:∀ i j,(i,j)∈aO w→ A i j=B i j):A=B:=by
 ext i j;rcases lt_trichotomy i j with ij|rfl|ji
 · rcases lt_or_gt_of_ne (w.symm.injective.ne ij.ne) with e|e
   · exact h i j ((bO _ _).mpr ⟨ij,e⟩)
   · simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using (ha.2.2 _ _ e).trans (hb.2.2 _ _ e).symm
 · rw [ha.1.1,hb.1.1]
 · rw [ha.1.2 _ _ ji,hb.1.2 _ _ ji]
def cf {R:Type} [CommRing R] (w:Perm n) (t:ℕ→ R):Sq n R:=fun i j =>
 if (i,j)∈aO w then t ((aO w).idxOf (i,j)) else (1:Sq n R) i j
lemma jE {R:Type} [CommRing R] (w:Perm n) (t:ℕ→ R):rb w (cf w t):=by
 constructor <;> constructor
 · intro i; simp [cf,bO]
 · intro i j h; simp [cf,bO,h.ne',h.asymm]
 · intro i; simp [Matrix.submatrix_apply,cf,bO]
 · intro i j h; simp [Matrix.submatrix_apply,cf,bO,h.ne',h.asymm]
lemma rn {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) (w:Perm n) (t:ℕ→ R):φ.mapMatrix (cf w t)=cf w (φ∘t):=by ext i j; simp [cf,apply_ite φ,Matrix.one_apply]
lemma pW (w:Perm n) (k:ℕ):aF d w k=cf w (fun x=>parameter d (k+x)):=by
 ext i j;rw [bL]
 by_cases h:(i,j)∈aO w
 · have ne:=((bO _ _).mp h).1.ne;simp [cf,h,ne]
 · simp [cf,h]
def qG (d k:ℕ):MvPolynomial (Fin d) ℚ :=
 if h:k< d then X ⟨k,h⟩ else 0
def d0 (w:Perm n) (d a b:ℕ):MvPolynomial (Fin d) ℚ →ₐ[ℚ] MvPolynomial (Fin d) ℚ :=
 let l:=aO w
 let S:=cf w (fun k=>qG d (a+b+k))
 aeval fun i=>if i.val< a then qG d (b+i.val) else if i.val< a+b then qG d (i.val-a) else
   if h:i.val-(a+b)< l.length then S⁻¹ (l[i.val-(a+b)]).1 (l[i.val-(a+b)]).2 else X i
lemma oS (w:Perm n) {a b k:ℕ} (h:k< a) (hd:a+b≤ d):d0 w d a b (qG d k)=qG d (b+k):=by
 have hk:k< d:=by omega
 simp [qG,hk,d0,h]
lemma o9 (w:Perm n) {a b k:ℕ} (h:k< b) (hd:a+b≤ d):d0 w d a b (qG d (a+k))=qG d k:=by
 have hk:a+k< d:=by omega
 simp [qG,hk,d0,h]
lemma qM (w:Perm n) (d a b:ℕ) (hd:a+b+(aO w).length≤ d):(d0 w d a b).toRingHom.mapMatrix (cf w (fun k=>qG d (a+b+k)))=(cf w (fun k=>qG d (a+b+k)))⁻¹:=by
 rw [rn];apply sy (jE ..) (se (jE ..));intro i j h;let l:=aO w;let k:=l.idxOf (i,j);have hk:k< l.length:=List.idxOf_lt_length_of_mem h
 have hd':a+b+k< d:=by change a+b+l.length≤ d at hd; omega
 have hl:l[k]=(i,j):=List.getElem_idxOf _;simp only [cf,if_pos h,Function.comp_apply];change d0 w d a b (qG d (a+b+k))=_;rw [qG,dif_pos hd',d0,aeval_X]
 simp only [show ¬ a+b+k< a by omega,show ¬ a+b+k< a+b by omega,if_false,Nat.add_sub_cancel_left]
 simp [l,k,List.getElem_idxOf,List.idxOf_lt_length_of_mem h]
lemma lk (w:Perm n) (d a b:ℕ) (hd:a+b+(aO w).length≤ d):(d0 w d b a).comp (d0 w d a b)=AlgHom.id ℚ _:=by
 apply algHom_ext;intro i
 have x:X i=qG d i.val:=by simp [qG]
 change d0 w d b a (d0 w d a b (X i))=X i
 by_cases ha:i.val< a
 · rw [x,oS w ha (by omega),o9 w ha (by omega)]
 by_cases hb:i.val< a+b
 · let k:=i.val-a
   have e:i.val=a+k:=by dsimp [k]; omega
   have hk:k< b:=by dsimp [k]; omega
   rw [x,e,o9 w hk (by omega),oS w hk (by omega)]
 let l:=aO w
 let S:=cf w (fun k=>qG d (a+b+k))
 let k:=i.val-(a+b)
 have e:a+b+k=i.val:=by dsimp [k]; omega
 by_cases hk:k< l.length
 · let p:=l[k];have pm:p∈l:=List.getElem_mem _;have ix:l.idxOf p=k:=(e7 w).idxOf_getElem _ _
   have hvar:d0 w d a b (X i)=S⁻¹ p.1 p.2:=by simp [d0,ha,hb,hk,k,l,S,p] at *
   rw [hvar];let φ:=d0 w d b a
   have hs:φ.toRingHom.mapMatrix S=S⁻¹:=by
     simpa only [S,Nat.add_comm b a,φ] using qM w d b a (by omega)
   have E:=eA φ.toRingHom S (jE ..).1;rw [hs,Matrix.inv_eq_right_inv (b8 (jE ..).1).2.2] at E;change φ.toRingHom.mapMatrix S⁻¹ p.1 p.2=_;rw [E];change (if (p.1,p.2)∈l then qG d (a+b+l.idxOf (p.1,p.2)) else _)=_;rw [Prod.mk.eta,if_pos pm,ix,e,← x]
 · simp [d0,ha,hb,Nat.add_comm b a,show ¬ i.val< b by omega,show ¬ i.val-(a+b)< l.length from hk,l] at *
def nC (w:Perm n) (d a b:ℕ) (hd:a+b+(aO w).length≤ d):a1 d ≃ₐ[ℚ] a1 d :=
 IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.ofAlgHom (d0 w d a b) (d0 w d b a)
   (lk w d b a (by omega)) (lk w d a b hd))
lemma sh (l:List (Fin (n-1) × Bool)) (p:Sq n (a1 d) × ℕ):(l.foldl colStep p).2=p.2+gF l:=by
 induction l generalizing p with
|nil=>simp [gF]
|cons s l ih=>obtain ⟨i,t⟩:=s; cases t <;> simp [colStep,ih,gF]; omega
lemma qU (l:List (Fin (n-1) × Bool)) (k:ℕ):(al (d:=d) l k).2=k+gF l:=sh l _
lemma o3 {e:ℕ} (σ:a1 d ≃ₐ[ℚ] a1 e) (l:List (Fin (n-1) × Bool)) (i j:ℕ) (h:∀ t< gF l,σ (parameter d (i+t))=parameter e (j+t)):σ.mapMatrix (al l i).1=(al l j).1:=by
 have run (l:List (Fin (n-1) × Bool)) (A:Sq n (a1 d)) (B:Sq n (a1 e))
     (ab:σ.mapMatrix A=B) (i j:ℕ)
     (h:∀ t< gF l,σ (parameter d (i+t))=parameter e (j+t)) :
     σ.mapMatrix (l.foldl colStep (A,i)).1=(l.foldl colStep (B,j)).1:=by
   subst B
   induction l generalizing A i j with
  |nil=>rfl
  |cons s l ih =>
     obtain ⟨k,b⟩:=s
     cases b with
    |true =>
       apply ih _ i j
       simpa [gF] using h
    |false =>
       let a:=(adjacentPositions k).1;let b:=(adjacentPositions k).2
       let C:=A.updateCol a (fun x=>A x a+parameter d i*A x b)
       have eq:σ.mapMatrix C=(σ.mapMatrix A).updateCol a
           (fun x=>(σ.mapMatrix A) x a+parameter e j*(σ.mapMatrix A) x b):=by
         ext x y
         by_cases ey:y=a
         · subst y
           have hz:=h 0 (by simp [gF])
           simpa [C] using congrArg (fun z=>σ (A x a)+z*σ (A x b)) (by simpa using hz:σ (parameter d i)=parameter e j)
         · simp [C,ey]
       change σ.mapMatrix (l.foldl colStep (C,i+1)).1=(l.foldl colStep (_,j+1)).1
       refine Eq.trans ?_ (congrArg (fun M=>(l.foldl colStep (M,j+1)).1) eq)
       apply ih;intro t ht
       simpa only [Nat.add_assoc,Nat.add_comm 1] using h (t+1) (by simpa [gF] using ht)
 exact run l 1 1 (map_one _) i j h
lemma py {L:Type} [Field L] [Algebra ℚ L] (σ:K ≃ₐ[ℚ] L) (w:Perm n) (A:Sq n K):σ.mapMatrix (c0 w A)=c0 w (σ.mapMatrix A):=by
 have elim (j:Fin n) (T:Sq n K):σ.mapMatrix ((List.finRange n).foldl (elimStep w j) T) =
     (List.finRange n).foldl (elimStep w j) (σ.mapMatrix T):=by
   apply Eq.symm;apply List.foldl_hom;intro N k;unfold elimStep
   split
   · ext i s; by_cases e:s=j <;> simp [e]
   · rfl
 have pivot (T:Sq n K) (j:Fin n):σ.mapMatrix (pivotStep w T j)=pivotStep w (σ.mapMatrix T) j:=by
   unfold pivotStep; rw [← elim];ext i s; by_cases e:s=j <;> simp [e]
 have eq:=(List.foldl_hom (l:=List.finRange n) (init:=A) σ.mapMatrix (fun T j=>(pivot T j).symm)).symm
 exact congrArg (fun M:Sq n L=>M.submatrix id w.symm) eq
lemma kP (d k:ℕ):parameter d k=algebraMap _ (a1 d) (qG d k):=by by_cases h:k< d <;> simp [parameter,qG,h]
lemma kL (w:Perm n) (d a b:ℕ) (hd:a+b+(aO w).length≤ d) (p:MvPolynomial (Fin d) ℚ):nC w d a b hd (algebraMap _ _ p)=algebraMap _ (a1 d) (d0 w d a b p):=by rw [nC,IsFractionRing.algEquivOfAlgEquiv_algebraMap]; rfl
lemma q2 (w:Perm n) (d a b:ℕ) (hd:a+b+(aO w).length≤ d):(nC w d a b hd).mapMatrix (aF d w (a+b))=(aF d w (a+b))⁻¹:=by
 let S:=cf w (fun k=>qG d (a+b+k))
 let F:=algebraMap (MvPolynomial (Fin d) ℚ) (a1 d)
 have stab:aF d w (a+b)=F.mapMatrix S:=by
   rw [pW,rn]; congr 1; funext i; exact kP ..
 rw [stab,← eA F S (jE ..).1,← qM w d a b hd];ext i j;exact kL w d a b hd (S i j)
def f1 (d:ℕ) (z w:Perm n) (k:ℕ) :=
 c0 w (al (d:=d) (ap z (ar w)) k).1
def jI (d:ℕ) (u v w:Perm n) :=
 let a:=gF (ap v (ar w));let b:=gF (ap u (ar w))
 f1 d v w 0*aF d w (a+b)*(f1 d u w a)⁻¹
lemma qY (u v w:Perm n):aE u v w=jI (af u v w) u v w:=by simp [aE,jI,f1,qU]
lemma upper_map {R S:Type} [CommRing R] [CommRing S] (φ:R →+* S) {A:Sq n R} (h:a9 A):a9 (φ.mapMatrix A) :=
 ⟨fun i=>(congrArg φ (h.1 i)).trans (map_one φ),fun i j e=>(congrArg φ (h.2 i j e)).trans (map_zero φ)⟩
lemma qI {R:Type} [CommRing R] {A B:Sq n R} (ha:a9 A) (hb:a9 B):a9 (A*B):=ms (Submonoid.mul_mem _ (bF _ ha) (bF _ hb))
lemma ru (d:ℕ) (u v w:Perm n) (hu:a3 u w) (hv:a3 v w) (dim:d=af u v w) (hA:a9 (f1 d v w 0)) (hB:a9 (f1 d u w (gF (ap v (ar w))))):∃ σ:a1 d ≃ₐ[ℚ] a1 d,σ.mapMatrix (jI d u v w)=(jI d v u w)⁻¹∧a9 (jI d v u w):=by
 let a:=gF (ap v (ar w));let b:=gF (ap u (ar w))
 have hd:a+b+(aO w).length≤ d:=by
   have e:=oy hu; have e':=oy hv;change b+_=_ at e;change a+_=_ at e';rw [eV,dim];have bound:=cE w;unfold af; omega
 let σ:=nC w d a b hd
 have ha:σ.mapMatrix (f1 d v w 0)=f1 d v w b:=by
   rw [f1,py]
   congr 1
   apply o3;intro k hk
   simp only [zero_add,kP,kL,σ,oS w (show k< a from hk) (show a+b≤ d by omega)]
 have hb:σ.mapMatrix (f1 d u w a)=f1 d u w 0:=by
   rw [f1,py]
   congr 1
   apply o3;intro k hk
   simp only [zero_add,kP,kL,σ,o9 w (show k< b from hk) (show a+b≤ d by omega)]
 have A:=ha▸upper_map σ.toRingHom hA;have B:=hb▸upper_map σ.toRingHom hB
 have stab:a9 (aF d w (a+b)):=by rw [pW]; exact (jE ..).1
 have st:=q2 w d a b hd
 refine ⟨σ,?_,?_⟩
 · change σ.mapMatrix (f1 d v w 0*aF d w (a+b)*(f1 d u w a)⁻¹) =
     (f1 d u w 0*aF d w (b+a)*(f1 d v w b)⁻¹)⁻¹
   rw [map_mul,map_mul,show σ.mapMatrix (f1 d u w a)⁻¹=(σ.mapMatrix (f1 d u w a))⁻¹ from matrix_map_inverse σ.toRingEquiv _,
     ha,hb,show σ.mapMatrix (aF d w (a+b))=_ from st,Nat.add_comm b a,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
     Matrix.inv_eq_right_inv (b8 A).2.2,Matrix.mul_assoc]
 · change a9 (_*aF d w (b+a)*_);rw [Nat.add_comm b a]; exact qI (qI B stab) (b8 A).1
abbrev oU (u v w:Perm n):=f1 (af u v w) v w 0
abbrev lY (u v w:Perm n):=f1 (af u v w) u w
 (al (d:=af u v w) (ap v (ar w)) 0).2
lemma lN (u v w:Perm n) (hu:a3 u w) (hv:a3 v w) (hA:a9 (oU u v w)) (hB:a9 (lY u v w)):∃ τ:a1 (af u v w) ≃ₐ[ℚ] a1 (af v u w),∀ p,τ (aq u v w p)=aq v u w (o7 n p):=by
 let atMap (d:ℕ) (u v:Perm n):=aeval (R:=ℚ) (entries (jI d u v w))
 have eq (u v:Perm n):aq u v w=atMap (af u v w) u v:=by rw [aq,qY]; rfl
 rw [eq,eq]
 rw [show af v u w=af u v w by simp [af,Nat.add_comm (inversionLength v)]]
 simp only [lY,qU,zero_add] at hB;obtain ⟨σ,h,upper⟩:=ru _ u v w hu hv rfl hA hB
 refine ⟨σ,fun p=>DFunLike.congr_fun (f:=σ.toAlgHom.comp (atMap _ u v))
   (g:=(atMap _ v u).comp (o7 n).toAlgHom) ?_ p⟩
 apply algHom_ext;intro i;have e:=mo (atMap (af u v w) v u)
 have restore:a2 (fun i=>atMap (af u v w) v u (X i))=jI _ v u w:=by
   simp only [atMap,aeval_X]; exact aG _ upper
 rw [restore] at e;change σ (atMap _ u v (X i))=atMap _ v u (g9 n (X i));simp only [atMap,aeval_X,g9]
 exact congrArg (fun M:Sq n (a1 (af u v w))=>entries M i) (h.trans e.symm)
lemma oF (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n) (hu:a3 u w) (hv:a3 v w) (hA:a9 (oU u v w)) (hB:a9 (lY u v w)):aW u v w=aW v u w∧bE (aq u v w)=bE (aq v u w)∧dk (aq u v w) _ (bt hf)=dk (aq v u w) _ (bt hf)∧c2 a3 f hf u v w=c2 a3 f hf v u w:=by obtain ⟨σ,h⟩:=lN u v w hu hv hA hB;exact qo u v w σ h f hf
lemma M_geom_swap (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n) (hA:a3 u w→ a3 v w→ a9 (oU u v w)) (hB:a3 u w→ a3 v w→ a9 (lY u v w)):c2 a3 f hf u v w=c2 a3 f hf v u w:=by
 by_cases hu:a3 u w
 · by_cases hv:a3 v w
   · exact (oF f hf u v w hu hv (hA hu hv) (hB hu hv)).2.2.2
   · simp [c2,hv]
 · simp [c2,hu]
end
end OMA.S_arxiv_2608_17378.SW.TS
namespace OMA.S_arxiv_2608_17378.SW
open Matrix
noncomputable section
variable {n k:ℕ} {R:Type} [CommRing R]
def a8 (A:Sq n R) (h:k≤ n) (I:Fin k→ Fin n):R :=
 (A.submatrix I (Fin.castLE h)).det
lemma b5 (A B:Sq n R) (hB:B.IsUpperTriangular) (h:k≤ n) (I:Fin k→ Fin n):a8 (A*B) h I=a8 A h I*∏ j:Fin k,B (Fin.castLE h j) (Fin.castLE h j):=by
 let c:=Fin.castLE h
 have prod:(A*B).submatrix I c=A.submatrix I c*B.submatrix c c:=by
   ext i j;apply Eq.symm;simp only [Matrix.mul_apply,Matrix.submatrix_apply]
   apply Fintype.sum_of_injective c (Fin.castLE_injective h) _ (fun l=>A (I i) l*B l (c j)) _ (fun _=>rfl)
   intro l hl
   have large:k≤ l.val:=by
     by_contra! hs
     exact hl ⟨⟨l.val,hs⟩,rfl⟩
   have lt:c j< l:=(show j.val< l.val from lt_of_lt_of_le j.isLt large)
   exact (congrArg (fun x:R=>A (I i) l*x) (hB lt)).trans (mul_zero _)
 have upper:(B.submatrix c c).IsUpperTriangular:=fun _ _ lt=>hB lt
 exact (congrArg Matrix.det prod).trans (by rw [Matrix.det_mul,Matrix.det_of_isUpperTriangular upper]; rfl)
def cd (I:Fin k→ Fin n) (r:ℕ):ℤ :=
 ∑ j:Fin k,if (I j).val< r then 1 else 0
lemma bA (w:Perm n) (h:k≤ n) (r:ℕ):cd (fun j=>w (Fin.castLE h j)) r=ag w k r:=by
 apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
 · intro l hl
   have large:¬ l.val< k:=fun hs=>hl ⟨⟨l.val,hs⟩,rfl⟩
   simp [large]
 · intro j;simp [j.isLt]
def bN (w:Perm n):Set (Sq n R) :=
 {A|∀ k (h:k≤ n) (I:Fin k→ Fin n),a8 A h I≠0 →
   ∀ r,ag w k r≤ cd I r}
def b4 (v:Perm n):Set (Sq n R) :=
 {A|∀ k (h:k≤ n) (I:Fin k→ Fin n),a8 A h I≠0 →
   ∀ r,cd I r≤ ag v k r}
def c3 (v w:Perm n):Set (Sq n R):=bN w ∩ b4 v
lemma og {v w:Perm n} (hv:a3 v w):bN (R:=R) v ⊆ bN w :=
 fun _ h k hk I hn r=>((ai _ _).mp hv k r).trans (h k hk I hn r)
lemma k2 {v w:Perm n} (hv:a3 v w):b4 (R:=R) w ⊆ b4 v :=
 fun _ h k hk I hn r=>(h k hk I hn r).trans ((ai _ _).mp hv k r)
def bW (z:Perm n) (a b:Fin n) (t:R):Sq n R :=
 fun r j=>(if z j=r then 1 else 0)+(if j=a∧z b=r then t else 0)
def markStep (p:Perm n × List (Fin (n-1) × Bool)) (i:Fin (n-1)) :=
 if p.1 (adjacentPositions i).2< p.1 (adjacentPositions i).1 then
   (p.1*a6 i,(i,true) :: p.2) else (p.1,(i,false) :: p.2)
def ei (l:List (Fin (n-1) × Bool)):=(l.filter Prod.snd).map Prod.fst
def colStep {d:ℕ} (p:Sq n (a1 d) × ℕ) (s:Fin (n-1) × Bool) :=
 let (a,b):=adjacentPositions s.1
 if s.2 then (p.1.submatrix id (Equiv.swap a b),p.2)
 else (p.1.updateCol a (fun r=>p.1 r a+parameter d p.2*p.1 r b),p.2+1)
def dS (v:Perm n) (A:Sq n R):Prop :=
 (∀ j,A (v j) j=1)∧∀ j r,r< v j→ A r j=0
lemma q4 {d:ℕ} {v:Perm n} {p:Sq n (a1 d) × ℕ} (i:Fin (n-1)) (h:v (adjacentPositions i).1< v (adjacentPositions i).2) (hp:dS v p.1):dS v (colStep p (i,false)).1:=by
 constructor
 · intro j
   by_cases hj:j=(adjacentPositions i).1
   · subst j; simp [colStep,hp.1,hp.2 _ _ h]
   · simp [colStep,hj,hp.1]
 · intro j r hr
   by_cases hj:j=(adjacentPositions i).1
   · subst j; simp [colStep,hp.2 _ _ hr,hp.2 _ _ (hr.trans h)]
   · simp [colStep,hj,hp.2 _ _ hr]
lemma qZ {d:ℕ} {v:Perm n} {p:Sq n (a1 d) × ℕ} (i:Fin (n-1)) (hp:dS (v*a6 i) p.1):dS v (colStep p (i,true)).1:=by
 exact ⟨fun j=>by simpa [colStep,a6] using hp.1 (a6 i j),
   fun j r h=>by simpa [colStep,a6] using hp.2 (a6 i j) r (by simpa [a6] using h)⟩
lemma h9 {d:ℕ} (l:List (Fin (n-1) × Bool)) (s:Fin (n-1) × Bool) (k:ℕ):al (d:=d) (l ++ [s]) k=colStep (al l k) s:=by change (l ++ [s]).foldl colStep _=_;rw [List.foldl_append];rfl
lemma sn (l:List (Fin (n-1))) (v w:Perm n) (red:IsReducedWordFor l w) (below:a3 v w) (acc:List (Fin (n-1) × Bool)):∃ tr,l.reverse.foldl markStep (v,acc)=(1,tr ++ acc)∧IsReducedWordFor (ei tr) v∧tr.map Prod.fst=l∧∀ d off,dS v (al (d:=d) tr off).1:=by
 induction l using List.reverseRecOn generalizing v w acc with
|nil =>
   have ew:w=1:=red.1.symm;subst w
   have ev:=below.eq_of_length_eq (by have:=below.length_le; simpa using this)
   subst v
   exact ⟨[],rfl,⟨rfl,dK.symm⟩,rfl,fun _ _ =>
     ⟨fun _=>by simp [al],fun j r h=>by change r< j at h; simp [al,h.ne]⟩⟩
|append_singleton l i ih =>
   let p:=wordProduct l
   have ew:w=p*a6 i:=by simpa [p] using red.1.symm
   subst w
   have hn:(adjacentPositions i).1≠(adjacentPositions i).2:=by simp [adjacentPositions,Fin.ext_iff]
   have ll:=bq l;change inversionLength p≤ l.length at ll
   have len:l.length+1=inversionLength (p*a6 i):=by simpa using red.2
   have asc:p (adjacentPositions i).1< p (adjacentPositions i).2:=by
     rcases lt_or_gt_of_ne (p.injective.ne hn) with h|h
     · exact h
     · have:=aU _ _ h;omega
   have plen:=aY _ _ asc
   have pr:IsReducedWordFor l p:=⟨rfl,by omega⟩
   have lift:=(oa i asc).mp below
   simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
     List.cons_append,List.foldl_cons]
   by_cases h:v (adjacentPositions i).2< v (adjacentPositions i).1
   · have vd:=aU _ _ h
     have bv:a3 (v*a6 i) p:=by
       rcases lift with hv|hv
       · apply a3.trans _ hv;apply Relation.ReflTransGen.single
         exact ⟨(adjacentPositions i).1,(adjacentPositions i).2,Nat.lt_succ_self i.val,by simp [a6,mul_assoc],vd.symm⟩
       · exact hv.1
     obtain ⟨tr,eq,rt,lt,piv⟩:=ih _ _ pr bv ((i,true)::acc)
     refine ⟨tr ++ [(i,true)],by simpa [markStep,h,List.append_assoc] using eq,?_,by simp [lt],fun d off=>by rw [h9]; exact qZ i (piv d off)⟩
     have take:ei (tr ++ [(i,true)])=ei tr ++ [i]:=by
       simp [ei,List.filter_append]
     rw [take]
     exact ⟨by simp [rt.1,mul_assoc],by simpa [rt.2] using vd⟩
   · have va:=aY v i ((lt_or_gt_of_ne (v.injective.ne hn)).resolve_right h)
     have bv:a3 v p:=lift.resolve_right (fun ⟨_,bad⟩=>by omega)
     obtain ⟨tr,eq,rt,lt,piv⟩:=ih _ _ pr bv ((i,false)::acc)
     refine ⟨tr ++ [(i,false)],by simpa [markStep,h,List.append_assoc] using eq,?_,by simp [lt],fun d off=>by rw [h9]; exact q4 i ((lt_or_gt_of_ne (v.injective.ne hn)).resolve_right h) (piv d off)⟩
     simpa [ei,List.filter_append] using rt
lemma fh {v w:Perm n} (hv:a3 v w):IsReducedWordFor (ei (ap v (ar w))) v∧(ap v (ar w)).map Prod.fst=ar w∧∀ d off,dS v (al (d:=d) (ap v (ar w)) off).1:=by
 have red:IsReducedWordFor (ar w) w:=by
   simpa [ar,aC] using (aC w).choose_spec
 obtain ⟨tr,eq,ht,hl,piv⟩:=sn _ v w red hv []
 have e:ap v (ar w)=tr:=by
   simpa [ap,markStep,a6] using congrArg Prod.snd eq
 exact e▸⟨ht,hl,piv⟩
lemma pK {v w:Perm n} (hv:a3 v w):IsReducedWordFor (ei (ap v (ar w))) v∧(ap v (ar w)).length=inversionLength w :=
 ⟨(fh hv).1,by
   have e:=congrArg List.length (fh hv).2.1
   have red:IsReducedWordFor (ar w) w:=by
     simpa [ar,aC] using (aC w).choose_spec
   simpa [red.2] using e⟩
lemma eM {v w:Perm n} (hv:a3 v w) (d off:ℕ):dS v (al (d:=d) (ap v (ar w)) off).1 :=
 (fh hv).2.2 d off
lemma gh {d:ℕ} {ι:Type} [Finite ι] (φ:MvPolynomial ι ℚ →ₐ[ℚ] a1 d):Nonempty (φ.range →ₐ[ℚ] ℚ):=by
 classical
 let P:=MvPolynomial (Fin d) ℚ;let F:=a1 d;let x (i:ι):=φ (MvPolynomial.X i);obtain ⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P) x
 choose num hnum using hb
 let D:P:=b.val;have hn:D≠0:=nonZeroDivisors.ne_zero b.property
 obtain ⟨q,hq⟩:∃ q:Fin d→ℚ,MvPolynomial.eval q D≠0:=by
   by_contra! h
   exact hn (MvPolynomial.funext fun r=>by simpa using h r)
 let L:=Localization.Away D;let inc:=algebraMap P F;let _:Algebra ℚ L:=((algebraMap P L).comp (algebraMap ℚ P)).toAlgebra
 have hd:IsUnit (inc D):=isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (IsFractionRing.injective P F).ne hn)
 let j:L →ₐ[ℚ] F:=(IsLocalization.Away.lift (S:=L) D hd).toRatAlgHom;have ja (p:P):j (algebraMap P L p)=inc p:=IsLocalization.Away.lift_eq D hd p
 have inj:Function.Injective j:=by
   apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) j.toRingHom).mpr;intro a b;change _↔ j _=j _;rw [ja,ja]
   exact ⟨fun h=>by simpa only [ja] using congrArg j h,fun h=>congrArg _ (IsFractionRing.injective P F h)⟩
 let y (i:ι):=algebraMap P L (num i)*IsLocalization.Away.invSelf (S:=L) D
 have jy (i:ι):j (y i)=x i:=by
   apply mul_left_cancel₀ hd.ne_zero;rw [← ja D,← map_mul]
   have eq:algebraMap P L D*y i=algebraMap P L (num i):=by
     simp only [y,mul_left_comm (algebraMap P L D),IsLocalization.Away.mul_invSelf,mul_one]
   rw [eq,ja,ja]
   simpa only [Algebra.smul_def] using hnum i
 let ψ:=MvPolynomial.aeval (R:=ℚ) y
 have comp:j.comp ψ=φ:=by ext i; simpa [ψ] using jy i
 let spec:L →ₐ[ℚ] ℚ:=(IsLocalization.Away.lift (S:=L) D (g:=MvPolynomial.eval q) (isUnit_iff_ne_zero.mpr hq)).toRatAlgHom
 refine ⟨AlgHom.liftOfSurjective φ.rangeRestrict φ.rangeRestrict_surjective (spec.comp ψ) ?_⟩
 intro p hp;have zero:φ p=0:=congrArg Subtype.val (show φ.rangeRestrict p=0 from hp)
 have hz:ψ p=0:=inj (by simpa [← comp] using zero)
 change spec (ψ p)=0;rw [hz,map_zero]
lemma kd {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d):(eZ φ.rangeRestrict).Nonempty:=by
 obtain ⟨e⟩:=gh φ;let x (p:aj n):=e (φ.rangeRestrict (MvPolynomial.X p))
 refine ⟨a2 x,⟨fun i=>by simp [a2],fun i j h=>by simp [a2,h.asymm,h.ne']⟩,e,?_⟩
 intro p;simp [entries,a2,p.2,x]
lemma qB {d:ℕ} (l:List (Fin (n-1) × Bool)) (p:Sq n (a1 d) × ℕ):(l.foldl colStep p).2=p.2+(l.filter (! ·.2)).length:=by
 induction l generalizing p with
|nil=>simp
|cons s l ih =>
   cases s with
  |mk i t =>
     cases t <;> simp [colStep,ih]
     omega
lemma aM {d:ℕ} {v w:Perm n} (hv:a3 v w) (offset:ℕ):(al (d:=d) (ap v (ar w)) offset).2 =
     offset+(inversionLength w - inversionLength v):=by
 let l:=ap v (ar w);change (l.foldl colStep ((1:Sq n (a1 d)),offset)).2=_;rw [qB];obtain ⟨red,hl⟩:=pK hv
 have taken:(l.filter Prod.snd).length=inversionLength v:=by
   simpa [ei,l] using red.2
 have split:=List.length_eq_length_filter_add (l:=l) Prod.snd;change l.length=inversionLength w at hl;omega
def l9 (n:ℕ):=(List.finRange n).flatMap (fun i=>(List.finRange n).map (fun j=>(i,j)))
def pU (w:Perm n) (p:Fin n × Fin n):Bool :=
 decide (p.1< p.2∧w.symm p.1< w.symm p.2)
def rc (d:ℕ) (w:Perm n) (p:Sq n (a1 d) × ℕ) (ij:Fin n × Fin n) :=
 if ij.1< ij.2∧w.symm ij.1< w.symm ij.2 then (p.1+Matrix.single ij.1 ij.2 (parameter d p.2),p.2+1) else p
def ck (w:Perm n):=((l9 n).filter (pU w)).length
lemma iZ (w:Perm n):ck w+inversionLength w=Fintype.card (aj n):=by
 classical
 let A:=Finset.univ.filter (fun p:Fin n × Fin n=>p.1< p.2)
 let pred:=fun p:Fin n × Fin n=>w.symm p.1< w.symm p.2
 have nd:(l9 n).Nodup:=(List.nodup_finRange n).product (List.nodup_finRange n)
 have e:((l9 n).filter (pU w)).toFinset=A.filter pred:=by
   ext ⟨i,j⟩;simp [A,pred,l9,pU]
 have yes:ck w=(A.filter pred).card:=by
   rw [← e,List.toFinset_card_of_nodup (nd.filter _)];rfl
 have no:A.filter (fun p=>¬ pred p)=d3 w⁻¹:=by
   ext ⟨i,j⟩;simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,pred,ci,Equiv.Perm.inv_def];constructor
   · rintro ⟨h,hh⟩
     exact ⟨h,lt_of_le_of_ne (le_of_not_gt hh) (w.symm.injective.ne h.ne')⟩
   · rintro ⟨h,hh⟩
     exact ⟨h,hh.asymm⟩
 have eq:=Finset.card_filter_add_card_filter_not (s:=A) pred;rw [no,← bD,c5,← yes] at eq;exact eq.trans (Fintype.card_subtype _).symm
lemma cw {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):let d:=af u v w
   let k:=(al (d:=d) (ap v (ar w)) 0).2;let l:=(al (d:=d) (ap u (ar w)) k).2
   l+ck w=d:=by dsimp only;rw [aM hu,aM hv];unfold af;have:=iZ w;have:=hu.length_le;have:=hv.length_le;omega
lemma cm (d:ℕ) (w:Perm n) (offset:ℕ):a9 (aF d w offset):=by
 have step (l:List (Fin n × Fin n)) (p:Sq n (a1 d) × ℕ) (hp:a9 p.1) :
     a9 (l.foldl (rc d w) p).1:=by
   induction l generalizing p with
  |nil=>exact hp
  |cons ij l ih =>
     apply ih;unfold rc
     split
     · rename_i h
       have lt:=h.1
       exact ⟨fun i=>by simp [Matrix.single_apply,hp.1]; grind,
         fun i j h=>by simp [Matrix.single_apply,hp.2 _ _ h]; grind⟩
     · exact hp
 exact step (l9 n) ((1:Sq n (a1 d)),offset)
   ⟨fun i=>by simp,fun i j h=>by simp [h.ne']⟩
def permMat (w:Perm n):Sq n R :=
 fun i j=>if i=w j then 1 else 0
lemma nU (w:Perm n) (h:k≤ n):a8 (permMat (R:=R) w) h (fun j=>w (Fin.castLE h j))=1:=by
 have eq:(permMat (R:=R) w).submatrix (fun j=>w (Fin.castLE h j)) (Fin.castLE h)=1:=by
   ext i j;simp [permMat,Matrix.one_apply]
 exact (congrArg Matrix.det eq).trans Matrix.det_one
lemma lF (w:Perm n) (h:k≤ n) (I:Fin k→ Fin n) (hn:a8 (permMat (R:=R) w) h I≠0) (r:ℕ) :
   cd I r=ag w k r:=by
 classical
 rw [a8,Matrix.det_apply] at hn;obtain ⟨σ,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 have coord (i:Fin k):I (σ i)=w (Fin.castLE h i):=by
   by_contra he
   have hz:∏ j,(permMat (R:=R) w).submatrix I (Fin.castLE h) (σ j) j=0 :=
     Finset.prod_eq_zero (Finset.mem_univ i) (by simp [permMat,he])
   exact hs (by rw [hz,smul_zero])
 rw [← bA w h];apply Eq.symm
 exact Fintype.sum_equiv σ _ _ fun i=>by rw [coord]
lemma gY (w:Perm n) (k r:ℕ):ag w (min k n) r=ag w k r:=by unfold ag;apply Finset.sum_congr rfl;intro j _;simp [j.isLt]
lemma l1 [Nontrivial R] (v w:Perm n):permMat (R:=R) v∈bN w↔ a3 v w:=by
 constructor
 · intro hm;apply (ai ..).mpr;intro k r;let h:=min_le_right k n;have hn:=(nU (R:=R) v h).trans_ne one_ne_zero;have eq:=hm _ h _ hn r
   simpa only [bA,gY] using eq
 · intro hb k h I hn r;rw [lF v h I hn];exact (ai ..).mp hb k r
lemma l2 [Nontrivial R] (v w:Perm n):permMat (R:=R) w∈b4 v↔ a3 v w:=by
 constructor
 · intro hm;apply (ai ..).mpr;intro k r;let h:=min_le_right k n;have hn:=(nU (R:=R) w h).trans_ne one_ne_zero;have eq:=hm _ h _ hn r
   simpa only [bA,gY] using eq
 · intro hb k h I hn r;rw [lF w h I hn];exact (ai ..).mp hb k r
lemma l3 {A:Sq n R} {v:Perm n} (hp:dS v A):A∈b4 v:=by
 classical
 intro k h I hn r;rw [a8,Matrix.det_apply] at hn;obtain ⟨σ,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 have bound (j:Fin k):v (Fin.castLE h j)≤ I (σ j):=by
   by_contra! hg
   have hz:∏ i,A.submatrix I (Fin.castLE h) (σ i) i=0 :=
     Finset.prod_eq_zero (Finset.mem_univ j) (hp.2 _ _ hg)
   exact hs (by rw [hz,smul_zero])
 rw [← bA v h]
 calc
   cd I r=∑ j:Fin k,(if (I (σ j)).val< r then (1:ℤ) else 0) :=
     (Fintype.sum_equiv σ _ _ fun _=>rfl).symm
   _≤ _:=by
     apply Finset.sum_le_sum;intro j _;have hj:(v (Fin.castLE h j)).val≤(I (σ j)).val:=bound j;dsimp only
     split_ifs <;> omega
lemma h7 {A:Sq n R} {v:Perm n} (hp:dS v A) (h:k≤ n):a8 A h (fun j=>v (Fin.castLE h j))=1:=by
 let row:=fun j:Fin k=>v (Fin.castLE h j)
 let M:=A.submatrix row (Fin.castLE h);let ord:LinearOrder (Fin k):=LinearOrder.lift' row (v.injective.comp (Fin.castLE_injective h))
 have tri:@Matrix.IsLowerTriangular (Fin k) R _ ord.toLT M:=fun _ _ ht=>hp.2 _ _ ht
 have diag (i:Fin k):M i i=1:=hp.1 _;change M.det=1;rw [@Matrix.det_of_isLowerTriangular _ _ _ _ _ ord M tri];simp [diag]
lemma fK {d:ℕ} {ι:Type} [Finite ι] (φ:MvPolynomial ι ℚ →ₐ[ℚ] a1 d) (p:MvPolynomial ι ℚ) (hp:φ p≠0):∃ η:φ.range →ₐ[ℚ] ℚ,η (φ.rangeRestrict p)≠0:=by
 let xs:Option ι→ a1 d:=fun j=>j.elim (φ p)⁻¹ (fun i=>φ (MvPolynomial.X i))
 let ψ:=MvPolynomial.aeval (R:=ℚ) xs
 have cmp:ψ.comp (MvPolynomial.rename (R:=ℚ) some)=φ:=by
   ext i;simp [ψ,xs]
 have sub:φ.range≤ ψ.range:=by
   rintro _ ⟨q,rfl⟩
   exact ⟨_,DFunLike.congr_fun cmp q⟩
 let inc:=Subalgebra.inclusion sub;obtain ⟨e⟩:=gh ψ;let a:=inc (φ.rangeRestrict p);let b:=ψ.rangeRestrict (MvPolynomial.X none)
 have ab:a*b=1:=by
   apply Subtype.ext;change φ p*ψ (MvPolynomial.X none)=1;simp [ψ,xs,hp]
 refine ⟨e.comp inc,?_⟩
 change e a≠0;intro zero;have eq:=congrArg e ab;simp [zero] at eq
lemma fY {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (p:MvPolynomial (aj n) ℚ):p∈RingHom.ker φ.toRingHom↔∀ G∈eZ φ.rangeRestrict,MvPolynomial.eval (entries G) p=0:=by
 constructor
 · intro hp G hG;obtain ⟨_,η,eq⟩:=hG
   have comp:η.comp φ.rangeRestrict=MvPolynomial.aeval (entries G):=by ext i; simpa using eq i
   have hz:φ.rangeRestrict p=0:=Subtype.ext (show φ p=0 from hp);change MvPolynomial.aeval (entries G) p=0;rw [← comp,AlgHom.comp_apply,hz,map_zero]
 · intro vanish;change φ p=0
   by_contra hn
   obtain ⟨η,ne⟩:=fK φ p hn;let x (i:aj n):=η (φ.rangeRestrict (MvPolynomial.X i))
   have ev (i:aj n):entries (a2 x) i=x i:=by simp [entries,a2,i.2]
   have atPoint:a2 x∈eZ φ.rangeRestrict :=
     ⟨⟨fun i=>by simp [a2],fun i j h=>by simp [a2,h.asymm,h.ne']⟩,η,fun i=>(ev i).symm⟩
   have comp:η.comp φ.rangeRestrict=MvPolynomial.aeval (entries (a2 x)):=by ext i; simp [ev,x]
   exact ne ((DFunLike.congr_fun comp p).trans (vanish _ atPoint))
def ct (w:Perm n) (C:Sq n R):Prop :=
 (∀ j,C (w j) j=1)∧(∀ j r,w j< r→ C r j=0)∧∀ j i,i< j→ C (w i) j=0
def gH {K:Type} [Field K] (w:Perm n) (A:Sq n K):Prop :=
 ∃ C B:Sq n K,ct w C∧B.IsUpperTriangular∧B.det≠0∧A=C*B
def cJ (C:Sq n R) (a b:Fin n) (t:R):Sq n R :=
 (C*Matrix.transvection a b t).submatrix id (Equiv.swap a b)
lemma qd {w:Perm n} {C:Sq n R} (hC:ct w C) {a b:Fin n} (adj:b.val=a.val+1) (asc:w a< w b) (t:R):ct (w*Equiv.swap a b) (cJ C a b t):=by
 have ab:a< b:=show a.val< b.val by omega
 have newA (r):cJ C a b t r a=C r b+t*C r a:=by simp [cJ]
 have newB (r):cJ C a b t r b=C r a:=by simp [cJ,ab.ne]
 have rest (r j) (ha:j≠a) (hb:j≠b):cJ C a b t r j=C r j:=by
   simp [cJ,Equiv.swap_apply_of_ne_of_ne ha hb,hb]
 obtain ⟨diag,below,earlier⟩:=hC
 refine ⟨?_,?_,?_⟩
 · intro j
   by_cases ha:j=a
   · subst j; simp [newA,diag,below _ _ asc]
   by_cases hb:j=b
   · subst j; simp [newB,diag]
   · simp [rest _ _ ha hb,Equiv.swap_apply_of_ne_of_ne ha hb,diag]
 · intro j r hr
   by_cases ha:j=a
   · subst j; simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left] at hr;simp [newA,below _ _ hr,below _ _ (asc.trans hr)]
   by_cases hb:j=b
   · subst j; exact (newB r).trans (below _ _ (by simpa using hr))
   · exact (rest _ _ ha hb).trans (below _ _ (by simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using hr))
 · intro j i hij
   by_cases ja:j=a
   · subst j;have ib:i≠b:=(hij.trans ab).ne;simp [Equiv.swap_apply_of_ne_of_ne hij.ne ib,newA,earlier _ _ hij,earlier _ _ (hij.trans ab)]
   by_cases jb:j=b
   · subst j
     by_cases ia:i=a
     · subst i; simp [newB,below _ _ asc]
     · have lt:i< a:=by
         change i.val< a.val;have:=Fin.val_ne_of_ne ia;change i.val< b.val at hij;omega
       simp [newB,Equiv.swap_apply_of_ne_of_ne ia hij.ne,earlier _ _ lt]
   · rw [rest _ _ ja jb,Equiv.Perm.mul_apply];apply earlier
     by_cases ia:i=a
     · subst i;rw [Equiv.swap_apply_left];have:=Fin.val_ne_of_ne jb;change b.val< j.val;change a.val< j.val at hij;omega
     by_cases ib:i=b
     · subst i; simpa using ab.trans hij
     · simpa [Equiv.swap_apply_of_ne_of_ne ia ib] using hij
def gV {K:Type} [Field K] (w:Perm n) (A C B:Sq n K):Prop :=
 ct w C∧B.IsUpperTriangular∧B.det≠0∧A=C*B
def f3 {K:Type} [Field K] (D:Sq n K) (a b:Fin n):=D a a / D b a
def jF {K:Type} [Field K] (D:Sq n K) (a b:Fin n) :=
 (Matrix.transvection a b (-(f3 D a b))*D).submatrix (Equiv.swap a b) id
lemma lE {K:Type} [Field K] {C D:Sq n K} {w:Perm n} {a b:Fin n} (adj:b.val=a.val+1) (asc:w a< w b) (frame:ct w C) (nz:D b a≠0) (det:D.det≠0) (almost:∀ i j,j< i→¬ (i=b∧j=a)→ D i j=0):gV (w*Equiv.swap a b) (C*D) (cJ C a b (f3 D a b)) (jF D a b):=by
 let t:=D a a / D b a;let T:=Matrix.transvection a b (-t)*D;let s:=Equiv.swap a b;let H:=T.submatrix s id
 have ab:a< b:=show a.val< b.val by omega
 have ha (j):H a j=D b j:=by simp [H,T,s,ab.ne']
 have hb (j):H b j=D a j - t*D b j:=by simp [H,T,s,sub_eq_add_neg]
 have hr (i j) (ia:i≠a) (ib:i≠b):H i j=D i j:=by
   simp [H,T,s,Equiv.swap_apply_of_ne_of_ne ia ib,ia]
 change ct _ _∧H.IsUpperTriangular∧H.det≠0∧_=_*H
 refine ⟨qd frame adj asc t,?_,?_,?_⟩
 · intro i j h;change j< i at h
   by_cases ia:i=a
   · subst i
     exact (ha j).trans (almost _ _ (h.trans ab) (by simp [h.ne]))
   by_cases ib:i=b
   · subst i
     by_cases ja:j=a
     · subst j; rw [hb]; simp [t,nz]
     have ja':j< a:=by
       have:=Fin.val_ne_of_ne ja;change j.val< b.val at h;change j.val< a.val;omega
     rw [hb,almost _ _ ja' (by simp [ab.ne]),almost _ _ h (by simp [ja]),mul_zero,sub_zero]
   · exact (hr _ _ ia ib).trans (almost i j h (by simp [ib]))
 · change (T.submatrix s id).det≠0;rw [Matrix.det_permute]
   apply mul_ne_zero (by simp [s,ab.ne])
   simpa [T,Matrix.det_mul,ab.ne] using det
 · unfold cJ;change C*D=_*T.submatrix s id;rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id];dsimp only [T];change C*D=(C*Matrix.transvection a b t)*(Matrix.transvection a b (-t)*D)
   rw [Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.transvection a b t),Matrix.transvection_mul_transvection_same _ _ ab.ne,
     add_neg_cancel,Matrix.transvection_zero,Matrix.one_mul]
lemma oM {K:Type} [Field K] {C B:Sq n K} {w:Perm n} {a b:Fin n} (adj:b.val=a.val+1) (asc:w a< w b) (frame:ct w C) (upper:B.IsUpperTriangular) (det:B.det≠0):(let D:=B.submatrix id (Equiv.swap a b)
    gV (w*Equiv.swap a b) ((C*B).submatrix id (Equiv.swap a b))
      (cJ C a b (f3 D a b)) (jF D a b)) ∧
   ∀ t:K,t≠0→ let D:=B*Matrix.transvection b a t
     gV (w*Equiv.swap a b) ((C*B)*Matrix.transvection b a t)
       (cJ C a b (f3 D a b)) (jF D a b):=by
 have ab:a< b:=show a.val< b.val by omega
 have diag (j):B j j≠0:=by
   rw [Matrix.det_of_isUpperTriangular upper] at det;exact (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
 constructor
 · have eq:(C*B).submatrix id (Equiv.swap a b)=C*B.submatrix id (Equiv.swap a b) :=
     Matrix.submatrix_mul C B id id _ Function.bijective_id
   rw [eq];apply lE adj asc frame
   · simpa using diag b
   · rw [Matrix.det_permute']; exact mul_ne_zero (by simp [ab.ne]) det
   · intro i j h exc
     by_cases ja:j=a
     · subst j
       have ne:i≠b:=fun he=>exc ⟨he,rfl⟩
       have lt:b< i:=by
         have:=Fin.val_ne_of_ne ne;change a.val< i.val at h;change b.val< i.val;omega
       simpa using upper lt
     by_cases jb:j=b
     · subst j; simpa using upper (ab.trans h)
     · simpa [Equiv.swap_apply_of_ne_of_ne ja jb] using upper h
 · intro t ht;rw [Matrix.mul_assoc];apply lE adj asc frame
   · simp [upper ab,ht,diag]
   · simpa [Matrix.det_mul,ab.ne'] using det
   · intro i j h exc
     by_cases ja:j=a
     · subst j
       have ne:i≠b:=fun he=>exc ⟨he,rfl⟩
       have lt:b< i:=by
         have:=Fin.val_ne_of_ne ne;change a.val< i.val at h;change b.val< i.val;omega
       simp [upper h,upper lt]
     · simp [ja,upper h]
lemma gN {α:Type} (f:α→ Fin n→ α) (init:α) (P:ℕ→ α→ Prop) (h0:P 0 init) (step:∀ i x,P i.val x→ P (i.val+1) (f x i)):P n ((List.finRange n).foldl f init):=by
 have inv (s:ℕ) (hs:s≤ n):P s (((List.finRange n).take s).foldl f init):=by
   induction s with
  |zero=>simpa using h0
  |succ s ih =>
     have lt:s<(List.finRange n).length:=by simpa using hs
     rw [List.take_succ_eq_append_getElem lt,List.foldl_append]
     have ix:(List.finRange n)[s]=(⟨s,by omega⟩:Fin n):=by
       apply Fin.ext;simp
     simp only [List.foldl_cons,List.foldl_nil,ix]
     exact step ⟨s,by omega⟩ _ (ih (by omega))
 simpa only [List.take_of_length_le (show (List.finRange n).length≤ n by simp)] using inv n le_rfl
def eH {K:Type} [Field K] (C B:Sq n K) (j r:Fin n) (s:ℕ) :=
 ∑ i:Fin n,if s≤ i.val then C r i*B i j else 0
lemma pF {K:Type} [Field K] (C B:Sq n K) (j r i:Fin n):eH C B j r i.val=eH C B j r (i.val+1)+C r i*B i j:=by
 have eq (l:Fin n):(if i.val≤ l.val then C r l*B l j else 0) =
     (if i.val+1≤ l.val then C r l*B l j else 0)+(if l=i then C r i*B i j else 0):=by
   by_cases h:l=i
   · subst l; simp
   · have ne:=Fin.val_ne_of_ne h
     by_cases le:i.val≤ l.val
     · have lt:i.val+1≤ l.val:=by omega
       simp [h,lt,le]
     · have lt:¬ i.val+1≤ l.val:=by omega
       simp [h,lt,le]
 simp only [eH,eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
lemma oY {K:Type} [Field K] {C:Sq n K} {w:Perm n} (frame:ct w C) (B:Sq n K) (j i:Fin n):eH C B j (w i) i.val=B i j:=by
 unfold eH;rw [Finset.sum_eq_single i]
 · simp [frame.1]
 · intro l _ hl
   by_cases h:i.val≤ l.val
   · have lt:i< l:=lt_of_le_of_ne h hl.symm;simp [h,frame.2.2 _ _ lt]
   · simp [h]
 · simp
lemma pG {K:Type} [Field K] (C B:Sq n K) (hB:B.IsUpperTriangular) (j r:Fin n):eH C B j r j.val=C r j*B j j:=by
 unfold eH;rw [Finset.sum_eq_single j]
 · simp
 · intro l _ hl
   by_cases h:j.val≤ l.val
   · have lt:j< l:=lt_of_le_of_ne h hl.symm;simp [h,hB lt]
   · simp [h]
 · simp
def nB {K:Type} [Field K] (w:Perm n) (j:Fin n) (N:Sq n K) (i:Fin n) :=
 if i< j then N.updateCol j (fun r=>N r j - N (w i) j*N r i) else N
lemma qe {K:Type} [Field K] {w:Perm n} {C B M:Sq n K} (j:Fin n) (frame:ct w C) (upper:B.IsUpperTriangular) (prev:∀ r i,M r i=if i< j then C r i else (C*B) r i):let T:=(List.finRange n).foldl (nB w j) M
   (∀ r,T r j=C r j*B j j)∧∀ r l,l≠j→ T r l=M r l:=by
 let P (s:ℕ) (N:Sq n K):=(∀ r,N r j=eH C B j r (min s j.val)) ∧
   ∀ r l,l≠j→ N r l=M r l
 have start:P 0 M:=⟨fun r=>by simp [prev,eH,Matrix.mul_apply],fun _ _ _=>rfl⟩
 have step (i:Fin n) (N:Sq n K) (hp:P i.val N):P (i.val+1) (nB w j N i):=by
   by_cases h:i< j
   · refine ⟨?_,fun r l hl=>by simpa [nB,h,hl] using hp.2 r l hl⟩
     intro r;have hh:i.val+1≤ j.val:=h
     have now (a):N a j=eH C B j a i.val:=by simpa [min_eq_left (show i.val≤ j.val from h.le)] using hp.1 a
     have old:N r i=C r i:=by rw [hp.2 r i h.ne,prev,if_pos h]
     simp only [nB,if_pos h,Matrix.updateCol_self,now,old,oY frame,min_eq_left hh];rw [pF C B j r i];ring
   · have le:j.val≤ i.val:=le_of_not_gt h
     simpa only [P,nB,if_neg h,min_eq_right le,min_eq_right (Nat.le_succ_of_le le)] using hp
 have inv:=gN _ _ P start step
 exact ⟨fun r=>by simpa only [min_eq_right j.isLt.le,pG C B upper] using inv.1 r,inv.2⟩
lemma bY {K:Type} [Field K] {w:Perm n} {C B:Sq n K} (frame:ct w C) (upper:B.IsUpperTriangular) (det:B.det≠0):c0 w (C*B)=C.submatrix id w.symm:=by
 let step (M:Sq n K) (j:Fin n) :=
   let T:=(List.finRange n).foldl (nB w j) M
   T.updateCol j (fun r=>T r j / T (w j) j)
 let P (s:ℕ) (M:Sq n K):=∀ r i,M r i=if i.val< s then C r i else (C*B) r i
 have init:P 0 (C*B):=fun _ _=>by simp
 have next (j:Fin n) (M:Sq n K) (hp:P j.val M):P (j.val+1) (step M j):=by
   obtain ⟨col,other⟩:=qe j frame upper hp;intro r i
   by_cases e:i=j
   · subst i
     have diag:B j j≠0:=by
       rw [Matrix.det_of_isUpperTriangular upper] at det;exact (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
     simp [step,col,frame.1,diag]
   · have iff:i.val< j.val+1↔ i.val< j.val:=by have:=Fin.val_ne_of_ne e; omega
     simp only [step,Matrix.updateCol_ne e,other r i e,iff];exact hp r i
 have result:=gN step _ P init next;change ((List.finRange n).foldl step (C*B)).submatrix id w.symm=_
 congr 1
 ext r j
 simpa [j.isLt] using result r j
lemma jB {K:Type} [Field K] {A:Sq n K} {w:Perm n} (ha:gH w A):a9 (c0 w A):=by
 obtain ⟨C,B,frame,upper,det,rfl⟩:=ha;rw [bY frame upper det]
 exact ⟨fun i=>by simpa using frame.1 (w.symm i),fun i j h=>frame.2.1 _ _ (by simpa using h)⟩
def gI {K:Type} [Field K] (E:Subfield K) (A:Sq n K):=∀ i j,A i j∈E
lemma nT {K:Type} [Field K] {C:Sq n K} {w:Perm n} {a b:Fin n} {t:K} (ab:a< b) (frame:ct w C) (E:Subfield K) (he:gI E (cJ C a b t)):t∈E∧gI E C:=by
 have ha (r):C r b+t*C r a∈E:=by simpa [cJ] using he r a
 have hb (r):C r a∈E:=by simpa [cJ,ab.ne] using he r b
 have ht:t∈E:=by simpa [frame.2.2 _ _ ab,frame.1] using ha (w a)
 refine ⟨ht,fun r j=>?_⟩
 by_cases ja:j=a
 · subst j; exact hb r
 by_cases jb:j=b
 · subst j
   simpa using E.sub_mem (ha r) (E.mul_mem ht (hb r))
 · simpa [cJ,Equiv.swap_apply_of_ne_of_ne ja jb,jb] using he r j
lemma mY {K:Type} [Field K] (E:Subfield K) {D:Sq n K} {a b:Fin n} (he:gI E D) (ht:f3 D a b∈E):gI E (jF D a b):=by
 intro i j;change (Matrix.transvection a b (-(f3 D a b))*D) ((Equiv.swap a b) i) j∈E
 by_cases h:(Equiv.swap a b) i=a
 · rw [h,Matrix.transvection_mul_apply_same];exact E.add_mem (he _ _) (E.mul_mem (E.neg_mem ht) (he _ _))
 · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ h];exact he _ _
def jN {d:ℕ} (w:Perm n) (A:Sq n (a1 d)) (off stop:ℕ) :=
 ∃ C B,gV w A C B∧∀ E:Subfield (a1 d),gI E C →
   gI E B∧∀ j,off≤ j→ j< stop→ parameter d j∈E
lemma q7 {d:ℕ} {S:Sq n (a1 d) × ℕ} {off:ℕ} {w:Perm n} (i:Fin (n-1)) (take:Bool) (asc:w (adjacentPositions i).1< w (adjacentPositions i).2) (prev:jN w S.1 off S.2) (budget:(colStep S (i,take)).2≤ d):jN (w*a6 i) (colStep S (i,take)).1 off (colStep S (i,take)).2:=by
 let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2;have ab:a< b:=Nat.lt_succ_self i.val;obtain ⟨C,B,⟨frame,upper,det,eq⟩,recov⟩:=prev;have fact:=oM (a:=a) (b:=b) rfl asc frame upper det
 cases take with
|true =>
   let D:=B.submatrix id (Equiv.swap a b)
   refine ⟨cJ C a b (f3 D a b),jF D a b,?_,?_⟩
   · change gV _ (S.1.submatrix id (Equiv.swap a b)) _ _;rw [eq];exact fact.1
   · intro E he;obtain ⟨hx,hc⟩:=nT ab frame E he;obtain ⟨hb,params⟩:=recov E hc
     exact ⟨mY E (fun r j=>hb r ((Equiv.swap a b) j)) hx,params⟩
|false =>
   let t:=parameter d S.2
   have nz:t≠0:=by
     change S.2+1≤ d at budget;simp only [t,parameter,dif_pos (show S.2< d from budget)]
     exact fun e=>MvPolynomial.X_ne_zero _ ((IsFractionRing.injective _ _) (e.trans (map_zero _).symm))
   let D:=B*Matrix.transvection b a t;let x:=f3 D a b
   have eqStep:(colStep S (i,false)).1=(C*B)*Matrix.transvection b a t:=by
     rw [← eq];ext r j
     by_cases h:j=a
     · subst j; simp [a,b,t,colStep]
     · change j≠(adjacentPositions i).1 at h;simp [colStep,a,b,h]
   refine ⟨cJ C a b x,jF D a b,eqStep▸fact.2 t nz,?_⟩
   intro E he;obtain ⟨hx,hc⟩:=nT ab frame E he;obtain ⟨hb,params⟩:=recov E hc
   have diag (j):B j j≠0:=by
     rw [Matrix.det_of_isUpperTriangular upper] at det;exact (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
   have recover:B a a / (x*B b b - B a b)=t:=by
     dsimp only [x,f3,D];rw [Matrix.mul_transvection_apply_same,Matrix.mul_transvection_apply_same,upper ab,zero_add];field_simp [nz,diag];ring
   have ht:t∈E:=recover▸E.div_mem (hb a a) (E.sub_mem (E.mul_mem hx (hb b b)) (hb a b))
   refine ⟨mY E ?_ hx,?_⟩
   · intro r j
     by_cases h:j=a
     · subst j
       simpa [D] using E.add_mem (hb r a) (E.mul_mem ht (hb r b))
     · simpa [D,h] using hb r j
   · intro j low hi;change j< S.2+1 at hi
     by_cases hj:j=S.2
     · subst j; exact ht
     · exact params j low (by omega)
lemma eX {d:ℕ} (l:List (Fin (n-1) × Bool)) (w:Perm n) (red:IsReducedWordFor (l.map Prod.fst) w) (off:ℕ) (budget:(al (d:=d) l off).2≤ d) :
   jN w (al (d:=d) l off).1 off (al (d:=d) l off).2:=by
 induction l using List.reverseRecOn generalizing w with
|nil =>
   have ew:w=1:=red.1.symm;subst w
   have frame:ct (1:Perm n) (1:Sq n (a1 d)):=by
     exact ⟨fun j=>Matrix.one_apply_eq j,fun j r h=>Matrix.one_apply_ne (show r≠j from h.ne'),
       fun j i h=>Matrix.one_apply_ne (show i≠j from h.ne)⟩
   refine ⟨1,1,⟨frame,fun i j h=>by simp [show i≠j from h.ne'],by simp,by simp [al]⟩,?_⟩
   intro E he
   exact ⟨he,fun j low hi=>(Nat.not_lt_of_le low hi).elim⟩
|append_singleton l s ih =>
   obtain ⟨i,t⟩:=s;let p:=wordProduct (l.map Prod.fst)
   have ew:w=p*a6 i:=by simpa [p] using red.1.symm
   subst w;have le:=bq (l.map Prod.fst)
   have bound:inversionLength p≤ l.length:=by simpa [p] using le
   have len:l.length+1=inversionLength (p*a6 i):=by simpa using red.2
   have hn:(adjacentPositions i).1≠(adjacentPositions i).2:=by simp [adjacentPositions,Fin.ext_iff]
   have asc:p (adjacentPositions i).1< p (adjacentPositions i).2:=by
     rcases lt_or_gt_of_ne (p.injective.ne hn) with h|h
     · exact h
     · have:=aU _ _ h;omega
   have rise:=aY _ _ asc
   have pr:IsReducedWordFor (l.map Prod.fst) p:=⟨rfl,by simp; omega⟩
   rw [h9] at budget ⊢;apply q7 i t asc _ budget;apply ih p pr
   cases t <;> simp [colStep] at budget <;> omega
lemma bV {v w:Perm n} (hv:a3 v w) (d off:ℕ) (budget:off+(inversionLength w - inversionLength v)≤ d):gH w (al (d:=d) (ap v (ar w)) off).1:=by
 have red:IsReducedWordFor ((ap v (ar w)).map Prod.fst) w:=by
   rw [(fh hv).2.1]
   simpa [ar,aC] using (aC w).choose_spec
 obtain ⟨C,B,frame,_⟩:=eX _ w red off (by simpa only [aM hv] using budget)
 exact ⟨C,B,frame⟩
lemma dA {v w:Perm n} (hv:a3 v w) (d off:ℕ) (budget:off+(inversionLength w - inversionLength v)≤ d):a9 (c0 w (al (d:=d) (ap v (ar w)) off).1) :=
 jB (bV hv d off budget)
lemma cT {K:Type} [Field K] {A:Sq n K} {w:Perm n} (hA:gH w A):∃ B:Sq n K,B.IsUpperTriangular∧B.det≠0∧A=(c0 w A).submatrix id w*B:=by
 obtain ⟨C,B,frame,upper,det,rfl⟩:=hA
 refine ⟨B,upper,det,?_⟩
 rw [bY frame upper det]
 congr 1
 ext i j;simp
lemma lU {K:Type} [Field K] {A:Sq n K} {w:Perm n} (ha:gH w A) (h:k≤ n):a8 A h (fun i=>w (Fin.castLE h i))≠0:=by
 obtain ⟨C,B,frame,upper,det,rfl⟩:=ha;let c:=Fin.castLE h
 let M:=C.submatrix (fun j=>w (c j)) c
 have tri:M.IsLowerTriangular:=fun _ _ ht=>frame.2.2 _ _ ht
 have diag (i:Fin k):M i i=1:=frame.1 _
 have one:M.det=1:=by simp [Matrix.det_of_isLowerTriangular _ tri,diag]
 rw [b5 _ _ upper,show a8 C h (fun i=>w (Fin.castLE h i))=1 from one,one_mul]
 rw [Matrix.det_of_isUpperTriangular upper] at det
 exact Finset.prod_ne_zero_iff.mpr fun i _=>(Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
lemma j6 {B:Sq n R} (h:B∈bK n R):∀ A:Sq n R,a9 A→ a9 (A*B):=by
 induction h using Submonoid.closure_induction with
|one=>simp
|mem x hx =>
   obtain ⟨i,j,c,adj,rfl⟩:=hx
   exact fun _ hA=>hA.transvection (show i.val< j.val by omega) c
|mul x y _ _ hx hy =>
   intro A hA;rw [← Matrix.mul_assoc];exact hy _ (hx _ hA)
lemma a9.mul {A B:Sq n R} (ha:a9 A) (hb:a9 B):a9 (A*B) :=
 j6 (bF B hb) A ha
lemma a9.inv {K:Type} [Field K] {A:Sq n K} (ha:a9 A):a9 A⁻¹:=by
 obtain ⟨B,hb,eq⟩:=eD (bF A ha);rw [Matrix.inv_eq_right_inv eq]
 have one:a9 (1:Sq n K):=⟨fun _=>by simp,fun _ _ h=>by simp [h.ne']⟩
 simpa using j6 hb 1 one
lemma c7 {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):a9 (aE u v w):=by
 let d:=af u v w;let s:=(al (d:=d) (ap v (ar w)) 0).2;have count:=cw hu hv;change (al (d:=d) (ap u (ar w)) s).2+_=d at count;rw [aM hu] at count
 have bound:s+(inversionLength w - inversionLength u)≤ d:=by omega
 have vs:s=0+(inversionLength w - inversionLength v):=aM hv 0
 exact ((dA hv d 0 (by omega)).mul (cm _ _ _)).mul
   (dA hu d s bound).inv
lemma mg {C:Sq n R} {w:Perm n} (hc:ct w C):C∈bN w:=by
 intro k h I hn r;rw [a8,Matrix.det_apply] at hn;obtain ⟨σ,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 have bound (j:Fin k):I (σ j)≤ w (Fin.castLE h j):=by
   by_contra! hg
   have hz:∏ i,C.submatrix I (Fin.castLE h) (σ i) i=0 :=
     Finset.prod_eq_zero (Finset.mem_univ j) (hc.2.1 _ _ hg)
   exact hs (by rw [hz,smul_zero])
 rw [← bA w h]
 calc
   _≤∑ j:Fin k,(if (I (σ j)).val< r then (1:ℤ) else 0):=by
     apply Finset.sum_le_sum;intro j _;have hj:(I (σ j)).val≤(w (Fin.castLE h j)).val:=bound j;dsimp only
     split_ifs <;> omega
   _=_:=Fintype.sum_equiv σ _ _ fun _=>rfl
lemma dC {v w:Perm n} (hv:a3 v w) (d off:ℕ) (budget:off+(inversionLength w - inversionLength v)≤ d):(al (d:=d) (ap v (ar w)) off).1∈c3 v w:=by
 refine ⟨?_,l3 (eM hv d off)⟩
 obtain ⟨C,B,hc,hB,_,eq⟩:=bV hv d off budget;rw [eq];intro k h I hn r;rw [b5 _ _ hB] at hn;exact mg hc k h I (left_ne_zero_of_mul hn) r
lemma eN {v w:Perm n} (hv:a3 v w) (d off:ℕ) (budget:off+(inversionLength w - inversionLength v)≤ d) (E:Subfield (a1 d)) (known:∀ i j,c0 w (al (d:=d) (ap v (ar w)) off).1 i j∈E)
   {k:ℕ} (low:off≤ k) (high:k< off+(inversionLength w - inversionLength v)):parameter d k∈E:=by
 let l:=ap v (ar w)
 have red:IsReducedWordFor (l.map Prod.fst) w:=by
   dsimp only [l];rw [(fh hv).2.1]
   simpa [ar,aC] using (aC w).choose_spec
 have stop:(al (d:=d) l off).2=_:=aM hv off;obtain ⟨C,B,⟨frame,upper,det,eq⟩,recov⟩:=eX l w red off (stop▸budget);change ∀ i j,c0 w (al (d:=d) l off).1 i j∈E at known;rw [eq,bY frame upper det] at known
 exact (recov E (fun i j=>by simpa using known i (w j))).2 k low (stop▸high)
lemma jA {d:ℕ} (E:IntermediateField ℚ (a1 d)) (hE:∀ i:Fin d,parameter d i.val∈E):E=⊤:=by
 let P:=MvPolynomial (Fin d) ℚ
 have pol (p:P):algebraMap P (a1 d) p∈E:=by
   induction p using MvPolynomial.induction_on with
  |C c =>
     exact (IsScalarTower.algebraMap_apply ℚ P (a1 d) c)▸E.algebraMap_mem c
  |add a b ha hb=>simpa only [map_add] using E.add_mem ha hb
  |mul_X a i ha =>
     rw [map_mul]
     exact E.mul_mem ha (by simpa [parameter,i.isLt,P] using hE i)
 apply top_unique;intro x _;obtain ⟨a,b,eq⟩:=IsLocalization.exists_mk'_eq (nonZeroDivisors P) x;rw [← eq,IsFractionRing.mk'_eq_div];exact E.div_mem (pol _) (pol _)
lemma l6 (M:Sq k R) (s:Fin k) (col:∀ i,i≠s→ M i s=0) (tri:∀ i j,i≠s→ j≠s→ i< j→ M i j=0) (diag:∀ i,i≠s→ M i i=1):M.det=M s s:=by
 let key (i:Fin k):=if i=s then k else i.val
 have inj:Function.Injective key:=by
   intro i j h;have:=i.isLt;have:=j.isLt;unfold key at h
   split_ifs at h <;> omega
 let ord:=LinearOrder.lift' key inj
 have lower:@Matrix.IsLowerTriangular (Fin k) R _ ord.toLT M:=by
   intro i j h;change key i< key j at h
   by_cases hj:j=s
   · subst j
     exact col _ (fun e=>(e▸h).false)
   by_cases hi:i=s
   · subst i;simp [key,hj] at h;omega
   · exact tri i j hi hj (by simpa [key,hi,hj] using h)
 rw [@Matrix.det_of_isLowerTriangular _ _ _ _ _ ord M lower]
 exact Finset.prod_eq_single s (fun i _ ne=>diag i ne) (by simp)
lemma n8 {a b:Fin n} (L:Sq n R) (unit:∀ i,L i i=1) (lower:L.IsLowerTriangular) (h:k≤ n) (ha:a.val< k) (hb:k≤ b.val) (path:∀ l t:Fin n,a< l→ l< t→ t≤ b→ L l a*L t l=0):(L.submatrix (fun j=>Equiv.swap a b (Fin.castLE h j)) (Fin.castLE h)).det=L b a:=by
 let c:=Fin.castLE h;let s:Fin k:=⟨a.val,ha⟩
 let M:=L.submatrix (fun j=>Equiv.swap a b (c j)) c
 let q:=fun i:Fin k=>if i=s then (1:R) else - L (c i) a
 let v:=fun r=>∑ i,q i•M r i
 let N:=M.updateCol s v;have cs:c s=a:=rfl;have cb (i:Fin k):c i< b:=show i.val< b.val from i.isLt.trans_le hb
 have ca (i:Fin k) (ne:i≠s):c i≠a:=fun e=>ne ((Fin.castLE_injective h) (e.trans cs.symm))
 have same (r:Fin k) (ne:r≠s) (j):M r j=L (c r) (c j):=by
   simp [M,Equiv.swap_apply_of_ne_of_ne (ca r ne) (cb r).ne]
 have special (j:Fin k):M s j=L b (c j):=by simp [M,cs]
 have kill (i:Fin k) (ne:i≠s) (t:Fin n) (tb:t≤ b) (nt:c i≠t) :
     q i*L t (c i)=0:=by
   simp only [q,if_neg ne,neg_mul,neg_eq_zero];rcases lt_or_gt_of_ne (ca i ne) with low|high
   · rw [show L (c i) a=0 from lower low,zero_mul]
   rcases lt_or_gt_of_ne nt with lt|gt
   · exact path _ _ high lt tb
   · rw [show L t (c i)=0 from lower gt,mul_zero]
 have atS:v s=L b a:=by
   unfold v;rw [Finset.sum_eq_single s]
   · simp [q,special,cs]
   · intro i _ ne;exact (special i)▸kill i ne b le_rfl (cb i).ne
   · simp
 have outside (r:Fin k) (nr:r≠s):v r=0:=by
   unfold v;rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s),Finset.sum_eq_single r]
   · simp [q,nr,same r nr,cs,unit]
   · intro i hi ir;rw [same r nr];exact kill i (Finset.ne_of_mem_erase hi) (c r) (cb r).le ((Fin.castLE_injective h).ne ir)
   · simp [nr]
 have original:N.det=M.det:=by
   simpa [N,v,q] using Matrix.det_updateCol_sum M s q
 change M.det=_;rw [← original,l6 N s,show N s s=v s from Matrix.updateCol_self ..,atS]
 · intro i ne
   simpa [N] using outside i ne
 · intro i j hi hj hij;simp only [N,Matrix.updateCol_ne hj,same i hi];exact lower (show c i< c j from hij)
 · intro i ne;simp [N,ne,same i ne,unit]
lemma jn (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular) (a b:Fin n) (forbid:∀ j i:Fin n,j< i→(j,i)≠(a,b)→ L i j≠0→∃ (k:ℕ) (h:k≤ n),j.val< k∧k≤ i.val∧(L.submatrix (fun l=>Equiv.swap j i (Fin.castLE h l)) (Fin.castLE h)).det=0) (j i:Fin n) (ji:j< i) (ne:(j,i)≠(a,b)):L i j=0:=by
 by_contra hn
 obtain ⟨k,h,lo,hi,hz⟩:=forbid j i ji ne hn;apply hn;rw [← n8 L diag lower h lo hi _]
 · exact hz
 · intro l t jl lt ti
   by_cases special:(j,l)=(a,b)
   · have diff:(l,t)≠(a,b):=fun h=>jl.ne (congrArg Prod.fst (special.trans h.symm))
     rw [jn L diag lower a b forbid l t lt diff,mul_zero]
   · rw [jn L diag lower a b forbid j l jl special,zero_mul]
termination_by i.val - j.val
decreasing_by all_goals simp only [Fin.lt_def,Fin.le_def] at *; omega
lemma nR {z:Perm n} {a b:Fin n} (ab:a< b) (k r:ℕ) (off:¬(a.val< k∧k≤ b.val)):ag (z*Equiv.swap a b) k r=ag z k r:=by
 rcases lt_or_gt_of_ne (z.injective.ne ab.ne) with h|h
 · have eq:=bG z ab h k r
   rw [if_neg (fun ⟨p,q,_⟩=>off ⟨p,q⟩)] at eq
   omega
 · have eq:=bG (z*Equiv.swap a b) ab (by simpa using h) k r
   simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at eq
   rw [if_neg (fun ⟨p,q,_⟩=>off ⟨p,q⟩)] at eq
   omega
lemma qN {z:Perm n} {j i a b:Fin n} (ji:j< i) (ab:a< b) (eq:z*Equiv.swap j i=z*Equiv.swap a b):(j,i)=(a,b):=by obtain ⟨rfl,rfl⟩:=i0 ji ab eq;rfl
lemma ju {z w:Perm n} {a b:Fin n} (ab:a< b) (eq:w=z*Equiv.swap a b) (len:inversionLength w=inversionLength z+1) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular) (normal:∀ i j,j< i→ z i< z j→ L i j=0) (mem:L.submatrix z.symm id∈bN w) (j i:Fin n) (ji:j< i) (ne:(j,i)≠(a,b)):L i j=0:=by
 have zw:=(ai z w).mp (.single ⟨a,b,ab,eq,len⟩);apply jn L diag lower a b _ j i ji ne;intro l t lt diff nz
 have asc:=(lt_or_gt_of_ne (z.injective.ne lt.ne)).resolve_right (fun h=>nz (normal _ _ lt h))
 have no:¬ a3 (z*Equiv.swap l t) w:=by
   intro below;have:=(cN z lt).mpr asc;have:=below.length_le
   exact diff (qN lt ab ((below.eq_of_length_eq (by omega)).trans eq))
 rw [ai] at no;obtain ⟨k,hk⟩:=not_forall.mp no;obtain ⟨r,bad⟩:=not_forall.mp hk;let m:=min k n
 have bad':¬ ag w m r≤ ag (z*Equiv.swap l t) m r:=by
   simpa only [m,gY] using bad
 have hk:m≤ n:=min_le_right ..
 have inside:l.val< m∧m≤ t.val:=by
   by_contra off
   rw [nR lt m r off] at bad';exact bad' (zw _ _)
 refine ⟨m,hk,inside.1,inside.2,?_⟩
 by_contra nz'
 apply bad'
 have test:=mem m hk (fun s=>(z*Equiv.swap l t) (Fin.castLE hk s))
 rw [← bA (z*Equiv.swap l t) hk];apply test _ r
 simpa only [a8,Matrix.submatrix_submatrix,Function.comp_def,Equiv.Perm.mul_apply,
   Equiv.symm_apply_apply,id_eq] using nz'
lemma jw {v z:Perm n} {a b:Fin n} (ab:a< b) (eq:z=v*Equiv.swap a b) (len:inversionLength z=inversionLength v+1) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular) (normal:∀ i j,j< i→ z j< z i→ L i j=0) (mem:L.submatrix z.symm id∈b4 v) (j i:Fin n) (ji:j< i) (ne:(j,i)≠(a,b)):L i j=0:=by
 have vz:=(ai v z).mp (.single ⟨a,b,ab,eq,len⟩);apply jn L diag lower a b _ j i ji ne;intro l t lt diff nz
 have desc:=(lt_or_gt_of_ne (z.injective.ne lt.ne)).resolve_left (fun h=>nz (normal _ _ lt h))
 have no:¬ a3 v (z*Equiv.swap l t):=by
   intro below
   have hh:=(cN (z*Equiv.swap l t) lt).mpr (by simpa using desc)
   simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at hh;have:=below.length_le
   have back:v=z*Equiv.swap a b:=by simp [eq,mul_assoc]
   exact diff (qN lt ab ((below.eq_of_length_eq (by omega)).symm.trans back))
 rw [ai] at no;obtain ⟨k,hk⟩:=not_forall.mp no;obtain ⟨r,bad⟩:=not_forall.mp hk;let m:=min k n
 have bad':¬ ag (z*Equiv.swap l t) m r≤ ag v m r:=by
   simpa only [m,gY] using bad
 have hm:m≤ n:=min_le_right ..
 have inside:l.val< m∧m≤ t.val:=by
   by_contra off
   rw [nR lt m r off] at bad';exact bad' (vz _ _)
 refine ⟨m,hm,inside.1,inside.2,?_⟩
 by_contra nz'
 apply bad'
 have test:=mem m hm (fun s=>(z*Equiv.swap l t) (Fin.castLE hm s))
 rw [← bA (z*Equiv.swap l t) hm];apply test _ r
 simpa only [a8,Matrix.submatrix_submatrix,Function.comp_def,Equiv.Perm.mul_apply,
   Equiv.symm_apply_apply,id_eq] using nz'
lemma nG {z:Perm n} {a b:Fin n} {t:R} {h:k≤ n} {I:Fin k→ Fin n} (hn:a8 (bW z a b t) h I≠0):∃ σ:Equiv.Perm (Fin k),(∀ j,I (σ j)=z (Fin.castLE h j))∨(∀ j,I (σ j)=(z*Equiv.swap a b) (Fin.castLE h j)):=by
 classical
 have inj:Function.Injective I:=by
   intro i j he
   by_contra ne
   exact hn (Matrix.det_zero_of_row_eq ne (funext fun l=>by simp [he]))
 rw [a8,Matrix.det_apply] at hn;obtain ⟨σ,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn;let c:=Fin.castLE h
 have row (j):I (σ j)=z (c j)∨(c j=a∧I (σ j)=z b):=by
   by_contra! no
   have e:(bW z a b t).submatrix I c (σ j) j=0:=by
     change (if z (c j)=I (σ j) then (1:R) else 0)+_=0
     rw [if_neg no.1.symm,if_neg (fun ⟨ha,hb⟩=>no.2 ha hb.symm),zero_add]
   have zero:∏ l,(bW z a b t).submatrix I c (σ l) l=0:=Finset.prod_eq_zero (Finset.mem_univ j) e
   exact hs ((congrArg (fun x:R=>Equiv.Perm.sign σ•x) zero).trans (smul_zero _))
 refine ⟨σ,?_⟩
 by_cases all:∀ j,I (σ j)=z (c j)
 · exact Or.inl all
 · obtain ⟨s,ns⟩:=not_forall.mp all;obtain ⟨sa,sv⟩:=(row s).resolve_left ns
   right
   intro j
   by_cases sj:j=s
   · subst j; simpa [sa,show Fin.castLE h s=a from sa] using sv
   · have ja:c j≠a:=fun e=>sj ((Fin.castLE_injective h) (e.trans sa.symm))
     have old:=(row j).resolve_right (fun he=>ja he.1)
     have jb:c j≠b:=fun e=>sj (σ.injective (inj (old.trans ((congrArg z e).trans sv.symm))))
     exact (congrArg z (Equiv.swap_apply_of_ne_of_ne ja jb)).symm▸old
lemma rootLine_minor_counts {z:Perm n} {a b:Fin n} {t:R} {h:k≤ n} {I:Fin k→ Fin n} (hn:a8 (bW z a b t) h I≠0) (r:ℕ):cd I r=ag z k r∨cd I r=ag (z*Equiv.swap a b) k r:=by
 obtain ⟨σ,choices⟩:=nG hn
 have counts (p:Perm n) (eq:∀ j,I (σ j)=p (Fin.castLE h j)):cd I r=ag p k r:=by
   rw [← bA p h]
   exact (Fintype.sum_equiv σ _ _ fun j=>by rw [eq]).symm
 exact choices.imp (counts _) (counts _)
lemma fo {z w:Perm n} {a b:Fin n} (lo:a3 z w) (hi:a3 (z*Equiv.swap a b) w) (t:R):bW z a b t∈bN w:=by
 intro k h I hn r;rcases rootLine_minor_counts hn r with eq|eq
 · exact eq▸(ai ..).mp lo k r
 · exact eq▸(ai ..).mp hi k r
lemma fp {v z:Perm n} {a b:Fin n} (lo:a3 v z) (hi:a3 v (z*Equiv.swap a b)) (t:R):bW z a b t∈b4 v:=by
 intro k h I hn r;rcases rootLine_minor_counts hn r with eq|eq
 · exact eq▸(ai ..).mp lo k r
 · exact eq▸(ai ..).mp hi k r
def aN (w:Perm n) (j r:Fin n):Fin (j.val+1)→ Fin n :=
 fun l=>if l.val=j.val then r else w (Fin.castLE j.isLt l)
lemma kF {C:Sq n R} {w:Perm n} (frame:ct w C) (r j:Fin n):a8 C j.isLt (aN w j r)=C r j:=by
 let c:=Fin.castLE j.isLt;let M:=C.submatrix (aN w j r) c
 have lower:M.IsLowerTriangular:=by
   intro l m h;have lt:l.val< m.val:=h
   have ne:l.val≠j.val:=by have:=m.isLt; omega
   change C (if l.val=j.val then r else w (c l)) (c m)=0;rw [if_neg ne];exact frame.2.2 (c m) (c l) h
 change M.det=_;rw [Matrix.det_of_isLowerTriangular M lower,Finset.prod_eq_single (Fin.last j.val)]
 · simp [M,c,aN];rfl
 · intro l _ hl
   have ne:l.val≠j.val:=fun he=>hl (Fin.ext he)
   simp [M,c,aN,ne,frame.1]
 · simp
lemma jz {K:Type} [Field K] {A:Sq n K} {w:Perm n} (cell:gH w A) (r j:Fin n):c0 w A r (w j)=a8 A j.isLt (aN w j r) / a8 A j.isLt (fun l=>w (Fin.castLE j.isLt l)):=by
 have nz:=lU cell j.isLt;obtain ⟨C,B,frame,upper,det,rfl⟩:=cell
 have diag:∀ l,B l l≠0:=by
   rw [Matrix.det_of_isUpperTriangular upper] at det
   exact fun l=>(Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
 let c:=Fin.castLE j.isLt
 let M:=C.submatrix (fun l=>w (c l)) c
 have tri:M.IsLowerTriangular:=fun _ _ ht=>frame.2.2 _ _ ht
 have one:M.det=1:=by
   have dd (i):M i i=1:=frame.1 _;simp [Matrix.det_of_isLowerTriangular _ tri,dd]
 rw [bY frame upper det,Matrix.submatrix_apply,Equiv.symm_apply_apply,
   b5 _ _ upper,b5 _ _ upper,kF frame,
   show a8 C j.isLt (fun l=>w (Fin.castLE j.isLt l))=1 from one,one_mul]
 exact (mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr (fun l _=>diag _))).symm
def gx (front:Fin n→ Fin n→ Bool) (L:Sq n R) (i j:Fin n):R :=
 L i j - ∑ l:Fin n,if _h:j< l∧l< i then
   (if front i l then gx front L i l else 0) *
   (if front l j then 0 else gx front L l j) else 0
termination_by i.val - j.val
decreasing_by all_goals have h₁:=_h.1; have h₂:=_h.2; simp only [Fin.lt_def] at *; omega
def aR (front:Fin n→ Fin n→ Bool) (L:Sq n R) (first:Bool):Sq n R :=
 fun i j=>if i=j then 1 else if j< i∧front i j=first then gx front L i j else 0
lemma j8 (front:Fin n→ Fin n→ Bool) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular):aR front L true*aR front L false=L:=by
 let X:=aR front L true;let Y:=aR front L false;ext i j;change ∑ l,X i l*Y l j=L i j;rcases lt_trichotomy i j with ij|eq|ji
 · rw [show L i j=0 from lower ij];apply Finset.sum_eq_zero;intro l _;rcases lt_or_ge i l with h|h
   · simp [X,aR,h.ne,h.asymm]
   · have h':=lt_of_le_of_lt h ij;simp [Y,aR,h'.ne,h'.asymm]
 · subst j;rw [Finset.sum_eq_single i]
   · simp [X,Y,aR,diag]
   · intro l _ ne;rcases lt_or_gt_of_ne ne with h|h
     · simp [Y,aR,h.ne,h.asymm]
     · simp [X,aR,h.ne,h.asymm]
   · simp
 · let mid (l:Fin n):=if j< l∧l< i then
       (if front i l then gx front L i l else 0) *
       (if front l j then 0 else gx front L l j) else 0
   have entry (l:Fin n):X i l*Y l j=((if l=j then X i j else 0) +
       (if l=i then Y i j else 0))+mid l:=by
     by_cases lj:l=j
     · subst l; simp [mid,Y,aR,ji.ne]
     by_cases li:l=i
     · subst l; simp [mid,X,aR,ji.ne']
     rcases lt_or_gt_of_ne lj with hj|hj
     · simp [mid,Y,aR,hj.ne,hj.asymm,li]
     rcases lt_or_gt_of_ne li with hi|hi
     · cases hb:front l j <;> simp [X,Y,aR,mid,lj,li,hi.ne',hj,hi,hb]
     · simp [mid,X,aR,hi.ne,hi.asymm,lj,li]
   simp_rw [entry,Finset.sum_add_distrib];simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
   have coeff:X i j+Y i j=gx front L i j:=by
     cases hb:front i j <;> simp [X,Y,aR,ji.ne',ji,hb]
   rw [coeff,gx];change L i j - (∑ l,mid l)+_=_;exact sub_add_cancel _ _
lemma n4 (z:Perm n) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular):∃ G N:Sq n R,a9 G∧(∀ i,N i i=1)∧N.IsLowerTriangular∧(∀ i j,j< i→ z i< z j→ N i j=0)∧L.submatrix z.symm id=G*N.submatrix z.symm id:=by
 let f:=fun i j:Fin n=>decide (z i< z j)
 let X:=aR f L true;let N:=aR f L false
 refine ⟨X.submatrix z.symm z.symm,N,⟨fun i=>by simp [X,aR],?_⟩,
   fun i=>by simp [N,aR],?_,?_,?_⟩
 · intro i j h;simp [X,aR,f,h.ne',h.asymm]
 · intro i j h;change i< j at h;simp [N,aR,h.ne,h.asymm]
 · intro i j h hz;simp [N,aR,f,h.ne',hz]
 · rw [Matrix.submatrix_mul_equiv,show X*N=L from j8 f L diag lower]
lemma n5 (z:Perm n) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular):∃ G N:Sq n R,a9 G.transpose∧(∀ i,N i i=1)∧N.IsLowerTriangular∧(∀ i j,j< i→ z j< z i→ N i j=0)∧L.submatrix z.symm id=G*N.submatrix z.symm id:=by
 let f:=fun i j:Fin n=>decide (z j< z i)
 let X:=aR f L true;let N:=aR f L false
 refine ⟨X.submatrix z.symm z.symm,N,⟨fun i=>by simp [X,aR],?_⟩,
   fun i=>by simp [N,aR],?_,?_,?_⟩
 · intro i j h;simp [X,aR,f,h.ne,h.asymm]
 · intro i j h;change i< j at h;simp [N,aR,h.ne,h.asymm]
 · intro i j h hz;simp [N,aR,f,h.ne',hz]
 · rw [Matrix.submatrix_mul_equiv,show X*N=L from j8 f L diag lower]
lemma hW (z:Perm n) {a b:Fin n} (ab:a< b) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular) (zero:∀ j i,j< i→(j,i)≠(a,b)→ L i j=0):L.submatrix z.symm id=bW z a b (L b a):=by
 ext r j;obtain ⟨i,rfl⟩:=z.surjective r;simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,bW,Equiv.apply_eq_iff_eq];rcases lt_trichotomy j i with lt|eq|gt
 · by_cases edge:j=a∧b=i
   · obtain ⟨rfl,rfl⟩:=edge;simp [lt.ne]
   · have ne:(j,i)≠(a,b):=fun h=>edge ⟨congrArg Prod.fst h,(congrArg Prod.snd h).symm⟩
     simp [lt.ne,edge,zero j i lt ne]
 · subst i
   simp [diag,show ¬(j=a∧b=j) from fun ⟨u,v⟩=>ab.ne' (v.trans u)]
 · have ne:¬(j=a∧b=i):=by rintro ⟨rfl,rfl⟩; exact ab.asymm gt
   simp [gt.ne',ne,show L i j=0 from lower gt]
def bH (L:Sq n R) (a b:Fin n):Sq n R :=
 L*Matrix.transvection b a (-L b a)
lemma l7 (X:Sq n R) {a b:Fin n} (ab:a< b) (t:R) (zero:X b a=0) (one:X b b=1):(X*Matrix.transvection b a t) b a=t∧bH (X*Matrix.transvection b a t) a b=X:=by
 have eq:(X*Matrix.transvection b a t) b a=t:=by simp [zero,one]
 exact ⟨eq,by simp [bH,eq,Matrix.mul_assoc,Matrix.transvection_mul_transvection_same _ _ ab.ne']⟩
lemma fZ (L:Sq n R) {a b:Fin n} (ab:a< b):bH L a b*Matrix.transvection b a (L b a)=L:=by simp [bH,Matrix.mul_assoc,Matrix.transvection_mul_transvection_same _ _ ab.ne']
lemma f9 (z:Perm n) (a b:Fin n) (t:R):bW z a b t=(Matrix.transvection b a t).submatrix z.symm id:=by
 ext i j;obtain ⟨r,rfl⟩:=z.surjective i
 simp only [bW,Matrix.transvection,Matrix.submatrix_apply,Matrix.add_apply,Matrix.one_apply,
   Matrix.single_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,id_eq]
 split_ifs <;> grind
lemma l0 (A:Sq n R) (I:Fin k→ Fin n) (h:k≤ n) {a b:Fin n} (ab:a< b) (t:R):a8 (A*Matrix.transvection b a t) h I=a8 A h I+if a.val< k∧k≤ b.val then t*(A.submatrix I (fun l=>Equiv.swap a b (Fin.castLE h l))).det else 0:=by
 let c:=Fin.castLE h;let M:=A.submatrix I c
 by_cases ha:a.val< k
 · let s:Fin k:=⟨a.val,ha⟩;have cs:c s=a:=rfl
   let v:=fun i:Fin k=>A (I i) b
   have eq:(A*Matrix.transvection b a t).submatrix I c=M.updateCol s (fun i=>M i s+t*v i):=by
     ext i j
     by_cases js:j=s
     · subst j; simp [M,v,cs]
     · have ja:=(Fin.castLE_injective h).ne js;simp [M,js,show c j≠a from ja]
   unfold a8;change ((A*Matrix.transvection b a t).submatrix I c).det=_
   rw [eq,show (fun i=>M i s+t*v i)=(fun i=>M i s)+t•v from rfl,
     Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.updateCol_eq_self]
   by_cases hb:k≤ b.val
   · have rep:M.updateCol s v=A.submatrix I (fun l=>Equiv.swap a b (Fin.castLE h l)):=by
       ext i j
       by_cases js:j=s
       · subst j;simp [v,show Fin.castLE h s=a from cs]
       · have ja:c j≠a:=(Fin.castLE_injective h).ne js
         have jb:c j≠b:=fun he=>(Nat.not_lt_of_le hb) (he▸j.isLt:b.val< k)
         simp only [Matrix.updateCol_ne js,Matrix.submatrix_apply];exact congrArg (A (I i)) (Equiv.swap_apply_of_ne_of_ne ja jb).symm
     rw [if_pos ⟨ha,hb⟩,rep]
   · let u:Fin k:=⟨b.val,lt_of_not_ge hb⟩
     have ne:u≠s:=fun e=>ab.ne' (congrArg (fun x:Fin k=>c x) e)
     have zero:(M.updateCol s v).det=0:=Matrix.det_updateCol_eq_zero ne
     rw [if_neg (fun h=>hb h.2),zero,mul_zero]
 · have eq:(A*Matrix.transvection b a t).submatrix I c=M:=by
     ext i j
     have ja:c j≠a:=fun e=>ha (e▸j.isLt:a.val< k)
     simp [M,ja]
   exact (congrArg Matrix.det eq).trans (by rw [if_neg (fun p=>ha p.1),add_zero]; rfl)
end
end OMA.S_arxiv_2608_17378.SW
namespace OMA.S_arxiv_2608_17378.SW
open PT
noncomputable section
variable {n:ℕ}
lemma k9 (table:∀ (f:Fin n→ℤ) (hf:StrictMono f),f6 (dx (fun i=>(f i:ℚ)) (fun _ _ h=>Int.cast_lt.mpr (hf h))) (c2 a3 f hf)) (u v w:Perm n):doubleSupport u v w↔ a3 u w∧a3 v w∧aW u v w+inversionLength w=inversionLength u+inversionLength v:=by
 classical
 let M (f:Fin n→ℤ):=if hf:StrictMono f then c2 a3 f hf else 0;apply qx u v w _ M
 · intro f hf
   simpa [M,hf] using table f hf
 · intro f hf h
   simpa [M,hf] using (n3 a3 (fun _ _ h=>h.length_le) f hf u v w).mpr h
 · intro f hf h
   simpa [M,hf] using l8 a3 (fun _ _ h=>h.length_le) f hf u v w h
lemma i7 {A B C:Type} [CommRing A] [CommRing B] [CommRing C] [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C] (φ:A →ₐ[ℚ] B) (ψ:A →ₐ[ℚ] C) (h:RingHom.ker φ.toRingHom=RingHom.ker ψ.toRingHom):bk φ=bk ψ:=by
 let e:=(Ideal.quotientKerEquivRange φ).symm.trans
   ((Ideal.quotientEquivAlgOfEq ℚ h).trans (Ideal.quotientKerEquivRange ψ))
 exact congrArg Cardinal.toNat e.trdeg_eq
lemma qt {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (i j:Fin n):bk (bg φ.rangeRestrict i j)≤ bk φ+1:=by apply ot;apply (trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective).trans_lt;rw [MvPolynomial.trdeg_of_isDomain];simp
lemma nk {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (small:bk φ< Fintype.card (aj n)):∃ G∉eZ φ.rangeRestrict,a9 G:=by
 classical
 have ni:¬ Function.Injective φ:=by
   intro hi;have e:=AlgEquiv.ofInjective φ hi;have eq:=congrArg Cardinal.toNat e.trdeg_eq;rw [MvPolynomial.trdeg_of_isDomain] at eq
   exact small.ne (by simpa [bk] using eq.symm)
 obtain ⟨p,hp,hz⟩:∃ p≠0,φ p=0:=by
   by_contra! h
   apply ni;intro a b hab;apply sub_eq_zero.mp
   by_contra he
   exact h _ he (by simp [hab])
 obtain ⟨v,hv⟩:∃ v,MvPolynomial.eval v p≠0:=by
   by_contra! h
   exact hp (MvPolynomial.funext fun r=>by simpa using h r)
 refine ⟨a2 v,?_,?_⟩
 · rintro ⟨_,η,he⟩
   have e:η.comp φ.rangeRestrict=MvPolynomial.aeval v:=by
     ext i
     simpa [entries,a2,i.2] using he i
   apply hv;change MvPolynomial.aeval v p=0;rw [← e,AlgHom.comp_apply];have hzero:φ.rangeRestrict p=0:=Subtype.ext hz;rw [hzero,map_zero]
 · exact ⟨fun i=>by simp [a2],fun i j h=>by simp [a2,h.asymm,h.ne']⟩
lemma m9 {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (small:bk φ< Fintype.card (aj n)):∃ i j:Fin n,i.val+1=j.val∧bk (bg φ.rangeRestrict i j)=bk φ+1 :=
 lT φ.rangeRestrict φ.rangeRestrict_surjective (kd φ)
   (nk φ small)
section RowAction
open Matrix
variable {R:Type} [CommRing R] {k:ℕ}
lemma iV {A:Sq n R} {h:k≤ n} {I:Fin k→ Fin n} (hn:a8 A h I≠0):Function.Injective I:=by
 intro i j he
 by_contra hij
 exact hn (Matrix.det_zero_of_row_eq hij (funext fun _=>by simp [he]))
lemma jP (A:Sq n R) (h:k≤ n) (I:Fin k→ Fin n) (hi:Function.Injective I) (a b:Fin n) (c:R) (s:Fin k) (hs:I s=a):a8 (transvection a b c*A) h I=a8 A h I+c*a8 A h (Function.update I s b):=by
 let M:=A.submatrix I (Fin.castLE h)
 let v:=fun j:Fin k=>A b (Fin.castLE h j)
 have old:(transvection a b c*A).submatrix I (Fin.castLE h) =
     M.updateRow s (M s+c•v):=by
   ext i j
   by_cases e:i=s
   · subst i;simp [M,v,hs]
   · have ne:=fun hh:I i=a=>e (hi (hh.trans hs.symm))
     simpa only [M,Matrix.submatrix_apply,Matrix.updateRow_ne e] using Matrix.transvection_mul_apply_of_ne _ _ _ _ ne c A
 have rep:A.submatrix (Function.update I s b) (Fin.castLE h)=M.updateRow s v:=by
   ext i j
   by_cases e:i=s <;> simp [e,M,v]
 unfold a8;rw [old,rep,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]
lemma q6 {I:Fin k→ Fin n} {s:Fin k} {a b:Fin n} (hs:I s=a) (adj:b.val=a.val+1) {r:ℕ} (hr:r≠b.val):cd (Function.update I s b) r=cd I r:=by
 unfold cd;apply Finset.sum_congr rfl;intro j _
 by_cases e:j=s
 · subst j;simp only [Function.update_self,hs]
   split_ifs <;> omega
 · simp [e]
lemma nS (I:Fin k→ Fin n) (hi:Function.Injective I) (a:Fin n):cd I a.val≤ cd I (a.val+1)∧cd I (a.val+1)≤ cd I a.val+1:=by
 classical
 have eq:cd I (a.val+1)=cd I a.val+∑ j:Fin k,(if I j=a then (1:ℤ) else 0):=by
   unfold cd;rw [← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _;simp only [Fin.ext_iff]
   split_ifs <;> omega
 rw [eq]
 by_cases e:∃ s,I s=a
 · obtain ⟨s,rfl⟩:=e;simp [hi.eq_iff]
 · have ne (s):I s≠a:=fun he=>e ⟨s,he⟩
   simp [ne]
lemma mT (u:Perm n) (k:ℕ) (a:Fin n):ag u k (a.val+1)=ag u k a.val+(if (u.symm a).val< k then 1 else 0):=by
 unfold ag
 rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (u.symm a)),
   ← Finset.sum_erase_add _ _ (Finset.mem_univ (u.symm a))]
 simp only [Equiv.apply_symm_apply,Nat.lt_succ_self,and_true,lt_self_iff_false,and_false,if_false,add_zero]
 congr 1
 apply Finset.sum_congr rfl;intro j hj
 have ne:(u j).val≠a.val:=fun he=>Finset.ne_of_mem_erase hj ((Equiv.eq_symm_apply u).mpr (Fin.ext he))
 split_ifs <;> omega
lemma fl {A:Sq n R} {u:Perm n} {a b:Fin n} (adj:b.val=a.val+1) (asc:u.symm a< u.symm b) (hA:A∈b4 u) (c:R):transvection a b c*A∈b4 u:=by
 intro k hk I hn;have hi:=iV hn
 have off (r:ℕ) (hr:r≠b.val):cd I r≤ ag u k r:=by
   by_cases he:a8 A hk I=0
   · by_cases occurs:∃ s,I s=a
     · obtain ⟨s,hs⟩:=occurs;rw [jP _ _ _ hi _ _ _ _ hs,he,zero_add] at hn;rw [← q6 hs adj hr];exact hA _ hk _ (right_ne_zero_of_mul hn) r
     · have ne (i):I i≠a:=fun h=>occurs ⟨i,h⟩
       have eq:(transvection a b c*A).submatrix I (Fin.castLE hk)=A.submatrix I (Fin.castLE hk):=by
         ext i j;simp [ne]
       exact (hn ((congrArg Matrix.det eq).trans he)).elim
   · exact hA _ hk I he r
 intro r
 by_cases e:r=b.val
 · subst r
   have low:=off a.val (by omega)
   have high:=off (b.val+1) (by omega)
   rw [mT] at high;rw [adj,mT] at high ⊢;have ha:=nS I hi a;have hb:=(nS I hi b).1;rw [adj] at hb;change (u.symm a).val<(u.symm b).val at asc
   split_ifs at * <;> omega
 · exact off r e
lemma kV {A:Sq n R} {u:Perm n} (i:Fin (n-1)) (desc:inversionLength (a6 i*u)+1=inversionLength u) (ha:A∈b4 u) (c:R):transvection (adjacentPositions i).1 (adjacentPositions i).2 c*A∈b4 (a6 i*u):=by
 have cov:d1 (a6 i*u) u:=⟨i,by simp,desc.symm⟩
 apply fl rfl _ (k2 (.single cov.toBruhatCover) ha);rcases left_adjSwap_cases i (a6 i*u) with up|down
 · exact up.1
 · have h:=down.2;rw [aX] at h;omega
lemma dI {A:Sq n R} {w:Perm n} {a b:Fin n} (hab:a< b) (hA:A∈bN w) (c:R):transvection a b c*A∈bN w:=by
 intro k hk I hn r
 by_cases he:a8 A hk I=0
 · by_cases occurs:∃ s,I s=a
   · obtain ⟨s,hs⟩:=occurs;rw [jP _ _ _ (iV hn) _ _ _ _ hs,he,zero_add] at hn;apply (hA _ hk _ (right_ne_zero_of_mul hn) r).trans;apply Finset.sum_le_sum;intro i _
     by_cases eq:i=s
     · subst i;simp only [Function.update_self,hs];change a.val< b.val at hab
       split_ifs <;> omega
     · simp [eq]
   · have ne (i):I i≠a:=fun h=>occurs ⟨i,h⟩
     have eq:(transvection a b c*A).submatrix I (Fin.castLE hk)=A.submatrix I (Fin.castLE hk):=by
       ext i j;simp [ne]
     exact (hn ((congrArg Matrix.det eq).trans he)).elim
 · exact hA _ hk I he r
lemma jr {A:Sq n R} {u w:Perm n} (i:Fin (n-1)) (asc:inversionLength (a6 i*u)=inversionLength u+1) (ha:A∈c3 u w) (c:R):transvection (adjacentPositions i).1 (adjacentPositions i).2 c*A∈c3 u w:=by
 refine ⟨dI (Nat.lt_succ_self i.val) ha.1 c,
   fl rfl ?_ ha.2 c⟩
 rcases left_adjSwap_cases i u with h|h
 · exact h.1
 · omega
lemma iY {A:Sq n R} {u w:Perm n} (i:Fin (n-1)) (desc:inversionLength (a6 i*u)+1=inversionLength u) (ha:A∈c3 u w) (c:R):transvection (adjacentPositions i).1 (adjacentPositions i).2 c*A∈c3 (a6 i*u) w :=
 ⟨dI (Nat.lt_succ_self i.val) ha.1 c,kV i desc ha.2 c⟩
lemma j1 {A:Sq n R} {v:Perm n} {a b:Fin n} (hab:b< a) (hA:A∈b4 v) (c:R):transvection a b c*A∈b4 v:=by
 intro k hk I hn r
 by_cases he:a8 A hk I=0
 · by_cases occurs:∃ s,I s=a
   · obtain ⟨s,hs⟩:=occurs;rw [jP _ _ _ (iV hn) _ _ _ _ hs,he,zero_add] at hn;apply le_trans _ (hA _ hk _ (right_ne_zero_of_mul hn) r);apply Finset.sum_le_sum;intro i _
     by_cases eq:i=s
     · subst i;simp only [Function.update_self,hs];change b.val< a.val at hab
       split_ifs <;> omega
     · simp [eq]
   · have ne (i):I i≠a:=fun h=>occurs ⟨i,h⟩
     have eq:(transvection a b c*A).submatrix I (Fin.castLE hk)=A.submatrix I (Fin.castLE hk):=by
       ext i j;simp [ne]
     exact (hn ((congrArg Matrix.det eq).trans he)).elim
 · exact hA _ hk I he r
lemma gD {G A:Sq n R} {w:Perm n} (hG:a9 G):G*A∈bN w↔ A∈bN w:=by
 have act {X:Sq n R} (gen:X∈bK n R):∀ B∈bN w,X*B∈bN w:=by
   induction gen using Submonoid.closure_induction with
  |one=>simp
  |mem x hx =>
     obtain ⟨i,j,c,adj,rfl⟩:=hx
     exact fun _ h=>dI (show i.val< j.val by omega) h _
  |mul x y _ _ hx hy=>intro B h; rw [Matrix.mul_assoc]; exact hx _ (hy _ h)
 have gen:=bF _ hG;obtain ⟨H,hH,eq⟩:=eD gen
 refine ⟨fun h=>?_,act gen _⟩
 simpa only [← Matrix.mul_assoc,mul_eq_one_comm.mp eq,Matrix.one_mul] using act hH _ h
lemma gE {G A:Sq n R} {v:Perm n} (hG:a9 G.transpose):G*A∈b4 v↔ A∈b4 v:=by
 have act {X:Sq n R} (gen:X∈bK n R):∀ B∈b4 v,X.transpose*B∈b4 v:=by
   induction gen using Submonoid.closure_induction with
  |one=>simp
  |mem x hx =>
     obtain ⟨i,j,c,adj,rfl⟩:=hx;intro B h
     rw [show (Matrix.transvection i j c).transpose=Matrix.transvection j i c by simp [Matrix.transvection]]
     exact j1 (show i.val< j.val by omega) h _
  |mul x y _ _ hx hy=>intro B h; rw [Matrix.transpose_mul,Matrix.mul_assoc]; exact hy _ (hx _ h)
 have gen:=bF _ hG;obtain ⟨H,hH,eq⟩:=eD gen;have prod:=congrArg Matrix.transpose eq;simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at prod
 exact ⟨fun h=>by simpa only [← Matrix.mul_assoc,prod,Matrix.one_mul] using act hH _ h,
   fun h=>by simpa only [Matrix.transpose_transpose] using act gen _ h⟩
end RowAction
lemma iU {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (i j:Fin n):RingHom.ker (bg φ.rangeRestrict i j).toRingHom=RingHom.ker (bg φ i j).toRingHom:=by
 let ψ:=Polynomial.mapAlgHom φ.range.val
 have eq:ψ.comp (bg φ.rangeRestrict i j)=bg φ i j:=by
   ext p
   by_cases h:p.1.2=j
   · simp only [AlgHom.comp_apply,bg,MvPolynomial.aeval_X,entries,ko,h,
       Matrix.mul_transvection_apply_same,Matrix.map_apply,ψ,Polynomial.coe_mapAlgHom,
       Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
     congr 2 <;> unfold a2 <;> split <;> simp
   · simp [ψ,bg,entries,ko,h,a2,p.2]
 have inj:Function.Injective ψ:=Polynomial.map_injective _ Subtype.val_injective;ext p;change _=0↔ bg φ i j p=0;rw [← eq,AlgHom.comp_apply,← map_zero ψ,inj.eq_iff];rfl
def eI (i:Fin (n-1)) (u:Perm n) :=
 if inversionLength (a6 i*u)< inversionLength u then a6 i*u else u
def h8 (u v w:Perm n):Prop :=
 ∀ i:Fin (n-1),RingHom.ker (bg (aq u v w) (adjacentPositions i).1
     (adjacentPositions i).2).toRingHom=RingHom.ker (aq (eI i u) v w).toRingHom
lemma mf {u v w b:Perm n} (hs:h8 u v w) (hc:d1 b u):aW u v w≤ aW b v w+1:=by
 obtain ⟨i,he,hl⟩:=hc
 have eq:a6 i*u=b:=by rw [he,aX]
 have idx:eI i u=b:=by simp [eI,eq,hl]
 let φ:=aq u v w;have dim:=i7 _ _ ((iU φ _ _).trans (hs i))
 let dimOf:=fun x:Perm n=>bk (aq x v w)
 change _=dimOf (eI i u) at dim;rw [idx] at dim;have bound:=qt φ (adjacentPositions i).1 (adjacentPositions i).2;rw [dim] at bound;unfold aW;change bk (aq b v w)≤ bk (aq u v w)+1 at bound;omega
lemma gO {u v w:Perm n} (hs:h8 u v w) (pos:0< aW u v w):∃ b,d1 b u∧aW b v w+1=aW u v w:=by
 let φ:=aq u v w;have sm:bk φ< Fintype.card (aj n):=Nat.sub_pos_iff_lt.mp pos;obtain ⟨a,b,hab,grow⟩:=m9 φ sm
 let i:Fin (n-1):=⟨a.val,by have:=b.isLt; omega⟩
 have ha:(adjacentPositions i).1=a:=Fin.ext rfl;have hb:(adjacentPositions i).2=b:=Fin.ext hab;have eq:=i7 _ _ ((iU φ _ _).trans (hs i));rw [ha,hb,grow] at eq
 let dimOf:=fun x:Perm n=>bk (aq x v w)
 change dimOf u+1=dimOf (eI i u) at eq
 have hd:inversionLength (a6 i*u)< inversionLength u:=by
   by_contra hn
   rw [show eI i u=u from if_neg hn] at eq;omega
 rw [show eI i u=_ from if_pos hd] at eq;have len:=left_adjSwap_cases i u
 refine ⟨_,⟨i,(aX i u).symm,by omega⟩,?_⟩
 unfold aW;have bound:=lB (aq (a6 i*u) v w);change bk (aq u v w)+1=bk (aq (a6 i*u) v w) at eq;omega
lemma kf {d:ℕ} (φ:MvPolynomial (aj n) ℚ →ₐ[ℚ] a1 d) (i j:Fin n) (p:MvPolynomial (aj n) ℚ):p∈RingHom.ker (bg φ i j).toRingHom↔∀ G∈eZ φ.rangeRestrict,∀ c:ℚ,MvPolynomial.eval (entries (G*Matrix.transvection i j c)) p=0:=by
 rw [← iU];let q:=bg φ.rangeRestrict i j p;have spec (G:Sq n ℚ) (hg:a9 G) (η:φ.range →ₐ[ℚ] ℚ)
     (he:∀ l,η (φ.rangeRestrict (MvPolynomial.X l))=entries G l) (c:ℚ) :
     Polynomial.aevalTower η c q=MvPolynomial.eval (entries (G*Matrix.transvection i j c)) p:=by
   have eq:=ic φ.rangeRestrict η c i j;simp_rw [he] at eq;rw [aG G hg] at eq
   exact DFunLike.congr_fun eq p
 change q=0↔ _;constructor
 · intro h G hG c;obtain ⟨hg,η,he⟩:=hG;rw [← spec G hg η he c,h,map_zero]
 · intro vanish;ext m
   by_contra hn
   obtain ⟨z,hz⟩:=φ.rangeRestrict_surjective (q.coeff m)
   have ne:φ z≠0:=by
     intro h;have ez:φ.rangeRestrict z=0:=Subtype.ext h
     exact hn (by rw [← hz,ez,Polynomial.coeff_zero])
   obtain ⟨η,nonzero⟩:=fK φ z ne;let x (l:aj n):=η (φ.rangeRestrict (MvPolynomial.X l));let G:=a2 x
   have hg:a9 G:=⟨fun l=>by simp [G,a2],fun a b h=>by simp [G,a2,h.asymm,h.ne']⟩
   have he (l):η (φ.rangeRestrict (MvPolynomial.X l))=entries G l:=by simp [G,entries,a2,l.2,x]
   have zero:q.map η.toRingHom=0:=by
     apply Polynomial.funext;intro c;rw [Polynomial.eval_zero,Polynomial.eval_map];exact (spec G hg η he c).trans (vanish G ⟨hg,η,he⟩ c)
   have co:=congrArg (fun r:Polynomial ℚ=>r.coeff m) zero
   apply nonzero;rw [hz]
   simpa using co
def cz (u v w:Perm n):Set (Sq n ℚ) :=
 {G|a9 G∧∃ Y:Sq n ℚ,Y.det≠0∧Y∈c3 u w∧G*Y∈c3 v w}
def eS (u v w:Perm n):Prop :=
 ∀ p:MvPolynomial (aj n) ℚ,p∈RingHom.ker (aq u v w).toRingHom ↔
   ∀ G∈cz u v w,MvPolynomial.eval (entries G) p=0
def g2 (i j:Fin n) (c:ℚ):MvPolynomial (aj n) ℚ →ₐ[ℚ] MvPolynomial (aj n) ℚ :=
 MvPolynomial.aeval (entries ((a2 MvPolynomial.X)*Matrix.transvection i j (MvPolynomial.C c)))
lemma gW (i j:Fin n) (c:ℚ) (G:Sq n ℚ) (hG:a9 G) (p:MvPolynomial (aj n) ℚ):MvPolynomial.eval (entries G) (g2 i j c p)=MvPolynomial.eval (entries (G*Matrix.transvection i j c)) p:=by
 let e:=MvPolynomial.aeval (R:=ℚ) (entries G)
 have matrix:(a2 (MvPolynomial.X (R:=ℚ) (σ:=aj n))).map e=G:=by
   rw [← aG G hG];ext a b
   by_cases h:a< b
   · simp [a2,h,e,entries]
   · simp [a2,h,apply_ite]
 have eq:e.comp (g2 i j c)=MvPolynomial.aeval (entries (G*Matrix.transvection i j c)):=by
   ext z;simp only [AlgHom.comp_apply,g2,MvPolynomial.aeval_X,entries];change e.toRingHom.mapMatrix _ _ _=_;rw [map_mul];rw [show e.toRingHom.mapMatrix (a2 MvPolynomial.X)=G from matrix]
   have et:e.toRingHom.mapMatrix (Matrix.transvection i j (MvPolynomial.C c))=Matrix.transvection i j c:=by
     ext a b;change e (Matrix.transvection i j _ a b)=_;simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply]
     split_ifs <;> simp [e]
   rw [et]
 exact DFunLike.congr_fun eq p
lemma fO {u v w:Perm n} (dense:eS u v w) (i j:Fin n) (p:MvPolynomial (aj n) ℚ):p∈RingHom.ker (bg (aq u v w) i j).toRingHom↔∀ G∈cz u v w,∀ c:ℚ,MvPolynomial.eval (entries (G*Matrix.transvection i j c)) p=0:=by
 rw [kf];constructor
 · intro hm G hG c;rw [← gW i j c G hG.1 p];apply (dense _).mp _ G hG;apply (fY _ _).mpr;intro U hU;rw [gW i j c U hU.1];exact hm U hU c
 · intro hm U hU c;rw [← gW i j c U hU.1 p];apply (fY _ _).mp _ U hU;apply (dense _).mpr;intro G hG;rw [gW i j c G hG.1];exact hm G hG c
lemma iI {u b v w:Perm n} (i:Fin (n-1)) (move:∀ Y∈c3 (R:=ℚ) u w,∀ c:ℚ,
     Matrix.transvection (adjacentPositions i).1 (adjacentPositions i).2 c*Y∈c3 b w)
   {G:Sq n ℚ} (hG:G∈cz u v w) (c:ℚ) :
   G*Matrix.transvection (adjacentPositions i).1 (adjacentPositions i).2 c∈cz b v w:=by
 let a:=(adjacentPositions i).1;let j:=(adjacentPositions i).2;have lt:a< j:=Nat.lt_succ_self i.val;obtain ⟨hg,Y,det,hy,hx⟩:=hG
 refine ⟨hg.transvection lt c,Matrix.transvection a j (-c)*Y,?_,move _ hy _,?_⟩
 · simpa [Matrix.det_mul,lt.ne] using det
 · simpa [a,j,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.transvection a j c),
     Matrix.transvection_mul_transvection_same _ _ lt.ne] using hx
lemma pa {u v w:Perm n} (dense:eS u v w) (i:Fin (n-1)) (asc:inversionLength (a6 i*u)=inversionLength u+1):RingHom.ker (bg (aq u v w) (adjacentPositions i).1 (adjacentPositions i).2).toRingHom=RingHom.ker (aq u v w).toRingHom:=by
 ext p;rw [fO dense,dense];constructor
 · exact fun h G hG=>by simpa using h G hG 0
 · intro h G hG c
   exact h _ (iI i (fun _ hy s=>jr i asc hy s) hG c)
def fq (u v w:Perm n) (i:Fin (n-1)):Prop :=
 ∀ p:MvPolynomial (aj n) ℚ,
   (∀ G∈cz (a6 i*u) v w,(∃ c:ℚ,
     G*Matrix.transvection (adjacentPositions i).1 (adjacentPositions i).2 c∈cz u v w) →
     MvPolynomial.eval (entries G) p=0) →
   ∀ G∈cz (a6 i*u) v w,MvPolynomial.eval (entries G) p=0
lemma oK {u v w:Perm n} (i:Fin (n-1)) (desc:inversionLength (a6 i*u)+1=inversionLength u) (old:eS u v w) (new:eS (a6 i*u) v w) (liftable:fq u v w i):RingHom.ker (bg (aq u v w) (adjacentPositions i).1 (adjacentPositions i).2).toRingHom=RingHom.ker (aq (a6 i*u) v w).toRingHom:=by
 ext p;rw [fO old,new];constructor
 · intro h;apply liftable
   rintro G _ ⟨c,hc⟩
   have ne:(adjacentPositions i).1≠(adjacentPositions i).2:=(Nat.lt_succ_self i.val).ne∘congrArg Fin.val
   simpa [Matrix.mul_assoc,Matrix.transvection_mul_transvection_same _ _ ne] using h _ hc (-c)
 · intro h G hG c
   exact h _ (iI i (fun _ hy s=>iY i desc hy s) hG c)
structure gS (n:ℕ):Prop where
 incidence:∀ (u v w:Perm n),a3 u w→ a3 v w→ eS u v w
 descent:∀ (u v w:Perm n) (i:Fin (n-1)),a3 u w→ a3 v w →
   inversionLength (a6 i*u)+1=inversionLength u→ fq u v w i
lemma fm (density:gS n) {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):h8 u v w:=by
 intro i
 let kerOf:=fun x:Perm n=>RingHom.ker (aq x v w).toRingHom
 change _=kerOf (eI i u);rcases left_adjSwap_cases i u with up|down
 · rw [show eI i u=u from if_neg (by omega)]
   exact pa (density.incidence _ _ _ hu hv) i up.2
 · have hc:d1 (a6 i*u) u:=⟨i,by simp,down.2.symm⟩
   rw [show eI i u=a6 i*u from if_pos (by omega)]
   exact oK i down.2 (density.incidence _ _ _ hu hv)
     (density.incidence _ _ _ (a3.trans (.single hc.toBruhatCover) hu) hv)
     (density.descent _ _ _ i hu hv down.2)
lemma rL (density:gS n) {b u v w:Perm n} (hc:d1 b u) (hu:a3 u w) (hv:a3 v w):aW u v w≤ aW b v w+1 :=
 mf (fm density hu hv) hc
lemma mc (density:gS n) {u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (pos:0< aW u v w):∃ b,d1 b u∧aW b v w+1=aW u v w :=
 gO (fm density hu hv) pos
lemma fJ {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):let d:=af u v w
   let V:=al (d:=d) (ap v (ar w)) 0
   a9 (c0 w V.1)∧a9 (c0 w (al (d:=d) (ap u (ar w)) V.2).1):=by
 let d:=af u v w;let s:=(al (d:=d) (ap v (ar w)) 0).2;have count:=cw hu hv;change (al (d:=d) (ap u (ar w)) s).2+_=d at count;rw [aM hu] at count;have e:s=0+(inversionLength w - inversionLength v):=aM hv 0
 exact ⟨dA hv d 0 (by omega),dA hu d s (by omega)⟩
lemma M_geom_swap (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n):c2 a3 f hf u v w=c2 a3 f hf v u w :=
 TS.M_geom_swap f hf u v w (fun hu hv=>(fJ hu hv).1) (fun hu hv=>(fJ hu hv).2)
def pA (n:ℕ):Prop :=
 ∀ (f:Fin n→ℤ) (hf:StrictMono f) (u v w:Perm n),a3 u w→ a3 v w→ v≠w →
   let t:=fun i=>(f i:ℚ)
   (MvPolynomial.eval t (c6 w) - MvPolynomial.eval t (c6 v))*c2 a3 f hf u v w =
     (∑ z∈dO v,ba v z*c2 a3 f hf u z w) -
       ∑ z∈ef w,ba z w*c2 a3 f hf u v z
def dv {K:Type} [Field K] (E:Subfield K) (A:Sq n K):=∀ i j,A i j∈E
lemma pV {K:Type} [Field K] {E:Subfield K} {A B:Sq n K} (ha:dv E A) (hb:dv E B):dv E (A*B):=by
 intro i j;rw [Matrix.mul_apply]
 exact E.sum_mem fun l _=>E.mul_mem (ha i l) (hb l j)
lemma rk {K:Type} [Field K] {E:Subfield K} {A:Sq n K} (ha:dv E A) (unit:a9 A):dv E A⁻¹:=by
 let B:Sq n E:=fun i j=>⟨A i j,ha i j⟩
 have ub:a9 B:=⟨fun i=>Subtype.ext (unit.1 i),fun i j h=>Subtype.ext (unit.2 i j h)⟩
 have eq:=TS.eA E.subtype B ub;change _=A⁻¹ at eq
 exact fun i j=>(congrArg (fun M:Sq n K=>M i j) eq)▸(B⁻¹ i j).property
lemma pZ {K:Type} [Field K] {E:Subfield K} {A:Sq n K} (ha:dv E A) {k:ℕ} (h:k≤ n) (I:Fin k→ Fin n):a8 A h I∈E:=by
 let M:Sq k E:=fun i j=>⟨A (I i) (Fin.castLE h j),ha _ _⟩
 change (E.subtype.mapMatrix M).det∈E;rw [← E.subtype.map_det M];exact M.det.property
lemma sk {K:Type} [Field K] {E:Subfield K} {A:Sq n K} {w:Perm n} (cell:gH w A) (ha:dv E A):dv E (c0 w A):=by intro i j;obtain ⟨l,rfl⟩:=w.surjective j;rw [jz cell];exact E.div_mem (pZ ha _ _) (pZ ha _ _)
lemma pD {K:Type} [Field K] {w:Perm n} {A:Sq n K} (ha:gH w A):ct w ((c0 w A).submatrix id w):=by
 obtain ⟨C,B,hc,hB,det,rfl⟩:=ha;rw [bY hc hB det]
 have e:(C.submatrix id w.symm).submatrix id w=C:=by ext; simp
 rw [e];exact hc
lemma oe (d:ℕ) (w:Perm n) (k:ℕ):a9 ((aF d w k).submatrix w w):=by
 refine ⟨fun i=>(cm d w k).1 _,?_⟩
 intro i j h;change aF d w k (w i) (w j)=0;rw [SD.bL];simp [SD.bO,w.injective.ne h.ne',h.asymm]
lemma kh {K:Type} [Field K] {w:Perm n} {E:Subfield K} {V U H:Sq n K} (uv:a9 V) (uu:a9 U) (uh:a9 H) (wh:a9 (H.submatrix w w)) (cu:ct w (U.submatrix id w)) (knownV:dv E V) (knownG:dv E (V*H*U⁻¹)):dv E U∧dv E H:=by
 let G:=V*H*U⁻¹;let D:=H.submatrix w w;let Y:=(G⁻¹*V).submatrix id w;have hu:=TS.b8 uu;have hg:=TS.b8 ((uv.mul uh).mul hu.1)
 have eq:G*U=V*H:=by simp [G,Matrix.mul_assoc,hu.2.2]
 have back:G⁻¹*V*H=U:=by
   rw [Matrix.mul_assoc,← eq,← Matrix.mul_assoc,hg.2.2,Matrix.one_mul]
 have sd:Y*D=U.submatrix id w:=by
   change (G⁻¹*V).submatrix id w*H.submatrix w w=_;rw [Matrix.submatrix_mul_equiv,back]
 have hD:=TS.b8 wh
 have Yeq:Y=U.submatrix id w*D⁻¹:=by
   rw [← sd,Matrix.mul_assoc,show D*D⁻¹=1 from hD.2.1,Matrix.mul_one]
 have upper:D⁻¹.IsUpperTriangular:=fun _ _ ht=>hD.1.2 _ _ ht
 have det:D⁻¹.det≠0:=by
   rw [Matrix.det_of_isUpperTriangular upper];have diag (i):D⁻¹ i i=1:=hD.1.1 i;simp [diag]
 have Ycell:gH w Y:=⟨_,_,cu,upper,det,Yeq⟩
 have Yover:dv E Y:=fun r j=>pV (rk knownG ((uv.mul uh).mul uu.inv)) knownV r (w j)
 have Uover:=sk Ycell Yover;rw [Yeq,bY cu upper det] at Uover
 have Du:dv E U:=fun r j=>by simpa using Uover r j
 refine ⟨Du,?_⟩
 have hV:=TS.b8 uv
 have he:V⁻¹*(G*U)=H:=by rw [eq,← Matrix.mul_assoc,hV.2.2,Matrix.one_mul]
 exact he▸pV (rk knownV uv) (pV knownG Du)
def aH (u v w:Perm n):Sq n (a1 (af u v w)) :=
 c0 w (al (ap v (ar w)) 0).1
lemma cZ {u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (E:IntermediateField ℚ (a1 (af u v w))) (target:∀ i j,aH u v w i j∈E) (group:∀ i j,aE u v w i j∈E):E=⊤:=by
 let d:=af u v w;let A:=al (d:=d) (ap v (ar w)) 0;let B:=al (d:=d) (ap u (ar w)) A.2;let V:=c0 w A.1;let U:=c0 w B.1;let H:=aF d w B.2;obtain ⟨uv,uu⟩:=fJ hu hv;have count:B.2+ck w=d:=cw hu hv;have e1:A.2=0+(inversionLength w - inversionLength v):=aM hv 0;have e2:B.2=A.2+(inversionLength w - inversionLength u):=aM hu A.2
 have b2:A.2+(inversionLength w - inversionLength u)≤ d:=by omega
 have b1:0+(inversionLength w - inversionLength v)≤ d:=by omega
 have cu:=pD (bV hu d A.2 b2);obtain ⟨source,stab⟩:=kh (E:=E.toSubfield) uv uu
   (cm d w B.2) (oe d w B.2) cu target group
 apply jA;intro i
 by_cases first:i.val< A.2
 · exact eN hv d 0 b1 E.toSubfield target (Nat.zero_le _) (e1▸first)
 by_cases second:i.val< B.2
 · exact eN hu d A.2 b2 E.toSubfield source (Nat.le_of_not_gt first) (e2▸second)
 let pairs:=SD.aO w;have size:pairs.length=ck w:=rfl;let idx:=i.val - B.2
 have hi:idx< pairs.length:=by dsimp [idx]; have:=i.isLt; change i.val< d at this; omega
 let a:=pairs[idx]'hi;have amem:a∈SD.aO w:=List.getElem_mem hi;have got:=stab a.1 a.2;change aF d w B.2 a.1 a.2∈E at got;have lt:=((SD.bO w a).mp amem).1;have ix:pairs.idxOf a=idx:=(SD.e7 w).idxOf_getElem idx hi;rw [SD.bL,if_pos amem,Matrix.one_apply_ne lt.ne,zero_add] at got
 have sum:B.2+idx=i.val:=by dsimp [idx]; omega
 simpa only [show (SD.aO w).idxOf (a.1,a.2)=idx from ix,sum] using got
abbrev aB (n:ℕ):=(j:Fin n)→ Fin (j.val+1)→ Fin n
def ah (w:Perm n):aB n:=fun j l=>w (Fin.castLE j.isLt l)
def aw (u v w:Perm n) (I:aB n):a1 (af u v w) :=
 ∏ j:Fin n,a8 ((aH u v w).submatrix id w) j.isLt (I j)
lemma lD {K:Type} [Field K] {w:Perm n} {C:Sq n K} (frame:ct w C) (k:ℕ) (h:k≤ n):a8 C h (fun i=>w (Fin.castLE h i))=1:=by
 let c:=Fin.castLE h
 let M:=C.submatrix (fun j=>w (c j)) c
 have tri:M.IsLowerTriangular:=fun _ _ ht=>frame.2.2 _ _ ht
 have diag (i):M i i=1:=frame.1 _;change M.det=_;simp [Matrix.det_of_isLowerTriangular _ tri,diag]
lemma fc {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):ct w ((aH u v w).submatrix id w):=by
 have hb:0+(inversionLength w - inversionLength v)≤ af u v w:=by
   have hc:=cw hu hv;dsimp only at hc;rw [aM hu,aM hv] at hc;omega
 exact pD (bV hv _ _ hb)
lemma dr {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):aw u v w (ah w)=1:=by unfold aw ah;simp [lD (fc hu hv)]
lemma gi {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):IntermediateField.adjoin ℚ (((aq u v w).range:Set (a1 (af u v w))) ∪ Set.range (fun I=>aw u v w I / aw u v w (ah w)))=⊤:=by
 let E:=IntermediateField.adjoin ℚ (((aq u v w).range:Set (a1 (af u v w))) ∪
   Set.range (fun I=>aw u v w I / aw u v w (ah w)))
 apply cZ hu hv
 · intro r j;obtain ⟨l,rfl⟩:=w.surjective j;let I:aB n:=Function.update (ah w) l (aN w l r)
   have factor (k:Fin n) (hk:k≠l):a8 ((aH u v w).submatrix id w) k.isLt (I k)=1:=by
     rw [show I k=ah w k from Function.update_of_ne hk ..];exact lD (fc hu hv) _ k.isLt
   have eq:aw u v w I=aH u v w r (w l):=by
     rw [aw,Finset.prod_eq_single l (fun k _ hk=>factor k hk) (by simp)]
     simp only [I,Function.update_self];exact kF (fc hu hv) r l
   apply IntermediateField.subset_adjoin
   exact Or.inr ⟨I,by simp only [dr hu hv,div_one,eq]⟩
 · intro r j;rcases lt_trichotomy r j with h|h|h
   · apply IntermediateField.subset_adjoin
     exact Or.inl ⟨MvPolynomial.X ⟨(r,j),h⟩,by simp [aq]⟩
   · subst j;rw [(c7 hu hv).1];exact E.one_mem
   · rw [(c7 hu hv).2 _ _ h];exact E.zero_mem
lemma jg {R:Type} [CommRing R] (z:Perm n) {a b:Fin n} (ab:a< b) (L:Sq n R):L.submatrix z.symm id=(bH L a b).submatrix z.symm z.symm*bW z a b (L b a):=by rw [f9,Matrix.submatrix_mul_equiv,fZ L ab]
lemma iJ {R:Type} [CommRing R] (z:Perm n) {a b:Fin n} (ab:a< b) {G L:Sq n R} (t:R) (diag:G (z b) (z b)=1) (zero:G (z b) (z a)=0) (eq:L.submatrix z.symm id=G*bW z a b t):(bH L a b).submatrix z.symm z.symm=G:=by
 let X:=G.submatrix z z
 have prod:L=X*Matrix.transvection b a t:=by
   have e:=congrArg (fun M:Sq n R=>M.submatrix z id) eq
   rw [f9] at e;rw [Matrix.submatrix_mul _ _ z z id z.bijective] at e
   have cancel (A:Sq n R):(A.submatrix z.symm id).submatrix z id=A:=by ext; simp
   rw [cancel,cancel] at e;exact e
 have rm:=(l7 X ab t zero diag).2;rw [prod,rm];ext i j;simp [X]
lemma iG {R:Type} [CommRing R] {z w:Perm n} {a b:Fin n} (ab:a< b) (eq:w=z*Equiv.swap a b) (len:inversionLength w=inversionLength z+1) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular):L.submatrix z.symm id∈bN w↔ a9 ((bH L a b).submatrix z.symm z.symm):=by
 have cover:aP z w:=⟨a,b,ab,eq,len⟩;have asc:=aP.ascending ab eq len;constructor
 · intro hm;obtain ⟨G,N,hG,dN,tN,nN,prod⟩:=n4 z L diag lower;have inz:=(gD hG).mp (prod▸hm);have line:=hW z ab N dN tN (ju ab eq len N dN tN nN inz);rw [line] at prod;rw [iJ z ab _ (hG.1 _) (hG.2 _ _ asc) prod];exact hG
 · intro shape;rw [jg z ab,gD shape];exact fo (.single cover) (eq▸a3.refl _) _
lemma iK {R:Type} [CommRing R] {v z:Perm n} {a b:Fin n} (ab:a< b) (eq:z=v*Equiv.swap a b) (len:inversionLength z=inversionLength v+1) (L:Sq n R) (diag:∀ i,L i i=1) (lower:L.IsLowerTriangular):L.submatrix z.symm id∈b4 v↔ a9 ((bH L a b).submatrix z.symm z.symm).transpose:=by
 have cover:aP v z:=⟨a,b,ab,eq,len⟩
 have desc:z b< z a:=by rw [eq]; simpa using aP.ascending ab eq len
 constructor
 · intro hm;obtain ⟨G,N,hG,dN,tN,nN,prod⟩:=n5 z L diag lower;have inz:=(gE hG).mp (prod▸hm);have line:=hW z ab N dN tN (jw ab eq len N dN tN nN inz);rw [line] at prod;rw [iJ (G:=G) z ab _ (show G (z b) (z b)=1 from hG.1 _) (show G (z b) (z a)=0 from hG.2 (z a) (z b) desc) prod];exact hG
 · intro shape;rw [jg z ab,gE shape]
   exact fp (.single cover) (by simp [eq,mul_assoc,a3.refl]) _
lemma pn {R:Type} [CommRing R] (G:Sq n R) (z:Perm n):G*permMat z=G.submatrix id z:=by ext i j;simp [Matrix.mul_apply,permMat]
lemma i5 {R:Type} [CommRing R] {G:Sq n R} (hG:a9 G.transpose) (z:Perm n) {k:ℕ} (h:k≤ n):(G.submatrix (fun l=>z (Fin.castLE h l)) (fun l=>z (Fin.castLE h l))).det=1:=by
 have hp:dS z (G.submatrix id z):=⟨fun i=>hG.1 (z i),fun j r lt=>hG.2 (z j) r lt⟩
 exact h7 hp h
lemma mD {R:Type} [CommRing R] {G:Sq n R} (hG:a9 G) (z:Perm n) {k:ℕ} (h:k≤ n):(G.submatrix (fun l=>z (Fin.castLE h l)) (fun l=>z (Fin.castLE h l))).det=1:=by
 rw [← Matrix.det_transpose,Matrix.transpose_submatrix]
 exact i5 (G:=G.transpose) (by simpa using hG) z h
lemma me {R:Type} [CommRing R] (z:Perm n) (G:Sq n R) {a b:Fin n} (ab:a< b) {k:ℕ} (h:k≤ n) (t:R) (principal:∀ p:Perm n,(G.submatrix (fun l=>p (Fin.castLE h l)) (fun l=>p (Fin.castLE h l))).det=1) (van:a.val< k→ k≤ b.val→ a8 (G*permMat z) h (fun l=>(z*Equiv.swap a b) (Fin.castLE h l))=0):a8 (G*bW z a b t) h (fun l=>(if a.val< k∧k≤ b.val then z*Equiv.swap a b else z) (Fin.castLE h l))=if a.val< k∧k≤ b.val then t else 1:=by
 have line:bW z a b t=permMat z*Matrix.transvection b a t:=by
   ext i j
   by_cases ja:j=a
   · subst j;simp only [bW,Matrix.mul_transvection_apply_same,permMat]
     split_ifs <;> grind
   · simp [bW,permMat,ja,eq_comm]
 rw [line,← Matrix.mul_assoc,l0 _ _ _ ab]
 split_ifs with hit
 · rw [van hit.1 hit.2,pn];have pr:=principal (z*Equiv.swap a b)
   change 0+t*(G.submatrix (fun l=>(z*Equiv.swap a b) (Fin.castLE h l))
     (fun l=>(z*Equiv.swap a b) (Fin.castLE h l))).det=t
   rw [pr,mul_one,zero_add]
 · rw [pn,add_zero];exact principal z
lemma nO {R:Type} [CommRing R] [Nontrivial R] {z:Perm n} {a b:Fin n} (ab:a< b) (G:Sq n R) (side:(a9 G∧z a< z b)∨(a9 G.transpose∧z b< z a)) (t:R):(∏ j:Fin n,a8 (G*bW z a b t) j.isLt (fun p=>(if a≤ j∧j< b then z*Equiv.swap a b else z) (Fin.castLE j.isLt p)))=t^(b.val - a.val):=by
 have term (j:Fin n):a8 (G*bW z a b t) j.isLt
     (fun p=>(if a≤ j∧j< b then z*Equiv.swap a b else z) (Fin.castLE j.isLt p)) =
       if j∈Finset.Ico a b then t else 1:=by
   have test:=me z G ab j.isLt t
   have cmp:(a.val< j.val+1∧j.val+1≤ b.val)↔ a≤ j∧j< b:=by
     change (_↔ a.val≤ j.val∧j.val< b.val);omega
   simp only [Finset.mem_Ico,← cmp];apply test
   · intro p
     exact side.elim (fun h=>mD h.1 p _) (fun h=>i5 h.1 p _)
   · intro lo hi
     by_contra nz
     rcases side with ⟨upper,asc⟩|⟨lower,desc⟩
     · have base:=(gD (A:=permMat z) (w:=z) upper).mpr
         ((l1 z z).mpr (.refl z))
       have bound:=base _ _ _ nz (z b).val;rw [bA] at bound;have eq:=bG z ab asc j.val.succ (z b).val;rw [if_pos ⟨lo,hi,asc,le_rfl⟩] at eq;omega
     · have base:=(gE (A:=permMat z) (v:=z) lower).mpr
         ((l2 z z).mpr (.refl z))
       have bound:=base _ _ _ nz (z a).val;rw [bA] at bound
       have eq:=bG (z*Equiv.swap a b) ab (by simpa using desc) j.val.succ (z a).val
       simp only [mul_assoc,Equiv.swap_mul_self,mul_one,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at eq;rw [if_pos ⟨lo,hi,desc,le_rfl⟩] at eq
       exact (not_lt_of_ge bound) (sub_pos.mp (eq▸(by decide:(0:ℤ)<1)))
 simp_rw [term]
 rw [Fintype.prod_ite_mem (Finset.Ico a b) (fun _=>t),Finset.prod_const,Fin.card_Ico]
end
end OMA.S_arxiv_2608_17378.SW
namespace OMA.S_arxiv_2608_17378.RI
noncomputable section
open Matrix
variable {n:ℕ} {R:Type} [CommRing R]
def dV (F G:SW.Sq n R) (k:ℕ):SW.Sq n R :=
 fun i j=>if j.val< k then F i j else G i j
def aL (F G:SW.Sq n R):R :=
 F.det*∏ j:Fin n,(dV F G j.val).det
lemma cI (F G:SW.Sq n R):IsUnit (aL F G)↔ IsUnit F.det∧∀ j:Fin n,IsUnit (dV F G j.val).det:=by simp [aL,IsUnit.mul_iff]
def jK (F G:SW.Sq n R) (i j:Fin n):R :=
 ((dV F G j.val)⁻¹*F) i j
def cr (F G:SW.Sq n R):SW.Sq n R :=
 1 - Matrix.of (fun i j=>if i< j then jK F G i j else 0)
def cK (F G:SW.Sq n R):SW.Sq n R :=
 fun i j=>if i< j then 0 else jK F G i j
def bR (F G:SW.Sq n R):SW.Sq n R:=F*cr F G
lemma cO (F G:SW.Sq n R):SW.a9 (cr F G):=by
 constructor
 · intro i;simp [cr]
 · intro i j h;simp [cr,h.asymm,h.ne']
lemma eB (F G:SW.Sq n R):(cK F G).IsLowerTriangular:=by intro i j h;exact if_pos (show i< j from h)
lemma ff (F G:SW.Sq n R):(cr F G).det=1:=by
 obtain ⟨diag,tri⟩:=cO F G
 rw [det_of_isUpperTriangular (fun {i j} h=>tri i j h)]
 simp [diag]
lemma b9 (F G:SW.Sq n R) (h:IsUnit (aL F G)):bR F G=G*cK F G:=by
 ext i j;have hj:=((cI F G).mp h).2 j;have eq:=congrFun (congrFun ((dV F G j.val).mul_nonsing_inv_cancel_left F hj) i) j;rw [Matrix.mul_apply] at eq;unfold bR cr
 rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,sub_eq_iff_eq_add,← eq,
   Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro k _
 by_cases hk:k< j <;> simp [dV,cK,jK,hk,show (k.val< j.val)↔ k< j from Iff.rfl]
lemma lJ (F G:SW.Sq n R):(bR F G).det=F.det:=by simp [bR,Matrix.det_mul,ff]
lemma c1 (F G:SW.Sq n R) (h:IsUnit (aL F G)):let H:=bR F G
   IsUnit H.det∧SW.a9 (cr F G) ∧
   (cK F G).IsLowerTriangular∧IsUnit (cK F G).det ∧
   H⁻¹*F*cr F G=1∧H⁻¹*G*cK F G=1:=by
 have hu:IsUnit (bR F G).det:=lJ F G▸((cI F G).mp h).1;have hl:=hu;rw [b9 F G h,Matrix.det_mul,IsUnit.mul_iff] at hl
 refine ⟨hu,cO F G,eB F G,hl.2,?_,?_⟩
 · exact (Matrix.mul_assoc _ _ _).trans ((bR F G).nonsing_inv_mul hu)
 · rw [Matrix.mul_assoc,← b9 F G h,Matrix.nonsing_inv_mul _ hu]
lemma qa (H F G:SW.Sq n R) (k:ℕ):dV (H*F) (H*G) k=H*dV F G k:=by
 ext i j
 by_cases h:j.val< k <;> simp [dV,Matrix.mul_apply,h]
lemma mG {A B:SW.Sq n R} (k:ℕ) (a:A.IsUpperTriangular) (b:B.IsLowerTriangular) (ha:IsUnit A.det) (hb:IsUnit B.det):IsUnit (dV A B k).det:=by
 have au:∀ i,IsUnit (A i i):=by simpa [det_of_isUpperTriangular a] using ha
 have bu:∀ i,IsUnit (B i i):=by simpa [det_of_isLowerTriangular B b] using hb
 let c:=fun j:Fin n=>j.val< k
 rw [Matrix.twoBlockTriangular_det _ c]
 · have u:((dV A B k).toSquareBlockProp c).IsUpperTriangular:=by
     intro i j h
     simpa [toSquareBlockProp,dV,show j.val.val< k from j.property] using a (show j.val< i.val from h)
   have l:((dV A B k).toSquareBlockProp (fun j=>¬ c j)).IsLowerTriangular:=by
     intro i j h
     simpa [toSquareBlockProp,dV,show ¬ j.val.val< k from j.property] using b (show i.val< j.val from h)
   rw [det_of_isUpperTriangular u,det_of_isLowerTriangular _ l,IsUnit.mul_iff];constructor
   · simpa [toSquareBlockProp,dV,fun j:Subtype c=>show j.val.val< k from j.property] using
       (fun j:Subtype c=>au j.val)
   · simpa [toSquareBlockProp,dV,fun j:{i // ¬ c i}=>show ¬ j.val.val< k from j.property] using
       (fun j:{i // ¬ c i}=>bu j.val)
 · intro i hi j hj;have hij:j< i:=Nat.lt_of_lt_of_le hj (Nat.le_of_not_gt hi);exact (if_pos hj).trans (a hij)
lemma d8 (F G:SW.Sq n R):IsUnit (aL F G)↔∃ H A B:SW.Sq n R,IsUnit H.det∧A.IsUpperTriangular∧B.IsLowerTriangular∧IsUnit A.det∧IsUnit B.det∧F*A=H∧G*B=H:=by
 constructor
 · intro h;obtain ⟨hu,ua,lb,ub,_,_⟩:=c1 F G h
   exact ⟨_,_,_,hu,fun {i j} hij=>ua.2 i j hij,lb,ff F G▸isUnit_one,ub,
     rfl,(b9 F G h).symm⟩
 · rintro ⟨H,A,B,hh,ua,lb,ha,hb,ea,eb⟩
   let:= Matrix.invertibleOfIsUnitDet A ha;let:= Matrix.invertibleOfIsUnitDet B hb
   have fa:F=H*A⁻¹:=by rw [← ea,Matrix.mul_nonsing_inv_cancel_right _ _ ha]
   have gb:G=H*B⁻¹:=by rw [← eb,Matrix.mul_nonsing_inv_cancel_right _ _ hb]
   rw [cI,fa,gb,Matrix.det_mul]
   refine ⟨hh.mul (A.isUnit_nonsing_inv_det ha),fun j=>?_⟩
   rw [qa,Matrix.det_mul]
   exact hh.mul (mG _ (Matrix.blockTriangular_inv_of_blockTriangular ua)
     (Matrix.blockTriangular_inv_of_blockTriangular lb) (A.isUnit_nonsing_inv_det ha)
     (B.isUnit_nonsing_inv_det hb))
lemma jT (A B:SW.Sq n R) (u:A.IsUpperTriangular) (v:B.IsUpperTriangular) (j:Fin n):(A*B) j j=A j j*B j j:=by
 rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)];intro t _ ht;rcases lt_or_gt_of_ne ht with h|h
 · rw [u h,zero_mul]
 · rw [v h,mul_zero]
lemma jj (F G U L:SW.Sq n R) (h:IsUnit (aL F G)) (u:SW.a9 U) (l:L.IsLowerTriangular) (eq:F*U=G*L):bR F G=F*U:=by
 let A:=cr F G;let B:=cK F G;let H:=bR F G;obtain ⟨hh,au,bl,hb,_,_⟩:=c1 F G h;have ha:IsUnit A.det:=ff F G▸isUnit_one;let:=Matrix.invertibleOfIsUnitDet A ha;let:=Matrix.invertibleOfIsUnitDet B hb
 have ua:A.IsUpperTriangular:=fun {i j} hij=>au.2 i j hij
 have uu:U.IsUpperTriangular:=fun {i j} hij=>u.2 i j hij
 have inva:=Matrix.blockTriangular_inv_of_blockTriangular ua
 have fa:H⁻¹*F=A⁻¹:=by
   change (F*A)⁻¹*F=_
   rw [Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((cI F G).mp h).1,
     Matrix.mul_one]
 have hg:IsUnit G.det:=by
   have hu:=hh;rw [b9 F G h,det_mul,IsUnit.mul_iff] at hu;exact hu.1
 have gb:H⁻¹*G=B⁻¹:=by
   change (bR F G)⁻¹*G=_
   rw [b9 F G h,Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hg,
     Matrix.mul_one]
 have same:A⁻¹*U=B⁻¹*L:=by
   rw [← fa,← gb,Matrix.mul_assoc,eq,← Matrix.mul_assoc]
 have trivial:A⁻¹*U=1:=by
   ext i j;rcases lt_trichotomy i j with hij|hij|hij
   · have low:=Matrix.BlockTriangular.mul (Matrix.blockTriangular_inv_of_blockTriangular bl) l;rw [same,low (show i< j from hij),Matrix.one_apply_ne' hij.ne']
   · subst j;have e:=congrFun (congrFun (Matrix.nonsing_inv_mul A ha) i) i;rw [jT _ _ inva ua,show A i i=1 from au.1 i,mul_one] at e;rw [jT _ _ inva uu,u.1 i,mul_one,e]
   · rw [(Matrix.BlockTriangular.mul inva uu) hij,Matrix.one_apply_ne' hij.ne]
 change H=F*U
 rw [← Matrix.one_mul (F*U),← H.mul_nonsing_inv hh,Matrix.mul_assoc,← Matrix.mul_assoc H⁻¹,
   fa,trivial,Matrix.mul_one]
def a0 (p:Perm n) (x:SW.aj n→ R):SW.Sq n R :=
 fun i j=>if h:j< p.symm i then x ⟨(j,p.symm i),h⟩ else if p.symm i=j then 1 else 0
abbrev c9 (n k:ℕ):={i:Fin n // i.val< k}
def plucker (M:SW.Sq n R) (k:ℕ) (q:Perm n):R :=
 (M.submatrix (fun i:c9 n k=>q i.val) Subtype.val).det
lemma cF (p:Perm n) (x:SW.aj n→ R) (k:ℕ):plucker (a0 p x) k p=1:=by
 unfold plucker;rw [det_of_isLowerTriangular]
 · simp [Matrix.submatrix_apply,a0]
 · intro i j h;have hij:i< j:=h;have h':i.val< j.val:=hij;simp [a0,h'.ne,h'.asymm]
def ce (w:Perm n) (M:SW.Sq n R):Prop :=
 ∀ k q,plucker M k q≠0→∀ r,ag w k r≤ ag q k r
def bC (v:Perm n) (M:SW.Sq n R):Prop :=
 ∀ k q,plucker M k q≠0→∀ r,ag q k r≤ ag v k r
def av (v w:Perm n) (M:SW.Sq n R):Prop:=ce w M∧bC v M
lemma e5 [Nontrivial R] {p v w:Perm n} {x:SW.aj n→ R} (h:av v w (a0 p x)):a3 v p∧a3 p w:=by
 have nz (k:ℕ):plucker (a0 p x) k p≠0:=by simp [cF]
 exact ⟨(ai _ _).mpr (fun k=>h.2 k p (nz k)),
   (ai _ _).mpr (fun k=>h.1 k p (nz k))⟩
lemma cy (p:Perm n) (k r:ℕ):ag p k r=∑ i:c9 n k,if (p i.val).val< r then (1:ℤ) else 0:=by
 unfold ag
 rw [← Fintype.sum_subtype_add_sum_subtype (fun i:Fin n=>i.val< k)]
 have no:(∑ i:{i:Fin n // ¬ i.val< k},
     if i.val.val< k∧(p i.val).val< r then (1:ℤ) else 0)=0 :=
   Finset.sum_eq_zero fun i _=>if_neg (fun h=>i.property h.1)
 rw [no,add_zero]
 exact Finset.sum_congr rfl fun i _=>by simp [i.property]
lemma j7 {M:SW.Sq n R} {k:ℕ} {q:Perm n} (h:plucker M k q≠0):∃ σ:Equiv.Perm (c9 n k),∀ i,M (q (σ i).val) i.val≠0:=by
 classical
 contrapose! h
 unfold plucker;rw [Matrix.det_apply];apply Finset.sum_eq_zero;intro σ _;obtain ⟨i,hi⟩:=h σ
 have z:=Finset.prod_eq_zero (s:=Finset.univ) (f:=fun j:c9 n k=>M (q (σ j).val) j.val)
   (Finset.mem_univ i) hi
 simp [Matrix.submatrix_apply,z]
lemma schubert_of_column_support (w:Perm n) (M:SW.Sq n R) (hs:∀ i j,M i j≠0→ i≤ w j):ce w M:=by
 intro k q h r;obtain ⟨σ,nz⟩:=j7 h
 rw [cy,cy,← Equiv.sum_comp σ (fun i:c9 n k =>
   if (q i.val).val< r then (1:ℤ) else 0)]
 apply Finset.sum_le_sum;intro i _;have lt:=hs _ _ (nz i);change (q (σ i).val).val≤(w i.val).val at lt
 split_ifs <;> omega
lemma oppSchubert_of_column_support (v:Perm n) (M:SW.Sq n R) (hs:∀ i j,M i j≠0→ v j≤ i):bC v M:=by
 intro k q h r;obtain ⟨σ,nz⟩:=j7 h
 rw [cy,cy,← Equiv.sum_comp σ (fun i:c9 n k =>
   if (q i.val).val< r then (1:ℤ) else 0)]
 apply Finset.sum_le_sum;intro i _;have lt:=hs _ _ (nz i);change (v i.val).val≤(q (σ i).val).val at lt
 split_ifs <;> omega
lemma o0 (p:Perm n) (i j:Fin n) (h:a0 p (fun _=>(0:R)) i j≠0):i=p j:=by
 by_contra hn
 have ne:p.symm i≠j:=by simpa [Equiv.symm_apply_eq] using hn
 simp [a0,ne] at h
lemma ik [Nontrivial R] (p v w:Perm n):av v w (a0 p (fun _=>(0:R)))↔ a3 v p∧a3 p w:=by
 refine ⟨e5,?_⟩
 rintro ⟨hv,hw⟩
 have s:=schubert_of_column_support (R:=R) p _ (fun i j h=>(o0 p i j h).le)
 have o:=oppSchubert_of_column_support (R:=R) p _ (fun i j h=>(o0 p i j h).ge)
 exact ⟨fun k q h r=>((ai _ _).mp hw k r).trans (s k q h r),
   fun k q h r=>(o k q h r).trans ((ai _ _).mp hv k r)⟩
lemma ol [Nontrivial R] (p v w:Perm n):(∃ x:SW.aj n→ R,av v w (a0 p x))↔ a3 v p∧a3 p w :=
 ⟨fun ⟨_,h⟩=>e5 h,fun h=>⟨_,(ik p v w).mpr h⟩⟩
lemma eT (p:Perm n) (x:SW.aj n→ R) {a b:Fin n} (hab:a< b):plucker (a0 p x) (a.val+1) (p*Equiv.swap a b)=x ⟨(a,b),hab⟩:=by
 let t:c9 n (a.val+1):=⟨a,Nat.lt_succ_self _⟩
 have row {i:c9 n (a.val+1)} (hi:i≠t):Equiv.swap a b i.val=i.val:=by
   have ne:i.val≠a:=fun e=>hi (Subtype.ext e)
   have hle:i.val≤ a:=Nat.le_of_lt_succ i.property;exact Equiv.swap_apply_of_ne_of_ne ne (hle.trans_lt hab).ne
 unfold plucker;rw [det_of_isLowerTriangular]
 · rw [Finset.prod_eq_single_of_mem t (Finset.mem_univ t)]
   · simp [t,Matrix.submatrix_apply,a0,hab]
   · intro i _ hi;simp [Matrix.submatrix_apply,a0,row hi]
 · intro i j h;have hj:j.val≤ a:=Nat.le_of_lt_succ j.property;have h':i.val< j.val:=h
   have ne:i≠t:=fun e=>(h'.trans_le hj).ne (congrArg Subtype.val e)
   simp [Matrix.submatrix_apply,a0,row ne,h'.ne,h'.asymm]
lemma jX (p:Perm n) (x:SW.aj n→ R):ce p (a0 p x)↔∀ e:SW.aj n,p e.val.1< p e.val.2→ x e=0:=by
 constructor
 · intro s e he
   by_contra hn
   obtain ⟨⟨a,b⟩,hab⟩:=e;let k:=a.val+1;let r:=(p a).val+1
   have nz:plucker (a0 p x) k (p*Equiv.swap a b)≠0 :=
     (eT p x hab)▸hn
   have le:=s k _ nz r;have diff:=bG p hab he k r;have ha:a.val< b.val:=hab;have hp:(p a).val<(p b).val:=he;simp [k,r,ha,hp] at diff;dsimp [k,r] at le;omega
 · intro h;apply schubert_of_column_support;intro i j nz
   by_contra! lt
   have ne:p.symm i≠j:=fun e=>lt.ne (by simpa using (congrArg p e).symm)
   by_cases hj:j< p.symm i
   · have eq:=h ⟨(j,p.symm i),hj⟩ (by simpa using lt)
     exact nz (by simp [a0,hj,eq])
   · exact nz (by simp [a0,hj,ne])
lemma i6 (p:Perm n) (x:SW.aj n→ R):bC p (a0 p x)↔∀ e:SW.aj n,p e.val.2< p e.val.1→ x e=0:=by
 constructor
 · intro s e he
   by_contra hn
   obtain ⟨⟨a,b⟩,hab⟩:=e;let k:=a.val+1;let r:=(p b).val+1
   have nz:plucker (a0 p x) k (p*Equiv.swap a b)≠0 :=
     (eT p x hab)▸hn
   have le:=s k _ nz r
   have diff:=bG (p*Equiv.swap a b) hab (by simpa using he) k r
   have ha:a.val< b.val:=hab;have hp:(p b).val<(p a).val:=he;simp [k,r,ha,hp,mul_assoc] at diff;dsimp [k,r] at le;omega
 · intro h;apply oppSchubert_of_column_support;intro i j nz
   by_contra! lt
   have ne:p.symm i≠j:=fun e=>lt.ne (by simpa using congrArg p e)
   by_cases hj:j< p.symm i
   · have eq:=h ⟨(j,p.symm i),hj⟩ (by simpa using lt)
     exact nz (by simp [a0,hj,eq])
   · exact nz (by simp [a0,hj,ne])
variable {K:Type} [Field K]
lemma g4 (G M:SW.Sq n R) (k:ℕ) (q:Perm n) (nz:plucker (G*M) k q≠0):∃ t:Perm n,plucker M k t≠0∧∀ i:c9 n k,G (q i.val) (t i.val)≠0:=by
 classical
 let D:=(Matrix.detRowAlternating:(c9 n k→ R) [⋀^c9 n k]→ₗ[R] R).toMultilinearMap
 let v (i:c9 n k) (s:Fin n):c9 n k→ R:=fun j=>G (q i.val) s*M s j.val
 have eq:plucker (G*M) k q=D (fun i=>∑ s,v i s):=by
   change D _=D _
   congr 1
   ext i j;simp [v,Matrix.mul_apply]
 have exp:=D.map_sum v
 obtain ⟨f,ne⟩:∃ f:c9 n k→ Fin n,D (fun i=>v i (f i))≠0:=by
   by_contra! h
   exact nz (by rw [eq,exp,Finset.sum_eq_zero fun i _=>h i])
 let N:=M.submatrix f (Subtype.val:c9 n k→ Fin n)
 have scalar:(∏ i,G (q i.val) (f i))*N.det≠0:=by
   rwa [← det_mul_column (fun i=>G (q i.val) (f i)) N]
 have hn:N.det≠0:=fun h=>scalar (by rw [h,mul_zero])
 have inj:Function.Injective f:=by
   intro i j h
   by_contra e
   exact hn (Matrix.det_zero_of_row_eq e (by change M (f i)∘Subtype.val=M (f j)∘Subtype.val; rw [h]))
 obtain ⟨t,ht⟩:=Equiv.Perm.exists_extending_pair (Subtype.val:c9 n k→ Fin n) f Subtype.val_injective inj
 refine ⟨t,?_,?_⟩
 · simpa only [plucker,ht,N] using hn
 · intro i hi
   have z:=Finset.prod_eq_zero (s:=Finset.univ) (f:=fun a:c9 n k=>G (q a.val) (f a))
     (Finset.mem_univ i) (ht i▸hi)
   exact scalar (by rw [z,zero_mul])
lemma cj {G M:SW.Sq n R} (upper:G.IsUpperTriangular) {w:Perm n} (s:ce w M):ce w (G*M):=by
 intro k q nz r;obtain ⟨t,h,rows⟩:=g4 G M k q nz;apply (s k t h r).trans;rw [cy,cy];apply Finset.sum_le_sum;intro i _
 have lt:q i.val≤ t i.val:=le_of_not_gt fun h=>rows i (upper h)
 change (q i.val).val≤(t i.val).val at lt
 split_ifs <;> omega
lemma cv {G M:SW.Sq n R} (lower:G.IsLowerTriangular) {v:Perm n} (s:bC v M):bC v (G*M):=by
 intro k q nz r;obtain ⟨t,h,rows⟩:=g4 G M k q nz;apply le_trans _ (s k t h r);rw [cy,cy];apply Finset.sum_le_sum;intro i _
 have lt:t i.val≤ q i.val:=le_of_not_gt fun h=>rows i (lower h)
 change (t i.val).val≤(q i.val).val at lt
 split_ifs <;> omega
lemma ma {M:SW.Sq n K} (h:IsUnit M.det) (k:ℕ):∃ q:Perm n,plucker M k q≠0:=by
 have eq:plucker (1:SW.Sq n K) k 1=1:=by
   change ((1:SW.Sq n K).submatrix (Subtype.val:c9 n k→ Fin n) Subtype.val).det=1;rw [Matrix.submatrix_one _ Subtype.val_injective,Matrix.det_one]
 obtain ⟨q,hq,_⟩:=g4 M⁻¹ M k 1 (by rw [Matrix.nonsing_inv_mul _ h,eq]; exact one_ne_zero)
 exact ⟨q,hq⟩
lemma mu {M:SW.Sq n K} (hm:IsUnit M.det) {v w:Perm n} (h:av v w M):a3 v w:=by apply (ai _ _).mpr;intro k r;obtain ⟨q,nz⟩:=ma hm k;exact (h.1 k q nz r).trans (h.2 k q nz r)
lemma bU (M A:SW.Sq n R) (u:A.IsUpperTriangular) (k:ℕ) (q:Perm n):plucker (M*A) k q=plucker M k q*∏ i:c9 n k,A i.val i.val:=by
 let B:Matrix (c9 n k) (c9 n k) R:=A.submatrix Subtype.val Subtype.val
 have ub:B.IsUpperTriangular:=fun {i j} h=>u (show j.val< i.val from h)
 have eq:(M*A).submatrix (fun i:c9 n k=>q i.val) Subtype.val =
     M.submatrix (fun i:c9 n k=>q i.val) Subtype.val*B:=by
   ext i j;simp only [Matrix.submatrix_apply,Matrix.mul_apply]
   rw [← Fintype.sum_subtype_add_sum_subtype (fun t:Fin n=>t.val< k)]
   have hz:(∑ t:{t:Fin n // ¬ t.val< k},M (q i.val) t.val*A t.val j.val)=0:=by
     apply Finset.sum_eq_zero;intro t _;simp [u (show j.val< t.val from Nat.lt_of_lt_of_le j.property (Nat.le_of_not_gt t.property))]
   rw [hz,add_zero];rfl
 unfold plucker;rw [eq,det_mul,det_of_isUpperTriangular ub];rfl
lemma ae (M A:SW.Sq n R) (u:A.IsUpperTriangular) (ha:IsUnit A.det) (v w:Perm n):av v w (M*A)↔ av v w M:=by
 have unit (i:Fin n):IsUnit (A i i):=by
   have H:∀ i,IsUnit (A i i):=by simpa [det_of_isUpperTriangular u] using ha
   exact H i
 have nz (k:ℕ) (q:Perm n):plucker (M*A) k q≠0↔ plucker M k q≠0:=by
   rw [bU _ _ u]
   have hu:IsUnit (∏ i:c9 n k,A i.val i.val):=by simpa using fun i:c9 n k=>unit i.val
   exact not_congr hu.mul_left_eq_zero
 simp only [av,ce,bC,nz]
def PivotAt (order p:Perm n) (M:SW.Sq n K) (j:Fin n):Prop :=
 M (p j) j=1∧(∀ t,j< t→ M (p j) t=0)∧∀ r,order (p j)< order r→ M r j=0
def jG (j:Fin n) (c:Fin n→ K):SW.Sq n K :=
 1+Matrix.of fun i t=>if i=j then c t else 0
lemma nX (M:SW.Sq n K) (j:Fin n) (c:Fin n→ K) (i t:Fin n):(M*jG j c) i t=M i t+M i j*c t:=by rw [jG,Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply];simp [mul_ite]
lemma rD (order:Perm n) (M:SW.Sq n K) (hm:IsUnit M.det) (k:ℕ):∃ (p:Perm n) (A:SW.Sq n K),A.IsUpperTriangular∧IsUnit A.det∧∀ j:Fin n,j.val< k→ PivotAt order p (M*A) j:=by
 classical
 induction k with
|zero=>exact ⟨1,1,Matrix.blockTriangular_one,by simp,fun _ h=>by omega⟩
|succ k ih =>
   obtain ⟨p,A,ua,ha,prev⟩:=ih
   by_cases hk:k< n
   · let j:Fin n:=⟨k,hk⟩;let N:=M*A;have hn:IsUnit N.det:=(det_mul M A)▸hm.mul ha
     let s:=Finset.univ.filter fun r=>N r j≠0
     have non:s.Nonempty:=by
       by_contra! h
       have z:N.col j=0:=by
         funext i
         by_contra hc
         exact (Finset.notMem_empty i) (h▸Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
       exact (Matrix.linearIndependent_cols_of_det_ne_zero hn.ne_zero).ne_zero j z
     obtain ⟨r,hr,maximal⟩:=s.exists_max_image order non;have nz:N r j≠0:=(Finset.mem_filter.mp hr).2
     have maxrow (a:Fin n) (hi:order r< order a):N a j=0:=by
       by_contra ne
       exact hi.not_ge (maximal a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
     let b:=p.symm r
     have unused:j≤ b:=by
       by_contra! h
       exact nz (by simpa [b,N] using (prev b h).2.1 j h)
     let q:=p*Equiv.swap j b
     have qj:q j=r:=by simp [q,b]
     have old (t:Fin n) (ht:t< j):q t=p t:=by
       simp [q,Equiv.swap_apply_of_ne_of_ne ht.ne (ht.trans_le unused).ne]
     let c:Fin n→ K:=fun t=>if t< j then 0 else
       if t=j then (N r j)⁻¹ - 1 else -(N r t / N r j)
     let B:=jG j c
     have ub:B.IsUpperTriangular:=by
       intro a t h;change t< a at h
       by_cases e:a=j
       · subst a; simp [B,jG,c,h,h.ne']
       · simp [B,jG,e,h.ne']
     have diag (t:Fin n):B t t=if t=j then (N r j)⁻¹ else 1:=by
       by_cases e:t=j <;> simp [B,jG,c,e]
     have hb:IsUnit B.det:=by
       rw [det_of_isUpperTriangular ub]
       exact (Finset.prod_ne_zero_iff.mpr fun t _=>by rw [diag]; split <;> simp [nz]).isUnit
     refine ⟨q,A*B,Matrix.BlockTriangular.mul ua ub,(det_mul A B)▸ha.mul hb,?_⟩
     rw [← Matrix.mul_assoc];intro t ht;change PivotAt order q (N*B) t;rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with before|here
     · have lt:t< j:=before;obtain ⟨d,l,m⟩:=prev t before;unfold PivotAt;rw [old t lt];simp only [B,nX,c,if_pos lt,mul_zero,add_zero]
       exact ⟨d,fun a h=>by simp [show N (p t) a=0 from l a h,show N (p t) j=0 from l j lt],m⟩
     · have e:t=j:=Fin.ext here;subst t;unfold PivotAt;rw [qj];simp only [B,nX]
       refine ⟨?_,?_,?_⟩
       · simp [c,mul_sub,nz]
       · intro a h;simp [c,h.asymm,h.ne',div_eq_mul_inv]
         ring_nf
         simp [nz]
       · intro a hi;simp [maxrow a hi]
   · exact ⟨p,A,ua,ha,fun j _=>prev j (by omega)⟩
lemma d7 (order:Perm n) (M:SW.Sq n K) (hm:IsUnit M.det):∃ (p:Perm n) (x:SW.aj n→ K) (A:SW.Sq n K),A.IsUpperTriangular∧IsUnit A.det∧M*A=a0 p x∧∀ i j,a0 p x i j≠0→ order i≤ order (p j):=by
 obtain ⟨p,A,ua,ha,h⟩:=rD order M hm n;let N:=M*A
 let x:SW.aj n→ K:=fun e=>N (p e.val.2) e.val.1
 have eq:N=a0 p x:=by
   ext i j;rcases lt_trichotomy j (p.symm i) with lt|e|lt
   · simp [a0,lt,x]
   · subst j
     simpa [a0,N] using (h (p.symm i) (p.symm i).isLt).1
   · simpa [a0,lt.asymm,lt.ne,N] using (h (p.symm i) (p.symm i).isLt).2.1 j lt
 exact ⟨p,x,A,ua,ha,eq,fun i j nz=>le_of_not_gt fun lt =>
   nz (eq▸(h j j.isLt).2.2 i lt)⟩
def aV (p:Perm n) (H V:SW.Sq n R):SW.Sq n R :=
 H.submatrix id p*V
abbrev bT (n:ℕ):=Fin n × Fin n
def cg {A:Type} [CommRing A] [Algebra K A] (M:SW.Sq n A):MvPolynomial (bT n) K →ₐ[K] A:=MvPolynomial.aeval (fun e=>M e.1 e.2)
lemma gZ {A B:Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f:A →ₐ[K] B) (M:SW.Sq n A) (g:MvPolynomial (bT n) K):f (cg M g)=cg (f.mapMatrix M) g:=by exact DFunLike.congr_fun (show f.comp (cg M)=cg (f.mapMatrix M) by ext; simp [cg]) g
lemma lR {A:Type} [CommRing A] (f:R →+* A) (a b:Fin n) (x:R):f.mapMatrix (transvection a b x)=transvection a b (f x):=by
 rw [Matrix.transvection,map_add,map_one]
 exact congrArg (fun M=>1+M) (Matrix.map_single a b x f)
lemma rJ (H:SW.Sq n K) (p:Perm n) {a b:Fin n} (ab:a< b) {t:K} (nt:t≠0):let V:=Matrix.diagonal (fun j=>if j=a then t else if j=b then -t⁻¹ else 1) +
     (Matrix.single a b 1:SW.Sq n K)
   H.submatrix id p*transvection b a t =
     aV (p*Equiv.swap a b) (H*transvection (p a) (p b) t⁻¹) V:=by
 dsimp only;unfold aV;rw [Matrix.mul_add];ext i j;simp only [Matrix.add_apply,Matrix.mul_diagonal,Matrix.submatrix_apply,Equiv.Perm.mul_apply,id_eq];have ne:=p.injective.ne ab.ne;rcases eq_or_ne j a with rfl|ja
 · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ ab.ne,
     Matrix.mul_transvection_apply_same]
   ring_nf
   simp [nt]
 · rcases eq_or_ne j b with rfl|jb
   · simp [ja,Matrix.mul_transvection_apply_of_ne _ _ _ _ ja,
       Matrix.mul_transvection_apply_of_ne _ _ _ _ ne]
     ring
   · have hpb:=p.injective.ne jb
     simp [ja,jb,Equiv.swap_apply_of_ne_of_ne ja jb,Matrix.mul_single_apply_of_ne _ _ _ _ _ jb,
       Matrix.mul_transvection_apply_of_ne _ _ _ _ ja,Matrix.mul_transvection_apply_of_ne _ _ _ _ hpb]
def e6 (p:Perm n) (g:MvPolynomial (bT n) K):Prop :=
 ∀ H V:SW.Sq n K,H.IsUpperTriangular→ V.IsUpperTriangular→ cg (aV p H V) g=0
lemma my [Infinite K] {p q:Perm n} (edge:aP p q) {g:MvPolynomial (bT n) K} (v:e6 q g):e6 p g:=by
 obtain ⟨a,b,ab,rfl,len⟩:=edge;have up:=aP.ascending ab rfl len;intro H V hH hV;let C:=Polynomial.C (R:=K);let N:=(C.mapMatrix (H.submatrix id p)*transvection b a Polynomial.X)*C.mapMatrix V;let f:=cg N g
 have ev (t:K):f.eval t=cg ((H.submatrix id p*transvection b a t)*V) g:=by
   let e:=Polynomial.aeval (R:=K) t
   have eq (A:SW.Sq n K):e.toRingHom.mapMatrix (C.mapMatrix A)=A:=by ext; simp [C,e]
   change e (cg N g)=_;rw [gZ];unfold N;change cg (e.toRingHom.mapMatrix _) g=_;rw [map_mul,map_mul,eq,eq,lR];simp [e]
 have zero:f=0:=by
   apply Polynomial.eq_zero_of_infinite_isRoot;apply (Set.finite_singleton (0:K)).infinite_compl.mono;intro t ht;have nt:t≠0:=ht;change f.eval t=0;rw [ev,rJ H p ab nt,aV,Matrix.mul_assoc];apply v
   · exact Matrix.BlockTriangular.mul hH (Matrix.blockTriangular_transvection (by exact up.le) _)
   · apply Matrix.BlockTriangular.mul _ hV;exact Matrix.BlockTriangular.add (Matrix.blockTriangular_diagonal _)
       (Matrix.blockTriangular_single (by exact ab.le) _)
 simpa [f,aV] using (ev 0).symm.trans (by rw [zero]; simp)
lemma m2 [Infinite K] {p w:Perm n} (h:a3 p w) {g:MvPolynomial (bT n) K} (v:e6 w g):e6 p g:=by
 induction h with
|refl=>exact v
|tail _ e ih=>exact ih (my e v)
lemma m4 [Infinite K] {M:SW.Sq n K} (hm:IsUnit M.det) {w:Perm n} (h:ce w M) {g:MvPolynomial (bT n) K} (v:e6 w g):cg M g=0:=by
 obtain ⟨p,x,A,ua,ha,eq,support⟩:=d7 1 M hm;let N:=a0 p x
 have sp (k:ℕ):plucker M k p≠0:=by
   intro hz;have e:=bU M A ua k p;rw [eq,cF,hz,zero_mul] at e;exact one_ne_zero e
 have hp:=(ai p w).mpr (fun k r=>h k p (sp k) r)
 let H:=N.submatrix id p.symm
 have hu:H.IsUpperTriangular:=by
   intro i j lt
   by_contra nz
   have le:=support i (p.symm j) nz
   simpa using lt.not_ge (show i≤ j by simpa using le)
 let:=Matrix.invertibleOfIsUnitDet A ha;have hv:=m2 hp v H A⁻¹ hu (Matrix.blockTriangular_inv_of_blockTriangular ua)
 have he:H.submatrix id p=N:=by ext; simp [H]
 rwa [aV,he,show N=M*A from eq.symm,Matrix.mul_nonsing_inv_cancel_right _ _ ha] at hv
def aZ {B:Type} [Zero B] (x:bT n→ B):SW.Sq n B :=
 fun i j=>if i≤ j then x (i,j) else 0
lemma gn {B:Type} [Zero B] (x:bT n→ B):(aZ x).IsUpperTriangular:=fun {_ _} h=>if_neg (not_le_of_gt h)
lemma gC (H:SW.Sq n R) (u:H.IsUpperTriangular):aZ (fun e=>H e.1 e.2)=H:=by
 ext i j
 by_cases le:i≤ j
 · simp [aZ,le]
 · simp [aZ,le,u (lt_of_not_ge le)]
abbrev fT (n:ℕ):=bT n ⊕ bT n
def ej (K:Type) [Field K] (p:Perm n):SW.Sq n (MvPolynomial (fT n) K) :=
 aV p (aZ (fun e=>MvPolynomial.X (.inl e)))
   (aZ (fun e=>MvPolynomial.X (.inr e)))
lemma fu (p:Perm n) (x:fT n→ K):(MvPolynomial.aeval x).mapMatrix (ej K p)=aV p (aZ (x∘Sum.inl)) (aZ (x∘Sum.inr)):=by
 have eq (s:bT n→ fT n):(MvPolynomial.aeval (R:=K) x).mapMatrix
     (aZ (fun e=>MvPolynomial.X (s e)))=aZ (x∘s):=by
   ext i j
   by_cases h:i≤ j <;> simp [aZ,h]
 unfold ej aV;change (MvPolynomial.aeval x).toRingHom.mapMatrix _=_;rw [map_mul]
 congr 1
 · exact congrArg (fun M:SW.Sq n K=>M.submatrix id p) (eq Sum.inl)
 · exact eq Sum.inr
lemma r5 [Infinite K] (p:Perm n) (g:MvPolynomial (bT n) K):cg (ej K p) g=0↔ e6 p g:=by
 constructor
 · intro h H V hu vu
   let x:=Sum.elim (fun e:bT n=>H e.1 e.2) (fun e:bT n=>V e.1 e.2)
   have eq:=gZ (MvPolynomial.aeval x) (ej K p) g;rw [h,map_zero,fu] at eq
   simpa [x,Function.comp_def,gC _ hu,gC _ vu] using eq.symm
 · intro h;apply MvPolynomial.funext;intro x;change MvPolynomial.aeval x _=MvPolynomial.aeval x _;rw [gZ,fu,map_zero];exact h _ _ (gn _) (gn _)
lemma mU (p:Perm n) (H V:SW.Sq n R) (u:H.IsUpperTriangular) (v:V.IsUpperTriangular):ce p (aV p H V):=by
 have s:=schubert_of_column_support p (H.submatrix id p) fun i j ne =>
   le_of_not_gt fun lt=>ne (u lt)
 intro k q nz r;apply s k q _ r;intro z
 exact nz (by rw [aV,bU _ _ v,z,zero_mul])
lemma mB [Infinite K] (w:Perm n) (g:MvPolynomial (bT n) K):(∀ M:SW.Sq n K,IsUnit M.det→ ce w M→ cg M g=0)↔ cg (ej K w) g=0:=by
 refine ⟨?_,fun h _ hm hs=>m4 hm hs ((r5 w g).mp h)⟩
 intro h;let T:=ej K w
 have nz:T.det≠0:=by
   let x:fT n→ K:=Sum.elim (fun e=>(1:SW.Sq n K) e.1 e.2)
     (fun e=>(1:SW.Sq n K) e.1 e.2)
   have unit:IsUnit ((MvPolynomial.aeval x).mapMatrix T).det:=by
     rw [show (MvPolynomial.aeval x).mapMatrix T=_ from fu w x]
     change IsUnit (aV w (aZ (fun e=>(1:SW.Sq n K) e.1 e.2))
       (aZ (fun e=>(1:SW.Sq n K) e.1 e.2))).det
     rw [gC _ Matrix.blockTriangular_one,aV,Matrix.mul_one,det_permute',det_one,mul_one];exact (Equiv.Perm.sign w).isUnit.map (Int.castRingHom K)
   intro z;rw [← AlgHom.map_det,z,map_zero] at unit;exact not_isUnit_zero unit
 have mult:T.det*cg T g=0:=by
   apply MvPolynomial.funext;intro x;let e:=MvPolynomial.aeval (R:=K) x;change e _=e _;rw [map_mul,map_zero,gZ,AlgHom.map_det]
   by_cases z:(e.mapMatrix T).det=0
   · rw [z,zero_mul]
   · have act:ce w (e.mapMatrix T):=(fu w x)▸mU w _ _
       (gn _) (gn _)
     rw [h _ (isUnit_iff_ne_zero.mpr z) act,mul_zero]
 exact (mul_eq_zero.mp mult).resolve_left nz
def f8 (K:Type) [Field K] (w:Perm n):Ideal (MvPolynomial (bT n) K) :=
 MvPolynomial.vanishingIdeal K {x:bT n→ K|let M:SW.Sq n K:=Function.curry x
   IsUnit M.det∧ce w M}
lemma gg [Infinite K] (w:Perm n):(f8 K w).IsPrime:=by
 have eq:f8 K w=RingHom.ker (cg (K:=K) (ej K w)).toRingHom:=by
   ext f;change f∈f8 K w↔ cg (ej K w) f=0;rw [← mB]
   exact ⟨fun h M hm hs=>h (fun e=>M e.1 e.2) ⟨hm,hs⟩,fun h x hx=>h (Matrix.of (Function.curry x)) hx.1 hx.2⟩
 rw [eq];exact RingHom.ker_isPrime _
lemma iz (p:Perm n) (k r:ℕ):ag (Fin.revPerm*p) k r+ag p k (n-r)=Fintype.card (c9 n k):=by
 rw [cy,cy,← Finset.sum_add_distrib]
 calc
   _=∑ _:c9 n k,(1:ℤ):=by
     apply Finset.sum_congr rfl;intro i _;change (if (p i.val).rev.val< r then (1:ℤ) else 0)+_=1;rw [Fin.val_rev];have:=(p i.val).isLt
     split_ifs <;> omega
   _=_:=by simp
lemma fM (p:Perm n) (M:SW.Sq n R):bC p M↔ ce (Fin.revPerm*p) (M.submatrix Fin.rev id):=by
 have coord (k:ℕ) (q:Perm n) :
     plucker (M.submatrix Fin.rev id) k q=plucker M k (Fin.revPerm*q):=rfl
 have inv (q:Perm n):Fin.revPerm*(Fin.revPerm*q)=q:=by ext; simp [Fin.revPerm]
 constructor
 · intro ho k q h r;rw [coord] at h;have le:=ho k _ h (n-r);have a:=iz (Fin.revPerm*q) k r;rw [inv] at a;have b:=iz p k r;omega
 · intro hs k q h r
   have nz:plucker (M.submatrix Fin.rev id) k (Fin.revPerm*q)≠0:=by rwa [coord,inv]
   by_cases hr:r≤ n
   · have le:=hs k _ nz (n-r);have a:=iz p k (n-r);have b:=iz q k (n-r);rw [Nat.sub_sub_self hr] at a b;omega
   · simp [ag,fun i:Fin n=>show i.val< r from i.isLt.trans (lt_of_not_ge hr)]
def nW (K:Type) [Field K] (v:Perm n):Ideal (MvPolynomial (bT n) K) :=
 MvPolynomial.vanishingIdeal K {x:bT n→ K|let M:SW.Sq n K:=Function.curry x
   IsUnit M.det∧bC v M}
lemma j5 [Infinite K] (v:Perm n):(nW K v).IsPrime:=by
 let rev:=fun e:bT n=>(e.1.rev,e.2)
 let P:=f8 K (Fin.revPerm*v)
 have changeFrame (M:SW.Sq n K):IsUnit M.det↔ IsUnit (M.submatrix Fin.rev id).det:=by
   have eq:=Matrix.det_permute (R:=K) Fin.revPerm M;have u:=(Equiv.Perm.sign (@Fin.revPerm n)).isUnit.map (Int.castRingHom K);change IsUnit M.det↔ IsUnit (M.submatrix Fin.revPerm id).det;rw [eq,IsUnit.mul_iff]
   exact ⟨fun h=>⟨u,h⟩,And.right⟩
 have eq:nW K v=P.comap (MvPolynomial.rename rev).toRingHom:=by
   ext f
   change (∀ x:bT n→ K,IsUnit (Matrix.of (Function.curry x)).det ∧
       bC v (Function.curry x)→ MvPolynomial.aeval x f=0) ↔
     ∀ y:bT n→ K,IsUnit (Matrix.of (Function.curry y)).det ∧
       ce (Fin.revPerm*v) (Function.curry y)→ MvPolynomial.aeval y (MvPolynomial.rename rev f)=0
   constructor
   · intro h y hy;rw [MvPolynomial.aeval_rename];apply h
     refine ⟨(changeFrame _).mp hy.1,(fM _ _).mpr ?_⟩
     have e:(Matrix.of (Function.curry (y∘rev))).submatrix Fin.rev id=Matrix.of (Function.curry y):=by
       ext i j;simp [Function.curry,rev]
     exact e▸hy.2
   · intro h x hx;have hy:=h (x∘rev) ⟨(changeFrame _).mp hx.1,(fM _ _).mp hx.2⟩;rw [MvPolynomial.aeval_rename] at hy
     simpa [rev,Function.comp_def] using hy
 rw [eq];have:P.IsPrime:=gg _
 infer_instance
lemma j4 {ι κ:Type} (S:Set (ι→ K)) (T:Set (κ→ K)) (p:(MvPolynomial.vanishingIdeal K S).IsPrime) (q:(MvPolynomial.vanishingIdeal K T).IsPrime):(MvPolynomial.vanishingIdeal K {z:ι ⊕ κ→ K|z∘Sum.inl∈S∧z∘Sum.inr∈T}).IsPrime:=by
 classical
 let I:=MvPolynomial.vanishingIdeal K {z:ι ⊕ κ→ K|z∘Sum.inl∈S∧z∘Sum.inr∈T}
 have mem (f:MvPolynomial (ι ⊕ κ) K):f∈I ↔
     ∀ x∈S,∀ y∈T,MvPolynomial.aeval (Sum.elim x y) f=0:=by
   constructor
   · exact fun h x hx y hy=>h _ ⟨hx,hy⟩
   · intro h z hz
     have eq:Sum.elim (z∘Sum.inl) (z∘Sum.inr)=z:=by funext i; cases i <;> rfl
     exact eq▸h _ hz.1 _ hz.2
 have inhabited {α:Type} {V:Set (α→ K)} (h:(MvPolynomial.vanishingIdeal K V).IsPrime):V.Nonempty:=by
   by_contra! e
   rw [e,MvPolynomial.vanishingIdeal_empty] at h;exact h.ne_top rfl
 obtain ⟨x₀,hx₀⟩:=inhabited p;obtain ⟨y₀,hy₀⟩:=inhabited q;change I.IsPrime
 refine ⟨fun e=>one_ne_zero ((map_one _).symm.trans ((mem 1).mp (e▸Submodule.mem_top) x₀ hx₀ y₀ hy₀)),?_⟩
 intro f g h
 by_cases hf:f∈I
 · exact Or.inl hf
 · right
   rw [mem] at hf ⊢
   push Not at hf
   obtain ⟨a,ha,b,hb,ab⟩:=hf;let atX (x:ι→ K):=MvPolynomial.aeval (R:=K) (Sum.elim (MvPolynomial.C∘x) (MvPolynomial.X (R:=K) (σ:=κ)));let atY (y:κ→ K):=MvPolynomial.aeval (R:=K) (Sum.elim (MvPolynomial.X (R:=K) (σ:=ι)) (MvPolynomial.C∘y))
   have evX (x:ι→ K) (y:κ→ K):(MvPolynomial.aeval y).comp (atX x)=MvPolynomial.aeval (Sum.elim x y):=by
     ext i; cases i <;> simp [atX]
   have evY (x:ι→ K) (y:κ→ K):(MvPolynomial.aeval x).comp (atY y)=MvPolynomial.aeval (Sum.elim x y):=by
     ext i; cases i <;> simp [atY]
   intro x hx y hy
   have prod:atY b f*atY y g∈MvPolynomial.vanishingIdeal K S:=by
     intro s hs;rw [map_mul]
     by_cases z:MvPolynomial.aeval s (atY b f)=0
     · rw [z,zero_mul]
     · have row:atX s f*atX s g∈MvPolynomial.vanishingIdeal K T:=by
         intro t ht
         exact (congrArg (fun e:MvPolynomial (ι ⊕ κ) K →ₐ[K] K=>e (f*g)) (evX s t)).trans
           ((mem (f*g)).mp h s hs t ht) |> fun e=>by simpa [AlgHom.comp_apply] using e
       have non:atX s f∉MvPolynomial.vanishingIdeal K T:=fun e=>z
         ((DFunLike.congr_fun (evY s b) f).trans ((DFunLike.congr_fun (evX s b) f).symm.trans (e b hb)))
       have gz:=(q.mem_or_mem row).resolve_left non
       rw [show MvPolynomial.aeval s (atY y g)=0 from (DFunLike.congr_fun (evY s y) g).trans
         ((DFunLike.congr_fun (evX s y) g).symm.trans (gz y hy)),mul_zero]
   have non:atY b f∉MvPolynomial.vanishingIdeal K S:=fun e=>ab
     ((DFunLike.congr_fun (evY a b) f).symm.trans (e a ha))
   exact (DFunLike.congr_fun (evY x y) g).symm.trans ((p.mem_or_mem prod).resolve_left non x hx)
lemma l4 [Infinite K] (w v:Perm n):(MvPolynomial.vanishingIdeal K {z:fT n→ K|let M:SW.Sq n K:=Function.curry (z∘Sum.inl)
     let N:SW.Sq n K:=Function.curry (z∘Sum.inr)
     (IsUnit M.det∧ce w M)∧(IsUnit N.det∧bC v N)}).IsPrime :=
 j4 _ _ (gg w) (j5 v)
lemma mixed_one_det (M:SW.Sq n R) (p:Perm n) (k:ℕ):(dV (M.submatrix p id) 1 k).det=plucker M k p:=by
 let c:=fun j:Fin n=>j.val< k
 rw [Matrix.twoBlockTriangular_det' _ c]
 · have eq:(dV (M.submatrix p id) 1 k).toSquareBlockProp (fun j=>¬ c j)=1:=by
     ext i j;simp [toSquareBlockProp,dV,show ¬ j.val.val< k from j.property,Matrix.one_apply,Subtype.ext_iff]
   rw [eq,det_one,mul_one];unfold plucker
   congr 1
   ext i j;simp [toSquareBlockProp,dV,show j.val.val< k from j.property]
 · intro i hi j hj
   have ne:i≠j:=fun e=>hj (e▸hi)
   simp [dV,show ¬ j.val< k from hj,ne]
lemma bP (M:SW.Sq n K) (hm:IsUnit M.det) (p:Perm n):(∀ k,plucker M k p≠0)↔∃ x:SW.aj n→ K,∃ A:SW.Sq n K,A.IsUpperTriangular∧IsUnit A.det∧M*A=a0 p x:=by
 constructor
 · intro h;let N:=M.submatrix p id
   have hn:IsUnit N.det:=by
     rw [show N=_ from rfl,det_permute];exact ((Equiv.Perm.sign p).isUnit.map (Int.castRingHom K)).mul hm
   have hd:IsUnit (aL N 1):=(cI _ _).mpr
     ⟨hn,fun j=>(mixed_one_det M p j.val)▸(h j.val).isUnit⟩
   let U:=cr N 1;let L:=cK N 1
   have eq:N*U=L:=by simpa [bR,U,L] using b9 N 1 hd
   have lu:L.IsLowerTriangular:=eB N 1;have du:IsUnit L.det:=(c1 N 1 hd).2.2.2.1
   have di:∀ i,IsUnit (L i i):=by
     simpa [det_of_isLowerTriangular L lu,Finset.prod_ne_zero_iff] using du
   let D:SW.Sq n K:=Matrix.diagonal fun i=>(L i i)⁻¹
   have da:IsUnit D.det:=by
     simpa [D,Matrix.det_diagonal,Finset.prod_ne_zero_iff] using fun i=>(di i).inv
   have mat:N*(U*D)=L*D:=by rw [← Matrix.mul_assoc,eq]
   let x:SW.aj n→ K:=fun e=>(L*D) e.val.2 e.val.1
   refine ⟨x,U*D,Matrix.BlockTriangular.mul (fun {i j} hij=>(cO N 1).2 i j hij)
     (Matrix.blockTriangular_diagonal _),?_,?_⟩
   · rw [det_mul,ff,one_mul];exact da
   · ext i j;have entry:=congrFun (congrFun mat (p.symm i)) j
     have e:(M*(U*D)) i j=(L*D) (p.symm i) j:=by
       simpa [Matrix.mul_apply,N] using entry
     rw [e];rcases lt_trichotomy j (p.symm i) with hj|hj|hj
     · simp [a0,hj,x]
     · subst j;simp [a0,D,(di _).ne_zero]
     · have z:L (p.symm i) j=0:=lu hj;simp [a0,hj.asymm,hj.ne,D,z]
 · rintro ⟨x,A,ua,_,e⟩ k z
   have eq:=bU M A ua k p;rw [e,cF,z,zero_mul] at eq;exact one_ne_zero eq
lemma flagChart_extract (M A:SW.Sq n K) (p:Perm n) (x:SW.aj n→ K) (ua:A.IsUpperTriangular) (eq:M*A=a0 p x) (e:SW.aj n):x e=plucker M (e.val.1.val+1) (p*Equiv.swap e.val.1 e.val.2) / plucker M (e.val.1.val+1) p:=by
 let k:=e.val.1.val+1;have pivot:=bU M A ua k p;have swap:=bU M A ua k (p*Equiv.swap e.val.1 e.val.2);rw [eq,cF] at pivot;rw [eq,eT _ _ e.property] at swap
 have nz:plucker M k p≠0:=by
   intro h;simp [h] at pivot
 apply (eq_div_iff nz).mpr;change x e*plucker M k p=_;rw [swap,mul_assoc,mul_comm _ (plucker M k p),← pivot,mul_one]
def f5 (K:Type) [Field K] (p v w:Perm n):Ideal (MvPolynomial (SW.aj n) K) :=
 MvPolynomial.vanishingIdeal K {x:SW.aj n→ K|av v w (a0 p x)}
lemma fs (p v w:Perm n):f5 K p v w=⊤↔¬ (a3 v p∧a3 p w):=by
 constructor
 · intro h hv;have mem:(1:MvPolynomial (SW.aj n) K)∈f5 K p v w:=h▸Submodule.mem_top;obtain ⟨x,hx⟩:=(ol (R:=K) p v w).mpr hv;exact one_ne_zero ((map_one _).symm.trans (mem x hx))
 · intro h
   have e:{x:SW.aj n→ K|av v w (a0 p x)}=∅ :=
     Set.eq_empty_iff_forall_notMem.mpr fun _ hx=>h (e5 hx)
   rw [f5,e,MvPolynomial.vanishingIdeal_empty]
abbrev jH (p:Perm n) (e:SW.aj n):Prop:=p e.val.2< p e.val.1
lemma iX (p:Perm n):Fintype.card {e:SW.aj n // jH p e}=inversionLength p:=by
 classical
 let e:{a:SW.aj n // jH p a} ≃ ↥(d3 p) :=
   { toFun:=fun a=>⟨a.val.val,(ci _ _).mpr ⟨a.val.property,a.property⟩⟩
     invFun:=fun a=>⟨⟨a.val,((ci _ _).mp a.property).1⟩,
       ((ci _ _).mp a.property).2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
 exact (Fintype.card_congr e).trans ((Fintype.card_coe (d3 p)).trans (bD p).symm)
lemma hX {K A D:Type} [Field K] [CommRing A] [CommRing D] [Algebra K A] [Algebra K D] [IsDomain D] (P:Ideal A) [P.IsPrime] (ψ:A →ₐ[K] D) (h:P≤ RingHom.ker ψ.toRingHom) (d:ℕ) (hd:Algebra.trdeg K (A⧸P)=d) (hψ:(d:Cardinal)≤ Algebra.trdeg K ψ.range):RingHom.ker ψ.toRingHom=P:=by
 let f:=Ideal.Quotient.liftₐ P ψ.rangeRestrict (fun x hx=>Subtype.ext (h hx))
 have hs:Function.Surjective f:=by
   intro z;obtain ⟨x,hx⟩:=ψ.rangeRestrict_surjective z;exact ⟨Ideal.Quotient.mk P x,hx⟩
 have inj:Function.Injective f:=by
   by_contra hn
   have lt:=GD.dR f hs hn (hd.trans_lt Cardinal.natCast_lt_aleph0);exact (not_lt_of_ge (hd.trans_le hψ)) lt
 apply le_antisymm _ h;intro x hx;apply Ideal.Quotient.eq_zero_iff_mem.mp;apply inj;rw [map_zero];exact Subtype.ext hx
lemma kz {S:Type} [CommRing S] (f:R →+* S) (F G:SW.Sq n R):f (aL F G)=aL (f.mapMatrix F) (f.mapMatrix G):=by
 have eq (k:ℕ):f.mapMatrix (dV F G k)=dV (f.mapMatrix F) (f.mapMatrix G) k:=by
   ext i j
   by_cases h:j.val< k <;> simp [dV,h]
 simp [aL,RingHom.map_det,eq]
abbrev aQ (n:ℕ):=SW.aj n ⊕ SW.aj n
def aa (u v w:Perm n) (G Y:SW.Sq n R):Prop :=
 SW.a9 G∧IsUnit Y.det∧av u w Y∧av v w (G*Y)
def cH (M N:SW.Sq n K):=(bR M⁻¹ N⁻¹)⁻¹
lemma hT {w v:Perm n} {M N:SW.Sq n K} (hm:IsUnit M.det) (hn:IsUnit N.det) (s:ce w M) (o:bC v N) (h:IsUnit (aL M⁻¹ N⁻¹)):let U:=cr M⁻¹ N⁻¹
   let L:=cK M⁻¹ N⁻¹;let Z:=cH M N
   IsUnit Z.det∧av v w Z∧SW.a9 U∧L.IsLowerTriangular∧IsUnit L.det ∧
     U*Z=M∧L*Z=N:=by
 let U:=cr M⁻¹ N⁻¹;let L:=cK M⁻¹ N⁻¹;obtain ⟨hh,u,l,hl,_,_⟩:=c1 M⁻¹ N⁻¹ h;have hu:IsUnit U.det:=ff M⁻¹ N⁻¹▸isUnit_one;let:=Matrix.invertibleOfIsUnitDet U hu;let:=Matrix.invertibleOfIsUnitDet L hl
 have a:cH M N=U⁻¹*M:=by
   rw [cH,bR,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ hm]
 have b:cH M N=L⁻¹*N:=by
   rw [cH,b9 _ _ h,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ hn]
 have ua:U.IsUpperTriangular:=fun {i j} hij=>u.2 i j hij
 exact ⟨Matrix.isUnit_nonsing_inv_det _ hh,
   ⟨a▸cj (Matrix.blockTriangular_inv_of_blockTriangular ua) s,
     b▸cv (Matrix.blockTriangular_inv_of_blockTriangular l) o⟩,u,l,hl,
   a▸U.mul_nonsing_inv_cancel_left M hu,b▸L.mul_nonsing_inv_cancel_left N hl⟩
lemma hO {w v:Perm n} {U L Z:SW.Sq n K} (u:SW.a9 U) (l:L.IsLowerTriangular) (hl:IsUnit L.det) (hz:IsUnit Z.det) (hzr:av v w Z):let M:=U*Z
   let N:=L*Z
   IsUnit M.det∧IsUnit N.det∧ce w M∧bC v N ∧
     IsUnit (aL M⁻¹ N⁻¹)∧cH M N=Z:=by
 have ua:U.IsUpperTriangular:=fun {i j} hij=>u.2 i j hij
 have hu:IsUnit U.det:=by rw [det_of_isUpperTriangular ua]; simp [u.1]
 have a:(U*Z)⁻¹*U=Z⁻¹:=by rw [Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
 have b:(L*Z)⁻¹*L=Z⁻¹:=by rw [Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hl,Matrix.mul_one]
 have openPair:=(d8 (U*Z)⁻¹ (L*Z)⁻¹).mpr
   ⟨Z⁻¹,U,L,Z.isUnit_nonsing_inv_det hz,ua,l,hu,hl,a,b⟩
 refine ⟨(det_mul U Z)▸hu.mul hz,(det_mul L Z)▸hl.mul hz,cj ua hzr.1,
   cv l hzr.2,openPair,?_⟩
 rw [cH,jj _ _ U L openPair u l (a.trans b.symm),a,
   Matrix.nonsing_inv_nonsing_inv _ hz]
lemma gp {u v w:Perm n} {G Y:SW.Sq n K} (h:aa u v w G Y):a3 u w∧a3 v w:=by
 have hg:G.det=1:=by
   rw [det_of_isUpperTriangular (fun {i j} hij=>h.1.2 i j hij)]
   simp [h.1.1]
 exact ⟨mu h.2.1 h.2.2.1,mu (by simpa [det_mul,hg] using h.2.1) h.2.2.2⟩
def a4 (K:Type) [Field K] (p u v w:Perm n):Ideal (MvPolynomial (aQ n) K) :=
 MvPolynomial.vanishingIdeal K {z:aQ n→ K|aa u v w
   (SW.a2 (z∘Sum.inl)) (a0 p (z∘Sum.inr))}
lemma b7 (p u v w:Perm n) (f:MvPolynomial (aQ n) K):f∈a4 K p u v w↔∀ a b:SW.aj n→ K,aa u v w (SW.a2 a) (a0 p b)→ MvPolynomial.aeval (Sum.elim a b) f=0:=by
 constructor
 · exact fun h a b hab=>h (Sum.elim a b) hab
 · intro h z hz
   have e:Sum.elim (z∘Sum.inl) (z∘Sum.inr)=z:=by funext i; cases i <;> rfl
   exact e▸h _ _ hz
def g5 (K:Type) [Field K] (u v w:Perm n):Ideal (MvPolynomial (SW.aj n) K) :=
 MvPolynomial.vanishingIdeal K
   {x:SW.aj n→ K|∃ G Y:SW.Sq n K,aa u v w G Y∧SW.entries G=x}
lemma gK (u v w:Perm n) (f:MvPolynomial (SW.aj n) K):f∈g5 K u v w↔∀ G Y:SW.Sq n K,SW.a9 G→ IsUnit Y.det→ av u w Y→ av v w (G*Y)→ MvPolynomial.aeval (SW.entries G) f=0:=by
 constructor
 · intro h G Y hg hy hu hv;exact h _ ⟨G,Y,⟨hg,hy,hu,hv⟩,rfl⟩
 · rintro h _ ⟨G,Y,⟨hg,hy,hu,hv⟩,rfl⟩
   exact h G Y hg hy hu hv
end
end OMA.S_arxiv_2608_17378.RI
namespace OMA.S_arxiv_2608_17378.RC
noncomputable section
open RI Matrix SW MvPolynomial
variable {ι κ K:Type} [Field K] {n:ℕ}
abbrev Pt (ι K:Type):=ι→ K
def cn (a:Pt ι K):Subalgebra K (Pt ι K→ K) where
 carrier:={f|∃ p q:MvPolynomial ι K,aeval a q≠0 ∧
   ∀ x,aeval x q≠0→ f x=aeval x p / aeval x q}
 algebraMap_mem' c:=⟨C c,1,by simp,by simp⟩
 mul_mem':=by
   rintro f g ⟨p,q,hq,F⟩ ⟨r,s,hs,G⟩
   refine ⟨p*r,q*s,by simpa using And.intro hq hs,?_⟩
   intro x h;rw [map_mul,mul_ne_zero_iff] at h;simp [F x h.1,G x h.2,div_mul_div_comm]
 add_mem':=by
   rintro f g ⟨p,q,hq,F⟩ ⟨r,s,hs,G⟩
   refine ⟨p*s+r*q,q*s,by simpa using And.intro hq hs,?_⟩
   intro x h;rw [map_mul,mul_ne_zero_iff] at h;simp only [Pi.add_apply,F x h.1,G x h.2,map_add,map_mul];rw [div_add_div _ _ h.1 h.2];ring
 zero_mem':=⟨0,1,by simp,by simp⟩
 one_mem':=⟨1,1,by simp,by simp⟩
lemma rS (a:Pt ι K) (j:ι):(fun x=>x j)∈cn a :=
 ⟨X j,1,by simp,by simp⟩
lemma su {a:Pt ι K} {f:Pt ι K→ K} (h:f∈cn a) (nz:f a≠0):(fun x=>(f x)⁻¹)∈cn a:=by
 obtain ⟨p,q,hq,F⟩:=h
 have hp:aeval a p≠0:=by
   intro z;simp [F a hq,z] at nz
 refine ⟨q*q,p*q,by simpa using And.intro hp hq,?_⟩
 intro x h;rw [map_mul,mul_ne_zero_iff] at h;simp only [F x h.2,map_mul,inv_div];field_simp [h.1,h.2]
lemma sD {a:Pt ι K} {f:Pt ι K→ K} (h:f∈cn a) (nz:f a≠0):∃ p:MvPolynomial ι K,aeval a p≠0∧∀ x,aeval x p≠0→ f x≠0:=by
 obtain ⟨p,q,hq,F⟩:=h;rw [F a hq,div_ne_zero_iff] at nz
 refine ⟨p*q,by simpa using nz,?_⟩
 intro x h;rw [map_mul,mul_ne_zero_iff] at h;exact F x h.2▸div_ne_zero h.1 h.2
def rR (a x:Pt ι K):cn a →ₐ[K] K :=
 (Pi.evalAlgHom K (fun _:Pt ι K=>K) x).comp (cn a).val
lemma sE {a:Pt ι K} {v:Pt ι K→ κ→ K} (h:∀ i,(fun x=>v x i)∈cn a) (p:MvPolynomial κ K):(fun x=>aeval (v x) p)∈cn a:=by
 let V (i:κ):cn a:=⟨_,h i⟩
 have e (x:Pt ι K):(rR a x).comp (aeval V)=aeval (v x):=by
   ext i;simp [V,rR]
 convert (aeval V p).property using 1
 funext x
 exact (DFunLike.congr_fun (e x) p).symm
abbrev dW {n:ℕ} (a:Pt ι K) (M:Pt ι K→ Sq n K) :=
 ∀ i j,(fun x=>M x i j)∈cn a
section
variable {a:Pt ι K} {M N:Pt ι K→ Sq n K}
def ft (h:dW a M):Sq n (cn a):=fun i j=>⟨_,h i j⟩
lemma rU (m:dW a M) (l:dW a N):dW a (fun x=>M x*N x):=by
 intro i j
 convert ((ft m*ft l) i j).property using 1
 funext x;exact ((rR a x).toRingHom.map_matrix_mul (ft m) (ft l) i j).symm
lemma sH (m:dW a M):(fun x=>(M x).det)∈cn a:=by
 convert (ft m).det.property using 1
 funext x;exact ((rR a x).toRingHom.map_det (ft m)).symm
lemma fS (m:dW a M) (nz:IsUnit (M a).det):dW a (fun x=>(M x)⁻¹):=by
 intro i j
 have adj:(fun x=>(M x).adjugate i j)∈cn a:=by
   convert ((ft m).adjugate i j).property using 1
   funext x;exact (congrFun (congrFun ((rR a x).toRingHom.map_adjugate (ft m)) i) j).symm
 convert (cn a).mul_mem (su (sH m) nz.ne_zero) adj using 1
 funext x;simp [Matrix.inv_def,Ring.inverse_eq_inv]
lemma sA (m:dW a M) (l:dW a N) (k:ℕ):dW a (fun x=>dV (M x) (N x) k):=by
 intro i j
 by_cases h:j.val< k <;> simp only [dV,h,↓reduceIte]
 · exact m i j
 · exact l i j
lemma rj (m:dW a M) (l:dW a N):(fun x=>aL (M x) (N x))∈cn a:=by
 convert (aL (ft m) (ft l)).property using 1
 funext x;exact (kz (rR a x).toRingHom (ft m) (ft l)).symm
lemma ri (m:dW a M) (l:dW a N) (hm:IsUnit (M a).det) (hn:IsUnit (N a).det) (good:IsUnit (aL (M a)⁻¹ (N a)⁻¹)):dW a (fun x=>cH (M x) (N x)):=by
 have F:=fS m hm;have G:=fS l hn;apply fS
 · apply rU F;intro i j;have coeff:=rU (fS (sA F G j.val) (((cI _ _).mp good).2 j)) F;apply (cn a).sub_mem ((cn a).algebraMap_mem ((1:Sq n K) i j))
   by_cases h:i< j
   · simpa only [of_apply,h,↓reduceIte,jK] using coeff i j
   · simp [of_apply,h];exact (cn a).zero_mem
 · rw [lJ];exact (M a).isUnit_nonsing_inv_det hm
lemma ob (m:dW a M) (k:ℕ) (p:Perm n):(fun x=>plucker (M x) k p)∈cn a:=by
 convert (plucker (ft m) k p).property using 1
 funext x
 exact ((rR a x).toRingHom.map_det ((ft m).submatrix (fun i:c9 n k=>p i.val) Subtype.val)).symm
end
def ratios (p:Perm n) (M:Sq n K) (e:aj n) :=
 plucker M (e.val.1.val+1) (p*Equiv.swap e.val.1 e.val.2) / plucker M (e.val.1.val+1) p
lemma r4 (p:Perm n) (x:aj n→ K):ratios p (a0 p x)=x:=by funext e;simp [ratios,eT _ _ e.property,cF]
lemma flagChart_det {R:Type} [CommRing R] (p:Perm n) (x:aj n→ R):IsUnit (a0 p x).det:=by
 let L:=(a0 p x).submatrix p id
 have hl:L.IsLowerTriangular:=by
   intro i j h;have hij:i< j:=h;simp [L,a0,hij.ne,hij.asymm]
 have d:L.det=1:=by rw [det_of_isLowerTriangular L hl]; simp [L,a0]
 have u:IsUnit L.det:=d▸isUnit_one;rw [show L.det=_ from det_permute p (a0 p x),IsUnit.mul_iff] at u;exact u.2
lemma plucker_large {M:Sq n K} {k:ℕ} (h:n≤ k) (p:Perm n) (hm:IsUnit M.det):plucker M k p≠0:=by
 let e:c9 n k ≃ Fin n:=⟨Subtype.val,fun i=>⟨i,lt_of_lt_of_le i.isLt h⟩,fun _=>rfl,fun _=>rfl⟩
 change ((M.submatrix p id).submatrix e e).det≠0;rw [det_submatrix_equiv_self,det_permute];exact (((Equiv.Perm.sign p).isUnit.map (Int.castRingHom K)).mul hm).ne_zero
def sG (t:fT n→ K):Sq n K:=Function.curry (t∘Sum.inl)
def sF (t:fT n→ K):Sq n K:=Function.curry (t∘Sum.inr)
def sI (w v:Perm n):Set (fT n→ K) :=
 {t|(IsUnit (sG t).det∧ce w (sG t))∧(IsUnit (sF t).det∧bC v (sF t))}
abbrev gw (n:ℕ):=fT n ⊕ bT n
def qH (t:gw n→ K):=sG (t∘Sum.inl)
def nA (t:gw n→ K):=sF (t∘Sum.inl)
def o6 (t:gw n→ K):Sq n K:=Function.curry (t∘Sum.inr)
def source (t:gw n→ K):=cH (qH t) (nA t)
def rel (t:gw n→ K):=o6 t*(source t)⁻¹
def gP (t:gw n→ K):=cH 1 (rel t)
def kn (u v w:Perm n):Set (gw n→ K) :=
 {t|t∘Sum.inl∈sI w u∧IsUnit (o6 t).det∧bC v (o6 t)}
lemma qn [Infinite K] (u v w:Perm n):(vanishingIdeal K (kn (K:=K) u v w)).IsPrime :=
 j4 _ _ (l4 w u) (j5 v)
lemma dT {G:Sq n K} (h:a9 G):IsUnit G.det:=by
 rw [det_of_isUpperTriangular (fun {i j} hij=>h.2 i j hij)]
 simp [h.1]
lemma kw {D G:Sq n K} (l:D.IsLowerTriangular) (d:IsUnit D.det) (u:a9 G):IsUnit (aL (1:Sq n K)⁻¹ (D*G)⁻¹)∧cH 1 (D*G)=G:=by
 have du:=dT u
 have e:(1:Sq n K)⁻¹*G⁻¹=(D*G)⁻¹*D:=by
   simp [Matrix.mul_inv_rev,mul_assoc,Matrix.nonsing_inv_mul _ d]
 have h:=(d8 (1:Sq n K)⁻¹ (D*G)⁻¹).mpr ⟨G⁻¹,G⁻¹,D,G.isUnit_nonsing_inv_det du,
   fun {i j} hij=>u.inv.2 i j hij,l,G.isUnit_nonsing_inv_det du,d,by simp,by simpa using e.symm⟩
 have a:=jj _ _ _ _ h u.inv l e
 refine ⟨h,?_⟩
 rw [cH,a];simp [nonsing_inv_nonsing_inv _ du]
def kK (p:Perm n) (t:gw n→ K):aQ n→ K :=
 Sum.elim (entries (gP t)) (ratios p (source t))
def lV (p:Perm n) (f:MvPolynomial (aQ n) K) (t:gw n→ K) :=
 aL (qH t)⁻¹ (nA t)⁻¹*aL (1:Sq n K)⁻¹ (rel t)⁻¹ *
   (∏ j:Fin n,plucker (source t) j.val p)*aeval (kK p t) f
lemma s0 {a:gw n→ K} {u v w p:Perm n} {f:MvPolynomial (aQ n) K} (ht:a∈kn u v w) (g:IsUnit (aL (qH a)⁻¹ (nA a)⁻¹)) (h:IsUnit (aL (1:Sq n K)⁻¹ (rel a)⁻¹)) (piv:∀ k,plucker (source a) k p≠0):lV p f∈cn a:=by
 have F:dW a qH:=fun i j=>rS a (Sum.inl (Sum.inl (i,j)))
 have G:dW a nA:=fun i j=>rS a (Sum.inl (Sum.inr (i,j)))
 have T:dW a o6:=fun i j=>rS a (Sum.inr (i,j))
 have J:dW a source:=ri F G ht.1.1.1 ht.1.2.1 g;have d:=(hT ht.1.1.1 ht.1.2.1 ht.1.1.2 ht.1.2.2 g).1;have B:dW a rel:=rU T (fS J d)
 have bd:IsUnit (rel a).det:=by rw [rel,det_mul]; exact ht.2.1.mul ((source a).isUnit_nonsing_inv_det d)
 have O:dW a (fun _=>(1:Sq n K)):=fun i j=>(cn a).algebraMap_mem _
 have od:IsUnit (1:Sq n K).det:=by simp
 have U:dW a gP:=ri O B od bd h;apply (cn a).mul_mem
 · apply (cn a).mul_mem
   · exact (cn a).mul_mem (rj (fS F ht.1.1.1) (fS G ht.1.2.1))
       (rj (fS O od) (fS B bd))
   · have hp:=(cn a).prod_mem (t:=Finset.univ) (f:=fun (j:Fin n) x=>plucker (source x) j.val p)
       (fun j _=>ob J j.val p)
     convert hp using 1
     funext x;rw [Finset.prod_apply]
 · apply sE _ f
   rintro (e|e)
   · exact U e.val.1 e.val.2
   · simp only [kK,Sum.elim_inr,ratios,div_eq_mul_inv];exact (cn a).mul_mem (ob J _ _) (su (ob J _ _) (piv _))
lemma mN {t:gw n→ K} {u v w:Perm n} (ht:t∈kn u v w) (g:IsUnit (aL (qH t)⁻¹ (nA t)⁻¹)) (h:IsUnit (aL (1:Sq n K)⁻¹ (rel t)⁻¹)):aa u v w (gP t) (source t):=by
 obtain ⟨d,r,_⟩:=hT ht.1.1.1 ht.1.2.1 ht.1.1.2 ht.1.2.2 g;let L:=cK (1:Sq n K)⁻¹ (rel t)⁻¹;have a:=b9 _ _ h;have dl:IsUnit L.det:=(c1 _ _ h).2.2.2.1;let:=invertibleOfIsUnitDet L dl
 have b:gP t=L⁻¹*rel t:=by
   have bd:IsUnit (rel t).det:=by rw [rel,det_mul]; exact ht.2.1.mul ((source t).isUnit_nonsing_inv_det d)
   simp only [gP,cH,a,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ bd,L]
 have gu:a9 (gP t):=by
   simpa [gP,cH,bR] using (cO (1:Sq n K) (rel t)⁻¹).inv
 have eq:gP t*source t=L⁻¹*o6 t:=by
   rw [b,rel,mul_assoc,(source t).nonsing_inv_mul_cancel_right (o6 t) d]
 refine ⟨gu,d,r,cj (fun {i j} hij=>gu.2 i j hij) r.1,?_⟩
 rw [eq];exact cv (blockTriangular_inv_of_blockTriangular (eB _ _)) ht.2.2
lemma la {u v w p:Perm n} {t:gw n→ K} {f:MvPolynomial (aQ n) K} (ht:t∈kn u v w) (ne:lV p f t≠0):∃ A:Sq n K,A.IsUpperTriangular∧IsUnit A.det∧source t*A=a0 p (ratios p (source t)):=by
 obtain ⟨⟨⟨g,b⟩,pivot⟩,_⟩:=(mul_ne_zero_iff.mp ne).imp_left
   (fun h=>(mul_ne_zero_iff.mp h).imp_left mul_ne_zero_iff.mp)
 have d:=(mN ht g.isUnit b.isUnit).2.1
 obtain ⟨x,A,ua,da,eq⟩:=(bP _ d p).mp (fun k=>by
   by_cases h:k< n
   · exact Finset.prod_ne_zero_iff.mp pivot ⟨k,h⟩ (Finset.mem_univ _)
   · exact plucker_large (Nat.le_of_not_gt h) p d)
 have e:x=ratios p (source t):=funext (flagChart_extract _ A p x ua eq);exact ⟨A,ua,da,e▸eq⟩
lemma fA {p u v w:Perm n} {t:gw n→ K} {f:MvPolynomial (aQ n) K} (ht:t∈kn u v w) (ne:lV p f t≠0):aa u v w (a2 (kK p t∘Sum.inl)) (a0 p (kK p t∘Sum.inr))∧aeval (kK p t) f≠0:=by
 obtain ⟨⟨⟨g,b⟩,pivot⟩,nz⟩:=(mul_ne_zero_iff.mp ne).imp_left
   (fun h=>(mul_ne_zero_iff.mp h).imp_left mul_ne_zero_iff.mp)
 have inc:=mN ht g.isUnit b.isUnit;obtain ⟨A,ua,da,eq⟩:=la ht ne
 refine ⟨?_,nz⟩
 change aa u v w (a2 (entries (gP t))) (a0 p (ratios p (source t)));rw [aG _ inc.1,← eq]
 exact ⟨inc.1,(det_mul (source t) A)▸inc.2.1.mul da,(ae _ _ ua da u w).mpr inc.2.2.1,
   (mul_assoc (gP t) (source t) A)▸(ae _ _ ua da v w).mpr inc.2.2.2⟩
lemma ro {p u v w:Perm n} {f:MvPolynomial (aQ n) K} (hf:f∉a4 K p u v w):∃ q:MvPolynomial (gw n) K,q∉vanishingIdeal K (kn (K:=K) u v w) ∧
     ∀ t,aeval t q≠0→ lV p f t≠0:=by
 classical
 rw [b7] at hf
 push Not at hf
 obtain ⟨a,b,inc,nz⟩:=hf;let G:=a2 a;let Z:=a0 p b;let t:gw n→ K:=Sum.elim (Sum.elim (Function.uncurry Z) (Function.uncurry Z)) (Function.uncurry (G*Z));have r:o6 t=G*Z:=rfl
 have oneU:a9 (1:Sq n K):=⟨by simp,fun _ _ h=>Matrix.one_apply_ne' h.ne⟩
 have recon:=hO oneU (Matrix.blockTriangular_one (b:=OrderDual.toDual))
   (show IsUnit (1:Sq n K).det by simp) inc.2.1 inc.2.2.1
 simp only [one_mul] at recon;have d:IsUnit (aL (qH t)⁻¹ (nA t)⁻¹):=recon.2.2.2.2.1;have eq:source t=Z:=recon.2.2.2.2.2
 have gr:=kw (D:=(1:Sq n K)) Matrix.blockTriangular_one (by simp) inc.1
 simp only [one_mul] at gr
 have he:rel t=G:=by rw [rel,r,eq,Z.mul_nonsing_inv_cancel_right _ inc.2.1]
 have h:IsUnit (aL (1:Sq n K)⁻¹ (rel t)⁻¹):=he▸gr.1
 have ge:gP t=G:=by rw [gP,he]; exact gr.2
 have ht:t∈kn u v w:=⟨⟨⟨inc.2.1,inc.2.2.1.1⟩,⟨inc.2.1,inc.2.2.1.2⟩⟩,
   by rw [r,det_mul]; exact (dT inc.1).mul inc.2.1,inc.2.2.2.2⟩
 have piv (k:ℕ):plucker (source t) k p≠0:=by rw [eq,cF]; exact one_ne_zero
 have coord:kK p t=Sum.elim a b:=by
   funext j
   cases j with
  |inl e=>simp [kK,ge,G,entries,a2,e.property]
  |inr e=>simp [kK,eq,Z,r4]
 have ne:lV p f t≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero d.ne_zero h.ne_zero)
   (Finset.prod_ne_zero_iff.mpr (fun j _=>piv j.val))) (coord▸nz)
 obtain ⟨q,hq,H⟩:=sD (s0 ht d h piv) ne
 exact ⟨q,fun mem=>hq (mem t ht),H⟩
lemma gU [Infinite K] {p b u v w:Perm n} {f g:MvPolynomial (aQ n) K} (hf:f∉a4 K p u v w) (hg:g∉a4 K b u v w):∃ t∈kn (K:=K) u v w,lV p f t≠0∧lV b g t≠0:=by
 classical
 obtain ⟨a,ha,A⟩:=ro hf;obtain ⟨c,hc,C⟩:=ro hg
 by_contra! contra
 exact ((qn (K:=K) u v w).mem_or_mem (x:=a) (y:=c) (by
   intro t ht;rw [map_mul]
   by_contra ne
   obtain ⟨m,l⟩:=mul_ne_zero_iff.mp ne
   exact C t l (contra t ht (A t m)))).elim ha hc
lemma bZ [Infinite K] {p u v w:Perm n} (meeting:a4 K p u v w≠⊤):(a4 K p u v w).IsPrime:=by
 classical
 refine ⟨meeting,?_⟩
 intro f g h
 by_contra! contra
 obtain ⟨t,ht,F,G⟩:=gU contra.1 contra.2;obtain ⟨point,nf⟩:=fA ht F;exact (mul_ne_zero nf (fA ht G).2) ((map_mul _ _ _).symm.trans (h _ point))
lemma pk (p q:Perm n) {k:ℕ} (h:n≤ k) (r:ℕ):ag p k r=ag q k r:=by
 have b (i:Fin n):i.val< k:=lt_of_lt_of_le i.isLt h;simp only [ag,b,true_and]
 exact (Equiv.sum_comp p (fun i:Fin n=>if i.val< r then (1:ℤ) else 0)).trans
   (Equiv.sum_comp q (fun i:Fin n=>if i.val< r then (1:ℤ) else 0)).symm
lemma minor_eq {k:ℕ} (h:k≤ n) (M:Sq n K) (q:Perm n):a8 M h (fun i=>q (Fin.castLE h i))=plucker M k q:=by
 let e:Fin k ≃ c9 n k:=⟨fun i=>⟨Fin.castLE h i,i.isLt⟩,
   fun j=>⟨j.val.val,j.property⟩,fun _=>rfl,fun _=>rfl⟩
 exact det_submatrix_equiv_self e (M.submatrix (fun j:c9 n k=>q j.val) Subtype.val)
lemma bm (u w:Perm n) (M:Sq n K):av u w M↔ M∈c3 u w:=by
 constructor
 · intro hm;have both (k:ℕ) (h:k≤ n) (I:Fin k→ Fin n) (nz:a8 M h I≠0) (r:ℕ) :
       ag w k r≤ cd I r∧cd I r≤ ag u k r:=by
     have inj:Function.Injective I:=by
       intro i j eq
       by_contra ne
       exact nz (det_zero_of_row_eq ne (funext fun _=>by simp [eq]))
     obtain ⟨q,hq⟩:=Equiv.Perm.exists_extending_pair (Fin.castLE h) I (Fin.castLE_injective _) inj
     have e:(fun i=>q (Fin.castLE h i))=I:=funext hq
     rw [← e,minor_eq] at nz;rw [← e,bA];exact ⟨hm.1 k q nz r,hm.2 k q nz r⟩
   exact ⟨fun k h I z r=>(both k h I z r).1,fun k h I z r=>(both k h I z r).2⟩
 · intro hm;have both (k:ℕ) (q:Perm n) (nz:plucker M k q≠0) (r:ℕ) :
       ag w k r≤ ag q k r∧ag q k r≤ ag u k r:=by
     by_cases h:k≤ n
     · rw [← minor_eq h] at nz
       simpa only [bA] using And.intro (hm.1 k h _ nz r) (hm.2 k h _ nz r)
     · exact ⟨(pk w q (by omega) r).le,(pk q u (by omega) r).le⟩
   exact ⟨fun k q z r=>(both k q z r).1,fun k q z r=>(both k q z r).2⟩
lemma ga (u v w:Perm n) (G:Sq n ℚ):G∈cz u v w↔∃ Y,aa u v w G Y:=by
 constructor
 · rintro ⟨g,Y,d,a,b⟩
   exact ⟨Y,g,d.isUnit,(bm _ _ _).mpr a,(bm _ _ _).mpr b⟩
 · rintro ⟨Y,g,d,a,b⟩
   exact ⟨g,Y,d.ne_zero,(bm _ _ _).mp a,(bm _ _ _).mp b⟩
lemma map_plucker {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (M:Sq n R) (k:ℕ) (p:Perm n):plucker (f.mapMatrix M) k p=f (plucker M k p) :=
 (f.map_det (M.submatrix (fun j:c9 n k=>p j.val) Subtype.val)).symm
lemma iA {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) {M:Sq n R} {v w:Perm n} (h:av v w M):av v w (f.mapMatrix M):=by
 have ne (k:ℕ) (p:Perm n) (nz:plucker (f.mapMatrix M) k p≠0):plucker M k p≠0:=by
   intro z
   exact nz (by rw [map_plucker,z,map_zero])
 exact ⟨fun k p hn=>h.1 k p (ne k p hn),fun k p hn=>h.2 k p (ne k p hn)⟩
lemma oA {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (inj:Function.Injective f) {M:Sq n R} {v w:Perm n} (h:av v w (f.mapMatrix M)):av v w M:=by
 have ne (k:ℕ) (p:Perm n) (nz:plucker M k p≠0):plucker (f.mapMatrix M) k p≠0:=by
   rw [map_plucker];exact (map_ne_zero_iff f inj).mpr nz
 exact ⟨fun k p hn=>h.1 k p (ne k p hn),fun k p hn=>h.2 k p (ne k p hn)⟩
lemma mapChart {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (p:Perm n) (x:aj n→ R):f.mapMatrix (a0 p x)=a0 p (f∘x):=by
 ext i j
 by_cases a:j< p.symm i <;> by_cases b:p.symm i=j <;> simp [a0,a,b]
lemma mapUpper {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (x:aj n→ R):f.mapMatrix (a2 x)=a2 (f∘x):=by
 ext i j;rcases lt_trichotomy i j with h|h|h
 · simp [a2,h]
 · subst j; simp [a2]
 · simp [a2,h.asymm,h.ne']
lemma gG {R:Type} [CommRing R] (a:aj n→ R):a9 (a2 a):=⟨by simp [a2],
     fun _ _ h=>by simp [a2,h.asymm,h.ne']⟩
lemma fN {d:ℕ} {u v w p:Perm n} {c:aQ n→ a1 d} (generic:aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr))):a4 ℚ p u v w≤ RingHom.ker (aeval (R:=ℚ) c).toRingHom:=by
 let ψ:=aeval (R:=ℚ) c;let V (j:aQ n):=ψ.rangeRestrict (X j);let G:=a2 (V∘Sum.inl);let Y:=a0 p (V∘Sum.inr);let inc:=ψ.range.val.toRingHom
 have vc (j:aQ n):inc (V j)=c j:=by simp [inc,V,ψ]
 have ge:inc.mapMatrix G=a2 (c∘Sum.inl):=by
   dsimp only [G]; rw [mapUpper]; congr 1; funext j; exact vc _
 have ye:inc.mapMatrix Y=a0 p (c∘Sum.inr):=by
   dsimp only [Y]; rw [mapChart]; congr 1; funext j; exact vc _
 have sr:av u w Y:=oA inc Subtype.val_injective (ye▸generic.2.2.1)
 have tr:av v w (G*Y):=oA inc Subtype.val_injective (by
   rw [map_mul,ge,ye]; exact generic.2.2.2)
 intro f hf;change ψ f=0
 by_contra nf
 obtain ⟨η,nz⟩:=fK ψ f nf;let b:=η∘V
 have point:aa u v w (a2 (b∘Sum.inl)) (a0 p (b∘Sum.inr)):=by
   refine ⟨gG _,flagChart_det _ _,?_,?_⟩
   · exact (mapChart η.toRingHom p _▸iA η.toRingHom sr)
   · have h:=iA η.toRingHom tr
     rwa [map_mul,mapUpper,mapChart] at h
 have comp:η.comp ψ.rangeRestrict=aeval b:=by ext j; simp [b,V]
 exact nz ((DFunLike.congr_fun comp f).trans (hf b point))
lemma genericFlag {v w:Perm n} (hv:a3 v w) (d k:ℕ) (budget:k+(inversionLength w - inversionLength v)≤ d):let A:=(al (d:=d) (ap v (ar w)) k).1
   av v w ((c0 w A).submatrix id w):=by
 dsimp only;obtain ⟨B,hb,bd,e⟩:=cT (bV hv d k budget);exact (ae _ _ hb bd.isUnit _ _).mp
   (e▸(bm _ _ _).mpr (dC hv d k budget))
lemma canonical {v w:Perm n} (hv:a3 v w) (d k:ℕ) (budget:k+(inversionLength w - inversionLength v)≤ d):let A:=(al (d:=d) (ap v (ar w)) k).1
   let V:=(c0 w A).submatrix id w
   V=a0 w (fun e=>V (w e.val.2) e.val.1):=by
 obtain ⟨C,B,hc,hB,det,eq⟩:=bV hv d k budget;dsimp only;rw [eq,bY hc hB det];ext i j;obtain ⟨l,rfl⟩:=w.surjective i;rcases lt_trichotomy j l with h|h|h
 · simp [a0,h]
 · subst l; simp [a0,hc.1]
 · simp [a0,h.asymm,h.ne,hc.2.2 _ _ h]
lemma genericData {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):∃ b:aj n→ a1 (af u v w),aa u v w (aE u v w) (a0 w b)∧∃ x D,(aH u v w).submatrix id w=a0 w x∧D.IsUpperTriangular∧IsUnit D.det∧aE u v w*a0 w b=a0 w x*D:=by
 let d:=af u v w;let A:=al (d:=d) (ap v (ar w)) 0;let B:=al (d:=d) (ap u (ar w)) A.2;let V:=c0 w A.1;let U:=c0 w B.1;let H:=aF d w B.2;have count:B.2+ck w=d:=cw hu hv;have e1:A.2=0+(inversionLength w - inversionLength v):=aM hv 0;have e2:B.2=A.2+(inversionLength w - inversionLength u):=aM hu A.2
 have bu:A.2+(inversionLength w - inversionLength u)≤ d:=by omega
 have bv:0+(inversionLength w - inversionLength v)≤ d:=by omega
 let Y:=U.submatrix id w
 let b:=fun (e:aj n)=>Y (w e.val.2) e.val.1
 have yb:Y=a0 w b:=canonical hu d A.2 bu;have unit:=dA hu d A.2 bu
 have z:aE u v w*Y=V.submatrix id w*H.submatrix w w:=by
   change (V*H*U⁻¹)*U.submatrix id w=_;rw [Matrix.submatrix_mul_equiv]
   have eq:=congrArg (fun M:Sq n (a1 d)=>M.submatrix id w)
     (U.nonsing_inv_mul_cancel_right (V*H) (dT unit))
   exact (Matrix.submatrix_mul_equiv (V*H*U⁻¹) U id (Equiv.refl _) w).trans eq
 have hU:a9 (H.submatrix w w):=by
   refine ⟨fun i=>(cm d w B.2).1 _,?_⟩
   intro i j h;change aF d w B.2 (w i) (w j)=0;rw [SD.bL];simp [SD.bO,w.injective.ne h.ne',h.asymm]
 have can:=canonical hv d 0 bv
 refine ⟨b,⟨c7 hu hv,flagChart_det _ _,yb▸genericFlag hu d A.2 bu,?_⟩,
   _,H.submatrix w w,can,fun {i j} hij=>hU.2 i j hij,dT hU,?_⟩
 · rw [← yb,z]
   exact (ae _ _ (fun {i j} hij=>hU.2 i j hij) (dT hU) v w).mpr
     (genericFlag hv d 0 bv)
 · rw [← yb,z]; exact congrArg (fun M=>M*H.submatrix w w) can
lemma pf (p u w:Perm n):(a4 K p u u w).comap (rename Sum.inr).toRingHom=f5 K p u w:=by
 ext f;change rename Sum.inr f∈a4 K p u u w↔ _;rw [b7];constructor
 · intro h x hx
   let a:aj n→ K:=fun _=>0
   have e:a2 a=1:=by ext i j; simp [a,a2,one_apply]; exact fun h=>h.ne
   have z:=h a x ⟨gG _,flagChart_det _ _,hx,by rw [e,one_mul]; exact hx⟩
   rw [MvPolynomial.aeval_rename] at z;exact z
 · intro h x y pt;rw [MvPolynomial.aeval_rename];exact h y pt.2.2.1
lemma s6 (w:Perm n) (x:aj n→ K) (h:ce w (a0 w x)):a9 ((a0 w x).submatrix id w.symm):=by
 constructor
 · intro i;simp [a0]
 · intro i j hij;change a0 w x i (w.symm j)=0
   by_cases e:w.symm j< w.symm i
   · have z:=(jX w x).mp h ⟨(_,_),e⟩ (by simpa using hij)
     simp [a0,e,z]
   · simp [a0,e,hij.ne']
lemma lr [Infinite K] {u v w p:Perm n} (uw:a3 u w) (vw:a3 v w) {f:MvPolynomial (aj n) K} (nf:f∉f5 K p u w):rename Sum.inr f∉a4 K p u v w:=by
 have hw:(1:MvPolynomial (aj n) K)∉f5 K w u w:=by
   intro h;exact (fs _ _ _).mp ((Ideal.eq_top_iff_one _).mpr h) ⟨uw,a3.refl _⟩
 rw [← pf p u w] at nf;have mp:rename Sum.inr f∉a4 K p u u w:=nf
 have mw:(1:MvPolynomial (aQ n) K)∉a4 K w u u w:=by
   rw [← pf w u w] at hw
   simpa [Ideal.mem_comap] using hw
 obtain ⟨t,ht,F,W⟩:=gU mp mw;obtain ⟨A,ua,da,ea⟩:=la ht F;obtain ⟨B,ub,db,eb⟩:=la ht W;let L:=(a0 w (ratios w (source t))).submatrix id w.symm;have ul:a9 L:=s6 _ _ (fA ht W).1.2.2.1.1
 let P:=a0 w (fun _=>(0:K))
 have lp:L*P=a0 w (ratios w (source t)):=by
   have ep:P=permMat w:=by
     ext i j;simp only [P,a0,permMat]
     split_ifs <;> simp_all [Equiv.symm_apply_eq]
   rw [ep];ext i j;simp [L,mul_apply,permMat]
 have target:av v w (L⁻¹*source t):=by
   apply (ae _ B ub db v w).mp;rw [mul_assoc,eb,← lp,L.nonsing_inv_mul_cancel_left P (dT ul)];exact (ik w v w).mpr ⟨vw,a3.refl _⟩
 intro mem
 have e:L⁻¹*a0 p (ratios p (source t))=(L⁻¹*source t)*A:=by rw [← ea,mul_assoc]
 have pt:aa u v w L⁻¹ (a0 p (ratios p (source t))):=⟨ul.inv,flagChart_det _ _,
   (fA ht F).1.2.2.1,e▸(ae _ _ ua da _ _).mpr target⟩
 have z:=(b7 _ _ _ _ _).mp mem (entries L⁻¹) _ (by
   rw [aG _ ul.inv]; exact pt)
 rw [MvPolynomial.aeval_rename] at z;have nonzero:=(fA ht F).2;rw [MvPolynomial.aeval_rename] at nonzero;exact nonzero z
lemma gJ [Infinite K] {u v w p:Perm n} (uw:a3 u w) (vw:a3 v w):(a4 K p u v w).comap (rename Sum.inr).toRingHom=f5 K p u w:=by
 ext f;change rename Sum.inr f∈a4 K p u v w↔ _;constructor
 · exact fun h=>of_not_not fun hn=>lr uw vw hn h
 · intro h;rw [b7];intro x y inc;rw [MvPolynomial.aeval_rename];exact h y inc.2.2.1
lemma iF {G Y:Sq n K} {u v w:Perm n} (inc:aa u v w G Y):∃ p x,aa u v w G (a0 p x):=by
 obtain ⟨p,x,A,ua,da,eq,_⟩:=d7 1 Y inc.2.1
 refine ⟨p,x,inc.1,flagChart_det _ _,eq▸(ae _ _ ua da _ _).mpr inc.2.2.1,?_⟩
 rw [← eq,← mul_assoc];exact (ae _ _ ua da _ _).mpr inc.2.2.2
lemma oH [Infinite K] {u v w p:Perm n} (meeting:a4 K p u v w≠⊤):(a4 K p u v w).comap (rename Sum.inl).toRingHom=g5 K u v w:=by
 ext f;change rename Sum.inl f∈a4 K p u v w↔ _;rw [gK];constructor
 · intro h G Y ug dy a b
   classical
   by_contra nz
   obtain ⟨q,x,pt⟩:=iF (show aa u v w G Y from ⟨ug,dy,a,b⟩)
   have nf:rename Sum.inl f∉a4 K q u v w:=by
     intro z
     have e:=(b7 _ _ _ _ _).mp z (entries G) x (by
       rw [aG _ ug]; exact pt)
     rw [MvPolynomial.aeval_rename] at e;exact nz e
   obtain ⟨t,ht,F,P⟩:=gU nf (show (1:MvPolynomial (aQ n) K)∉a4 K p u v w
     from fun he=>meeting ((Ideal.eq_top_iff_one _).mpr he))
   have z:=h (kK p t) (fA ht P).1;have ne:=(fA ht F).2;rw [MvPolynomial.aeval_rename] at ne z;exact ne z
 · intro h;rw [b7];intro a b pt;rw [MvPolynomial.aeval_rename];have z:=h _ _ pt.1 pt.2.1 pt.2.2.1 pt.2.2.2
   have eq:entries (a2 a)=a:=funext (fun j=>by simp [entries,a2,j.2])
   rw [eq] at z;exact z
lemma jM {p:Perm n} {x:aj n→ K} (h:bC p (a0 p x)) {i j:Fin n} (lt:i< p j):a0 p x i j=0:=by
 by_cases a:j< p.symm i
 · have z:=(i6 p x).mp h ⟨(j,p.symm i),a⟩ (by simpa using lt)
   simp [a0,a,z]
 · have ne:p.symm i≠j:=by simpa [Equiv.symm_apply_eq] using lt.ne
   simp [a0,a,ne]
lemma si {p w:Perm n} {a b:Fin n} (adj:b.val=a.val+1) {x:aj n→ K} (hx:av p w (a0 p x)) (nz:a0 p x b (p.symm a)≠0):let c:=-(a0 p x b (p.symm a))⁻¹
   av (Equiv.swap a b*p) w (transvection a b c*a0 p x):=by
 let Y:=a0 p x;let c:=-(Y b (p.symm a))⁻¹
 have ab:a< b:=show a.val< b.val by omega
 refine ⟨cj (fun {i j} hij=>by
   change transvection a b c i j=0;have ji:j< i:=hij
   have off:¬ (a=i∧b=j):=by rintro ⟨rfl,rfl⟩; exact ab.asymm ji
   simp [transvection,ji.ne',off]) hx.1,?_⟩
 apply oppSchubert_of_column_support;intro i j
 contrapose!
 intro lt;change i< Equiv.swap a b (p j) at lt
 by_cases e:p j=a
 · rw [e,Equiv.swap_apply_left] at lt
   by_cases ia:i=a
   · subst i
     have ja:j=p.symm a:=by rw [← e]; simp
     subst j;simp only [transvection_mul_apply_same]
     have diag:Y a (p.symm a)=1:=by simp [Y,a0]
     change Y a (p.symm a)+c*Y b (p.symm a)=0;rw [diag];simp [c,show Y b (p.symm a)≠0 from nz]
   · rw [transvection_mul_apply_of_ne _ _ _ _ ia];apply jM hx.2;rw [e]
     have ne:i.val≠a.val:=fun h=>ia (Fin.ext h)
     change i.val< b.val at lt;change i.val< a.val;omega
 · by_cases s:p j=b
   · rw [s,Equiv.swap_apply_right] at lt;rw [transvection_mul_apply_of_ne _ _ _ _ lt.ne];exact jM hx.2 (s▸lt.trans ab)
   · rw [Equiv.swap_apply_of_ne_of_ne e s] at lt
     by_cases ia:i=a
     · subst i
       have bj:b< p j:=by
         have ne:(p j).val≠b.val:=fun he=>s (Fin.ext he)
         change a.val<(p j).val at lt;change b.val<(p j).val;omega
       simp [jM hx.2 lt,jM hx.2 bj]
     · rw [transvection_mul_apply_of_ne _ _ _ _ ia];exact jM hx.2 lt
lemma r3 {p w:Perm n} {a b:Fin n} (h:p.symm a< p.symm b) (lo:a3 p w) (hi:a3 (Equiv.swap a b*p) w) (up:a3 p (Equiv.swap a b*p)):X (R:=K) (⟨(p.symm a,p.symm b),h⟩:aj n)∉f5 K p p w:=by
 classical
 let e:aj n:=⟨(p.symm a,p.symm b),h⟩;let x (j:aj n):K:=if j=e then 1 else 0
 have eq:a0 p x=bW p (p.symm a) (p.symm b) 1:=by
   ext i j;obtain ⟨r,rfl⟩:=p.surjective i;rw [f9]
   simp only [a0,Equiv.symm_apply_apply,transvection,submatrix_apply,Matrix.add_apply,
     one_apply,Matrix.single_apply,id_eq,x,e,Subtype.ext_iff,Prod.mk.injEq]
   split_ifs <;> grind
 have swap:p*Equiv.swap (p.symm a) (p.symm b)=Equiv.swap a b*p:=by
   exact (Equiv.swap_mul_eq_mul_swap p a b).symm
 have rich:av p w (a0 p x):=by
   rw [eq,bm];exact ⟨fo lo (swap▸hi) _,fp (a3.refl _) (swap▸up) _⟩
 intro z;have hz:=z x rich;simp [x,e] at hz
lemma j2 {u v w:Perm n} (i:Fin (n-1)) (hu:a3 u w) (hv:a3 v w) (desc:inversionLength (a6 i*u)+1=inversionLength u):fq u v w i:=by
 classical
 let p:=a6 i*u;let a:=(adjacentPositions i).1;let b:=(adjacentPositions i).2;have ab:a< b:=Nat.lt_succ_self i.val
 have pu:a3 p u:=.single (d1.toBruhatCover (show d1 p u from ⟨i,by simp [p],desc.symm⟩))
 have sp:Equiv.swap a b*p=u:=aX i u
 have ord:p.symm a< p.symm b:=by
   rcases left_adjSwap_cases i p with up|down
   · exact up.1
   · have z:=down.2;change inversionLength (Equiv.swap a b*p)+1=inversionLength p at z;rw [sp] at z;change inversionLength p+1=inversionLength u at desc;omega
 let e:aj n:=⟨(p.symm a,p.symm b),ord⟩;have op:=lr (K:=ℚ) (pu.trans hu) hv (r3 (K:=ℚ) ord (pu.trans hu) (sp▸hu) (sp▸pu));intro f claim G g
 by_contra nf
 obtain ⟨Y,inc⟩:=(ga _ _ _ _).mp g;obtain ⟨q,x,pt⟩:=iF inc
 have nh:rename Sum.inl f∉a4 ℚ q p v w:=by
   intro z
   have he:=(b7 _ _ _ _ _).mp z (entries G) x (by
     rw [aG _ inc.1]; exact pt)
   rw [MvPolynomial.aeval_rename] at he;exact nf he
 obtain ⟨t,ht,F,O⟩:=gU nh op;have io:=(fA ht O).1;change aa p v w (a2 (entries (gP t))) (a0 p (ratios p (source t))) at io;let G':=gP t;let Y':=a0 p (ratios p (source t))
 have ug:a9 G':=by
   have left:=(mul_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul O)));exact (mN ht left.1.isUnit left.2.isUnit).1
 rw [aG _ ug] at io;have vis:=(fA ht O).2;rw [MvPolynomial.aeval_rename,MvPolynomial.aeval_X] at vis
 have nz:Y' b (p.symm a)≠0:=by
   simpa [Y',a0,ord] using (show ratios p (source t) e≠0 from vis)
 let c:=-(Y' b (p.symm a))⁻¹;have move:=si (a:=a) (b:=b) rfl io.2.2.1 nz;dsimp only at move;rw [sp] at move;have g':G'∈cz p v w:=(ga _ _ _ _).mpr ⟨Y',io⟩
 have liftable:G'*transvection a b (-c)∈cz u v w:=by
   apply (ga _ _ _ _).mpr
   refine ⟨transvection a b c*Y',ug.transvection ab _,?_,move,?_⟩
   · simpa [det_mul,ab.ne] using io.2.1
   · simpa [mul_assoc,← mul_assoc (transvection a b (-c)),
       transvection_mul_transvection_same _ _ ab.ne] using io.2.2.2
 have nonzero:=(fA ht F).2;rw [MvPolynomial.aeval_rename] at nonzero;exact nonzero (claim G' g' ⟨-c,liftable⟩)
abbrev Over (E:Subfield K) (M:Sq n K):=∀ i j,M i j∈E
lemma overMul {E:Subfield K} {M N:Sq n K} (h:Over E M) (l:Over E N):Over E (M*N) :=
 fun i j=>by rw [mul_apply]; exact E.sum_mem fun t _=>E.mul_mem (h i t) (l t j)
lemma iw {E:Subfield K} {M:Sq n K} (h:Over E M):Over E M⁻¹:=by
 let B:Sq n E:=fun i j=>⟨_,h i j⟩
 have eq:E.subtype.mapMatrix B=M:=rfl;intro i j;rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul];apply E.mul_mem (E.inv_mem (show M.det∈E from (eq▸E.subtype.map_det B)▸B.det.property));exact (congrFun (congrFun (E.subtype.map_adjugate B) i) j)▸(B.adjugate i j).property
lemma qO {E:Subfield K} {M N:Sq n K} (m:Over E M) (l:Over E N):Over E (cH M N):=by
 apply iw;apply overMul (iw m);intro i j;apply E.sub_mem
 · simp [one_apply]; split <;> simp
 · by_cases hi:i< j
   · simp only [of_apply,hi,↓reduceIte,jK];apply overMul _ (iw m);apply iw;intro r s
     by_cases h:s.val< j.val <;> simp only [dV,h,↓reduceIte]
     · exact iw m r s
     · exact iw l r s
   · simp [hi]
lemma overRatios {E:Subfield K} {M:Sq n K} (h:Over E M) (p:Perm n) (e:aj n):ratios p M e∈E:=by
 have minor (q:Perm n) (k:ℕ):plucker M k q∈E:=by
   let B:Sq n E:=fun i j=>⟨_,h i j⟩
   exact (map_plucker E.subtype B k q)▸(plucker B k q).property
 exact E.div_mem (minor _ _) (minor _ _)
abbrev ra (n:ℕ):=Fin n ⊕ aj n
def fz {F:Type} [Zero F] (t:ra n→ F):Sq n F :=
 fun i j=>if h:i< j then t (.inr ⟨(i,j),h⟩) else if i=j then t (.inl i) else 0
lemma lZ {F:Type} [CommRing F] (t:ra n→ F):(fz t).IsUpperTriangular:=by intro i j h;have h':j< i:=h;simp [fz,h'.asymm,h'.ne']
def qL (M:Sq n K):ra n→ K:=Sum.elim (fun i=>M i i) (entries M)
lemma sC {E:Subfield K} {A:Sq n K} (u:A.IsUpperTriangular) (h:∀ i,qL A i∈E):Over E A:=by
 intro i j;rcases lt_trichotomy i j with l|l|l
 · exact h (.inr ⟨(i,j),l⟩)
 · subst j; exact h (.inl i)
 · rw [u l]; exact E.zero_mem
def pX (M:Sq n K) (d:ℕ):Prop :=
 ∃ S:Finset K,S.card≤ d∧∀ E:Subfield K,(↑S:Set K) ⊆ E→ Over E M
lemma ml {M:Sq n K} {w:Perm n} (d:IsUnit M.det) (s:ce w M):pX M (Fintype.card (ra n)+inversionLength w):=by
 classical
 obtain ⟨p,x,A,ua,da,eq,supp⟩:=d7 1 M d;have sp (k:ℕ):plucker M k p≠0:=(bP M d p).mpr ⟨x,A,ua,da,eq⟩ k
 have pw:a3 p w:=(ai _ _).mpr (fun k r=>s k p (sp k) r)
 let vars (j:ra n ⊕ {e:aj n // jH p e}):K:=j.elim (qL A) (fun e=>x e.val)
 let S:=Finset.univ.image vars
 refine ⟨S,Finset.card_image_le.trans (by simp [Fintype.card_sum,iX,pw.length_le]),?_⟩
 intro E hs;have allv (j):vars j∈E:=hs (Finset.mem_image_of_mem vars (Finset.mem_univ j))
 have a:=sC ua (fun i=>allv (.inl i))
 have flag:Over E (a0 p x):=by
   intro i j
   by_cases h:j< p.symm i
   · let e:aj n:=⟨(j,p.symm i),h⟩
     by_cases inv:jH p e
     · exact (show a0 p x i j=x e by simp [a0,h,e])▸allv (.inr ⟨e,inv⟩)
     · have zero:a0 p x i j=0:=by
         by_contra nz
         have le:i≤ p j:=supp i j nz
         have ne:i≠p j:=fun eq=>h.ne (by simp [eq])
         exact inv (by simpa [jH,e] using lt_of_le_of_ne le ne)
       rw [zero]; exact E.zero_mem
   · simp only [a0,h,↓reduceDIte]
     split <;> simp
 exact (A.mul_nonsing_inv_cancel_right M da)▸overMul (eq▸flag) (iw a)
lemma pI (v:Perm n):inversionLength (Fin.revPerm*v)=Fintype.card (aj n) - inversionLength v:=by
 classical
 rw [← iX,← iX v,← Fintype.card_subtype_compl];apply Fintype.card_congr;apply Equiv.subtypeEquivRight;intro e;have h:=v.injective.ne e.property.ne;simp [jH,Equiv.Perm.mul_apply,Fin.revPerm,h,le_iff_lt_or_eq]
lemma mn {M:Sq n K} {v:Perm n} (d:IsUnit M.det) (s:bC v M):pX M (Fintype.card (ra n)+(Fintype.card (aj n) - inversionLength v)):=by
 have dd:IsUnit (M.submatrix Fin.revPerm id).det:=by
   rw [Matrix.det_permute]; exact ((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom K)).mul d
 obtain ⟨S,hs,hh⟩:=ml dd ((fM v M).mp s)
 refine ⟨S,pI v▸hs,fun E he i j=>?_⟩
 simpa [Fin.revPerm] using hh E he i.rev j
lemma oL {u v w p:Perm n} {g y:aj n→ K} (inc:aa u v w (a2 g) (a0 p y)) {U L D A:Sq n K} (unit:a9 U) (l:L.IsLowerTriangular) (d:D.IsLowerTriangular) (a:A.IsUpperTriangular) (dl:IsUnit L.det) (dd:IsUnit D.det) (da:IsUnit A.det):∃ S:Finset K,S.card≤(Fintype.card (ra n)+inversionLength w)+(Fintype.card (ra n)+(Fintype.card (aj n) - inversionLength u))+(Fintype.card (ra n)+(Fintype.card (aj n) - inversionLength v))∧∀ E:Subfield K,(↑S:Set K) ⊆ E→(∀ i,g i∈E∧y i∈E)∧Over E U∧Over E L∧Over E D∧Over E A:=by
 classical
 let Y:=a0 p y;let G:=a2 g;let Z:=Y*A;have dy:=inc.2.1
 have dz:IsUnit Z.det:=by rw [show Z=Y*A from rfl,det_mul]; exact dy.mul da
 have reconstruct:=hO unit l dl dz ((ae _ _ a da u w).mpr inc.2.2.1)
 have gd:IsUnit (G*Z).det:=by rw [det_mul]; exact (dT inc.1).mul dz
 have tar:av v w (G*Z):=(mul_assoc G Y A)▸(ae _ _ a da v w).mpr inc.2.2.2;obtain ⟨S,hs,B⟩:=ml reconstruct.1 reconstruct.2.2.1;obtain ⟨T,ht,C⟩:=mn reconstruct.2.1 reconstruct.2.2.2.1
 obtain ⟨W,hw,F⟩:=mn (show IsUnit (D*(G*Z)).det by rw [det_mul]; exact dd.mul gd)
   (cv d tar.2)
 refine ⟨S ∪ T ∪ W,(Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)) hw),?_⟩
 intro E he
 have m:=B E (fun j hj=>he (by simp [hj]))
 have n':=C E (fun j hj=>he (by simp [hj]))
 have t:=F E (fun j hj=>he (by simp [hj]))
 have z:Over E Z:=reconstruct.2.2.2.2.2▸qO m n'
 have sep (M:Sq n K) (hm:Over E (M*Z)):Over E M :=
   (Z.mul_nonsing_inv_cancel_right M dz)▸overMul hm (iw z)
 have dg:Over E (D*G):=sep _ ((mul_assoc D G Z)▸t)
 have on:Over E (1:Sq n K):=by intro i j; simp [one_apply]; split <;> simp
 have ug:a9 G:=inc.1
 have gr:Over E G:=by rw [← (kw d dd ug).2]; exact qO on dg
 have eq:Z*A⁻¹=Y:=A.mul_nonsing_inv_cancel_right _ da;let:=invertibleOfIsUnitDet A da
 have ya (i:aj n):y i∈E :=
   (flagChart_extract Z A⁻¹ p y (blockTriangular_inv_of_blockTriangular a) eq i)▸overRatios z p i
 have yo:Over E Y:=by
   intro i j;simp only [Y,a0]
   split <;> first|exact ya _|split <;> simp
 exact ⟨fun i=>⟨by simpa [G,a2,i.2] using gr i.val.1 i.val.2,ya i⟩,sep _ m,sep _ n',
   (G.mul_nonsing_inv_cancel_right D (dT inc.1))▸overMul dg (iw gr),
   (Y.nonsing_inv_mul_cancel_left A dy)▸overMul (iw yo) z⟩
lemma s2 {F:Type} [Field F] [Algebra K F] {u v w p:Perm n} {c:aQ n→ F} (h:a4 K p u v w≤ RingHom.ker (aeval (R:=K) c).toRingHom) :
   aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr)):=by
 let G:=a2 (fun j:aj n=>X (R:=K) (Sum.inl j:aQ n))
 let Y:=a0 p (fun j:aj n=>X (R:=K) (Sum.inr j:aQ n))
 have maps {T:Type} [CommRing T] [Algebra K T] (x:aQ n→ T) :
     (aeval x).toRingHom.mapMatrix G=a2 (x∘Sum.inl) ∧
     (aeval x).toRingHom.mapMatrix Y=a0 p (x∘Sum.inr):=by
   constructor
   · dsimp only [G]; rw [mapUpper]; congr 1; funext j; simp
   · dsimp only [Y]; rw [mapChart]; congr 1; funext j; simp
 have liftRank (M:Sq n (MvPolynomial (aQ n) K)) (b:Perm n)
     (hm:∀ x:aQ n→ K,aa u v w (a2 (x∘Sum.inl)) (a0 p (x∘Sum.inr)) →
       av b w ((aeval x).toRingHom.mapMatrix M)) :
     av b w ((aeval c).toRingHom.mapMatrix M):=by
   have both (k:ℕ) (q:Perm n) (nz:plucker ((aeval c).toRingHom.mapMatrix M) k q≠0) (r:ℕ) :
       ag w k r≤ ag q k r∧ag q k r≤ ag b k r:=by
     by_contra hn
     apply nz;rw [map_plucker];apply h;intro x hx
     by_contra ne
     have z:plucker ((aeval x).toRingHom.mapMatrix M) k q≠0:=by rw [map_plucker]; exact ne
     exact hn ⟨(hm x hx).1 k q z r,(hm x hx).2 k q z r⟩
   exact ⟨fun k q z r=>(both k q z r).1,fun k q z r=>(both k q z r).2⟩
 refine ⟨gG _,flagChart_det _ _,(maps c).2▸liftRank Y u (fun x hx=>(maps x).2▸hx.2.2.1),?_⟩
 have hh:=liftRank (G*Y) v (fun x hx=>by rw [map_mul,(maps x).1,(maps x).2]; exact hx.2.2.2)
 rwa [map_mul,(maps c).1,(maps c).2] at hh
abbrev sJ (n:ℕ):=aj n ⊕ (ra n ⊕ (ra n ⊕ ra n))
lemma qC {F:Type} [Field F] [Algebra K F] (s:Finset F) (gen:IntermediateField.adjoin K (s:Set F)=⊤):Algebra.trdeg K F≤ s.card:=by
 let ψ:=aeval (R:=K) (fun j:s=>(j.val:F))
 have dim:=trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective;rw [MvPolynomial.trdeg_of_isDomain] at dim;have d:=cR (K:=K) (s:Set F);rw [gen,IntermediateField.topEquiv.trdeg_eq] at d;rw [d,← Subtype.range_coe (s:=(s:Set F)),← MvPolynomial.aeval_range];change Algebra.trdeg K ψ.range≤ _
 simpa only [Cardinal.lift_id,Cardinal.mk_fintype,Fintype.card_coe] using dim
lemma gM [Infinite K] {p u v w:Perm n} (meet:a4 K p u v w≠⊤):Algebra.trdeg K (MvPolynomial (aQ n) K⧸a4 K p u v w)≤ af u v w:=by
 classical
 let I:=a4 K p u v w;have:I.IsPrime:=bZ meet;let A:=MvPolynomial (aQ n) K⧸I;let P:=MvPolynomial (sJ n) A;let F:=FractionRing P;let hA:=IsScalarTower.toAlgHom K A F;let m:=hA.comp (Ideal.Quotient.mkₐ K I);let c (j:aQ n):F:=m (X j)
 have he:aeval c=m:=by ext j; simp [c]
 have inc:=s2 (K:=K) (c:=c) (u:=u) (v:=v) (w:=w) (p:=p) (by
   rw [he]; intro f hf; change hA (Ideal.Quotient.mk I f)=0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero])
 let t (j:sJ n):F:=algebraMap P F (X j);have nt (i):t i≠0:=(map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (MvPolynomial.X_ne_zero i)
 let U:=a2 (fun j=>t (.inl j))
 let L:=fz (fun j=>t (.inr (.inl j)))
 let D:=fz (fun j=>t (.inr (.inr (.inl j))))
 let B:=fz (fun j=>t (.inr (.inr (.inr j))))
 have tr (z:ra n→ F):(fz z).transpose.IsLowerTriangular:=fun {i j} hij=>lZ z hij
 have du (z:ra n→ F) (nz:∀ j,z j≠0):IsUnit (fz z).det:=by
   rw [det_of_isUpperTriangular (lZ z)]
   exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun j _=>by simpa [fz] using nz (.inl j)))
 obtain ⟨S,hs,hh⟩:=oL inc (U:=U) (L:=L.transpose) (D:=D.transpose) (A:=B)
   (gG _) (tr _) (tr _) (lZ _) (by rw [det_transpose]; exact du _ (fun j=>nt _))
   (by rw [det_transpose]; exact du _ (fun j=>nt _)) (du _ (fun j=>nt _))
 let E:=IntermediateField.adjoin K (S:Set F);obtain ⟨cs,us,ls,ds,bs⟩:=hh E.toSubfield (IntermediateField.subset_adjoin K _)
 have inTri (z:ra n→ F) (h:Over E.toSubfield (fz z)) (j:ra n):z j∈E:=by
   cases j with
  |inl i=>simpa [fz] using h i i
  |inr e=>simpa [fz,e.2] using h e.val.1 e.val.2
 have tv (j:sJ n):t j∈E:=by
   rcases j with e|j
   · simpa [U,a2,e.2] using us e.val.1 e.val.2
   rcases j with j|j
   · exact inTri (fun j=>t (.inr (.inl j))) (fun i k=>ls k i) j
   rcases j with j|j
   · exact inTri (fun j=>t (.inr (.inr (.inl j)))) (fun i k=>ds k i) j
   · exact inTri _ bs j
 have coeff (z:A):hA z∈E:=by
   obtain ⟨f,rfl⟩:=Ideal.Quotient.mk_surjective z;change m f∈E
   induction f using MvPolynomial.induction_on with
  |C k=>exact m.commutes k▸E.algebraMap_mem k
  |add f g hf hg=>rw [map_add]; exact E.add_mem hf hg
  |mul_X f j hf =>
     rw [map_mul]
     exact E.mul_mem hf (by cases j with|inl i=>exact (cs i).1|inr i=>exact (cs i).2)
 have pol (z:P):algebraMap P F z∈E:=by
   induction z using MvPolynomial.induction_on with
  |C k=>exact (IsScalarTower.algebraMap_apply A P F k)▸coeff k
  |add f g hf hg=>rw [map_add]; exact E.add_mem hf hg
  |mul_X f i hf=>rw [map_mul]; exact E.mul_mem hf (tv i)
 have gen:E=⊤:=by
   apply top_unique;intro z _;obtain ⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective P z;exact E.div_mem (pol _) (pol _)
 have d:=(qC (K:=K) S gen).trans (Nat.cast_le.mpr hs);rw [mW,← trdeg_add_eq K A,MvPolynomial.trdeg_of_isDomain] at d;have finite:Algebra.trdeg K A< Cardinal.aleph0:=trdeg_lt_aleph0_of_finiteType;have dd:=Cardinal.toNat_le_toNat d Cardinal.natCast_lt_aleph0
 have card:Fintype.card (sJ n)=Fintype.card (aj n)+3*Fintype.card (ra n):=by simp [sJ]; omega
 simp only [Cardinal.lift_id,Cardinal.mk_fintype,Cardinal.toNat_add finite Cardinal.natCast_lt_aleph0,
   Cardinal.toNat_natCast,card] at dd
 have iu:=cE u;have iv:=cE v;change Algebra.trdeg K A≤ _;rw [← Cardinal.cast_toNat_of_lt_aleph0 finite];apply Nat.cast_le.mpr;unfold af;omega
lemma overChart {p:Perm n} {y:aj n→ K} {E:Subfield K} (h:∀ i,y i∈E):Over E (a0 p y):=by
 intro i j;simp only [a0]
 split <;> first|exact h _|split <;> simp
lemma qy {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):∃ b:aj n→ a1 (af u v w),aa u v w (aE u v w) (a0 w b)∧∀ E:IntermediateField ℚ (a1 (af u v w)),Over E.toSubfield (aE u v w)→(∀ j,b j∈E)→ E=⊤:=by
 obtain ⟨b,inc,x,D,can,tri,det,eq⟩:=genericData hu hv
 refine ⟨b,inc,fun E hg hb=>cZ hu hv E ?_ hg⟩
 let:=invertibleOfIsUnitDet D det
 have back:(aE u v w*a0 w b)*D⁻¹=a0 w x:=by
   rw [eq,mul_nonsing_inv_cancel_right _ _ det]
 have hx (j):=flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular tri) back j;have h (j):x j∈E.toSubfield:=(hx j)▸overRatios (overMul hg (overChart hb)) w j;intro i j;obtain ⟨l,rfl⟩:=w.surjective j;change (aH u v w).submatrix id w i l∈E;rw [can]; exact overChart h i l
lemma rW {ι F:Type} [Field F] [Algebra K F] (I:Ideal (MvPolynomial ι K)) (ψ:MvPolynomial ι K →ₐ[K] F) (le:I≤ RingHom.ker ψ.toRingHom) (hp:I.IsPrime) (d:ℕ) (bound:Algebra.trdeg K (MvPolynomial ι K⧸I)≤ d) (dim:Algebra.trdeg K ψ.range=d):RingHom.ker ψ.toRingHom=I∧Algebra.trdeg K (MvPolynomial ι K⧸I)=d:=by
 have h:=trdeg_le_of_surjective (Ideal.Quotient.factorₐ K le) (Ideal.Quotient.factor_surjective le)
 have e:Algebra.trdeg K (MvPolynomial ι K⧸RingHom.ker ψ.toRingHom)=d :=
   (Ideal.quotientKerEquivRange ψ).trdeg_eq.trans dim
 rw [e] at h;exact ⟨hX I ψ le d (bound.antisymm h) dim.ge,bound.antisymm h⟩
lemma pN {d:ℕ} (ψ:MvPolynomial ι ℚ →ₐ[ℚ] a1 d) (h:IntermediateField.adjoin ℚ (ψ.range:Set (a1 d))=⊤):Algebra.trdeg ℚ ψ.range=d:=by have dim:=cR (K:=ℚ) (ψ.range:Set (a1 d));rw [h,IntermediateField.topEquiv.trdeg_eq,iC,Algebra.adjoin_eq] at dim;exact dim.symm
lemma fullKernel {u v w p:Perm n} (c:aQ n→ a1 (af u v w)) (inc:aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr))) (gen:∀ E:IntermediateField ℚ (a1 (af u v w)),(∀ j,c j∈E)→ E=⊤):RingHom.ker (aeval (R:=ℚ) c).toRingHom=a4 ℚ p u v w ∧
     Algebra.trdeg ℚ (MvPolynomial (aQ n) ℚ⧸a4 ℚ p u v w)=af u v w:=by
 let ψ:=aeval (R:=ℚ) c;have le:=fN inc
 have meet:a4 ℚ p u v w≠⊤:=by
   intro ht;rw [ht,top_le_iff] at le;exact (RingHom.ker_isPrime ψ.toRingHom).ne_top le
 apply rW _ ψ le (bZ meet) _ (gM meet);let S:Set (a1 (af u v w)):=ψ.range
 have full:IntermediateField.adjoin ℚ S=⊤:=gen _ (fun j =>
   IntermediateField.subset_adjoin ℚ S ⟨X j,by simp [ψ]⟩)
 exact pN ψ full
lemma po {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):let G:=aE u v w
   ∃ b:aj n→ a1 (af u v w),aa u v w G (a0 w b) ∧
     (∀ E:IntermediateField ℚ _,(∀ i,entries G i∈E)→(∀ i,b i∈E)→ E=⊤) ∧
     RingHom.ker (aeval (R:=ℚ) (Sum.elim (entries G) b)).toRingHom=a4 ℚ w u v w:=by
 obtain ⟨b,inc,gen⟩:=qy hu hv;let G:=aE u v w;let a:=entries G;let c:=Sum.elim a b;have ge:a2 a=G:=aG _ inc.1;have pg:aa u v w (a2 (c∘Sum.inl)) (a0 w (c∘Sum.inr)):=ge▸inc;have grow (E:IntermediateField ℚ (a1 (af u v w))) (ha:∀ i,a i∈E)
     (hb:∀ i,b i∈E):E=⊤:=gen E (by
   intro i j;rcases lt_trichotomy i j with l|l|l
   · exact ha ⟨(i,j),l⟩
   · subst j; rw [inc.1.1]; exact E.one_mem
   · rw [inc.1.2 _ _ l]; exact E.zero_mem) hb
 have ker:=(fullKernel c pg (fun E h=>grow E (fun j=>h (.inl j)) (fun j=>h (.inr j)))).1
 exact ⟨b,inc,grow,ker⟩
lemma mI {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):eS u v w:=by
 obtain ⟨b,_,_,ker⟩:=po hu hv;let c:=Sum.elim (entries (aE u v w)) b;have meet:a4 ℚ w u v w≠⊤:=ker▸(RingHom.ker_isPrime _).ne_top;intro f
 have iff:f∈g5 ℚ u v w↔ f∈RingHom.ker (aq u v w).toRingHom:=by
   rw [← oH meet];change rename Sum.inl f∈a4 ℚ w u v w↔ _;rw [← ker];change aeval c (rename Sum.inl f)=0↔ _;rw [MvPolynomial.aeval_rename];rfl
 rw [← iff,gK];constructor
 · intro h G g;obtain ⟨Y,pt⟩:=(ga _ _ _ _).mp g;exact h G Y pt.1 pt.2.1 pt.2.2.1 pt.2.2.2
 · intro h G Y g d a b;exact h G ((ga _ _ _ _).mpr ⟨Y,g,d,a,b⟩)
lemma sweepDensity_proved (n:ℕ):gS n :=
 ⟨fun _ _ _=>mI,fun _ _ _ i=>j2 i⟩
lemma oV {F:Type} [Field F] [Algebra K F] (c:aQ n→ F) (p q:Perm n) (k:ℕ):aeval (R:=K) c (plucker (a0 q (fun e=>X (Sum.inr e:aQ n))) k p) =
     plucker (a0 q (c∘Sum.inr)) k p:=by
 let f:=(aeval (R:=K) c).toRingHom;change f _=_;rw [← map_plucker,mapChart]
 congr 2
 funext e;simp [f]
lemma nV [Infinite K] {p q u v w:Perm n} (mp:a4 K p u v w≠⊤) (mq:a4 K q u v w≠⊤) (k:ℕ):plucker (a0 q (fun e=>X (R:=K) (Sum.inr e:aQ n))) k p ∉
     a4 K q u v w:=by
 obtain ⟨t,ht,P,Q⟩:=gU (fun h=>mp ((Ideal.eq_top_iff_one _).mpr h))
   (fun h=>mq ((Ideal.eq_top_iff_one _).mpr h))
 obtain ⟨A,ua,da,eq⟩:=la ht Q;obtain ⟨B,ub,db,eb⟩:=la ht P;have inv:=invertibleOfIsUnitDet A da;have u':=Matrix.BlockTriangular.mul (blockTriangular_inv_of_blockTriangular ua) ub
 have de:IsUnit (A⁻¹*B).det:=by rw [det_mul]; exact (A.isUnit_nonsing_inv_det da).mul db
 have tr:a0 q (ratios q (source t))*(A⁻¹*B)=a0 p (ratios p (source t)):=by
   rw [← eq,← mul_assoc,mul_nonsing_inv_cancel_right _ _ da,eb]
 have nz:=(bP _ (flagChart_det q _) p).mpr ⟨_,_,u',de,tr⟩ k;intro mem;have hz:=mem (kK q t) (fA ht Q).1;rw [oV] at hz;exact nz hz
lemma eL {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (mp:a4 ℚ p u v w≠⊤):Algebra.trdeg ℚ (MvPolynomial (aQ n) ℚ⧸a4 ℚ p u v w)=af u v w:=by
 obtain ⟨b,inc,grow,ker⟩:=po hu hv;let G:=aE u v w;let a:=entries G;let c:=Sum.elim a b;have ge:a2 a=G:=aG _ inc.1;have mw:a4 ℚ w u v w≠⊤:=ker▸(RingHom.ker_isPrime _).ne_top
 have piv (k):plucker (a0 w b) k p≠0:=by
   have nz:=nV mp mw k;rw [← ker] at nz;change aeval c _≠0 at nz;rw [oV] at nz;exact nz
 obtain ⟨x,A,ua,da,eq⟩:=(bP _ inc.2.1 p).mp piv;let c':=Sum.elim a x
 have pt:aa u v w G (a0 p x):=⟨inc.1,flagChart_det _ _,
   eq▸(ae _ _ ua da u w).mpr inc.2.2.1,by
     rw [← eq,← mul_assoc]; exact (ae _ _ ua da v w).mpr inc.2.2.2⟩
 apply (fullKernel c' (show aa u v w (a2 (c'∘Sum.inl))
   (a0 p (c'∘Sum.inr)) from ge▸pt) ?_).2
 intro E h
 apply grow E (fun j=>h (.inl j))
 have inv:=invertibleOfIsUnitDet A da
 have back:a0 p x*A⁻¹=a0 w b:=by rw [← eq,mul_nonsing_inv_cancel_right _ _ da]
 intro j;have e:=flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular ua) back j
 exact e▸overRatios (overChart (E:=E.toSubfield) (p:=p) (fun j=>h (.inr j))) w j
lemma p5 {F:Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] (S:Set (ι→ K)) (T:Set (ι→ F)) (h:∀ x∈S,algebraMap K F∘x∈T) (prime:(vanishingIdeal F T).IsPrime):Algebra.trdeg K (MvPolynomial ι K⧸vanishingIdeal K S)≤ Algebra.trdeg F (MvPolynomial ι F⧸vanishingIdeal F T):=by
 let I:=vanishingIdeal F T;have:I.IsPrime:=prime;let B:=MvPolynomial ι F⧸I
 let ψ:=aeval (R:=K) (fun j=>Ideal.Quotient.mk I (X j))
 have sub:RingHom.ker ψ.toRingHom≤ vanishingIdeal K S:=by
   intro f hf x hx;let x':=algebraMap K F∘x
   let e:=Ideal.Quotient.liftₐ I (aeval x') (fun a ha=>ha x' (h x hx))
   have comp:(e.restrictScalars K).comp ψ=(Algebra.ofId K F).comp (aeval x):=by
     ext i;simp [ψ,e,x']
   apply (FaithfulSMul.algebraMap_injective K F);change ((Algebra.ofId K F).comp (aeval x)) f=_;rw [← comp,AlgHom.comp_apply,show ψ f=0 from hf,map_zero,map_zero]
 have low:=trdeg_le_of_surjective (Ideal.Quotient.factorₐ K sub) (Ideal.Quotient.factor_surjective sub)
 have e:Algebra.trdeg K (MvPolynomial ι K⧸RingHom.ker ψ.toRingHom)=Algebra.trdeg K ψ.range :=
   (Ideal.quotientKerEquivRange ψ).trdeg_eq
 have tower:=trdeg_add_eq K F (A:=B);rw [trdeg_eq_zero_iff.mpr (inferInstance:Algebra.IsAlgebraic K F),zero_add] at tower;exact low.trans (e.trans_le ((trdeg_le_of_injective ψ.range.val Subtype.val_injective).trans tower.ge))
lemma fE [Infinite K] {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w):a4 K p u v w≠⊤↔ a3 u p∧a3 p w:=by
 have sub:=gJ (K:=K) (p:=p) hu hv;constructor
 · intro hm
   by_contra hn
   rw [(fs _ _ _).mpr hn] at sub;apply hm;apply (Ideal.eq_top_iff_one _).mpr;have mem:(1:MvPolynomial (aj n) K)∈(a4 K p u v w).comap
     (rename Sum.inr).toRingHom:=sub▸Submodule.mem_top
   simpa [Ideal.mem_comap] using mem
 · intro h ht;rw [ht,Ideal.comap_top] at sub;exact (fs _ _ _).mp sub.symm h
lemma iq {F:Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F] {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (mp:a4 F p u v w≠⊤):(a4 F p u v w).IsPrime∧Algebra.trdeg F (MvPolynomial (aQ n) F⧸a4 F p u v w)=af u v w:=by
 have rat:=eL hu hv ((fE hu hv).mpr ((fE hu hv).mp mp))
 refine ⟨bZ mp,(gM mp).antisymm (rat▸?_)⟩
 apply p5 _ _ _ (bZ mp);intro x hx;let f:=algebraMap ℚ F;change aa u v w (a2 _) (a0 p _)
 refine ⟨gG _,flagChart_det _ _,?_,?_⟩
 · exact mapChart f p _▸iA f hx.2.2.1
 · have hh:=iA f hx.2.2.2
   rwa [map_mul,mapUpper,mapChart] at hh
end
end OMA.S_arxiv_2608_17378.RC
namespace OMA.S_arxiv_2608_17378.SW
open MvPolynomial SS GD
noncomputable section
variable {n:ℕ}
def bJ (f:Fin n→ℤ) (I:aB n):ℤ :=
 - ∑ j:Fin n,∑ l:Fin (j.val+1),f (I j l)
def segreShift (f:Fin n→ℤ):ℕ :=
 Finset.univ.sup (fun I=>(bJ f I).natAbs)+1
lemma gX (f:Fin n→ℤ) (I:aB n):0<(segreShift f:ℤ)+bJ f I:=by
 have h:=Finset.le_sup (f:=fun J=>(bJ f J).natAbs) (Finset.mem_univ I)
 unfold segreShift;omega
def a5 (u v w:Perm n):Ideal (ak ℚ (aj n) (aB n)) :=
 dG (aq u v w) (aw u v w)
instance incidenceCone_isPrime (u v w:Perm n):(a5 u v w).IsPrime :=
 RingHom.ker_isPrime _
def ax (w:Perm n):ak ℚ (aj n) (aB n):=X (Sum.inr (ah w))
lemma dq (u v w p:Perm n):ax p∉a5 u v w↔ aw u v w (ah p)≠0:=by change ¬ (bb _ _) (X _)=0↔ _;simp [bb,coneX]
lemma bI {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):ax w∉a5 u v w :=
 (dq ..).2 ((dr hu hv).trans_ne one_ne_zero)
lemma cG {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):ad ℚ (a5 u v w)=af u v w+1 :=
 iQ _ _ _ ((dr hu hv).trans_ne one_ne_zero) (gi hu hv)
lemma fd {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):¬ aT ℚ≤ a5 u v w :=
 lI _ _ _ ((dr hu hv).trans_ne one_ne_zero)
lemma m0 {u v w:Perm n} (hv:a3 v w):0+(inversionLength w - inversionLength v)≤ af u v w:=by have:=cE u;have:=hv.length_le;unfold af;omega
lemma go {u v w:Perm n} (hv:a3 v w) {k:ℕ} (h:k≤ n) (I:Fin k→ Fin n):a8 ((aH u v w).submatrix id w) h I≠0↔ a8 (al (d:=af u v w) (ap v (ar w)) 0).1 h I≠0:=by
 obtain ⟨B,hB,det,eq⟩:=cT (bV hv _ _ (m0 (u:=u) hv));rw [Matrix.det_of_isUpperTriangular hB] at det;have nz:=Finset.prod_ne_zero_iff.mp det
 conv_rhs=>rw [eq,b5 _ _ hB]
 exact (mul_ne_zero_iff_right (Finset.prod_ne_zero_iff.mpr fun i _=>nz _ (Finset.mem_univ _))).symm
lemma bi {u v w:Perm n} (hv:a3 v w):ax v∉a5 u v w:=by apply (dq ..).2;apply Finset.prod_ne_zero_iff.mpr;intro j _;apply (go (u:=u) hv _ _).2;exact (h7 (eM hv _ _) j.isLt).trans_ne one_ne_zero
lemma fU {u v w p:Perm n} (hv:a3 v w) (nz:ax p∉a5 u v w):a3 v p∧a3 p w:=by
 have nn:=Finset.prod_ne_zero_iff.mp ((dq ..).1 nz);have hc:=dC hv _ _ (m0 (u:=u) hv)
 have rank (k r:ℕ):ag w k r≤ ag p k r∧ag p k r≤ ag v k r:=by
   have cap (q:Perm n):ag q (min k n) r=ag q k r:=by
     unfold ag
     exact Finset.sum_congr rfl fun j _=>by simp [j.isLt]
   rw [← cap w,← cap p,← cap v];have hm:=min_le_right k n
   generalize min k n=m at hm ⊢
   cases m with
  |zero=>simp [ag]
  |succ j =>
     let i:Fin n:=⟨j,hm⟩;have hh:=(go (u:=u) hv _ _).1 (nn i (Finset.mem_univ _));exact ⟨(bA p hm r)▸hc.1 _ _ _ hh r,(bA p hm r)▸hc.2 _ _ _ hh r⟩
 exact ⟨(ai ..).2 fun k r=>(rank k r).2,
   (ai ..).2 fun k r=>(rank k r).1⟩
lemma ip {u v z y:Perm n} (uz:a3 u z) (vz:a3 v z) (uy:a3 u y) (vy:a3 v y) (eq:a5 u v z=a5 u v y):z=y:=by
 exact ((fU vy (eq▸bI uz vz)).2).antisymm
   (fU vz (eq.symm▸bI uy vy)).2
lemma iS {u v z w:Perm n} (hv:a3 v w) (hz:a3 z w) (eq:a5 u v w=a5 u z w):v=z:=by
 exact ((fU hv (eq.symm▸bi (u:=u) hz)).1).antisymm
   (fU hz (eq▸bi (u:=u) hv)).1
lemma om {u v w:Perm n} (hv:a3 v w) (hne:v≠w):0< af u v w:=by have:=cE u;have:=hv.eq_or_length_lt.resolve_left hne;unfold af;omega
lemma kx (f:Fin n→ℤ) (p:Perm n):(bJ f (ah p):ℚ)=- eval (fun i=>(f i:ℚ)) (c6 p) - ∑ i,(f i:ℚ):=by
 classical
 have prefix_sum (j:Fin n):(∑ l:Fin (j.val+1),(f (p (Fin.castLE j.isLt l)):ℚ)) =
     ∑ i:Fin n,if i≤ j then (f (p i):ℚ) else 0:=by
   apply Fintype.sum_of_injective (Fin.castLE j.isLt) (Fin.castLE_injective _) _ _
   · intro i hi;rw [if_neg];intro h;exact hi ⟨⟨i.val,Nat.lt_succ_of_le h⟩,rfl⟩
   · intro l;rw [if_pos (show Fin.castLE j.isLt l≤ j from Nat.le_of_lt_succ l.isLt)]
 have total:(∑ i,(f i:ℚ))=∑ i,(f (p i):ℚ):=(Fintype.sum_equiv p _ _ fun _=>rfl).symm
 simp only [bJ,ah,Int.cast_neg,Int.cast_sum,prefix_sum,c6,map_sum,
   Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C,eval_X]
 rw [Finset.sum_comm,total];apply neg_eq_iff_add_eq_zero.mpr
 rw [sub_eq_add_neg,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,
   ← Finset.sum_add_distrib]
 apply Finset.sum_eq_zero;intro i _
 rw [← Finset.sum_filter,show Finset.univ.filter (fun j=>i≤ j)=Finset.Ici i by ext j; simp,
   Finset.sum_const,Fin.card_Ici,nsmul_eq_mul]
 have h:n-i.val=n-1-i.val+1:=by have:=i.isLt; omega
 rw [h,Nat.cast_add,Nat.cast_one];ring
lemma m3 (f:Fin n→ℤ) (v w:Perm n):((bJ f (ah v) - bJ f (ah w):ℤ):ℚ)=eval (fun i=>(f i:ℚ)) (c6 w) - eval (fun i=>(f i:ℚ)) (c6 v):=by rw [Int.cast_sub,kx,kx];ring
section JointAction
open Matrix TS SD
variable {K:Type} [Field K] [Algebra ℚ K] {d:ℕ}
def Eigen (σ:K →ₐ[ℚ] K) (a:ℚˣ) (x:K) :=
 σ x=algebraMap ℚ K (a:ℚ)*x
lemma Eigen.mul {σ:K →ₐ[ℚ] K} {a b:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ b y):Eigen σ (a*b) (x*y):=by unfold Eigen at h h' ⊢;simp only [map_mul,Units.val_mul,h,h']; ring
lemma Eigen.div {σ:K →ₐ[ℚ] K} {a b:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ b y):Eigen σ (a/b) (x/y):=by unfold Eigen at h h' ⊢;simp only [map_div₀,Units.val_div_eq_div_val,h,h']; ring
lemma Eigen.add {σ:K →ₐ[ℚ] K} {a:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ a y):Eigen σ a (x+y):=by unfold Eigen at h h' ⊢;simp only [map_add,h,h',mul_add]
lemma Eigen.sub {σ:K →ₐ[ℚ] K} {a:ℚˣ} {x y:K} (h:Eigen σ a x) (h':Eigen σ a y):Eigen σ a (x-y):=by unfold Eigen at h h' ⊢;simp only [map_sub,h,h',mul_sub]
def Cov (σ:K →ₐ[ℚ] K) (r c:Fin n→ℚˣ) (A:Sq n K) :=
 ∀ i j,Eigen σ (r i / c j) (A i j)
lemma cov_one (σ:K →ₐ[ℚ] K) (r:Fin n→ℚˣ):Cov σ r r 1:=by
 intro i j
 by_cases h:i=j <;> simp [Eigen,Matrix.one_apply,h]
lemma Cov.mul {σ:K →ₐ[ℚ] K} {r c b:Fin n→ℚˣ} {A B:Sq n K} (hA:Cov σ r c A) (hB:Cov σ c b B):Cov σ r b (A*B):=by
 intro i j;simp only [Eigen,Matrix.mul_apply,map_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
 simpa only [Eigen,div_mul_div_cancel] using (hA i k).mul (hB k j)
def Scales (σ:a1 d →ₐ[ℚ] a1 d) (g:ℕ→ℚˣ) (k:ℕ) :=
 ∀ j< k,Eigen σ (g j) (parameter d j)
lemma flag_plan (l:List (Fin (n-1) × Bool)) (p:Sq n (a1 d) × ℕ) (r c:Fin n→ℚˣ) (g:ℕ→ℚˣ):let out:=l.foldl colStep p
   ∃ (g':ℕ→ℚˣ) (c':Fin n→ℚˣ),(∀ j< p.2,g' j=g j)∧p.2≤ out.2 ∧
     ∀ σ,Scales σ g' out.2→ Cov σ r c p.1→ Cov σ r c' out.1:=by
 induction l generalizing p c g with
|nil=>exact ⟨g,c,fun _ _=>rfl,le_rfl,fun _ _ h=>h⟩
|cons s l ih =>
   obtain ⟨i,b⟩:=s;let a:=(adjacentPositions i).1;let b':=(adjacentPositions i).2
   cases b with
  |true =>
     let π:=Equiv.swap a b';obtain ⟨g',c',he,hk,run⟩:=ih (colStep p (i,true)) (c∘π) g
     exact ⟨g',c',he,hk,fun σ sc h=>run σ sc (fun x y=>h x (π y))⟩
  |false =>
     let g₁:=Function.update g p.2 (c b' / c a);obtain ⟨g',c',he,hk,run⟩:=ih (colStep p (i,false)) c g₁;change p.2+1≤ _ at hk
     refine ⟨g',c',fun j hj=>(he j (by change j< p.2+1; omega)).trans
       (Function.update_of_ne hj.ne _ _),by exact (Nat.le_succ _).trans hk,?_⟩
     intro σ sc h;have tp:=sc p.2 (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
     rw [he p.2 (by exact Nat.lt_succ_self _),show g₁ p.2=_ from Function.update_self ..] at tp
     apply run σ sc;intro x y
     by_cases ey:y=a
     · subst y;change Eigen σ _ (Matrix.updateCol _ a _ x a);rw [Matrix.updateCol_self];apply (h x a).add;have hh:=tp.mul (h x b');rw [mul_comm (c b' / c a),div_mul_div_cancel] at hh;exact hh
     · change Eigen σ _ (Matrix.updateCol _ a _ x y);rw [Matrix.updateCol_ne ey];exact h x y
lemma columns_plan (l:List (Fin (n-1) × Bool)) (k:ℕ) (r:Fin n→ℚˣ) (g:ℕ→ℚˣ):let out:=al (d:=d) l k
   ∃ (g':ℕ→ℚˣ) (c':Fin n→ℚˣ),(∀ j< k,g' j=g j)∧k≤ out.2 ∧
     ∀ σ,Scales σ g' out.2→ Cov σ r c' out.1:=by
 obtain ⟨g',c',he,hk,run⟩:=flag_plan l ((1:Sq n (a1 d)),k) r r g
 exact ⟨g',c',he,hk,fun σ sc=>run σ sc (cov_one σ r)⟩
def elimStep (w:Perm n) (j:Fin n) (A:Sq n K) (k:Fin n) :=
 if k< j then A.updateCol j (fun i=>A i j - A (w k) j*A i k) else A
def pivotStep (w:Perm n) (A:Sq n K) (j:Fin n) :=
 let T:=(List.finRange n).foldl (elimStep w j) A
 T.updateCol j (fun i=>T i j / T (w j) j)
lemma cov_pivot (σ:K →ₐ[ℚ] K) (r c:Fin n→ℚˣ) (w:Perm n) (j:Fin n) (before:∀ k< j,c k=r (w k)) (A:Sq n K) (h:Cov σ r c A):Cov σ r (Function.update c j (r (w j))) (pivotStep w A j):=by
 have elim (l:List (Fin n)) (B:Sq n K) (hb:Cov σ r c B) :
     Cov σ r c (l.foldl (elimStep w j) B):=by
   induction l generalizing B with
  |nil=>exact hb
  |cons k l ih =>
     apply ih;unfold elimStep
     split
     · rename_i hk
       intro i s
       by_cases e:s=j
       · subst s; rw [Matrix.updateCol_self];apply (hb i j).sub;have hh:=(hb (w k) j).mul (hb i k);rw [before k hk,mul_comm (r (w k) / c j),div_mul_div_cancel] at hh;exact hh
       · rw [Matrix.updateCol_ne e]; exact hb i s
     · exact hb
 have he:=elim (List.finRange n) A h;intro i s;unfold pivotStep
 by_cases e:s=j
 · subst s; rw [Matrix.updateCol_self,Function.update_self]
   simpa only [div_div_div_cancel_right] using (he i j).div (he (w j) j)
 · rw [Matrix.updateCol_ne e,Function.update_of_ne e]; exact he i s
lemma echelon_cov (σ:K →ₐ[ℚ] K) {r c:Fin n→ℚˣ} (w:Perm n) (A:Sq n K) (h:Cov σ r c A):Cov σ r r (c0 w A):=by
 have run (l:List (Fin n)) (ord:l.Pairwise (·< ·)) (c:Fin n→ℚˣ)
     (done_:∀ k∉l,c k=r (w k)) (B:Sq n K) (hb:Cov σ r c B) :
     Cov σ r (r∘w) (l.foldl (pivotStep w) B):=by
   induction l generalizing c B with
  |nil=>simpa [show c=r∘w from funext fun k=>done_ k (by simp)] using hb
  |cons j l ih =>
     apply ih ord.of_cons (Function.update c j (r (w j)))
     · intro k hk
       by_cases e:k=j
       · simp [e]
       · rw [Function.update_of_ne e]; exact done_ k (by simp [e,hk])
     · apply cov_pivot σ r c w j _ B hb;intro k hk;apply done_;simp only [List.mem_cons,not_or]
       exact ⟨hk.ne,fun hm=>hk.asymm (List.pairwise_cons.mp ord |>.1 k hm)⟩
 have eq:=run (List.finRange n) (List.pairwise_lt_finRange n) c (by simp) A h
 intro i j;change Eigen σ _ ((List.finRange n).foldl (pivotStep w) A i (w.symm j))
 simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq i (w.symm j)
def diagScale (K:Type) [Field K] [Algebra ℚ K] (r:Fin n→ℚˣ):Sq n K :=
 diagonal fun i=>algebraMap ℚ K (r i:ℚ)
lemma diagScale_inv (r:Fin n→ℚˣ):(diagScale K r)⁻¹=diagScale K (fun i=>(r i)⁻¹):=by
 apply Matrix.inv_eq_right_inv;rw [diagScale,diagScale,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
 congr 1; funext i
 rw [← map_mul]; simp
lemma cov_matrix (σ:K ≃ₐ[ℚ] K) (r c:Fin n→ℚˣ) (A:Sq n K):Cov σ.toAlgHom r c A↔ σ.mapMatrix A=diagScale K r*A*(diagScale K c)⁻¹:=by
 rw [diagScale_inv];constructor
 · intro h;ext i j
   simpa only [Eigen,AlgEquiv.mapMatrix_apply,Matrix.map_apply,AlgEquiv.coe_toAlgHom,diagScale,
     Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_mul,map_mul,Units.val_inv_eq_inv_val,map_inv₀,
     div_eq_mul_inv,mul_right_comm] using h i j
 · intro h i j
   simpa only [Eigen,AlgEquiv.mapMatrix_apply,Matrix.map_apply,AlgEquiv.coe_toAlgHom,diagScale,
     Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_mul,map_mul,Units.val_inv_eq_inv_val,map_inv₀,
     div_eq_mul_inv,mul_right_comm] using congrArg (fun M:Sq n K=>M i j) h
lemma matrix_map_inverse {R S:Type} [CommRing R] [CommRing S] (g:R ≃+* S) (A:Sq n R):g.mapMatrix A⁻¹=(g.mapMatrix A)⁻¹:=by
 simp only [Matrix.nonsing_inv_eq_ringInverse]
 by_cases h:IsUnit A
 · obtain ⟨a,rfl⟩:=h;let u:(Sq n S)ˣ:=Units.map (g.mapMatrix (m:=Fin n)).toMonoidHom a;change g.mapMatrix (Ring.inverse (a:Sq n R))=Ring.inverse (u:Sq n S);rw [Ring.inverse_unit,Ring.inverse_unit];rfl
 · rw [Ring.inverse_non_unit _ h,map_zero,Ring.inverse_non_unit _ (fun hu=>h (by exact (g.mapMatrix.symm_apply_apply A)▸hu.map (g.mapMatrix (m:=Fin n)).symm.toMonoidHom))]
lemma cov_inv (σ:K ≃ₐ[ℚ] K) (r c:Fin n→ℚˣ) (A:Sq n K) (h:Cov σ.toAlgHom r c A):Cov σ.toAlgHom c r A⁻¹:=by rw [cov_matrix] at h ⊢;change σ.toRingEquiv.mapMatrix A⁻¹=_;rw [matrix_map_inverse,show σ.toRingEquiv.mapMatrix A=_ from h,Matrix.mul_inv_rev,Matrix.mul_inv_rev];rw [diagScale_inv,diagScale_inv];simp [Matrix.mul_assoc]
lemma rE (u v w:Perm n) (r:Fin n→ℚˣ):∃ σ:a1 (af u v w) ≃ₐ[ℚ] a1 (af u v w),(∀ i j,σ (aH u v w i j)=algebraMap ℚ _ (↑(r i / r j):ℚ)*aH u v w i j)∧∀ i j,σ (aE u v w i j)=algebraMap ℚ _ (↑(r i / r j):ℚ)*aE u v w i j:=by
 let d:=af u v w;let A:=al (d:=d) (ap v (ar w)) 0;let B:=al (d:=d) (ap u (ar w)) A.2
 obtain ⟨gA,cA,_,_,hA⟩:=columns_plan (d:=d) (ap v (ar w)) 0 r (fun _=>1)
 obtain ⟨gB,cB,old,le,hB⟩:=columns_plan (d:=d) (ap u (ar w)) A.2 r gA;let l:=aO w
 let g (j:ℕ):=if j< B.2 then gB j else
   if h:j-B.2< l.length then r (l[j-B.2]).1 / r (l[j-B.2]).2 else 1
 let σ:=fW (d:=d) g
 have scB:Scales σ.toAlgHom gB B.2:=by
   intro j hj;change σ (parameter d j)=_;rw [show σ (parameter d j)=_ from dQ g j,show g j=gB j from if_pos hj]
 have scA:Scales σ.toAlgHom gA A.2:=fun j hj=>old j hj▸scB j (lt_of_lt_of_le hj le)
 have st:Cov σ.toAlgHom r r (aF d w B.2):=by
   intro i j;rw [bL];apply (cov_one σ.toAlgHom r i j).add
   by_cases h:(i,j)∈l
   · have hlt:=List.idxOf_lt_length_of_mem h;rw [if_pos h]
     have he:g (B.2+l.idxOf (i,j))=r i / r j:=by
       simp [g,l.getElem_idxOf,hlt]
     rw [← he];exact dQ g _
   · rw [if_neg h]; simp [Eigen]
 exact ⟨σ,echelon_cov σ.toAlgHom w A.1 (hA _ scA),(echelon_cov σ.toAlgHom w A.1 (hA _ scA)).mul st |>.mul
   (cov_inv σ _ _ _ (echelon_cov σ.toAlgHom w B.1 (hB _ scB)))⟩
end JointAction
def dL (K:Type) [Field K] [Algebra ℚ K] (t:ℚˣ) (a:ℤ):K :=
 algebraMap ℚ K ((t^a:ℚˣ):ℚ)
lemma kt {K:Type} [Field K] [Algebra ℚ K] (t:ℚˣ) (a b:ℤ):dL K t (a+b)=dL K t a*dL K t b:=by simp only [dL,zpow_add,Units.val_mul,map_mul]
lemma mP {K ι:Type} [Field K] [Algebra ℚ K] (t:ℚˣ) (a:ι→ℤ) (s:Finset ι):dL K t (∑ i∈s,a i)=∏ i∈s,dL K t (a i):=by
 classical
 induction s using Finset.induction_on with
|empty=>simp [dL]
|insert i s hi ih=>simp [hi,kt,ih]
lemma ry (f:Fin n→ℤ) (t:ℚˣ) (u v w:Perm n):∃ σ:a1 (af u v w) ≃ₐ[ℚ] a1 (af u v w),(∀ i:aj n,σ (aq u v w (X i))=dL _ t (f i.1.2 - f i.1.1)*aq u v w (X i))∧∀ I,σ (aw u v w I)=dL _ t (bJ f I - bJ f (ah w))*aw u v w I:=by
 let K:=a1 (af u v w)
 obtain ⟨σ,flag,grp⟩:=rE u v w (fun i=>t^(-f i))
 refine ⟨σ,fun i=>?_,fun I=>?_⟩
 · simp only [aq,aeval_X,grp,dL]
   rw [div_eq_mul_inv,← zpow_sub,show -f i.1.1 - -f i.1.2=f i.1.2 - f i.1.1 by omega]
 · let A:=(aH u v w).submatrix id w;have minor (j:Fin n) :
       σ (a8 A j.isLt (I j)) =
         dL K t ((∑ l,-f (I j l))+∑ l,f (ah w j l))*a8 A j.isLt (I j):=by
     let B:=A.submatrix (I j) (Fin.castLE j.isLt)
     let r:=fun l=>dL K t (-f (I j l))
     let c:=fun l=>dL K t (f (ah w j l))
     have mapped:σ.mapMatrix B=Matrix.of (fun i j=>r i*((Matrix.of fun i j=>c j*B i j) i j)):=by
       ext i l;change σ (aH u v w _ _)=r i*(c l*B i l);rw [flag,← mul_assoc]
       congr 1
       change algebraMap ℚ K ((t^_ / t^_:ℚˣ):ℚ)=_;simp only [id_eq]
       rw [div_eq_mul_inv,← zpow_sub,show -f (I j i) - -f (w (Fin.castLE j.isLt l)) =
           -f (I j i)+f (ah w j l) by unfold ah; omega]
       exact kt ..
     change σ B.det=_*B.det;rw [AlgEquiv.map_det,mapped,Matrix.det_mul_column,Matrix.det_mul_row,kt,mP,mP,mul_assoc]
   simp only [aw,map_prod];change (∏ j,σ (a8 A j.isLt (I j)))=_;simp_rw [minor];rw [Finset.prod_mul_distrib,← mP]
   congr 2
   simp [bJ,Finset.sum_add_distrib,sub_eq_add_neg]
lemma pC {K:Type} [Field K] [Algebra ℚ K] (σ:K ≃ₐ[ℚ] K) (a:K) (ha:a≠0):∃ τ:aJ K →ₐ[ℚ] aJ K,(∀ b:K,τ (algebraMap K _ b)=algebraMap K _ (σ b))∧τ (coneX K)=algebraMap K _ a*coneX K:=by
 let:=invertibleOfNonzero ha;let e:=(Polynomial.mapAlgEquiv σ).trans ((Polynomial.algEquivCMulXAddC a 0).restrictScalars ℚ);let τ:aJ K ≃ₐ[ℚ] aJ K:=IsFractionRing.algEquivOfAlgEquiv e
 refine ⟨τ.toAlgHom,fun b=>?_,?_⟩
 · rw [IsScalarTower.algebraMap_apply K (Polynomial K) (aJ K)];change IsFractionRing.algEquivOfAlgEquiv e (algebraMap (Polynomial K) _ _)=_;rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,IsScalarTower.algebraMap_apply K (Polynomial K) (aJ K)];simp [e,Polynomial.algebraMap_eq]
 · change IsFractionRing.algEquivOfAlgEquiv e (algebraMap (Polynomial K) _ _)=_;rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,IsScalarTower.algebraMap_apply K (Polynomial K) (aJ K)];simp [e,coneX,Polynomial.algebraMap_eq]
abbrev coneAlgebra (k K:Type) [Field k] [Field K] [Algebra k K]:Algebra k (aJ K):=inferInstance
lemma fx (f:Fin n→ℤ) (hf:StrictMono f) (C:ℕ) (hC:∀ I,0<(C:ℤ)+bJ f I) (u v w:Perm n):am (aA C (aI f) (bJ f)) (a5 u v w):=by
 let K:=a1 (af u v w);let φ:=aq u v w;let z:=aw u v w;let _:Algebra ℚ (aJ K):=coneAlgebra ℚ K;let ψ:=bb φ z;apply kH.mpr
 constructor <;> intro p hp l <;> refine @TS.eW _ _ _ _ ψ _ ?_ p hp l
 · intro s hs;obtain ⟨τ,base,px⟩:=pC (AlgEquiv.refl (R:=ℚ) (A₁:=K)) (algebraMap ℚ K s) ((map_ne_zero (algebraMap ℚ K)).mpr hs);dsimp only [K] at base px
   refine ⟨τ,?_⟩
   rintro (i|j)
   · simp [ψ,bb,pDeg,base]
   · simp only [ψ,bb,aeval_X,Sum.elim_inr,pDeg,map_mul,px,base,AlgEquiv.coe_refl,pow_one];rw [← IsScalarTower.algebraMap_apply ℚ K (aJ K),mul_assoc]
     exact congrArg (fun q=>q*_) (DFunLike.congr_fun (Subsingleton.elim _ _) s:(algebraMap ℚ (aJ K)) s=_)
 · intro s hs;let t:=Units.mk0 s hs;obtain ⟨σ,b,h⟩:=ry f t u v w;let a:=(C:ℤ)+bJ f (ah w)
   obtain ⟨τ,base,px⟩:=pC σ (dL K t a) (by exact (map_ne_zero (algebraMap ℚ K)).mpr (t^a).ne_zero)
   have nat (m:ℕ):algebraMap K (aJ K) (dL K t (m:ℤ))=(algebraMap ℚ _ s)^m:=by
     simp only [dL,t,zpow_natCast,Units.val_pow_eq_pow_val,Units.val_mk0,map_pow,← IsScalarTower.algebraMap_apply]
   refine ⟨τ,?_⟩
   rintro (i|j)
   · simp only [ψ,bb,aeval_X,Sum.elim_inl,base,φ,b,map_mul,aA];rw [← nat]
     congr 3
     exact (Int.toNat_of_nonneg (sub_nonneg.mpr (hf i.2).le)).symm
   · simp only [ψ,bb,aeval_X,Sum.elim_inr,map_mul,px,base,z,h,aA];rw [← nat,Int.toNat_of_nonneg (hC j).le]
     have eq:dL K t ((C:ℤ)+bJ f j) =
         dL K t a*dL K t (bJ f j - bJ f (ah w)):=by
       rw [← kt]
       congr 1
       dsimp [a];omega
     rw [eq,map_mul];ring
lemma gk (f:Fin n→ℤ) (hf:StrictMono f) (C:ℕ) (hC:∀ I,0<(C:ℤ)+bJ f I) {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):(∏ i:aj n,(aI f i:ℚ))*bX (aI f) (bJ f) C (a5 u v w)=c2 a3 f hf u v w :=
 r9 a3 u v w hu hv f hf _ _ ((dr hu hv).trans_ne one_ne_zero)
   (gi hu hv) _ C hC (fx f hf C hC u v w)
lemma g0 {R:Type} [CommRing R] [Nontrivial R] (z:Perm n) {a b:Fin n} (ab:a< b) (G:Sq n R) (side:(a9 G∧z a< z b)∨(a9 G.transpose∧z b< z a)) (t:R):Associated (t^(b.val - a.val)) (∏ j:Fin n,a8 (G*bW z a b t) j.isLt (ah (z*Equiv.swap a b) j)):=by
 rw [← nO ab G side t];apply Associated.prod;intro j _
 by_cases hit:a≤ j∧j< b
 · rw [if_pos hit];rfl
 rw [if_neg hit];let A:=G*bW z a b t;let c:=Fin.castLE j.isLt
 by_cases hi:b≤ j
 · let a':Fin (j.val+1):=⟨a.val,Nat.lt_succ_of_le (ab.le.trans hi)⟩;let b':Fin (j.val+1):=⟨b.val,Nat.lt_succ_of_le hi⟩;let e:=Equiv.swap a' b';let B:=A.submatrix (z∘c) c
   have commute (i:Fin (j.val+1)):c (e i)=Equiv.swap a b (c i):=by
     by_cases ha:i=a'
     · subst i; simp [e,c,a',b']
     by_cases hb:i=b'
     · subst i; simp [e,c,a',b']
     have h1:c i≠a:=fun h=>ha (Fin.ext (congrArg (fun x:Fin n=>x.val) h))
     have h2:c i≠b:=fun h=>hb (Fin.ext (congrArg (fun x:Fin n=>x.val) h))
     simp [e,Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne h1 h2]
   have eq:A.submatrix (ah (z*Equiv.swap a b) j) c=B.submatrix e id:=by
     ext i l;change A (z (Equiv.swap a b (c i))) (c l)=A (z (c (e i))) (c l);rw [commute]
   change Associated B.det (A.submatrix _ c).det;rw [eq,Matrix.det_permute]
   refine ⟨Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign e),?_⟩
   simp [mul_comm]
 · have ja:j< a:=lt_of_not_ge (fun h=>hit ⟨h,lt_of_not_ge hi⟩)
   have rows:(fun i=>z (c i))=ah (z*Equiv.swap a b) j:=by
     funext i;have h:c i≤ j:=Nat.le_of_lt_succ i.isLt;change z (c i)=z (Equiv.swap a b (c i));rw [Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt h ja).ne (lt_of_le_of_lt h (ja.trans ab)).ne]
   change Associated (a8 A _ (fun i=>z (c i))) _
   rw [rows]
abbrev a7 (n:ℕ):=ak ℚ (aj n) (aB n)
lemma k4 {P Q:Ideal (a7 n)} [P.IsPrime] [Q.IsPrime] (le:P≤ Q):IsDomain (bQ P Q):=by have:=Ideal.isPrime_map_of_isLocalizationAtPrime (S:=Localization.AtPrime Q) Q le;exact Ideal.Quotient.isDomain _
lemma localRingOn_nonzero {P Q:Ideal (a7 n)} [P.IsPrime] [Q.IsPrime] (le:P≤ Q) {x:a7 n} (nx:x∉P):algebraMap _ (bQ P Q) x≠0:=by intro eq;have h:=(Ideal.Quotient.eq_zero_iff_mem).mp eq;apply nx;rw [← Ideal.under_map_of_isLocalizationAtPrime (S:=Localization.AtPrime Q) Q le];exact h
def b0 (z:Perm n) (r j:Fin n):a7 n :=
 X (Sum.inr (Function.update (ah z) j (aN z j r)))
lemma mX {K:Type} [Field K] (A:Sq n K) (z:Perm n) (s:Fin n→ K):∃ B:Sq n K,B.IsUpperTriangular∧∀ r j,(A*B) r j=s j*a8 A j.isLt (aN z j r):=by
 let c (j:Fin n):=Fin.castLE j.isLt;let M (j:Fin n):=A.submatrix (z∘c j) (c j);let a (j:Fin n) (i:Fin (j.val+1)):=(M j).adjugate i (Fin.last j.val)
 let B:Sq n K:=fun i j=>if h:i≤ j then s j*a j ⟨i.val,Nat.lt_succ_of_le h⟩ else 0
 refine ⟨B,fun i j h=>dif_neg h.not_ge,?_⟩
 intro r j;let x (i:Fin (j.val+1)):=A r (c j i)
 have update:(M j).updateRow (Fin.last j.val) x=A.submatrix (aN z j r) (c j):=by
   ext i l
   by_cases h:i=Fin.last j.val
   · subst i; simp [aN,x]
   · have ne:i.val≠j.val:=fun H=>h (Fin.ext H)
     simp [Matrix.updateRow_ne h,aN,M,c,ne]
 have C:=congrFun (Matrix.cramer_eq_adjugate_mulVec (M j).transpose x) (Fin.last j.val);rw [Matrix.cramer_transpose_apply,update,← Matrix.adjugate_transpose] at C;have H:a8 A j.isLt (aN z j r)=∑ i,a j i*x i:=C;rw [H,Finset.mul_sum,Matrix.mul_apply];apply Eq.symm;apply Fintype.sum_of_injective (c j) (Fin.castLE_injective _) _ _
 · intro l hl
   have ne:¬ l≤ j:=fun h=>hl ⟨⟨l.val,Nat.lt_succ_of_le h⟩,rfl⟩
   simp [B,ne]
 · intro i;have le:c j i≤ j:=Nat.le_of_lt_succ i.isLt;simp only [B,dif_pos le,x];change s j*(a j i*A r (c j i))=A r (c j i)*(s j*a j i);ring
lemma pM {A K:Type} [CommRing A] [Field K] (φ:A →+* K) (Q:Ideal A) [Q.IsPrime] (le:RingHom.ker φ≤ Q):∃ e:bQ (RingHom.ker φ) Q →+* K,Function.Injective e∧∀ x:A,e (algebraMap A _ x)=φ x:=by
 let S:=Localization.AtPrime Q
 have unit (s:Q.primeCompl):IsUnit (φ s):=isUnit_iff_ne_zero.mpr (fun h=>s.2 (le h))
 let g:S →+* K:=IsLocalization.lift unit
 have under:(RingHom.ker g).under A=RingHom.ker φ:=by
   ext x;change g (algebraMap A S x)=0↔ φ x=0;rw [IsLocalization.lift_eq]
 have ker:(RingHom.ker φ).map (algebraMap A S)=RingHom.ker g:=by
   rw [← under,IsLocalization.map_under Q.primeCompl]
 let e:=(RingHom.kerLift g).comp (Ideal.quotEquivOfEq ker).toRingHom
 refine ⟨e,(RingHom.kerLift_injective g).comp (Ideal.quotEquivOfEq ker).injective,fun x=>?_⟩
 exact IsLocalization.lift_eq unit x
lemma fL {u v w:Perm n} (z:Perm n) (r j:Fin n):let A:=(aH u v w).submatrix id w
   let m (i:Fin n):=a8 A i.isLt (ah z i);let k:=a1 (af u v w)
   bb (aq u v w) (aw u v w) (b0 z r j) =
     coneX k*algebraMap k _ ((∏ i∈Finset.univ.erase j,m i)*a8 A j.isLt (aN z j r)):=by
 simp only [b0,bb,aeval_X,Sum.elim_inr,aw]
 congr 2
 rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
 congr 1
 exact Finset.prod_congr rfl fun i hi=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
lemma k1 (z:Perm n) (j:Fin n):b0 z (z j) j=ax z:=by
 have same:aN z j (z j)=ah z j:=by
   funext l;dsimp [aN,ah]
   split
   · rename_i h
     rw [show Fin.castLE j.isLt l=j from Fin.ext h]
   · rfl
 simp [b0,same,ax]
lemma k0 {u v w:Perm n} (z:Perm n) {i j:Fin n} (h:i< j):b0 z (z i) j∈a5 u v w:=by
 change bb _ _ _=0;rw [fL];let a:Fin (j.val+1):=⟨i.val,Nat.lt_succ_of_lt h⟩
 have ne:a≠Fin.last j.val:=fun eq=>h.ne (Fin.ext (congrArg (fun x:Fin (j.val+1)=>x.val) eq))
 have eq:aN z j (z i) a=aN z j (z i) (Fin.last j.val):=by
   simp [a,aN]
 have hz:a8 ((aH u v w).submatrix id w) j.isLt (aN z j (z i))=0 :=
   Matrix.det_zero_of_row_eq ne (funext fun l=>congrArg (fun r=>aH u v w r (w (Fin.castLE j.isLt l))) eq)
 simp [hz]
lemma p8 {u v w:Perm n} {Q:Ideal (a7 n)} [Q.IsPrime] (le:a5 u v w≤ Q) (z:Perm n) (hz:ax z∉Q):let R:=bQ (a5 u v w) Q
   let ρ:=algebraMap (a7 n) R
   ∃ (c:Rˣ) (N:Sq n R),↑c=ρ (ax z)∧(∀ r j,N r j=↑c⁻¹*ρ (b0 z r j)) ∧
     (∀ j,N (z j) j=1)∧(N.submatrix z id).IsLowerTriangular ∧
     (∀ k (h:k≤ n) I,a8 N h I≠0 →
       a8 ((aH u v w).submatrix id w) h I≠0) ∧
     ∀ p:Perm n,ρ (ax p)=↑c*∏ j:Fin n,a8 N j.isLt (ah p j):=by
 let K:=a1 (af u v w);let F:=aJ K;let A:=(aH u v w).submatrix id w;let _:Algebra ℚ (aJ K):=coneAlgebra ℚ K;let φ:=(bb (aq u v w) (aw u v w)).toRingHom;let P:=a5 u v w;let R:=bQ P Q;let ρ:=algebraMap (a7 n) R;let ι:=algebraMap K F;have dom:IsDomain R:=k4 le;obtain ⟨e,inj,comm⟩:∃ e:R →+* F,Function.Injective e∧∀ x,e (ρ x)=φ x:=pM φ Q le;have unit:=(IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (ax z)).2 hz;obtain ⟨c,hc⟩:=unit.map (Ideal.Quotient.mk (P.map (algebraMap _ (Localization.AtPrime Q))));change (c:R)=ρ (ax z) at hc
 let N:Sq n R:=fun r j=>↑c⁻¹*ρ (b0 z r j)
 have diag (j:Fin n):N (z j) j=1:=by simp [N,k1,← hc]
 have low:(N.submatrix z id).IsLowerTriangular:=by
   intro i j h;have H:=k0 (u:=u) (v:=v) (w:=w) z h;have zero:ρ (b0 z (z i) j)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ H);change ↑c⁻¹*ρ (b0 z (z i) j)=0;rw [zero,mul_zero]
 let m (j:Fin n):=a8 A j.isLt (ah z j)
 obtain ⟨B,upper,ent⟩:=mX A z (fun j=>∏ i∈Finset.univ.erase j,m i)
 let scale:F:=e (↑c⁻¹:R)*coneX K
 have evalN (r j):e (N r j)=scale*ι ((A*B) r j):=by
   rw [ent];change e ((↑c⁻¹:R)*ρ _)=_;rw [map_mul,comm];change e (↑c⁻¹:R)*bb _ _ (b0 z r j)=_;rw [fL];exact (mul_assoc ..).symm
 let wt (k:ℕ) (h:k≤ n):=scale^k*ι (∏ i:Fin k,B (Fin.castLE h i) (Fin.castLE h i));have ev {k:ℕ} (h:k≤ n) (I:Fin k→ Fin n) :
     e (a8 N h I)=wt k h*ι (a8 A h I):=by
   let U:=(A*B).submatrix I (Fin.castLE h)
   have H:e.mapMatrix (N.submatrix I (Fin.castLE h)) =
       Matrix.of (fun i j=>(fun _:Fin k=>scale) i*(ι.mapMatrix U) i j) :=
     Matrix.ext fun i j=>evalN _ _
   rw [show e (a8 N h I)=(e.mapMatrix (N.submatrix I (Fin.castLE h))).det from e.map_det _,H,Matrix.det_mul_column,← RingHom.map_det,Finset.prod_const,Finset.card_univ,Fintype.card_fin];change _*ι (a8 (A*B) h I)=_;rw [b5 _ _ upper,map_mul];dsimp only [wt];ring
 refine ⟨c,N,hc,fun _ _=>rfl,diag,low,?_,?_⟩
 · intro k h I hn hz';change a8 A h I=0 at hz'
   exact hn (inj (by rw [ev,hz',map_zero,mul_zero,map_zero]))
 · let scaleAll:=∏ j:Fin n,wt (j.val+1) j.isLt
   have prod (p:Perm n):e (∏ j:Fin n,a8 N j.isLt (ah p j)) =
       scaleAll*ι (aw u v w (ah p)):=by
     simp only [map_prod,ev,Finset.prod_mul_distrib,scaleAll,aw];rfl
   have one:(∏ j:Fin n,a8 N j.isLt (ah z j))=1:=by
     apply Finset.prod_eq_one;intro j _;let D:=N.submatrix (ah z j) (Fin.castLE j.isLt)
     have hd:D.IsLowerTriangular:=fun _ _ h=>low (show Fin.castLE j.isLt _< Fin.castLE j.isLt _ from h)
     change D.det=1;rw [Matrix.det_of_isLowerTriangular _ hd]
     exact Finset.prod_eq_one fun i _=>diag _
   have sz:=prod z;rw [one,map_one] at sz
   have E (p:Perm n):e (ρ (ax p))=coneX K*ι (aw u v w (ah p)):=by
     rw [comm];simp [φ,ax,bb];rfl
   intro p;apply inj;rw [E,map_mul,prod,hc,E]
   calc
     _=(coneX K*ι (aw u v w (ah p)))*1:=(mul_one _).symm
     _=_:=by rw [sz]; ring
def lA (P Q:Ideal (a7 n)) [Q.IsPrime] (z p:Perm n) (a b:Fin n) (output:Bool):Prop :=
 let R:=bQ P Q
 P≤ Q∧∃ L:Sq n R,(∀ i,L i i=1)∧L.IsLowerTriangular ∧
   (if output then L.submatrix z.symm id∈bN p else L.submatrix z.symm id∈b4 p) ∧
   Q.map (algebraMap (a7 n) R)≤ Ideal.span {L b a} ∧
   Associated (∏ j:Fin n,a8 (L.submatrix z.symm id) j.isLt (ah p j))
     (algebraMap (a7 n) R (ax p))
def cU (P Q:Ideal (a7 n)) (z:Perm n) (a b:Fin n):Prop :=
 P≤ Q∧∀ x∈Q,∃ s∉Q,s*x∈P⊔Ideal.span {b0 z (z b) a}
def hY (n:ℕ):Prop :=
 ∀ (u v w z:Perm n) (a b:Fin n),a< b →
   (w=z*Equiv.swap a b→ inversionLength w=inversionLength z+1→ a3 u z→ a3 v z →
     cU (a5 u v w) (a5 u v z) z a b) ∧
   (z=v*Equiv.swap a b→ inversionLength z=inversionLength v+1→ a3 u w→ a3 z w →
     cU (a5 u v w) (a5 u z w) z a b)
lemma fQ {u v w z p:Perm n} {a b:Fin n} {out:Bool} {Q:Ideal (a7 n)} [Q.IsPrime] (hv:a3 v w) (side:(out=true∧p=w)∨(out=false∧p=v)) (hz:ax z∉Q) (contains:cU (a5 u v w) Q z a b):lA (a5 u v w) Q z p a b out:=by
 let P:=a5 u v w;let R:=bQ P Q;let ρ:=algebraMap (a7 n) R;let y:=b0 z (z b) a;obtain ⟨le,kernel⟩:=contains;obtain ⟨c,N,_,entries,diag,low,transfer,sectionEq⟩:=p8 le z hz;let L:=N.submatrix z id
 have raw:L.submatrix z.symm id=N:=by ext; simp [L]
 refine ⟨le,L,diag,low,?_,?_,?_⟩
 · have rich:=dC hv _ _ (m0 (u:=u) hv);rw [raw];rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact fun k h I hn=>rich.1 k h I ((go (u:=u) hv _ _).1 (transfer k h I hn))
   · exact fun k h I hn=>rich.2 k h I ((go (u:=u) hv _ _).1 (transfer k h I hn))
 · change Q.map ρ≤ Ideal.span {N (z b) a};rw [entries,Ideal.span_singleton_mul_left_unit c⁻¹.isUnit];apply Ideal.map_le_iff_le_comap.mpr
   have sub:P⊔Ideal.span {y}≤(Ideal.span {ρ y}).comap ρ:=by
     refine sup_le (fun x hx=>?_) ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
     change ρ x∈Ideal.span {ρ y};rw [show ρ x=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)];exact Ideal.zero_mem _
   intro x hx;obtain ⟨s,hs,eq⟩:=kernel x hx;have U:=((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q s).2 hs).map
     (Ideal.Quotient.mk (P.map (algebraMap _ (Localization.AtPrime Q))))
   have mem:ρ (s*x)∈Ideal.span {ρ y}:=sub eq;rw [map_mul] at mem;exact (Ideal.unit_mul_mem_iff_mem _ U).mp mem
 · rw [raw];exact ⟨c,(mul_comm ..).trans (sectionEq p).symm⟩
def gf (P Q:Ideal (a7 n)) [Q.IsPrime] (p:Perm n) (r:ℕ):Prop :=
 let R:=bQ P Q
 ∃ (_:IsDomain R) (_:IsDiscreteValuationRing R) (π:R) (e:Rˣ),
     Ideal.span {π}=IsLocalRing.maximalIdeal R ∧
       algebraMap _ R (ax p)=↑e*π^r
lemma iO {P Q:Ideal (a7 n)} [P.IsPrime] [Q.IsPrime] {z p:Perm n} {a b:Fin n} {output:Bool} (ab:a< b) (np:ax p∉P) (zeroQ:ax p∈Q) (patch:lA P Q z p a b output) (side:(output=true∧p=z*Equiv.swap a b∧inversionLength p=inversionLength z+1)∨(output=false∧z=p*Equiv.swap a b∧inversionLength z=inversionLength p+1)):gf P Q p (b.val - a.val):=by
 let R:=bQ P Q;obtain ⟨le,L,diag,lower,closed,parameter,sectionEq⟩:=patch;have dom:IsDomain R:=k4 le;have loc:IsLocalRing R:=IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective;let G:=(bH L a b).submatrix z.symm z.symm;let t:=L b a
 have shape:((a9 G∧z a< z b)∨(a9 G.transpose∧z b< z a))∧p=z*Equiv.swap a b:=by
   rcases side with ⟨rfl,eq,len⟩|⟨rfl,eq,len⟩
   · exact ⟨Or.inl ⟨(iG ab eq len L diag lower).mp closed,aP.ascending ab eq len⟩,eq⟩
   · refine ⟨Or.inr ⟨(iK ab eq len L diag lower).mp closed,?_⟩,?_⟩
     · have asc:=aP.ascending ab eq len
       simpa [eq] using asc
     · simp [eq,mul_assoc]
 have line:L.submatrix z.symm id=G*bW z a b t:=by
   rw [f9,Matrix.submatrix_mul_equiv,fZ L ab]
 rw [line,shape.2] at sectionEq;obtain ⟨e,he⟩:=(g0 z ab G shape.1 t).trans sectionEq;rw [← shape.2] at he
 have nz:t≠0:=by
   intro ht;apply localRingOn_nonzero le np;rw [← he,ht,zero_pow (Nat.sub_ne_zero_of_lt ab),zero_mul]
 have maximal:Q.map (algebraMap (a7 n) R)=IsLocalRing.maximalIdeal R:=by
   change Q.map ((Ideal.Quotient.mk _).comp (algebraMap _ (Localization.AtPrime Q)))=_;rw [← Ideal.map_map,Localization.AtPrime.map_eq_maximalIdeal,IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
 have vanish:=Ideal.mem_map_of_mem (algebraMap (a7 n) R) zeroQ;rw [maximal] at vanish
 have gen:Ideal.span {t}=IsLocalRing.maximalIdeal R:=by
   apply le_antisymm _ (maximal▸parameter);apply (Ideal.span_singleton_le_iff_mem _).mpr;change ¬ IsUnit t;intro ht;apply (show ¬ IsUnit _ from vanish);rw [← he];exact (ht.pow _).mul e.isUnit
 have nonfield:¬ IsField R:=by
   intro field;have H:=IsLocalRing.isField_iff_maximalIdeal_eq.mp field;exact nz (Ideal.span_singleton_eq_bot.mp (gen.trans H))
 have principal:(IsLocalRing.maximalIdeal R).IsPrincipal:=⟨t,gen.symm⟩
 have dvr:IsDiscreteValuationRing R :=
   ((IsDiscreteValuationRing.TFAE R nonfield).out 4 0).mp principal
 exact ⟨dom,dvr,t,e,gen,he.symm.trans (mul_comm ..)⟩
lemma gf.localMult_eq {P Q:Ideal (a7 n)} [Q.IsPrime] {p:Perm n} {r:ℕ} (h:gf P Q p r):localMult (P⊔Ideal.span {ax p}) Q=r:=by obtain ⟨_,_,π,e,gen,eq⟩:=h;exact kg P Q _ π e _ gen eq
lemma lQ {u v w z:Perm n} {a b:Fin n} (H:cU (a5 u v w) (a5 u v z) z a b) (ab:a< b) (eq:w=z*Equiv.swap a b) (len:inversionLength w=inversionLength z+1) (uz:a3 u z) (vz:a3 v z):let P:=a5 u v w
   let Q:=a5 u v z
   P⊔Ideal.span {ax w}≤ Q∧gf P Q w (b.val - a.val):=by
 have zw:a3 z w:=.single ⟨a,b,ab,eq,len⟩
 have van:ax w∈a5 u v z:=by
   by_contra hn
   have:=(fU vz hn).2.length_le;omega
 have localChart:=fQ (vz.trans zw) (Or.inl ⟨rfl,rfl⟩) (bI uz vz) H
 exact ⟨sup_le H.1 ((Ideal.span_singleton_le_iff_mem _).mpr van),
   iO ab (bI (uz.trans zw) (vz.trans zw)) van localChart (Or.inl ⟨rfl,eq,len⟩)⟩
lemma m7 {u v w z:Perm n} {a b:Fin n} (H:cU (a5 u v w) (a5 u z w) z a b) (ab:a< b) (eq:z=v*Equiv.swap a b) (len:inversionLength z=inversionLength v+1) (zw:a3 z w):let P:=a5 u v w
   let Q:=a5 u z w
   P⊔Ideal.span {ax v}≤ Q∧gf P Q v (b.val - a.val):=by
 have vz:a3 v z:=.single ⟨a,b,ab,eq,len⟩
 have van:ax v∈a5 u z w:=by
   by_contra hn
   have:=(fU zw hn).1.length_le;omega
 have localChart:=fQ (vz.trans zw) (Or.inr ⟨rfl,rfl⟩) (bi (u:=u) zw) H
 exact ⟨sup_le H.1 ((Ideal.span_singleton_le_iff_mem _).mpr van),
   iO ab (bi (u:=u) (vz.trans zw)) van localChart (Or.inr ⟨rfl,eq,len⟩)⟩
def dn (u v w:Perm n):Finset (Perm n):=by classical exact (ef w).filter fun z=>a3 u z∧a3 v z
def dU (v w:Perm n):Finset (Perm n):=by classical exact (dO v).filter fun z=>a3 z w
def nP (n:ℕ):Prop :=
 ∀ (u v w:Perm n),a3 u w→ a3 v w→ v≠w →
 ∀ Q:Ideal (a7 n),Q.IsPrime→¬ aT ℚ≤ Q→ af u v w≤ ad ℚ Q →
   (a5 u v w⊔Ideal.span {ax v}≤ Q→∃ z∈dU v w,a5 u z w=Q) ∧
   (a5 u v w⊔Ideal.span {ax w}≤ Q→∃ z∈dn u v w,a5 u v z=Q)
lemma o1 {P:Ideal (a7 n)} [P.IsPrime] {F:a7 n} (nz:F∉P) {d:ℕ} (dim:ad ℚ P=d+2) (T:Finset (Ideal (a7 n))) (data:∀ Q∈T,(P⊔Ideal.span {F})≤ Q∧Q.IsPrime∧¬ aT ℚ≤ Q∧ad ℚ Q=d+1) (all:∀ Q:Ideal (a7 n),P⊔Ideal.span {F}≤ Q→ Q.IsPrime→¬ aT ℚ≤ Q→ d+1≤ ad ℚ Q→ Q∈T):os (P⊔Ideal.span {F}) d T:=by
 refine ⟨?_,all⟩
 intro Q mem;obtain ⟨le,prime,rel,dimQ⟩:=data Q mem
 refine ⟨⟨⟨prime,le⟩,?_⟩,rel,dimQ⟩
 rintro J ⟨pj,cut⟩ jq
 by_contra no
 have one:=bB (K:=ℚ) pj prime (lt_of_le_not_ge jq no);have pl:P≤ J:=le_sup_left.trans cut
 have strict:¬ J≤ P:=fun back=>nz (back ((le_sup_right.trans cut) (Ideal.subset_span (by simp))))
 have two:=bB (K:=ℚ) (inferInstance:P.IsPrime) pj (lt_of_le_not_ge pl strict);omega
lemma qS {α:Type} [DecidableEq α] (T:Finset α) (q:α→ Ideal (a7 n)) (inj:Set.InjOn q (T:Set α)) (P:Ideal (a7 n)) (F:a7 n) (D:Ideal (a7 n)→ℚ) (s:ℚ) (M c:α→ℚ) (deg:∀ z∈T,s*D (q z)=M z) (mult:∀ z∈T,(localMult (P⊔Ideal.span {F}) (q z):ℚ)=c z):s*(∑ Q∈T.image q,(localMult (P⊔Ideal.span {F}) Q:ℚ)*D Q)=∑ z∈T,c z*M z:=by
 classical
 rw [Finset.sum_image fun x hx y hy=>inj hx hy,Finset.mul_sum]
 exact Finset.sum_congr rfl fun z hz=>by rw [mult z hz,← deg z hz]; ring
lemma divisorStep_of_topPrimes (patch:hY n) (complete:nP n):pA n:=by
 classical
 intro f hf u v w hu hv ne;let P:=a5 u v w;let d:=af u v w - 1;let C:=segreShift f;let μ:=bJ f;let D:=bX (aI f) μ C (k:=ℚ);let s:=∏ i:aj n,(aI f i:ℚ);have pos:=om (u:=u) hv ne
 have dd:d+1=af u v w:=by dsimp [d]; omega
 have dim:ad ℚ P=d+2:=(cG hu hv).trans (by omega)
 have cp:=complete u v w hu hv ne;have ub:=cE u;have inD (z) (hz:z∈dU v w) :
     let Q:=a5 u z w
     P⊔Ideal.span {ax v}≤ Q∧¬ aT ℚ≤ Q∧ad ℚ Q=d+1 ∧
       (localMult (P⊔Ideal.span {ax v}) Q:ℚ)=ba v z:=by
   obtain ⟨cover,zw⟩:=Finset.mem_filter.mp (show z∈(dO v).filter _ from hz);obtain ⟨a,b,ab,eq,len⟩:=(Finset.mem_filter.mp cover).2;obtain ⟨le,ord⟩:=m7 ((patch u v w z a b ab).2 eq len hu zw) ab eq len zw
   refine ⟨le,fd hu zw,?_,?_⟩
   · rw [cG hu zw,dd];have:=zw.length_le;unfold af;omega
   · rw [ord.localMult_eq,fI ab eq len,Nat.cast_sub (show a.val≤ b.val from ab.le)]
 have outD (z) (hz:z∈dn u v w) :
     let Q:=a5 u v z
     P⊔Ideal.span {ax w}≤ Q∧¬ aT ℚ≤ Q∧ad ℚ Q=d+1 ∧
       (localMult (P⊔Ideal.span {ax w}) Q:ℚ)=ba z w:=by
   obtain ⟨cover,uz,vz⟩:=Finset.mem_filter.mp (show z∈(ef w).filter _ from hz);obtain ⟨a,b,ab,eq,len⟩:=(Finset.mem_filter.mp cover).2;obtain ⟨le,ord⟩:=lQ ((patch u v w z a b ab).1 eq len uz vz) ab eq len uz vz
   refine ⟨le,fd uz vz,?_,?_⟩
   · rw [cG uz vz,dd];have:=vz.length_le;unfold af;omega
   · rw [ord.localMult_eq,fI ab eq len,Nat.cast_sub (show a.val≤ b.val from ab.le)]
 have nzv:=bi (u:=u) hv;have nzw:=bI hu hv
 have ti:=o1 (d:=d) nzv dim ((dU v w).image fun z=>a5 u z w) (by
   rintro Q m
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp m;have H:=inD z hz
   exact ⟨H.1,inferInstance,H.2.1,H.2.2.1⟩) (by
   intro Q le pq rel high
   exact Finset.mem_image.mpr ((cp Q pq rel (dd▸high)).1 le))
 have to':=o1 (d:=d) nzw dim ((dn u v w).image fun z=>a5 u v z) (by
   rintro Q m
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp m;have H:=outD z hz
   exact ⟨H.1,inferInstance,H.2.1,H.2.2.1⟩) (by
   intro Q le pq rel high
   exact Finset.mem_image.mpr ((cp Q pq rel (dd▸high)).2 le))
 let wt:=aA C (aI f) μ
 have cast (p:Perm n):(wt (Sum.inr (ah p)):ℤ)=C+μ (ah p) :=
   Int.toNat_of_nonneg (gX f _).le
 have piece (p:Perm n):ax p∈be ℚ wt (toLex (1,(wt (Sum.inr (ah p)):ℤ))) :=
   isWeightedHomogeneous_X ℚ (e9 wt) _
 have E:=kc (bt hf) (gX f) (incidenceCone_isPrime u v w)
   (fx f hf C (gX f) u v w) (fd hu hv) dim
   _ _ nzv nzw _ _ (cast v) (cast w) (piece v) (piece w) ti to'
 have lead {a b c:Perm n} (ac:a3 a c) (bc:a3 b c) :
     s*D (a5 a b c)=c2 a3 f hf a b c :=
   gk f hf C (gX f) ac bc
 have toW {z} (hz:z∈dU v w):a3 z w:=(Finset.mem_filter.mp hz).2;have fromUV {z} (hz:z∈dn u v w):a3 u z∧a3 v z:=(Finset.mem_filter.mp hz).2
 have I:=qS (dU v w) (fun z=>a5 u z w)
   (fun _ hx _ hy=>iS (toW hx) (toW hy)) P (ax v) D s
   (fun z=>c2 a3 f hf u z w) (ba v) (fun _ hz=>lead hu (toW hz)) (fun z hz=>(inD z hz).2.2.2)
 have O:=qS (dn u v w) (fun z=>a5 u v z) (fun _ hx _ hy =>
   ip (fromUV hx).1 (fromUV hx).2 (fromUV hy).1 (fromUV hy).2) P (ax w) D s
   (fun z=>c2 a3 f hf u v z) (fun z=>ba z w) (fun _ hz=>lead (fromUV hz).1 (fromUV hz).2)
   (fun z hz=>(outD z hz).2.2.2)
 have fillI:(∑ z∈dU v w,ba v z*c2 a3 f hf u z w) =
     ∑ z∈dO v,ba v z*c2 a3 f hf u z w:=by
   apply Finset.sum_subset (Finset.filter_subset ..);intro z hz hn
   have no:¬ a3 z w:=fun m=>hn (Finset.mem_filter.mpr ⟨hz,m⟩)
   simp [c2,no]
 have fillO:(∑ z∈dn u v w,ba z w*c2 a3 f hf u v z) =
     ∑ z∈ef w,ba z w*c2 a3 f hf u v z:=by
   apply Finset.sum_subset (Finset.filter_subset ..);intro z hz hn
   have no:¬ (a3 u z∧a3 v z):=fun m=>hn (Finset.mem_filter.mpr ⟨hz,m⟩)
   simp [c2,no]
 dsimp only;rw [← fillI,← fillO,← I,← O,← lead hu hv,← m3]
 linear_combination s*E
end
end OMA.S_arxiv_2608_17378.SW
namespace OMA.S_arxiv_2608_17378.SW
open MvPolynomial SS GD RI RC
noncomputable section
variable {n:ℕ}
lemma qA {R:Type} [CommRing R] (A:Sq n R) {k:ℕ} (h:k< n) (S:Fin k→ Fin n) (J:Fin (k+1)→ Fin n):a8 A h.le S*a8 A h J=∑ i:Fin (k+1),(-1:R)^(i.val+k)*a8 A h (Fin.lastCases (J i) S)*a8 A h.le (J∘i.succAbove):=by
 classical
 let l:=Fin.last k;let D:=A.submatrix J (Fin.castLE h);let B (r:Fin n):=A.submatrix (Fin.lastCases r S) (Fin.castLE h);let c (j:Fin (k+1)):=(-1:R)^(k+j.val)*((B (J l)).submatrix l.succAbove j.succAbove).det
 have cofactor (r:Fin n):(B r).det=∑ j,c j*A r (Fin.castLE h j):=by
   rw [Matrix.det_succ_row _ l]
   refine Finset.sum_congr rfl fun j _=>?_
   have e:(B r).submatrix l.succAbove j.succAbove=(B (J l)).submatrix l.succAbove j.succAbove:=by
     ext a b;simp [B,l]
   rw [e];simp [B,c,l,mul_right_comm]
 have cl:c l=a8 A h.le S:=by
   have e:(B (J l)).submatrix l.succAbove l.succAbove=A.submatrix S (Fin.castLE h.le):=by
     ext a b;simp [B,l]
   unfold c;rw [e];simp [l,pow_add,a8,← mul_pow]
 let E:=D.updateCol l (fun i=>(B (J i)).det)
 have ed:E.det=c l*D.det:=by
   simpa only [E,cofactor,smul_eq_mul,D,Matrix.submatrix_apply] using Matrix.det_updateCol_sum D l c
 rw [← cl];change c l*D.det=_;rw [← ed,Matrix.det_succ_column _ l]
 refine Finset.sum_congr rfl fun i _=>?_
 have e:E.submatrix i.succAbove l.succAbove=A.submatrix (J∘i.succAbove) (Fin.castLE h.le):=by
   ext a b;simp [E,l,D,Matrix.updateCol_ne,Fin.castSucc_ne_last]
 rw [e];simp [E,B,l,a8]
abbrev Z (I:aB n):a7 n:=X (Sum.inr I)
lemma sl {u v w:Perm n} {Q:Ideal (a7 n)} [Q.IsPrime] (le:a5 u v w≤ Q) (I:aB n) (nz:Z I∉Q) {k:ℕ} (h:k+1< n):let a:Fin n:=⟨k,by omega⟩
   let b:Fin n:=⟨k+1,h⟩
   ∃ i:Fin (k+2),Z (Function.update I b (Fin.lastCases (I b i) (I a)))∉Q:=by
 classical
 let a:Fin n:=⟨k,by omega⟩
 let b:Fin n:=⟨k+1,h⟩;let V (i:Fin (k+2)):=Function.update I b (Fin.lastCases (I b i) (I a));let U (i:Fin (k+2)):=Function.update I a (I b∘i.succAbove);let c (i:Fin (k+2)):a7 n:=(-1)^(i.val+(k+1))
 have rel:Z I*Z I - ∑ i,c i*Z (V i)*Z (U i)∈a5 u v w:=by
   let A:=(aH u v w).submatrix id w;let m (j:Fin n) (s:Fin (j.val+1)→ Fin n):=a8 A j.isLt s;let prod (j:Fin n):=∏ l∈Finset.univ.erase j,m l (I l);have one (j:Fin n) (x:Fin (j.val+1)→ Fin n) :
       aw u v w (Function.update I j x)=prod j*m j x:=by
     unfold aw;rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
     congr 1
     exact Finset.prod_congr rfl fun l hl=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
   have raw (j:Fin n):aw u v w I=prod j*m j (I j) :=
     (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
   let K:=a1 (af u v w);let e:=algebraMap K (aJ K);let φ:=bb (aq u v w) (aw u v w)
   have act (J:aB n):φ (Z J)=coneX K*e (aw u v w J):=by
     simp [φ,Z,bb,e,K]
   change φ _=0;simp only [map_sub,map_sum,map_mul,act,c,map_pow,map_neg,map_one,sub_eq_zero];have ex:=congrArg e (qA A h (I a) (I b));change e (m a (I a)*m b (I b))=e _ at ex;simp only [map_sum,map_mul,map_pow,map_neg,map_one] at ex
   calc
     _=((coneX K)^2*e (prod b)*e (prod a))*(e (m a (I a))*e (m b (I b))):=by
       conv_lhs=>lhs; rw [raw a,map_mul]
       conv_lhs=>rhs; rw [raw b,map_mul]
       ring
     _=_:=by
       rw [ex,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [V,U];rw [one,one,map_mul,map_mul];change _=(-1:aJ K)^_*(coneX K*(e (prod b)*e _))*(coneX K*(e (prod a)*e _));ring
 change ∃ i,Z (V i)∉Q
 by_contra! no
 apply nz
 apply (Ideal.IsPrime.mem_or_mem (inferInstance:Q.IsPrime) (x:=Z I) (y:=Z I) ?_).elim id id
 apply (Q.sub_mem_iff_left ?_).mp (le rel)
 apply Q.sum_mem;intro i _;exact Q.mul_mem_right _ (Q.mul_mem_left _ (no i))
lemma q5 {u v w:Perm n} {Q:Ideal (a7 n)} (le:a5 u v w≤ Q) {I:aB n} (nz:Z I∉Q) (j:Fin n):Function.Injective (I j):=by
 intro l s eq
 by_contra ne
 apply nz;apply le
 have zero:a8 ((aH u v w).submatrix id w) j.isLt (I j)=0 :=
   Matrix.det_zero_of_row_eq ne (funext fun i=>congrArg
     (fun r=>aH u v w r (w (Fin.castLE j.isLt i))) eq)
 have z:aw u v w I=0 :=
   Finset.prod_eq_zero (Finset.mem_univ j) zero
 change bb _ _ (X _)=0;simp [bb,z]
lemma so {u v w:Perm n} {Q:Ideal (a7 n)} [Q.IsPrime] (le:a5 u v w≤ Q) (I:aB n) (nz:Z I∉Q) (k:ℕ):∃ (p:Perm n) (J:aB n),Z J∉Q∧∀ j:Fin n,j.val< k→ J j=ah p j:=by
 classical
 induction k with
|zero=>exact ⟨1,I,nz,fun j h=>by omega⟩
|succ k ih =>
   obtain ⟨p,J,hJ,prev⟩:=ih
   by_cases hn:k< n
   · let j:Fin n:=⟨k,hn⟩
     obtain ⟨J',good,old,rows⟩:∃ J':aB n,Z J'∉Q ∧
         (∀ t:Fin n,t.val< k→ J' t=ah p t) ∧
         ∀ l:Fin k,J' j l.castSucc=p (Fin.castLE hn.le l):=by
       cases k with
      |zero=>exact ⟨J,hJ,prev,fun l=>l.elim0⟩
      |succ k =>
         let a:Fin n:=⟨k,by omega⟩
         obtain ⟨i,hi⟩:=sl le J hJ hn
         refine ⟨_,hi,fun t ht=>?_,fun l=>?_⟩
         · rw [Function.update_of_ne (show t≠j from fun e=>by subst t; exact (Nat.lt_irrefl (k+1)) ht)]; exact prev _ ht
         · change Function.update J j (Fin.lastCases (J j i) (J a)) j l.castSucc=_;simp only [Function.update_self,Fin.lastCases_castSucc];exact congrFun (prev a (Nat.lt_succ_self k)) l
     let r:=J' j (Fin.last k);let b:=p.symm r
     have unused:j≤ b:=by
       by_contra! lt
       let l:Fin k:=⟨b.val,lt⟩;have eq:J' j l.castSucc=J' j (Fin.last k):=(rows l).trans (p.apply_symm_apply r);exact Fin.castSucc_ne_last l (q5 le good j eq)
     let q:=p*Equiv.swap j b
     have qj:q j=r:=by simp [q,b]
     have before (t:Fin n) (ht:t< j):q t=p t:=by
       simp [q,Equiv.swap_apply_of_ne_of_ne ht.ne (ht.trans_le unused).ne]
     refine ⟨q,J',good,fun t ht=>?_⟩
     rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|eq
     · rw [old t lt];funext l
       exact (before _ (show (Fin.castLE t.isLt l).val< j.val from
         lt_of_le_of_lt (Nat.le_of_lt_succ l.isLt) lt)).symm
     · obtain rfl:t=j:=Fin.ext eq;funext l
       refine Fin.lastCases ?_ (fun s=>?_) l
       · exact qj.symm
       · exact (rows s).trans (before _ s.isLt).symm
   · exact ⟨p,J,hJ,fun j _=>prev j (lt_of_lt_of_le j.isLt (Nat.le_of_not_gt hn))⟩
lemma ka {u v w:Perm n} {Q:Ideal (a7 n)} [Q.IsPrime] (le:a5 u v w≤ Q) (rel:¬ aT ℚ≤ Q):∃ p:Perm n,ax p∉Q:=by
 classical
 obtain ⟨I,hI⟩:∃ I:aB n,Z I∉Q:=by
   by_contra! all
   exact rel (Ideal.span_le.mpr (by rintro _ ⟨I,rfl⟩; exact all I))
 obtain ⟨p,J,hJ,eq⟩:=so le I hI n
 have e:J=ah p:=funext fun j=>eq j j.isLt
 rw [e] at hJ;exact ⟨p,hJ⟩
open Matrix
lemma r6 {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (mp:a4 ℚ p u v w≠⊤):let G:=aE u v w
   let N:=(aH u v w).submatrix id w
   ∃ b D,D.IsUpperTriangular∧IsUnit D.det∧G*a0 p b=N*D ∧
     RingHom.ker (aeval (R:=ℚ) (Sum.elim (entries G) b)).toRingHom=a4 ℚ p u v w:=by
 let G:=aE u v w;let a:=entries G;obtain ⟨b,inc,x,D,can,tri,det,eq⟩:=genericData hu hv;have ge:a2 a=G:=aG _ inc.1;have grow (q:Perm n) (y:aj n→ a1 (af u v w)) (C:Sq n _)
     (uc:C.IsUpperTriangular) (dc:IsUnit C.det) (ec:G*a0 q y=a0 w x*C)
     (E:IntermediateField ℚ _) (h:∀ i,Sum.elim a y i∈E):E=⊤:=by
   have hg:∀ i j,G i j∈E:=by
     intro i j;change aE u v w i j∈E;rcases lt_trichotomy i j with l|l|l
     · exact h (.inl ⟨(i,j),l⟩)
     · subst j; rw [inc.1.1]; exact E.one_mem
     · rw [inc.1.2 _ _ l]; exact E.zero_mem
   apply cZ hu hv E _ hg;let:=invertibleOfIsUnitDet C dc
   have back:(G*a0 q y)*C⁻¹=a0 w x:=by rw [ec,mul_nonsing_inv_cancel_right _ _ dc]
   have hx (j):x j∈E.toSubfield:=(flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular uc) back j) ▸
     overRatios (overMul (E:=E.toSubfield) hg (overChart (fun i=>h (.inr i)))) w j
   intro i j;obtain ⟨l,rfl⟩:=w.surjective j;change (aH u v w).submatrix id w i l∈E;rw [can];exact overChart hx i l
 let c:=Sum.elim a b
 have ker:=(fullKernel c (show aa u v w (a2 (c∘Sum.inl))
   (a0 w (c∘Sum.inr)) from ge▸inc) (grow w b D tri det eq)).1
 have mw:a4 ℚ w u v w≠⊤:=ker▸(RingHom.ker_isPrime _).ne_top
 have piv (k):plucker (a0 w b) k p≠0:=by
   have nz:=nV mp mw k;rw [← ker] at nz;change aeval c _≠0 at nz
   rwa [oV] at nz
 obtain ⟨y,A,ua,da,ey⟩:=(bP _ inc.2.1 p).mp piv;let c':=Sum.elim a y
 have pt:aa u v w (a2 (c'∘Sum.inl)) (a0 p (c'∘Sum.inr)):=by
   change aa u v w (a2 a) (a0 p y);rw [ge,← ey]
   exact ⟨inc.1,(det_mul (a0 w b) A)▸inc.2.1.mul da,(ae _ _ ua da _ _).mpr inc.2.2.1,
     (mul_assoc G (a0 w b) A)▸(ae _ _ ua da _ _).mpr inc.2.2.2⟩
 have ec:G*a0 p y=a0 w x*(D*A):=by rw [← ey,← mul_assoc,eq,mul_assoc]
 have uc:=Matrix.BlockTriangular.mul tri ua;have dc:IsUnit (D*A).det:=(det_mul D A)▸det.mul da;exact ⟨y,D*A,uc,dc,can▸ec,(fullKernel c' pt (grow p y (D*A) uc dc ec)).1⟩
lemma rM {F:Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F] {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (mp:a4 F p u v w≠⊤):let J:=a4 F p u v w
   RingHom.ker (aeval (R:=ℚ) (fun j=>Ideal.Quotient.mk J (X j))).toRingHom =
     a4 ℚ p u v w:=by
 let J:=a4 F p u v w;let B:=MvPolynomial (aQ n) F⧸J
 let ψ:=aeval (R:=ℚ) (fun j=>Ideal.Quotient.mk J (X j))
 obtain ⟨pj,dim⟩:=iq hu hv mp;let:J.IsPrime:=pj
 have low:RingHom.ker ψ.toRingHom≤ a4 ℚ p u v w:=by
   intro f hf x hx;let g:=algebraMap ℚ F
   have hit:aa u v w (a2 (g∘x∘Sum.inl)) (a0 p (g∘x∘Sum.inr)):=by
     refine ⟨gG _,flagChart_det _ _,mapChart g p _▸iA g hx.2.2.1,?_⟩
     have hh:=iA g hx.2.2.2
     rwa [map_mul,mapUpper,mapChart] at hh
   let ev:=Ideal.Quotient.liftₐ J (aeval (g∘x)) (fun b hb=>hb _ hit)
   have comp:(ev.restrictScalars ℚ).comp ψ=(Algebra.ofId ℚ F).comp (aeval x):=by ext; simp [ψ,ev,g]
   apply g.injective;change ((Algebra.ofId ℚ F).comp (aeval x)) f=_;rw [← comp,AlgHom.comp_apply,show ψ f=0 from hf,map_zero,map_zero]
 have rat:=(fE (K:=ℚ) hu hv).mpr ((fE hu hv).mp mp);have pd:=eL hu hv rat
 have bound:Algebra.trdeg ℚ (MvPolynomial (aQ n) ℚ⧸RingHom.ker ψ.toRingHom)≤ af u v w:=by
   apply (Ideal.quotientKerEquivRange ψ).trdeg_eq.trans_le;have tow:=trdeg_add_eq ℚ F (A:=B);rw [trdeg_eq_zero_iff.mpr (inferInstance:Algebra.IsAlgebraic ℚ F),zero_add,dim] at tow;exact (trdeg_le_of_injective ψ.range.val Subtype.val_injective).trans_eq tow.symm
 apply low.antisymm
 by_contra no
 have lt:=bB (K:=ℚ) (RingHom.ker_isPrime _) (bZ rat) (lt_of_le_not_ge low no);have small:=Cardinal.toNat_le_toNat bound Cardinal.natCast_lt_aleph0;simp only [ad,pd,Cardinal.toNat_natCast] at lt small;omega
def flagProduct {R:Type} [CommRing R] (M:Sq n R) (I:aB n) :=
 ∏ j:Fin n,a8 M j.isLt (I j)
def g7 {R:Type} [CommRing R] [Algebra ℚ R] (a:aj n→ R) (M:Sq n R):a7 n →ₐ[ℚ] Polynomial R:=aeval (Sum.elim (Polynomial.C∘a)
     (fun I=>Polynomial.X*Polynomial.C (flagProduct M I)))
lemma o8 {F:Type} [Field F] [Algebra ℚ F] (a:aj n→ F) (M:Sq n F) (t:F) (f:a7 n):(g7 a M f).eval t=aeval (Sum.elim a (fun I=>t*flagProduct M I)) f:=by
 let e:=(Polynomial.aeval (R:=F) t).restrictScalars ℚ
 have cmp:e.comp (g7 a M)=aeval (Sum.elim a (fun I=>t*flagProduct M I)):=by
   ext j
   cases j <;> simp [e,g7]
   ring
 exact DFunLike.congr_fun cmp f
lemma qK {F:Type} [Field F] [Algebra ℚ F] [Infinite F] (a:aj n→ F) (M D:Sq n F) (up:D.IsUpperTriangular) (d:IsUnit D.det) (f:a7 n):g7 a (M*D) f=0↔ g7 a M f=0:=by
 let c:=∏ j:Fin n,∏ i:Fin (j.val+1),D (Fin.castLE j.isLt i) (Fin.castLE j.isLt i)
 have diag (i:Fin n):D i i≠0:=by
   rw [det_of_isUpperTriangular up] at d;exact Finset.prod_ne_zero_iff.mp d.ne_zero i (Finset.mem_univ _)
 have nz:c≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>Finset.prod_ne_zero_iff.mpr fun i _=>diag _
 have act (I:aB n):flagProduct (M*D) I=flagProduct M I*c:=by
   simp [flagProduct,b5 _ _ up,c,Finset.prod_mul_distrib]
 have ev (t:F):(g7 a (M*D) f).eval t=(g7 a M f).eval (t*c):=by
   simp only [o8,act]
   congr 2
   funext I
   cases I <;> simp [mul_left_comm,mul_comm]
 constructor
 · intro h;apply Polynomial.funext;intro t;have H:=ev (t/c)
   simpa [nz,h] using H.symm
 · intro h;apply Polynomial.funext;intro t;simp [ev,h]
lemma s4 (u v w:Perm n) (f:a7 n):f∈a5 u v w↔ g7 (entries (aE u v w)) ((aH u v w).submatrix id w) f=0:=by
 let K:=a1 (af u v w);let a:=entries (aE u v w);let M:=(aH u v w).submatrix id w;let _:Algebra ℚ (aJ K):=coneAlgebra ℚ K;let e:=IsScalarTower.toAlgHom ℚ (Polynomial K) (aJ K)
 have constant (x:K):algebraMap (Polynomial K) (aJ K) (Polynomial.C x)=algebraMap K _ x :=
   (IsScalarTower.algebraMap_apply K (Polynomial K) (aJ K) x).symm
 have cmp:e.comp (g7 a M)=bb (aq u v w) (aw u v w):=by
   ext j
   cases j with
  |inl i =>
     simp [e,g7,bb,aq,a,entries,constant];rfl
  |inr i =>
     simp [e,g7,bb,coneX,M,flagProduct,aw,constant];rfl
 change bb _ _ f=0↔ _;rw [← cmp,AlgHom.comp_apply];exact map_eq_zero_iff e (IsFractionRing.injective (Polynomial K) (aJ K))
def fD (p:Perm n) :=
 let a:=fun e:aj n=>X (R:=ℚ) (Sum.inl e:aQ n)
 let b:=fun e:aj n=>X (R:=ℚ) (Sum.inr e:aQ n)
 g7 a (a2 a*a0 p b)
lemma mZ {R:Type} [CommRing R] [Algebra ℚ R] (p:Perm n) (c:aQ n→ R) (f:a7 n):((fD p f).map (aeval (R:=ℚ) c).toRingHom) =
     g7 (c∘Sum.inl) (a2 (c∘Sum.inl)*a0 p (c∘Sum.inr)) f:=by
 let e:=aeval (R:=ℚ) c;have flags {M:Sq n (MvPolynomial (aQ n) ℚ)} (I:aB n) :
     e (flagProduct M I)=flagProduct (e.toRingHom.mapMatrix M) I:=by
   simp only [flagProduct,map_prod,a8]
   exact Finset.prod_congr rfl fun j _=>e.toRingHom.map_det _
 have cmp:(Polynomial.mapAlgHom e).comp (fD p) =
     g7 (c∘Sum.inl) (a2 (c∘Sum.inl)*a0 p (c∘Sum.inr)):=by
   ext1 j
   cases j with
  |inl i=>simp [fD,g7,e]
  |inr i =>
     simp only [AlgHom.comp_apply,fD,g7,aeval_X,Sum.elim_inr,Polynomial.coe_mapAlgHom,Polynomial.map_mul,
       Polynomial.map_X,Polynomial.map_C]
     apply congrArg (fun t=>Polynomial.X*Polynomial.C t)
     change e (flagProduct _ i)=_;rw [flags,map_mul,mapChart,mapUpper]
     have xyz (g:aj n→ aQ n):e.toRingHom∘(fun i=>X (g i))=c∘g:=by
       funext i; simp [e]
     rw [xyz,xyz]
 exact DFunLike.congr_fun cmp f
lemma sf {F:Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F] {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (mp:a4 F p u v w≠⊤) (g:MvPolynomial (aQ n) ℚ):g∈a4 ℚ p u v w↔∀ c:aQ n→ F,aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr))→ aeval c g=0:=by
 let J:=a4 F p u v w
 have cmp:(Ideal.Quotient.mkₐ F J).toRingHom.comp (MvPolynomial.map (algebraMap ℚ F)) =
     (aeval (R:=ℚ) (fun j=>Ideal.Quotient.mk J (X j))).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro r;simp
     simpa using DFunLike.congr_fun (Subsingleton.elim ((Ideal.Quotient.mk J).comp (C.comp (algebraMap ℚ F))) (algebraMap ℚ _)) r
   · intro i; simp
 rw [← rM hu hv mp];change (aeval (R:=ℚ) _) g=0↔ _
 rw [show (aeval (R:=ℚ) (fun j=>Ideal.Quotient.mk J (X j))) g=Ideal.Quotient.mk J (map (algebraMap ℚ F) g)
   from (DFunLike.congr_fun cmp g).symm,Ideal.Quotient.eq_zero_iff_mem]
 change (∀ x,_→ aeval x (map (algebraMap ℚ F) g)=0)↔ _;simp only [aeval_map_algebraMap];rfl
lemma q1 {F:Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F] {p u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (mp:a4 F p u v w≠⊤) (f:a7 n):f∈a5 u v w↔∀ c:aQ n→ F,aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr))→ g7 (c∘Sum.inl) (a2 (c∘Sum.inl)*a0 p (c∘Sum.inr)) f=0:=by
 let G:=aE u v w;let a:=entries G;obtain ⟨b,D,up,det,he,ker⟩:=r6 hu hv ((fE hu hv).mpr ((fE hu hv).mp mp));let c:=Sum.elim a b;have ge:a2 (c∘Sum.inl)=G:=aG _ (c7 hu hv)
 have gen:g7 (c∘Sum.inl) (a2 (c∘Sum.inl)*a0 p (c∘Sum.inr)) f =
     g7 a (((aH u v w).submatrix id w)*D) f:=by
   rw [ge]
   exact congrArg (fun N=>g7 a N f) he
 rw [s4,← qK _ _ D up det,← gen,← mZ];have zero {T:Type} [CommRing T] [Algebra ℚ T] (x:aQ n→ T) :
     ((fD p f).map (aeval x).toRingHom)=0↔∀ j,aeval x ((fD p f).coeff j)=0:=by
   rw [Polynomial.ext_iff]; simp only [Polynomial.coeff_map,Polynomial.coeff_zero,AlgHom.toRingHom_eq_coe,
     RingHom.coe_coe]
 rw [zero]
 have mem (j:ℕ):aeval c ((fD p f).coeff j)=0 ↔
     (fD p f).coeff j∈a4 ℚ p u v w:=by rw [← ker]; rfl
 simp_rw [mem,sf hu hv mp,← mZ,zero]
 exact ⟨fun h x hx j=>h j x hx,fun h j x hx=>h x hx j⟩
def pY (F:Type) [Field F] (u v w:Perm n):Set ((aj n ⊕ aB n)→ F) :=
 {x|∃ (G Y:Sq n F) (t:F),aa u v w G Y ∧
   x=Sum.elim (entries G) (fun I=>t*flagProduct (G*Y) I)}
lemma pB {F:Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F] {u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (f:a7 n):f∈a5 u v w↔ f∈vanishingIdeal ℚ (pY F u v w):=by
 constructor
 · rintro hf _ ⟨G,Y,t,pt,rfl⟩
   obtain ⟨p,b,A,ua,da,eq,_⟩:=d7 1 Y pt.2.1;let c:=Sum.elim (entries G) b;have ge:a2 (c∘Sum.inl)=G:=aG _ pt.1
   have hit:aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr)):=by
     rw [ge]; change aa u v w G (a0 p b);rw [← eq]
     exact ⟨pt.1,(det_mul Y A)▸pt.2.1.mul da,(ae _ _ ua da _ _).mpr pt.2.2.1,
       (mul_assoc G Y A)▸(ae _ _ ua da _ _).mpr pt.2.2.2⟩
   have mp:a4 F p u v w≠⊤:=by
     intro ht
     have zero:=(show (1:MvPolynomial (aQ n) F)∈a4 F p u v w
       from ht▸Submodule.mem_top) c hit
     simp at zero
   have z:=(q1 hu hv mp f).mp hf c hit;rw [ge] at z;change g7 (entries G) (G*a0 p b) f=0 at z;rw [← eq,← mul_assoc,qK _ _ _ ua da] at z;rw [← o8,z,Polynomial.eval_zero]
 · intro h;have meet:=(fE (K:=F) (p:=w) hu hv).mpr ⟨hu,a3.refl _⟩;apply (q1 hu hv meet f).mpr;intro c pt;let G:=a2 (c∘Sum.inl)
   have ent:entries G=c∘Sum.inl:=by funext i; simp [G,entries,a2,i.property]
   apply Polynomial.funext;intro t;rw [Polynomial.eval_zero,o8]
   change aeval (Sum.elim _ (fun I=>t*flagProduct (G*_) I)) f=0
   rw [← ent];exact h _ ⟨G,a0 w (c∘Sum.inr),t,pt,rfl⟩
abbrev qV:=AlgebraicClosure ℚ
local instance:Algebra ℚ qV:=AlgebraicClosure.instAlgebra ℚ
lemma lW {R:Type} [CommRing R] {M D:Sq n R} (up:D.IsUpperTriangular) {v w:Perm n} (h:av v w M):av v w (M*D):=by
 have nz (k q) (ne:plucker (M*D) k q≠0):plucker M k q≠0:=by
   intro hz; exact ne (by rw [bU _ _ up,hz,zero_mul])
 exact ⟨fun k q ne=>h.1 k q (nz k q ne),fun k q ne=>h.2 k q (nz k q ne)⟩
lemma pP {R:Type} [CommRing R] (M D:Sq n R) (up:D.IsUpperTriangular) (I:aB n):flagProduct (M*D) I=flagProduct M I*∏ j:Fin n,∏ i:Fin (j.val+1),D (Fin.castLE j.isLt i) (Fin.castLE j.isLt i):=by simp [flagProduct,b5 _ _ up,Finset.prod_mul_distrib]
lemma gq {R S:Type} [CommRing R] [CommRing S] (e:R →+* S) (M:Sq n R) (I:aB n):e (flagProduct M I)=flagProduct (e.mapMatrix M) I:=by
 simp only [flagProduct,map_prod,a8]
 exact Finset.prod_congr rfl fun j _=>e.map_det _
lemma upper_det {R:Type} [CommRing R] {G:Sq n R} (h:a9 G):G.det=1:=by
 rw [det_of_isUpperTriangular (fun {i j} hij=>h.2 i j hij)]
 simp [h.1]
lemma qr {F:Type} [Field F] [Algebra ℚ F] {u v w:Perm n} (hu:a3 u w) (hv:a3 v w) (x:aj n ⊕ aB n→ F) (z:Perm n) (le:a5 u v w≤ RingHom.ker (aeval (R:=ℚ) x).toRingHom)
   (nz:x (.inr (ah z))≠0):x∈pY F u v w:=by
 classical
 let K:=a1 (af u v w);let _:Algebra ℚ (aJ K):=coneAlgebra ℚ K;let φ:=(bb (aq u v w) (aw u v w)).toRingHom;let e:=(aeval (R:=ℚ) x).toRingHom;let ι:=algebraMap K (aJ K);let A:=(aH u v w).submatrix id w
 let G:=a2 (fun i:aj n=>X (R:=ℚ) (Sum.inl i:aj n ⊕ aB n))
 let N:Sq n (a7 n):=b0 z;let Y:=G.adjugate*N
 have ug:=gG (fun i:aj n=>X (R:=ℚ) (Sum.inl i:aj n ⊕ aB n))
 have gy:G*Y=N:=by rw [← mul_assoc,Matrix.mul_adjugate,upper_det ug,one_smul,one_mul]
 let g:=aE u v w
 have φg:φ.mapMatrix G=ι.mapMatrix g:=by
   ext i j;rw [show G=a2 _ from rfl,mapUpper]
   have eq:φ∘(fun i:aj n=>X (R:=ℚ) (Sum.inl i:aj n ⊕ aB n))=ι∘entries g:=by
     funext i; simp [φ,ι,bb,aq,g,entries,K]
   rw [eq,← mapUpper,aG _ (c7 hu hv)]
 let m (j:Fin n):=a8 A j.isLt (ah z j)
 obtain ⟨B,ub,eb⟩:=mX A z (fun j=>∏ i∈Finset.univ.erase j,m i)
 let B':Sq n (aJ K):=coneX K•ι.mapMatrix B
 have ub':B'.IsUpperTriangular:=by
   intro i j h;change coneX K*ι (B i j)=0;rw [ub h,map_zero,mul_zero]
 have φn:φ.mapMatrix N=ι.mapMatrix A*B':=by
   rw [Matrix.mul_smul,← map_mul];ext r j;change bb _ _ (b0 z r j)=coneX K*ι ((A*B) r j);rw [fL,eb]
 obtain ⟨b,inc,_,D,can,ud,dd,eq⟩:=genericData hu hv;have inv:=invertibleOfIsUnitDet D dd
 have back:g*a0 w b*D⁻¹=A:=by rw [eq,mul_nonsing_inv_cancel_right _ _ dd,← can]
 have ug':=c7 hu hv
 have sg:g.adjugate*A=a0 w b*D⁻¹:=by
   rw [← back,← mul_assoc,← mul_assoc,Matrix.adjugate_mul,upper_det ug',one_smul,one_mul]
 have src:av u w (φ.mapMatrix Y):=by
   change av u w (φ.mapMatrix (G.adjugate*N));rw [map_mul,RingHom.map_adjugate,φg,φn,← mul_assoc,← RingHom.map_adjugate,← map_mul,sg];exact lW ub' (iA ι (lW (blockTriangular_inv_of_blockTriangular ud) inc.2.2.1))
 have tgt:av v w (φ.mapMatrix N):=by
   rw [φn];exact lW ub' (iA ι (back▸lW (blockTriangular_inv_of_blockTriangular ud) inc.2.2.2))
 have reflect {d:Perm n} (M:Sq n (a7 n)) (h:av d w (φ.mapMatrix M)) :
     av d w (e.mapMatrix M):=by
   have ne (k q) (good:plucker (e.mapMatrix M) k q≠0):plucker (φ.mapMatrix M) k q≠0:=by
     rw [map_plucker] at good ⊢
     exact fun zero=>good (le zero)
   exact ⟨fun k q r=>h.1 k q (ne k q r),fun k q r=>h.2 k q (ne k q r)⟩
 have base:e.mapMatrix G=a2 (x∘Sum.inl):=by
   rw [show G=a2 _ from rfl,mapUpper]
   congr 1; funext i; simp [e]
 have diag (j:Fin n):(e.mapMatrix N) (z j) j=x (.inr (ah z)):=by
   change e (b0 z (z j) j)=_;rw [k1]; simp [e,ax]
 have low {i j:Fin n} (lt:i< j):(e.mapMatrix N) (z i) j=0:=le (k0 z lt)
 have non (j:Fin n):a8 (e.mapMatrix N) j.isLt (ah z j)≠0:=by
   let M:=(e.mapMatrix N).submatrix (ah z j) (Fin.castLE j.isLt)
   have l:M.IsLowerTriangular:=fun _ _ h=>low (show Fin.castLE j.isLt _< Fin.castLE j.isLt _ from h)
   change M.det≠0;rw [det_of_isLowerTriangular _ l]
   exact Finset.prod_ne_zero_iff.mpr fun i _=>(diag (Fin.castLE j.isLt i)).trans_ne nz
 have unit:IsUnit (e.mapMatrix N).det:=by
   have l:((e.mapMatrix N).submatrix z id).IsLowerTriangular:=fun _ _ h=>low h
   have d:=det_of_isLowerTriangular _ l;rw [det_permute] at d
   have ne:(∏ i:Fin n,(e.mapMatrix N) (z i) i)≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>(diag i).trans_ne nz
   exact (mul_ne_zero_iff.mp (d.trans_ne ne)).2.isUnit
 have prod:=Finset.prod_ne_zero_iff.mpr (fun j (_:j∈Finset.univ)=>non j)
 change flagProduct (e.mapMatrix N) (ah z)≠0 at prod
 have rel (I:aB n):Z I*flagProduct N (ah z) -
     ax z*flagProduct N I∈a5 u v w:=by
   change φ _=0
   have act (J):φ (Z J)=coneX K*ι (flagProduct A J):=by simp [φ,Z,bb,ι,K,flagProduct,A,aw]
   change φ (Z I*_ - Z (ah z)*_)=_;simp only [map_sub,map_mul,act,gq φ N,φn,pP _ _ ub',gq ι A];ring
 have eGY:e.mapMatrix G*e.mapMatrix Y=e.mapMatrix N:=by rw [← map_mul,gy]
 have pt:aa u v w (e.mapMatrix G) (e.mapMatrix Y):=by
   refine ⟨base▸gG _,?_,reflect Y src,eGY▸reflect N tgt⟩
   rw [← eGY,det_mul] at unit;exact (IsUnit.mul_iff.mp unit).2
 refine ⟨_,_,x (.inr (ah z)) / flagProduct (e.mapMatrix N) (ah z),pt,?_⟩
 funext j
 cases j with
|inl i=>simp [base,entries,a2,i.property]
|inr I =>
   have r:e _=0:=le (rel I);rw [map_sub,map_mul,map_mul,gq,gq,sub_eq_zero] at r;simp only [e,Z,ax,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] at r
   change x (.inr I)*flagProduct (e.mapMatrix N) (ah z) =
     x (.inr (ah z))*flagProduct (e.mapMatrix N) I at r
   simp only [Sum.elim_inr,eGY];field_simp [prod]
   linear_combination r
lemma mR {F:Type} [Field F] {u v w:Perm n} {G Y:Sq n F} (pt:aa u v w G Y):(flagProduct (G*Y) (ah v)=0→∃ z∈dU v w,aa u z w G Y)∧(flagProduct (G*Y) (ah w)=0→∃ z∈dn u v w,aa u v z G Y):=by
 classical
 let M:=G*Y;have gd:IsUnit G.det:=(upper_det pt.1)▸isUnit_one;have md:IsUnit M.det:=(det_mul G Y)▸gd.mul pt.2.1
 have pivot (p:Perm n) (h:∀ k,plucker M k p≠0):flagProduct M (ah p)≠0:=by
   exact Finset.prod_ne_zero_iff.mpr fun j _=>(minor_eq j.isLt M p).trans_ne (h _)
 constructor
 · intro h;obtain ⟨q,b,D,ud,dd,eq,supp⟩:=d7 Fin.revPerm M md;have ne:=(bP M md q).mpr ⟨b,D,ud,dd,eq⟩
   have vq:a3 v q:=(ai ..).mpr fun k=>pt.2.2.2.2 k q (ne k)
   have qw:a3 q w:=(ai ..).mpr fun k=>pt.2.2.2.1 k q (ne k)
   obtain ⟨z,edge,zq⟩:=vq.cases_head.resolve_left (fun e=>pivot q ne (e▸h))
   have opp:=oppSchubert_of_column_support q (a0 q b) (fun i j nz=>by
     have s:i.rev≤(q j).rev:=supp i j nz
     simpa using s)
   have orig:=((ae M D ud dd q w).mp ⟨by
     exact ((ae M D ud dd v w).mpr pt.2.2.2).1,eq▸opp⟩).2
   exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,a3.trans zq qw⟩,
     pt.1,pt.2.1,pt.2.2.1,pt.2.2.2.1,fun k p hn r =>
       (orig k p hn r).trans ((ai ..).mp zq k r)⟩
 · intro h;obtain ⟨q,b,D,ud,dd,eq,supp⟩:=d7 1 M md;have ne:=(bP M md q).mpr ⟨b,D,ud,dd,eq⟩
   have qw:a3 q w:=(ai ..).mpr fun k=>pt.2.2.2.1 k q (ne k)
   obtain ⟨z,qz,edge⟩:=qw.cases_tail.resolve_left (fun e=>pivot q ne (e▸h))
   have ord:=schubert_of_column_support q (a0 q b) (fun i j nz=>supp i j nz)
   have mQ:=((ae M D ud dd v q).mp ⟨eq▸ord,
     ((ae M D ud dd v w).mpr pt.2.2.2).2⟩).1
   have mz:ce z M:=fun k p hn r=>((ai ..).mp qz k r).trans (mQ k p hn r)
   have source:=cj (fun {i j} hij=>pt.1.inv.2 i j hij) mz
   have yz:ce z Y:=by simpa [M,Matrix.nonsing_inv_mul_cancel_left G Y gd] using source
   have newPt:aa u v z G Y:=⟨pt.1,pt.2.1,⟨yz,pt.2.2.1.2⟩,mz,pt.2.2.2.2⟩;exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,gp newPt⟩,newPt⟩
lemma pi {T:Type} (s:Finset T) (J:T→ Ideal (a7 n)) {Q:Ideal (a7 n)} (pq:Q.IsPrime) {p:Perm n} (outside:ax p∉Q) (points:∀ x∈zeroLocus qV Q,x (.inr (ah p))≠0→∃ z∈s,x∈zeroLocus qV (J z)):∃ z∈s,J z≤ Q:=by
 apply pq.inf_le'.mp;intro f hf
 suffices prod:ax p*f∈Q from (pq.mem_or_mem prod).resolve_left outside
 rw [← pq.radical,← vanishingIdeal_zeroLocus_eq_radical (K:=qV)];intro x hx;rw [map_mul];simp only [ax,aeval_X]
 by_cases h:x (.inr (ah p))=0
 · simp [h]
 obtain ⟨z,hz,pt⟩:=points x hx h;exact mul_eq_zero_of_right _ (pt f ((show s.inf J≤ J z from Finset.inf_le hz) hf))
lemma topPrimeCover_proved (n:ℕ):nP n:=by
 classical
 intro u v w hu hv _ Q pq rel high;let _:Q.IsPrime:=pq;have get {p:Perm n} (h:a5 u v w⊔Ideal.span {ax p}≤ Q) :
     ∃ q:Perm n,ax q∉Q ∧
       ∀ x∈zeroLocus qV Q,x (.inr (ah q))≠0 →
       ∃ (G Y:Sq n qV) (t:qV),aa u v w G Y ∧
         x=Sum.elim (entries G) (fun I=>t*flagProduct (G*Y) I)∧flagProduct (G*Y) (ah p)=0:=by
   have incl:a5 u v w≤ Q:=le_sup_left.trans h;obtain ⟨q,hq⟩:=ka incl rel
   refine ⟨q,hq,fun x hx nx=>?_⟩
   have spec:a5 u v w≤ RingHom.ker (aeval (R:=ℚ) x).toRingHom:=fun g hg=>hx g (incl hg)
   obtain ⟨G,Y,t,pt,eq⟩:=qr hu hv x q spec nx
   have v0:x (.inr (ah p))=0:=by
     have cut:Ideal.span {ax p}≤ Q:=le_sup_right.trans h
     have van:=hx _ (cut (Ideal.subset_span (by simp:ax p∈({ax p}:Set _))))
     simpa [ax] using van
   rw [eq] at v0 nx;exact ⟨G,Y,t,pt,eq,(mul_eq_zero.mp v0).resolve_left (left_ne_zero_of_mul nx)⟩
 have same {a b:Perm n} (ha:a3 u b) (hb:a3 a b) (dim:af u a b+1=af u v w)
     (sub:a5 u a b≤ Q):a5 u a b=Q:=by
   apply sub.antisymm
   by_contra no
   have lt:=bB (K:=ℚ) (incidenceCone_isPrime u a b) pq (lt_of_le_not_ge sub no);rw [cG ha hb,dim] at lt;omega
 have bound:=cE u;constructor
 · intro cut;obtain ⟨q,nq,pts⟩:=get cut
   obtain ⟨z,hz,sub⟩:=pi (dU v w) (fun z=>a5 u z w) pq nq (by
     intro x hx nx;obtain ⟨G,Y,t,pt,eq,van⟩:=pts x hx nx;obtain ⟨z,hz,newPt⟩:=(mR pt).1 van;have zw:a3 z w:=(Finset.mem_filter.mp hz).2
     exact ⟨z,hz,fun f hf=>(pB (F:=qV) hu zw f).mp hf x ⟨G,Y,t,newPt,eq⟩⟩)
   obtain ⟨cover,zw⟩:=Finset.mem_filter.mp (show z∈(dO v).filter _ from hz);obtain ⟨_,_,_,_,len⟩:=(Finset.mem_filter.mp cover).2
   refine ⟨z,hz,same hu zw ?_ sub⟩
   have:=zw.length_le;unfold af;omega
 · intro cut;obtain ⟨q,nq,pts⟩:=get cut
   obtain ⟨z,hz,sub⟩:=pi (dn u v w) (fun z=>a5 u v z) pq nq (by
     intro x hx nx;obtain ⟨G,Y,t,pt,eq,van⟩:=pts x hx nx;obtain ⟨z,hz,newPt⟩:=(mR pt).2 van;obtain ⟨uz,vz⟩:=gp newPt
     exact ⟨z,hz,fun f hf=>(pB (F:=qV) uz vz f).mp hf x ⟨G,Y,t,newPt,eq⟩⟩)
   obtain ⟨cover,uz,vz⟩:=Finset.mem_filter.mp (show z∈(ef w).filter _ from hz);obtain ⟨_,_,_,_,len⟩:=(Finset.mem_filter.mp cover).2
   refine ⟨z,hz,same uz vz ?_ sub⟩
   have:=vz.length_le;unfold af;omega
end
end OMA.S_arxiv_2608_17378.SW
namespace OMA.S_arxiv_2608_17378.CP
noncomputable section
open RI RC SW Matrix MvPolynomial SS
variable {n:ℕ} {ι K:Type} [Field K]
def ratios (p:Perm n) (M:Sq n K) (e:aj n) :=
 plucker M (e.val.1.val+1) (p*Equiv.swap e.val.1 e.val.2) / plucker M (e.val.1.val+1) p
lemma flagChart_det {R:Type} [CommRing R] (p:Perm n) (x:aj n→ R):IsUnit (a0 p x).det:=by
 let L:=(a0 p x).submatrix p id
 have hl:L.IsLowerTriangular:=by
   intro i j h;have hij:i< j:=h;simp [L,a0,hij.ne,hij.asymm]
 have d:L.det=1:=by rw [det_of_isLowerTriangular L hl]; simp [L,a0]
 have u:IsUnit L.det:=d▸isUnit_one;rw [show L.det=_ from det_permute p (a0 p x),IsUnit.mul_iff] at u;exact u.2
lemma jD {R:Type} [CommRing R] {G:Sq n R} (h:a9 G):G.IsUpperTriangular:=fun {i j} hj=>h.2 i j hj
lemma upper_det {R:Type} [CommRing R] {G:Sq n R} (h:a9 G):IsUnit G.det:=by rw [det_of_isUpperTriangular (jD h)];simp [h.1]
lemma map_plucker {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (M:Sq n R) (k:ℕ) (p:Perm n):plucker (f.mapMatrix M) k p=f (plucker M k p) :=
 (f.map_det (M.submatrix (fun j:c9 n k=>p j.val) Subtype.val)).symm
lemma genericFlag {v w:Perm n} (hv:a3 v w) (d k:ℕ) (budget:k+(inversionLength w - inversionLength v)≤ d):let A:=(al (d:=d) (ap v (ar w)) k).1
   av v w ((c0 w A).submatrix id w):=by
 dsimp only;obtain ⟨B,hb,bd,e⟩:=cT (bV hv d k budget);exact (ae _ _ hb bd.isUnit _ _).mp
   (e▸(bm _ _ _).mpr (dC hv d k budget))
lemma canonical {v w:Perm n} (hv:a3 v w) (d k:ℕ) (budget:k+(inversionLength w - inversionLength v)≤ d):let A:=(al (d:=d) (ap v (ar w)) k).1
   let V:=(c0 w A).submatrix id w
   V=a0 w (fun e=>V (w e.val.2) e.val.1):=by
 obtain ⟨C,B,hc,hB,det,eq⟩:=bV hv d k budget;dsimp only;rw [eq,bY hc hB det];ext i j;obtain ⟨l,rfl⟩:=w.surjective i;rcases lt_trichotomy j l with h|h|h
 · simp [a0,h]
 · subst l; simp [a0,hc.1]
 · simp [a0,h.asymm,h.ne,hc.2.2 _ _ h]
lemma plucker_large {M:Sq n K} {k:ℕ} (h:n≤ k) (p:Perm n) (hm:IsUnit M.det):plucker M k p≠0:=by
 let e:c9 n k ≃ Fin n:=⟨Subtype.val,fun i=>⟨i,lt_of_lt_of_le i.isLt h⟩,fun _=>rfl,fun _=>rfl⟩
 change ((M.submatrix p id).submatrix e e).det≠0;rw [det_submatrix_equiv_self,det_permute];exact (((Equiv.Perm.sign p).isUnit.map (Int.castRingHom K)).mul hm).ne_zero
lemma minor_eq {R:Type} [CommRing R] {k:ℕ} (h:k≤ n) (M:Sq n R) (q:Perm n):a8 M h (fun i=>q (Fin.castLE h i))=plucker M k q:=by
 let e:Fin k ≃ c9 n k:=⟨fun i=>⟨Fin.castLE h i,i.isLt⟩,
   fun j=>⟨j.val.val,j.property⟩,fun _=>rfl,fun _=>rfl⟩
 exact det_submatrix_equiv_self e (M.submatrix (fun j:c9 n k=>q j.val) Subtype.val)
lemma genericData {u v w:Perm n} (hu:a3 u w) (hv:a3 v w):∃ b:aj n→ a1 (af u v w),aa u v w (aE u v w) (a0 w b)∧(∀ k,plucker (a0 w b) k u≠0)∧∃ x D,(aH u v w).submatrix id w=a0 w x∧D.IsUpperTriangular∧IsUnit D.det∧aE u v w*a0 w b=a0 w x*D:=by
 let d:=af u v w;let A:=al (d:=d) (ap v (ar w)) 0;let B:=al (d:=d) (ap u (ar w)) A.2;let V:=c0 w A.1;let U:=c0 w B.1;let H:=aF d w B.2;have count:B.2+ck w=d:=cw hu hv;have e1:A.2=0+(inversionLength w - inversionLength v):=aM hv 0;have e2:B.2=A.2+(inversionLength w - inversionLength u):=aM hu A.2
 have bu:A.2+(inversionLength w - inversionLength u)≤ d:=by omega
 have bv:0+(inversionLength w - inversionLength v)≤ d:=by omega
 let Y:=U.submatrix id w
 let b:=fun (e:aj n)=>Y (w e.val.2) e.val.1
 have yb:Y=a0 w b:=canonical hu d A.2 bu;have unit:=dA hu d A.2 bu
 have z:aE u v w*Y=V.submatrix id w*H.submatrix w w:=by
   change (V*H*U⁻¹)*U.submatrix id w=_;rw [Matrix.submatrix_mul_equiv]
   have eq:=congrArg (fun M:Sq n (a1 d)=>M.submatrix id w)
     (U.nonsing_inv_mul_cancel_right (V*H) (upper_det unit))
   exact (Matrix.submatrix_mul_equiv (V*H*U⁻¹) U id (Equiv.refl _) w).trans eq
 have hU:a9 (H.submatrix w w):=by
   refine ⟨fun i=>(cm d w B.2).1 _,?_⟩
   intro i j h;change aF d w B.2 (w i) (w j)=0;rw [SD.bL];simp [SD.bO,w.injective.ne h.ne',h.asymm]
 have can:=canonical hv d 0 bv
 refine ⟨b,⟨c7 hu hv,flagChart_det _ _,yb▸genericFlag hu d A.2 bu,?_⟩,
   ?_,_,H.submatrix w w,can,fun {i j} hij=>hU.2 i j hij,upper_det hU,?_⟩
 · rw [← yb,z]
   exact (ae _ _ (fun {i j} hij=>hU.2 i j hij) (upper_det hU) v w).mpr
     (genericFlag hv d 0 bv)
 · intro j
   by_cases hj:j≤ n
   · obtain ⟨D,hd,_,eq⟩:=cT (bV hu d A.2 bu);have nz:=(h7 (eM hu d A.2) hj).trans_ne one_ne_zero;rw [eq,b5 _ _ hd] at nz;rw [← yb,← minor_eq hj];exact (mul_ne_zero_iff.mp nz).1
   · exact plucker_large (by omega) _ (flagChart_det _ _)
 · rw [← yb,z]; exact congrArg (fun M=>M*H.submatrix w w) can
abbrev Over (E:Subfield K) (M:Sq n K):=∀ i j,M i j∈E
lemma overMul {E:Subfield K} {M N:Sq n K} (h:Over E M) (l:Over E N):Over E (M*N) :=
 fun i j=>by rw [mul_apply]; exact E.sum_mem fun t _=>E.mul_mem (h i t) (l t j)
lemma overRatios {E:Subfield K} {M:Sq n K} (h:Over E M) (p:Perm n) (e:aj n):ratios p M e∈E:=by
 have minor (q:Perm n) (k:ℕ):plucker M k q∈E:=by
   let B:Sq n E:=fun i j=>⟨_,h i j⟩
   exact (map_plucker E.subtype B k q)▸(plucker B k q).property
 exact E.div_mem (minor _ _) (minor _ _)
lemma overChart {p:Perm n} {y:aj n→ K} {E:Subfield K} (h:∀ i,y i∈E):Over E (a0 p y):=by
 intro i j;simp only [a0]
 split <;> first|exact h _|split <;> simp
lemma fullKernel {u v w p:Perm n} (c:aQ n→ a1 (af u v w)) (inc:aa u v w (a2 (c∘Sum.inl)) (a0 p (c∘Sum.inr))) (gen:∀ E:IntermediateField ℚ (a1 (af u v w)),(∀ j,c j∈E)→ E=⊤):RingHom.ker (aeval (R:=ℚ) c).toRingHom=a4 ℚ p u v w:=by
 let ψ:=aeval (R:=ℚ) c;have le:=fN inc
 have meet:a4 ℚ p u v w≠⊤:=by
   intro ht;rw [ht,top_le_iff] at le;exact (RingHom.ker_isPrime ψ.toRingHom).ne_top le
 let prime:=bZ meet;obtain ⟨hu,hv⟩:=gp inc;apply hX _ ψ le _ (eL hu hv meet);let S:Set (a1 (af u v w)):=ψ.range
 have full:IntermediateField.adjoin ℚ S=⊤:=gen _ (fun j =>
   IntermediateField.subset_adjoin ℚ S ⟨X j,by simp [ψ]⟩)
 have dim:=cR (K:=ℚ) S;rw [full,IntermediateField.topEquiv.trdeg_eq,iC,Algebra.adjoin_eq] at dim;exact dim.le
lemma mapChart {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (p:Perm n) (x:aj n→ R):f.mapMatrix (a0 p x)=a0 p (f∘x):=by
 ext i j
 by_cases a:j< p.symm i <;> by_cases b:p.symm i=j <;> simp [a0,a,b]
lemma mapUpper {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (x:aj n→ R):f.mapMatrix (a2 x)=a2 (f∘x):=by
 ext i j;rcases lt_trichotomy i j with h|h|h
 · simp [a2,h]
 · subst j; simp [a2]
 · simp [a2,h.asymm,h.ne']
def flagProduct {R:Type} [CommRing R] (M:Sq n R) (I:aB n) :=
 ∏ j:Fin n,a8 M j.isLt (I j)
lemma jL {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (M:Sq n R) (I:aB n):f (flagProduct M I)=flagProduct (f.mapMatrix M) I:=by simp only [flagProduct,map_prod,a8,RingHom.map_det];rfl
lemma kN {K:Type} [Field K] {D:Sq n K} (tri:D.IsUpperTriangular) (unit:IsUnit D.det):∃ c:K,c≠0∧∀ (M:Sq n K) I,flagProduct (M*D) I=c*flagProduct M I:=by
 rw [det_of_isUpperTriangular tri] at unit
 let c:=∏ j:Fin n,∏ i:Fin (j.val+1),
   D (Fin.castLE j.isLt i) (Fin.castLE j.isLt i)
 refine ⟨c,Finset.prod_ne_zero_iff.mpr (fun _ _=>Finset.prod_ne_zero_iff.mpr
   (fun _ _=>Finset.prod_ne_zero_iff.mp unit.ne_zero _ (Finset.mem_univ _))),?_⟩
 intro M I;simp only [flagProduct,b5 M D tri,Finset.prod_mul_distrib];exact mul_comm _ _
def lc (p:Perm n) (t:ℚ):a7 n →ₐ[ℚ] MvPolynomial (aQ n) ℚ :=
 aeval (Sum.elim (fun e=>X (Sum.inl e)) (fun I=>C t*flagProduct
   (a2 (fun e=>X (Sum.inl e))*a0 p (fun e=>X (Sum.inr e))) I))
lemma n0 {F:Type} [Field F] [Algebra ℚ F] (p:Perm n) (t:ℚ) (a b:aj n→ F) (f:a7 n):aeval (Sum.elim a b) (lc p t f)=aeval (Sum.elim a (fun I=>algebraMap ℚ F t*flagProduct (a2 a*a0 p b) I)) f:=by
 rw [lc,comp_aeval_apply]
 apply congrArg (fun h:aj n ⊕ aB n→ F=>aeval h f)
 funext j
 cases j with
|inl e=>simp
|inr I =>
   simp only [Sum.elim_inr,map_mul,aeval_C]
   congr 1
   let ψ:=(aeval (R:=ℚ) (Sum.elim a b)).toRingHom;change ψ _=_;rw [jL,map_mul,mapUpper,mapChart]
   congr 3 <;> funext e <;> simp [ψ]
abbrev coneAlgebra (k F:Type) [Field k] [Field F] [Algebra k F]:Algebra k (aJ F):=inferInstance
lemma qT {α β F:Type} [Field F] [Algebra ℚ F] [CharZero F] (φ:iT ℚ α →ₐ[ℚ] F) (v:β→ F) (c:F) (nc:c≠0) (f:ak ℚ α β):f∈dG φ v↔∀ t:ℚ,aeval (Sum.elim (fun i=>φ (X i)) (fun j=>algebraMap ℚ F t*c*v j)) f=0:=by
 let _:Algebra ℚ (aJ F):=coneAlgebra ℚ F
 let a:=fun i=>φ (X i)
 let poly:Polynomial F:=aeval (Sum.elim (fun i=>Polynomial.C (a i))
   (fun j=>Polynomial.X*Polynomial.C (v j))) f
 let ρ:=IsScalarTower.toAlgHom ℚ (Polynomial F) (aJ F)
 have cone:ρ poly=(bb φ v) f:=by
   dsimp only [poly,bb];rw [comp_aeval_apply]
   apply congrArg (fun h:α ⊕ β→ aJ F=>aeval h f)
   funext j
   cases j with
  |inl i=>exact IsScalarTower.algebraMap_apply F (Polynomial F) (aJ F) (a i) |>.symm
  |inr j =>
     simp only [Sum.elim_inr,map_mul]
     congr 1
 have ev (t:ℚ) :
     poly.eval (algebraMap ℚ F t*c)=aeval (Sum.elim a
       (fun j=>algebraMap ℚ F t*c*v j)) f:=by
   let ψ:=(Polynomial.aeval (R:=F) (algebraMap ℚ F t*c)).restrictScalars ℚ;change ψ poly=_;dsimp only [poly];rw [comp_aeval_apply]
   apply congrArg (fun h:α ⊕ β→ F=>aeval h f)
   funext j
   cases j <;> simp [ψ]
   ring
 change bb φ v f=0↔ _;rw [← cone,map_eq_zero_iff ρ (IsFractionRing.injective (Polynomial F) (aJ F))];constructor
 · intro h t;rw [← ev,h,Polynomial.eval_zero]
 · intro h;apply poly.eq_zero_of_infinite_isRoot
   apply (Set.infinite_range_of_injective (f:=fun t:ℚ=>algebraMap ℚ F t*c)
     (fun _ _ eq=>(algebraMap ℚ F).injective (mul_right_cancel₀ nc eq))).mono
   rintro _ ⟨t,rfl⟩
   exact (ev t).trans (h t)
def qW (p u w:Perm n):Prop :=
 ∃ x:aj n→ℚ,av u w (a0 w x)∧∀ k,plucker (a0 w x) k p≠0
lemma jm {u w:Perm n} (uw:a3 u w):qW w u w :=
 ⟨0,(ik w u w).2 ⟨uw,.refl _⟩,fun k=>(cF w _ k).trans_ne one_ne_zero⟩
lemma qm {u w z:Perm n} {a b:Fin n} (ab:a< b) (eq:w=z*Equiv.swap a b) (len:inversionLength w=inversionLength z+1) (uz:a3 u z):qW z u w:=by
 let M:=bW w a b (1:ℚ);let x (e:aj n):ℚ:=if e.val.1=a∧e.val.2=b then 1 else 0
 have mx:M=a0 w x:=by
   ext i j;obtain ⟨l,rfl⟩:=w.surjective i;rcases lt_trichotomy j l with h|h|h
   · simp [M,bW,a0,h,h.ne,x,eq_comm]
   · subst l
     simp [M,bW,a0,show ¬(j=a∧b=j) from fun e=>ab.ne (e.1▸e.2.symm)]
   · simp [M,bW,a0,h.asymm,h.ne,h.ne',
       show ¬(j=a∧b=l) from fun e=>(e.1▸e.2▸ab).asymm h]
 have zw:a3 z w:=.single ⟨a,b,ab,eq,len⟩
 have sw:w*Equiv.swap a b=z:=by simp [eq,mul_assoc]
 have desc:w b< w a:=by simpa [eq] using aP.ascending ab eq len
 have unit:a9 ((1:Sq n ℚ).transpose):=by
   refine ⟨by simp,fun _ _ h=>?_⟩
   simpa using Matrix.one_apply_ne' (α:=ℚ) h.ne'
 have piv:=g0 w ab (1:Sq n ℚ) (Or.inr ⟨unit,desc⟩) 1;rw [sw,one_mul,one_pow] at piv;have nz:=Finset.prod_ne_zero_iff.mp (piv.ne_zero_iff.mp one_ne_zero)
 refine ⟨x,mx▸(bm _ _ _).mpr ⟨fo (.refl w) (sw▸zw) _,
   fp (uz.trans zw) (sw▸uz) _⟩,?_⟩
 intro k
 by_cases hk:k≤ n
 · cases k with
  |zero =>
     rw [← minor_eq hk];simp [a8]
  |succ k =>
     rw [← mx,← minor_eq hk];exact nz ⟨k,hk⟩ (Finset.mem_univ _)
 · exact plucker_large (by omega) _ (flagChart_det _ _)
lemma gc {u v w p:Perm n} (hu:a3 u w) (hv:a3 v w) (vis:qW p u w) (f:a7 n):f∈a5 u v w↔∀ t:ℚ,lc p t f∈a4 ℚ p u v w:=by
 obtain ⟨b,inc,_,x₀,D,can,td,dd,frame⟩:=genericData hu hv;let G:=aE u v w;let a:=entries G;let c:=Sum.elim a b;have ge:a2 a=G:=aG _ inc.1;have pg:aa u v w (a2 (c∘Sum.inl)) (a0 w (c∘Sum.inr)):=ge▸inc;have grow (E:IntermediateField ℚ (a1 (af u v w))) (ha:∀ i,a i∈E)
     (hb:∀ i,b i∈E):E=⊤:=by
   have hg:Over E.toSubfield G:=by
     intro i j;change aE u v w i j∈E;rcases lt_trichotomy i j with l|l|l
     · exact ha ⟨(i,j),l⟩
     · subst j; rw [inc.1.1]; exact E.one_mem
     · rw [inc.1.2 _ _ l]; exact E.zero_mem
   apply cZ hu hv E ?_ hg
   let:=invertibleOfIsUnitDet D dd
   have back:(aE u v w*a0 w b)*D⁻¹=a0 w x₀:=by
     rw [frame,mul_nonsing_inv_cancel_right _ _ dd]
   have hx (j):=flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular td) back j;have h (j):x₀ j∈E.toSubfield:=(hx j)▸overRatios (overMul hg (overChart hb)) w j;intro i j;obtain ⟨l,rfl⟩:=w.surjective j;change (aH u v w).submatrix id w i l∈E;rw [can]; exact overChart h i l
 have ker:=fullKernel c pg (fun E h=>grow E (fun j=>h (.inl j)) (fun j=>h (.inr j)))
 rw [← can] at frame
 have piv (k):plucker (a0 w b) k p≠0:=by
   let m:=plucker (a0 w (X (R:=ℚ))) k p;have ev {F:Type} [Field F] [Algebra ℚ F] (y:aj n→ F) :
       aeval y m=plucker (a0 w y) k p:=by
     let g:=(aeval (R:=ℚ) y).toRingHom;change g _=_;rw [← map_plucker,mapChart];simp [g,Function.comp_def]
   obtain ⟨x,hx,nz⟩:=vis
   have hm:m∉f5 ℚ w u w:=fun mem=>nz k ((ev x).symm.trans (mem x hx))
   rw [← gJ (v:=v) hu hv] at hm;change rename Sum.inr m∉a4 ℚ w u v w at hm;rw [← ker] at hm;change aeval c (rename Sum.inr m)≠0 at hm;rw [aeval_rename] at hm;exact ev b▸hm
 obtain ⟨x,A,ua,da,eq⟩:=(bP _ inc.2.1 p).mp piv;let c':=Sum.elim a x
 have pt:aa u v w G (a0 p x):=⟨inc.1,flagChart_det _ _,
   eq▸(ae _ _ ua da u w).mpr inc.2.2.1,by
     rw [← eq,← mul_assoc]; exact (ae _ _ ua da v w).mpr inc.2.2.2⟩
 have kp:=fullKernel c' (show aa u v w (a2 (c'∘Sum.inl))
   (a0 p (c'∘Sum.inr)) from ge▸pt) (by
     intro E h
     apply grow E (fun j=>h (.inl j))
     let:=invertibleOfIsUnitDet A da
     have back:a0 p x*A⁻¹=a0 w b:=by rw [← eq,mul_nonsing_inv_cancel_right _ _ da]
     intro j
     exact flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular ua) back j ▸
       overRatios (overChart (E:=E.toSubfield) (p:=p) (fun j=>h (.inr j))) w j)
 obtain ⟨s,ns,mul⟩:=kN (td.mul ua) (by rw [det_mul]; exact dd.mul da)
 have targ (I):flagProduct (a2 a*a0 p x) I=s*aw u v w I:=by
   rw [ge,← eq,← Matrix.mul_assoc];change flagProduct (aE u v w*a0 w b*A) I=_;rw [frame,Matrix.mul_assoc];apply mul
 rw [a5,qT _ _ s ns,← kp];apply forall_congr';intro t;change _↔ aeval (Sum.elim a x) (lc p t f)=0;rw [n0];simp only [targ,← mul_assoc];simp only [aq,aeval_X];rfl
lemma chart_mono {u v v' w w' p:Perm n} (vv:a3 v v') (ww:a3 w' w):a4 ℚ p u v w≤ a4 ℚ p u v' w':=by
 intro f hf;apply (b7 _ _ _ _ _).mpr;intro a b h;have restrict {i j:Perm n} {M:Sq n ℚ} (ij:a3 i j) (rich:av j w' M) :
     av i w M:=by
   obtain ⟨s,o⟩:=(bm _ _ _).mp rich;exact (bm _ _ _).mpr ⟨og ww s,k2 ij o⟩
 exact (b7 _ _ _ _ _).mp hf a b
   ⟨h.1,h.2.1,restrict (.refl _) h.2.2.1,restrict vv h.2.2.2⟩
lemma lS {u v w z:Perm n} {a b:Fin n} (ab:a< b) (eq:w=z*Equiv.swap a b) (len:inversionLength w=inversionLength z+1) (uz:a3 u z) (vz:a3 v z):a5 u v w≤ a5 u v z:=by have zw:a3 z w:=.single ⟨a,b,ab,eq,len⟩;intro f hf;apply (gc uz vz (jm uz) f).mpr;intro t;exact chart_mono (.refl v) zw ((gc (uz.trans zw) (vz.trans zw) (qm ab eq len uz) f).mp hf t)
lemma m8 {u v z w:Perm n} (vz:a3 v z) (uw:a3 u w) (zw:a3 z w):a5 u v w≤ a5 u z w:=by intro f hf;apply (gc uw zw (jm uw) f).mpr;intro t;exact chart_mono vz (.refl _) ((gc uw (vz.trans zw) (jm uw) f).mp hf t)
lemma rY (z:Perm n) {a b:Fin n} (ab:a< b):aN z a (z b)=ah (z*Equiv.swap a b) a:=by
 funext l;let i:=Fin.castLE a.isLt l;have ia:i≤ a:=Nat.le_of_lt_succ l.isLt;have ib:i≠b:=(ia.trans_lt ab).ne
 by_cases eq:i=a
 · have h:l.val=a.val:=congrArg Fin.val eq;simp [aN,ah,h,show Fin.castLE a.isLt l=a from eq]
 · have h:l.val≠a.val:=fun e=>eq (Fin.ext e)
   simp [aN,ah,h,Equiv.swap_apply_of_ne_of_ne eq ib,i]
lemma lX {R:Type} [Field R] (A:Sq n R) (z:Perm n) (j:Fin n):a8 A j.isLt (ah z j)=plucker A (j.val+1) z:=minor_eq j.isLt A z
def dX {F:Type} [CommRing F] [Algebra ℚ F] (G M:Sq n F) (s:F):a7 n →ₐ[ℚ] F :=
 aeval (Sum.elim (entries G) (fun I=>s*flagProduct M I))
lemma p4 {F:Type} [Field F] [Algebra ℚ F] [CharZero F] (G M:Sq n F) (f:a7 n) (h:∀ t:ℚ,dX G M (algebraMap ℚ F t) f=0):∀ s:F,dX G M s f=0:=by
 let φ:=aeval (R:=ℚ) (entries G);have test (c:F) (nc:c≠0):=qT φ (flagProduct M) c nc f;simp only [φ,aeval_X] at test;intro s
 by_cases ns:s=0
 · simpa only [ns,map_zero] using h 0
 have zero:=(test 1 one_ne_zero).2 (by simpa only [dX,mul_one] using h)
 simpa only [dX,map_one,one_mul] using (test s ns).1 zero 1
lemma k8 {u v w:Perm n} {d:ℕ} {G Y:Sq n (a1 d)} (inc:aa u v w G Y) (piv:∀ k,plucker Y k w≠0) {f:a7 n} (hf:f∈a5 u v w) (s:a1 d):dX G (G*Y) s f=0:=by
 obtain ⟨hu,hv⟩:=gp inc;obtain ⟨b,A,tri,det,eq⟩:=(bP Y inc.2.1 w).mp piv;let a:=entries G;let c:=Sum.elim a b;have ge:a2 a=G:=aG _ inc.1
 have pt:aa u v w (a2 (c∘Sum.inl)) (a0 w (c∘Sum.inr)):=by
   change aa u v w (a2 a) (a0 w b);rw [ge,← eq]
   exact ⟨inc.1,(det_mul Y A)▸inc.2.1.mul det,(ae _ _ tri det _ _).mpr inc.2.2.1,
     (Matrix.mul_assoc G Y A)▸(ae _ _ tri det _ _).mpr inc.2.2.2⟩
 have van (t:ℚ):=fN pt ((gc hu hv (jm hu) f).mp hf t);obtain ⟨r,nr,scale⟩:=kN tri det
 have allv:=p4 G (G*a0 w b) f (fun t=>by
   have e:=van t;change aeval (Sum.elim a b) (lc w t f)=0 at e;rw [n0,ge] at e
   exact e)
 specialize allv (s / r)
 rw [← eq,← Matrix.mul_assoc] at allv
 simpa only [dX,scale,← mul_assoc,div_mul_cancel₀ _ nr] using allv
lemma upper_map {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) {G:Sq n R} (h:a9 G):a9 (f.mapMatrix G) :=
 ⟨fun i=>(congrArg f (h.1 i)).trans f.map_one,fun i j l=>(congrArg f (h.2 i j l)).trans f.map_zero⟩
lemma ks {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (M:Sq n R) (unit:IsUnit M.det):f.mapMatrix M⁻¹=(f.mapMatrix M)⁻¹:=by
 symm
 apply Matrix.inv_eq_right_inv;rw [← map_mul,M.mul_nonsing_inv unit,map_one]
lemma q0 {R S:Type} [CommRing R] [CommRing S] (e:S →+* R) [IsLocalHom e] (D:Sq n S) (gu:a9 (e.mapMatrix D)):∃ U L:Sq n S,a9 U∧L.IsLowerTriangular∧IsUnit L.det∧D=L*U∧e.mapMatrix U=e.mapMatrix D:=by
 let G:=e.mapMatrix D;have inv:=TS.b8 gu
 have od:IsUnit (aL D 1):=by
   apply (isUnit_map_iff e _).mp;rw [kz,map_one];apply (d8 G 1).2
   exact ⟨1,G⁻¹,1,by simp,jD inv.1,Matrix.blockTriangular_one,upper_det inv.1,
     by simp,inv.2.1,one_mul _⟩
 let V:=cr D 1;let L:=cK D 1;have vu:a9 V:=cO _ _;have low:L.IsLowerTriangular:=eB _ _
 have eq:D*V=L:=by simpa [bR,L,V] using b9 D 1 od
 refine ⟨V⁻¹,L,(TS.b8 vu).1,low,(c1 D 1 od).2.2.2.1,?_,?_⟩
 · rw [← eq,Matrix.mul_assoc,(TS.b8 vu).2.1,mul_one]
 · have P:=congrArg e.mapMatrix eq;rw [map_mul] at P;have hu:=gu.mul (upper_map e vu)
   have one:e.mapMatrix L=1:=by
     ext i j;rcases lt_trichotomy i j with l|l|l
     · change e (L i j)=_;rw [low l,map_zero,Matrix.one_apply_ne' l.ne']
     · subst j;rw [← P];exact (hu.1 i).trans (Matrix.one_apply_eq _).symm
     · rw [← P,hu.2 i j l,Matrix.one_apply_ne' l.ne]
   rw [TS.eA e V vu];exact Matrix.inv_eq_left_inv (P.trans one)
lemma qb {R S:Type} [CommRing R] [CommRing S] (e:S →+* R) [IsLocalHom e] {u v w:Perm n} {G Y:Sq n R} (gu:a9 G) (dy:IsUnit Y.det) {M N T:Sq n S} (m:e.mapMatrix M=Y) (l:e.mapMatrix N=Y) (t:e.mapMatrix T=G*Y) (sw:ce w M) (ou:bC u N) (ov:bC v T):∃ H Z:Sq n S,aa u v w H Z∧e.mapMatrix H=G∧e.mapMatrix Z=Y:=by
 have dm:IsUnit M.det:=(isUnit_map_iff e _).mp (by rw [RingHom.map_det,m]; exact dy)
 have first:e.mapMatrix (N*M⁻¹)=1:=by
   rw [map_mul,ks e M dm,l,m,Y.mul_nonsing_inv dy]
 have uu:a9 (1:Sq n R):=⟨by simp,fun _ _ lt=>Matrix.one_apply_ne' lt.ne⟩
 obtain ⟨U,L,uh,lh,dl,f,eu⟩:=q0 e _ (first▸uu);let Z:=U*M
 have ez:e.mapMatrix Z=Y:=by simp only [Z,map_mul,eu,first,m,one_mul]
 have dz:IsUnit Z.det:=(isUnit_map_iff e _).mp (by rw [RingHom.map_det,ez]; exact dy)
 have nZ:L*Z=N:=by
   dsimp only [Z];rw [← Matrix.mul_assoc,← f,M.nonsing_inv_mul_cancel_right _ dm]
 let:=Matrix.invertibleOfIsUnitDet L dl
 have rs:av u w Z:=⟨cj (jD uh) sw,by
   have h:=cv (blockTriangular_inv_of_blockTriangular lh) ou
   rwa [← nZ,L.nonsing_inv_mul_cancel_left _ dl] at h⟩
 have second:e.mapMatrix (T*Z⁻¹)=G:=by
   rw [map_mul,ks e Z dz,t,ez,Y.mul_nonsing_inv_cancel_right _ dy]
 obtain ⟨H,B,hh,lb,db,f',eh⟩:=q0 e _ (second▸gu);let:=Matrix.invertibleOfIsUnitDet B db
 have tZ:B*(H*Z)=T:=by rw [← Matrix.mul_assoc,← f',Z.nonsing_inv_mul_cancel_right _ dz]
 refine ⟨H,Z,⟨hh,dz,rs,cj (jD hh) rs.1,?_⟩,eh.trans second,ez⟩
 have h:=cv (blockTriangular_inv_of_blockTriangular lb) ov
 rwa [← tZ,B.nonsing_inv_mul_cancel_left _ db] at h
lemma qP {R:Type} [CommRing R] (p:Perm n) {H V:Sq n R} (l:H.IsLowerTriangular) (r:V.IsUpperTriangular):bC p (aV p H V):=by
 have hh:=oppSchubert_of_column_support p (H.submatrix id p) fun i j ne =>
   le_of_not_gt (fun h=>ne (l h))
 intro k q nz;apply hh k q
 exact fun z=>nz (by rw [aV,bU _ _ r,z,zero_mul])
lemma oT {R S:Type} [CommRing R] [CommRing S] (f:R →+* S) (p:Perm n) (H V:Sq n R):f.mapMatrix (aV p H V)=aV p (f.mapMatrix H) (f.mapMatrix V):=by rw [aV,map_mul];rfl
lemma rZ {A R:Type} [CommRing A] [CommRing R] [IsLocalRing R] (φ:A →+* R):let q:=(IsLocalRing.maximalIdeal R).comap φ
   ∃ e:Localization.AtPrime q →+* R,IsLocalHom e∧∀ x,e (algebraMap A _ x)=φ x:=by
 let q:=(IsLocalRing.maximalIdeal R).comap φ;have h (s:q.primeCompl):IsUnit (φ s):=not_not.mp s.2;let e:Localization.AtPrime q →+* R:=IsLocalization.lift h
 refine ⟨e,⟨fun x hx=>?_⟩,IsLocalization.lift_eq h⟩
 obtain ⟨a,b,rfl⟩:=IsLocalization.exists_mk'_eq q.primeCompl x;apply (IsLocalization.AtPrime.isUnit_mk'_iff _ q _ _).mpr;change ¬ ¬ IsUnit (φ a);apply not_not.mpr
 rw [← IsLocalization.lift_eq (S:=Localization.AtPrime q) h a,
   ← IsLocalization.mk'_spec _ a b,map_mul]
 exact hx.mul ((IsLocalization.map_units _ b).map e)
lemma oq {R S:Type} [CommRing R] [CommRing S] (e:R →+* S) {i j:Perm n} {M:Sq n R} (h:av i j M):av i j (e.mapMatrix M) :=
 ⟨fun k p hn=>h.1 k p (fun z=>hn (by rw [map_plucker,z,map_zero])),
   fun k p hn=>h.2 k p (fun z=>hn (by rw [map_plucker,z,map_zero]))⟩
lemma oB {R F:Type} [CommRing R] [CommRing F] [Algebra ℚ R] [Algebra ℚ F] (e:R →+* F) (G Y:Sq n R) (s:R) (f:a7 n):e (dX G Y s f)=dX (e.mapMatrix G) (e.mapMatrix Y) (e s) f:=by
 change e.toRatAlgHom _=_;rw [dX,comp_aeval_apply]
 apply congrArg (fun h:aj n ⊕ aB n→ F=>aeval h f)
 funext i
 cases i with
|inl j=>rfl
|inr j=>exact (map_mul e _ _).trans (congrArg ((e s)*·) (jL e Y j))
lemma rr {S R:Type} [CommRing S] [CommRing R] [Algebra ℚ S] [Algebra ℚ R] [Nontrivial R] {d:ℕ} (e:S →+* R) (ι:S →+* a1 d) (inj:Function.Injective ι) {u v w:Perm n} {H Z:Sq n S} (inc:aa u v w H Z) (piv:∀ k,IsUnit (plucker (e.mapMatrix Z) k w)) (s:S) {f:a7 n} (hf:f∈a5 u v w):dX (e.mapMatrix H) (e.mapMatrix (H*Z)) (e s) f=0:=by
 have pt:aa u v w (ι.mapMatrix H) (ι.mapMatrix Z) :=
   ⟨upper_map ι inc.1,(ι.map_det Z)▸inc.2.1.map ι,oq ι inc.2.2.1,map_mul ι.mapMatrix H Z▸oq ι inc.2.2.2⟩
 have pv (k):plucker (ι.mapMatrix Z) k w≠0:=by
   rw [map_plucker];apply (map_ne_zero_iff ι inj).mpr;intro hz
   exact (piv k).ne_zero (by rw [map_plucker,hz,map_zero])
 have out:=k8 pt pv hf (ι s);rw [← map_mul,← oB] at out;rw [← oB,(map_eq_zero_iff ι inj).mp out,map_zero]
lemma kU {R:Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] {u v w:Perm n} {G Y:Sq n R} (gu:a9 G) (dy:IsUnit Y.det) (piv:∀ k,IsUnit (plucker Y k w)) (ordinary:∃ H V:Sq n R,H.IsUpperTriangular∧V.IsUpperTriangular∧aV w H V=Y) (source:∃ H V:Sq n R,H.IsLowerTriangular∧V.IsUpperTriangular∧aV u H V=Y) (target:∃ H V:Sq n R,H.IsLowerTriangular∧V.IsUpperTriangular∧aV v H V=G*Y) {f:a7 n} (hf:f∈a5 u v w) (s:R):dX G (G*Y) s f=0:=by
 classical
 obtain ⟨H₀,V₀,h₀,v₀,e₀⟩:=ordinary;obtain ⟨H₁,V₁,h₁,v₁,e₁⟩:=source;obtain ⟨H₂,V₂,h₂,v₂,e₂⟩:=target;let I:=Option (Fin 6 × Fin n × Fin n);let d:=Fintype.card I;let A:=MvPolynomial (Fin d) ℚ;let ix:=Fintype.equivFin I;let mat:Fin 6→ Sq n R:=![H₀,V₀,H₁,V₁,H₂,V₂]
 let c:I→ R:=fun x=>x.elim s (fun j=>mat j.1 j.2.1 j.2.2)
 let φ:=(aeval (R:=ℚ) (c∘ix.symm)).toRingHom;let q:=(IsLocalRing.maximalIdeal R).comap φ;let S:=Localization.AtPrime q;obtain ⟨e,hl,ev⟩:=rZ φ;let h:=q.primeCompl_le_nonZeroDivisors
 have units (s:q.primeCompl):IsUnit (algebraMap A (a1 d) s) :=
   IsLocalization.map_units (a1 d) (⟨s.1,h s.2⟩:nonZeroDivisors A)
 let j:S →+* a1 d:=IsLocalization.lift units
 have inj:Function.Injective j:=(IsLocalization.lift_injective_iff units).mpr fun a b =>
   (IsLocalization.injective S h).eq_iff.trans (IsFractionRing.injective A (a1 d)).eq_iff.symm
 let F (i:I):=algebraMap A S (X (ix i))
 have sp (i:I):e (F i)=c i:=by
   exact (ev (X (ix i))).trans (by simp [φ])
 let W (b:Fin 6):Sq n S:=fun i l=>if mat b i l=0 then 0 else F (some (b,i,l))
 have Wmap (b):e.mapMatrix (W b)=mat b:=by
   ext i l;change e (if mat b i l=0 then 0 else F _)=_
   split
   · rename_i h; rw [map_zero,h]
   · exact sp _
 have wu (b) (h:(mat b).IsUpperTriangular):(W b).IsUpperTriangular:=fun _ _ ht=>if_pos (h ht)
 have wl (b) (h:(mat b).IsLowerTriangular):(W b).IsLowerTriangular:=fun _ _ ht=>if_pos (h ht)
 let M:=aV w (W 0) (W 1);let N:=aV u (W 2) (W 3);let T:=aV v (W 4) (W 5)
 have m:e.mapMatrix M=Y:=by dsimp only [M]; rw [oT,Wmap,Wmap]; exact e₀
 have l:e.mapMatrix N=Y:=by dsimp only [N]; rw [oT,Wmap,Wmap]; exact e₁
 have t:e.mapMatrix T=G*Y:=by dsimp only [T]; rw [oT,Wmap,Wmap]; exact e₂
 obtain ⟨H,Z,pt,hg,hz⟩:=qb e gu dy m l t
   (mU _ _ _ (wu 0 h₀) (wu 1 v₀)) (qP _ (wl 2 h₁) (wu 3 v₁))
   (qP _ (wl 4 h₂) (wu 5 v₂))
 let _:Algebra ℚ S:=inferInstanceAs (Algebra ℚ (Localization.AtPrime q));have out:=rr e j inj pt (hz▸piv) (F none) hf
 rwa [map_mul,hg,hz,sp] at out
lemma mixed_one_det {R:Type} [CommRing R] (M:Sq n R) (p:Perm n) (k:ℕ):(dV (M.submatrix p id) 1 k).det=plucker M k p:=by
 let c:=fun j:Fin n=>j.val< k
 rw [Matrix.twoBlockTriangular_det' _ c]
 · have eq:(dV (M.submatrix p id) 1 k).toSquareBlockProp (fun j=>¬ c j)=1:=by
     ext i j;simp [toSquareBlockProp,dV,show ¬ j.val.val< k from j.property,Matrix.one_apply,Subtype.ext_iff]
   rw [eq,det_one,mul_one];unfold plucker
   congr 1
   ext i j;simp [toSquareBlockProp,dV,show j.val.val< k from j.property]
 · intro i hi j hj
   have ne:i≠j:=fun e=>hj (e▸hi)
   simp [dV,show ¬ j.val< k from hj,ne]
lemma kQ {R:Type} [CommRing R] (p:Perm n) (M:Sq n R) (det:IsUnit M.det) (piv:∀ k,IsUnit (plucker M k p)):∃ H V:Sq n R,aV p H V=M∧V.IsUpperTriangular∧(ce p M→ H.IsUpperTriangular)∧(bC p M→ H.IsLowerTriangular):=by
 let N:=M.submatrix p id
 have hn:IsUnit N.det:=by
   rw [show N=_ from rfl,det_permute];exact ((Equiv.Perm.sign p).isUnit.map (Int.castRingHom R)).mul det
 have op:IsUnit (aL N 1):=(cI _ _).mpr
   ⟨hn,fun j=>(mixed_one_det M p j.val)▸piv j.val⟩
 let U:=cr N 1;let L:=cK N 1
 have eq:N*U=L:=by simpa [bR,L,U] using b9 N 1 op
 have lu:L.IsLowerTriangular:=eB _ _;have du:IsUnit L.det:=(c1 N 1 op).2.2.2.1
 have di:∀ i,IsUnit (L i i):=by simpa [det_of_isLowerTriangular L lu] using du
 let D:Sq n R:=Matrix.diagonal fun i=>↑(di i).unit⁻¹
 have dD:IsUnit D.det:=by simp [D,Matrix.det_diagonal]
 let B:=U*D;have tb:B.IsUpperTriangular:=(jD (cO N 1)).mul (blockTriangular_diagonal _)
 have db:IsUnit B.det:=by rw [show B=U*D from rfl,det_mul]; exact (upper_det (cO N 1)).mul dD
 let:=invertibleOfIsUnitDet B db;let x (e:aj n):=(L*D) e.val.2 e.val.1
 have normalized:M*B=a0 p x:=by
   have mat:N*B=L*D:=by rw [show B=U*D from rfl,← mul_assoc,eq]
   ext i j
   have e:(M*B) i j=(L*D) (p.symm i) j:=by
     simpa [mul_apply,N] using congrFun (congrFun mat (p.symm i)) j
   rw [e];rcases lt_trichotomy j (p.symm i) with h|h|h
   · simp [a0,h,x]
   · subst j;simp [a0,D]
   · simp [a0,h.asymm,h.ne,D];exact lu h
 let H:=(a0 p x).submatrix id p.symm
 have std:H.submatrix id p=a0 p x:=by ext; simp [H]
 have support (k:ℕ) (q:Perm n) (z:plucker (a0 p x) k q≠0):plucker M k q≠0 :=
   fun h=>z (by rw [← normalized,bU _ _ tb,h,zero_mul])
 refine ⟨H,B⁻¹,?_,blockTriangular_inv_of_blockTriangular tb,?_,?_⟩
 · rw [aV,std,← normalized,mul_nonsing_inv_cancel_right _ _ db]
 · intro sch i j hij
   have van:=(jX p x).mp (fun k q z=>sch k q (support k q z))
   by_cases h:p.symm j< p.symm i
   · have h0:=van ⟨(_,_),h⟩ (by simpa using hij)
     simp [H,a0,h,h0]
   · simp [H,a0,h,show i≠j from hij.ne']
 · intro opp i j hij
   have van:=(i6 p x).mp (fun k q z=>opp k q (support k q z))
   by_cases h:p.symm j< p.symm i
   · have h0:=van ⟨(_,_),h⟩ (by simpa using hij)
     simp [H,a0,h,h0]
   · simp [H,a0,h,show i≠j from (show i< j from hij).ne]
lemma qX {R:Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] {u v w:Perm n} {G Y:Sq n R} (inc:aa u v w G Y) (ow:∀ k,IsUnit (plucker Y k w)) (ou:∀ k,IsUnit (plucker Y k u)) (ov:∀ k,IsUnit (plucker (G*Y) k v)) {f:a7 n} (hf:f∈a5 u v w) (s:R):dX G (G*Y) s f=0:=by
 obtain ⟨H,V,eq,t,h,_⟩:=kQ w Y inc.2.1 ow;obtain ⟨L,B,e,b,_,l⟩:=kQ u Y inc.2.1 ou;obtain ⟨N,C,nc,c,_,o⟩:=kQ v (G*Y) ((det_mul G Y)▸(upper_det inc.1).mul inc.2.1) ov;exact kU inc.1 inc.2.1 ow ⟨H,V,h inc.2.2.1.1,t,eq⟩
   ⟨L,B,l inc.2.2.1.2,b,e⟩ ⟨N,C,o inc.2.2.2.2,c,nc⟩ hf s
abbrev jk (u v w:Perm n):=aJ (a1 (af u v w))
def iy (u v w:Perm n):a7 n →+* jk u v w :=
 let _:Algebra ℚ (jk u v w):=coneAlgebra ℚ (a1 (af u v w))
 (bb (aq u v w) (aw u v w)).toRingHom
lemma s8 {K:Type} [Field K] (M:Sq n K) (hm:IsUnit M.det) (p:Perm n):flagProduct M (ah p)≠0↔∀ k,plucker M k p≠0:=by
 refine ⟨fun h k=>?_,fun h=>Finset.prod_ne_zero_iff.mpr (fun j _=>lX M p j▸h _)⟩
 by_cases hk:k≤ n
 · cases k with
  |zero=>rw [← minor_eq hk]; simp [a8]
  |succ k=>exact lX M p ⟨k,hk⟩▸Finset.prod_ne_zero_iff.mp h ⟨k,hk⟩ (Finset.mem_univ _)
 · exact plucker_large (by omega) _ hm
lemma mM {K:Type} [Field K] {B:Sq n K} (tri:B.IsUpperTriangular) (det:IsUnit B.det) (M:Sq n K) (k:ℕ) (p:Perm n):plucker (M*B) k p≠0↔ plucker M k p≠0:=by
 have d:∀ i,IsUnit (B i i):=by simpa [det_of_isUpperTriangular tri,Finset.prod_ne_zero_iff] using det
 rw [bU _ _ tri]
 exact mul_ne_zero_iff_right (Finset.prod_ne_zero_iff.mpr fun i _=>(d i.val).ne_zero)
set_option maxHeartbeats 1500000 in
lemma rH {u v w z:Perm n} (hu:a3 u w) (hv:a3 v w) (openZ:ax z∉a5 u v w):let K:=a1 (af u v w)
   let ι:=algebraMap K (jk u v w);let φ:=iy u v w;let G:=aE u v w
   ∃ x:aj n→ K,let M:=a0 z x
     let Y:=G⁻¹*M
     aa u v w G Y∧(∀ k,plucker Y k w≠0∧plucker Y k u≠0∧plucker M k v≠0) ∧
     (∀ j:aj n,φ (b0 z (z j.val.2) j.val.1)=φ (ax z)*ι (x j)) ∧
     ∀ I,φ (X (Sum.inr I))=φ (ax z)*ι (flagProduct M I):=by
 dsimp only;let K:=a1 (af u v w);let A:=(aH u v w).submatrix id w;let G:=aE u v w;obtain ⟨b,inc,op,y,D,can,td,dd,frame⟩:=genericData hu hv;change A=a0 w y at can;have da:IsUnit A.det:=can▸flagChart_det w y;obtain ⟨x,B,tb,db,eq⟩:=(bP A da z).mp
   ((s8 A da z).mp ((dq ..).mp openZ))
 let M:=a0 z x;let Y:=G⁻¹*M;let:=invertibleOfIsUnitDet D dd;let C:=D⁻¹*B;have tc:C.IsUpperTriangular:=(blockTriangular_inv_of_blockTriangular td).mul tb
 have dc:IsUnit C.det:=by rw [show C=D⁻¹*B from rfl,det_mul]; exact (D.isUnit_nonsing_inv_det dd).mul db
 change A*B=M at eq;change G*a0 w b=_ at frame;have gy:G*Y=M:=G.mul_nonsing_inv_cancel_left _ (upper_det inc.1)
 have ys:Y=a0 w b*C:=by
   have back:G*(a0 w b*C)=M:=by
     change G*(a0 w b*(D⁻¹*B))=_;rw [← mul_assoc,frame,Matrix.mul_assoc,D.mul_nonsing_inv_cancel_left _ dd,← can,eq]
   exact (congrArg (G⁻¹*·) back.symm).trans (G.nonsing_inv_mul_cancel_left _ (upper_det inc.1))
 have target:av v w M:=eq▸(ae _ _ tb db _ _).mpr ((ae A D td dd v w).mp (by rw [can,← frame]; exact inc.2.2.2))
 have pt:aa u v w G Y:=by
   refine ⟨inc.1,?_,?_,gy▸target⟩
   · rw [ys,det_mul]; exact inc.2.1.mul dc
   · rw [ys,ae _ _ tc dc]; exact inc.2.2.1
 refine ⟨x,pt,?_,?_⟩
 · intro k;change plucker Y k w≠0∧plucker Y k u≠0∧plucker M k v≠0;rw [ys,mM tc dc,mM tc dc,← eq,mM tb db]
   exact ⟨(cF ..).trans_ne one_ne_zero,op k,
     (s8 A da v).mp ((dq ..).mp (bi (u:=u) hv)) k⟩
 · obtain ⟨r,nr,scale⟩:=kN tb db
   have pivot (j:Fin n):a8 M j.isLt (ah z j)=1 :=
     (lX M z j).trans (cF ..)
   have h1:flagProduct M (ah z)=1:=Finset.prod_eq_one fun j _=>pivot j
   have same (I):flagProduct A I=flagProduct A (ah z)*flagProduct M I:=by
     have h:=scale A (ah z);have h':=scale A I;rw [eq] at h h';change flagProduct M _=_ at h h';rw [h1] at h;rw [h',← mul_assoc,mul_comm _ r,← h,one_mul]
   have evalI (I):iy u v w (X (.inr I))=iy u v w (ax z) *
       algebraMap K (jk u v w) (flagProduct M I):=by
     simp only [iy,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bb,ax,aeval_X,Sum.elim_inr]
     change coneX K*algebraMap K _ (flagProduct A I) =
       (coneX K*algebraMap K _ (flagProduct A (ah z)))*_
     rw [same I,map_mul,mul_assoc]
   refine ⟨fun j=>?_,evalI⟩
   let I:=Function.update (ah z) j.val.1 (aN z j.val.1 (z j.val.2))
   have hj:flagProduct M I=x j:=by
     unfold flagProduct;rw [Finset.prod_eq_single_of_mem j.val.1 (Finset.mem_univ _)]
     · simp only [I,Function.update_self,rY z j.property,lX];exact eT z x j.property
     · intro l _ hl
       simpa only [I,Function.update_of_ne hl] using pivot l
   exact hj▸evalI I
def oc {S:Type} [CommRing S] (ρ:a7 n →+* S) :=
 a2 fun j:aj n=>ρ (X (.inl j))
def m1 {S:Type} [CommRing S] (ρ:a7 n →+* S) (z:Perm n) (c:Sˣ) (j:aj n):=↑c⁻¹*ρ (b0 z (z j.val.2) j.val.1)
lemma o4 {S:Type} [CommRing S] {u v w z:Perm n} (hu:a3 u w) (hv:a3 v w) (hz:ax z∉a5 u v w) (ρ:a7 n →+* S) (e:S →+* jk u v w) (comm:∀ a,e (ρ a)=iy u v w a) (c:Sˣ) (hc:↑c=ρ (ax z)):let G:=oc ρ
   let M:=a0 z (m1 ρ z c);let Y:=G⁻¹*M
   aa u v w (e.mapMatrix G) (e.mapMatrix Y) ∧
   (∀ k,e (plucker Y k w)≠0∧e (plucker Y k u)≠0∧e (plucker M k v)≠0) ∧
   ∀ I,e (ρ (X (Sum.inr I)))=e (↑c*flagProduct M I):=by
 dsimp only;let K:=a1 (af u v w);let ι:=algebraMap K (jk u v w);let G:=oc ρ;let M:=a0 z (m1 ρ z c);let Y:=G⁻¹*M;obtain ⟨x,pt,piv,coord,allI⟩:=rH hu hv hz;let T:=aE u v w;let B:=a0 z x
 have eg:e.mapMatrix G=ι.mapMatrix T:=by
   rw [show G=a2 _ from rfl,mapUpper,← aG T pt.1,mapUpper];apply congrArg a2;funext l
   exact (comm _).trans (by simp [iy,bb,aq,T,entries,ι]; rfl)
 have em:e.mapMatrix M=ι.mapMatrix B:=by
   rw [show M=a0 z _ from rfl,show B=a0 z x from rfl,mapChart,mapChart]
   congr 1
   funext l;change e (↑c⁻¹*ρ _)=_;rw [map_mul,comm,coord,← comm,← hc,← mul_assoc,← map_mul,c.inv_mul,map_one,one_mul];rfl
 have ey:e.mapMatrix Y=ι.mapMatrix (T⁻¹*B):=by
   change e.mapMatrix (G⁻¹*M)=_;rw [map_mul,ks e G (upper_det (TS.d4 _)),eg,em,map_mul,ks ι _ (upper_det pt.1)]
 have ep:aa u v w (e.mapMatrix G) (e.mapMatrix Y):=by
   rw [eg,ey]
   exact ⟨upper_map ι pt.1,(ι.map_det (T⁻¹*B))▸pt.2.1.map ι,oq ι pt.2.2.1,
     (map_mul ι.mapMatrix T (T⁻¹*B))▸oq ι pt.2.2.2⟩
 refine ⟨ep,fun k=>?_,fun I=>?_⟩
 · change e (plucker Y k w)≠0∧e (plucker Y k u)≠0∧e (plucker M k v)≠0;simp only [← map_plucker e,ey,em,map_plucker ι,map_ne_zero_iff ι ι.injective];exact piv k
 · change e (ρ (X (.inr I)))=e (↑c*flagProduct M I);rw [comm,allI,map_mul,hc,comm,jL e M,em,← jL ι B]
lemma sb {u v w:Perm n} {Q:Ideal (a7 n)} [Q.IsPrime] (le:a5 u v w≤ Q):let S:=Localization.AtPrime Q
   ∃ e:S →+* jk u v w,(∀ a,e (algebraMap _ S a)=iy u v w a) ∧
     RingHom.ker e=(a5 u v w).map (algebraMap _ S):=by
 let φ:=iy u v w
 have units (s:Q.primeCompl):IsUnit (φ s):=isUnit_iff_ne_zero.mpr (fun z=>s.2 (le z))
 let S:=Localization.AtPrime Q;let e:S →+* _:=IsLocalization.lift units
 have h:(RingHom.ker e).under (a7 n)=a5 u v w:=by
   ext x;change e (algebraMap _ S x)=0↔ φ x=0;rw [IsLocalization.lift_eq]
 exact ⟨e,IsLocalization.lift_eq units,h▸(IsLocalization.map_under Q.primeCompl S _).symm⟩
lemma oC {R S F:Type} [CommRing R] [CommRing S] [CommRing F] (e:S →+* F) (f:S →+* R) (sub:RingHom.ker e≤ RingHom.ker f) {u w:Perm n} {M:Sq n S} (p:av u w (e.mapMatrix M)):av u w (f.mapMatrix M):=by
 have test (k q) (ne:plucker (f.mapMatrix M) k q≠0):plucker (e.mapMatrix M) k q≠0:=by
   rw [map_plucker] at ne ⊢
   exact fun h=>ne (sub h)
 exact ⟨fun k q ne=>p.1 k q (test k q ne),fun k q ne=>p.2 k q (test k q ne)⟩
lemma rN {R S:Type} [CommRing R] [CommRing S] [Algebra ℚ R] [IsLocalRing R] {u v w v' w' z:Perm n} {a b:Fin n} (ab:a< b) (hu:a3 u w) (hv:a3 v w) (hu':a3 u w') (hv':a3 v' w') (openP:ax z∉a5 u v w) (openZ:ax z∉a5 u v' w') (ρ:a7 n →+* S) (π:S →+* R) (ep:S →+* jk u v w) (eq:S →+* jk u v' w') (cp:∀ a,ep (ρ a)=iy u v w a) (cq:∀ a,eq (ρ a)=iy u v' w' a) (sub:RingHom.ker ep≤ RingHom.ker π) (unit:∀ {y:S},eq y≠0→ IsUnit (π y)) (c:Sˣ) (hc:↑c=ρ (ax z)) (zero:π (ρ (b0 z (z b) a))=0) {f:a7 n} (hf:f∈a5 u v' w') (cut:∀ {R:Type} [CommRing R] (x:aj n→ R),av v w (a0 z x)→ x ⟨(a,b),ab⟩=0→ av v' w' (a0 z x)):π (ρ f)=0:=by
 let t:=b0 z (z b) a;let x:=m1 ρ z c;let G:=oc ρ;let M:=a0 z x;let Y:=G⁻¹*M;have gu:a9 G:=TS.d4 _;have gy:G*Y=M:=G.mul_nonsing_inv_cancel_left _ (upper_det gu);obtain ⟨pp,_,vals⟩:=o4 hu hv (openP) ρ ep cp c hc;obtain ⟨_,pv,_⟩:=o4 hu' hv' openZ ρ eq cq c hc;have r1:av u w (π.mapMatrix Y):=oC ep π sub pp.2.2.1
 have r2:av v w (π.mapMatrix M):=by
   apply oC ep π sub;rw [← gy,map_mul]; exact pp.2.2.2
 have coord:π.mapMatrix M=a0 z (π∘x):=mapChart π z x
 have xt:(π∘x) ⟨(a,b),ab⟩=0:=by
   change π (↑c⁻¹*ρ t)=0;rw [map_mul,zero,mul_zero]
 have rich:av v' w' (π.mapMatrix M):=coord▸cut _ (coord▸r2) xt;have gm:π.mapMatrix G*π.mapMatrix Y=π.mapMatrix M:=(map_mul π.mapMatrix G Y).symm.trans (congrArg π.mapMatrix gy);have unitG:=upper_map π gu
 have pt:aa u v' w' (π.mapMatrix G) (π.mapMatrix Y):=by
   have dM:IsUnit M.det:=flagChart_det _ _;have dY:IsUnit Y.det:=(det_mul G⁻¹ M)▸(upper_det (TS.b8 gu).1).mul dM
   refine ⟨unitG,(π.map_det Y)▸dY.map π,⟨?_,r1.2⟩,gm▸rich⟩
   have h:=cj (jD (TS.b8 unitG).1) rich.1
   rwa [← gm,nonsing_inv_mul_cancel_left _ _ (upper_det unitG)] at h
 have pw (k):IsUnit (plucker (π.mapMatrix Y) k w'):=(map_plucker π Y k w')▸unit (pv k).1;have pu (k):IsUnit (plucker (π.mapMatrix Y) k u):=(map_plucker π Y k u)▸unit (pv k).2.1
 have pv' (k):IsUnit (plucker (π.mapMatrix G*π.mapMatrix Y) k v'):=by
   rw [gm,map_plucker]; exact unit (pv k).2.2
 have van:=qX pt pw pu pv' hf (π c);rw [gm] at van
 have same:dX (π.mapMatrix G) (π.mapMatrix M) (π c)=(π.comp ρ).toRatAlgHom:=by
   apply algHom_ext
   rintro (j|I)
   · simp only [dX,aeval_X,Sum.elim_inl]
     change π (a2 (fun j=>ρ (X (.inl j))) j.val.1 j.val.2)=π (ρ _)
     simp [a2,j.property]
   · simp only [dX,aeval_X,Sum.elim_inr,← jL,← map_mul];apply eq_of_sub_eq_zero;change π _ - π _=0;rw [← map_sub];exact sub (show ep _=0 from (map_sub ..).trans (sub_eq_zero.mpr (vals I).symm))
 exact DFunLike.congr_fun same f▸van
set_option maxHeartbeats 2500000 in
lemma kE {u v w v' w' z:Perm n} {a b:Fin n} (ab:a< b) (hu:a3 u w) (hv:a3 v w) (hu':a3 u w') (hv':a3 v' w') (le:a5 u v w≤ a5 u v' w') (openZ:ax z∉a5 u v' w') (cut:∀ {R:Type} [CommRing R] (x:aj n→ R),av v w (a0 z x)→ x ⟨(a,b),ab⟩=0→ av v' w' (a0 z x)):cU (a5 u v w) (a5 u v' w') z a b:=by
 let P:=a5 u v w;let Q:=a5 u v' w';let t:=b0 z (z b) a;let S:=Localization.AtPrime Q;let ρ:=algebraMap (a7 n) S;let J:=(P⊔Ideal.span {t}).map ρ;let R:=S⧸J;let π:S →+* R:=Ideal.Quotient.mk J
 refine ⟨le,fun f hf=>(IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl S _ f).mp ?_⟩
 change ρ f∈J;apply Ideal.Quotient.eq_zero_iff_mem.mp;change π (ρ f)=0;rcases subsingleton_or_nontrivial R with zero|nt
 · exact Subsingleton.elim _ _
 let localR:IsLocalRing R:=IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective;let _:Algebra ℚ R:=inferInstanceAs (Algebra ℚ (S⧸J));obtain ⟨ep,cp,kp⟩:=sb (Q:=Q) le;obtain ⟨eq,cq,kq⟩:=sb (u:=u) (v:=v') (w:=w') (Q:=Q) (le_refl Q)
 have sub:RingHom.ker ep≤ RingHom.ker π:=by
   rw [kp,Ideal.mk_ker];exact Ideal.map_mono le_sup_left
 have ez:=(IsLocalization.AtPrime.isUnit_to_map_iff S Q (ax z)).2 openZ;let c:=ez.unit
 have unit {y:S} (nonzero:eq y≠0):IsUnit (π y):=by
   apply IsUnit.map π
   by_contra hn
   have mem:y∈IsLocalRing.maximalIdeal S:=hn;rw [← Localization.AtPrime.map_eq_maximalIdeal,← kq] at mem;exact nonzero mem
 refine rN (R:=R) (S:=S) ab hu hv hu' hv' (fun h=>openZ (le h)) openZ ρ π ep eq cp cq sub (fun h=>unit h) c ez.unit_spec ?_ hf cut
 exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ρ
   ((le_sup_right:Ideal.span {t}≤ P⊔_) (Ideal.subset_span (Set.mem_singleton t))))
lemma nQ {R:Type} [CommRing R] {u w:Perm n} {M:Sq n R} (hm:av u w M):M∈c3 u w:=by
 have both (k:ℕ) (h:k≤ n) (I:Fin k→ Fin n) (nz:a8 M h I≠0) (r:ℕ) :
     ag w k r≤ cd I r∧cd I r≤ ag u k r:=by
   have inj:Function.Injective I:=by
     intro i j eq
     by_contra ne
     exact nz (det_zero_of_row_eq ne (funext fun _=>by simp [eq]))
   obtain ⟨q,hq⟩:=Equiv.Perm.exists_extending_pair (Fin.castLE h) I (Fin.castLE_injective _) inj
   have e:(fun i=>q (Fin.castLE h i))=I:=funext hq
   rw [← e,minor_eq] at nz;rw [← e,bA];exact ⟨hm.1 k q nz r,hm.2 k q nz r⟩
 exact ⟨fun k h I z r=>(both k h I z r).1,fun k h I z r=>(both k h I z r).2⟩
lemma qR {R:Type} [CommRing R] (z:Perm n) {a b:Fin n} (ab:a< b) (x:aj n→ R) (zero:x ⟨(a,b),ab⟩=0):let M:=a0 z x
   let L:=M.submatrix z id
   (∀ i,L i i=1)∧L.IsLowerTriangular∧L.submatrix z.symm id=M ∧
     (bH L a b).submatrix z.symm z.symm=M.submatrix id z.symm:=by
 let M:=a0 z x;let L:=M.submatrix z id
 have t:L b a=0:=by simp [L,M,a0,ab,zero]
 refine ⟨fun i=>by simp [a0],fun i j h=>?_,by ext; simp,?_⟩
 · have l:i< j:=h;simp [a0,l.ne,l.asymm]
 · change (bH L a b).submatrix z.symm z.symm=_;rw [bH,t,neg_zero,Matrix.transvection_zero,mul_one]
   ext; simp [L,M]
lemma incidencePatchContains_proved (n:ℕ):SW.hY n:=by
 intro u v w z a b ab;constructor
 · intro eq len uz vz;have zw:a3 z w:=.single ⟨a,b,ab,eq,len⟩;apply kE ab (uz.trans zw) (vz.trans zw) uz vz (lS ab eq len uz vz)
     (bI uz vz)
   intro R _ x rich zero;obtain ⟨diag,low,raw,rm⟩:=qR z ab x zero
   have s:=(iG ab eq len _ diag low).mp (by rw [raw]; exact (nQ rich).1)
   rw [rm] at s
   exact ⟨schubert_of_column_support z _ fun i j ne=>le_of_not_gt
     (fun lt=>ne (by simpa using s.2 i (z j) lt)),rich.2⟩
 · intro eq len uw zw;have vz:a3 v z:=.single ⟨a,b,ab,eq,len⟩;apply kE ab uw (vz.trans zw) uw zw (m8 vz uw zw)
     (bi (u:=u) zw)
   intro R _ x rich zero;obtain ⟨diag,low,raw,rm⟩:=qR z ab x zero
   have s:=(iK ab eq len _ diag low).mp (by rw [raw]; exact (nQ rich).2)
   rw [rm] at s
   exact ⟨rich.1,oppSchubert_of_column_support z _ fun i j ne=>le_of_not_gt
     (fun lt=>ne (by simpa using s.2 (z j) i lt))⟩
end
end OMA.S_arxiv_2608_17378.CP
namespace OMA.S_arxiv_2608_17378.SuffixRank
open SW
variable {n : ℕ} {b u v w : Perm n}

lemma criterion (u v w : Perm n) :
    doubleSupport u v w ↔ a3 u w ∧ a3 v w ∧
      aW u v w + inversionLength w = inversionLength u + inversionLength v := by
  have step : pA n := divisorStep_of_topPrimes
    (CP.incidencePatchContains_proved n) (topPrimeCover_proved n)
  refine k9 ?_ u v w
  intro f hf
  refine ⟨?_, M_geom_swap f hf, SD.rO f hf, ?_⟩
  · intro a b z h
    change ¬ (a3 a z ∧ a3 b z) at h
    simp [c2, h]
  · exact fun hu hv hn => step f hf _ _ _ hu hv hn

-- 每删去一个左端的简单换位，像的余维至多下降一。
lemma bound (s : Suffix b u) (hu : a3 u w) (hv : a3 v w) :
    aW u v w + inversionLength b ≤ aW b v w + inversionLength u := by
  revert hu
  refine s.induction (P := fun x => a3 x w →
    aW x v w + inversionLength b ≤ aW b v w + inversionLength x) ?_ ?_
  · exact fun _ => le_rfl
  · intro x y h ih hy
    have hx := ih (a3.trans (.single h.toBruhatCover) hy)
    have hstep := rL (RC.sweepDensity_proved n) h hy hv
    have hlen := h.choose_spec.2
    omega

-- 上界在每个可行的删除长度都能达到，包括余维降到零的端点。
lemma attain (hu : a3 u w) (hv : a3 v w) (t : ℕ) (ht : t ≤ aW u v w) :
    ∃ b, Suffix b u ∧ a3 b w ∧ aW b v w + t = aW u v w ∧
      inversionLength b + t = inversionLength u := by
  induction t generalizing u with
  | zero => exact ⟨u, Suffix.refl u, hu, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨x, hx, drop⟩ := mc (RC.sweepDensity_proved n) hu hv (by omega)
    have xw := a3.trans (.single hx.toBruhatCover) hu
    obtain ⟨b, sb, bw, hc, hl⟩ := ih xw (by omega)
    have len := hx.choose_spec.2
    exact ⟨b, sb.trans hx.toSuffix, bw, by omega, by omega⟩

lemma oneSide (u v w : Perm n) :
    doubleSupport u v w ↔ a3 u w ∧ ∃ b, Suffix b u ∧ singleSupport b v w := by
  rw [criterion]
  constructor
  · rintro ⟨hu, hv, eq⟩
    obtain ⟨b, sb, bw, hc, hl⟩ := attain hu hv _ le_rfl
    refine ⟨hu, b, sb, (gj b v w).mpr ⟨(criterion b v w).mpr ?_, ?_⟩⟩
    · exact ⟨bw, hv, by omega⟩
    · omega
  · rintro ⟨hu, b, sb, hs⟩
    obtain ⟨hd, hl⟩ := (gj b v w).mp hs
    obtain ⟨_, hv, he⟩ := (criterion b v w).mp hd
    have upper := bound sb hu hv
    have lower := kk u v w hu.length_le
    exact ⟨hu, hv, by omega⟩

lemma commute (u v w : Perm n) : doubleSupport u v w ↔ doubleSupport v u w := by
  rw [oI, oI, p1 u v w]
end OMA.S_arxiv_2608_17378.SuffixRank

open OMA.S_arxiv_2608_17378 OMA.S_arxiv_2608_17378.SuffixRank in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_17378.main := by
  intro n u v w
  constructor
  · intro h
    obtain ⟨_, b, ⟨a, ha⟩, hb⟩ := (oneSide u v w).mp h
    obtain ⟨_, d, ⟨c, hc⟩, hd⟩ := (oneSide v u w).mp ((commute u v w).mp h)
    refine ⟨a, b, c, d, ha, hc, ?_, hb⟩
    obtain ⟨hdu, hl⟩ := (gj d u w).mp hd
    exact (gj u d w).mpr ⟨(commute d u w).mp hdu, (Nat.add_comm _ _).trans hl⟩
  · rintro ⟨a, b, c, d, ha, _, hd, hb⟩
    have hu := ((criterion u d w).mp ((gj u d w).mp hd).1).1
    exact (oneSide u v w).mpr ⟨hu, b, ⟨a, ha⟩, hb⟩
